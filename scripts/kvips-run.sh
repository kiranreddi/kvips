#!/usr/bin/env bash
# kvips-run.sh: sourced by every run_verilator.sh.
#
#   kvips_exec <simulator-binary> <out-dir> [simulator args...]
#
# Runs the binary exactly as before and additionally
#   * makes the seed explicit and recorded.  A seed comes from a
#     +verilator+seed+N argument, or from KVIPS_SEED=N.  With neither, the run
#     uses Verilator's built-in default and says so (seed "default");
#   * writes a header at the top of run.log (Date, test, seed, simulator) and
#     two result lines at the end, which log scrapers such as Sentinel DV read;
#   * writes <out-dir>/run.json and <out-dir>/<test>.run.json, the manifest
#     (schema kvips.run/1, see docs/regression-manifest.md).
#
# The exit status is the simulator's, as before.  stderr is now captured in the log
# as well as stdout (it used to go only to the terminal).  KVIPS_RUN_ID, if set, is
# copied into the manifest so that the runs of one regression share an id.

kvips_exec() {
  local bin="$1" out="$2"
  shift 2
  local here
  here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
  local helper="${here}/kvips_manifest.py"
  local args=("$@") test="" seed="" seed_source="default" a

  for a in ${args[@]+"${args[@]}"}; do
    case "${a}" in
      +UVM_TESTNAME=*) test="${a#+UVM_TESTNAME=}" ;;
      +verilator+seed+*) seed="${a#+verilator+seed+}"; seed_source="arg" ;;
    esac
  done
  if [[ -z "${seed}" && -n "${KVIPS_SEED:-}" ]]; then
    seed="${KVIPS_SEED}"; seed_source="env"
    args+=("+verilator+seed+${seed}")
  fi
  if [[ -n "${seed}" ]]; then
    python3 "${helper}" validate-seed "${seed}" || return 2
  fi

  local vbin="${VERILATOR_BIN:-verilator}" simulator="Verilator"
  if command -v "${vbin}" >/dev/null 2>&1; then
    simulator="$("${vbin}" --version 2>/dev/null | awk '{print $1" "$2; exit}')"
  fi
  local bench="${out%/sim/out/*}"
  bench="${bench#"$(git -C "${here}" rev-parse --show-toplevel 2>/dev/null)/"}"

  local t0 started t1 finished rc
  read -r t0 started < <(python3 "${helper}" now)
  {
    echo "Date: ${started}"
    # "+UVM_TESTNAME=" first on purpose: log scrapers take the first test-like word, and
    # a bare "test <word>" in this line would be read as a test name.
    echo "KVIPS run: +UVM_TESTNAME=${test:-unknown} bench=${bench} seed=${seed:-default} seed_source=${seed_source}"
    echo "Simulator: ${simulator}"
    if [[ -n "${seed}" ]]; then echo "Simulation seed: ${seed}"; fi
  } | tee "${out}/run.log"

  # stderr goes into the log too, so a crash message or a runtime %Error is recorded.
  local had_errexit=0
  [[ $- == *e* ]] && had_errexit=1
  set +e
  "${bin}" ${args[@]+"${args[@]}"} 2>&1 | tee -a "${out}/run.log"
  rc="${PIPESTATUS[0]}"
  if [[ "${had_errexit}" == 1 ]]; then set -e; fi

  read -r t1 finished < <(python3 "${helper}" now)
  python3 "${helper}" finish --log "${out}/run.log" --out "${out}/run.json" \
    --test "${test:-unknown}" --bench "${bench}" --seed "${seed}" --seed-source "${seed_source}" \
    --started "${started}" --finished "${finished}" --exit-code "${rc}" \
    --simulator "${simulator}" --run-id "${KVIPS_RUN_ID:-}" --root "${here}" >/dev/null
  tail -2 "${out}/run.log"
  cp -f "${out}/run.json" "${out}/${test:-unknown}.run.json"
  return "${rc}"
}
