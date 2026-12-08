#!/usr/bin/env bash
# Run every test in tests_questa.list on Verilator; build once, fail on the
# first test whose log shows an error, a warning or a Verilator message.
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "${HERE}" && git rev-parse --show-toplevel)"
OUT="${ROOT}/axi4/examples/uvm_interconnect/sim/out/verilator"
mkdir -p "${OUT}"

TESTS=()
while IFS= read -r t || [[ -n "${t}" ]]; do
  [[ -z "${t}" || "${t}" =~ ^[[:space:]]*# ]] && continue
  TESTS+=("${t}")
done <"${HERE}/tests_questa.list"

log_has_issue() {
  grep -Eq 'UVM/RELNOTES' "$1" || \
    grep -Eq '^(%Warning|%Error)' "$1" || \
    grep -Eq '^UVM_(WARNING|ERROR|FATAL)[[:space:]][^:]+@' "$1" || \
    grep -Eq '^UVM_(WARNING|ERROR|FATAL)[[:space:]]*:[[:space:]]*[1-9]' "$1"
}

reuse=0
for t in "${TESTS[@]}"; do
  echo "==== ${t} ===="
  status=PASS
  VERILATOR_REUSE_BUILD=${reuse} "${HERE}/run_verilator.sh" +UVM_TESTNAME="${t}" "$@" || status=FAIL
  reuse=1
  cp -f "${OUT}/run.log" "${OUT}/${t}.log" 2>/dev/null || true
  if grep -q '^%Error' "${OUT}/compile.log" 2>/dev/null || log_has_issue "${OUT}/${t}.log"; then
    status=FAIL
  fi
  echo "${status}: ${t}"
  [[ "${status}" == PASS ]] || exit 1
done
echo "All ${#TESTS[@]} AXI4 interconnect tests passed."
