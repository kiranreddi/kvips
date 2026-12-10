#!/usr/bin/env bash
# Fetch the third-party RTL used by axi5/examples/uvm_pulp_atomics:
# pulp-platform/axi_riscv_atomics and the two libraries it depends on, at the
# versions its own Bender.lock pins.  Each checkout is verified against a
# fixed commit, so a moved tag fails loudly instead of changing the DUT.
#
# Usage: scripts/fetch-pulp-atomics.sh [dest]   (default: <repo>/.deps/pulp)
# Prints the destination directory on success.  Safe to rerun.
#
# These repositories are licensed under the Solderpad Hardware License 0.51.
# They are fetched at build time, not copied into this repository.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && git rev-parse --show-toplevel)"
DEST="${1:-${KVIPS_PULP_DIR:-${ROOT}/.deps/pulp}}"
mkdir -p "${DEST}"

# name  tag  commit
PINS=(
  "axi_riscv_atomics v0.8.3  97a1dd2ac643c276880420a0cf8eea697f228aa9"
  "axi               v0.39.9 a256a3b86394fedf19e361047fccfdd7f6ef83e4"
  "common_cells      v1.39.0 9ca8a7655f741e7dd5736669a20a301325194c28"
)

for pin in "${PINS[@]}"; do
  read -r name tag sha <<<"${pin}"
  dir="${DEST}/${name}"
  if [[ -d "${dir}/.git" ]] && [[ "$(git -C "${dir}" rev-parse HEAD)" == "${sha}" ]]; then
    continue
  fi
  if [[ -e "${dir}" ]]; then
    echo "ERROR: ${dir} exists but is not ${name} at ${sha}; move it aside and rerun." >&2
    exit 2
  fi
  git -c advice.detachedHead=false clone -q --depth 1 --branch "${tag}" "https://github.com/pulp-platform/${name}.git" "${dir}" >&2
  got="$(git -C "${dir}" rev-parse HEAD)"
  if [[ "${got}" != "${sha}" ]]; then
    echo "ERROR: ${name} ${tag} is ${got}, expected ${sha}." >&2
    exit 2
  fi
done

echo "${DEST}"
