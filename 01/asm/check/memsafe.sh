#!/bin/sh
# Memory-safety certificates for the Day 1 kernels d1_count, d1_select and d1_answers
# (AI-assisted, human review required).   01/asm/check/memsafe.sh [x86|arm|both]
# asmsafe proves every load and store stays inside the contract's buffers (the `contract:` lines at
# the top of each .s file) or the stack, and writes a Lean certificate; `lake build AsmSafe01` checks
# it against the verified checker AsmSafe.Safety. _start (the system calls) is outside the model.
# Set ASMSAFE to the asmsafe folder (default ~/agent/coreutils/smt_solvers/_incoming/asmsafe).
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
ASMSAFE="${ASMSAFE:-$HOME/agent/coreutils/smt_solvers/_incoming/asmsafe}"
TMP="$(mktemp -d)"
run() {   # isa source module
  isa=$1; src=$2; mod=$3
  { echo '#include <stdint.h>'; grep -h '^\(#\|//\) contract:' "$HERE/$src" | sed 's/^\(#\|\/\/\) contract: *//'; } > "$TMP/$isa.h"
  python3 "$ASMSAFE/asmsafe.py" "$isa" "$HERE/$src" d1_count d1_select d1_answers --header "$TMP/$isa.h" --lean "$TMP/$mod.lean"
  { echo "-- certifies $src (d1_count, d1_select, d1_answers), sha256 $(shasum -a 256 "$HERE/$src" | cut -c1-64)"
    sed "s/namespace AsmSafe\.[A-Za-z0-9]*/namespace AsmSafe.$mod/; s/end AsmSafe\.[A-Za-z0-9]*/end AsmSafe.$mod/" "$TMP/$mod.lean"
  } > "$HERE/certs/AsmSafe01/$mod.lean"
}
case "${1:-both}" in
  x86)  run x86 day01_x86_64_linux.s Day01X86 ;;
  arm)  run arm day01_aarch64_linux.s Day01Arm ;;
  both) run x86 day01_x86_64_linux.s Day01X86; run arm day01_aarch64_linux.s Day01Arm ;;
  *) echo "usage: memsafe.sh [x86|arm|both]" >&2; exit 2 ;;
esac
(cd "$ROOT" && lake build AsmSafe01)
