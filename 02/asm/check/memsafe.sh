#!/bin/sh
# Memory-safety certificates for the Day 2 assembly (AI-assisted, human review required).
#
#   02/asm/check/memsafe.sh [x86|arm|both]      (default both; run from anywhere)
#
# 1. preprocesses day02_<isa>.S for Linux ELF (the symbol spelling asmsafe expects),
# 2. turns the file's `contract:` lines into the header asmsafe reads,
# 3. runs asmsafe (~10 to 20 minutes per ISA), which proves every load and store of d2_part1 and
#    d2_part2 stays inside p[0..n), the stack, or the file's constant tables, and writes a Lean
#    certificate,
# 4. checks the certificate with the Lean kernel against the verified checker in
#    02/asm/certs/AsmSafe/Safety.lean (`lake build AsmSafe`).
# asmsafe itself is not trusted: a wrong proof gives a certificate Lean rejects.
# Set ASMSAFE to the asmsafe folder (default ~/agent/coreutils/smt_solvers/_incoming/asmsafe).
set -e
HERE="$(cd "$(dirname "$0")/.." && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
ASMSAFE="${ASMSAFE:-$HOME/agent/coreutils/smt_solvers/_incoming/asmsafe}"
TMP="$(mktemp -d)"
run() {   # isa source target module
  isa=$1; src=$2; target=$3; mod=$4
  clang --target="$target" -E -P "$HERE/$src" -o "$TMP/$isa.s"
  { echo '#include <stdint.h>'; grep -h '^ *contract:' "$HERE/$src" | sed 's/^ *contract: *//'; } > "$TMP/$isa.h"
  python3 "$ASMSAFE/asmsafe.py" "$isa" "$TMP/$isa.s" d2_part1 d2_part2 --header "$TMP/$isa.h" --lean "$TMP/$mod.lean"
  { echo "-- certifies $src, sha256 $(shasum -a 256 "$HERE/$src" | cut -c1-64) (check/memsafe.sh writes this line)"
    sed "s/namespace AsmSafe\.[A-Za-z0-9]*/namespace AsmSafe.$mod/; s/end AsmSafe\.[A-Za-z0-9]*/end AsmSafe.$mod/" "$TMP/$mod.lean"
  } > "$HERE/certs/AsmSafe/$mod.lean"
  (cd "$ROOT" && lake build "AsmSafe.$mod")
  printf 'import AsmSafe.%s\n#print axioms AsmSafe.%s.d2_part1_safe\n#print axioms AsmSafe.%s.d2_part2_safe\n' \
    "$mod" "$mod" "$mod" > "$TMP/axioms.lean"
  (cd "$ROOT" && lake env lean "$TMP/axioms.lean")
}
case "${1:-both}" in
  x86)  run x86 day02_x86_64.S x86_64-linux-gnu Day02X86 ;;
  arm)  run arm day02_aarch64.S aarch64-linux-gnu Day02Arm ;;
  both) run x86 day02_x86_64.S x86_64-linux-gnu Day02X86
        run arm day02_aarch64.S aarch64-linux-gnu Day02Arm ;;
  *) echo "usage: memsafe.sh [x86|arm|both]" >&2; exit 2 ;;
esac
