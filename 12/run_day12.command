#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 12 on the Mac: build and check the Lean spec with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, check that the schematic in the Lean file is 12/input.txt, then build and run the C solution
# (with its cell-by-cell cross-check at level 2) and the example.
# Writes 12/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "12/results_mac.txt") 2>&1
echo "== Day 12 on $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m), $(sw_vers -productVersion 2>/dev/null || uname -sr), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day12 (spec, certificate checker, the example, the input's shape)"
s=$(date +%s); lake build Day12 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms12.lean <<'EOF2'
import Day12
open Day12
#print axioms minSteps_unique
#print axioms answer_unique
#print axioms minSteps_of_cert
#print axioms ex_answer0
#print axioms input_shape
#print axioms part2
#print axioms part2_needs_part1
EOF2
lake env lean .lake/tmp/axioms12.lean
echo "   sorry/admit/native_decide in sources: $(cat 12/Day12.lean 12/Day12/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide')"

echo; echo "== 3. the schematic in 12/Day12/Data.lean is 12/input.txt"
printf 'import Day12\nopen Day12\n#eval IO.print render\n' > .lake/tmp/render12.lean
lake env lean .lake/tmp/render12.lean > .lake/tmp/render12.out
if [ "$(tr -d '\r' < 12/input.txt)" = "$(cat .lake/tmp/render12.out)" ]; then echo "   same"; else echo "   MISMATCH"; fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 12/day12.c -o .lake/tmp/day12 || exit 1
./.lake/tmp/day12 12/input.txt --flat 2 | sed 's/^/   /'
echo "   example, no expansion (expected 40):"
python3 - <<'EOF3' > .lake/tmp/ex12.txt
t = open('12/problem1.txt').read()
print(t[t.index('Room "T":'):t.index('In both this example')].strip())
EOF3
./.lake/tmp/day12 .lake/tmp/ex12.txt T 0 2>&1 | sed 's/^/   /'
echo; echo "== 5. part 2: the checklist of the other 23 stars"
cc -O2 -Wall -Wextra -std=c11 12/day12_part2.c -o .lake/tmp/day12_part2 || exit 1
./.lake/tmp/day12_part2 12/stars.txt | sed 's/^/   /'
echo; echo "== done $(date)"
