#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 6 parts 1 and 2 on the Mac: build and check the Lean spec with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, check that the manual in the Lean file is 06/input.txt, then build and run the C solution
# and compare its answers with the ones the kernel checked.
# Writes 06/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "06/results_mac.txt") 2>&1
echo "== Day 6 on $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m), $(sw_vers -productVersion 2>/dev/null || uname -sr), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day06 (spec, proofs, examples, the input's grid certificate, part 2's cases; under a minute)"
s=$(date +%s); lake build Day06 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms06.lean <<'EOF2'
import Day06
open Day06
#print axioms middle_of_bound
#print axioms middle_unique
#print axioms check_grid
#print axioms check_middle
#print axioms ex_answer
#print axioms part1
#print axioms path_exists
#print axioms dist_eq
#print axioms ex2_placed
#print axioms ex2_unique
#print axioms part2
EOF2
lake env lean .lake/tmp/axioms06.lean
echo "   sorry/admit/native_decide in sources: $(cat 06/Day06.lean 06/Day06/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide')"

echo; echo "== 3. the manual in 06/Day06/Input.lean is 06/input.txt"
printf 'import Day06\nopen Day06\n#eval IO.print (render input)\n' > .lake/tmp/render06.lean
lake env lean .lake/tmp/render06.lean > .lake/tmp/render06.out
if [ "$(tr -d '\r' < 06/input.txt)" = "$(cat .lake/tmp/render06.out)" ]; then
  echo "   same: $(grep -c '' .lake/tmp/render06.out | tr -d ' ') lines"
else
  echo "   MISMATCH: regenerate 06/Day06/Input.lean"
fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 06/day06.c -o .lake/tmp/day06 || exit 1
out=$(./.lake/tmp/day06 06/input.txt) || exit 1
echo "$out" | sed 's/^/   /'
c1=$(echo "$out" | sed -n 's/^part 1: \([0-9]*\).*/\1/p')
l1=$(sed -n 's/^theorem part1 : Middle input \([0-9]*\).*/\1/p' 06/Day06/Part1.lean)
echo "   part 1   C: $c1   Lean (part1): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
c2=$(echo "$out" | sed -n 's/^part 2: \([0-9-]*,[0-9-]*\).*/\1/p')
l2=$(sed -n 's/^    ∀ P, Placed input input2Anchors P → P 2026 = (\([0-9-]*\), \([0-9-]*\)).*/\1,\2/p' 06/Day06/Part2.lean)
echo "   part 2   C: $c2   Lean (part2): $l2   $([ -n "$l2" ] && [ "$c2" = "$l2" ] && echo agree || echo DIFFER)"
echo; echo "== done $(date)"
