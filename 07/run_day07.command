#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 7 parts 1 and 2 on the Mac: build and check the Lean spec with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, check that the instructions in the Lean file are 07/input.txt, then build and run the C
# solution and compare its answers with the ones the kernel checked.
# Writes 07/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "07/results_mac.txt") 2>&1
echo "== Day 7 on $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m), $(sw_vers -productVersion 2>/dev/null || uname -sr), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day07 (specs, certificate checkers, example, the input's certificates)"
s=$(date +%s); lake build Day07 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms07.lean <<'EOF2'
import Day07
open Day07
#print axioms check_answer
#print axioms ex_answer
#print axioms part1
#print axioms loc_forced
#print axioms forced_eq
#print axioms part2
#print axioms no_whole
#print axioms Roofline.p1_issue_floor_measured
#print axioms Roofline.p2_issue_floor_measured
#print axioms Floors.M2.all_alu
#print axioms Floors.Xeon.all_issue
EOF2
lake env lean .lake/tmp/axioms07.lean
echo "   sorry/admit/native_decide in sources: $(cat 07/Day07.lean 07/Day07/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide')"

echo; echo "== 3. the instructions in 07/Day07/Input.lean are 07/input.txt (a zero offset prints as +0)"
printf 'import Day07\nopen Day07\n#eval IO.print (render input)\n' > .lake/tmp/render07.lean
lake env lean .lake/tmp/render07.lean > .lake/tmp/render07.out
if [ "$(tr -d '\r' < 07/input.txt | sed 's/-0\([, ]\)/+0\1/g')" = "$(cat .lake/tmp/render07.out)" ]; then
  echo "   same: $(grep -c '' .lake/tmp/render07.out | tr -d ' ') lines"
else
  echo "   MISMATCH: regenerate with python3 07/check/gen_input.py 07/input.txt > 07/Day07/Input.lean"
fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 07/day07.c -o .lake/tmp/day07 || exit 1
out=$(./.lake/tmp/day07 07/input.txt) || exit 1
echo "$out" | sed 's/^/   /'
c1=$(echo "$out" | sed -n 's/^part 1: \([0-9-]*,[0-9-]*\).*/\1/p')
l1=$(sed -n 's/^theorem part1 : Answer input (\([0-9-]*\), \([0-9-]*\)).*/\1,\2/p' 07/Day07/Part1.lean)
echo "   part 1   C: $c1   Lean (part1): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
c2=$(echo "$out" | sed -n 's/^part 2: \([0-9-]*,[0-9-]*\).*/\1/p')
l2=$(sed -n 's/^theorem part2 : Answer2 input (\([0-9-]*\), \([0-9-]*\)).*/\1,\2/p' 07/Day07/Part2.lean)
echo "   part 2   C: $c2   Lean (part2): $l2   $([ -n "$l2" ] && [ "$c2" = "$l2" ] && echo agree || echo DIFFER)"
echo; echo "== done $(date)"
