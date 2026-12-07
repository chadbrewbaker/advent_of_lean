#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 5 parts 1 and 2 on the Mac: build and check the Lean spec with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, check that the buttons in the Lean file are 05/input.txt, then build and run the C solution
# and compare its answers with the ones the kernel checked.
# Writes 05/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "05/results_mac.txt") 2>&1
echo "== Day 5 on $(sysctl -n machdep.cpu.brand_string), $(sw_vers -productVersion), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day05 (spec, proofs, examples, kernel checks of the input and the part 2 certificate; a few minutes)"
s=$(date +%s); lake build Day05 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms05.lean <<'EOF2'
import Day05
open Day05
#print axioms mem_reach
#print axioms answer_spec
#print axioms ex_buttons
#print axioms ex_reach
#print axioms ex_answer
#print axioms input_answer
#print axioms part1
#print axioms reachable_le_mask
#print axioms mask_le_reachable
#print axioms answer2_spec
#print axioms ex2_limit
#print axioms ex2_answer
#print axioms part2
#print axioms Roofline.part1_queries
#print axioms Roofline.part2_queries
#print axioms Roofline.part2_floor_m2
#print axioms Roofline.part2_floor_x86
#eval IO.println (render input)
EOF2
lake env lean .lake/tmp/axioms05.lean | tee .lake/tmp/axioms05.out | grep -v '^\['
echo "   sorry/admit/native_decide in sources: $(cat 05/Day05.lean 05/Day05/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide')"

echo; echo "== 3. the buttons in 05/Day05/Input.lean are 05/input.txt"
if [ "$(grep '^\[' .lake/tmp/axioms05.out)" = "$(tr -d '\r\n' < 05/input.txt)" ]; then
  echo "   same: $(tr -d '\r\n' < 05/input.txt)"
else
  echo "   MISMATCH: update input in 05/Day05/Input.lean"
fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 05/day05.c -o .lake/tmp/day05 || exit 1
out=$(./.lake/tmp/day05 05/input.txt) || exit 1
echo "$out" | sed 's/^/   /'
c1=$(echo "$out" | sed -n 's/^part 1: \([0-9]*\).*/\1/p')
l1=$(sed -n 's/^theorem input_answer : answer input = \([0-9]*\).*/\1/p' 05/Day05/Input.lean)
echo "   part 1   C: $c1   Lean (input_answer): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
c2=$(echo "$out" | sed -n 's/^part 2: \([0-9]*\).*/\1/p')
l2=$(sed -n 's/.*: l.sum = \([0-9]*\) :=$/\1/p' 05/Day05/Part2.lean | tail -1)
echo "   part 2   C: $c2   Lean (part2): $l2   $([ -n "$l2" ] && [ "$c2" = "$l2" ] && echo agree || echo DIFFER)"
echo; echo "== done $(date)"
