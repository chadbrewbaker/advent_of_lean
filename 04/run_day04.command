#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 4 parts 1 and 2 on the Mac: build and check the Lean spec with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, check that the input in the Lean file is 04/input.txt, then build and run the C solution
# and compare its answers with the ones the kernel checked.
# Writes 04/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "04/results_mac.txt") 2>&1
echo "== Day 4 on $(sysctl -n machdep.cpu.brand_string), $(sw_vers -productVersion), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day04 (spec, proofs, examples, kernel checks of the input and the part 2 certificate)"
s=$(date +%s); lake build Day04 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms04.lean <<'EOF2'
import Day04
open Day04
#print axioms prints_fits
#print axioms fits_prints
#print axioms cost_spec
#print axioms answer_spec
#print axioms ex_costs
#print axioms ex_answer
#print axioms ex_prints
#print axioms ex_five
#print axioms input_chars
#print axioms input_answer
#print axioms part1
#print axioms chk_prints
#print axioms conflict_not_fits
#print axioms minCost_of_cert
#print axioms cost_of_cert
#print axioms ex2_cost
#print axioms ex2_prints
#print axioms ex2_min
#print axioms input2_cert
#print axioms part2
#print axioms Day04.Roofline.lower_bound1
#print axioms Day04.Roofline.lower_bound2
#print axioms Day04.Roofline.load_floor
#print axioms Day04.Roofline.any_floor_m2
#print axioms Day04.Roofline.any_floor_x86
#print axioms Day04.Roofline.p1_issue_floor_measured
#print axioms Day04.Roofline.p2_issue_floor_measured
#print axioms Day04.Roofline.asm_p1_issue_floor_measured
#print axioms Day04.Roofline.asm_p2_issue_floor_measured
#print axioms Day04.Roofline2.code_conflict
#print axioms Day04.Roofline2.exact_column
#print axioms Day04.Roofline2.cost_eq_one_add_count
#print axioms Day04.Floors.AsmM2P1.all_issue
#print axioms Day04.Floors.AsmM2P2.all_issue
#print axioms Day04.Floors.AsmXeonP1.all_vec512
#print axioms Day04.Floors.AsmXeonP2.all_alu
#print axioms Day04.Floors.XeonP1.all_alu
#print axioms Day04.Floors.XeonP2.all_alu
#print axioms Day04.Floors.M2gccP1.all_issue
#print axioms Day04.Floors.M2gccP2.all_alu
#print axioms Day04.Floors.M2clangP1.all_issue
#print axioms Day04.Floors.M2clangP2.all_alu
EOF2
lake env lean .lake/tmp/axioms04.lean
echo "   sorry/admit/native_decide in sources: $(cat 04/Day04.lean 04/Day04/*.lean 04/Day04/Floors/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide')"

echo; echo "== 3. the input in 04/Day04/InputData.lean is 04/input.txt"
if [ "$(grep "^  \[" 04/Day04/InputData.lean | sed -E "s/'(.)'/\1/g" | tr -cd 'roygbv?\n')" = "$(tr -d '\r' < 04/input.txt | sed '/^$/d')" ]; then
  echo "   same barcodes, $(grep -c "^  \[" 04/Day04/InputData.lean) rows"
else
  echo "   MISMATCH: regenerate InputData.lean from input.txt"
fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 04/day04.c -o .lake/tmp/day04 || exit 1
out=$(./.lake/tmp/day04 04/input.txt) || exit 1
echo "$out" | sed 's/^/   /'
c1=$(echo "$out" | sed -n 's/^part 1: \([0-9]*\).*/\1/p')
c2=$(echo "$out" | sed -n 's/^part 2: \([0-9]*\).*/\1/p')
l2=$(sed -n 's/^theorem part2 : MinCost (joined inputRows) \([0-9]*\).*/\1/p' 04/Day04/Part2.lean)
l1=$(sed -n 's/^theorem input_answer : answer inputRows = \([0-9]*\).*/\1/p' 04/Day04/Input.lean)
echo "   part 1   C: $c1   Lean (input_answer): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
echo "   part 2   C: $c2   Lean (part2): $l2   $([ -n "$l2" ] && [ "$c2" = "$l2" ] && echo agree || echo DIFFER)"
echo; echo "== done $(date)"
