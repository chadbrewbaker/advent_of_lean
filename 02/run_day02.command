#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 2 (parts 1 and 2) on the Mac: build and check the Lean model with your Lean 4.30 (elan), print the axioms
# the main theorems rest on, check that the input in the Lean file is 02/input.txt, then build and run the
# C solution and compare its answers with the ones the kernel checked.
# Writes 02/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "02/results_mac.txt") 2>&1
echo "== Day 2 on $(sysctl -n machdep.cpu.brand_string), $(sw_vers -productVersion), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day02 (all proofs, including the kernel check of the input)"
s=$(date +%s); lake build Day02 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms02.lean <<'EOF'
import Day02
open Day02
#print axioms trip_iff
#print axioms input_answer
#print axioms input_trip
#print axioms solve_eq
#print axioms answer_closed
#print axioms example_obbvb
#print axioms Greedy.unique
#print axioms part2_iff
#print axioms answer2_closed
#print axioms input_answer2
#print axioms example2_roygbv3
#print axioms lower_bound_both
#print axioms fused_eq
#print axioms fusedDT_optimal
#print axioms input_fused
#print axioms kmap_le_iff
#print axioms lanes_mod
#print axioms Day02.Roofline.roofline_input
#print axioms Day02.Roofline.kernel_floor_input
#print axioms hLaps_eq
#print axioms answer2_of_orange
#print axioms input_v3
#print axioms Day02.Roofline.kernel3_floor_input
#print axioms Day02.Limits.symmetric_no
#print axioms Day02.Limits.separable_no
#print axioms Day02.Limits.product_no
#print axioms Day02.Limits.rows_distinct
#print axioms answer_two_regions
#print axioms pack_sub
#print axioms Day02.Roofline.hybrid_floor
#print axioms Day02.Roofline.issue_floors_measured
#print axioms Day02.X86.gf_rot
#print axioms Day02.X86.vb_rot
#print axioms Day02.X86.x6prev_eq
#print axioms Day02.X86.blockLaps_eq
#print axioms Day02.X86.answer_rLaps
#print axioms Day02.X86.input_floors
#print axioms Day02.X86.x7prev_eq
#print axioms Day02.X86.ternlog_cannot_count
#print axioms Day02.X86.aligned_floor
#print axioms Day02.Safety.sound
#print axioms Day02.Safety.ArmV1.solve_v1_safe
#print axioms Day02.Safety.ArmV2.solve_v2_safe
#print axioms Day02.Safety.ArmV3.solve_v3_safe
#print axioms Day02.Safety.ArmV4.solve_v4_safe
#print axioms Day02.Safety.X86V1.solve_v1_safe
#print axioms Day02.Safety.X86X1.solve_x1_safe
#print axioms Day02.Safety.X86X2.solve_x2_safe
#print axioms Day02.Safety.X86X3.solve_x3_safe
#print axioms Day02.Safety.X86X4.solve_x4_safe
#print axioms Day02.Safety.X86X5.solve_x5_safe
#print axioms Day02.Safety.X86X6.solve_x6_safe
#print axioms Day02.Safety.X86X7.solve_x7_safe
#print axioms Day02.Safety.X86X8.solve_x8_safe
EOF
lake env lean .lake/tmp/axioms02.lean
echo "   sorry/admit/native_decide in sources: $(cat 02/Day02.lean 02/Day02/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide' )"

echo; echo "== 3. the input in 02/Day02/InputData.lean is 02/input.txt"
if [ "$(grep "^  '" 02/Day02/InputData.lean | tr -cd 'roygbv')" = "$(tr -d ' \t\r\n' < 02/input.txt)" ]; then
  echo "   same 1020 letters"
else
  echo "   MISMATCH: regenerate InputData.lean from input.txt"
fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 02/day02.c -o .lake/tmp/day02 || exit 1
out=$(./.lake/tmp/day02 02/input.txt) || exit 1
c1=$(echo "$out" | sed -n 1p); c2=$(echo "$out" | sed -n 2p)
l1=$(sed -n 's/^theorem input_distance : answer input = \([0-9]*\).*/\1/p' 02/Day02/Input.lean)
l2=$(sed -n 's/^theorem input_answer2_val : answer2 input = \([0-9]*\).*/\1/p' 02/Day02/Part2Input.lean)
echo "   part 1   C: $c1   Lean (input_distance): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
echo "   part 2   C: $c2   Lean (input_answer2_val): $l2   $([ -n "$l2" ] && [ "$c2" = "$l2" ] && echo agree || echo DIFFER)"
echo; echo "== done $(date)"
