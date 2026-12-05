#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 3 (parts 1 and 2) on the Mac: build and check the Lean model with your Lean 4.30 (elan), print the axioms
# the main theorems rest on, check that the input in the Lean file is 03/input.txt, then build and run the
# C solution and compare its answers with the ones the kernel checked.
# Writes 03/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "03/results_mac.txt") 2>&1
echo "== Day 3 on $(sysctl -n machdep.cpu.brand_string), $(sw_vers -productVersion), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day03 (all proofs, including the kernel check of the input)"
s=$(date +%s); lake build Day03 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms03.lean <<'EOF2'
import Day03
open Day03
#print axioms mem_squares
#print axioms squares_nodup
#print axioms answer_spec
#print axioms pop_eq
#print axioms fast_eq
#print axioms input_parse
#print axioms input_facts
#print axioms input_answer
#print axioms ex_one_a
#print axioms ex_two_c
#print axioms ex_five
#print axioms ex_thirty
#print axioms answer_full
#print axioms six_answer_full
#print axioms answer_le_full
#print axioms canonical_exists
#print axioms canonical_unique
#print axioms mem_squares2
#print axioms squares2_nodup
#print axioms answer2_spec
#print axioms answer_le_answer2
#print axioms fast2_eq
#print axioms input_answer2
#print axioms ex2_one_b
#print axioms ex2_six_b
#print axioms ex2_196
#print axioms answer2_full
#print axioms twelve_answer2_full
#print axioms answer2_le_full
#print axioms Day03.Roofline.lower_bound
#print axioms Day03.Roofline.lower_bound2
#print axioms Day03.Roofline.load_floor
#print axioms Day03.Roofline.any_floor_m2
#print axioms Day03.Roofline.any_floor_x86
#print axioms Day03.Roofline.pops_fastM2
#print axioms Day03.Roofline.six_quads
#print axioms Day03.Roofline.quads_input
#print axioms Day03.Roofline.narrow_wide_input
#print axioms Day03.Roofline.iters_input
#print axioms Day03.Roofline.neon_floor
#print axioms Day03.Roofline.neon_floor_simd
#print axioms Day03.Roofline.neon_issue_floor_measured
#print axioms Day03.Roofline.avx512_floor
#print axioms Day03.Roofline.avx512_floor_split
#print axioms Day03.answer2_eq_sweep2
#print axioms Day03.answer_eq_sweep1
#print axioms Day03.Roofline.sweep_work_input
#print axioms Day03.Roofline.neon_v3_floor
#print axioms Day03.Roofline.x86_v3_floor
#print axioms Day03.Roofline.neon_no_one_op_and3
#print axioms Day03.Roofline.ternlog_and3
#print axioms Day03.Optimal.leaves_le
#print axioms Day03.Optimal.any_model_floor
#print axioms Day03.Optimal.v4_work_input
#print axioms Day03.Optimal.v4_floor
#print axioms Day03.Optimal.v4_x86_floor
#print axioms Day03.MemSafety.slotRead_in_array
#print axioms Day03.MemSafety.v3_reads
#print axioms Day03.MemSafety.v4_reads
#print axioms Day03.MemSafety.p1_reads
#print axioms Day03.MemSafety.high_reads
#print axioms Day03.MemSafety.mask_writes
#print axioms Day03.MemSafety.line_writes
EOF2
lake env lean .lake/tmp/axioms03.lean
echo "   sorry/admit/native_decide in sources: $(cat 03/Day03.lean 03/Day03/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide' )"

echo; echo "== 3. the input in 03/Day03/InputData.lean is 03/input.txt"
if [ "$(grep "^  \[" 03/Day03/InputData.lean | tr -cd '#.\n')" = "$(tr -d '\r' < 03/input.txt | sed '/^$/d')" ]; then
  echo "   same map, $(grep -c "^  \[" 03/Day03/InputData.lean) rows"
else
  echo "   MISMATCH: regenerate InputData.lean from input.txt"
fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 03/day03.c -o .lake/tmp/day03 || exit 1
out=$(./.lake/tmp/day03 03/input.txt) || exit 1
c1=$(echo "$out" | sed -n 1p); c2=$(echo "$out" | sed -n 2p)
l1=$(sed -n 's/^theorem input_answer : answer input = \([0-9]*\).*/\1/p' 03/Day03/Input.lean)
l2=$(sed -n 's/^theorem input_answer2 : answer2 input = \([0-9]*\).*/\1/p' 03/Day03/Part2Input.lean)
echo "   part 1   C: $c1   Lean (input_answer): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
echo "   part 2   C: $c2   Lean (input_answer2): $l2   $([ -n "$l2" ] && [ "$c2" = "$l2" ] && echo agree || echo DIFFER)"
echo; echo "== done $(date)"
