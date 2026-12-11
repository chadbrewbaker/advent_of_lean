#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 9 parts 1 and 2 on the Mac: build and check the Lean spec with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, check that the input in the Lean file is 09/input.txt, then build and run the C solution
# and compare its answers with the ones the kernel checked.
# Writes 09/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "09/results_mac.txt") 2>&1
echo "== Day 9 on $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m), $(sw_vers -productVersion 2>/dev/null || uname -sr), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day09 (specs, certificate checkers, examples, the input's answers)"
s=$(date +%s); lake build Day09 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms09.lean <<'EOF2'
import Day09
open Day09
#print axioms answer_unique
#print axioms shape_unique
#print axioms closed_sound
#print axioms ranked_sound
#print axioms answer_of_cert
#print axioms ex1_answer
#print axioms ex2_answer
#print axioms ex3_answer
#print axioms ex1_board
#print axioms part1
#print axioms part1_unique
#print axioms derived2_sound
#print axioms answer2_of_cert
#print axioms ex1_answer2
#print axioms ex3_answer2
#print axioms ex1_board2
#print axioms part2
#print axioms part2_unique
EOF2
lake env lean .lake/tmp/axioms09.lean
echo "   sorry/admit/native_decide in sources: $(cat 09/Day09.lean 09/Day09/*.lean 09/Day09/Rows/*.lean 09/Day09/Rows2/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide')"

echo; echo "== 3. the input in 09/Day09/Data.lean is 09/input.txt"
printf 'import Day09\nopen Day09\n#eval IO.print render\n' > .lake/tmp/render09.lean
lake env lean .lake/tmp/render09.lean > .lake/tmp/render09.out
if [ "$(tr -d '\r' < 09/input.txt)" = "$(cat .lake/tmp/render09.out)" ]; then echo "   same"; else echo "   MISMATCH"; fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 09/day09.c -o .lake/tmp/day09 || exit 1
out=$(./.lake/tmp/day09 09/input.txt) || exit 1
echo "$out" | sed 's/^/   /'
c1=$(echo "$out" | sed -n 's/^part 1: \([0-9]*\).*/\1/p')
l1=$(sed -n 's/^theorem part1 : Answer inputGrid \([0-9]*\) .*/\1/p' 09/Day09/Part1.lean)
echo "   part 1   C: $c1   Lean (part1): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
c2=$(echo "$out" | sed -n 's/^part 2: \([0-9]*\).*/\1/p')
l2=$(sed -n 's/^theorem part2 : Answer2 inputGrid \([0-9]*\) .*/\1/p' 09/Day09/Part2.lean)
echo "   part 2   C: $c2   Lean (part2): $l2   $([ -n "$l2" ] && [ "$c2" = "$l2" ] && echo agree || echo DIFFER)"
echo; echo "== done $(date)"
