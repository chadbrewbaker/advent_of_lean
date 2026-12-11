#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 11 parts 1 and 2 on the Mac: build and check the Lean spec with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, check that the program in the Lean file is 11/input.txt, then build and run the C solution
# and compare its answer with the one the kernel checked.
# Writes 11/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "11/results_mac.txt") 2>&1
echo "== Day 11 on $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m), $(sw_vers -productVersion 2>/dev/null || uname -sr), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day11 (spec, examples, both answers; part 2 is 98 kernel runs, several minutes)"
s=$(date +%s); lake build Day11 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms11.lean <<'EOF2'
import Day11
open Day11
#print axioms answer_unique
#print axioms run_append
#print axioms sub_sub
#print axioms ex_ops
#print axioms ex_guard_twice
#print axioms ex_answer
#print axioms part1
#print axioms part1_unique
#print axioms answer2_unique
#print axioms mem_preRun
#print axioms answer2_of_pieces
#print axioms ex2_answer
#print axioms ex2_ids
#print axioms part2
#print axioms part2_unique
EOF2
lake env lean .lake/tmp/axioms11.lean
echo "   sorry/admit/native_decide in sources: $(cat 11/Day11.lean 11/Day11/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide')"

echo; echo "== 3. the program in 11/Day11/Data.lean is 11/input.txt"
printf 'import Day11\nopen Day11\n#eval IO.print render\n' > .lake/tmp/render11.lean
lake env lean .lake/tmp/render11.lean > .lake/tmp/render11.out
if [ "$(tr -d '\r' < 11/input.txt)" = "$(cat .lake/tmp/render11.out)" ]; then echo "   same"; else echo "   MISMATCH"; fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 11/day11.c -o .lake/tmp/day11 || exit 1
grep '^acc = ' 11/problem1.txt | tail -n +3 > .lake/tmp/ex11.txt
echo "   example (expected 3545 and 40): $(./.lake/tmp/day11 .lake/tmp/ex11.txt | tr '\n' ' ')"
out=$(./.lake/tmp/day11 11/input.txt) || exit 1
echo "$out" | sed 's/^/   /'
c1=$(echo "$out" | sed -n 's/^part 1: \(-\{0,1\}[0-9]*\).*/\1/p')
l1=$(sed -n 's/^theorem part1 : Answer input \([0-9-]*\).*/\1/p' 11/Day11/Part1.lean)
echo "   part 1   C: $c1   Lean (part1): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
c2=$(echo "$out" | sed -n 's/^part 2: \([0-9]*\).*/\1/p')
l2=$(sed -n 's/^theorem part2 : Answer2 input \([0-9]*\).*/\1/p' 11/Day11/Part2.lean)
echo "   part 2   C: $c2   Lean (part2): $l2   $([ -n "$l2" ] && [ "$c2" = "$l2" ] && echo agree || echo DIFFER)"
echo; echo "== 5. the cuts and counts in Pieces.lean (check/cuts.py; the kernel re-checks them anyway)"
python3 11/check/cuts.py 11/input.txt | sed 's/^/   /' | cut -c1-110
echo; echo "== done $(date)"
