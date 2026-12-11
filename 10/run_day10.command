#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 10 parts 1 and 2 on the Mac: build and check the Lean spec with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, check that the input in the Lean file is 10/input.txt, then build and run the C solution
# and compare its answer with the one the kernel checked.
# Writes 10/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "10/results_mac.txt") 2>&1
echo "== Day 10 on $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m), $(sw_vers -productVersion 2>/dev/null || uname -sr), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day10 (spec, certificate checker, examples, the input's answer)"
s=$(date +%s); lake build Day10 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms10.lean <<'EOF2'
import Day10
open Day10
#print axioms minMoves_unique
#print axioms answer_unique
#print axioms minMoves_of_labels
#print axioms minMoves_of_cert
#print axioms ex_answer
#print axioms part1
#print axioms part1_unique
#print axioms answer2_unique
#print axioms ex1_word
#print axioms ex1_after5
EOF2
lake env lean .lake/tmp/axioms10.lean
echo "   sorry/admit/native_decide in sources: $(cat 10/Day10.lean 10/Day10/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide')"

echo; echo "== 3. the input in 10/Day10/Data.lean is 10/input.txt"
printf 'import Day10\nopen Day10\n#eval IO.print render\n' > .lake/tmp/render10.lean
lake env lean .lake/tmp/render10.lean > .lake/tmp/render10.out
if [ "$(tr -d '\r' < 10/input.txt | sed -e :a -e '/^\n*$/{$d;N;ba' -e '}')" = "$(cat .lake/tmp/render10.out)" ]; then echo "   same"; else echo "   MISMATCH"; fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 10/day10.c -o .lake/tmp/day10 || exit 1
out=$(./.lake/tmp/day10 10/input.txt) || exit 1
echo "$out" | sed 's/^/   /'
c1=$(echo "$out" | sed -n 's/^part 1: \([0-9]*\).*/\1/p')
l1=$(sed -n 's/^theorem part1 : Answer inputRegions \([0-9]*\).*/\1/p' 10/Day10/Part1.lean)
echo "   part 1   C: $c1   Lean (part1): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
c2=$(echo "$out" | sed -n 's/^part 2: \([0-9]*\).*/\1/p')
echo "   part 2   C: $c2   (Lean: spec and the examples' sequences; the minimum itself is the C search's)"
echo; echo "== done $(date)"
