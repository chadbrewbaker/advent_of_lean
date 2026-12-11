#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 8 parts 1 and 2 on the Mac: build and check the Lean spec with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, check that the input in the Lean file is 08/input.txt, then build and run the C solution
# and compare its answers with the ones the kernel checked.
# Writes 08/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "08/results_mac.txt") 2>&1
echo "== Day 8 on $(sysctl -n machdep.cpu.brand_string 2>/dev/null || uname -m), $(sw_vers -productVersion 2>/dev/null || uname -sr), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build Day08 (specs, examples, the input's answers)"
s=$(date +%s); lake build Day08 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: at most propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms08.lean <<'EOF2'
import Day08
open Day08
#print axioms answer_unique
#print axioms ex_extend
#print axioms ex_answer
#print axioms part1
#print axioms part1_unique
#print axioms walk_sound
#print axioms answer_of_check
#print axioms ex_answer2
#print axioms part2
#print axioms part2_unique
#print axioms Roofline.p1_issue_floor_measured
#print axioms Roofline.p2_issue_floor_measured
EOF2
lake env lean .lake/tmp/axioms08.lean
echo "   sorry/admit/native_decide in sources: $(cat 08/Day08.lean 08/Day08/*.lean | grep -cE '\bsorry\b|\badmit\b|native_decide')"

echo; echo "== 3. the input in 08/Day08/Input.lean is 08/input.txt"
printf 'import Day08\nopen Day08\n#eval IO.print render\n' > .lake/tmp/render08.lean
lake env lean .lake/tmp/render08.lean > .lake/tmp/render08.out
if [ "$(tr -d '\r' < 08/input.txt)" = "$(cat .lake/tmp/render08.out)" ]; then echo "   same"; else echo "   MISMATCH"; fi

echo; echo "== 4. C solution"
cc -O2 -Wall -Wextra -std=c11 08/day08.c -o .lake/tmp/day08 || exit 1
out=$(./.lake/tmp/day08 08/input.txt) || exit 1
echo "$out" | sed 's/^/   /'
c1=$(echo "$out" | sed -n 's/^part 1: \([a-z]*\).*/\1/p')
l1=$(sed -n 's/^theorem part1 : Answer seed start len "\([a-z]*\)".toList.*/\1/p' 08/Day08/Part1.lean)
echo "   part 1   C: $c1   Lean (part1): $l1   $([ -n "$l1" ] && [ "$c1" = "$l1" ] && echo agree || echo DIFFER)"
c2=$(echo "$out" | sed -n 's/^part 2: \([a-z]*\).*/\1/p')
l2=$(sed -n 's/^theorem part2 : Answer2 seed start len "\([a-z]*\)".toList.*/\1/p' 08/Day08/Part2.lean)
echo "   part 2   C: $c2   Lean (part2): $l2   $([ -n "$l2" ] && [ "$c2" = "$l2" ] && echo agree || echo DIFFER)"
echo; echo "== done $(date)"
