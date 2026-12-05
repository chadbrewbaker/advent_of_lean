#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 1 (parts 1 and 2) on the Mac: build and check every proof with your Lean 4.30 (elan), print the axioms the main
# theorems rest on, run the verified executable, and time it against the unverified C baseline.
# Writes 01/results_mac.txt. Installs nothing (elan may fetch the v4.30.0 toolchain if it is missing).
cd "$(dirname "$0")/.." || exit 1
exec > >(tee "01/results_mac.txt") 2>&1
echo "== Day 1 on $(sysctl -n machdep.cpu.brand_string), $(sw_vers -productVersion), $(date)"
export PATH="$HOME/.elan/bin:$PATH"
lean --version || { echo "lean not found on PATH"; exit 1; }

echo; echo "== 1. lake build (all proofs, including the kernel check of the input)"
s=$(date +%s); lake build 2>&1 | grep -vE "^(✔|⣿|trace)" | tail -8; echo "   $(( $(date +%s) - s )) s"

echo; echo "== 2. axioms of the main theorems (expected: propext, Classical.choice, Quot.sound)"
mkdir -p .lake/tmp
cat > .lake/tmp/axioms.lean <<'EOF'
import Day01
open Day01
#print axioms input_answer
#print axioms lower_bound
#print axioms readAll_correct
#print axioms fastSolve_answer
#print axioms input_answer2
#print axioms lower_bound2
#print axioms readAll2_correct
#print axioms fastSolve2_answer
#print axioms Day01.MachineX86.hist_floor_x86_input
#print axioms Day01.MachineX86.asm_floor_input
EOF
lake env lean .lake/tmp/axioms.lean
echo "   sorry/admit/native_decide in sources: $(cat 01/Day01/*.lean 01/Main.lean | grep -cE '\bsorry\b|\badmit\b|native_decide' )"

echo; echo "== 3. verified executable"
./.lake/build/bin/day01 01/input.txt 200000

echo; echo "== 4. unverified C baseline (clang -O3 for this CPU)"
cc -O3 -mcpu=apple-m2 01/bench/ref.c -o .lake/tmp/ref 2>/dev/null || cc -O3 -mcpu=native 01/bench/ref.c -o .lake/tmp/ref
./.lake/tmp/ref 01/input.txt 2000000

echo; echo "== 5. whole-process time (startup included), 100 runs each"
for b in "./.lake/build/bin/day01 01/input.txt 0" "./.lake/tmp/ref 01/input.txt 1"; do
  s=$(python3 -c 'import time;print(time.perf_counter_ns())')
  for i in $(seq 100); do $b > /dev/null; done
  e=$(python3 -c 'import time;print(time.perf_counter_ns())')
  echo "   $(( (e - s) / 100000 )) µs per process: $b"
done
echo; echo "== done $(date)"
