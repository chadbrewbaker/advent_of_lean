#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 1 speed on the M2: counter-based timings of four C implementations, machine
# microbenchmarks (vector/scalar loads, stores, histogram increments), llvm-mca's static model of
# the hot loop, and whole-process times against an empty program. Writes results_perf.txt.
cd "$(dirname "$0")" || exit 1
exec > >(tee results_perf.txt) 2>&1
echo "== Day 1 speed, $(sysctl -n machdep.cpu.brand_string), P-core max $(sysctl -n hw.perflevel0.cpufrequency_max 2>/dev/null) Hz, $(date)"
mkdir -p build
CF="-O3 -mcpu=apple-m2"; cc $CF -c -x c /dev/null -o /dev/null 2>/dev/null || CF="-O3 -mcpu=native"
echo "cc $CF ($(cc --version | head -1))"
cc $CF day01_perf.c -o build/day01_perf && cc -O2 empty.c -o build/empty || exit 1

echo; echo "== 1. implementations and machine microbenchmarks (hardware counters, min of 9 repeats)"
./build/day01_perf ../input.txt 20000

echo; echo "== 2. llvm-mca (static model) for the NEON loop: 8 IDs per iteration"
LLVM=$(ls -d /opt/homebrew/opt/llvm/bin 2>/dev/null)
if [ -n "$LLVM" ]; then
  "$LLVM/clang" $CF -DMCA -S day01_perf.c -o build/mca.s 2>/dev/null && \
  "$LLVM/llvm-mca" -mcpu=apple-m2 -iterations=100 build/mca.s 2>&1 | grep -E "^\[|Iterations|Instructions|Total Cycles|Total uOps|Dispatch Width|uOps Per Cycle|IPC|Block RThroughput|warning" | head -14
else echo "   (Homebrew LLVM not found)"; fi

echo; echo "== 3. whole process (startup included), mean of 200 runs"
t() { python3 - "$@" <<'PY'
import subprocess, sys, time
cmd = sys.argv[1:]; best = []
for r in range(5):
    t0 = time.perf_counter_ns()
    for i in range(40): subprocess.run(cmd, stdout=subprocess.DEVNULL)
    best.append((time.perf_counter_ns() - t0) / 40 / 1000)
print(f"   {min(best):8.0f} µs (best of 5×40)   {' '.join(cmd)}")
PY
}
t ./build/empty
t ./build/day01_perf ../input.txt 1 answer
[ -x ../../.lake/build/bin/day01 ] && t ../../.lake/build/bin/day01 ../input.txt 0
echo; echo "== done $(date)"
