#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 3: benchmark the plain C loops and the fast versions (03/perf/day03_fast.c: portable tables, NEON on ARM,
# AVX-512 on x86) at -O3, after testing every version against the plain loops; then the instruction probe on x86.
# Runs on macOS (double-click or from a terminal) and on Linux (bash 03/perf/run_bench.command).
# Writes 03/perf/results_bench_<OS>_<arch>.txt. Installs nothing.
cd "$(dirname "$0")/../.." || exit 1
out="03/perf/results_bench_$(uname -s)_$(uname -m).txt"
exec > >(tee "$out") 2>&1
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null)
[ -n "$cpu" ] || cpu="$(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1), $(nproc) cores visible"
echo "== Day 3 benchmarks: $cpu, $(uname -srm), $(date)"
echo "cc: $(cc --version | head -1)"
mkdir -p .lake/tmp
if [ "$(uname -m)" = x86_64 ]; then flags="-O3 -march=native"; else flags="-O3"; fi
cc $flags -std=c11 -o .lake/tmp/day03_fast 03/perf/day03_fast.c || exit 1
for i in 1 2 3; do echo; echo "== run $i"; .lake/tmp/day03_fast 03/input.txt || exit 1; done
if [ "$(uname -m)" = x86_64 ]; then
  echo; echo "== AVX-512 probe (03/perf/probes/x86pop.c)"
  cc -O2 -march=native -o .lake/tmp/x86pop 03/perf/probes/x86pop.c && .lake/tmp/x86pop
fi
echo; echo "== done $(date)"
