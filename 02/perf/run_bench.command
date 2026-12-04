#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 2: benchmark the v0 C solution (02/day02.c) on this machine with cc -O2 and -O3 (plain flags, the
# "traditional" build), then the fast versions (02/perf/day02_fast.c: v1 scalar one pass, the NEON kernels on ARM, the
# AVX2/AVX-512 kernels on x86) at -O3. Runs on macOS (double-click or from a terminal) and on Linux (bash 02/perf/run_bench.command).
# Writes 02/perf/results_bench_<OS>.txt. Installs nothing.
cd "$(dirname "$0")/../.." || exit 1
out="02/perf/results_bench_$(uname -s).txt"
exec > >(tee "$out") 2>&1
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null)
[ -n "$cpu" ] || cpu="$(lscpu 2>/dev/null | sed -n 's/^Vendor ID: *//p' | head -1) CPU, $(nproc) cores visible (Linux VM?)"
echo "== Day 2 v0 benchmarks: $cpu, $(uname -srm), $(date)"
echo "cc: $(cc --version | head -1)"
mkdir -p .lake/tmp
for O in -O2 -O3; do
  cc $O -std=c11 -o .lake/tmp/day02_v0 02/day02.c || exit 1
  cc $O -std=c11 -o .lake/tmp/bench_v0 02/perf/bench_v0.c || exit 1
  echo; echo "== cc $O"
  .lake/tmp/bench_v0 02/input.txt .lake/tmp/day02_v0 || exit 1
done
if [ "$(uname -m)" = arm64 ] || [ "$(uname -m)" = aarch64 ]; then
  echo; echo "== fast versions, cc -O3 (tests against v0 first)"
  cc -O3 -std=c11 -Wno-unused-function -o .lake/tmp/day02_fast 02/perf/day02_fast.c ||
    cc -O3 -Wno-unused-function -o .lake/tmp/day02_fast 02/perf/day02_fast.c || exit 1
  .lake/tmp/day02_fast 02/input.txt || exit 1
  echo; echo "== instruction width probe (02/perf/probes/width.c)"
  cc -O2 -o .lake/tmp/width 02/perf/probes/width.c && .lake/tmp/width
elif [ "$(uname -m)" = x86_64 ]; then
  echo; echo "== fast versions, cc -O3 -march=native (the AVX-512 kernels need AVX-512 BW/VBMI/VBMI2 and GFNI)"
  cc -O3 -march=native -std=c11 -Wno-unused-function -o .lake/tmp/day02_fast 02/perf/day02_fast.c || exit 1
  .lake/tmp/day02_fast 02/input.txt || exit 1
  echo; echo "== AVX-512 port probe (02/perf/probes/x86ports.c)"
  cc -O2 -march=native -o .lake/tmp/x86ports 02/perf/probes/x86ports.c && .lake/tmp/x86ports
fi
echo; echo "== done $(date)"
