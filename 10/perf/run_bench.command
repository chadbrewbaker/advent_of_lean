#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 10: test and benchmark the fast versions (10/perf/day10_fast.c) at -O3: every version against day10.c's
# method on the input and on the bench's random inputs; then three timed runs. Also writes the disassembly.
# Runs on macOS (double-click or from a terminal) and on Linux (bash 10/perf/run_bench.command).
# Writes 10/perf/results_bench_<OS>_<arch>.txt and 10/perf/day10_fast_<OS>_<arch>.dis. Installs nothing.
cd "$(dirname "$0")/../.." || exit 1
tag="$(uname -s)_$(uname -m)"
out="10/perf/results_bench_$tag.txt"
exec > >(tee "$out") 2>&1
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null)
[ -n "$cpu" ] || cpu="$(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1), $(nproc) cores visible"
echo "== Day 10 benchmarks: $cpu, $(uname -srm), $(date)"
echo "cc: $(cc --version | head -1)"
mkdir -p .lake/tmp
if [ "$(uname -m)" = x86_64 ]; then flags="-O3 -march=native"; else flags="-O3"; fi
cc $flags -std=c11 -D_GNU_SOURCE -D_DARWIN_C_SOURCE -o .lake/tmp/day10_fast 10/perf/day10_fast.c || exit 1
objdump -d --no-show-raw-insn .lake/tmp/day10_fast > "10/perf/day10_fast_$tag.dis" 2>/dev/null
.lake/tmp/day10_fast 10/input.txt 0 0 bench/day10/inputs/*.txt || exit 1
for i in 1 2 3; do echo; echo "== run $i"; .lake/tmp/day10_fast 10/input.txt 0 40 | tail -10 || exit 1; done
echo; echo "== done $(date)"
