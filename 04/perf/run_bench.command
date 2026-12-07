#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 4: test and benchmark the plain C loops, the fast C versions (04/perf/day04_fast.c) and the assembly
# (04/asm/day04_<isa>.S) at -O3: random documents, then every line of 1..8 cells, then three timed runs. Also
# writes the loop trip counts (the COUNT build) and the disassembly that costkit floorgen reads for the floors.
# Runs on macOS (double-click or from a terminal) and on Linux (bash 04/perf/run_bench.command).
# Writes 04/perf/results_bench_<OS>_<arch>.txt and 04/perf/day04_fast_<OS>_<arch>.dis. Installs nothing.
cd "$(dirname "$0")/../.." || exit 1
tag="$(uname -s)_$(uname -m)"
out="04/perf/results_bench_$tag.txt"
exec > >(tee "$out") 2>&1
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null)
[ -n "$cpu" ] || cpu="$(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1), $(nproc) cores visible"
echo "== Day 4 benchmarks: $cpu, $(uname -srm), $(date)"
echo "cc: $(cc --version | head -1)"
mkdir -p .lake/tmp
if [ "$(uname -m)" = x86_64 ]; then flags="-O3 -march=native"; asm=04/asm/day04_x86_64.S; else flags="-O3"; asm=04/asm/day04_aarch64.S; fi
cc $flags -std=c11 -DCOUNT -o .lake/tmp/day04_count 04/perf/day04_fast.c || exit 1
.lake/tmp/day04_count 04/input.txt || exit 1
cc $flags -std=c11 -c -o .lake/tmp/day04_fast.o 04/perf/day04_fast.c && objdump -d --no-show-raw-insn .lake/tmp/day04_fast.o > "04/perf/day04_fast_$tag.dis"
cc -c -o .lake/tmp/day04_asm.o "$asm" && objdump -d --no-show-raw-insn .lake/tmp/day04_asm.o > "04/perf/day04_asm_$tag.dis"
cc $flags -std=c11 -DD4ASM -o .lake/tmp/day04_fast 04/perf/day04_fast.c "$asm" || exit 1
echo; echo "== every line of 1..8 cells"
.lake/tmp/day04_fast 04/input.txt --exhaustive | tail -1 || exit 1
for i in 1 2 3; do echo; echo "== run $i"; .lake/tmp/day04_fast 04/input.txt || exit 1; done
echo; echo "== done $(date)"
