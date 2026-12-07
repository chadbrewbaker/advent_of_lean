#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 5: test and benchmark 05/day05.c, the fast C versions (05/perf/day05_fast.c) and the assembly
# (05/asm/day05_<isa>.S) at -O3: every formula on every screen 0..9999 for 300 button sets, every version against
# 05/day05.c on the input and on random button sets, then three timed runs. Also writes the disassembly.
# Runs on macOS (double-click or from a terminal) and on Linux (bash 05/perf/run_bench.command).
# Writes 05/perf/results_bench_<OS>_<arch>.txt and 05/perf/day05_asm_<OS>_<arch>.dis. Installs nothing.
cd "$(dirname "$0")/../.." || exit 1
tag="$(uname -s)_$(uname -m)"
out="05/perf/results_bench_$tag.txt"
exec > >(tee "$out") 2>&1
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null)
[ -n "$cpu" ] || cpu="$(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1), $(nproc) cores visible"
echo "== Day 5 benchmarks: $cpu, $(uname -srm), $(date)"
echo "cc: $(cc --version | head -1)"
mkdir -p .lake/tmp
if [ "$(uname -m)" = x86_64 ]; then flags="-O3 -march=native"; asm=05/asm/day05_x86_64.S; else flags="-O3"; asm=05/asm/day05_aarch64.S; fi
cc -c -o .lake/tmp/day05_asm.o "$asm" && objdump -d --no-show-raw-insn .lake/tmp/day05_asm.o > "05/perf/day05_asm_$tag.dis"
cc $flags -std=c11 -DD5ASM -o .lake/tmp/day05_fast 05/perf/day05_fast.c "$asm" || exit 1
for i in 1 2 3; do echo; echo "== run $i"; .lake/tmp/day05_fast 05/input.txt || exit 1; done
echo; echo "== done $(date)"
