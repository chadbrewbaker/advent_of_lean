#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 7: test and benchmark 07/day07.c and the fast versions (07/perf/day07_fast.c, with the line kernel in
# 07/asm/day07_<isa>.S) at -O3: the kernel against its C twin on every line, every version against
# 07/day07.c on the input and on 1000 random instruction sets, then three timed runs (same input, and fresh:
# rotating through 8 orders of the lines). Also writes the disassembly that costkit floorgen reads.
# Runs on macOS (double-click or from a terminal) and on Linux (bash 07/perf/run_bench.command).
# Writes 07/perf/results_bench_<OS>_<arch>.txt and 07/perf/day07_asm_<OS>_<arch>.dis. Installs nothing.
cd "$(dirname "$0")/../.." || exit 1
tag="$(uname -s)_$(uname -m)"
out="07/perf/results_bench_$tag.txt"
exec > >(tee "$out") 2>&1
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null)
[ -n "$cpu" ] || cpu="$(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1), $(nproc) cores visible"
echo "== Day 7 benchmarks: $cpu, $(uname -srm), $(date)"
echo "cc: $(cc --version | head -1)"
mkdir -p .lake/tmp
if [ "$(uname -m)" = x86_64 ]; then flags="-O3 -march=native"; asm=07/asm/day07_x86_64.S; else flags="-O3"; asm=07/asm/day07_aarch64.S; fi
cc -c -o .lake/tmp/day07_asm.o "$asm" && objdump -d --no-show-raw-insn .lake/tmp/day07_asm.o > "07/perf/day07_asm_$tag.dis"
cc $flags -std=c11 -DD7ASM -DCOUNT -o .lake/tmp/day07_count 07/perf/day07_fast.c "$asm" || exit 1
.lake/tmp/day07_count 07/input.txt 0 | grep -E "^count" || exit 1
cc $flags -std=c11 -DD7ASM -o .lake/tmp/day07_fast 07/perf/day07_fast.c "$asm" || exit 1
.lake/tmp/day07_fast 07/input.txt 1000 | head -4 || exit 1
for i in 1 2 3; do echo; echo "== run $i"; .lake/tmp/day07_fast 07/input.txt 0 | tail -19 || exit 1; done
echo; echo "== done $(date)"
