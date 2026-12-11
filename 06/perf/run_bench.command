#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 6: test and benchmark 06/day06.c and the fast versions (06/perf/day06_fast.c) at -O3: every token, every
# window through the lane kernel, every version against 06/day06.c on the input and on 1000 random grid
# manuals, then three timed runs. Also writes the loop trip counts (the COUNT build) and the disassembly that
# costkit floorgen reads for the floors.
# Runs on macOS (double-click or from a terminal) and on Linux (bash 06/perf/run_bench.command).
# Writes 06/perf/results_bench_<OS>_<arch>.txt and 06/perf/day06_fast_<OS>_<arch>.dis. Installs nothing.
cd "$(dirname "$0")/../.." || exit 1
tag="$(uname -s)_$(uname -m)"
out="06/perf/results_bench_$tag.txt"
exec > >(tee "$out") 2>&1
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null)
[ -n "$cpu" ] || cpu="$(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1), $(nproc) cores visible"
echo "== Day 6 benchmarks: $cpu, $(uname -srm), $(date)"
echo "cc: $(cc --version | head -1)"
mkdir -p .lake/tmp
if [ "$(uname -m)" = x86_64 ]; then flags="-O3 -march=native"; else flags="-O3"; fi
cc $flags -std=c11 -DCOUNT -o .lake/tmp/day06_count 06/perf/day06_fast.c || exit 1
.lake/tmp/day06_count 06/input.txt 50 | grep -E "^(count|trips)" || exit 1
cc $flags -std=c11 -c -o .lake/tmp/day06_fast.o 06/perf/day06_fast.c && objdump -d --no-show-raw-insn .lake/tmp/day06_fast.o > "06/perf/day06_fast_$tag.dis"
cc $flags -std=c11 -o .lake/tmp/day06_fast 06/perf/day06_fast.c || exit 1
.lake/tmp/day06_fast 06/input.txt 1000 | head -4 || exit 1
for i in 1 2 3; do echo; echo "== run $i"; .lake/tmp/day06_fast 06/input.txt 0 | tail -9 || exit 1; done
# On the M2: the serialized best build (clang -O3 -mllvm -unroll-count=8, kept as assembly in 06/asm so it needs
# no clang-only flag; 1.3% / 3.4% faster than -O3 on v3, SANTA job 4008). Rebuilt from its own tests first.
ser=06/asm/day06_fast_u8_$tag.s
if [ -f "$ser" ]; then
  if [ "$(shasum -a 256 06/perf/day06_fast.c | cut -c1-16)" != "$(sed -n 's/.*source sha256 \([0-9a-f]*\).*/\1/p' "$ser" | head -1)" ]; then
    echo; echo "== $ser is out of date (day06_fast.c changed): regenerate it, see its header"
  else
    cc -o .lake/tmp/day06_ser "$ser" || exit 1
    echo; echo "== serialized unroll-8 build ($ser)"; .lake/tmp/day06_ser 06/input.txt 1000 | head -4 || exit 1
    for i in 1 2 3; do echo; echo "== serialized run $i"; .lake/tmp/day06_ser 06/input.txt 0 | tail -9 || exit 1; done
  fi
fi
echo; echo "== done $(date)"
