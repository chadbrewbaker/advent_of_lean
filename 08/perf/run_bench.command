#!/bin/bash
# AI-assisted (Claude), human review required.
# Day 8: test and benchmark the fast versions (08/perf/day08_fast.c) at -O3: every version against part 1 built
# letter by letter on the input and on 2000 random seeds, every far reader against v1 at random positions up
# to 2^46; check the closed-form step (08/check/fpstep.c, every interval up to q < 2^51); then three timed
# runs. Also writes the disassembly that costkit floorgen reads.
# Runs on macOS (double-click or from a terminal) and on Linux (bash 08/perf/run_bench.command).
# Writes 08/perf/results_bench_<OS>_<arch>.txt and 08/perf/day08_fast_<OS>_<arch>.dis. Installs nothing.
cd "$(dirname "$0")/../.." || exit 1
tag="$(uname -s)_$(uname -m)"
out="08/perf/results_bench_$tag.txt"
exec > >(tee "$out") 2>&1
cpu=$(sysctl -n machdep.cpu.brand_string 2>/dev/null)
[ -n "$cpu" ] || cpu="$(lscpu 2>/dev/null | sed -n 's/^Model name: *//p' | head -1), $(nproc) cores visible"
echo "== Day 8 benchmarks: $cpu, $(uname -srm), $(date)"
echo "cc: $(cc --version | head -1)"
mkdir -p .lake/tmp
if [ "$(uname -m)" = x86_64 ]; then flags="-O3 -march=native -fno-math-errno"; else flags="-O3 -fno-math-errno"; fi
cc -O2 -std=c11 -o .lake/tmp/fpstep 08/check/fpstep.c -lm && .lake/tmp/fpstep || exit 1
cc $flags -std=c11 -DFUSED -o .lake/tmp/fpstep_fused 08/check/fpstep.c -lm && .lake/tmp/fpstep_fused || exit 1
cc $flags -std=c11 -D_GNU_SOURCE -o .lake/tmp/day08_fast 08/perf/day08_fast.c -lm || exit 1
objdump -d --no-show-raw-insn .lake/tmp/day08_fast > "08/perf/day08_fast_$tag.dis"
.lake/tmp/day08_fast 08/input.txt 2000 | head -10 || exit 1
cc $flags -std=c11 -D_GNU_SOURCE -o .lake/tmp/day08_chain 08/perf/chain.c -lm && .lake/tmp/day08_chain
for i in 1 2 3; do echo; echo "== run $i"; .lake/tmp/day08_fast 08/input.txt 1 | tail -18 || exit 1; done
echo; echo "== done $(date)"
