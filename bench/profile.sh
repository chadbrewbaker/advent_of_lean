#!/bin/bash
# AI-assisted (Claude), human review required.
# bench/profile.sh: how many times each line of a solution's assembly runs, per call (gcov / gprof -l for
# assembly). Works on the frozen assembly, on hand-written .S files, and on C solutions (compiled to
# assembly first with the flags of run.sh).
#
#   bash bench/profile.sh bench/day07/solutions/repo_best_frozen.c            part 1, 1000 calls
#   bash bench/profile.sh bench/day07/solutions/repo_best_frozen.c --part 2 --calls 200 --top 40
#
# Every source is instrumented by bench/asmcount.py (a counter at the start of each basic block, changing no
# register and no flag), linked with the harness, run CALLS times on the day's puzzle input (each answer
# checked), and reported: instructions per call, by function, the hottest lines, every file annotated
# with its counts, and a flame graph (flame.svg: exact instruction counts, callers split by call counts as
# gprof does, a function's own instructions as leaves by line), all in .lake/tmp/bench/profile/<day>-<solution>/. Counts are exact; the instrumented build is
# slow (it is not for timing).
cd "$(dirname "$0")/.." || exit 1
. bench/env.sh
s=$1; shift
part=1; calls=1000; top=25
while [ $# -gt 0 ]; do
  case "$1" in --part) part=$2; shift ;; --calls) calls=$2; shift ;; --top) top=$2; shift ;; esac; shift
done
[ -f "$s" ] || { echo "usage: bash bench/profile.sh SOLUTION.c [--part 1|2] [--calls N] [--top N]"; exit 2; }
dir=$(dirname "$s"); day=$(basename "$(dirname "$dir")"); name=$(basename "$s" .c)
work=.lake/tmp/bench/profile/$day-$name
rm -rf "$work" 2>/dev/null; mkdir -p "$work"

build_counted "$s" "$work" || exit 1
ASMCOUNT_OUT="$work/counts.txt" "$work/bin" "bench/$day/answers.tsv" --profile "$part" "$calls" || exit 1
python3 bench/asmcount.py report "$work/counts.txt" "$calls" "${maps[@]}" --top "$top" --annotate "$work"
python3 bench/asmcount.py flame "$work/counts.txt" "$calls" "$work/flame.folded" "${maps[@]}" &&
  python3 bench/flamegraph.py "$work/flame.folded" "$work/flame.svg" \
    --title "Day ${day#day}, part $part: $name ($plat)" --unit "instructions per call"
