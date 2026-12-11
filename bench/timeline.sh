#!/bin/bash
# AI-assisted (Claude), human review required.
# bench/timeline.sh: where the time of a whole run goes, step by step: the IO steps (start: exec and dynamic
# loader; open; read; write; exit) and the pure ones (init, part 1, part 2), as a timeline.
#
#   bash bench/timeline.sh                          every day's best (repo_best_frozen, else repo_best)
#   bash bench/timeline.sh 07 bench/day03/solutions/ref.c --runs 50
#   bash bench/timeline.sh --no-lines                 without the assembly line ranges (faster)
#
# Each solution runs RUNS times (default 30) as a fresh process that solves the puzzle input end to end; the
# medians of each step, its page faults (first touches of memory) and the same parts warm (the benchmark's
# measure) go to .lake/tmp/bench/timeline/timeline.tsv, and bench/timeline.py draws them:
# .lake/tmp/bench/timeline/timeline.svg (copy it to bench/ to keep it).
#
# Unless --no-lines: the assembly lines that init, part 1 and part 2 run, from a second build with every line
# counted (bench/asmcount.py, as bench/profile.sh): init alone (part 1, 0 calls), then each part CALLS times
# (20) less init's counts. Per function, its file, instructions per call and the lines that ran go to
# timeline_lines.tsv, and the timeline shows each block's main functions with their line ranges.
cd "$(dirname "$0")/.." || exit 1
. bench/env.sh
runs=30; calls=20; lines=1; args=()
while [ $# -gt 0 ]; do case "$1" in --runs) runs=$2; shift ;; --calls) calls=$2; shift ;; --no-lines) lines=0 ;; *) args+=("$1") ;; esac; shift; done
sols=()
pick() { if [ -f "bench/day$1/solutions/repo_best_frozen.c" ] && [ -n "$(directive bench/day$1/solutions/repo_best_frozen.c bench-sources-$plat)" ]; then
           echo "bench/day$1/solutions/repo_best_frozen.c"; else echo "bench/day$1/solutions/repo_best.c"; fi; }
if [ ${#args[@]} -eq 0 ]; then for d in bench/day*; do sols+=("$(pick "${d#bench/day}")"); done
else for a in "${args[@]}"; do if [ -f "$a" ]; then sols+=("$a"); else sols+=("$(pick "$a")"); fi; done; fi
out=.lake/tmp/bench/timeline
mkdir -p "$out"
tsv="$out/timeline.tsv"
printf 'day\tsolution\tstep\tkind\tmedian_ns\tp10_ns\tp90_ns\tpage_faults\n' > "$tsv"
ltsv="$out/timeline_lines.tsv"
printf 'day\tsolution\tstep\tfile\tfunction\tinstructions_per_call\tshare\tfirst\tlast\tranges\n' > "$ltsv"
for s in "${sols[@]}"; do
  day=$(basename "$(dirname "$(dirname "$s")")"); name=$(basename "$s" .c)
  bin="$out/$day-$name"
  build "$s" "$bin" || { echo "BUILD FAILED or skipped: $s"; continue; }
  echo "== $day $name"
  "$bin" "bench/$day/answers.tsv" --timeline "$runs" | tee "$bin.txt" | sed -n '2,$p' | sed 's/^/   /'
  sed -n '2,$p' "$bin.txt" | sed "s/^/${day#day}\t$name\t/" >> "$tsv"
  if [ $lines = 1 ]; then
    w="$bin.counted"; rm -rf "$w" 2>/dev/null; mkdir -p "$w"
    if build_counted "$s" "$w" > "$w/log" 2>&1; then
      a="bench/$day/answers.tsv"
      ASMCOUNT_OUT="$w/init.txt" "$w/bin" "$a" --profile 1 0 > /dev/null &&
      ASMCOUNT_OUT="$w/part1.txt" "$w/bin" "$a" --profile 1 "$calls" > /dev/null &&
      ASMCOUNT_OUT="$w/part2.txt" "$w/bin" "$a" --profile 2 "$calls" > /dev/null &&
      python3 bench/asmcount.py ranges "$w/init.txt" 1 "$w/init.tsv" "${maps[@]}" &&
      python3 bench/asmcount.py ranges "$w/part1.txt" "$calls" "$w/part1.tsv" "${maps[@]}" --minus "$w/init.txt" &&
      python3 bench/asmcount.py ranges "$w/part2.txt" "$calls" "$w/part2.tsv" "${maps[@]}" --minus "$w/init.txt" ||
        echo "   (line counts failed: $w)"
      for p in init part1 part2; do
        step=$p; [ $p = part1 ] && step="part 1"; [ $p = part2 ] && step="part 2"
        [ -f "$w/$p.tsv" ] && sed -n '2,$p' "$w/$p.tsv" | sed "s/^/${day#day}\t$name\t$step\t/" >> "$ltsv"
      done
      echo "   lines: $(sed -n '2p' "$w/part1.tsv" 2>/dev/null | cut -f1,2,5,6 | tr '\t' ' ') (part 1's main function)"
    else
      echo "   (no line counts: $(tail -1 "$w/log"))"
    fi
  fi
done
python3 bench/timeline.py "$tsv" "$out/timeline.svg" --lines "$ltsv" --title "A whole run, step by step: $cpu ($plat)"
