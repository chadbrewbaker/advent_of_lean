#!/bin/bash
# AI-assisted (Claude), human review required.
# bench/run.sh: check and time solutions, every day or some.
#
#   bash bench/run.sh                      every solution of every day
#   bash bench/run.sh 07                   every solution of day 7
#   bash bench/run.sh bench/day07/solutions/mine.c    one solution
#   bash bench/run.sh --check [...]        answers only (what CI runs)
#   bash bench/run.sh --answers 07         add every bench/day07/inputs/*.txt missing from answers.tsv, with
#                                          the answers of bench/day07/solutions/ref.c
#
# Each solution is built with the harness (bench/harness.c) at -O3 (x86-64: -march=native; AArch64:
# -mcpu=apple-m2, else -march=armv8.4-a), checked on every input in bench/dayNN/answers.tsv, then timed.
# Timings are appended to bench/results/<machine>.tsv; python3 bench/leaderboard.py turns those into
# bench/LEADERBOARD.md. Installs nothing.
cd "$(dirname "$0")/.." || exit 1
check=""
answers=""
args=()
for a in "$@"; do
  case "$a" in --check) check="--check" ;; --answers) answers=1 ;; *) args+=("$a") ;; esac
done

. bench/env.sh
mkdir -p bench/results .lake/tmp/bench
results="bench/results/$machine.tsv"
[ -f "$results" ] || printf 'day\tsolution\tauthor\tpart\tns\tcycles\tfresh_cycles\tinstructions\tghz\tlabel\n' > "$results"
commit=$(git rev-parse --short HEAD 2>/dev/null || echo none)
label="$(date +%Y-%m-%d) $commit $($cc --version 2>/dev/null | head -1 | cut -c1-40)"

if [ -n "$answers" ]; then
  for d in "${args[@]}"; do
    tsv=bench/day$d/answers.tsv
    build bench/day$d/solutions/ref.c .lake/tmp/bench/ref$d || { echo "BUILD FAILED: ref of day $d"; exit 1; }
    new=()
    for f in bench/day$d/inputs/*.txt; do grep -q "^$f	" "$tsv" || new+=("$f"); done
    [ ${#new[@]} -eq 0 ] && { echo "day $d: nothing new"; continue; }
    .lake/tmp/bench/ref$d --solve "${new[@]}" | tee -a "$tsv"
  done
  exit 0
fi

sols=()
if [ ${#args[@]} -eq 0 ]; then sols=(bench/day*/solutions/*.c)
else
  for a in "${args[@]}"; do
    if [ -f "$a" ]; then sols+=("$a")
    elif [ -d "bench/day$a/solutions" ]; then sols+=(bench/day$a/solutions/*.c)
    else echo "no such day or file: $a"; exit 2; fi
  done
fi

echo "== $cpu, $(uname -srm), $cc $base"
fail=0
for s in "${sols[@]}"; do
  day=$(basename "$(dirname "$(dirname "$s")")")
  bin=.lake/tmp/bench/$day-$(basename "$s" .c)
  build "$s" "$bin"; r=$?
  if [ $r = 3 ]; then echo "skipped: $s ($(cat "$bin.log"))"; continue; fi
  if [ $r != 0 ]; then echo "BUILD FAILED: $s (see $bin.log)"; fail=1; continue; fi
  "$bin" "bench/$day/answers.tsv" $check --results "$results" --label "$label" || fail=1
done
[ -z "$check" ] && echo "== results appended to $results (python3 bench/leaderboard.py to update bench/LEADERBOARD.md)"
exit $fail
