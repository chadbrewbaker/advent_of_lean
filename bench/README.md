# bench: beat our solutions

AI-assisted (Claude), human review required.

A harness for every day's puzzle: drop in a C file, run one command, and see whether it is right and how fast
it is next to ours. Faster correct solutions are welcome as pull requests. The scores are in
[LEADERBOARD.md](LEADERBOARD.md).

```
bash bench/run.sh                                   # every solution of every day
bash bench/run.sh 07                                # day 7 only
bash bench/run.sh bench/day07/solutions/mine.c      # one solution
bash bench/run.sh --check                           # answers only (what CI runs)
python3 bench/leaderboard.py                        # bench/results/*.tsv -> LEADERBOARD.md
bash bench/freeze.sh 07                             # serialize day 7's repo_best as checked-in assembly
bash bench/freeze.sh --status                       # which frozen files no longer match their sources
bash bench/freeze.sh --status --deep                # ... and, for this platform, whether their assembly changed
bash bench/freeze.sh --refresh                      # re-freeze stale files whose assembly is unchanged
bash bench/profile.sh bench/day07/solutions/repo_best_frozen.c --part 2   # executions of every assembly line
bash bench/timeline.sh                              # where a whole run's time goes: IO vs pure code
```

Needs a C compiler (`cc`, or `CC=clang`), bash and python3. Runs on macOS and Linux, x86-64 and AArch64.
Installs nothing; builds go to `.lake/tmp/bench/`.

## Adding a solution

1. Copy `bench/dayNN/solutions/ref.c` to `bench/dayNN/solutions/<your-name>.c`.
2. Write the two parts against `bench/bench.h`:

   ```c
   #include "../../bench.h"
   static bench_answer part1(const char *text, size_t len) { ...; return BENCH_ANS1(n); }
   static bench_answer part2(const char *text, size_t len) { ...; return BENCH_ANS2(x, y); }
   BENCH_SOLUTION(7, "my-idea", "your-github-name", "one line on the method", NULL, part1, part2);
   ```

   `text` is the input file, byte for byte, 64-byte aligned, with at least 1024 zero bytes after it and 64
   before (SIMD loads past either end are safe). Do not write to it.
3. Assembly or extra files: name them in comments, paths relative to your file (`${ISA}` is `x86_64` or
   `aarch64`):

   ```c
   // bench-sources: mine_${ISA}.S
   // bench-cflags: -DMY_FLAG
   // bench-cflags-x86_64: -mavx512vbmi2
   ```
4. `bash bench/run.sh bench/dayNN/solutions/<your-name>.c`. It must say `correct on N inputs`; it then prints
   the cycles and appends them to `bench/results/<machine>.tsv`.
5. Open a pull request with the solution file and your `bench/results/<machine>.tsv` lines (and
   `python3 bench/leaderboard.py`'s update to LEADERBOARD.md). Say which machine, if it is not in the file name.

## Rules

* **Solve from the text.** No answers, hashes of the input, or tables built from this input in the source.
  Tables that do not depend on the input are fine (build them in `init`, which runs once, untimed).
* **Every call starts over.** Keep nothing from one call to the next: the harness rotates through every
  input of the day (`fresh`), and each must come out right.
* **Every input must pass**, not only the puzzle's: `bench/dayNN/answers.tsv` lists them. Days 1, 6 and 7 have
  reorderings of the input's lines (the answers do not depend on the order); day 7 also has random
  instruction sets (`bench/day07/gen_random.c`); day 9 has random boards (`bench/day09/make_inputs.py`: loops
  around random spanning trees, damaged at random, kept only if part 2's rules repair them completely; widths
  across the 64-, 128- and 192-column word boundaries, one without a final newline). Day 10 has random regions
  (`bench/day10/make_inputs.py`: random mazes, perfect or with loops, 1 to 12 robots each in its own maze, kept
  only if broadcast mode can solve them; one without a final newline). New test inputs are welcome too: put them in
  `bench/dayNN/inputs/` and run `bash bench/run.sh --answers NN`, which adds their answers from `ref.c`.
* **Single thread, portable C11** plus intrinsics or assembly. Keep a fallback where your fast path needs a
  feature (AVX-512, a CPU flag): reviewers and CI may not have it.
* Ties go to the earlier PR; a speedup counts when it shows on the same machine, best of three runs.

## What is measured

For each part: the best of 7 batches of calls (each batch at least 20 ms), per call:

* **same**: the puzzle input again and again. The usual benchmark; the branch predictor learns much of the text.
* **fresh**: every input of the day in turn, so the predictor cannot (only for days with more than one input).

Cycles are the machine's counters on macOS (`proc_pid_rusage`), and time x a measured clock elsewhere (a chain of
dependent adds). Each part is timed on its own, so a solution that computes both parts in one pass is timed in
full for each.

`repo_best.c` in each day wraps the repository's fastest version (`NN/perf/`, `NN/asm/`); `ref.c` the plain
reference (`NN/dayNN.c`). The day's README explains both, and the floors (rooflines) they are measured against.

## Frozen solutions: the assembly, not the compiler

A C solution is only as fast as the compiler that builds it, and compilers (and their versions, and their
flags) differ: the same `repo_best.c` can lose 20% on another machine's compiler. So the best solutions are
also kept **frozen**: `bench/freeze.sh` compiles a solution once, with the flags of `run.sh`, to assembly
(`cc -S`), and checks the result in as `bench/dayNN/frozen/<solution>.<platform>.s`. The stub
`bench/dayNN/solutions/<solution>_frozen.c` names that file per platform, with the hand-written `.S` files the
solution links; `run.sh` then builds it with the assembler alone, so the code that runs is the code in the
repository, byte for byte, whatever compiler the reader has.

* **Per platform.** The assembly is per OS and ISA: `Linux_x86_64`, `Linux_aarch64`, `Darwin_aarch64`. Freeze
  each on its own machine; the stub collects them. A platform with no frozen file is skipped.
* **Per CPU.** Frozen x86-64 code is compiled for the freezing CPU (`-march=native`); its header lists the
  CPU features it may use, and `run.sh` skips it on a CPU without them.
* **Provenance.** Each frozen file's header records the compiler, the flags, the CPU, and the SHA-256 of every
  repository file it was built from. `bash bench/freeze.sh --status` reports the ones whose sources changed
  since: refreeze those (and check the leaderboard still holds).
* **For contributors.** Frozen solutions are welcome in pull requests too: freeze yours on your machine and
  include the `.s`, the stub and your results. A
  source hash is coarse: a comment, or a helper added to a shared header, makes a file stale with the same
  assembly. `--status --deep` recompiles this platform's stale files and compares the assembly (local label
  numbers aside): "assembly: same" or "N lines differ". `--refresh` re-freezes the first kind only.

## Line counts for assembly (gcov / gprof -l for `.s` and `.S`)

`bash bench/profile.sh SOLUTION.c [--part 1|2] [--calls N] [--top N]` reports how many times each line of a
solution's assembly runs per call: the frozen `.s`, the hand-written `.S` files, or, for a C solution, its
assembly from `cc -S` (the flags of `run.sh`). It prints the instructions executed per call, the split by
function (macro bodies are listed as `macro NAME`, summed over every expansion), the hottest lines, and
writes every file annotated `count | line` to `.lake/tmp/bench/profile/<day>-<solution>/`.

How: `bench/asmcount.py` splits the code into basic blocks (a block starts at a branch target label and after
a jump, branch or return) and puts a counter increment at the start of each block, written so that it
changes no register and no flag (x86-64: below the red zone, between `pushfq` and `popfq`; AArch64: `x16`,
`x17` saved on the stack, `add` rather than `adds`). Every instruction of a block runs as often as the block,
so the counts are exact, not sampled. The harness then calls the part CALLS times on the puzzle input and
checks every answer of the instrumented build. Data inside code sections (jump tables, constants) is left
alone; Apple's linker hints (`.loh`) are dropped because counters go between the instructions they pair.
Use it for counts, not times: a counter costs tens of cycles.

**Flame graphs.** The same run writes `flame.svg` (and `flame.folded`, the folded-stack text that
`flamegraph.pl`, speedscope and others read) next to the annotated files. Width is exact instructions per
call. The stacks come from the counts: a direct call (`call`, `bl`, a tail jump to another function) and
each use of an assembler macro is an edge counted by the block it sits in, and a function called from
several places is split between them in proportion to those counts, as gprof does. A function's own
instructions are leaves by line (lines under 1% merged into `self (other lines)`). Click a frame to zoom;
the labels are also in the file, so it reads without JavaScript (on GitHub, say). Calls into code that is
not instrumented (the C library) are not in it.

**Timelines: IO vs pure code.** `bash bench/timeline.sh [DAY|SOLUTION.c ...] [--runs N]` runs each
solution (default: every day's best) N times (30) as a fresh process that does what a command-line
solution does: start (exec and the dynamic loader), open and read the input, init, part 1, part 2, write the
answers, exit. The child stamps each step with `CLOCK_MONOTONIC`, the parent the spawn and the end of the
wait. It writes the medians, 10th and 90th percentiles and page faults of each step to
`.lake/tmp/bench/timeline/timeline.tsv` and draws `timeline.svg`: per solution, the whole run on one scale
(IO in blues, pure code in oranges) and the inside of `main` on its own, with each part's warm time
(the benchmark's) under its cold bar, so the difference is what one cold run adds: page faults on first
touch, cold caches, an untrained predictor. Lines go up from the IO steps and down from the pure ones to a
note in plain English on what each does. A solution writes its own notes, one line each, which the
timeline reads (a frozen solution's come from the file it was frozen from; `freeze.sh` ignores these lines):

    // bench-step-init: Builds the lookup tables the barcode kernels use.
    // bench-step-part1: For each barcode, finds the shortest instruction list that prints it, ...
    // bench-step-part2: Treats the whole file as one 20,000-cell barcode and finds ...

Each code block also shows the assembly it ran: its main functions, each as `file:first-last` (the span of
lines that ran), the function and its share of the block's instructions; hover one for every range of lines.
These come from a second build with every line counted (`asmcount.py`, as `profile.sh` uses): init alone,
then each part 20 times less init's counts, written to `timeline_lines.tsv`. `--no-lines` skips them.

Hover a segment for its numbers.

## Files

| | |
|---|---|
| `bench.h` | the interface |
| `harness.c` | checks a solution on every input, then times it (`--solve FILE...` prints its answers) |
| `run.sh` | builds and runs solutions; `--answers NN` extends `answers.tsv` from `ref.c` |
| `leaderboard.py` | `results/*.tsv` -> `LEADERBOARD.md` |
| `make_shuffles.py` | reorderings of an input's lines (days 1, 6, 7) |
| `env.sh` | the platform, compiler, flags and build steps (shared by `run.sh` and `freeze.sh`) |
| `freeze.sh` | serializes a solution as checked-in assembly (`dayNN/frozen/`, `dayNN/solutions/*_frozen.c`); `--status --deep`, `--refresh` |
| `profile.sh`, `asmcount.py` | execution counts for every line of a solution's assembly |
| `timeline.sh`, `timeline.py` | a whole run timed step by step, IO vs pure code, as a timeline |
| `dayNN/answers.tsv` | inputs and their answers (`path`, part 1, part 2; an answer is `n`, `x,y` or a word of up to 16 letters, `bench_text.h`) |
| `dayNN/solutions/` | one file per solution |
| `dayNN/inputs/` | test inputs beyond the puzzle's |
| `dayNN/frozen/` | frozen solutions' assembly, per platform |

## Reading past the text

`bench.h` promises 64 readable zero bytes before the text and 1,024 after it, so SIMD code can load whole
vectors at either end. To see how much of that a solution really uses, build it with AddressSanitizer and
shrink the padding with `--pad N` (exactly N bytes after the text):

    cc -O1 -g -fsanitize=address -std=c11 -D_GNU_SOURCE bench/harness.c bench/day08/solutions/repo_best.c -lm
    ./a.out bench/day08/answers.tsv --check --pad 8      # correct; --pad 0: a read past the end

Day 8's repo_best reads up to 8 bytes past the end (its SWAR number parse loads 8 bytes at a time).

## Keeping timing loops honest

A loop that calls a pure function on an unchanging input can be compiled to compute once: Day 8's v2 timed
at 152 instructions per call for work of about 800 cycles before its loop made the input opaque. The
harness makes each call's input pointer opaque to the compiler (and calls the solution across files); in your own timing code, use `santa bench guard`'s
`SANTA_OPAQUE` / `SANTA_USE` (santa's `santa_bench.h`).
