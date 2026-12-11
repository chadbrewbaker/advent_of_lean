<!-- advent-riddle:start -->
## The riddle: Door 8 · The Word Pass

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down and in [`index.html`](index.html).

![Day 8, part 1: a station at a snowy mountain pass, its sign reading WORD PASS. A round vault door is set into the mountain, and a bearded warden with a clipboard stands beside it asking for the password: six letters starting at the twentieth. An elf at a chalkboard is growing a long word from the seed FROST, one step at a time.](images/day08-story1.svg)

The train puffs up high to a **pass** in the snow, \
with a station, a door, and a warden below \
(a beard to his belt and a clipboard in hand). \
"No word, and no entry. I'm sure you'll understand."

The word used to be "please", but it got guessed too much, \
so the Elves made it harder to guess (and to touch): \
they **grow** it from a **seed**, a small word, step by step, \
and the password is part of the growth. (Watch your step!)

On step **one**, take one letter, from letter one on; \
turn it round, put it onto the end. (That was fun.) \
On step **two**, take two letters, from letter two on, \
turn them round, put them on. And so on, and so on: \
on step **ten**, ten letters, from letter ten on, \
turned around, on the end. And the word grows long.

> #### The riddle
>
> The seed is **frost**. "Now the password," he said, \
> "is the **six** letters there from the **twentieth** ahead." \
> (Count the **f** as letter one.) Grow the word, if you dare: \
> what six letters, from twenty, are waiting for you there?

---

### The second door: a hundred trillion letters on

![Day 8, part 2: a ribbon of letter tiles winds away from the foreground over the mountains, the tiles shrinking with distance until they vanish. One elf peers along it through a telescope; another, counting on an abacus, says that nobody can write that far, so they will jump back instead.](images/day08-story2.svg)

The warden reads, frowns, and he taps on his board. \
"That word doesn't pass. There's a rule you ignored: \
add a **hundred trillion** to where you begin." \
(That's 100,000,000,000,000. Gulp. And a grin.)

You can't grow a word that is longer than... well, \
than all of the paper on Earth. But here's something to tell: \
every letter past **frost** is a copy, you see, \
of a letter before it. So hop back, carefully!

> #### The riddle
>
> The same seed, **frost**, and the same six in a row, \
> but from letter **100,000,000,000,020**. Go! \
> Every letter was copied from one further back: \
> jump back to the seed. Which six letters? Keep track!

---
<!-- advent-riddle:end -->
# Day 8: Word Pass

AI-assisted (Claude), human review required.

The seed grows one step at a time: step N copies the N letters that start at the Nth letter, reversed, onto
the end. The password is the 16 letters from the 1400th of a string long enough to hold them; part 2 starts
100000000000000 letters further on.

Answers: part 1 **dqgcpfcbfqgcbvdq**; part 2 **pfvdqgbcpfvdqqfb**.

## Lean (`Day08/`, core Lean 4.30, no Mathlib)

* `Spec.lean`: `step`, `extend seed k` (the seed after steps 1 to k), `slice s start len` (1-based) and
  `Answer seed start len pw`: some string of the extension holds all the letters, and they spell pw. Every
  string is a prefix of every later one (`extend_prefix`), so the answer is unique (`answer_unique`).
* `Examples.lean`: the puzzle's string after step 11 (`ex_extend`) and its password dceacbed (`ex_answer`).
* `Input.lean`, `Part1.lean`: after 53 steps the seed has 1439 letters; the kernel computes them and reads
  the password (`part1`), the only one (`part1_unique`).
* `Spec2.lean`: part 2, `Answer2`: part 1's question with 100000000000000 added to the start. The string
  that holds it has about 10^14 letters, so the proof never builds it. For a seed of 2 letters or more,
  after k steps the string has `seed.length + tri k` letters (`len_extend`, `tri k = k (k + 1) / 2`), and
  the letter at `|s| + j` written by step n is the one at `(n - 1) + (n - 1 - j)` (`step_new`). `walk` jumps
  from a position back to the letter each step copied until it reaches the seed; `walk_sound` proves the
  seed's letter there is the letter at the start. `checkLetters` walks every letter of the password and
  `answer_of_check` turns a passing check into `Answer`.
* `Roofline.lean`: the instruction-issue floors below.
* `Part2.lean`: the check for the input, reading from the string after 14142136 steps
  (100000005086524 letters); `part2`, and `part2_unique`. `Examples.lean` also proves the example's part 2
  (edebcaac).

## C (`day08.c`)

Part 1 grows the string in a buffer until it has start - 1 + length letters (53 steps, 1439 letters) and
prints the slice. When fewer than N letters are left from the Nth, a step copies the ones there are, as the
spec's `List.take` does.

Part 2 does what the Lean `walk` does: for each letter, find the step that wrote its position (binary search
on L0 + n (n + 1) / 2), jump to the letter that step copied, and repeat until the position is in the seed.
Each jump takes a position p to about 2 sqrt(2 p), so a letter 10^14 in takes four or five jumps.

## Fast versions (`perf/day08_fast.c`)

Neither part needs the string. A letter at position p past the seed was written by the step n whose copy
holds it, and it is a copy of the letter at `(n - 1) + (n - 1 - j)`, j its place in that copy
(`Day08/Spec2.lean`, `step_new`). With q = p - L0 (L0 the seed's length) that is

    n  = the smallest n with n (n + 1) / 2 > q
    q' = (n + 4)(n - 1) / 2 - q - L0                     (the jump; the seed's letter once q' < 0)

and a letter 10^14 in reaches the seed in eight jumps. The versions:

| version | the step n | the password | the last levels | the parse |
|---|---|---|---|---|
| `day08.c` | part 1 builds the string; part 2 as v1 | | | `fscanf` |
| v1 | binary search | letter by letter | | byte by byte |
| v2 | closed form: `floor((sqrt(8q + 1) + 1) / 2)` in double precision | letter by letter | | |
| v3 | as v2 | one segment: consecutive positions inside one step's copy map to consecutive positions one level down, reversed, so the 16 letters walk back together and split only where they cross into another step's copy | | |
| v4 | a table of n for q < 2^14 (16 KB), the closed form above | as v3 | | |
| v5 | as v4 | as v3 | a table of where each of the first 1,024 letters comes from (it depends only on the seed's length, so it is built once for seeds of 2 to 16 letters) | |
| v6 | as v4 | as v3 | as v5, read as one byte shuffle of the seed held in a vector register (`tbl`, `pshufb`): 16 letters in one instruction | fixed offsets |
| v7 | as v4, `(s + 1) / 2` as one fused multiply-add | as v3, a leaf: pending segments on a stack | as v6 | the seed's end by one vector compare, the numbers in SWAR (3 multiplies) |
| v8 | above 2^14 in double precision end to end: square root, floor and three fused multiply-adds, with the next level's 8q + 1 computed beside the jump | as v7 | as v6 | as v7 |

Tried and dropped: building the first 256 letters per call and reading them directly (slower than the levels
it saves).

Tests: every version against part 1 built letter by letter, on the input and 2,000 random seeds of 2 to 20
letters (past v5's table), and every far reader against v1 at random positions up to 2^46. `santa sanitize`
(AddressSanitizer and UBSan) and gcc's sanitizers on x86: clean.

### Measured (per call, best of three runs of 7 batches of 200,000 calls)

| | M2 native, cycles | instructions | M2 Linux VM, ns | Xeon, ns |
|---|---:|---:|---:|---:|
| part 1 `day08.c` | 1,176 | 7,990 | 192.9 | 316.5 |
| part 1 v1 | 1,421 | 4,244 | 339.4 | 506.4 |
| part 1 v2 | 341 | 1,038 | 96.7 | 188.3 |
| part 1 v3 | 280 | 988 | 84.8 | 106.4 |
| part 1 v4 | 250 | 948 | 43.0 | 59.6 |
| part 1 v5 | 88 | 434 | 22.8 | 35.0 |
| part 1 v6 | 32 | 210 | 9.0 | **14.0** |
| part 1 v7 | **25** | 185 | 8.2 | 15.2 |
| part 1 v8 | 26 | 187 | **8.1** | 15.0 |
| part 2 v1 (`day08.c`) | 8,639 | 14,788 | 1,292.0 | 3,474.4 |
| part 2 v2 | 805 | 1,531 | 243.4 | 456.9 |
| part 2 v3 | 454 | 1,342 | 133.0 | 164.7 |
| part 2 v4 | 289 | 1,298 | 74.8 | 92.5 |
| part 2 v5 | 128 | 485 | 38.4 | 44.9 |
| part 2 v6 | 56 | 281 | 17.0 | **23.0** |
| part 2 v7 | 53 | 243 | 16.1 | 25.5 |
| part 2 v8 | **45** | 248 | **13.1** | 28.5 |

M2 native: Apple clang, counter cycles (`perf/results_bench_Darwin_arm64.txt`, queue job 3384); the VM: gcc,
ns; Xeon: gcc 13 in the cloud workspace, ns (noisy: a shared machine; v6, v7 and v8 are within its noise).
From `day08.c` to the best on the M2: part 1 47x, part 2 192x. `santa accept` on 9 interleaved pairs each
(queue jobs 3379 and 3386): v7 against v6, part 1 0.78x and part 2 0.93x (accepted: 9 of 9 pairs faster,
p = 0.004); v8 against v7, part 2 0.85x (accepted, 9 of 9) but part 1 1.04x (rejected: v8 adds a check it
never uses there), so the repository's best runs v7 for part 1 and v8 for part 2.

![Cycles per call for each part on the M2, per version, on a log scale. Part 1: 1,176 (day08.c), 1,421 (v1), 341, 280, 250, 88, 32, 25 and 26 (v8). Part 2: 8,639 (day08.c and v1), 805, 454, 289, 128, 56, 53 and 45 (v8). Dashed: the instruction-issue floors, 24 cycles for part 1 (v7) and 31 for part 2 (v8).](images/speed.svg)

## Floors (`Day08/Roofline.lean`) and what bounds each part

* **Issue.** An M2 core starts at most 8 instructions a cycle (Day 3's model): part 1 v7's 185 instructions
  need at least 24 cycles (measured 25, 1.04x), part 2 v8's 248 at least 31 (measured 45, 1.5x). Kernel-checked.
* **Part 2 is a chain.** Each level waits for the last: one level of v8 takes 28.8 cycles on the M2 with
  each waiting for the one before (`perf/chain.c`; v7's 40.3, its table level 13.0). Part 2 has two
  square-root levels (q = 10^14, then 2.7 x 10^7) and one table level before the table of origins; calls
  overlap in the benchmark, so a call costs less than its chain. Moving the chain into the FP registers
  (v8) cut a level from 40.3 to 28.8 cycles: no `fcvtzu` / `ucvtf` round trip, and the next level's 8q + 1
  computed beside the jump instead of after it. costkit `portprobe` on the same core accounts for it:
  `fsqrt` 13 cycles, `fmadd` 4, `frintm` 3, so sqrt, fmadd, floor, fmadd, fmadd is 28; the round trip v7
  paid every level is 15.7.
* **Part 1 is issue-bound**: its one level is a table lookup, and the rest is the parse and one shuffle.

## Superoptimizing

* **The jump** (costkit `synth`, spec `d08-jump16`): over the grammar `add, sub, and, or, xor, andn, not,
  shli, shri, mul` with any constants, at width 16 on every (n, q) with n <= 120: no program of 3
  operations or fewer computes `(n - 1) + (n - 1 - (q - tri(n - 1)))` (refuted in 494 s). Whether 4 suffice
  is open: that search ran for an hour without an answer. The form used, `(n + 4)(n - 1) / 2 - q`, is 5
  (`add`, `sub`, `mul`, `shri`, `sub`; checked on the whole domain at widths 16 and 32). On AArch64 the
  shift folds into the last `sub`, and v7 and v8 share one multiply between the jump, tri(n - 1) and the
  run lengths.
* **The step in closed form** (`check/fpstep.c`): `floor((sqrt(8q + 1) + 1) / 2)` in IEEE double, plain or
  fused, is the smallest n with tri(n) > q for every q < 2^51 (first failure at 2^53). The formula is
  non-decreasing in q (each IEEE operation rounds monotonically), so checking both ends of every one of the
  67,108,863 intervals proves it on every q between; the run takes a second.
* **The gather**: where a letter below 1,024 comes from depends only on the seed's length, so 15 tables of
  1,024 bytes (built once, input-independent) turn the last levels into one `tbl` / `pshufb`.

## The serialized assembly (`bench/day08/`)

`bench/day08/solutions/repo_best.c` is v7 for part 1 and v8 for part 2. `bash bench/freeze.sh 08` froze its
compiled assembly for each platform, so building it needs only an assembler:
`bench/day08/frozen/repo_best.{Darwin_aarch64,Linux_aarch64,Linux_x86_64}.s` (Apple clang 21, gcc on the VM,
gcc 13 on the Xeon), with the SHA-256 of every source in the header (`freeze.sh --status` checks them). The
frozen build passes `--check` on all three and runs as fast as the compiled one (M2: 82 / 87 cycles per call
against 76 / 87 over the bench's 9 inputs). The harness learned word answers for this day
(`bench/bench_text.h`); `answers.tsv` lists the input and 8 random ones (one with a 20-letter seed, which
takes the general path).

## Running it

`run_day08.command` (double-click on the Mac) builds the Lean, prints the axioms, checks that
`Day08/Input.lean` is `input.txt`, and compares the C answers with the kernel's; it writes `results_mac.txt`.
`perf/run_bench.command` runs the tests, `check/fpstep.c` and the timings; it writes
`perf/results_bench_<OS>_<arch>.txt`.
