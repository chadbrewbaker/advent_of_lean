# Day 3: Foggy Forest

<!-- advent-riddle:start -->
## The riddle: Door 3 · The Foggy Forest

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down.

![The train stops in a foggy forest. One elf sniffs the air holding a jar labeled petrichor, and another holds a map of the trees and points at four trees standing on the corners of a square, joined by a dashed outline.](images/day03-story1.svg)

The train gives a hiss and a sneeze and a sigh, \
and stops in a fog that is ten forests high. \
The elves sniff the air. "That's the smell after rain! \
It's called *petrichor*. Fill up the jars! Fill the train!"

"But only the best!" says the elf with the nose. \
"The best comes from forests that grew as they chose, \
not forests some forester planted in rows, \
all neat as a checkerboard, tidy as toes."

"For planted trees line up, as planted trees do, \
so look for a *square*: just four corners will do. \
Four trees on four corners, the sides lined up straight, \
and we'll know if the forest was planted. Now, wait…"

They hand you a map: every **#** is a tree, \
every **.** is just ground (or a squirrel, maybe). \
The inside can be anything: muddy, or mossy; \
only the corners count. (The elves are quite bossy.)

> #### The riddle
>
> A little square forest, as small as can be, \
> like tic-tac-toe, nine trees, all three-by-three:
>
> ```
> ###
> ###
> ###
> ```
>
> How many squares can you find with a tree \
> on each of their corners? Count carefully!

---

### The second door: tipsy squares

![An elf reads the fine print of the planting rules through a magnifying glass, while another points at four trees forming a tilted square, a diamond outlined with dashes. A kite flies in the fog above.](images/day03-story2.svg)

"Oh dear," says an elf, as she reads the fine print. \
"The planting rules never said *straight*. Not a hint! \
A square could be tipped, like a kite in the breeze, \
or a diamond. It still only needs its four trees."

> #### The riddle
>
> The same tiny forest, the same trees in rows: \
> now squares may be tilted, wherever one goes. \
> How many squares, straight *or* tipsy, are there, \
> with trees on all four of the corners? Take care!

---
<!-- advent-riddle:end -->

AI-assisted (Claude), human review required.

**Part 1: 314.** The map has 314 grid-aligned squares with a tree on each of their four corners.

**Part 2: 1596.** Allowing squares at any rotation, it has 1,596.

The Lean kernel checks both answers (`Day03.input_answer`, `Day03.input_answer2`). The proofs use no `sorry` and no
`native_decide`, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`. The
C program (`day03.c`) prints the same two numbers.

## The problem

The Elves want petrichor from a natural forest, not a planted one. Planted forests have evenly spaced
trees, so their trees tend to form regular patterns. The puzzle input is a 141 × 141 map of trees
(`#`) and ground (`.`). The task is to count the grid-aligned squares whose four corners are all
trees.

A square is given by its top-left corner (row `r`, column `c`) and its side `d ≥ 1`. Its corners
are `(r, c)`, `(r, c + d)`, `(r + d, c)` and `(r + d, c + d)`. Only the corners matter: the
inside and the edges can be anything. Squares can overlap and nest, so a full 5 × 5 block of trees
has 16 + 9 + 4 + 1 = 30.

In part 2 the Elves remember that planted trees need not line up with the grid: the squares can be
rotated. The four corners still have to be trees on grid positions, so a rotated square has an edge
`(a, b)` (rows, columns) with integer steps, like a knight's move for `(1, 2)`. The full 7 × 7 map
now has 196 squares.

## Files

| File | What it is |
|---|---|
| `problem1.txt`, `problem2.txt`, `input.txt` | the puzzle text (both parts) and the input |
| `Day03.lean`, `Day03/*.lean` | the Lean model (`lake build Day03` from the repository root) |
| `day03.c` | the C solution (both parts) |
| `perf/day03_fast.c`, `perf/run_bench.command` | the fast versions (v1 row tables, v3 corner sweep, v4; portable, NEON, AVX-512), their tests and the benchmark; `results_bench_*.txt` |
| `perf/probes/x86pop.c` | throughput of the AVX-512 kernel's instructions on the Xeon |
| `run_day03.command` | on the Mac: builds and checks the Lean model, prints the axioms, checks that the input in Lean is `input.txt`, runs the C solution and compares both answers; writes `results_mac.txt` |

## The Lean model

### The specification (`Day03/Spec.lean`)

* A map is a list of rows of booleans (`Grid`). `tree g r c` is `false` off the map, so rows may even
  differ in length.
* `IsSquare g r c d` is the statement: `0 < d`, and a tree on all four corners.
* `squares g` lists the candidates side by side, then row by row, then column by column, and keeps the
  ones whose corners are trees. `answer g` is its length.
* Two theorems make `answer` the count of squares and not just some number:
  * `mem_squares`: `(r, c, d)` is in the list exactly when `IsSquare g r c d`. Every square fits on
    the map, because its far corner is a tree (`corners_bounds`).
  * `squares_nodup`: no square is listed twice.

### The fast algorithm (`Day03/Fast.lean`)

Store each row as a number whose bit `c` is the tree in column `c` (`rowMask`). Take row `r` as `a`
and row `r + d` as `b`. Then the squares of side `d` with top row `r` are exactly the set bits of

    a &&& (a >>> d) &&& b &&& (b >>> d)

because bit `c` of that number is set exactly when there are trees at columns `c` and `c + d` in both
rows. So the answer is a sum of popcounts, one per pair of rows `d` apart (`fastM`, `fast`).
`fast_eq : fast g = answer g` proves this for every map. The proof shows three things:
* `testBit_rowMask`: the bits of a row's number are its trees;
* `pop_eq`: the popcount counts the set bits;
* `zipWith_drop`: pairing the list of rows with itself shifted by `d` visits each row pair once.

For the 141 × 141 input that is 9,870 row pairs and one AND and popcount each, instead of
2.8 million corner checks.

### The input (`Day03/InputData.lean`, `Day03/Input.lean`)

* `InputData.lean` holds the 141 rows as lists of characters. The kernel decodes a string literal
  through its UTF-8 bytes, and for this input that ran out of memory. `run_day03.command` checks that
  the characters are `input.txt`.
* `input_check` is one kernel pass over the 19,881 characters. It shows they parse (`#` and `.`
  only), the map is 141 × 141, and its rows as numbers are `inputMasks`.
* `input_fast` evaluates the fast algorithm on those numbers. `input_answer : answer input = 314`
  follows through `fast_eq`.
* All of it is checked with `decide +kernel`, which adds no axioms. Building `Day03` takes about
  20 s.

### The examples (`Day03/Examples.lean`)

Every small map in the puzzle text, with the count the text gives:
* four maps with one square;
* four with two;
* the lattice of trees on even positions, with 5;
* the full 5 × 5 map, with 30.

The kernel checks each one with the specification itself (`answer`), not the fast algorithm.

### A map full of trees (`Day03/Full.lean`)

* `answer_full`: on an `n × n` map with a tree everywhere, every square that fits is there. There
  are `(n − d)²` of side `d`, so the answer is `0² + 1² + ⋯ + (n − 1)²`.
* `six_answer_full`: the closed form, `6 · answer + 3n² = 2n³ + n`, that is `(n − 1) n (2n − 1) / 6`.
* `answer_le_full`: no map that fits in `n × n` has more squares than the full one. Every square of
  the map is a square of the full map, and both lists are duplicate-free (`nodup_length_le`).

For `n = 141` that bound is 924,490. The input's 1,466 trees (7.4% of the map) make 314 squares.

### Part 2: squares at any rotation (`Day03/Part2.lean`)

In (row, column) coordinates a square is a corner `p = (r, c)` and an edge `v = (a, b) ≠ 0`.
A quarter turn takes `v` to `rot v = (−b, a)`. The corners, in order around the square, are

    p,   p + v,   p + v + rot v,   p + rot v            (corners4 r c a b)

* `IsSq g r c a b` is the statement: a nonzero edge, and a tree on each of the four corners.
  Coordinates are integers, since a rotated square can reach left of or above its first corner.
  There are no trees at negative coordinates.
* The same square has four such descriptions: start at any corner and walk around it. Counting
  descriptions would count every square four times. So the count keeps one description per square,
  the *canonical* one, whose edge points down and not to the left (`a > 0`, `b ≥ 0`). Two theorems
  prove this picks out each square exactly once:
  * `canonical_exists`: every square has a canonical description with the same four corners. One
    of the four edges `v`, `rot v`, `rot² v`, `rot³ v` has `a > 0` and `b ≥ 0`. Starting at the
    corner it leaves gives the same corners, in a rotated order (`sameCorners_rot`).
  * `canonical_unique`: two canonical descriptions with the same four corners are equal. The first
    corner of a canonical description is the leftmost corner, and the higher one if two are
    leftmost (`canonical_first`), so both descriptions start at the same corner. Then each one's
    second corner is a corner of the other square, and those few cases leave only equal edges.
* `squares2 g` lists the canonical squares on the map. `mem_squares2` and `squares2_nodup` show it
  holds every one of them, once. `answer2_spec` puts it all together: `answer2 g` is the number
  of squares, each counted once.
* `answer_le_answer2`: a grid-aligned square is the canonical square with edge `(d, 0)`, so part 2's
  answer is at least part 1's.

### Part 2: the fast algorithm and the input (`Day03/Part2Fast.lean`, `Day03/Part2Input.lean`)

* **The algorithm.** A canonical square with edge `(a, b)` and its top corner in row `s` has
  corners in rows `s + b`, `s + a + b`, `s + a` and `s`. With those rows as numbers `m₀ … m₃`, the
  columns where all four corners are trees are the set bits of

      m₀ &&& (m₁ >>> b) &&& (m₂ >>> (a + b)) &&& (m₃ >>> a)

  `fast2_eq : fast2 g = answer2 g` proves the sum of those popcounts is the answer.
* **The input.** On the input this is about 470,000 popcounts. In one `decide +kernel` the
  kernel ran out of the workspace's 7 GB, because it keeps everything it has evaluated. So
  `Part2Input.lean` splits the sum over `a` into 29 chunks of at most five values, each checked on its own, and adds
  them up (`chunk_split`). `input_answer2 : answer2 input = 1596`. Building `Day03` takes about
  3.5 minutes, almost all of it this file.

### Part 2: examples and a full map (`Day03/Part2Examples.lean`, `Day03/Part2Full.lean`)

* **Examples.** All eight maps of the part 2 text have the counts it gives: four with 1, two
  with 6, the 5 × 5 map with 5, and the full 7 × 7 map with 196. `example_part1_vs_part2` counts
  the same 5 × 5 map both ways: 1 grid-aligned square, 5 at any rotation.
* **A full map.** On a full `n × n` map, a canonical square with edge `(a, b)` fits in
  `(n − a − b)²` places.
  * `answer2_full`: summing those places gives `P(1) + ⋯ + P(n)`, where `P(k) = 0² + ⋯ + (k − 1)²`.
  * `twelve_answer2_full`: `12 · answer2 (full n) + n² = n⁴`. So a full map has
    `n² (n² − 1) / 12` squares: 196 for `n = 7`, 32,936,190 for `n = 141`.
  * `answer2_le_full`: no map of that size has more.

## A roofline for the M2 Ultra and the x86 VM (`Day03/Roofline.lean`, `perf/`)

Two kinds of floor:
* a floor for **every** algorithm, from what it has to read;
* a floor for **our** kernel on each machine, from the instructions its loops issue and how many of
  each the core can start per cycle.

Then there are the measurements.

### Every algorithm must read every cell

The model is the one Day 2 used: an algorithm is a decision tree that asks "is there a tree at
(r, c)?" and may choose each question from the answers so far (`DT`).
* `DT.reads_of_sensitive`: if changing one cell changes the answer, every correct algorithm reads
  that cell.
* On the full `n × n` map every cell is a corner of a 1 × 1 square. So removing any one tree lowers
  both answers (`answer_lt_remove`, `answer2_lt_remove`). This uses that adding trees never removes
  a square (`squares_mono`, `squares2_mono`).
* `lower_bound`, `lower_bound2`: every correct algorithm for either part reads all `n²` cells of the
  full map.
* `load_floor`: cell `(r, c)` is byte `r (n + 1) + c` of the input text. An algorithm whose cell
  reads come through loads of `w` bytes issues at least `n² / w` loads.

For `n = 141`:

| Machine | Loads | Rate | Floor (any algorithm) |
|---|---|---|---|
| M2 | 1,243 of 16 bytes | 3 per cycle | **415 cycles** (`any_floor_m2`) |
| Xeon | 311 of 64 bytes | 2 per cycle | **156 cycles** (`any_floor_x86`) |

These floors only count reading the map. They do not rule out a much cleverer algorithm.

### The work our algorithm does

* `pops_fastM2`: `fastM2` does one popcount per edge `(a, b)` and top row `s`, so `quads n` in all.
  `six_quads`: `6 · quads n = (n − 1) n (n + 1)`, 467,180 for the input (`quads_input`). Part 1
  is the `b = 0` share, 9,870.
* `narrow_wide_input`: for a 141-wide map, 456,832 of those rows have `a + b ≥ 13`, so every set
  bit is below bit 128 and one 128-bit word does. The other 10,348 need the wide rows.

### The kernels (`perf/day03_fast.c`)

* **Tables.** Each version first builds the table `T[k][r] = row r >> k` for every shift `k`. The
  inner loop is then four loads, ANDs and a popcount, with no shifts. Narrow rows are 16 bytes and
  wide rows 32.
* **Both parts in one pass.** Part 1 needs no loop of its own. For `b = 0` the four rows are `s`,
  `s + a`, `s + a`, `s` with shifts 0, 0, `a`, `a`, which is exactly part 1's test for side `a`.
  So part 1 is the `b = 0` share of part 2's sum.
* **The NEON kernel**, two narrow rows or one wide row per iteration: 8 loads and 10 SIMD
  operations (6 AND, 2 CNT, 2 UADALP, or ADD + UADALP).
* **The AVX-512 kernel**, four narrow rows or two wide rows per 64-byte load: 4 loads and 4
  vector operations (VPANDQ, VPTERNLOGQ, VPOPCNTQ, VPADDQ). The compiler folds two of the three
  ANDs into one VPTERNLOGQ.
* **Tiles.** The edges are visited in 6 × 6 tiles of `(a, b)`, so a tile's tables stay in L1.
  There are zero rows after each table, so the loops always run whole groups of rows.
* **Tests.** Every version is tested against the plain loops on the input and on 400 random maps
  before it is timed.

Machine models, as in Days 1 and 2:
* **M2:** per cycle, 3 loads of up to 16 bytes, 4 SIMD operations and 8 instructions.
* **Xeon:** per cycle, one 512-bit operation on each of ports 0 and 5, and two 64-byte loads.
  `perf/probes/x86pop.c` measured that for this kernel's instructions too: VPOPCNTQ 1 per cycle,
  the rest 2.

`iters_input` counts the loop iterations as the C code runs them. That gives these floors for our
kernels on the input:

| Kernel | Floor | Theorem | Bound by |
|---|---|---|---|
| NEON | **643,275 cycles** | `neon_floor` | 1,929,824 loads, 3 per cycle (the SIMD pipes need 603,070) |
| NEON, as Apple clang compiles it | **699,941 cycles** | `neon_issue_floor_measured` | 5,599,525 instructions (counted on the Mac), 8 per cycle |
| AVX-512 | **246,230 cycles** | `avx512_floor` | 123,115 iterations, 4 port operations and 4 loads each |
| AVX-512, split loads counted | **382,289 cycles** | `avx512_floor_split` | 764,578 load slots (`splitSlots_input`) |

The last row is the floor that matters on x86. Each table starts on a cache line, but three of the
four loads start at rows `b`, `a + b` and `a`. Those are 16, 32 or 48 bytes into a line unless
the row is a multiple of 4. A load that splits a line takes two load slots. The probe measured the
kernel loop on rows in L1 at 2.6 cycles per iteration with aligned loads and 3.6 to 3.8 with three
split loads. I tried four copies of the table, each moved by one row so every load is aligned. It
made the loop no faster and building the copies cost about 100 µs, so it is not used.

### Measured

Three machines:
* **M2 Ultra natively:** macOS, Apple clang 21, with the Mac's instruction and cycle counters.
* **The Linux VM on the same Mac:** gcc 11.4.
* **The cloud workspace's Xeon:** 2 vCPUs, gcc 13.3, `-march=native`.

Cycles are wall time times the clock measured with dependent adds; on the Mac the counters agree
within 2%. Each figure is the best of three runs. Raw output is in `perf/results_bench_*.txt`.

| | M2 native ns | M2 native cycles | M2 VM ns | M2 VM cycles | Xeon ns | Xeon cycles |
|---|---:|---:|---:|---:|---:|---:|
| floor, any algorithm | | 415 | | 415 | | 156 |
| floor, our kernel | | 699,941 (issue) | | 643,275 (loads) | | 382,289 (loads, split) |
| **fast: NEON / AVX-512** | **262,900** | **918,500** | **251,500** | **839,000** | **207,400** | **610,000** |
| of which: masks and tables | 16,500 | 56,600 | 22,800 | 76,000 | 32,300 | 95,000 |
| portable tables (`bits`) | 332,500 | 1,161,600 | 547,600 | 1,827,000 | 416,800 | 1,255,000 |
| plain loops (`day03.c`) | 11,986,500 | 41,597,000 | 7,664,500 | 25,667,000 | 15,270,000 | 45,345,000 |

**M2 natively.**
* The counters report 5,599,525 instructions and 918,540 cycles for the NEON version: 6.1
  instructions per cycle.
* At most 8 instructions start per cycle, so that many instructions need at least 699,941 cycles
  (`neon_issue_floor_measured`). That is above the load floor of 643,275, so issue binds here. The
  run is 1.31× that floor.
* The VM's gcc build is 5% faster than native, so Apple clang's loop costs a little more. I
  haven't compared the two compilers' code yet. gcc's inner loop is the one in this section: 8
  loads, 10 SIMD operations and three loop instructions (add, compare, branch) per iteration.

**M2 in the VM (gcc).** The NEON main loop is about 763,000 cycles, 1.19× its load floor of
643,275 (1.30× with the tables).

**Xeon.** The AVX-512 main loop is about 515,000 cycles. That is 1.35× the floor that counts split
loads, and 2.1× the floor that does not. The VM's timings vary by about 20% from run to run.

**Against the plain C.** The fast versions are 46× (M2 natively), 30× (VM) and 74× (Xeon) faster
than `day03.c`'s loops.

**Against the any-algorithm floors.** They are 2,000 to 4,000 times those floors. The gap is the
algorithm: 467,180 popcounts of 128-bit rows, against 19,881 cells to read. A faster algorithm
would have to do less work per square, not read faster.

### v3: the corner sweep (`Day03/Sweep.lean`, `Day03/SweepRoofline.lean`)

The floors above are for v1's algorithm, 467,180 popcounts. The way to get closer to the
any-algorithm floor is to do less work, so v3 changes the algorithm.

**The idea.** Fix the first corner `p₀ = (r, c)` of a canonical square, which must be a tree, and
the row step `a` of its edge. As `b` runs over 0, 1, 2, … the other three corners each move along a
line of the map:

| Corner | Moves along | As a mask |
|---|---|---|
| `p₁ = (r + a, c + b)` | row `r + a` | the row, shifted by `c` |
| `p₃ = (r − b, c + a)` | column `c + a`, upwards | the column read upwards (`colRev`), shifted by `H − 1 − r` |
| `p₂ = (r + a − b, c + a + b)` | anti-diagonal `r + c + 2a`, up and to the right | `antiJ`, shifted by `⌊(c + H − 1 − r)/2⌋` |

`antiJ` indexes the anti-diagonal by `⌊(column − row + H − 1)/2⌋`, so its shift is the same for
every `a`. Then all three shifts are fixed for a given `p₀`. All the squares with that `p₀` and
step `a` are the set bits of one AND of three shifted lines: one popcount per *unit* `(p₀, a)`.

**What is proved.**
* `answer2_eq_sweep2`: part 2's answer is the sum of these popcounts.
* `answer_eq_sweep1`: part 1 is one popcount per tree. Its squares are the steps `a` with trees
  at `(r + a, c)`, `(r, c + a)` and `(r + a, c + a)`: column `c`, row `r` and the diagonal through
  `p₀`.
* Both proofs list the squares in the sweep's order. They show the list holds exactly the
  specification's squares with no repeats, then use the bit lemmas (`testBit_colRev`,
  `testBit_antiJ`, `testBit_diagMask`).
* `sweep_work_input`: on the input, 1,439 trees have room for a square. That is **68,812 units**
  against v1's 467,180, and 34,758 loop iterations of two units each.

**The kernel needs no shift tables.**
* A shift by `k` is a 16-byte load at byte `k / 8` from a copy of the line already shifted by
  `k mod 8`. So eight copies of every line replace the 79,000-entry tables.
* An earlier v2 kept full shift tables for all three line families. Building them cost more than
  the sweep saved, so v2 is gone.
* The loads walk forward by one line per step along `a`.
* Per unit the kernel does three loads and the AND of three registers, then one count and one add:
  * NEON: AND, AND, CNT, and an ADD/UADALP shared by two units;
  * x86: VPTERNLOGQ, VPOPCNTQ, VPADDQ on 128-bit registers.

**The block is as short as it can be.** A count needs one CNT or VPOPCNTQ. Neither accumulates,
so one more operation adds it in.
* `neon_no_one_op_and3` (by `decide`): no single NEON logic instruction computes `x ∧ y ∧ z`. That
  covers AND, ORR, EOR, BIC, ORN, BSL, BIT, BIF, EOR3 and BCAX, with any choice of x, y, z or a
  constant for each operand. So the NEON block needs four SIMD operations per unit.
* `ternlog_and3`: one VPTERNLOGQ (immediate 0x80) computes it. So x86 needs three.

The Day 2 superoptimizers search lane maps for the letter map; this block has no map to search for.
The search it does need, over every logic instruction and operand choice, is small enough that the
Lean kernel runs it exhaustively inside `decide`.

**Floors for v3.**
* `neon_v3_floor`: each iteration issues 6 loads and 8 SIMD operations, so at least **69,516
  cycles** on the M2. The loads and the SIMD pipes bind equally.
* `x86_v3_floor`: each iteration issues 6 loads and 2 VPOPCNTQ. With 128-bit operations the Xeon
  starts three loads but only one VPOPCNTQ per cycle (`x86pop.c`), so again at least **69,516
  cycles**.

**Measured** (the first of three runs on each machine; raw output in `perf/results_bench_*.txt`):

| | M2 (VM) ns | M2 (VM) cycles | Xeon ns | Xeon cycles |
|---|---:|---:|---:|---:|
| floor, any algorithm | | 415 | | 156 |
| floor, v3 kernel | | 69,516 | | 69,516 |
| **v3 sweep (NEON / x86 128-bit)** | **63,300** | **218,000** | **93,100** | **291,700** |
| of which: masks and shifted lines | 14,200 | 48,800 | 20,700 | 65,000 |
| v1 tables (NEON / AVX-512) | 251,100 | 864,700 | 208,200 | 652,200 |
| v3 in portable C | 98,600 | 339,700 | 119,900 | 375,600 |

* **Against v1:** v3 is 4.0× faster on the M2 and 2.2× faster on the Xeon. Against `day03.c`'s
  plain loops it is about 120× and 150× faster.
* **Against its own floor:** it is about 3.1× (M2) and 4.2× (Xeon) above it. The remaining time goes
  to three things:
  1. Building the masks and the eight copies of each line: about a fifth.
  2. Per-tree work: part 1's popcount, loop setup and one mispredicted loop exit for each of the
     1,439 trees.
  3. Loads from L2: the eight copies of each line take about 750 KB.
* **A one-copy variant on x86.** It used a funnel shift (VPSHRDVQ, about 47 KB of lines, all in L1).
  It ran no faster: 18 instructions per unit instead of 8 made it issue-bound. It is not kept.


### v4, how close it is, and memory safety (`Day03/Optimal.lean`, `Day03/MemSafety.lean`)

**Where v3's time went** (M2, Linux VM, cycles of one solve, measured by timing variants of the kernel):

| Part | Cycles |
|---|---|
| Building the masks and eight shifted copies of each line | 46,000–49,000 |
| Per tree: part 1, pointers, loop setup (the sweep with an empty inner loop, minus the build) | about 25,000 |
| The inner loops | about 140,000, against a floor of 69,516–73,861 |

On the Xeon the inner loops reading the *same* three lines for every tree took 23–25 µs, about their floor. Reading
each tree's own lines took 41–44 µs. So on that core the loop itself is at its floor, and the rest is cache misses.

**v4** (`perf/day03_fast.c`, `solve_sweep4_neon`, `solve_sweep4_x86`):
* Line slots are 40 bytes instead of 48. A load reads at most 16 bytes from byte 23 of its slot (`MemSafety.slot_ok`),
  so 40 bytes suffice, and the lines take a sixth less memory. All v3 versions use the 40-byte slots too.
* Four units per step into two accumulators, then at most one step of two units and one of one. So each tree does
  exactly its A units, never the zero padding unit v3 runs when A is odd: 704 fewer units on the input. The loop's
  issue floor (costkit floorgen on the gcc build) drops from 17 instructions per two units to 33 per four.

Measured, whole solve:

| Machine | v3, 48-byte slots | v3, 40-byte slots | v4 |
|---|---|---|---|
| M2, macOS (Apple clang) | not measured | 60,500–66,600 ns (203,000–217,000 cycles) | **59,600–65,500 ns (200,000–210,000)** |
| M2, Linux VM (gcc 11) | 63,000–65,200 ns (218,000–223,000) | 60,400–62,900 ns (206,000–214,000) | **60,600–62,700 ns (206,000–209,000)** |

The Xeon container's timings varied by ±20% between runs and are not used. Two other ideas did not help on the M2:
running two trees per inner loop (no faster), and grouping a column's trees by row mod 4, 8 or 16 (4–13% slower).

**How close the inner loop is to optimal** (`Optimal.lean`).

The model: a program that CNTs each unit's AND and adds the counts up. In it, each unit costs at least:
* two logic instructions (`neon_no_one_op_and3`: no single NEON logic instruction is a 3-input AND);
* one CNT;
* and the n counts need n − 1 two-input combining steps (`leaves_le`).

So at least 4n − 1 SIMD instructions, and at least n cycles on the M2's four SIMD pipes (`cycles_lower`): **68,812 cycles**
on the input (`any_model_floor`). v4 issues 4 per unit plus 2 per tree: **278,126** (`v4_work_input`, `v4_simd_input`),
a floor of **69,532** cycles (`v4_floor`), 1.05% above the model's floor. On the Xeon v4 issues one VPOPCNTQ per
unit, 68,812, which is the model floor itself (`v4_x86_floor`).

What is *not* claimed:
* Loads. Trees in a column share row lines, so a differently built program could load less.
* The model's assumptions themselves (one CNT per unit, no instruction shared by two units) are stated, not derived.

The remaining gap is outside the inner loop's instructions:
* the line build (about a fifth);
* per-tree overhead;
* L1 misses.

**Memory safety, with no cost at run time.**

* `MemSafety.lean` proves that every index the sweep computes is in bounds, for every map of 1 to 192 rows and
  columns. This covers `build_lines` and `put_line` (`line_writes`), `build_lines_masks` (`mask_writes`), the three
  streams of the v3 and v4 inner loops (`v3_reads`, `v4_reads`), `p1_bits` (`p1_reads`) and `sweep_high`
  (`high_reads`). Each is a statement about the index arithmetic, transcribed from the C. `slotRead_in_array`
  turns it into "inside the array".
* CBMC checks the C source itself, compiled with its real sizes. The harness lives outside this repository, in
  smt_solvers/_incoming/advent_of_lean_tools/03/cbmc. The NEON intrinsics are replaced by checked C. On full maps of
  every shape up to 6 × 6, every read of the v3 sweep in C, v3 NEON and v4 NEON is inside its object, with no signed
  overflow or bad shift.
  - Why full maps suffice: an address depends only on the shape and the tree's position, so a full map covers every
    map of its shape.
  - The line building is checked the same way on every shape up to 4 × 4 (compiled with MAXD = 24).
  - The 192 × 192 edge shapes ran out of memory in the 7 GB container, so above 6 × 6 the proof is the Lean one.
* The shipped build is unchanged. `day03_fast.c` gained four compile-time hooks (`MAXD` overridable,
  `SWEEP_MASKS`, `SWEEP_BUILD`, and a `DAY03_NEON_SHIM` include). They expand to the old code unless the checker
  defines them.

### v5 to v8: each part on its own, and the bench (`perf/day03_fast.c`, `bench/day03/`)

The bench times part 1 and part 2 separately, and v4 computed both answers every time. Each step below was
kept by `santa tune` on the M2 (25 interleaved runs against the step before, with a same-code control; the
control was within 0.6% every time).

| | part 1 | part 2 | kept |
|---|---|---|---|
| v5 | at each tree, the straight squares' sizes are the 1-bits of its column below it, its row to the right and its diagonal down-right, ANDed: three 192-bit masks (bytes, loaded 8 at a time at byte k / 8 and shifted by k mod 8, 56 sizes per load), no shifted copies at all | v4's sweep alone, building eight shifted copies of three line families (rows, reversed columns, anti-diagonals) instead of five | part 1 **0.137x** v4, part 2 **0.878x** (25/25 each, job 4092) |
| v6 | rows read with the width known: every row starts at r (W + 1), only its last byte is checked; 64 characters per masked compare on AVX-512BW, 16 per compare on NEON (bit weights and two across-vector adds) | the same reader | 0.794x, 0.970x v5 (25/25, job 4092) |
| v7 | the last NEON block of a row overlaps the one before instead of a scalar tail (13 characters a row on the input) | the same | 0.855x, 0.981x v6 (25/25 and 19/25, job 4094) |
| v8 | v7 | v7 with 48-byte line slots on AArch64 (16-byte aligned) | part 2 **0.925x** v7 (25/25, job 4094); 64-byte slots, which never split a load across cache lines, 1.083x (rejected); on the Xeon 48 is slower (87.9 against 80.7 us), so x86 keeps 40 |

Any map the fast reader does not take (a carriage return, a blank line, a short row, another character) goes
to `load_masks`, which decides as before; tested on those cases and an empty map, and every version against
`solve_ref` on the input and 400 random maps on both architectures (the tests now cover v5 to v7).

**Measured, frozen (`bench/run.sh`, job 4096; Xeon in the cloud; VM gcc 11):**

| | M2 cycles | M2 instructions | M2 VM ns | Xeon ns |
|---|---:|---:|---:|---:|
| part 1 ref (`day03.c`) | 41,837,070 | 140,745,808 | | 19,812,539 |
| part 1 v4 (frozen, both parts) | 209,442 | 965,046 | | 92,665 |
| part 1 v8 (frozen) | **19,030** | 130,637 | **7,511** | **10,053** |
| part 2 ref | 41,851,183 | 140,712,152 | | 19,046,241 |
| part 2 v4 (frozen) | 210,909 | 965,318 | | 96,179 |
| part 2 v8 (frozen) | **169,217** | 852,333 | **50,144** | **80,146** |

From v4 to v8 on the M2: part 1 11.0x, part 2 1.25x; from `day03.c`: 2,200x and 247x. Issue floors (8
instructions a cycle): part 1 16,330 cycles (measured 1.17x), part 2 106,542 (1.59x). The sweep's loop is
613,311 of part 2's 852,333 instructions, 34 per trip of four units (12 loads, 16 vector operations: at the
load and vector floors), and the copies take about 700 KB, more than the first-level cache.

**Bench:** `bench/day03/answers.tsv` now lists the input and 8 random maps from `make_inputs.py` (141 x 141,
192 x 192, 60 x 190, 190 x 40, dense 128 x 128, sparse 129 x 130, 17 x 23, 100 x 160), so the bench times
fresh inputs and checks both 128-bit boundaries. Frozen on all three platforms
(`bench/day03/frozen/repo_best.{Darwin_aarch64,Linux_aarch64,Linux_x86_64}.s`), each passing `--check`;
`freeze.sh --status`: every frozen file matches its sources. ASan + UBSan: clean on the input and the 400-map tests on
both architectures, and on the 8 bench maps on x86. Exact per-line counts of the frozen M2 assembly are in `perf/profile/`.

## The C code (`day03.c`)

The C code reads the map and rejects any character other than `#` and `.`, and any rows of different
lengths.
* **Part 1** checks every `(d, r, c)` once, in the same order as the specification's list.
* **Part 2** starts from every tree and tries every canonical edge `(a, b)` (`a > 0`, `b ≥ 0`). It
  checks the other three corners `p + v`, `p + v + rot v` and `p + rot v`.

Before reading the input it checks the examples of both parts. The whole run takes about 30 ms.

    cc -O2 -o day03 03/day03.c && ./day03 03/input.txt
    314
    1596
