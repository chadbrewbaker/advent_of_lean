# Day 4, parts 1 and 2

<!-- advent-riddle:start -->
## The riddle: Door 4 · The Perilous Pier

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down and in [`index.html`](index.html).

![The train waits at the end of a long wooden pier. Shipping crates stand in stacks, each with a striped barcode, and some stripes are washed out into question marks. Two elves wheel a humming printer whose paper ribbon prints the same few colors over and over, and a gull sits on a post.](images/day04-story1.svg)

The train rattles out on a pier long and thin, \
where the waves slap the boards and the gulls wander in. \
The Elves want a shipment of *parabolas* (curved \
like a smile or a bridge, and quite useful, I've heard).

But the crates! Every barcode's a stripe-y affair: \
red, orange, yellow, green, blue, violet there, \
and the salt and the spray have scrubbed some of it out. \
Where a stripe can't be read there's a **?** and a doubt.

So the Elves wheel a printer that hums down the dock. \
It is fussy. It charges by *instruction*, not stock: \
you give it a list, and it prints it, *repeat*, \
again and again till the barcode's complete \
(and it snips off the extra). Then, sad to report, \
it forgets every list when it's done. (Memory's short.)

A **?** can be any old color at all, \
so the trick is to find the list that's most small.

> #### The riddle
>
> Three soggy old barcodes need printing anew: \
> **g?yg??g**, then **b??vb?y?v**, \
> and a tiny one, **?o??**, last in the queue. \
> Find the shortest list each needs, the printer to woo, \
> then add up their lengths. What's the total for you?

---

### The second door: one long barcode

![On the pier, a dockmaster elf scratches her chin while another elf holds one end of three barcode strips taped end to end into one long barcode of twenty stripes. A roll of tape and a broken-off Enter key lie on the deck.](images/day04-story2.svg)

"Oh dear," says the dockmaster, scratching her chin. \
"That list wasn't *many* codes. It was one, broken in! \
Some Elf pressed the Enter key, here, there and all, \
and one giant barcode got chopped up small."

So stitch it back up, every line end to end, \
and find the short list that will print it, my friend.

> #### The riddle
>
> Glue the three barcodes together, in order, as one: \
> twenty stripes in a row. When the gluing is done \
> (the dots only show where the seams used to be), \
> what's the shortest list that will print it? Let's see! \
> **g?yg??g · b??vb?y?v · ?o??**

---
<!-- advent-riddle:end -->

AI-assisted (Claude), human review required.

**Problem.** Each barcode is a row of cells colored `r o y g b v`, with `?` for unreadable cells. A printer
repeats a nonempty instruction list `t`, printing `t[i % |t|]` at cell `i`. The cost of a barcode is the length
of the shortest `t` that prints every readable cell correctly. The answer is the total cost of all barcodes.
In part 2 the whole document is one barcode: all the lines joined with the newlines removed (20000 cells). The
answer is that barcode's cost.

## Lean (`Day04/`, core Lean 4.30, no Mathlib)

| File | What it holds |
|---|---|
| `Spec.lean` | The spec and its proofs. `Prints t s` is the problem statement as written, and `MinCost s m` says `m` is the least length of a `t` that prints `s`. The search `cost s` finds the least period `p` at which each residue class mod `p` has one readable color. `cost_spec` proves that `cost s` is that minimum (`prints_fits` and `fits_prints` link periods and printers). `answer_spec` lifts this to every line. |
| `Examples.lean` | The puzzle's six examples: costs `[3,2,5,4,1,1]` and total 16 (`ex_costs`, `ex_answer`). `ex_prints` checks that the stated instruction lists print them, and `ex_five` says no list shorter than 5 prints `o??v???y`. |
| `InputData.lean` | `04/input.txt` as `List (List Char)`, one list per line. It is generated, and `run_day04.command` checks it against the file. |
| `Input.lean` | Kernel-checked facts about the input (`decide +kernel`): 4022 lines, only valid characters, and `input_answer : answer inputRows = 8001`. `part1` packages that answer with minimality for each line. |
| `Part2Spec.lean` | Part 2 uses the same `MinCost`, but the part 1 search is quadratic and too slow for the kernel at 20000 cells, so part 2 is proved from a certificate. `chk_prints`: a single linear pass over the barcode proves that a given instruction list prints it. `conflict_not_fits`: two known cells in the same class mod `p` with different colors rule out every list of length `p`. `minCost_of_cert` and `cost_of_cert` combine the two: if a list of length `m` passes and each `p < m` has a conflict, then the cost is `m`, and it equals the part 1 `cost`. |
| `Part2Cert.lean` | The generated certificate: a list of 1597 instructions, plus one conflicting pair for each `p = 1 … 1596`. The kernel checks it, so it needs no review. |
| `Part2.lean` | The part 2 example: the 14 lines join to the stated barcode, which costs 16, and `rrovbrgogryybvro` prints it. Then `input2_cert` (kernel) and `part2 : MinCost (joined inputRows) 1597 ∧ cost (joined inputRows) = 1597`. |
| `Roofline2.lean` | The facts the assembly relies on: `code_conflict` (one signed compare per pair), `exact_column` (part 2's max/min column check), `cost_eq_one_add_count` (a short line's cost from its conflicting distances, as the kernels count it). |
| `Roofline.lean`, `Floors/` | The roofline. The floor for every algorithm (decision trees, reads, loads), and the floorgen certificates for the compiled loops. It reuses Day 3's machine models (`import Day03.Roofline`). See below. |

Axioms: at most `propext`, `Classical.choice` and `Quot.sound`. The sources use no `sorry` and no `native_decide`.

## C (`day04.c`)

A direct solver. For each barcode it tries `p = 1, 2, …` and stops at the first `p` where every residue class agrees.
It checks both examples first. Part 2 runs the same function on the joined lines. Build and run:

    cc -O2 -o day04 04/day04.c && ./day04 04/input.txt    # part 1: 8001, part 2: 1597

## Checking on the Mac

For the benchmarks: `04/perf/run_bench.command` (macOS or Linux) writes `perf/results_bench_<OS>_<arch>.txt` and the disassembly floorgen reads.

`04/run_day04.command` builds the `Day04` library and prints the axioms. It checks that `InputData.lean` matches
`input.txt`, then builds and runs the C code and compares both answers with the Lean ones. The output goes to
`04/results_mac.txt`.

## A roofline for both parts (`Day04/Roofline.lean`, `Day04/Floors/`, `perf/`)

There are two kinds of floor, as in Day 3:
* a floor for **every** algorithm, from the cells it has to read;
* a floor for **our** kernels on each machine, from the instructions their compiled loops issue and how many
  of each the core can start per cycle (costkit floorgen).

### Every algorithm must read every cell

The model is Day 3's. An algorithm is a decision tree that asks "what is cell `i` of line `k`?", choosing each
question from the answers so far. It must be correct on every document with the given line lengths.

* `DT.reads_of_sensitive`: if changing one cell changes the answer, every correct algorithm reads that cell.
* Start from the document with every cell `r`. Each line costs 1, and so does the joined barcode. Change any
  one cell to `o`. When every line has at least two cells, that line now holds two colors, so a single
  instruction no longer prints it. Its cost rises to at least 2 (`answer_full_lt`), and so does the joined
  barcode's (`cost_joined_ne`).
* `lower_bound1`, `lower_bound2`: so every correct algorithm, for either part, reads every cell of that
  document.
* `load_floor`: cell `(k, i)` is byte `start k + i` of the text (`byteOf_inj`: distinct cells, distinct bytes).
  An algorithm whose cell reads come through loads of `w` bytes issues at least `cells / w` loads.

The input's lines are all at least 2 cells long, 20,000 cells in all (`inputL_facts`):

| Machine | Loads | Rate | Floor (any algorithm, either part) |
|---|---|---|---|
| M2 | 1,250 of 16 bytes | 3 per cycle | **417 cycles** (`any_floor_m2`) |
| Xeon | 313 of 64 bytes | 2 per cycle | **157 cycles** (`any_floor_x86`) |

### The kernels (`perf/day04_fast.c`)

Every version is tested against the plain loops on the input and on 600 random documents before it is
timed. Each time includes reading the text.

* **Reading the lines.** One pass over the text, 8 bytes at a time. Newlines are found with byte tricks, and
  each line becomes one 64-bit word: cell `i` in byte `i`, with `?` and padding as 0. Part 2 writes the words
  end to end to get the joined barcode.
* **Part 1, `simd`.** Cells `i` and `i + d` conflict when both are known and differ. For each shift
  `d = 1 … 7` that is 7 vector operations on two lines at once. The shifts with a conflict form a 7-bit
  set, and a 128-entry table maps the set to the least `p` none of whose multiples is in it. That `p` is the
  line's cost.
* **Part 2, `probe + simd`.** For each `p`, the residue classes in order, as `04/day04.c` does, but for at
  most 64 cells. On the input every `p < 1597` fails within 45 cells of class 0: 12,483 cells in all.
  Only `p = 1597` survives the probe. The exact check is then one pass in order, 16 cells per step: 1,300
  steps. The pass in order matters. `04/day04.c` checks `p = 1597` class by class with stride 1597, which
  takes 80 µs for 20,000 cells on the Xeon.
* `perf/run_bench.command` also builds with `-DCOUNT`, which counts the trips of each loop, and writes the
  disassembly that floorgen reads.

### Floors of the compiled loops (costkit floorgen)

`floorgen` reads each loop from the disassembly and counts the slots each instruction needs on each
resource of the machine profile (issue width, ALUs, SIMD pipes, loads, branches). Loops that run one after
another share the machine, so their slots add per resource. The floor is the largest total divided by that
resource's capacity. Trip counts come from the `COUNT` build: 4022 lines, 2011 pairs of lines, 10,845 probe
steps inside the loop (the first cell of each class is read before it), and 1,300 pass steps.

`floorgen` writes each floor as a core-Lean certificate. They are in `Day04/Floors/`, and `lake build Day04`
checks them. `Day04/Roofline.lean` adds the floors from the Mac's instruction counters: at most 8
instructions start per cycle, and the counters see every instruction of the run, not only the loops
(`p1_issue_floor_measured`, `p2_issue_floor_measured`).

### Measured

The machines:
* **M2 Ultra natively:** macOS, Apple clang 21, with the Mac's counters.
* **The Linux VM on the same Mac:** gcc 11.4.
* **The cloud workspace's Xeon:** gcc 13.3, `-march=native`. The SSE2 kernels are the same as the NEON ones,
  128 bits wide.

Cycles are wall time times the clock measured with dependent adds. Each figure is the best of three runs.
Raw output is in `perf/results_bench_*.txt`.

**Part 1** (cycles)

| | M2 native | M2 VM | Xeon |
|---|---:|---:|---:|
| floor, any algorithm | 417 | 417 | 157 |
| floor, our loops (floorgen) | 32,419 (issue) | 31,925 (issue) | 52,689 (ALU ports) |
| floor, every instruction counted | 42,720 (341,756 at 8 per cycle) | | |
| **simd** | **60,577** | **65,032** | **68,252** |
| of which: reading the lines | 36,067 | 38,843 | 40,378 |
| swar (one line per 64-bit word, no SIMD) | 75,980 | 134,997 | 171,112 |
| plain loops (`day04.c`) | 342,609 | 299,443 | 536,981 |

**Part 2** (cycles)

| | M2 native | M2 VM | Xeon |
|---|---:|---:|---:|
| floor, any algorithm | 417 | 417 | 157 |
| floor, our loops (floorgen) | 31,632 (ALU) | 34,326 (ALU) | 52,127 (ALU ports) |
| floor, every instruction counted | 49,031 (392,241 at 8 per cycle) | | |
| **probe + simd** | **89,116** | **81,487** | **110,548** |
| simd pass for every `p` (no probe) | 366,737 | 378,227 | 430,790 |
| scan in order, one cell at a time | 4,323,564 | 3,441,027 | 3,844,355 |
| plain loops (`day04.c`) | 292,648 | 308,114 | 598,047 |

**How close.** Against the best floor for each machine:
* **Part 1:** 1.42× natively (against the counted-instruction floor), 2.0× in the VM, 1.30× on the Xeon.
* **Part 2:** 1.82×, 2.4× and 2.1×.

Against the plain C:
* **Part 1:** 5.7× (native), 4.6× (VM), 7.9× (Xeon) faster.
* **Part 2:** 3.3×, 3.8×, 5.4×.

**Where the rest goes: branches.** floorgen does not model mispredicted branches, and both kernels have one
the predictor cannot learn.
* **Reading the lines.** An 8-byte word holds 0, 1 or 2 line ends, so the loop that walks them exits at an
  unpredictable point. Reading alone takes 36,000 to 40,000 cycles, against its loop floor of about 16,000
  on the M2 and 23,000 on the Xeon. That is more than half of part 1.
* **The probe.** Each of the 1,596 failing `p` leaves at an unpredictable cell.

A branch-free line splitter is the next win for both parts.

**Against the any-algorithm floor.** The kernels are 145 to 700 times that floor (700 is part 2 on the Xeon), far
closer than Day 3's 2,000 to 4,000. What is left is the work per line: about 85 instructions to split and score each line.
Reading the 24 KB of text is not the limit.

## Closing in on the roofline: hand-written assembly (`asm/`)

The floors above were for the first fast versions. Most of their time went to unpredictable branches. This
section replaces those versions with branch-free algorithms, then writes them by hand in assembly for both
machines. Each step is checked by a proof, a superoptimizer search or an exhaustive test.

| File | What it is |
|---|---|
| `asm/day04_aarch64.S` | NEON kernels for the M2 (macOS and Linux) |
| `asm/day04_x86_64.S` | AVX-512 (F, BW, VBMI, VBMI2) kernels for the Xeon |
| `asm/check/encode_search.py` | exhaustive search over a grammar of encodings for the per-pair test (below) |
| `perf/day04_fast.c` | C prototypes of the same algorithms (`v2`), the glue that calls the assembly (`-DD4ASM`), the tests and the timer |
| `Day04/Roofline2.lean` | the facts the kernels rely on |
| `Day04/Floors/Asm*.lean` | floorgen's floors for the assembly loops, checked by Lean |

### The algorithms

**Part 1, column-major.**
* **Line ends.** On the Xeon, `vpcompressb` gathers the byte numbers of the newlines, 64 bytes per step. On
  the M2, each 8-byte quarter's newline mask (cmeq, AND with bit weights, three `addp`) looks up its
  positions in a 256-entry table. The pointer that collects them moves forward by counts computed in SIMD
  (`cnt`), not by counts loaded from a table. That one change took the step from about 7 to 4.5 cycles,
  because a store address that depends on a load stalls the loads behind it.
* **Slots.** Each line's 8 bytes go into a slot, with every byte doubled. On the M2 that is one `lsl #1`
  of the word: every text byte is below 0x80, so no carry crosses a byte. On the Xeon, `vpermi2b` builds 8
  lines at once from 128 bytes of text, already in the column order the next step needs.
* **Columns.** 16 lines (NEON: `ld4` and `uzp`) or 64 lines (AVX-512: an 8 x 8 qword transpose) at a
  time, so that register `R[j]` holds cell j of every line.
* **Conflicts.** For two codes, (2a ^ 2b) read as a signed byte is > 0 exactly when both cells are colors
  and they differ (`code_conflict`). So for each distance d = 1..7, D_d = (signed max over j of
  R[j] ^ R[j+d]) > 0 marks the lines with a conflict at distance d: 28 XORs, 21 maxes and 7 compares per
  group.
* **The count.** A line's cost is 1 + the number of q in 1..7 for which bad_1, ..., bad_q all hold, where
  bad_p is "a conflict at some distance that p divides" (`cost_eq_one_add_count`). So per group the total
  is seven popcounts of nested ANDs (general registers on the Xeon, byte subtractions on the M2).

**Part 2, probe then exact.**
* **Join.** The cells without newlines, doubled: `vpcompressb` on the Xeon, a table shuffle (`tbl`) per
  8-byte quarter on the M2.
* **Probe.** For each p, compare J[0..64) with J[p..p+64) (48 lanes on the M2). Lane l compares cells l and
  l + p, which are in the same class mod p whatever p is, so a lane with a conflict proves p fails. On the
  input only 897 and 1597 get past the probe on the Xeon (114, 897, 956 and 1597 on the M2). That is
  1.3 to 2.4 cycles per p, with no branch the predictor misses.
* **Exact.** For a p that gets past the probe, every column: unsigned max of the codes and unsigned min of
  the codes ^ 0x80. A column holds at most one color exactly when max ^ 0x80 = min (`exact_column`). A
  lane past p holds later rows of class lane - p, so no lane needs a mask.

### What is checked

| Claim | How |
|---|---|
| One signed compare per pair decides "both colors, different" | **proved** (`code_conflict`, all 49 pairs) |
| No encoding is needed, or a cheaper one exists | **searched**: `encode_search.py` tries 1,558 one-constant byte encodings x 4 pair combinations x 4 folds on all 49 pairs. With no encoding (raw bytes) there is **no** solution, so one operation per cell is the least in that grammar. There are 147 one-operation solutions, and doubling is one of them. |
| A short line's cost = 1 + the count the kernels add | **proved** for every line of at most 8 cells (`cost_eq_one_add_count`; the 128 cases of the seven `bad` bits by `decide`) |
| The column check of part 2 | **proved** for any column (`exact_column`) |
| The probe only rejects p that fail | **proved** in part (`conflict_not_fits`, `Part2Spec.lean`: a conflict in one class rules out p) |
| The assembly computes the answers | **tested exhaustively**: every line of 1..8 cells over `r o y g b v ?` (6,725,600 lines), alone, with and without its newline, against `04/day04.c` for both parts, on all three machines. Also 600 random documents (empty lines, lines too long, missing final newline) and the input |
| The assembly's byte lanes implement those facts | **proved** (z3, `asm/check/lane_equiv.py`, reading `day04_x86_64.S`): `d4_join`'s doubling then `d4_probe`'s xor and signed compare set a lane's bit exactly when its two cells are different colors; `d4_exact`'s starting values, max / xor / min per row and final ternlog flag exactly the columns with two different colors (columns of 1 to 5 cells); `d4_p1`'s signed maximum of the pairs' xors flags exactly a conflict d apart, for every d = 1..7 |
| Floors of the assembly loops | **proved** (floorgen certificates in `Day04/Floors/Asm*.lean`); trip counts from the `COUNT` build and the loop structure |
| Memory safety of the assembly (asmsafe) | **not done yet**. The kernels clamp or bound their addresses for it (`contract:` lines at the top of each file), but certificates have not been generated |

### How the times improved

![Cycles for each part of the 4,022-line input, per version, on a log scale. On the M2: part 1 313,790, 60,577, 31,538 and 16,362 cycles for plain C, the first fast C, the branch-free C and the assembly; part 2 320,549, 89,116, 15,678 and 9,445; against assembly floors of 10,609 (part 1) and 8,422 (part 2) and 417 cycles for any algorithm. On the Xeon: part 1 536,981, 68,252, 10,862 and 10,345; part 2 598,047, 110,548, 8,067 and 6,679; against floors of 5,728, 3,263 and 157.](images/speed.svg)

Each point is the cycles for one part of the input, from memory, on a log scale: solid line and dots
for part 1, dashed line and squares for part 2. The dashed horizontal lines are proved floors.

### Measured (cycles, best of three)

| | M2 native (Apple clang) | M2 VM (gcc) | Xeon |
|---|---:|---:|---:|
| **Part 1** | | | |
| floor, any algorithm | 417 | 417 | 157 |
| floor, assembly loops (floorgen) | 10,263 (issue) | 10,263 | 5,728 (512-bit ports) |
| floor, every instruction counted | 10,609 (84,868 at 8 per cycle) | | |
| **assembly** | **16,362** | **16,584** | **10,345** |
| C, branch-free (`v2`) | 31,538 | 29,233 | 10,862 |
| first fast version (`simd`, above) | 60,577 | 65,032 | 68,252 |
| plain loops (`day04.c`) | 313,790 | 360,503 | 536,981 |
| **Part 2** | | | |
| floor, assembly loops (floorgen) | 7,216 (issue) | 7,216 | 3,263 (ALU ports) |
| floor, every instruction counted | 8,422 (67,370 at 8 per cycle) | | |
| **assembly** | **9,445** | **11,327** | **6,679** |
| C, branch-free (`v2`) | 15,678 | 20,941 | 8,067 |
| first fast version (`probe + simd`, above) | 89,116 | 81,487 | 110,548 |
| plain loops (`day04.c`) | 320,549 | 308,817 | 598,047 |

* **On the M2 natively:**
  * Part 2 runs 1.12x the floor set by counting its instructions: 9,445 cycles against 8,422.
  * Part 1 runs 1.54x: 16,362 against 10,609. Its pieces, measured one at a time (in the VM, same core): line ends 4,500 cycles,
    length check 1,000, slots 3,000, columns and count 8,200. The last is close to its SIMD floor (about
    108 operations per 16 lines at 4 per cycle, 6,800), plus about 1,000 for `ld4`.
  * Against the first fast versions: 3.7x faster for part 1, 9.4x for part 2. Against the plain
    loops: 19x and 34x.
* **On the Xeon:**
  * Part 1 runs 1.8x its loop floor (10,345 against 5,728). The assembly is only 5% faster than the C
    prototype, which builds the slots with gathers. The 512-bit shuffle port is the limit: about 75 shuffles per 64 lines.
  * Part 2 runs 2.0x its floor (6,679 against 3,263).
  * Against the first fast versions: 6.6x for part 1, 17x for part 2.
* **Against the any-algorithm floor** of 417 cycles (157 on the Xeon), what is left is about 21 instructions
  per line of part 1, and the 1,596 probes of part 2. Reading the text takes about 1,250 loads.

The numbers come from `perf/run_bench.command` (raw output in `perf/results_bench_*.txt`, the assembly's
disassembly in `perf/day04_asm_*.dis`).
