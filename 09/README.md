<!-- advent-riddle:start -->
## The riddle: Door 9 · The Peaceful Parlor

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down and in [`index.html`](index.html).

![Day 9, part 1: the Peaceful Parlor, an ice cream shop with a striped awning and a giant cone on its roof. Outside stands the broken soft serve machine with its back panel open, showing a small circuit board: two black obstructions in the top-left corner, one straight horizontal trace, and smudged dots where the other traces should be. An elf with a screwdriver studies it, and two elves wait with empty cones.](images/day09-story1.svg)

The train coasts downhill to a parlor of ice \
(**ice cream**, that is: forty flavours! How nice!). \
But the soft serve machine is all silent and stopped. \
"It's broken," the server sighs. Every Elf's face has dropped.

So you borrow a screwdriver, open the back: \
there's a board full of **traces**, in silver and black, \
on a grid. Every square is a **block** (no trace through), \
or a trace in one of six shapes: here are all of them, too:

**|** and **-** run straight; **F**, **7**, **L** and **J** \
are the corners (F joins down and right; read the rest the same way). \
Every trace has two ends. Each one joins, as it should, \
just **two** of its neighbours. Not three. That's no good.

But most of the traces are smudged into **dots**. \
Some you can work out, from the squares round the spots: \
if two sides of a dot can't be joined (a block, or the edge), \
then it joins the other two. And here is the second pledge: \
if two sides are joined up already, that's it: \
the other two aren't. (Two ends, and no more. Not a bit.)

To print a new board, every trace takes some time: \
**|** takes 2, **-** takes 3, **F** 5 and **7** 7 (that's prime), \
**L** 11 and **J** 13, each times **1 + its row + 1000 × its column**, \
counting both from 0 at the top left. (The rows are the solemn \
little stripes going across.) Add them up, and you know \
how long all the traces you're sure of will take. Off you go!

> #### The riddle
>
> Here's a board, six squares wide and four rows from the top: \
> **##....** · **...-..** · **......** · **......**. Now don't stop: \
> find every dot that the two rules can tell, \
> and add up the print time for all the known traces. Well?

---

### The second door: one loop

![Day 9, part 2: the mended circuit board, drawn large, every trace joined into one closed loop that winds through every open tile like a spiral; the newly mended traces are drawn hollow. Below, the soft serve machine pours a swirl into a cone, and three elves celebrate with double and triple scoops.](images/day09-story2.svg)

You print what you know, and the machine gives a cough. \
"It must be **one loop**," says the server. "Not half, and not off: \
every trace on the board, joined end to end, in one ring \
through each square that's not blocked. That's the thing."

That gives a new rule! If a chain has two ends \
that sit side by side, then a join there would bend \
it right round to a loop, but too **small**: there'd be squares \
left outside it. So those two ends are *not* joined. (Take care!)

> #### The riddle
>
> Mend the same board so that all of its traces, combined, \
> make **one loop** through each square that's not blocked. Then you'll find \
> the print time by adding up every trace, as before. \
> What's the total? (And then: one more scoop? Maybe more!)

---
<!-- advent-riddle:end -->
# Day 9: Peaceful Parlor

AI-assisted (Claude), human review required.

A circuit board is a grid of obstructions `#`, damaged traces `.`, and six trace shapes. Each trace
connects in exactly two directions. The task is to deduce as many damaged traces as possible and add up
the print times: cost × (1 + row + 1000 × column).

Answers: part 1 **7917554176**; part 2 **8650695882**.

Part 2 asks for the cost of the fully repaired board, on which all traces form one closed loop through
every tile that is not an obstruction.

## What "deduce" means

Each edge between two adjacent tiles is either connected or not. Three rules find edge facts. First, an
obstruction or an intact trace fixes its edges (none cross the border). Second, a tile with two edges
known connected has no third. Third, a tile whose other two sides are known unconnected connects on the
remaining two. A damaged tile is deduced when all four of its sides are known.

This local deduction is what the puzzle means. It does not mean "forced in every completion". In the
10 × 10 example, z3 finds 8 tiles that have one shape in every completion, yet the puzzle's answer
(1853455) leaves them damaged. The local rules give exactly that answer.

## Lean (`Day09/`, core Lean 4.30, no Mathlib)

* `Spec.lean`: `Derived g e b` is the least set of edge facts closed under the three rules (`given`,
  `two_on`, `two_open`). `Deduced` says all sides of a damaged tile are known and agree with a shape.
  `Answer g n` says that n is the total over intact and deduced traces. `answer_unique` shows two answers
  agree. `shape_unique` shows that when no edge is deduced both ways (`Consistent`), a tile has at most one
  shape.
* `Cert.lean`: a certificate lists every fact and the round in which it was found. `closed` checks that
  every rule applied to the certificate gives a fact already in it, so everything derived is listed
  (`closed_sound`) and the deduction is consistent. `ranked` checks that each fact follows by one rule from
  facts of earlier rounds, so everything listed is derived (`ranked_sound`). `tilesOk` checks the tile codes
  the checks read against the board. `answer_of_cert` reads the answer off a passing certificate.
* `Examples.lean`: the three examples (290521, 50104, 1853455) and the first example's deduced board as
  the puzzle prints it.
* `Data.lean`: the input and its certificate (26 rounds, 36708 facts), written by `check/gen_cert.py`.
  `render` reproduces `input.txt`.
* `Rows/Rows00.lean` to `Rows13.lean`: the kernel checks, 5 rows per theorem and 10 rows per module, that
  the certificate is closed and ranked, and adds up each chunk's print time.
* `Part1.lean`: chains the chunks into `part1`. `part1_unique` shows it is the only answer.

Making the kernel's checks fast took four changes; each was measured on one row of the input.

* The certificate is one number per row: a base-4 digit per edge fact and base-32 per round. A tile code
  is a base-8 digit. The kernel reads a digit with big-number arithmetic, but reading a character from a
  list of characters cost about 3.7 ms and 650 KB.
* The checks count sides (`2 ≤ others onK d`) instead of looping over pairs of directions. Four small
  lemmas, checked by cases, connect the counts to the rules.
* The data lists are written as `a :: b :: []`. Long `[a, b, ...]` literals elaborate into nested `have`s.
* Small theorems go in small modules, because the kernel's cache lasts one theorem and a process's
  memory one module. One file with every chunk ran out of memory at 6 GB. As 14 modules, `lake build Day09`
  takes about 3 minutes on 2 cores (peak about 3 GB across processes) for part 1. Both parts build in 65 s on the M2 Ultra.

## Part 2: one loop

* `Spec2.lean`: `Repair g b` says that b keeps the obstructions and intact traces, puts a trace on every
  damaged tile, makes every connection two-way, and is an obstruction off the board. `Loop g b` says the
  open tiles can be numbered 0, ..., N - 1 so that each connects to the next (the last to the first).
  `Answer2 g n` says some repaired board that is one loop prints in n microseconds.
* `Derived2` adds one rule to part 1's three. `chain`: if a chain of known connections, shorter than the
  loop, turns at every tile, the edge joining its ends is not connected. `derived2_sound` shows every
  derived fact holds on every repaired loop. The proof (`chain_closed`) works like this: with the closing
  edge connected, the chain's tiles would be a set the loop's walk never leaves. Each of them already has
  its two connections inside the chain. So the set would hold all N tiles, but the chain is shorter.
* `Cert2.lean`: the certificate has every edge fact with its round, and the loop numbering with its
  inverse. `ranked2` checks that each fact follows from earlier rounds. For the chain rule the checker
  re-walks the chain itself. `complete` checks that every edge is known. With `derived2_sound`, every
  repaired loop is then the certificate's board (`unique_board`). `shaped` and `looped` check that this
  board is a repaired loop (`boardK_repair`, `boardK_loop`). `answer2_of_cert` concludes that `Answer2 g n`
  holds for the certificate's n, and for no other n.
* `Examples2.lean`: the two repaired examples (662985 and 2663193, each unique), and the first example's
  board as the puzzle prints it.
* `Data2.lean`, `Rows2/Rows00` to `Rows13`, `Part2.lean`: the input's certificate (84 rounds, 19032
  tiles in the loop), checked in chunks like part 1. `part2` shows the answer is 8650695882 and no other
  value.

The deduction also decides every edge without the chain rule's longest chains. `check/gen_cert2.py`
uses chains under 500 tiles. With no limit, one chain has 18952 tiles, and re-walking it would take the
kernel about 7 GB.

## C (`day09.c`)

The C program keeps one state per edge: unknown, connected or not. It sets the given edges, then sweeps
the board applying the two rules until nothing changes. It reads each damaged tile's shape off its four
edges and sums the costs. It stops on a contradiction or a ragged row. Part 2 then alternates the chain
rule with the two rules until nothing changes. It checks that every edge is known and that one walk
visits every open tile, then prints the total. It takes 17 ms and is clean under ASan and UBSan.

## Fast versions (`perf/day09_fast.c`)

Every version runs the same rules to the same fixed point (the rules only add facts, so on a consistent
board the order does not matter) and reads the answer off it.

| version | propagation | part 2's chain rule | the parse |
|---|---|---|---|
| ref (`day09.c`) | sweeps over every tile until nothing changes | walks every chain from its ends, alternating with the sweeps | line by line |
| v1 | a worklist: a tile is looked at again only when one of its edges changes; the two rules as one 256-entry table on the tile's four 2-bit edge states | union-find over connections, each path's two ends kept at its root, checked when two paths join | byte by byte |
| v2 | as v1, one key byte per tile | the ends paired directly: `other[end]` is the other end, so a join is O(1) with no find | |
| v3 | bit-parallel rows (up to 256 columns): masks of known and connected edges; "at least two" as `(a&b)\|(c&d)\|((a\|b)&(c\|d))` over a whole row; a row again only when an edge on its border changes | as v2, fed by the new connections of each row update | |
| v4 | as v3 | as v3, 16-bit arrays | branch-free: a 16-entry table (`pshufb`, `tbl`) on `(ch ^ ch >> 4) & 15` gives each character's class bits, one movemask per bit |
| v5 | each row one vector (GCC/clang `vector_size(32)`: an AVX2 register, two NEON ones) | one 16-bit array without path lengths: all N tiles form one path exactly when there are N - 1 connections | as v4 |
| v6 | as v5 | in three phases: part 1's propagation with no pairing, then the pairing of that state in bulk (horizontal runs by stores alone, vertical connections join them, every end checked once), then incremental | as v4 |
| v7 | as v5, in alternating sweeps (down, then up) instead of a stack: 1,386 row updates on the input instead of 2,104 | as v6 | as v4 |
| v9 | v7 with rows sized to the board: one 64-bit word up to 64 columns, two up to 128, else four (`perf/day09_rows.h` compiled three times; `day09_narrow.h` renames each copy) | as v7 | as v4 |

Tests: every version against `day09.c`'s method on the input and on 6,000 random boards (loops around random
spanning trees with holes, randomly damaged; sizes up to 140 x 140, with and without a final newline).
`santa sanitize` (AddressSanitizer and UBSan, gcc on x86) is clean on the fast versions and on `day09.c` over
the input, the examples, the bench's boards and its own edits of the input. The edits found a hang in
`day09.c`: on the input cut in half the board is inconsistent, a tile can end up with three connections,
and a chain walk went round a cycle forever. Walks are now bounded by N. (On an inconsistent board the
versions may disagree with each other; every puzzle board is consistent.)

### Measured (per call, best of 7 batches of 300 calls)

| | M2 native, cycles | instructions | M2 Linux VM, ns | Xeon, ns |
|---|---:|---:|---:|---:|
| part 1 `day09.c` (ref) | 7,014,488 | 27,352,609 | 2,695,700 | 2,589,477 |
| part 1 v1 | 1,187,568 | 2,158,610 | 300,900 | 433,403 |
| part 1 v2 | 816,900 | 1,423,543 | 263,338 | 347,918 |
| part 1 v3 | 610,122 | 1,776,485 | 178,534 | 171,520 |
| part 1 v4 | 180,589 | 1,197,919 | 57,546 | 60,465 |
| part 1 v5 (= v6) | 146,646 | 754,707 | 44,686 | 47,724 |
| part 1 v7 | **117,181** | 616,132 | **36,114** | **32,288** |
| part 2 `day09.c` (ref) | 20,305,055 | 83,447,377 | 7,144,363 | 6,685,554 |
| part 2 v1 | 2,067,103 | 3,833,908 | 565,851 | 670,574 |
| part 2 v2 | 1,474,618 | 2,808,096 | 416,355 | 499,252 |
| part 2 v3 | 1,050,904 | 2,786,328 | 317,941 | 449,604 |
| part 2 v4 | 572,979 | 2,189,517 | 172,925 | 266,245 |
| part 2 v5 | 563,651 | 1,838,769 | 147,437 | 232,199 |
| part 2 v6 | 342,998 | 1,445,545 | 94,204 | 112,123 |
| part 2 v7 | **304,832** | 1,273,225 | **82,183** | **92,978** |

M2 native: Apple clang, counter cycles (`perf/results_bench_Darwin_arm64.txt`, queue job 4062); the VM: gcc
11, ns; Xeon: gcc 13 in the cloud workspace, ns (a shared machine: runs vary by up to 30%). From `day09.c`
to v7 on the M2: part 1 60x, part 2 67x. `santa accept` on 9 interleaved pairs of M2 cycles (queue job
4059): part 1 v5 against v4 0.81x and v7 against v5 0.80x; part 2 v6 against v5 0.61x and v7 against v6
0.89x (each accepted: 9 of 9 pairs faster, p = 0.004). Part 2 v5 against v4 is undecided (1.03x, 3 of 9):
v5's vectors do not help part 2 by themselves, since pairing dominates it, which v6 then cut.

### v9: the width chosen by the board

v7's rows are always four words, so a 64-column board does four times the vector work it needs. v9 measures
the first line and runs v7 compiled for one, two or four words. The same answers as v7 on the input, the
bench's boards and 3,000 random boards (2 to 140 columns), on gcc 13 (x86), gcc 11 (the VM) and clang.
Per call, median of 5 runs on the cloud Xeon (v7 -> v9):

| board | part 1 | part 2 |
|---|---|---|
| input, 140 x 140 (four words either way) | 31.6 -> 31.6 us | 118.0 -> 117.4 us |
| random_7, 40 x 2 (one word) | 1.6 -> 0.5 us (0.30x) | 2.3 -> 0.8 us (0.34x) |
| random_1, 6 x 6 (one word) | 1.9 -> 0.7 us (0.35x) | 2.4 -> 0.8 us (0.35x) |
| random_2, 20 x 10 (one word) | 2.4 -> 1.0 us (0.42x) | 3.8 -> 1.9 us (0.50x) |
| random_4, 64 x 64 (one word) | 7.9 -> 4.8 us (0.61x) | 15.9 -> 11.7 us (0.74x) |
| random_3, 5, 6, 8 (130 to 200 wide: four words) | unchanged (1.00x to 1.02x) | unchanged (1.00x to 1.02x) |

On the M2 (queue job 4069), v9 against v7, 9 interleaved rounds per board, M2 cycles, `santa accept`:

| board | part 1 | part 2 |
|---|---|---|
| random_7, 40 x 2 | **0.172x** (ACCEPT, 9/9) | **0.262x** (ACCEPT, 9/9) |
| random_1, 6 x 6 | **0.218x** (ACCEPT, 9/9) | **0.238x** (ACCEPT, 9/9) |
| random_2, 20 x 10 | **0.289x** (ACCEPT, 9/9) | **0.387x** (ACCEPT, 9/9) |
| random_4, 64 x 64 | **0.405x** (ACCEPT, 9/9) | **0.515x** (ACCEPT, 9/9) |
| input and random_3, 5, 6, 8 (130 to 200 wide) | 0.994x to 1.004x (UNDECIDED) | 0.997x to 1.001x (UNDECIDED) |

Every accepted row has p = 0.003906. A board 129 to 192 wide would want three words, which GCC's vector types (power-of-two sizes) don't give, so it runs at four.

## Floors (`Day09/Roofline.lean`) and what bounds each part

* **Issue.** An M2 core starts at most 8 instructions a cycle (Day 3's model): part 1 v7's 616,132
  instructions need at least 77,017 cycles (measured 117,181, 1.52x), part 2's 1,273,225 at least 159,154
  (measured 304,832, 1.92x). Kernel-checked.
* **Part 1** issues 5.3 instructions a cycle: 1,386 row updates of about 400 instructions each (a row is
  two NEON registers), and each update is a short chain of dependent bitwise operations on its own row.
* **Part 2** adds 19,032 joins of path ends (every edge of the final loop), each a load of the ends'
  partners and two stores into one 16-bit array. Consecutive connections on one path wait on each other.
  Building the pairing in bulk after part 1's propagation (v6) removed about 40% of that cost.

## Superoptimizing

* **"At least two of four"** (costkit `synth`, spec `d09-th2`): the row update asks it twice per pass (two
  sides connected; two sides not connected). Over `and, or, xor, andn, not` with any constants, no program
  of 6 operations or fewer computes it (refuted in 508 s), and synth's own 7-operation program agrees with
  every input. The grammar is bitwise and every op commutes with truncation, so the width-1 refutation
  holds at every width (santa's `Truncation.lean`, `refutation_transfers`). v5's formula,
  `(a&b)|(c&d)|((a|b)&(c|d))`, is 7 and therefore shortest; `tests/test_synth_d09.py` in costkit checks the
  program and refutes length 4.
* **The classifier**: `(ch ^ ch >> 4) & 15` is different for all ten bytes the board can hold (`#`, `.`,
  the six shapes, newline and the zero padding), so one 16-entry table lookup classifies 16 or 32 bytes.
* **The pairing without lengths**: on a consistent board the connections form paths, so a path holds all N
  tiles exactly when there are N - 1 connections. A count replaces every path's length.

## The serialized assembly (`bench/day09/`)

`bench/day09/solutions/repo_best.c` is v9 for both parts (it was v7 until 2026-12-09 night); `ref.c` is `day09.c`'s method. `bash bench/freeze.sh
09` froze repo_best's compiled assembly for each platform, so building it needs only an assembler:
`bench/day09/frozen/repo_best.{Darwin_aarch64,Linux_aarch64,Linux_x86_64}.s` (Apple clang 21 on the M2, gcc
11 on the VM, gcc 13 on the Xeon), with the SHA-256 of every source in the header. `freeze.sh --status`
reports every frozen file current. The frozen build passes `--check` on all three and runs as fast as the
compiled one (M2, on the input: 113,168 / 286,133 cycles per call against 113,069 / 287,144, job 4069).
`answers.tsv` lists the input and 8 random boards from `bench/day09/make_inputs.py`: 6 x 6 to 140 x 140,
widths across the 64-, 128- and 192-column word boundaries, one without a final newline, each kept only if
part 2's rules repair it completely. To compile on gcc older than 12 (the VM's is 11), the vector shuffles
fall back from `__builtin_shufflevector` to `__builtin_shuffle`.

## Running it

`perf/run_bench.command` runs the tests and the timings of the fast versions and writes
`perf/results_bench_<OS>_<arch>.txt`. `run_day09.command` builds the Lean library and prints the axioms of the main theorems. It checks the
Lean copy of the input against `input.txt`, then builds the C program and compares the answers.
