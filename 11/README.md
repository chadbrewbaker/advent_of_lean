<!-- advent-riddle:start -->
## The riddle: Door 11 · The Sprawling Warehouse

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down and in [`index.html`](index.html).

![Day 11, part 1: the inside of an endless warehouse, rows of shelves stacked with crates running off into the distance. On a desk sits an old computer with a dark screen and crossed-out eyes, a coffee cup tipped over beside it and coffee dripping off the edge. An elf holds up a sparkling rock, and another elf jumps in surprise. The bearded warehouse manager holds a long fan-fold printout of the program: acc = acc + 48 if acc is below 460, acc = 1538 - acc, and so on, and says: pi is item 2026; start the accumulator there and run every line once, top to bottom.](images/day11-story1.svg)

The train stops by a **warehouse** that goes on and on, \
with its shelves stretching off till the far end is gone. \
Here the North Pole keeps all of its useful supplies, \
and today it's **the hard copy of pi** that they'll prize.

But a storm felled a tree, and the lights all went dark, \
and one Elf found a rock on a walk in the park. \
(It was cool!) And her friend got so thrilled, he let out \
such a whoop that an Elf far away, with a shout, \
spilled his **coffee** all over the **only machine** \
old enough to know where every item has been.

There's a **backup**: the software, in lines on a sheet, \
but no computer to run it. So you'll do the feat! \
Its machine keeps one number, and that number's "**acc**" \
(the **accumulator**), with two kinds of line to track:

**acc = acc + X** (add X on to acc), \
and **acc = X − acc** (take acc off X, back). \
And a line may end "**if acc < Y**" or "**> Y**": \
if that's false, skip the line, and just let it go by.

Pi is item **2026**: put that in acc, \
run each line, top to bottom, once (no going back!), \
and the number that's left at the end is the place \
where they keep the hard copy. Off you go! It's a race!

> #### The riddle
>
> Here's a three-line program (the item is **7**): \
> `acc = acc + 5` · `acc = 20 - acc if acc > 10` · `acc = acc + 3 if acc < 6`. \
> Start the acc at that seven, and run every line: \
> what's left in the acc? That's the shelf you must find.

---

### The second door: the other way round

![Day 11, part 2: two elves stand by a large open book, the Warehouse Logistics Software Operation Manual, whose page shows that a location goes in and an item number comes out. To the right, a long number line runs from minus infinity to plus infinity; many dots scattered along it send dashed arrows down into one machine whose screen reads 2026. One elf asks how many locations give 2026.](images/day11-story2.svg)

At the shelf there's no pi, just a **manual**, and, oh! \
It was all **misremembered**: the software, you know, \
takes a **location** in, and the number it gives \
at the end is the **item** that there on that shelf lives.

And locations can be any whole number at all, \
even **negative** ones! Now, pi's pages could sprawl \
over **many** locations, and none can be missed: \
how many locations give **2026**? Make the list!

> #### The riddle
>
> The same three lines. But now count every start \
> (any integer, negatives too, play their part) \
> that comes down to a **7** at the end, line by line. \
> How many are there? (Some lines skip. That's fine.)

---
<!-- advent-riddle:end -->
# Day 11: Sprawling Warehouse

AI-assisted (Claude), human review required.

The warehouse's logistics software is a straight-line program for a machine with one register, the
accumulator. Each line is `acc = acc + X` or `acc = X - acc`, optionally guarded by `if acc < Y` or
`if acc > Y` (a guarded line does nothing when its guard fails). Start the accumulator at item 2026, run every
line once from top to bottom, and the accumulator is the location ID.

Part 2: the software really maps a location ID (any integer, negative ones too) to an item number. Count
the location IDs that it maps to 2026.

Answers: part 1 **22731085**; part 2 **143417555920076**.

## The shape of the input

175 lines, no jumps, no trailing newline. The constants reach about 8 × 10^13 (47 bits), so 64-bit arithmetic
is enough with room to spare; the C program checks every add and subtract anyway.

## Lean (`Day11/`, core Lean 4.30, no Mathlib)

* `Spec.lean`: `Op` (`add X`, `sub X`), `Guard` (`always`, `lt Y`, `gt Y`), `Instr`, `Instr.exec` (apply the
  operation only when the guard holds), `run p a` (a left fold, top to bottom), `item = 2026` and
  `Answer p n := run p item = n`, over exact integers. `answer_unique`; `run_append` (running `p ++ q` is
  running p, then q); `sub_sub` (an unguarded `acc = X - acc` undoes itself). `Program.render` prints a program
  in the puzzle's own syntax.
* `Examples.lean`: the text's single instructions (11 → 8 → 85; from 90 the guarded `+ 10` gives 100, and a
  second time does nothing) and the 12-line example program: `ex_answer : Answer example1 3545`.
* `Data.lean`: the input, line for line (`Program.render input` prints back `input.txt` exactly).
* `Part1.lean`: `part1 : Answer input 22731085`, by `decide +kernel` (the kernel runs all 175 lines with exact
  integers), and `part1_unique`.

## Part 2 in Lean (`Spec2.lean`, `Pre.lean`, `Examples2.lean`, `Pieces.lean`, `Part2*.lean`)

* `Spec2.lean`: `Answer2 p n`: there is a list of n distinct integers, and x is in it exactly when
  `run p x = 2026`. `answer2_unique` (two such lists have the same length).
* `Pre.lean`: the program run backwards on lists of intervals. One line sends into [lo, hi] at most two
  intervals of accumulators: the operation undone, clipped to where the guard holds, and [lo, hi] clipped to
  where it fails. After each line the two lists are merged by left end and touching intervals joined.
  `mem_preRun`: x lies in `preRun p S` exactly when `run p x` lies in S, for every program and list (merging
  and joining included). `count_of_gapped`: a list sorted with gaps holds exactly the sum of its interval
  lengths. `answer2_of_check` puts them together; `answer2_of_pieces` does the same with the work split into
  pieces (cut by the accumulator's value after the top lines), whose counts add up because no ID lies in two
  pieces.
* `Examples2.lean`: the example: `ex2_answer : Answer2 example1 40`, the 40 IDs listed exactly as in the
  text (`ex2_ids`), and each of them run forwards to 2026 (`ex2_forward`).
* `Part2.lean`: `part2 : Answer2 input 143417555920076` and `part2_unique`. One backward pass over the whole
  input needs more memory than the kernel should use (about 150 kB per interval per line; the pass handles
  about a million interval-lines), so `Pieces.lean` runs the bottom 135 lines backwards from [2026, 2026] (224
  intervals) and cuts that list into 98 pieces at values found by `check/cuts.py`; each piece is run back
  through the top 40 lines by its own `decide +kernel` (`Part2a` to `Part2d`, 25 pieces each, checked one
  after another within a file). The kernel checks the cuts and counts; it does not trust them.

`part1`, `ex_answer`, `ex2_ids` and `answer_unique` depend on no axioms; `run_append` and `sub_sub` on
`propext` and `Quot.sound`; `part2`, `ex2_answer`, `mem_preRun` and `answer2_unique` on `propext`,
`Classical.choice` and `Quot.sound` (through core list lemmas). No `sorry`, `admit` or `native_decide`.
Building part 2 takes about 7 minutes per file on a 2-core cloud machine (4 files of 25 pieces, about 16 s
and 2.2 GB each piece; two files at a time).

## C (`day11.c`)

Reads the program line by line, parses each line strictly (any other text is an error, with its line number),
and runs it from 2026, or from the item number given after the file name. 64-bit, with overflow checks.
Part 2 is the same backward pass on intervals (sorted with `qsort` and joined after each line), then a spot
check: both ends of every interval run forwards to the item, and the number just past each interval does not.

    cc -O2 -o day11 day11.c && ./day11 input.txt
    part 1: 22731085   (175 lines)
    part 2: 143417555920076   (127154 intervals)

It takes about 0.1 s. The intervals stay at one for the bottom 120 lines, then grow fast: each guarded
`acc = X - acc` folds the number line in two. On the example it prints 3545 and 40.

## Fast versions (`perf/day11_fast.c`)

`cc -O3 -o day11_fast perf/day11_fast.c && ./day11_fast input.txt [calls] [more inputs]` checks every version
against the reference on each file given, then times them (`D11_ONLY=v7` times one).

| | part 1 | part 2 |
|---|---|---|
| ref | strtoll parse into an array, then run | backward pass on interval lists, both pieces of each line qsorted and joined (`day11.c`) |
| v1 | hand parser (fixed line shapes), fused with the run | the same pass without sorting: the guard's threshold separates the skipped part from the undone part, so the new list is one piece then the other, each copied in order |
| v2 | v1 | the set as a shared tree: a node is two earlier sets, each seen through a map v -> +-v + t, on opposite sides of a threshold. Unguarded lines change only the root's map; a guarded line cuts the tree twice (one path down each, every other subtree shared) and joins the results; counts live in the nodes |
| v3 | 8 digits per 64-bit load (SWAR) | v2 with that parser. Rejected (1.07x v2 on part 1, M2) |
| v4 | v1 | nodes keep their children's hulls; a cut walks one path in a loop |
| v5 | v1 | v4 with each node's own hull and the maps side by side |
| v6 | v1 | v5 with the two cuts of a line walked down together while they share a path. Rejected (no gain: the paths part early) |
| v7 | two digits per step (the multiply-add chain halved) | v5 with that parser |
| v8 | four digits per step | v5 with that parser. Rejected (1.10x v7 on part 1) |

On the input v2 to v7 make 1,698 nodes in 188 cuts, walking 3,098 levels; the lists of v1 hold up to
127,154 intervals and about a million interval copies in all.

### Measured

M2 native (Apple clang, counter cycles, `bench/run.sh`, job 4091); Xeon (gcc 13, ns, cloud 2.30 GHz).

| | M2 cycles | M2 instructions | Xeon ns |
|---|---:|---:|---:|
| part 1 ref | 13,934 | 76,801 | 4,118 |
| part 1 v7 (frozen) | **4,166** | 17,438 | **1,243** |
| part 2 ref | 53,864,946 | 195,702,642 | 35,374,843 |
| part 2 v5 (frozen, job 4088) | 59,407 | 301,843 | 21,539 |
| part 2 v7 (frozen) | **58,166** | 300,077 | **21,896** |

From ref to v7 on the M2: part 1 3.3x, part 2 926x (Xeon 3.3x and 1,616x). Floors (8 instructions a cycle on
an M2 core): part 1 2,180 cycles (measured 1.9x), part 2 37,510 (1.55x): the tree walk runs at 5.2
instructions a cycle, each level waiting on the node address of the one before.

`santa tune` on the M2 (25 interleaved rounds each, with a same-code control): v4 / v2 0.648x and v5 / v2
0.647x on part 2 (25 of 25; job 4087), v3 / v2 1.069x on part 1 (rejected); v7 / v5 part 1 0.778x (25 of 25),
part 2 0.984x (20 of 25), v6 / v5 not worth it (job 4089); v8 / v7 1.098x and 1.027x (rejected, job 4090).
Exact per-call counts of the frozen M2 assembly are in `perf/profile/` (`bench/profile.sh`): `_cut5` is 91% of
part 2.

## The serialized assembly (`bench/day11/`)

`bench/day11/solutions/repo_best.c` is part 1 v7 and part 2 v7; `ref.c` is `day11.c`'s method.
`bash bench/freeze.sh 11` froze its compiled assembly for each platform:
`bench/day11/frozen/repo_best.{Darwin_aarch64,Linux_aarch64,Linux_x86_64}.s` (Apple clang 21 on the M2, gcc on
the VM, gcc 13 on the Xeon), each header with the SHA-256 of every source; `freeze.sh --status`: every frozen
file matches its sources. The frozen build passes `--check` on all three platforms. `answers.tsv` lists the
input and 8 random programs from `make_inputs.py` (shifts, flips, folds and wraps with constants shrinking
from about 2^47 down the program). All versions also agree with the reference on 300 more random programs and
two whose answer is 0. ASan + UBSan: clean on the input and the bench inputs.

## Running it

`11/run_day11.command` (double-click on the Mac) builds `Day11`, prints the axioms, checks the Lean program
against `input.txt`, runs the C program on the example (3545) and the input, and compares the C answer with the
kernel's. It writes `11/results_mac.txt`.
