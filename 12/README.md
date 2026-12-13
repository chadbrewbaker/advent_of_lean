<!-- advent-riddle:start -->
## The riddle: Door 12 · The Unfathomable Workshop

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down and in [`index.html`](index.html).

![Day 12, part 1: the plan of Santa's workshop, a big square split into three by three blocks, each split again into three by three rooms, each room a little maze of black walls with one doorway in the middle of each side, so that the corridors join up from room to room. Dotted arrows go in at the middle of the left wall and out at the middle of the right. On the left an elf holds the schematic, a sheet that lists a room by name with two little grids: the rooms to put inside it, and its walls and floor. On the right two elves stand by crates and a jar of thunder from the train, and one asks: receiving is in the back; fewest steps from the left wall to the right wall?](images/day12-story1.svg)

At long last the long train rolls in at the station \
by **Santa's own workshop**: our trip's destination! \
All the cargo we carried, the thunder, the pi, \
must go **back to receiving**. "Just bring it on by!"

But an Elf hands a **schematic**: it isn't a map, \
for a workshop this big wouldn't fit on your lap. \
Some new **space-warping** science has folded it in: \
there are **rooms** inside rooms inside rooms. Let's begin.

Every room has a **name** that's a single letter, \
and **two diagrams** under it (two make it better). \
The **recursive** one's names in a square: in each spot \
goes a whole other room, and in *those*, rooms, a lot!

The **mundane** one's the room as you'd walk it, and there \
every **#** is a wall, every **.** is floor space to spare, \
with one **door** in the middle of each outer wall, \
so the rooms that sit side by side join, one and all.

Now the **workshop** is room **T**, recursive, and then \
it's **expanded eight more times**, then mundane again. \
From a floor in the **leftmost** column, what's the least \
count of steps to the **rightmost**? Then on to the feast!

> #### The riddle
>
> Room **T**'s recursive square is all **T**, three by three, \
> and its mundane plan is a **plus** (`#.#`, `...`, `#.#`, you see). \
> Deploy it recursive, expand it **once** more, then mundane: \
> from the left wall to right, what's the fewest-step lane?

---

### The second door: everything else

![Day 12, part 2: the receiving department at the back of the workshop. A board on the wall reads STARS DELIVERED and holds two stars for each of the twelve doors: twenty-three are filled in, and the last one is hollow, with little rays around it. A bearded elf leans on the RECEIVING counter, in front of a bulging sack marked CHRISTMAS MAGIC that gives off sparkles, and says: magic, we've got plenty; just bring everything else! Stacks of crates are labelled THUNDER, PETRICHOR, NEUTRINOS, MAGIC SMOKE, PIXIE DUST, UNCERTAINTY, PARABOLAS and TIME CRYSTALS; one elf carries a crate marked PI, another holds up a jar of thunder with a lightning bolt, and a third stares at a handful of pixie dust.](images/day12-story2.svg)

On the walk to the back, every station you pass \
has some Elves running low. There's no **thunder** (alas!) \
for the drums and the weather books; candles and soap \
need some **petrichor**; science kits, wands have no hope

without **neutrinos**, **magic smoke**, **pixie dust**; \
and the dice-makers' **quantum uncertainty**'s bust. \
There's no **parabola**, no **pi** for the art, \
and the clocks need **time crystals** to give them a start.

At **receiving**, at last, they've got one thing to spare: \
there is **Christmas magic**, and plenty, in there! \
So the rest is for you: bring it all through the door, \
every star from the trip, and they'll ask for no more.

> #### The riddle
>
> Every door of the calendar gives you two stars, \
> and there are **twelve** doors in all (twelve open boxcars). \
> But the very last star is for bringing the rest: \
> how many come first, to complete the whole quest?

---
<!-- advent-riddle:end -->
# Day 12: Unfathomable Workshop

AI-assisted (Claude), human review required.

The schematic lists 36 rooms. Each has a one-character name, a 19 × 19 recursive diagram (room names) and a
19 × 19 mundane diagram (walls and floor) with one doorway in the middle of each outer wall. The workshop is
room T deployed recursively, expanded 8 more times, then every room deployed mundanely: a map 19^10
(about 6.1 × 10^12) cells on a side. Part 1: the fewest steps from a floor cell in the leftmost column to one
in the rightmost.

Answers: part 1 **999931864271214**; part 2 **all 23 other stars delivered** (a checklist; see below).

## The method (`day12.c`)

Call a room deployed recursively k levels deep a level-k block: level 0 is its mundane room (side 19), level
k is a 19 × 19 grid of level-(k − 1) blocks (side 19^(k+1)). The workshop is room T's level-9 block.

* Every mundane room is a box with four doors, at the middles of its sides. Its door-to-door distances come
  from a breadth-first search inside it (36 rooms, 4 searches each). The rooms are pipes: straight runs,
  bends, tees, crosses and dead walls.
* **The condition:** in every recursive diagram, the blocks along an edge other than the middle one have
  no way from their outward door to any other of their doors. Then their outward doors are dead ends, and
  every level-k block is again a box with four doors at the middles of its sides (the outward doors of its
  middle edge blocks). The program checks this at every level, against the level below's distances; the
  input satisfies it at all nine.
* A level-k block's door-to-door distances then come from its children's by Dijkstra over the children's
  doors (4 · 19² = 1,444 nodes): through a child from door x to door y costs the child's distance, and a
  step from a door to the touching door of the next child costs 1.
* The workshop's only left-column floor cell that leads anywhere is its left door, and likewise on the
  right, so the answer is room T's level-9 left-to-right distance. Room T's left-to-right distances by
  level: 30, 1286, 39102, 1206974, 36998810, 1133806722, 34746249520, 1064789601934, 32630024359210,
  999931864271214 (each about 30.6 times the last, against 19 times the side).

With `--flat K` the program also searches the map of a level-K block cell by cell. At levels 1 and 2
(361² and 6,859² cells) it gives the same 1286 and 39102 as the block method. The puzzle's example breaks the
condition (room T's diagram has doors that lead inside along its top edge, off the middle), so the block
method refuses it; with no expansion (25 × 25) the program searches it cell by cell: 40, as in the text.
Its 19472200 after 8 expansions needs a different method and is not reproduced.

    cc -O2 -o day12 day12.c && ./day12 input.txt [start room] [expansions] [--flat K]

It takes about 0.7 s (without `--flat`; the Dijkstra is the simple O(V²) kind).

## Part 2

Part 2 asks no new question. The receiving department has plenty of Christmas magic; you only have to
deliver everything else, that is, every other star of the calendar. So it is a checklist: the last star is
earned when both stars of days 1 to 11 and part 1 of day 12 are in, **23 stars**.

* `day12_part2.c` reads `stars.txt` (one "day part answer" per line, the answers from each day's README),
  checks that each of the 23 stars is there exactly once, and prints `part 2: the last star is yours (all 24)`.
  With a star missing it names it and says `not yet`.
* `Day12/Part2.lean`: `Star`, `needed` (the 23, `needed_length`), `Delivered earned` (every needed star is in
  `earned` with an answer), `stars` (the same list as `stars.txt`), `part2 : Delivered stars` by
  `decide +kernel`, and `part2_needs_part1` (without day 12 part 1 the list is not complete). None of the three
  depends on any axiom. The answers here are data: each day's own library proves (or its C program computes)
  its answer, and this file does not import them, so the theorem says the list is complete, not that its
  entries are right.

        cc -O2 -o day12_part2 day12_part2.c && ./day12_part2 stars.txt

## Lean (`Day12/`, core Lean 4.30, no Mathlib)

* `Spec.lean`: `Room` (name, recursive diagram, mundane diagram), `cell s k x i j` (the character at row
  i, column j of room x's level-k block, by the definition above), floor cells, walks (each step up, down,
  left or right between floor cells), `Across` (a walk from the leftmost column to the rightmost),
  `MinSteps s k x n` (some walk across takes n steps and none takes fewer), `Answer s n := MinSteps s 9 'T' n`;
  `minSteps_unique`, `answer_unique`.
* `Cert.lean`: a fewest-steps certificate for a block small enough to list: a walk, and a labelling of the
  cells that is 0 on the left column's floor, changes by at most one between floor neighbours and is at
  least n on the right column's floor (`certOk`); `minSteps_of_cert` proves `MinSteps` from it.
* `ExampleData.lean`, `Examples.lean`: the example; `ex_answer0 : MinSteps example1 1 'T' 40` (the 25 × 25
  map with no expansion), by `decide +kernel` on the certificate (breadth-first distances).
* `Part2.lean`: part 2's checklist (above).
* `Data.lean`, `Part1.lean`: the input, line for line (`render` prints it back); `input_shape`: every
  diagram is 19 × 19, every name in a recursive diagram is listed, and every mundane room's openings are in
  the middles of its walls.

What is not in Lean: the answer at level 9, and the condition at levels 1 to 9 (the C program checks it).
The theorem that the condition makes the block method exact is the next step. A cell-by-cell certificate
for the input's level-1 block (361 × 361) was tried and is too slow for the kernel with these list-based
definitions. No `sorry`, `admit` or `native_decide`; the theorems rest on `propext` and `Quot.sound` at most.

`check/gen_lean.py` writes `ExampleData.lean`, `Examples.lean` and `Data.lean`.

## Fast versions (`perf/day12_fast.c`)

`cc -O3 -o day12_fast perf/day12_fast.c && ./day12_fast input.txt [calls] [more inputs]` checks every version
against the reference on each file given, then times them (`D12_ONLY=v11` times one; `D12_SKIPREF=1` checks
against v1 instead of the slow reference). All are the block method; they differ in how a block's 4 x 4 door
distances are found from its children's.

| | |
|---|---|
| ref | `day12.c`'s method: for every room at every level, four Dijkstras (one per door) over the 4 N^2 child doors, each picking the nearest node by a linear scan, O(V^2) |
| v1 | a hand parser over the text in memory; Dijkstra with a binary heap (lazy deletion) |
| v2 | three searches per room instead of four (the distances are symmetric), each stopping once its target doors are settled |
| v3 | only what the workshop uses: room T alone at the top, and only its left-to-right distance; below it only the rooms in the diagrams above |
| v4 | each child's distances as a short list of open ways; a step into a child's door that leads nowhere else is not pushed |
| v5 | a 4-ary heap. No gain on the M2 (1.01x v4) |
| v6 | the search's arrays and neighbours from tables, keys and nodes side by side. No gain on the M2 (1.00x v4; 0.86x on the Xeon) |
| v7 | **contracted graphs**: each room's block graph with the dead doors left out and every chain of doors with only two ways folded into one edge whose length is a constant plus a sum of child distances. The shape depends only on which child distances are finite, the same at every level here, so it is built once per call (and rebuilt if the pattern ever changes); per level only the sums are redone. On the input: 109 nodes and 171 edges a room on average, from 1,444 doors |
| v8 | **elimination programs**: each contracted graph compiled once into a straight-line program over lengths, by eliminating the inner nodes fewest-neighbours first (for each pair of a node's neighbours, w(a,b) = min(w(a,b), w(a,u) + w(u,b))); a 4 x 4 Floyd-Warshall finishes. Per level a room is its edge sums, its program and the closure: no heap, no search. 6,100 operations for all 36 rooms |
| v9 | cheaper setup: level 0 on a walled copy of each room from three doors with a stamp instead of clearing; the rooms each level needs from bit masks of children; the elimination order from buckets instead of a scan |
| v10 | the contracted graphs by walking chains instead of merging edges. Rejected (1.21x v9 on the M2): without pruning the dead ends first it keeps 8,958 nodes instead of 3,934, and the programs grow |
| v11 | v9 with no divisions in the builder (each room's children as a flat array, neighbours from a table); the setup steps kept as separate functions |
| v12 | v10's chain walk after cutting back the dead ends. Rejected (1.03x v9): still 7,337 nodes, as dead ends that leave a door with two ways are not folded again |

### Measured

M2 native (Apple clang 21, counter cycles, `bench/run.sh`, jobs 4099 and 4101); Xeon (gcc 13, ns, cloud 2.30 GHz,
best of three runs). One call parses the schematic and does all nine levels.

| | M2 cycles | M2 instructions | Xeon ns |
|---|---:|---:|---:|
| part 1 ref | 2,639,227,802 | 6,451,503,879 | 906,240,935 |
| part 1 v11 (frozen) | **3,723,877** | 8,715,697 | **1,875,148** |

From ref to v11: 709x on the M2, 483x on the Xeon. Per version on the M2 (`day12_fast`, microseconds per call,
job 4099): ref 783,203; v1 13,706; v2 9,961; v3 9,019; v4 5,503; v7 1,882; v8 1,575; v9 1,135; v11 1,079.
Where v11's 8.6 million instructions go (`perf/profile/`, `bench/profile.sh`, exact counts of the frozen M2
assembly): building the contracted graphs 46%, running the programs 23%, compiling them 18%, the mundane rooms
5%. The levels themselves are cheap (49,441 edge sums and 48,980 min-plus operations per call); the setup, which
touches each of the 36 x 1,444 doors once, is the rest. An issue floor of 8 instructions a cycle would be
1.09 million cycles: measured 3.4x that, at 2.3 instructions a cycle (the builder's loads depend on each other).

`santa tune` on the M2 (25 interleaved rounds each, with a same-code control): v7 / v6 0.340x, v8 / v7 0.855x,
v9 / v8 0.716x, chained, 25 of 25 each (job 4098); v11 / v9 0.960x (25 of 25), v10 / v9 1.215x and
v12 / v9 1.035x rejected (job 4097); the setup steps as separate functions / inlined 0.985x (19 of 25,
p = 0.015; job 4100). Every version agrees with the reference on the input, the 8 bench schematics and 60 more
random ones. ASan + UBSan: clean.

## The serialized assembly (`bench/day12/`)

`bench/day12/solutions/repo_best.c` is v11; `ref.c` is `day12.c`'s method. Part 2 reads nothing (it returns
the 23 stars before the last). `bash bench/freeze.sh 12` froze the compiled assembly for each platform:
`bench/day12/frozen/repo_best.{Darwin_aarch64,Linux_aarch64,Linux_x86_64}.s` (Apple clang 21 on the M2, gcc 11 on
the VM, gcc 13 on the Xeon), each header with the SHA-256 of every source; `freeze.sh --status`: every frozen
file matches its sources. The frozen build passes `--check` on all three platforms. `answers.tsv` lists the
input and 8 random schematics from `make_inputs.py` (N from 11 to 23, 20 to 48 rooms: mazes with dead-end
doors placed so that every block at every level satisfies the block method's condition, and open rooms with
an open middle row so the workshop can be crossed).

## Running it

`12/run_day12.command` (double-click on the Mac) builds `Day12`, prints the axioms, checks the Lean
schematic against `input.txt`, and runs the C program (with the cell-by-cell cross-check at level 2), the
example and the part 2 checklist. It writes `12/results_mac.txt`.
