<!-- advent-riddle:start -->
## The riddle: Door 10 · The Icy Expanse

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down and in [`index.html`](index.html).

![Day 10, part 1: a frozen lake below a shore of snowy pines. Clusters of time crystals stand on the ice like little maze walls, with domed shelters between them. Three box robots on treads wait on the ice, and a dotted path leads one of them to a shelter. An elf on the ice holds a remote control and asks for the fewest steps that put every robot in a shelter, one robot at a time.](images/day10-story1.svg)

The train glides at last to a lake, frozen white, \
where the **time crystals** grow and they twinkle at night. \
(What are they for? Not a soul seems to know. \
But you need lots of them, so the Elves say. And so...)

They are picked by small **robots**. Each robot is stuck \
in a **maze** of its own (the crystals are walls; tough luck), \
and before any picking begins, they must all \
be safe in their **shelters**, each one in its stall.

You can send any robot a word: **up**, **down**, **left** or **right**, \
and it steps one square that way (but a crystal? Not quite: \
it won't step on a crystal). The Elves have the map. \
"What's the fewest words, all told?" asks the chief, in his cap.

> #### The riddle
>
> Here's the map: two small mazes, a robot in each \
> (`@` is a robot, `S` is a shelter, `#` is a crystal): \
> `###########` · `#@...#...@#` · `###.#.#.#.#` · `#S..#S..#.#` · `###########`. \
> Send one word to one robot, one step at a time: \
> what's the fewest words, all told, till both shelters they reach?

---

### The second door: everybody, LEFT!

![Day 10, part 2: on the ice, an elf holds up a tall antenna sending out waves and presses the L button on a control box. Four robots react at once: three slide one step to the left, and the fourth bumps into a cluster of crystals with a 'bonk!' and stays where it is. A bubble explains broadcast mode: one word for every robot; whoever can step, steps.](images/day10-story2.svg)

"Too much chatter!" an Elf cries. "The crystals don't like \
all those words. They go fizzy." (They do. Watch them spike.) \
So instead there's **broadcast**: each word goes to **all**. \
Every robot that can steps that way. If there's a wall, \
it stays put. And a robot already at home, \
if it hears a word it can follow, will roam!

> #### The riddle
>
> The same map, and the same two, but each word goes to both. \
> If a robot can step, then it steps (it's not loath); \
> if a crystal's in the way, then it stays. What's the least \
> words to have both on their shelters at once? Then: a feast!

---
<!-- advent-riddle:end -->
# Day 10: Icy Expanse

AI-assisted (Claude), human review required.

Each region is a grid of crystals `#`, paths `.`, robots `@` and shelters `S`. One instruction moves one
robot one step up, down, left or right, onto a tile that is not a crystal and holds no robot. For each
region, find the fewest instructions that put every robot in its own shelter. The answer is the product
over the regions.

Answers: part 1 **37021630464** (48 · 104 · 84 · 124 · 712); part 2 **677055600**
(25 · 23 · 34 · 72 · 481).

Part 2 (broadcast mode): every instruction goes to all of a region's robots at once, and each one moves if
it can. Find the fewest instructions after which every robot is on a shelter.

## The shape of the input

In the input (and in the examples) every robot is alone in its own maze, a tree, with exactly one shelter.
Robots in different mazes can never meet, so each one walks a shortest path to its shelter, and a region's
minimum is the sum of those distances. The spec does not assume this: it states the general problem, and
the certificate below proves the minimum for any region in which no two robots share a maze.

## Lean (`Day10/`, core Lean 4.30, no Mathlib)

* `Spec.lean`: a configuration lists each robot's tile; `Step` is one instruction (one robot, one step,
  onto a free tile with no robot); `Steps g n` is n of them; `Goal` is every robot on a shelter.
  `MinMoves g n` says n instructions reach the goal from the start and no fewer do; `Answer gs n` says n is
  the product over the regions. `minMoves_unique` and `answer_unique` show the values are unambiguous.
* `Cert.lean`: a certificate gives every tile a distance label L and a component label C. If neighbouring
  free tiles have labels at most one apart and the same C, shelters have label 0, a tile in a robot's maze
  with label 0 is a shelter and one with a positive label has a neighbour one lower, and the robots start in
  different, nonzero components, then the minimum is the sum of the robots' labels (`minMoves_of_labels`).
  No fewer, because one instruction lowers the sum by at most one and the goal has sum 0. That many,
  because walking any robot downhill never runs into another robot (it is in another component). The
  labels are stored one number per row (base-4096 digits; tiles base 4, components base 64), and
  `regionOk` checks every tile in one pass; `minMoves_of_cert` gives the minimum from a passing
  certificate.
* `Examples.lean`: the three examples, 28, 36 and 48 instructions, product 48384 (`ex_answer`).
* `Data.lean`: the input and its certificates, written by `check/gen_cert.py`.
* `Part1.lean`: `part1 : Answer inputRegions 37021630464`, and `part1_unique`. The kernel checks all five
  certificates in about 45 s (the largest region is 49 × 97). `render` gives the input back as text.

All theorems use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no
`native_decide`.

## Part 2 in Lean (`Spec2.lean`, `Examples2.lean`)

* `Spec2.lean`: `bstep g d c` moves every robot one step in direction d if the tile ahead is not a crystal
  and holds no robot when the instruction is given (in the input and examples each robot is alone in its
  maze, so robots never block each other and this reading does not matter). `run` applies a sequence.
  `MinBroadcast g n`: some n instructions end with every robot on a shelter, and none shorter does.
  `Answer2 gs n` is the product; `minBroadcast_unique` and `answer2_unique` show both are unambiguous.
* `Examples2.lean`: the puzzle's three example sequences (21, 16 and 34 instructions) replayed in the model,
  each ending with every robot on a shelter, and the first one passing through the state the puzzle draws
  after instruction 5. These are upper bounds; the matching lower bounds (and the input's answer) come
  from the C search and are not proved in Lean. A proof would need a certificate of A*'s search (all
  joint states with cost plus estimate below the answer: about 230,000 for the input), which is possible
  in principle but large for the kernel.

## C (`day10.c`)

For each region: a breadth-first search from all the shelters gives every tile its distance to the nearest
shelter, and a flood fill finds each maze and counts its robots. If no maze holds two robots, the region's
minimum is the sum of the robots' distances; otherwise the program says so and stops (that case would need a
search over the robots' joint positions, which the input does not need).

Part 2 is a shortest path in the graph of the robots' joint positions. A plain breadth-first search runs out
of memory on region 2 (12 robots, each in its own 17-tile maze), so the program uses A*. The estimate is the
largest distance from any robot to its nearest shelter. One instruction changes each distance by at most
one, so the estimate is consistent and the first goal state taken from the queue is optimal. A joint state
packs each robot's tile number within its own maze into one 64-bit word. Plain BFS (in Python) gives the
same answers for regions 1, 3, 4 and 5.

    $ cc -O2 -o day10 day10.c && ./day10 input.txt
    region 1: 48 (part 1), 25 (part 2; A* expanded 3235 joint states)
    region 2: 104 (part 1), 23 (part 2; A* expanded 26960 joint states)
    region 3: 84 (part 1), 34 (part 2; A* expanded 19774 joint states)
    region 4: 124 (part 1), 72 (part 2; A* expanded 51533 joint states)
    region 5: 712 (part 1), 481 (part 2; A* expanded 128946 joint states)
    part 1: 37021630464
    part 2: 677055600

It takes about 0.2 s.

## Fast versions (`perf/day10_fast.c`)

Every version gets the same answers as `day10.c`'s method (`ref`) on the input and on 400 random inputs
(`bench/day10/make_inputs.py`: perfect mazes and mazes with loops, robots and shelters in the corners or
anywhere, 1 to 12 robots per region, regions kept only if broadcast mode can solve them). Part 1 is a BFS;
nearly all the work is part 2's search, and the gains come from better lower bounds, not faster code.

| version | part 2 |
|---|---|
| ref | A* with the estimate "the farthest robot's distance", joint states in a 2^24-slot hash cleared for every region |
| v1 | per robot a table (next tile, its distance) for each tile and word; a hash sized to the search and cleared only where used; a bucket queue; no collision test (robots in separate mazes cannot meet; checked, else ref) |
| v2 | **pair pattern databases**: for every pair of robots whose mazes' product is at most 2^15 tiles, the exact broadcast distance of the pair from every pair of tiles, by one backward search; the estimate is the largest of them. Region 2 (12 robots): 45,516 expansions -> 123 |
| v3 | a dense table (mixed-radix index, entries stamped per call, never cleared) when all the mazes' product is at most 2^22 |
| v4 | v3 with databases only for mazes of at most 64 tiles (slower: kept as a measured no) |
| v5 | **subsequence bounds** for tree mazes with one shelter (below). Region 5 (2 robots, 1151 tiles each): 128,175 expansions -> 2,216. Part 1: one BFS wave from the shelters over a padded copy of each region |
| v6 | databases only for pairs of at most 2^12 tiles; the bounds for the rest |
| v7 | the databases built on 64-bit boards: robot j's maze fits a word, so the backward step for all of j's tiles at once is a shift, a mask and an or |
| v8 | databases only among the four robots farthest from home, the bounds only where no database was built; the bound table kept by rank (rows contiguous, cells branch-free); `build` over a padded copy of the region |
| v9 | v8 with the previous cell of the bound table carried in a register (below) |
| v10 | each queued state carries its tiles beside its table index (no division per pop); the goal test is f == g; the four successors' table slots are prefetched |
| v11 | the maze builder fused: the step table filled as tiles leave the numbering queue, the bounding box only for mazes of at most 64 tiles, the tree test, parents and words recorded by the distance BFS |
| v12 | the bound table's start-path block (84% of region 5's cells) computed 64 columns at a time by the bit-vector LCS (Allison and Dix 1986, Hyyrö 2004) and unpacked by a running count; the rest stays lazy. Checked cell by cell against the scalar fill: 2,256,993 cells over the input and 408 random inputs, all equal |
| v13 | the block's rows unpacked a byte at a time: a 256-entry table of running zero counts gives 8 cells per byte (the profile showed the bit-at-a-time unpack was the hottest loop) |
| v14 | the 8 cells added as two 64-bit words, four 16-bit lanes each (a cell is below 4,096, so no lane carries): clang had kept v13's 8 adds scalar; gcc turns it into one 128-bit `vpaddq` |

**The subsequence bound.** In a maze that is a tree, a robot's walk from tile a to the shelter crosses every
edge of the path between them, the last crossings in order, and each crossing uses that edge's word. So every
broadcast sequence that brings the robot home contains the path's words as a subsequence (words that bump it
into a wall or take it off the path only add letters). A sequence that brings robots i and j home contains
both paths, so it is at least as long as their shortest common supersequence, |p| + |q| - LCS(p, q). That is
a lower bound from any pair of tiles, and one word changes it by at most one, so A* stays exact. path(a) is
word(a) followed by path(parent(a)), so the LCS table fills by `L(a, b) = word(a) == word(b) ? 1 + L(pa, pb) :
max(L(pa, b), L(a, pb))`; v5 fills it lazily, a row or column at a time, only for tiles the search reaches
and their ancestors (a few hundred rows and columns of region 5's 1151 x 1151). For region 5 the bound is 476 at the start
(the answer is 481; the farthest robot alone gives 400). Status: argued here and tested (every version agrees
with `ref` on the 400 random inputs, which include mazes with loops, where the bound is not used); not
mechanized.

**The carry (v9).** (`santa tune hints` now flags this pattern: an array written at the loop's index and read
through a link read in the same loop.) Along a path, a tile's parent was added just before it, so the cell `L(a, b)` usually
reads the cell written one step earlier: a store, then a load of the same address, every cell. `santa mca`
(llvm-mca's model, which does not model store-to-load forwarding) predicted nothing; on the Xeon nothing
changed; on the M2 keeping that cell in a register made part 2 0.86 times as long (below).

### Measured

M2 native: Apple clang, counter cycles, through `bench/run.sh` (job 4076; best of 7 batches). The VM and the
Xeon: ns, gcc.

| | M2 cycles | M2 instructions | M2 Linux VM, ns | Xeon, ns |
|---|---:|---:|---:|---:|
| part 1 ref | 75,789 | 352,615 | 48,389 | 27,511 |
| part 1 v2 (frozen) | **50,640** | 234,525 | **17,560** | **16,602** |
| part 2 ref | 121,116,592 | 188,263,123 | 39,096,959 | 121,590,211 |
| part 2 v9 (frozen, job 4074) | 3,618,555 | 12,882,155 | 987,949 | 1,218,747 |
| part 2 v12 (frozen) | 2,930,496 | 11,248,352 | 904,082 | 1,129,209 |
| part 2 v14 (frozen, job 4086) | **2,740,471** | 10,801,590 | **840,307** | **997,738** |

From ref to v14 on the M2: part 1 1.5x, part 2 40x against job 4086's ref (109,410,155 cycles); Xeon 117x
against ref re-timed on the current 2.30 GHz Xeon (116,723,947 ns; ref's 2^24-slot table costs more there). On fresh inputs (every bench input in turn) part 2 v12 is 5,211,059 cycles. `perf/day10_fast.c`'s own
timer, per version, M2 (µs; job 4075, ref to v2 from job 4074):

| | ref | v1 | v2 | v3 | v4 | v5 | v6 | v7 | v8 | v9 | v10 | v11 | v12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| part 2 | 32,249 | 17,262 | 10,513 | 7,467 | 9,663 | 1,900 | 1,447 | 1,300 | 1,167 | 987 | 952 | 904 | **853** |

`santa accept` on interleaved rounds (`santa bench job`, M2), part 2, each step against the one before:
v7 / v6 0.889x, v8 / v6 0.812x (job 4073); v9 / v8 **0.855x** (job 4074); v10 / v9 **0.966x**, v11 / v10
**0.948x**, v12 / v11 **0.948x** (job 4075; 9 of 9 rounds each, p = 0.0039). Job 4075 also timed v9 twice (a
same-code control): 0.998x, not significant. Rerun end to end by `santa tune` (jobs 4078 and 4079): at 9
rounds the control's 95% interval was +-4.1% and the chain stopped at v10; at 25 rounds it was under 1% and
every step was kept, v12 0.8655x v9. Then v13 / v12 **0.952x** (job 4083, 23 of 25 faster) and v14 / v13
**0.989x** (job 4085, 20 of 25, p = 0.004; control 1.005x, so the floor was 1%).

A control that failed usefully (job 4073): part 1 is the same code in every one of those builds, and one of
its comparisons came out "REJECT, 1.09x" (p = 0.0039): code placement alone moves a 16 µs kernel by that much,
so part 1 differences between these builds mean nothing. `santa tune` now builds that control into every run.

### Floors

An M2 core starts at most 8 instructions a cycle, so v14's part 2 (10,801,590 instructions) needs at least
1,350,199 cycles (measured 2,740,471: 2.0x) and part 1 at least 29,311 (measured 50,314: 1.7x). Computed, not
kernel-checked. What the floor does not see: the search is a chain (each expansion depends on the queue), and
its dense table is 2 to 8 MB of random accesses.

## The serialized assembly (`bench/day10/`)

`bench/day10/solutions/repo_best.c` is part 1 v2 and part 2 v14; `ref.c` is `day10.c`'s method. `bash
bench/freeze.sh 10` froze its compiled assembly for each platform, so building it needs only an assembler:
`bench/day10/frozen/repo_best.{Darwin_aarch64,Linux_aarch64,Linux_x86_64}.s` (Apple clang 21 on the M2, gcc on
the VM, gcc 13 on the Xeon), each header with the SHA-256 of every source; `freeze.sh --status`: every frozen
file matches its sources. The frozen build passes `--check` on all three platforms and runs as fast as the
compiled one. `answers.tsv` lists the input and 8 random inputs (`random_3` has no final newline).
`santa sanitize` (ASan + UBSan): clean on every bench input, the input's edits and 20 mutations (v9), and
again on every bench input and the edits after v10 to v12 (v13 and v14 change only the unpack; their table is checked
cell by cell against the scalar fill, 2,256,993 cells, all equal).

Exact per-call execution counts of the frozen M2 assembly, part 1 and part 2, are in `perf/profile/`
(`bench/profile.sh`), with a flame graph. Of part 2's 10.8 million instructions: 31% the successor step,
27% the estimate, 7% the dense-table check, 4% the bit-vector block, 5% the rest of the path table.

## Running it

`run_day10.command` (double-click on the Mac) builds the Lean, prints the axioms, checks that the Lean input
is `input.txt`, then builds the C, compares its part 1 answer with the kernel's, and prints part 2. It writes `results_mac.txt`.
`perf/run_bench.command` tests every fast version against `ref` and times them; it writes
`perf/results_bench_<OS>_<arch>.txt` and the disassembly.
