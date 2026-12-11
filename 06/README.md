# Day 6

<!-- advent-riddle:start -->
## The riddle: Door 6 · The Foggy Airfield

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down and in [`index.html`](index.html).

![A foggy airfield with a control tower, a windsock and an empty runway. At the far left an elf carries a sparkling jar of pixie dust to the train. In the middle two elves hold up a huge tangle of wires with light bulbs caught in it and ask which light is the middle of the knot. An instruction manual lies on the ground.](images/day06-story1.svg)

The storms are so thick and the fog is so grey \
that the train nearly bumps a tall tower in the way: \
an **airfield**! No planes have been in or out, \
but a crate of **pixie dust** sits about.

"Stand back!" cry the Elves. "It is sparkly and rude!" \
(It makes you sneeze glitter. It sticks to your food.) \
So you wander instead to a crew on the ground \
with a heap of new lights, and the lights are all wound.

It's meant to be **square**: rows of bulbs, neat and bright, \
each one wired up, down, to the left, to the right \
(never slantwise, not ever), a grid on the field. \
But it's knotted like yarn that a kitten has wheeled.

There's a manual, of course. Every line says, in short: \
**"7-8"** means *light 7 is wired to light 8*, of a sort, \
and **"5-7,6,2"** says that light 5 has a line \
to 7, 6 and 2 (and each wire runs both ways, just fine).

"Before we untangle," the crew chief declares, \
"which light is the **middle**? I'll start there, with care."

> #### The riddle
>
> A small square of lights, and its manual reads: \
> **1-5,8,9** · **3-5,7** · **9-3,2,4** · **2-8,6** · **4-7,6**. \
> Nine bulbs in a knot, and the Elves have one need: \
> which light sits in the middle? Untangle with speed!

---

### The second door: which way is up?

![On a tarmac painted with a dashed coordinate grid, the untangled three-by-three square of lights is laid out and being turned, with a curved arrow showing the turn. Three crosses painted on the grid are labeled 1, 2 and 3. One elf pushes the square, another measures with a tape, and a bubble says to turn or flip it until lights 1, 2 and 3 sit on their crosses.](images/day06-story2.svg)

They untangle it all, and it lies on the ground: \
little squares of wire, every wire one step round. \
"But which way does it *face*?" asks the chief with a frown. \
"Should we turn it? Or flip it? Is this side up or down?"

The manual knows. "Put light **1** on one spot, \
light **2** on another, light **3** on a third: that's the lot. \
Turn the square, or flip over the square, until all \
three are sitting just so. Then it's right, after all."

> #### The riddle
>
> Lay the same square of nine on the field's painted chart, \
> with each wire one step long, and the lights set apart: \
> light **1** at **(5, 2)**, light **2** at **(4, 3)**, \
> and light **3** at **(4, 1)**. Then where will light **6** be?

---
<!-- advent-riddle:end -->

AI-assisted (Claude), human review required.

**Problem.** The manual lists wires between lights, one line per light: `a-b,c` means light a is wired to b
and to c. Wires have no direction. The lights form a square grid, each wired to its orthogonal neighbours.
Which light is exactly in the middle?

**Part 2.** Wired lights are all the same distance apart and the wires form squares. The grid is set down in
the plane, turned and flipped so that lights 1, 2 and 3 land on given points: (47, 30), (29, 59) and (56, 35).
Where does light 2026 land?

## Lean (`Day06/`, core Lean 4.30, no Mathlib)

| File | What it holds |
|---|---|
| `Spec.lean` | The definitions. `Conn m a b`: the manual wires a and b. `Light m x`: x appears in the manual. `IsGrid m n pos`: `pos` lays the lights out on an n × n grid, one light per cell and every cell used, and two lights are wired exactly when their cells are neighbours. `Middle m x`: x is in the centre cell of some such grid of odd side. The manual doesn't say which way up the grid is, so there are several grids. `middle_of_bound` shows they all have the same middle. If x is within d wires of every light (`Within`), and there are at least (d + 1)² lights, then every grid has side d + 1, the side is odd, and x is in the centre. The reason: each corner is within d steps of x, and only the centre is that close to all four corners. `middle_unique`: so any light in the middle of any grid is x. |
| `Check.lean` | Checking a certificate. Each table is packed into one big number. The light mask and the listed-wire mask are recomputed from the manual and compared. The certificate also gives each light's cell, the light in each cell, and a tree of wires from the middle light with depths. `check_grid`: a passing certificate gives a grid. `check_within`: every light is within d wires of the middle one. `check_middle`: so the certificate's light is the middle, and the only one. |
| `Input.lean` | The input's manual, generated. `render` prints it back for the check. |
| `Cert.lean` | The generated certificates for the example and the input. The kernel checks them, so they need no review. |
| `Examples.lean` | The puzzle's example prints back as given (`ex_render`). Its middle light is 6, and no other light is in the middle of any grid (`ex_answer`). |
| `Part1.lean` | `part1`: light **943** is in the middle of the input's 41 × 41 grid, and no other light is. Checking the certificate takes a few seconds. |
| `Part2Spec.lean` | `Placement m P`: light x goes to `o + i·u + j·v`, where (i, j) is its cell in some grid, u ≠ 0, and v is u turned a quarter turn either way. `Placed m anchors P` adds that each anchor light lands on its point. `path_exists`: in a grid, two lights are joined by as many wires as the distance between their cells. So any two grids of the same manual agree on every distance between cells (`dist_eq`), even when one is turned or flipped relative to the other. |
| `Part2.lean` | Generated from the certificates. `input2_placed`: the certificate's grid with o = (60, 26), u = (0, 1) and v = (−1, 0) puts lights 1, 2 and 3 on their points. `input2_unique`: every such placement puts light 2026 at the same point. Any grid has side 41 (part 1) and the same distances, so the certificate's four corner lights land on its four corners, in one of 8 ways (turns and flips). In each way, the distances to two corners pin the cells of lights 1, 2, 3 and 2026, and then the three anchor points pin o, u and v. `part2`: light 2026 lands at **(43, 58)**. The example puts light 7 at (12, 22), as the puzzle says. |
| `Lanes.lean` | The Xeon lane kernel's digit step (`digits512`: add, and-not, leading-zero count, variable shift, one ternlog), one 32-bit lane: it equals the spec (each digit byte above the last non-digit, as its value; 0 elsewhere) on every window whose bytes are digits, `-`, `,`, newline, space or 0. Proved by `bv_decide` (core Lean's SAT tactic, LRAT proof checked by the kernel). |
| `Roofline.lean`, `Floors/` | Floors for our fast version (v3), below: the instruction-count floors from the Mac's counters, the floorgen certificates for the parse loops on each machine, and `PortXeon.lean`, the Xeon port-model floor as a minimum cut with a schedule that meets it. |

Axioms: at most `propext`, `Classical.choice` and `Quot.sound`. The sources use no `sorry` and no `native_decide`.

## C (`day06.c`)

**Part 1.**
In a grid of odd side n, the centre is the only light within n − 1 wires of every other light. Every other
cell is farther from some corner. So the solver runs a breadth-first search from every light and picks the
light whose farthest light is nearest. It checks that this light is unique, that its farthest light is
n − 1 away, and that the count of lights is an odd square. It checks the example (6) first.

**Part 2.** It lays the grid out from the distances to two corners A and B that are n − 1 apart. A light at
distance a from A and b from B sits in row (a + b − (n − 1)) / 2 and column a − row. Then, for each way of
turning v from u, it solves a 2 × 2 system: the first two anchors give u, and then o. It checks the third
anchor, and checks that every way that fits gives the same answer. It checks the example (7 at 12,22) first.

    cc -O2 -o day06 06/day06.c && ./day06 06/input.txt    # part 1: 943 (1681 lights)   part 2: 43,58

## Fast versions (`perf/day06_fast.c`)

| Version | Reading the manual | Finding the answer |
|---|---|---|
| `ref` | `day06.c` | part 1: a breadth-first search from every light; part 2: two searches from corners |
| `v1` | byte by byte into a word per light: up to 4 neighbours of 16 bits, a wire shifted in (`W[x] = W[x] << 16 \| y`), so no count is read to find a slot | walks in the grid (below) |
| `v2` | 8 bytes at a time: digits are the bytes with bit 4 set, so the token ends are a mask; each token is one 4-byte load, a mask that keeps its digits, and two multiplies | the same walks |
| `v3` | the tokens in vector lanes. On the Xeon (AVX-512 VBMI2) one pass per 64 bytes: `vpcompressb` packs the end offsets, `vpermb` / `vpermi2b` pick each token's 4-byte window and the byte after it, and `vpmaddubsw` / `vpmaddwd` turn 16 windows into 16 numbers. On the M2, 8 windows at a time in NEON lanes. Then the wires, with the owner's word in a register while its line lasts (on the M2 an asm loop of two tokens) | the same walks |

**The walks** replace the searches. A corner is a light with 2 wires. From it:
* **Part 1**: the diagonal. Cell (k+1, k+1) is the common neighbour of (k, k+1) and (k+1, k) other than
  (k, k). 20 steps reach the middle. One side of the boundary gives n first.
* **Part 2**: the boundary walk labels the 160 boundary lights with their cells. From each anchor and from
  the target, a straight walk reaches the boundary. The straight step from prev → cur is the neighbour of cur
  that shares no neighbour with prev except cur. The boundary light reached, and the number of steps, give the
  cell. Then comes the 2 × 2 solve of `day06.c`. On the input that is 171 boundary steps and 78 straight steps.

**Checks** (in `perf/day06_fast.c`, run by `perf/run_bench.command`):
* every token of 1 to 4 digits, with any separator before it;
* all 21,970 windows the lane kernel can see (bytes 0..2 any digit or separator, byte 3 a digit), through
  the vector code and the scalar tail;
* the M2 asm wire loop equals the C step for every state and token, one step and a whole trip of two
  (`perf/check/wire_equiv.py` reads the asm out of the C file and runs it symbolically in z3; it assumes, as
  the C code does, that only a line's first token is followed by `-`);
* every version agrees with `day06.c` on the input and on 1000 random grid manuals. The random manuals have
  odd sides from 3 to 41, random ids, random lines and random placements. Lights 1, 2 and 3 are never in one
  line of the grid, because then a mirror image would fit too.

**Superoptimizer** (`perf/check/window_search.py`). The window's digits are the bytes above its last
non-digit. The C code builds that mask in 7 operations: and-not, two shift-or pairs, a shift, and ×0xff (or
y·255 as (y<<8)−y). The script first checks every form used (smear, count of leading zeros,
maddubs/madd, the SWAR multiplies) on all 21,970 windows. Then it searches bottom-up over 32-bit and, or,
xor, and-not, add, sub, not, the shifts by 4, 8, 16 and 24, and ×0xff, with five constants. No program of 5
or fewer operations gives the mask, or its complement. So the best in this grammar takes 6 or 7 operations.
Outside the grammar it takes 4: add 0x50 (digits get bit 7), and-not to keep those bits, a count of leading
zeros, and all-ones shifted right by that count. The Xeon's lane kernel now uses that form (`vplzcntd`,
`vpsrlvd`; below), and the 21,970-window check runs through it. costkit's CEGIS synthesizer (z3, with
leading-zero count, variable shifts and per-byte add/sub, constants free) confirms 4 is the least: it
refutes every program of 3 operations and finds another of 4 (and-not with 0x10101012, lzcnt,
0x08080809 >> count, per-byte 0 − x). `Day06/Lanes.lean` proves the kernel the C code uses.

## A roofline (`Day06/Roofline.lean`, `Day06/Floors/`)

I have no floor here for every algorithm. Day 4's argument changes one byte of the input and shows that the
answer changes. Here, changing one byte of a manual leaves no grid at all, so that argument does not carry
over. The floors are for our code:
* **floorgen** (costkit) reads the compiled loops of v3: the token pass, the windows, the lane conversion and
  the wires. It counts the slots each instruction needs on each resource, adds them up over the loops' trip
  counts, and writes a core-Lean certificate (`Floors/Xeon.lean`, `M2gcc.lean`, `M2clang.lean`).
  `lake build Day06` checks them. The walks and the clearing of the words are not counted.
* **A minimum cut** (costkit flowcut): on the Xeon, ports are shared between kinds of instruction. Shuffles
  run only on port 5, shifts and mask ops only on port 0, adds on either, and scalar shifts, selects and
  branches on ports 0 and 6. Pools counted one at a time miss that. flowcut sends each loop's instructions
  through a network (kind of instruction → the ports it may use → time) and finds the least time by max
  flow. The minimum cut names the ports that bind, and the flow is a schedule that meets the floor, so the
  floor is exact for that model. `Floors/PortXeon.lean` holds both. The port sets were measured here: each
  instruction alone, then 1:1 with `vpermb` (port 5) and with `vpsrld` (port 0).
* **Every instruction counted**: the Mac's counters see every instruction of a run. At 8 per cycle, part 1
  needs at least 25,137 cycles and part 2 at least 27,073 (`p1_issue_floor_measured`,
  `p2_issue_floor_measured`).

### Measured (cycles, best of three)

The machines:
* **M2 native**: Apple clang 21, with the Mac's counters.
* **M2 VM**: the Linux VM on the same Mac, gcc 11.
* **Xeon**: the cloud workspace, gcc 13, `-march=native`.

Raw output is in `perf/results_bench_*.txt`.

| | M2 native | M2 VM | Xeon |
|---|---:|---:|---:|
| **Part 1** | | | |
| floor, v3 parse loops (floorgen) | 22,478 (issue) | 23,144 (issue) | 12,193 (issue) |
| floor, v3 parse loops (port model, minimum cut) | | | 11,154 (ports 0, 1, 5, 6) |
| floor, every instruction counted | 25,137 (201,090 at 8 per cycle) | | |
| **v3** | **34,846** | **35,075** | **23,624** |
| v2 | 42,710 | 43,021 | 50,622 |
| v1 | 54,769 | 57,055 | 98,010 |
| `day06.c` | 92,310,827 | 82,861,984 | 109,591,447 |
| **Part 2** | | | |
| floor, every instruction counted | 27,073 (216,579 at 8 per cycle) | | |
| **v3** | **37,408** | **37,642** | **25,219** |
| v2 | 45,128 | 45,704 | 51,923 |
| v1 | 69,183 | 60,817 | 100,855 |
| `day06.c` | 365,637 | 329,628 | 470,417 |

### How the times improved

![Cycles for each part of the input, per version, on a log scale. On the M2: part 1 92,310,827, 54,769, 42,710 and 34,846 cycles for day06.c, v1, v2 and v3; part 2 365,637, 69,183, 45,128 and 37,408; the floor with every instruction counted is 25,137. On the Xeon: part 1 109,591,447, 98,010, 50,622 and 23,624; part 2 470,417, 100,855, 51,923 and 25,219; the floor of v3's parse loops is 12,193.](images/speed.svg)

Part 1 is the solid line with dots, and part 2 is the dashed line with squares. The short dashed segment
under v3 is a floor for v3.

**Speedups.** From `day06.c` to v3, part 1 is about 2,600 times faster on the M2 and 4,600 times on the
Xeon, because the walks replace a search from every light. Part 2 is 9.8 and 19 times faster.

**Where the time goes in v3.** Before the changes below, the Xeon's 64-byte pass took about 10,700 cycles
and the wires about 13,700. The wires carry the owner's word from token to token, a chain of a shift-or and a
select. Now, on the M2, v3 runs at 5.8 instructions per cycle, 1.39 times the floor with every instruction
counted, so going faster there means fewer instructions.

**What the minimum cut changed.** The port model put each loop on a set of ports that pools alone did not
see, and each fix moves work off that set. Best of 20 alternating runs on the Xeon, part 1:
* *The Xeon wires: ports 0 and 6* (2 shifts, 2 selects, 2 branches per listed token, 3 cycles). `wv << 16`
  is off the token-to-token chain, so it became `imul $65536` on port 1: 29,385 → 27,110 cycles.
* *The 64-byte pass: ports 0 and 5 together*, not port 5 alone: 48 vector uops per 64 bytes, 24 cycles. Three
  changes take 15 of them away: the digit mask in 5 operations (`vplzcntd`, above) instead of 9; values
  stored as 32 bits, not narrowed by `vpmovdw` (2 uops on port 5 each); and the largest id with no mask, so
  no `kmovw` to port 5 (a lane past the last token holds the window ending at byte 0 of the block, the
  start of a real token, so it is never larger than the largest id). 28,274 → 24,942 cycles.
* *The M2 wires: the two units that run selects and shifted operands* (5 `csel` per token, 2.5 cycles), with
  issue close behind (19 instructions, 2.4 cycles). Two of the selects only made 0 / all-ones and 0 / 16 from
  the byte before the token: a table load gives the mask, and one `ands` gives the shift and the flags for
  the last select. clang turned the C back into a compare and extra address arithmetic (21.5 instructions a
  token), so the loop is asm, two tokens a trip: 17 instructions and 3 selects a token. Natively (best of
  15): 36,153 → 34,713 cycles; in the VM (gcc) 40,272 → 34,726. The cut now finds issue binding.
* *The Xeon wires again: the chain* (costkit modsched, exact modulo scheduling with CP-SAT: ports, issue
  and latencies at once). It found the listed-token path held by its chain, 3 cycles (the select on `isnew`,
  shift, or), not by the ports (2.5). A listed token is never followed by `-`, so on that path the select
  does nothing; without it the chain is 2 cycles and the schedule 2.5 per listed token. Best of 30:
  24,510 → 23,742 (part 1), 27,621 → 26,108 (part 2). For the M2 asm loop modsched finds 2.125 cycles per
  token, the issue floor: latencies and ports do not fight there.
* *Placement* (the other cut: which per-token values to make ahead and load, and which to make in the loop,
  with a cost when a value and its user are apart) says the same for the M2: make the mask ahead, make the
  shift in the loop with `ands`, since it gives the flags for free. costkit `data/place_day06_m2.json`.

**`extr` in the wire step (M2).** `ow << 16 | val` as one `extr` (from `val << 48`, made off the chain), with
the other choice (`isnew ? wv : ow`) made beside it, cuts the chain from token to token from three steps to
two. Natively part 1 went from 37,815 to 36,304 cycles and part 2 from 40,391 to 38,852 (4%), and 4,850 fewer
instructions. That is less than the 1 cycle per token the chain alone would give: floorgen finds the wire
loop also held by the selects and shifted-operand ops (at most two per cycle, 12,135 cycles for the wires).
In the VM (gcc) it is within the noise. Forcing the last select with `csel` was slower (clang adds a
compare). `WIRE` in `perf/day06_fast.c` picks the version (0, 1, 2; 3 the mask table in C, 4 the asm loop,
the default). `XWIRE` (0 as first measured, 1 the `imul`, 2 also no select on the listed path) and `S5` (1 as first measured, 2 the cut's) pick the Xeon
wire step and 64-byte pass.

**The serialized unroll-8 build (M2).** clang unrolling every loop 8 times (`-mllvm -unroll-count=8`) makes
v3 1.3% (part 1) and 3.4% (part 2) faster than plain `-O3` (9 interleaved pairs, sign test p = 0.04 and 0.004).
The flag is clang-only, and unrolling only the walk loops or only the parse loops did not reproduce it, so the
whole compiled file is kept as assembly: `asm/day06_fast_u8_Darwin_arm64.s`, built with `cc -o day06` and
checked by its own tests (every token, all 21,970 windows, 1,000 random manuals). Its header holds the source
hash; `run_bench.command` refuses to use it when `day06_fast.c` has changed.

**What did not help:**
* Unrolling 8 on the walk loops alone (+0.8%, +1.3%), or 2 and 4 on the whole file (+2% to +5%).
* Store addresses taken from loaded data. A count read to find a neighbour slot, or a select between two
  targets, makes the core hold back later loads.
* Forced selects (`csel`, `cmov`) for "is this token listed". gcc's branch keeps the select out of the
  chain. On the M2, a shift by 16·item and a mask beat both, and `extr` (above) beats that.
* A pass per line.
* `_FORTIFY_SOURCE`, which turned an 8-byte `memcpy` into a library call until `__builtin_memcpy` replaced it.

    bash 06/perf/run_bench.command
    python3 06/perf/check/window_search.py 5      # about a minute
    python3 06/perf/check/wire_equiv.py           # the M2 asm wire loop = the C step, by z3 (needs z3-solver)

## Checking on the Mac

`06/run_day06.command` builds the `Day06` library (with the floor certificates) and prints the axioms. It checks that the manual in
`Input.lean` prints back as `input.txt`, then builds and runs the C code and compares its answers with the Lean
ones. The output goes to `06/results_mac.txt`.
