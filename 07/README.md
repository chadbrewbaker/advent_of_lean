<!-- advent-riddle:start -->
## The riddle: Door 7 · The Lava Flows

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down and in [`index.html`](index.html).

![Day 7, part 1: the train has stopped at the foot of a smoking volcano with black lava running down its sides. Little name flags stick out of the ash: BARREL, ROCK and GULL, and the top of a buried barrel shows by the first flag. One elf has taken off his hat and points at a sheet of instructions taped inside it, saying it tells where the shovel is. Another elf shrugs with empty hands: nobody brought the shovel.](images/day07-story1.svg)

The train hisses to rest by a mountain of smoke, \
where the lava runs black and the grown-ups all choke: \
a **volcano**! And under its ash, so they say, \
lies a barrel of **maybe**, tucked safely away.

"Now dig it right up!" But the Elves look around. \
There's a cough. There's a shuffle. No **shovel** is found. \
("It was Kevin's job." "Wasn't!" "Was!" "Was not!") \
But a spare one is hidden somewhere near this spot.

And the place where it's hidden? One Elf lifts his hat, \
and there, taped inside it, a **list**! Fancy that. \
Every line names a place with a name in big letters, \
and says where it is (more or less: some are better).

**"BARREL is at 2,3"** is the plainest of all: \
the barrel is there, at that spot, and that's all. \
**"ROCK is +4,-2 from BARREL"** means: start \
where BARREL is, add 4, and take 2 from the second part.

And **"TREE is between BARREL and ROCK"** puts TREE \
exactly halfway between them, as neat as can be. \
(There are lines about places that nobody needs. \
A list in a hat is a list full of weeds.)

> #### The riddle
>
> Five lines in a jumble are taped in the hat: \
> **SHOVEL is +1,+5 from TREE** · **GULL is +3,+3 from FERN** · \
> **ROCK is +4,-2 from BARREL** · **TREE is between BARREL and ROCK** · \
> **BARREL is at 2,3**. Not every line helps (who is FERN?). \
> So where is the SHOVEL? Go find it, at that!

---

### The second door: X marks the spot

![Day 7, part 2: a hut on the left and a dark cave on the right, the volcano small and smoking far behind. Between them two long trenches cross in the ash like a giant X, with a question mark. Two elves hold a map with an X on it and say the barrel is under the X, but no line says where the X is. On the right an elf holds up the shovel, found on a pile of rocks.](images/day07-story2.svg)

They find the spare shovel, tucked under some stones \
(metamorphic and lovely: the Elves keep a few as their own). \
"Now the barrel!" "It's under..." A pause. A long stare. \
"It's under the **X**." "Which X?" "The big X. Over... there?"

The X is a place on the list, it is true, \
but it only turns up as the place *from* or *to*: \
no line ever says where the X itself sits. \
So read the lines backwards, and make all of them fit.

> #### The riddle
>
> Three more lines are scrawled on the brim of the hat: \
> **HUT is +3,-4 from SHOVEL** · **CAVE is +2,+6 from X** · \
> **HUT is between X and CAVE**. Every line must stay true, and with that: \
> where's the X? Dig right there, and the barrel comes next!

---
<!-- advent-riddle:end -->
# Day 7: Lava Flows

AI-assisted (Claude), human review required.

The instructions place named locations on the plane, one line each: `X is at x,y`, `Y is dx,dy from X`, or
`Z is between X and Y` (exactly halfway). Part 1 asks where the SHOVEL is; part 2, where the X is.

Answers: part 1 **17845,13930**; part 2 **11957,19491**.

## Lean (`Day07/`, core Lean 4.30, no Mathlib)

* `Spec.lean`: the rules (`pt`, `rel`, `mid`) and `Loc ins n p`: following the lines forwards from known
  places puts n at p. `Answer ins p`: the SHOVEL is at p and nowhere else. A name may have several lines
  (the input describes 193 locations twice and one three times).
* `Cert.lean`: a certificate checker. `sound`: every listed place follows from one line and the places before
  it; `closed`: every line whose inputs are listed agrees with the list. `check_answer`: both checks pass ->
  `Answer`. `Examples.lean` proves the puzzle's example (10185,13797); `Part1.lean` the input.
* `Spec2.lean`: part 2. X appears only as an input (`JQ is between X and TKVK`); following lines forwards or
  backwards never reaches it, but the lines are linear equations that force it. The input forces 5 names
  onto half-integer points, so no placement with whole coordinates satisfies every line (`no_whole`):
  placements are written over a common denominator d. `Answer2 ins p`: some placement makes every line true,
  and every one puts X at p. `loc_forced`: part 1's places are forced in every placement too.
* `Lin.lean`, `Part2.lean`: 621 lines with integer weights sum to 16 X (`forced_eq`, checked term by term),
  a placement of all 939 names at d = 4 shows the lines can all hold, and 18 weighted lines sum to 4 TK with
  an odd x-side (`no_whole`). The certificates come from `check/gen_part2.py` (exact Gauss-Jordan).
* `Floors/`, `Roofline.lean`: the floors below.

## C (`day07.c`)

Part 1 applies every line until nothing changes, then checks every line against the result. Part 2 is
Gauss-Jordan elimination over exact rationals on the 825 lines as equations in the 939 names; a name is
forced when its reduced row has no other name. About 20 ms.

## Fast versions (`perf/day07_fast.c`, `asm/`)

| version | parse | part 1 | part 2 |
|---|---|---|---|
| ref | `day07.c` (`fgets`, `sscanf`) | fixed point | dense rational Gauss-Jordan |
| v1 | byte by byte; names are 8-byte keys (their letters) in a hash table | worklist: a line whose inputs are all placed places its subject | groups: `rel` lines fold into a union-find with offsets (939 names -> 612 groups); `between` lines become equations between groups, solved by a worklist; when stuck a group gets a parameter; constraints on the parameters by sparse elimination; arithmetic mod 2^61 - 1 |
| v2 | three passes: newline bitmap (AVX-512 / NEON), then the lines sorted by kind without a branch and one pass per kind (SWAR names and numbers), then keys to ids | the same worklist with one formula for both kinds, `(a + b + 2 (x, y)) / 2` (a relative line has b = a) | the same method with forms in arrays and fraction-free elimination |
| v3 | v2 with the line passes in assembly (`asm/day07_x86_64.S`, `asm/day07_aarch64.S`) | as v2 | as v2 |

Tests: the assembly against its C twin on every line, and every version against `day07.c` on the input and
on 1000 random instruction sets (consistent by construction, with names placed forwards, only backwards, or
nowhere; 93% have X forced, 62% the SHOVEL placed).

### Two ways to time it

The usual benchmark solves the same input thousands of times. The branch predictor then learns much of the
text: v1's byte-by-byte parse runs at 32,636 cycles on the Xeon on the same input and 116,422 on text it has
not seen. So each version is also timed **fresh**: rotating through 8 orders of the input's lines (the same
answers, a different branch history every time). v2 and v3 were built for this case: no branch depends on a
line's kind or a name's length, so fresh and same-input times nearly agree.

### Measured (cycles, best of three)

| | M2 native | | M2 Linux VM | | Xeon | |
|---|---:|---:|---:|---:|---:|---:|
| | same input | fresh | same input | fresh | same input | fresh |
| part 1 ref | 22,416,600 | | 16,885,961 | | 27,083,452 | |
| part 1 v1 | 38,747 | 109,869 | 39,546 | 112,845 | 43,541 | 162,236 |
| part 1 v2 | 30,843 | 31,000 | 33,232 | 35,147 | 50,763 | 65,026 |
| part 1 v3 | **30,229** | **30,376** | **30,406** | **30,990** | **46,944** | **52,540** |
| part 2 ref | 22,436,655 | | 16,896,707 | | 26,961,873 | |
| part 2 v1 | 142,656 | 246,074 | 136,616 | 241,632 | 202,565 | 353,361 |
| part 2 v2 | 96,881 | 124,126 | 108,712 | 140,833 | 145,068 | 211,491 |
| part 2 v3 | **96,254** | **124,136** | **106,018** | **134,208** | **137,423** | **202,812** |

M2 native: counter cycles (Apple clang). The VM and the Xeon: time x the measured clock (gcc 13 on the Xeon).
From `day07.c` to v3 on the same input: M2 742x (part 1) and 233x (part 2); Xeon 577x and 196x.

### How the times improved

![Cycles for each part of the input, per version, on a log scale, the same input solved again and again, with the roofline's floors as dashed lines. On the M2: part 1 22,416,600, 38,747, 30,843 and 30,229 cycles for day07.c, v1, v2 and v3; part 2 22,436,655, 142,656, 96,881 and 96,254; floors: 63,248 (part 2, every instruction at 8 a cycle), 18,887 (part 1, the same), 8,274 (v3's line passes, ports), 481 (reading the text once) and 41 (part 2, any algorithm). On the Xeon: part 1 27,083,452, 43,541, 50,763 and 46,944; part 2 26,961,873, 202,565, 145,068 and 137,423; floors: 11,628 (v3's line passes, ports), 181 (reading the text once) and 16 (part 2, any algorithm).](images/speed.svg)

Part 1 is the solid line with dots, and part 2 is the dashed line with squares. The dashed segments under
v3 are the roofline's floors (next section): the top three for v3's own code, the bottom two for any
algorithm. Most of the gain is the first step, from `day07.c` (`sscanf`, a fixed point, a
dense 825 x 939 elimination over rationals) to v1 (a hash table, worklists, groups instead of names). On
the same input v2 and v3 gain little over v1, and on the Xeon part 1 even loses: v1's branches are learned.

![Cycles for v1, v2 and v3 on the same input (black) and on fresh text (gray), on a log scale. On the M2: part 1 same input 38,747, 30,843 and 30,229, fresh 109,869, 31,000 and 30,376; part 2 same input 142,656, 96,881 and 96,254, fresh 246,074, 124,126 and 124,136. On the Xeon: part 1 same input 43,541, 50,763 and 46,944, fresh 162,236, 65,026 and 52,540; part 2 same input 202,565, 145,068 and 137,423, fresh 353,361, 211,491 and 202,812.](images/fresh.svg)

Black is the same input again and again, gray is fresh text (8 orders of the input's lines, in turn). On
fresh text v1's part 1 costs 2.8x (M2) to 3.7x (Xeon) its same-input time; v2 and v3, which do not branch
on a line's kind or a name's length, close that gap: on the M2 part 1 v3 costs the same either way, and
it is 3.6x faster than v1 on fresh text (3.1x on the Xeon). Part 2 keeps a 1.3x to 1.5x gap from the
branches of its graph walk (see the roofline below).

## A roofline (`Day07/Roofline.lean`, `Day07/Floors/`)

v3's pieces, timed alone on the parsed input (same input):

| piece | M2 native | instructions | Xeon |
|---|---:|---:|---:|
| newline positions | 3,651 | 22,059 | 3,591 |
| line passes (assembly) | 12,458 | 66,892 | 19,947 |
| keys to ids (hash) | 5,516 | 30,421 | 13,156 |
| part 1 worklist | 6,753 | 31,723 | 8,250 |
| part 2 forms | 72,590 | 386,612 | 103,346 |

The floors, from the top (cycles; `*` = kernel-checked in Lean):

| floor | M2 | Xeon | for |
|---|---:|---:|---|
| every instruction counted, part 2 (505,980 at 8 a cycle) | 63,248 * | | v3 as built |
| every instruction counted, part 1 (151,089 at 8 a cycle) | 18,887 * | | v3 as built |
| line passes, per port (floorgen) | 8,274 * | 11,628 * | v3's assembly loops |
| reading the text once (23,074 bytes: 1,443 loads of 16 bytes at 3 a cycle; 361 of 64 at 2) | 481 | 181 | any algorithm that reads all of it |
| part 2, any algorithm (1,967 digits: 123 loads of 16 bytes; 31 of 64) | 41 | 16 | any algorithm |

**Part 2, any algorithm.** Write the lines as equations A p = b (A: 825 x 939, b: the numbers in the text).
Elimination over the rationals (`check/gen_part2.py`) finds A of full row rank, 825: no line follows from
the others. So any one number in the text can change and the lines still have a solution (with fractions:
part 2's reading), and X stays forced. X = (sum of c_i b_i) / 16 with the weights of `xComb`; 324 of the
621 lines in it carry numbers (70 at, 254 relative), 648 numbers with 1,967 digits. Changing any one of
those digits changes X, so every correct algorithm reads every one of them: at least 123 loads of 16
bytes (41 cycles at 3 a cycle) on the M2, 31 loads of 64 bytes (16 cycles at 2) on the Xeon. This floor is
computed exactly but not yet checked in Lean (Days 4 and 5 did theirs as decision-tree theorems). Part 1
gets no such floor: its forward reading needs every halfway point on whole coordinates, so a changed digit
can leave the SHOVEL unplaced rather than moved.

**Reading the text once** is a bandwidth line, not a necessity: an algorithm can skip a line whose numbers
do not matter (by the count above, most of the text). The gap from it to the measured times is the work
per line, not the bytes.

* **Issue (M2, every instruction counted).** An M2 core starts at most 8 instructions a cycle, so a run of n
  instructions takes at least n / 8 cycles (`Day07.Roofline`, on Day 3's model): part 1 v3 at least 18,887
  cycles (measured 30,229: 1.6x), part 2 v3 at least 63,248 (measured 96,254: 1.5x), the line passes at
  least 8,362 (measured 12,458: 1.5x).
* **Ports (floorgen, per resource).** The four assembly loops (825 + 124 + 327 + 374 trips) need at least
  8,274 cycles on the M2 (set by its 6 integer ALUs) and 11,628 on the Xeon (set by 6-wide issue); measured
  12,458 and 19,947. The certificates are `Floors/M2.lean` and `Floors/Xeon.lean` (core Lean, kernel-checked).
* **What holds part 2 back.** Its forms take 75% of part 2 on the M2 and run at 5.3 instructions per cycle
  on the same input. On fresh text they take about 30% longer: valgrind's branch simulation (costkit
  `branchsim`) puts most of the gap on the walk of the equation graph (which equation is ready next, how
  many terms a form has), branches that depend on the input's structure, not on a line's text. The
  assembly does not touch that part; a branch-free graph walk is the open step.

### The assembly

Four loops per ISA. Pass 1 sorts the lines by kind without a branch: the first name's length from the first
byte without bit 6 (letters have it), the kind from the letter after ` is `, three counters kept in registers,
a `cmov`/`csel` picking the slot and `setcc`/`cinc` counting. Then one loop per kind does only that kind's
work: two numbers for `at` (SWAR: xor `'0'`, the first byte with a high nibble ends the digits, three
multiplies combine them), two signed numbers and the last name (read backwards from the newline) for
relative lines, two names for `between`. Rewriting pass 1 after the compiler's own tricks (`cinc`, a mask
from `-1 << 8n`, `kind = isB + (letter != 'a')`) took it from 41 to 30 instructions on the M2 and from 43 to
35 on the Xeon. Against Apple clang's build of the same C (v2): about 1,300 more instructions for the line passes
(66,892 against about 65,600), but fewer cycles for the whole parse (22,288 against 22,844). On the Xeon the assembly saves 10% of the
parse (37,487 against 41,545 cycles).

## Checking on the Mac

* `07/run_day07.command`: builds `Day07` (specs, certificates, floors), prints the axioms of the main
  theorems, checks that the instructions in `Day07/Input.lean` are `07/input.txt`, runs `day07.c` and compares
  its answers with the ones the kernel checked.
* `07/perf/run_bench.command`: tests and times the fast versions (writes `perf/results_bench_<OS>_<arch>.txt`
  and the disassembly floorgen reads).
