# Day 2: Fulminating Farmland

<!-- advent-riddle:start -->
## The riddle: Door 2 · The Thunder Farm

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down.

![On the thunder farm, storm thunder is collected and loaded onto the train in crates while two elves tinker with the watering robot. One holds the program on a clipboard, the other a wrench, and the robot sits on the waypoints that run across the field.](images/story1.svg)

The first stop on the line is a farm, even so, \
it doesn't grow carrots or cabbage. Oh no: \
when the storm clouds roll over, the farmers climb high \
and catch all the thunder that falls from the sky.

They bottle it, box it, and stack it in crates \
(which *rumble* like tummies when supper is late). \
You wander away from the BOOMs and the bangs \
and find two little elves with a robot that clangs.

Its name is Sir Sprinkles. It waters. It weeds. \
And it rolls down a path of bright rainbow-dot beads: \
**red, orange, yellow, green, blue, violet**, then \
**red, orange, yellow…** around once again.

It starts on a red dot. It reads one letter, then \
rolls to the *very next* dot of that color. And when \
it's on red and it reads "r," it can't stay where it's at: \
it rolls six whole dots to the next red. Like that!

"How far will it go?" asks the elf with the wrench. \
"Let's count," says the other, and sits on a bench.

> #### The riddle
>
> Sir Sprinkles starts out on a red dot, and reads \
> his program, **g y r**, and he goes where it leads. \
> How many dots does he roll, start to end, \
> before he can stop for a chat with a friend?

---

### The second door: the broken keys

![The elves' keyboard has broken keys, so one elf rearranges the letter cards of the program from rybryb to rrbbyy under a chalkboard with the rule "furthest move first", and the robot races off along the waypoints.](images/story2.svg)

"Not far enough!" groans the elf with the wrench. \
"And our keyboard is broken!" (A terrible stench \
of burnt thunder still hangs where the keys used to be.) \
"We can't type a new letter. Not one. Not a *g*."

"But wait!" says her friend, as she shuffles the cards. \
"We can't make new letters, but we can swap yards: \
we'll *rearrange* the letters we've got, in the way \
that rolls Sir Sprinkles furthest of all, today!"

> #### The riddle
>
> Same letters, **g**, **y** and **r**, but this time \
> you may put them in any order. (No crime!) \
> Which order rolls Sprinkles the furthest, and say: \
> how many dots does he roll on his way?

---
<!-- advent-riddle:end -->

AI-assisted (Claude), human review required.

**Part 1: 3690.** That's 1020 instructions and 615 laps, ending on red: 6 · 615 + 0.

**Part 2: 6115.** That's 6 · 1020 − 5, because the program contains orange, five colors back from red.

The Lean kernel checks both answers (`Day02.input_answer`, `Day02.input_answer2`). The proofs use no `sorry`
and no `native_decide`, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`. The
C program (v0, below) prints the same two numbers.

The last section proves the fastest algorithm: every correct algorithm must read every letter, and one
pass over the letters computes both answers. It also gives a provable runtime floor on the M2. The NEON
version (v2) runs in 103–106 cycles (about 31 ns) natively on the Mac, within 10% of its own proved
floor. A superoptimizer over NEON lane instructions then found a shorter block (`pmul` replaces two
instructions), so v3 needs four vector operations per 16 letters instead of six. Natively v3 takes
**73 cycles (21.1 ns)**, against v3's floor of 64 and 81,835 cycles for v0 from memory, about 1,100×
faster. A further round of proofs and searches (last section) shows that within NEON's byte lanes no
shorter block exists for the shapes checked. Also using the integer units can't help much: at best 14%
in the model, and nothing in practice. The Mac's counters show why.

On x86 (the cloud workspace's Xeon, last section), one GFNI instruction maps 64 letters straight to
their numbers, which the Lean kernel checks against Intel's definition. An AVX-512 superoptimizer and
Lean show that no kernel without a split load can do better than five vector operations per 64
letters, 40 cycles for the input. The best version, x7, takes **about 54 cycles (17 ns)**, against
about 3,000 cycles for the scalar one pass. The four AVX-512 kernels are also proved memory-safe exactly as gcc
emitted them: every load and store, masked ones included, stays inside the input, the answer slots,
the stack or the constant tables. A tool infers the proof and Lean checks it (last section).

## How the times improved

![Time to compute both answers for the 1,020-letter input, per version, on a log scale. On the M2: v0 23,756 ns, v1 314 ns, v2 30.7 ns, v3 21.1 ns, against v3's proved floor of 64 cycles. On the Xeon: v0 39,998 ns, v1 934 ns, x1 64.1 ns, x2 27.9 ns, then x3 to x7 down to 17.3 ns, against a floor of 40 cycles for kernels without split loads.](images/speed.svg)

Each point is the time to compute both answers for the input, from memory, on a log scale. The
dashed lines are proved floors.

* **v0 → v1: about 75× on the M2, 43× on x86 (an algorithm change).** v0 runs the two parts as
  separate loops. Part 2 costs about five times Part 1 (15.2 µs against 3.0 µs on the Mac), because
  for every move it tries all six colors and walks to each one waypoint at a time. The Lean closed
  forms (`answer2_closed`) turn Part 2 into a count and a maximum. So v1 reads each letter once and
  gets both answers from the same pass.
* **v1 → v2 / x1: 10× on the M2, 15× on x86 (vectors).** The one pass maps 16 (NEON) or 32 (AVX2)
  letters at a time, instead of a few scalar operations per letter.
* **The rest: superoptimization and port balancing.**
  * On the M2, the search found `pmul` replacing two instructions (v3): 30.7 → 21.1 ns.
  * On x86, a GFNI instruction maps 64 letters at once (x2). x5–x7 then balance the work across the
    two vector ports: 27.9 → 17.3 ns.

  Both end within about 15 cycles of their floors.

Overall, v3 is about 1,100× faster than v0 on the M2, and x7 is about 2,300× faster on x86. The
sections below have the measurements, and the proofs behind the floors.

## The story

![On the thunder farm, storm thunder is collected and loaded onto the train in crates while two elves tinker with the watering robot. One holds the program on a clipboard, the other a wrench, and the robot sits on the waypoints that run across the field.](images/story1.svg)

**Part 1.** On the farm that collects thunder from passing storms, the Elves are tinkering with a robot.
It waters, fertilizes and weeds as it follows a long series of colored waypoints. How far will its
program take it?

*The picture.* A storm cloud drops lightning onto a mast, which charges a jar. Crates of bottled
thunder ride a steam train off the farm. In front, one Elf holds the program on a clipboard
(`robvbvoo vbrbrrgb ovgbg…`) and calls out that the robot follows the colors in order. The other,
wrench in hand, asks the puzzle's question: how far will it go? The waypoints run from the robot's
feet into the distance, lettered `r o y g b v` and repeating, and they shrink with the perspective.

![The elves' keyboard has broken keys, so one elf rearranges the letter cards of the program from rybryb to rrbbyy under a chalkboard with the rule "furthest move first", and the robot races off along the waypoints.](images/story2.svg)

**Part 2.** The program won't take the robot far enough, and broken keys mean the Elves can't type new
letters. So they reorder the letters they have, always giving the robot the move that goes furthest.

*The picture.* The bunting overhead repeats the six colors. On the left, half the keyboard's keys are
broken (zigzags), and one key lies on the floor. The Elf there can't type new letters. The
chalkboard states the trick: always use the letter that moves the robot furthest, 6 > 5 > 4 > 3 >
2 > 1. Below it the example program `rybryb` is drawn twice:
* **as typed** (white cards), the moves are +6, then +2 five times: 16 in all;
* **rearranged** (black cards), it becomes `rrbbyy`, with moves +6 +6 +4 +6 +4 +6: 32 in all.

The arrows show where each letter went. The Elf on the right points at the result and the robot
speeds off.

## The two problems

![Part 1: the robot follows the program obbvb along the repeating waypoints r o y g b v, moving 1, 3, 6, 1 and 5 waypoints, 16 in total](images/part1.svg)

**Part 1.** The waypoints repeat red, orange, yellow, green, blue, violet forever, and the robot starts on a
red one. Each letter of the program sends it to the very next waypoint of that color, so a move covers 1
to 6 waypoints. The answer is the total distance.

*The picture.* Waypoints 0–18 sit on a line, with the start (0, red) marked. Each arc is one letter
of the example `obbvb`, labelled with the letter and the distance it covers, and the waypoints where
the robot stops are filled black:
* `o` from 0 to 1: 1;
* `b` from 1 to 4: 3;
* `b` from 4 to 10: a full lap of 6, because the robot is already on blue;
* `v` from 10 to 11: 1;
* `b` from 11 to 16: 5.

The distance is 1 + 3 + 6 + 1 + 5 = 16. A letter for the color the robot is on costs a full lap,
never 0. That is what makes the distances 1 to 6, and it is why the answer depends only on the
colors of consecutive letters.

![Part 2: the program rybryb travels 16 as typed; rearranged by the trick into rrbbyy it travels 32, and the panels show the choice at each move](images/part2.svg)

**Part 2.** The Elves can only reorder the letters. Whenever the robot is about to move, it should get the
unused letter that sends it furthest. Different colors always give different distances, so there is
never a tie and the rearranged program is unique.

*The picture.* The top track is the program as typed (dashed arcs). After the first `r` takes a full
lap, each letter is only two colors ahead: 6 + 2·5 = 16. The middle track is the rearranged `rrbbyy`
(solid arcs), which reaches 32. The six panels at the bottom show the greedy choice at each move:
* the color the robot stands on;
* how far each unused letter would take it;
* the winner, highlighted.

Standing on red, `r` goes a full 6, so both `r`s go first. Then `b` beats `y` (4 against 2), and
again from blue (6 against 4). The two `y`s are left for last. A letter matching the current color is
always the best move, so the rearranged program keeps grabbing full laps when it can.

All the pictures are original black-on-white drawings, made by three plain-Python scripts with no
packages: `images/make_story_images.py` (the story), `images/make_images.py` (the problems) and
`images/make_speed_chart.py` (the speed chart). They are kept outside this repo with the other tools.

## Files

| Path | What it is |
|---|---|
| `first_problem.txt`, `second_problem.txt`, `input.txt` | puzzle statements and input |
| `images/` | the story pictures (`story1.svg`, `story2.svg`), and the problem pictures (`part1.svg`, `part2.svg`), and the speed chart (`speed.svg`) |
| `Day02.lean`, `Day02/*.lean`, `Day02/Safety/*.lean` | the Lean model (`lake build Day02` from the repository root); `Day02/Safety/` holds the generated memory-safety certificates |
| `day02.c` | the C code, v0: `cc -O2 -o day02 02/day02.c && ./day02 02/input.txt` |
| `perf/bench_v0.c`, `perf/run_bench.command` | benchmarks of v0 and the fast versions; `perf/results_bench_Linux.txt` |
| `perf/day02_fast.c` | the fast versions, tested against v0: v1 (scalar, one pass), v2–v4 (NEON) on ARM, x1–x6 (AVX2, AVX-512) on x86 |
| `perf/results_bench_x86.txt` | the x86 versions timed in the cloud workspace |
| `perf/probes/` | instruction probes: issue width on the M2 (`width.c`), AVX-512 port throughput (`x86ports.c`, from `gen_x86ports.py`) and the x86 inner blocks (`x86blocks.c`); output in `probes/results/` |
| `run_day02.command` | on the Mac: build the proofs, print the axioms, check the input copy, run the C code |

This repo holds only the code, the benchmarks and the Lean proofs. The tools are kept outside it, in
`~/agent/coreutils/smt_solvers/_incoming/`:

* `advent_of_lean_tools/02/superopt/`: the NEON lane superoptimizer (`lanes.py`), its hardware check
  (`hwcheck.c`), the SWAR and two-input searches (`swar.py`, `twoinput.py`), the GFNI matrix solver
  (`gfni.py`), the AVX-512 superoptimizer (`x86lanes.py`), and their results;
* `advent_of_lean_tools/02/probes/`: the generators of the probes (`gen_width.py`, `gen_x86ports.py`);
* `advent_of_lean_tools/02/images/`: the scripts that draw the pictures;
* `asmsafe_day02/`: `asmsafe.py`, which writes the memory-safety certificates in `Day02/Safety/`,
  and the assembly it reads (`day02_fast_x86.s`, `day02_fast_arm.s`).

Below, `superopt/...` paths refer to the first folder.

## The Lean model

Core Lean 4.30, no Mathlib. `02/run_day02.command` builds it, prints the axioms of the main theorems,
checks that the input in the Lean file is `input.txt`, and compares the C program's answers with the
kernel-checked ones (results in `02/results_mac.txt`).

### Part 1: the model (`Day02/Spec.lean`)

Number the waypoints from the red one the robot starts on. Waypoint `n` then has color `tape n`, the
`n % 6`-th letter of `roygbv`.

* **One move.** `IsNext p c q` is the sentence from the statement: `q` is strictly after `p`, has
  color `c`, and no waypoint of color `c` lies in between. `next p c = p + ((c + 5 − p % 6) % 6 + 1)` is
  a formula for it. `next_isNext` shows the formula satisfies the statement, `IsNext.unique` shows only
  one waypoint does, and together they give `isNext_iff`. So every move covers 1 to 6 waypoints
  (`next_sub`).
* **A whole program.** `Trip p prog q d` is the statement applied move by move: following `prog`
  from `p`, the robot ends on `q` having traveled `d` in total. `trip_iff` shows the statement
  determines the run. From the start, a trip exists, and every trip ends on `finalPos 0 prog` with
  distance `answer prog`. The distance is also how far along the robot got (`answer_eq_finalPos`), and
  `n ≤ distance ≤ 6n` (`distance_bounds`).
* **Examples.** The kernel checks all four examples from the statement, reading them from the strings
  with `parse`: `obbvb` stops at waypoints 1, 4, 10, 11 and 16 for a distance of 16, and `roygbv`,
  `vbgyor` and `vvvvvv` give 11, 30 and 35.

### Part 1: two ways to compute it (`Day02/Algo.lean`)

* **The C program's loop.** `loop` keeps the color the robot is on and the distance so far, and adds
  `(c + 5 − prev) % 6 + 1` per instruction. `solve_eq` proves `solve prog = answer prog`. The key fact
  is `distance_mod`: only the color of the starting waypoint matters, not how far along it is.
* **A closed form.** A move to a later color covers the difference of the two color indices, and a
  move to the same or an earlier color covers one lap more. The differences telescope, so
  `answer prog = 6 · wraps + final color` (`answer_closed`), where `wraps` counts the moves that do not
  go to a later color.

### Part 1: the input (`Day02/InputData.lean`, `Day02/Input.lean`)

`InputData.lean` holds the 1020 letters as a list of characters. The kernel cannot unfold
`String.toList` on a string literal that long (it runs out of memory at about 400 characters), so
`inputStr` is built from that list with `String.ofList`. The run script checks the list against
`input.txt`.

The kernel then checks, with `decide +kernel`:
* the input parses (`input_parse`);
* it has 1020 instructions;
* `answer input = 3690`.

From these, `input_answer` states that every run allowed by the statement travels 3690, and
`input_trip` that one exists. `input_solve` and `input_closed` give the same number from the loop and
from the closed form.

The letter `y` never occurs in the input.

### Part 2: the Elves' trick (`Day02/Part2.lean`)

The Elves can only rearrange the program. Whenever the robot is about to move, it should get the unused
instruction that moves it furthest.

* **The rule.** `Greedy p rem q` is that rule as stated. Starting on waypoint `p` with the instructions
  `rem`, the program `q` takes, at every move, an unused instruction whose move `move p c` (part 1's
  `next p c − p`) is at least that of every other unused one.
* **No ambiguity.** `move_inj` shows different colors move the robot different distances, so there are
  never ties. Hence `Greedy.unique`: the rule determines the rearranged program. `Greedy.perm` shows it
  is a rearrangement.
* **Computed.** `greedy` and `rearrange` compute it (`greedy_spec`), so `Greedy 0 prog q ↔ q = rearrange
  prog` (`greedy_iff`).
* **The answer.** `answer2 prog` is part 1's distance of `rearrange prog`. `part2_iff` ties this to part
  1's statement-level `Trip`.
* **Examples.** The kernel checks all four: `rybryb` becomes `rrbbyy` (32) and `vrvbvg` becomes `rvvvbg`
  (33), both rearrangements as in the statement, and `groovyyoyo` and `roygbv` three times give 55 and
  103.

### Part 2 closed form (`Day02/Part2Closed.lean`)

Count colors backwards from red: `key` is red 0, violet 1, blue 2, green 3, yellow 4, orange 5. The
robot first uses up the red instructions, then moves back to the nearest color it still has and uses
those up, and so on backwards around the cycle. A move to the robot's own color covers 6 waypoints, and
a move `j` colors back covers `6 − j`. The robot never passes a color it still has, so the shortfalls add
up to how far back it ends:

  `answer2 prog = 6 · (number of instructions) − maxKey prog`    (`answer2_closed`)

where `maxKey` is the largest key in the program. The proof is an invariant of `Greedy` (`Greedy.closed`):
every unused instruction is at least as far back from red as the robot's color. For the input,
`maxKey input = 5` (orange is present), so the answer is 6120 − 5 = 6115.

`Part2Input.lean` gets the number from the closed form. Evaluating the 1020-step `rearrange input` itself
in the kernel is too slow (about two minutes, then a recursion-depth error). The C program does that
computation directly and agrees.

## The C code, v0 (`day02.c`)

v0 is the straightforward version. It reads the input one character at a time, ignores whitespace and
rejects any other character (reporting its offset). It moves the robot literally, one waypoint at a time
(`steps_to`).

* **Part 1** runs the program as given.
* **Part 2** keeps a count per color. At every move it tries all six colors, takes an unused one with the
  longest walk, and stops when none are left.

Before reading the input it checks the eight examples from the statement, including both rearranged
programs. As a cross-check it also computes the closed forms proved in Lean (`answer_closed` and the
per-letter formula of `loop` for part 1, `answer2_closed` for part 2), and exits with an error if
anything disagrees. It prints part 1 and part 2 on standard output, and the color counts on standard
error.

I also compared it with an independent Python simulation on 300 random programs (both parts), with no
mismatches. The only change since the first version is that the input loop moved into
`read_program` and `main` sits behind `#ifndef DAY02_NO_MAIN`, so the benchmark can include the file
unchanged.

The full listing (228 lines):

```c
/* Advent of Code 2026, Day 2 ("Fulminating Farmland"), parts 1 and 2: a straightforward C solution.
   AI-assisted (Claude), human review required.

   Waypoints repeat red, orange, yellow, green, blue, violet (roygbv). The robot starts on a red
   waypoint; each letter of the program sends it to the very next waypoint of that color.
   Part 1: the total distance of the program as given.
   Part 2: the Elves rearrange the program so that every move uses the unused instruction that moves
   the robot furthest; the total distance of the rearranged program.

   Build and run:   cc -O2 -o day02 02/day02.c && ./day02 02/input.txt
   Prints part 1 and part 2 on two lines. With no argument it reads input.txt; "-" reads standard
   input. Whitespace (the final newline) is ignored; any other character that is not one of
   r o y g b v is an error.

   Both parts move the robot literally, one waypoint at a time (steps_to). Each answer is also
   checked against a closed form proved in the Lean model:
     part 1  6 * laps + final color, laps = moves to the same or an earlier color
             (02/Day02/Algo.lean, answer_closed); and the per-letter formula of its loop;
     part 2  6 * n - maxKey, maxKey = how far back from red the furthest-back color in the program
             is (red 0, violet 1, blue 2, green 3, yellow 4, orange 5)
             (02/Day02/Part2Closed.lean, answer2_closed). */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char LETTERS[] = "roygbv";

/* Color index in the pattern roygbv, or -1 for any other character. */
static int color_index(int ch)
{
    switch (ch) {
    case 'r': return 0;
    case 'o': return 1;
    case 'y': return 2;
    case 'g': return 3;
    case 'b': return 4;
    case 'v': return 5;
    default:  return -1;
    }
}

/* Walk from a waypoint of color `from` to the very next waypoint of color `to`; return the
   number of waypoints traveled (1 to 6). */
static int steps_to(int from, int to)
{
    int pos = from, steps = 0;
    do {
        pos = (pos + 1) % 6;
        steps++;
    } while (pos != to);
    return steps;
}

/* ---- Part 1: run the program as given. ---- */

struct robot {
    int color;                  /* color index of the waypoint the robot is on */
    unsigned long long walked;  /* distance, stepping one waypoint at a time */
    unsigned long long formula; /* distance, (c + 5 - prev) % 6 + 1 per instruction */
    unsigned long long laps;    /* moves to the same or an earlier color */
    unsigned long long moves;
    unsigned long long count[6];/* instructions of each color (for part 2) */
};

static void robot_init(struct robot *r)
{
    memset(r, 0, sizeof *r);    /* on waypoint 0, which is red */
}

static void robot_move(struct robot *r, int c)
{
    r->walked += (unsigned)steps_to(r->color, c);
    r->formula += (unsigned)((c + 5 - r->color) % 6 + 1);
    if (c <= r->color)
        r->laps++;
    r->color = c;
    r->moves++;
    r->count[c]++;
}

static unsigned long long part1_closed(const struct robot *r)
{
    return 6 * r->laps + (unsigned long long)r->color;
}

/* ---- Part 2: the Elves' trick. ---- */

/* Rearrange the instructions counted in count[] by the trick and return the distance. If `out`
   is not NULL it receives the rearranged program as a string. */
static unsigned long long part2(const unsigned long long count[6], char *out)
{
    unsigned long long left[6];
    memcpy(left, count, sizeof left);
    int color = 0;              /* start on red */
    unsigned long long total = 0;
    size_t len = 0;
    for (;;) {
        int pick = -1, far = 0;
        for (int c = 0; c < 6; c++) {           /* the unused instruction that moves furthest */
            if (left[c] > 0 && steps_to(color, c) > far) {
                far = steps_to(color, c);
                pick = c;
            }
        }
        if (pick < 0)
            break;                              /* all instructions used */
        total += (unsigned)far;
        left[pick]--;
        color = pick;
        if (out)
            out[len++] = LETTERS[pick];
    }
    if (out)
        out[len] = '\0';
    return total;
}

static unsigned long long part2_closed(const unsigned long long count[6])
{
    unsigned long long n = 0;
    int max_key = 0;
    for (int c = 0; c < 6; c++) {
        n += count[c];
        if (count[c] > 0 && (6 - c) % 6 > max_key)
            max_key = (6 - c) % 6;
    }
    return 6 * n - (unsigned long long)max_key;
}

/* ---- The examples from the statement. ---- */

static void run_string(const char *prog, struct robot *r)
{
    robot_init(r);
    for (const char *p = prog; *p; p++)
        robot_move(r, color_index((unsigned char)*p));
}

static int check_examples(void)
{
    static const struct { const char *prog; unsigned long long want; } ex1[] = {
        { "obbvb", 16 }, { "roygbv", 11 }, { "vbgyor", 30 }, { "vvvvvv", 35 },
    };
    static const struct { const char *prog, *order; unsigned long long want; } ex2[] = {
        { "rybryb", "rrbbyy", 32 }, { "vrvbvg", "rvvvbg", 33 },
        { "groovyyoyo", NULL, 55 }, { "roygbvroygbvroygbv", NULL, 103 },
    };
    int ok = 1;
    struct robot r;
    char order[32];
    for (size_t i = 0; i < sizeof ex1 / sizeof ex1[0]; i++) {
        run_string(ex1[i].prog, &r);
        if (r.walked != ex1[i].want) {
            fprintf(stderr, "part 1 example %s: got %llu, expected %llu\n",
                    ex1[i].prog, r.walked, ex1[i].want);
            ok = 0;
        }
    }
    for (size_t i = 0; i < sizeof ex2 / sizeof ex2[0]; i++) {
        run_string(ex2[i].prog, &r);
        unsigned long long got = part2(r.count, order);
        if (got != ex2[i].want || (ex2[i].order && strcmp(order, ex2[i].order) != 0)) {
            fprintf(stderr, "part 2 example %s: got %s, %llu\n", ex2[i].prog, order, got);
            ok = 0;
        }
    }
    return ok;
}

/* ---- Reading the input. ---- */

/* Read the program from f one character at a time, running part 1 and counting colors.
   Returns 0, or 1 after reporting an unexpected character. */
static int read_program(FILE *f, const char *name, struct robot *r)
{
    robot_init(r);
    long offset = 0;
    int ch;
    while ((ch = fgetc(f)) != EOF) {
        int c = color_index(ch);
        if (c >= 0)
            robot_move(r, c);
        else if (ch != ' ' && ch != '\t' && ch != '\n' && ch != '\r') {
            fprintf(stderr, "%s: unexpected character 0x%02x at offset %ld\n", name, ch, offset);
            return 1;
        }
        offset++;
    }
    return 0;
}

#ifndef DAY02_NO_MAIN   /* 02/perf/bench_v0.c includes this file without main */
int main(int argc, char **argv)
{
    const char *path = argc > 1 ? argv[1] : "input.txt";

    if (!check_examples())
        return 2;

    FILE *f = strcmp(path, "-") == 0 ? stdin : fopen(path, "r");
    if (!f) {
        perror(path);
        return 1;
    }

    struct robot r;
    if (read_program(f, path, &r) != 0)
        return 1;
    if (f != stdin)
        fclose(f);

    unsigned long long p2 = part2(r.count, NULL);

    if (r.walked != r.formula || r.walked != part1_closed(&r) || p2 != part2_closed(r.count)) {
        fprintf(stderr, "internal mismatch: part 1 walked %llu, formula %llu, closed form %llu; "
                "part 2 %llu, closed form %llu\n", r.walked, r.formula, part1_closed(&r),
                p2, part2_closed(r.count));
        return 3;
    }

    printf("%llu\n%llu\n", r.walked, p2);
    fprintf(stderr, "%llu instructions (r %llu, o %llu, y %llu, g %llu, b %llu, v %llu); "
            "part 1: %llu laps, ends on %c\n", r.moves, r.count[0], r.count[1], r.count[2],
            r.count[3], r.count[4], r.count[5], r.laps, LETTERS[r.color]);
    return 0;
}
#endif
```

## Benchmarks of v0

`perf/run_bench.command` measures v0 in two places, both with plain `-O2` and `-O3`:

* natively on the Mac (M2 Ultra, macOS, Apple clang 21), raw output in `perf/results_bench_Darwin.txt`;
* in the Linux VM on the same Mac (4 cores visible, GCC 11.4), raw output in
  `perf/results_bench_Linux.txt`.

`perf/bench_v0.c` includes `day02.c` unchanged, except that its `main` is left out. Each in-process
number is the minimum over 15 repeats of the mean over a batch of about 20 ms. Two VM runs agreed
within 3%.

**Native, macOS:**

| What is timed | `-O2` ns | ns per instruction | `-O3` ns | ns per instruction |
|---|---:|---:|---:|---:|
| solve: read with `fgetc`, both parts, the checks | 73,281 | 71.8 | 78,867 | 77.3 |
| part 1 loop, from memory | 3,025 | 3.0 | 4,094 | 4.0 |
| part 2, from the color counts | 15,210 | 14.9 | 20,452 | 20.1 |
| the examples self-check | 810 | | 1,002 | |
| the whole process: spawn, run, exit (min / median of 300) | 1,320,000 / 1,433,000 | | 1,331,000 / 1,427,000 | |

**Linux VM:**

| What is timed | `-O2` ns | ns per instruction | `-O3` ns | ns per instruction |
|---|---:|---:|---:|---:|
| solve: read with `fgetc`, both parts, the checks | 37,562 | 36.8 | 30,148 | 29.6 |
| part 1 loop, from memory | 14,572 | 14.3 | 3,640 | 3.6 |
| part 2, from the color counts | 20,785 | 20.4 | 28,063 | 27.5 |
| the examples self-check | 1,487 | | 1,436 | |
| the whole process: spawn, run, exit (min / median of 300) | 795,000 / 1,230,000 | | 887,000 / 1,088,000 | |

Takeaways:

* **Process start-up dominates.** Running `./day02` takes about 1.32 ms on the Mac (0.80–0.89 ms in the
  VM). Solving takes 73–79 µs on the Mac (30–38 µs in the VM), so 94–96% of the wall time is starting
  and stopping the process.
* **On the Mac, reading the input is most of v0's solve time.** The two loops take about 18 µs; reading
  1021 characters through stdio (`fmemopen` and `fgetc`) takes the other 55 µs, about 54 ns per
  character. In the VM, with glibc, the whole solve is barely more than the two loops: at most about
  2 µs of reading.
* **Part 2 is the larger part.** For each of the 1020 moves, v0 tries six colors and walks to each one
  waypoint at a time, sometimes twice (once to compare, once to keep). That's up to 42 short loop steps
  per instruction, against at most 6 for part 1.
* **`-O3` is not always faster.** With GCC in the VM, `-O3` makes the part 1 loop 4× faster but part 2
  about 35% slower. With Apple clang, `-O3` is slower than `-O2` on both loops (by 35% and 34%). I
  haven't looked at the generated code yet.
* **Closed forms.** Both parts have closed forms (proved in Lean), and v0 already computes them as
  checks. The next section builds the fastest version on them: one pass for both parts, 800–1,000×
  faster than v0.

## The fastest algorithm and the M2 roofline

Three Lean files (`Day02/Lower.lean`, `Day02/Fast.lean`, `Day02/Roofline.lean`) and two C versions
(`perf/day02_fast.c`) answer "how fast can this go?" All the proofs use only the standard axioms.

### Every algorithm must read every letter (`Lower.lean`)

As on Day 1, an algorithm is modeled as a decision tree. It sees the program only by asking "what is
letter i?", and each question may depend on the answers so far.

* **Take the all-red program `rrr…r`.** Changing any single letter to orange changes both answers.
  Part 1 drops by 6, or by 5 if it's the last letter; part 2 drops by 5 (`answer_set`, `answer2_set`).
* **So every letter must be read.** If an algorithm skips letter j, it can't tell the program apart from
  the one with letter j changed, so it is wrong on one of them (`DT.reads_of_sensitive`).
* **The bound.** Every correct algorithm reads all n letters on that program. That holds for part 1
  (`lower_bound`), part 2 (`lower_bound2`) and both together (`lower_bound_both`).

### One pass computes both answers (`Fast.lean`)

Number the colors around the cycle starting at orange, with red last: `rot` is o 1, y 2, g 3, b 4, v 5,
r 6. The robot starts on red, which is 6. In this numbering the two closed forms become one pass with
four numbers of state:

* **Part 1.** A move to a color whose `rot` is at most the current one costs a lap, and the moves
  telescope, so part 1 = 6 · laps + `rot`(last letter) − 6.
* **Part 2.** `rot` = 6 − `key`, so part 2 = 6 · n + (smallest `rot`) − 6.

`fused_eq` proves this one pass equals both answers. `fusedDT_optimal` proves that reading each letter
once and running it is correct and reads exactly n letters, which matches the lower bound, so it is
optimal in this model. The kernel also runs it on the whole input: `input_fused : fused input = (3690,
6115)`. That is a direct check of part 2, where evaluating the greedy rearrangement itself was too
slow.

### The NEON kernel, v2 (`perf/day02_fast.c`)

v2 is the one pass on 16 letters at a time. The proofs behind it are in `Fast.lean`; that the assembly
computes them is checked by test.

* **Lane values.** NEON has no single instruction that puts the ASCII letters in the cycle order.
  I searched every one-operation transform: no `eor`, `add`, `mul`, `and`, shift, `rbit` or `cnt`
  works. Two do: `and #30`, then `mul #56`. That gives o y g b v r the values 16, 64, 80, 112, 208,
  240, increasing like `rot` (`kmap_le_iff`).
* **One block of 16.** Per block the kernel does `ld`, `and`, `mul`, `ext` (the previous letter),
  `cmhs`, `sub` (count the laps) and `umin` (part 2), which is six vector operations.
* **Four blocks per iteration.** It keeps four counters, so the 2-cycle vector latency doesn't
  serialize the loop.
* **Block boundaries.** Splitting the lap count at a block boundary, carrying the last letter of the
  previous block (what `ext` does), gives the same count (`kLapsFrom_append`, `kLaps_eq`).
* **No overflow.** Each 8-bit lane counter gains at most one per block, so it holds the exact count if
  it is widened at least every 255 blocks (`lanes_le`, `lanes_mod`; the kernel widens every 252).
* **Part 2's minimum.** The smallest lane value reads back as the smallest `rot` (`rotOfK_foldl_min`).
* **The tail.** The last 12 letters are an overlapping load of the final 16, with the lanes already
  counted masked off.

v1 is the same pass in plain scalar C. Both versions agree with v0 on the input and on 3,503 random
programs of up to 9,000 letters. That range also covers inputs long enough to need counter widening.

### The roofline (`Roofline.lean`)

The machine model is the same as Day 1's, for the M2's performance core: per cycle at most 3 loads,
4 SIMD operations and 8 uops, and each load reads at most 16 bytes.

* **For every algorithm** (`roofline_input`): a correct algorithm reads every letter of an all-red
  program of 1020 letters. If its reads are served by 16-byte loads, that takes at least 64 loads, so
  at least **22 cycles**, for either part.
* **For the v2 kernel** (`kernel_floor_input`): 64 blocks of six SIMD operations need at least **96
  cycles** on four SIMD pipes. Decode needs 62 cycles (31 uops per four blocks, eight per cycle) and
  loads need 22, so the SIMD pipes are the binding limit.

Measured natively on the Mac (Apple clang 21, `-O3`) and in the Linux VM (GCC 11.4, `-O3`). Cycles
are time × clock, where the clock is measured in the same run with a chain of dependent adds: 3.44 GHz
on the Mac, 3.47 GHz in the VM. On the Mac the hardware cycle counter gives the same numbers (73 and 73
for v3, 106 and 106 for v2), which confirms the method. Raw output is in
`perf/results_bench_Darwin.txt` and `perf/results_bench_Linux.txt`.

| | Mac ns | Mac cycles | VM ns | VM cycles |
|---|---:|---:|---:|---:|
| floor for any algorithm (64 loads, 3 per cycle) | | 22 | | 22 |
| floor for the v3 kernel (256 SIMD operations, 4 per cycle) | | 64 | | 64 |
| floor for the v2 kernel (384 SIMD operations, 4 per cycle) | | 96 | | 96 |
| **v3, NEON, superoptimized** (next section) | **21.1** | **73** | **21.9** | **76** |
| v4, NEON + integer units (last section) | 22.6 | 78 | 24.0 | 83 |
| **v2, NEON** | **30.7** | **106** | **31.3** | **109** |
| v1, scalar one pass | 314 | 1,081 | 595 | 2,067 |
| v0, from memory (`day02.c`) | 23,756 | 81,835 | 32,265 | 112,090 |

* **v2 is within 7–10% of its own floor on the Mac** (103–106 cycles over two runs, against 96), and
  within 14% in the VM. The rest is the call, setup, the tail block and the final reductions. Other VM
  runs measured 105–110 cycles.
* **v3 is within 14% of its own floor on the Mac** (73 cycles against 64). In the VM it's 71–78 across
  runs. On longer programs it reaches the floor (last section).
* **The gap to 22 cycles.** That's the vector operations: six per 16 letters for v2, four for v3.
  The floor for every algorithm counts only loads. The superoptimizer (next section) shows four is the
  fewest for a block in its grammar, but that is not a proof for every possible program.
* **Why v1 is slower.** It does a handful of scalar operations per letter: about 1.1 cycles per letter
  with Apple clang in this run (1.5 in the first) and 2 with GCC. v2 does six vector operations per 16
  letters.

## Superoptimizing the NEON block (`superopt/`, outside this repo)

The earlier superoptimizers (`aarch64-superopt`, `superopt32`) cover scalar code, not NEON, so this is a
new one for 8-bit vector lanes. `lanes.py` is plain Python and NumPy.

### Why an exhaustive search is exact here

Every instruction in the block works lane by lane on bytes, except `ext`, which hands each lane the
previous letter's value. So a lane only ever sees two letters, the previous one and the current one,
each one of r o y g b v. A block is correct if and only if it is correct on those 36 pairs. That makes
it possible to try every instruction with every 8-bit constant (both constants for the three-operand
ones) and know nothing was missed.

### The grammar

The grammar has 59 NEON instructions on 8-bit lanes, 153 forms counting operand orders and shift
amounts:
* arithmetic, saturating, halving and absolute-difference ops;
* `mul` and `pmul`, logic, compares, shifts by an immediate or by a register;
* counting and bit-reversal ops;
* the three-operand `mla`, `mls`, `uaba`, `saba`, `usra`, `ssra`, `sli`, `sri` and `bsl`.

Constants live in registers, set up before the loop.

The model was checked against real NEON. `hwcheck.c` runs all 47 binary and accumulate operations on
all 65,536 operand pairs on the M2 (in the Linux VM) and in emulation. Both give 0 mismatches
(`results/hwcheck_Linux.txt`).

### What it found (`results/lanes_report.txt`)

| Search | Programs | Result |
|---|---:|---|
| A. one instruction that puts the letters in cycle order, starting at orange (what part 2's minimum needs) | 413,254 | **none** |
| A. one instruction that puts them in cycle order from any starting color | 413,254 | **`pmul #24` and `pmul #25`** |
| B. a part 1 block of map → `ext` → combine → accumulate, with the map at most one instruction | 28.4 million | 189 correct blocks; **the fewest is 4 instructions**, none of 3 |
| C. the same with a second, unaligned load for the previous letter instead of `ext`, one side unmapped | 100.4 million | **none** |

The correctness test in B and C needs a short explanation. The counter only has to determine the number
of laps once it is summed over the program. So the block is correct exactly when each lane adds
`a · [lap] + G(current) − G(previous) + e` for some nonzero `a`, function `G` and constant `e`. The `G`
terms cancel along the program. The search checks this as an exact linear condition.

### The new kernel, v3 (`solve_v3` in `perf/day02_fast.c`)

* **The map.** `pmul x, #25` is a carry-less multiply. It maps r o y g b v to 194, 231, 33, 47, 82,
  166, which increases around the cycle starting at yellow: y < g < b < v < r < o.
* **Part 1.** Per block: `pmul`, `ext`, `cmhs`, `sub`. Numbering the cycle from yellow (y 1, g 2, b 3,
  v 4, r 5, o 6), part 1 = 6 · laps + (last letter's number) − 5. The moves telescope, so any starting
  color gives the same distance.
* **Part 2.** No single instruction orders the letters with orange first (search A), so part 2 can't
  ride along for free. Instead: if the program contains an orange, part 2 is 6n − 5, because orange
  has the largest key. v3 checks the first 16 letters for one. If there's none, it runs v2.
  - Your input starts "ro…", so v3 takes the fast path.
  - The worst case stays v2's six operations per block.

`Day02/Fast3.lean` proves the arithmetic:
* `hmap_le_iff`: `pmul8` (carry-less multiply, low 8 bits, as in NEON) orders the letters this way.
* `answer_rotY`: part 1 is 6 · laps + (last letter's number) − 5 in the yellow-first numbering.
* `hLaps_eq`: the kernel's lane count is those laps.
* `answer2_of_orange`: with an orange in the program, part 2 is 6n − 5.
* `input_v3`: the kernel computes the input's lane count, 615; the robot ends on red.

`Roofline.kernel3_floor_input` gives v3's floor:
* 64 cycles on the SIMD pipes;
* 50 cycles on decode (25 uops per four blocks, from the compiled loop);
* 22 cycles on loads.

v3 agrees with v0 on the input and on the same 3,503 random programs. Some of those contain an early
orange and some don't, so both paths are tested.

### What's left

* **Within this grammar, four vector operations per block is the minimum for part 1.** The other
  structures don't help either. Loading the previous letter separately and mapping it costs the same
  four instructions as `ext` does. Skipping the map on either side fails (search C). Accumulators that take two vectors (`uaba`, `mla`, `udot`)
  are symmetric in the two letters, so they can't count laps: the lap relation isn't symmetric.
* **The integer units could take a share of the letters.** That's the remaining idea. But v3 already
  uses most of the decode bandwidth: 25 uops per 64 letters, or 6.25 per cycle at its SIMD rate,
  against a budget of 8. So at best the integer side could add about 10%, before overheads.
* **On the Mac,** v3 takes 73 cycles (21.1 ns) natively, against 103–106 for v2
  (`perf/results_bench_Darwin.txt`).

## Can it go faster still?

This round asked whether anything shorter than v3's four vector instructions per 16 letters exists,
and whether the integer units, which v3 leaves idle, can add speed. Everything below is either proved
in Lean (`Day02/Limits.lean`, `Day02/Swar.lean`, `Day02/Roofline.lean`; standard axioms only),
decided by Z3, or searched exhaustively.

### No shorter NEON block, for every shape tried

Write `C(p, c)` for what a block adds to a lane counter, given the previous and current letter. A block
counts laps exactly when `C = a · lap + G(c) − G(p) + e` with `a ≠ 0` (the `G` terms cancel along the
program). Here is what each shape of block runs into:

| Shape of block | Why it fails | Evidence |
|---|---|---|
| any instruction that treats its two inputs alike (`uaba`, `mla`, `udot`, `uabd`, `umin`, `add`, `eor`, …) on two letters with the same map, as `ext` gives | a symmetric amount cannot count laps | `Limits.symmetric_no` |
| `bsl` with a constant mask, `sli`, `sri`, then any shift-and-add accumulate | the amount splits into a part from each letter, and such parts cancel | `Limits.separable_no` |
| exact products with any two maps (`umlal`, `udot`, `sdot`, `usdot`) | a product cannot count laps | `Limits.product_no` |
| a step that gives two previous letters the same amounts | it must tell all six letters apart | `Limits.rows_distinct` |
| absolute difference with any two maps (`uaba`, `saba`) | no values at all work | Z3, `superopt/twoinput.py` |
| 8-bit wrapping `mla`/`mls`, amounts small enough to accumulate (≤ 127) | none among all one-instruction maps | enumeration (README text below) |
| map, `ext`, combine, accumulate, map at most one instruction | the fewest is 4 instructions | search B (`lanes.py`) |
| the same with a second load instead of `ext`, one side unmapped | no 3-instruction block | search C (`lanes.py`) |

For the 8-bit `mla`/`mls` case, Z3 first found a "solution". It turned out to hide the lap
information in the product's carry (scale `a = 256`), which an 8-bit accumulator discards. With the
amounts kept small enough to accumulate, none of the one-instruction maps works. That was 526, 692
and 26,696 candidate maps for amount limits of 15, 63 and 127.

`Limits.lap_rotation` proves that numbering the cycle from a different color changes the lap
indicator only by terms that cancel. So none of this depends on where the cycle starts.

### The integer units: a proved ceiling, then a measurement

* **A byte-wise map for 64-bit registers.** `superopt/swar.py` searched maps that work byte by
  byte in a 64-bit register, using integer instructions that never carry between bytes. The shortest
  is two instructions: add 23 to each byte, then AND with 0x6C. That gives r o y g b v the values 8, 4,
  0, 108, 104, 12, which are below 128 and decrease around the cycle starting from green.
* **Eight letters in seven instructions.** With those values, `(hc + 0x80…80) − hp` compares eight
  letters with their predecessors at once. `Swar.pack_sub` proves no borrow crosses a byte, and
  `lap_bit` proves bit 7 of byte i is the lap bit. With the load, the map, the shift-in of the
  previous letter and the count, that's 7 integer instructions per 8 letters.
* **Two regions with different numberings.** `answer_two_regions` proves that counting the first
  letters green-first in integer registers and the rest yellow-first in NEON gives part 1.
* **The ceiling** (`Roofline.hybrid_floor`): over every split of the 1020 letters, the floor drops from
  64 cycles (NEON alone) to at best 55, with an ideal NEON loop of 21 instructions per four blocks.
  With v3's actual loop shape (25 instructions) it's 58. The limit is the 8 instructions per cycle the
  core can issue: v3 already uses most of them.
* **The measurement.** v4 runs the integer half alongside v3's loop: one 8-letter word per four NEON
  blocks, 72 letters per iteration in 33 instructions. It agrees with v0 on all tests but is not
  faster:

| | 1,020 letters | 10,200 letters | 61,200 letters |
|---|---:|---:|---:|
| v3, cycles per letter | 0.075 | 0.066 | **0.063** |
| v4, cycles per letter | 0.082 | 0.067 | 0.064 |
| v3's floor (4 SIMD operations per 16 letters, 4 per cycle) | 0.0625 | 0.0625 | 0.0625 |

Measured in the Linux VM; raw output in `perf/results_bench_Linux.txt` and `perf/results_long_Linux.txt`.

* **v3 reaches its floor on long programs:** 0.063 cycles per letter, against 0.0625. On the 1,020-letter
  input, roughly 10 cycles of setup and wind-down are what stand between it and the floor.
* **v4 never gets ahead.** Its loop takes about 4.7 cycles per 72 letters instead of the 4.25 the
  model predicts.
* **The Mac's counters show why** (`perf/day02_fast.c` reads them as Day 1 did; raw output in
  `perf/results_bench_Darwin.txt`):

| Native, per call | cycles | instructions | instructions per cycle | issue floor (instructions ÷ 8) | SIMD floor |
|---|---:|---:|---:|---:|---:|
| v3 | 73 | 457 | 6.24 | 58 | **64** |
| v4 | 78 | 561 | 7.15 | **71** | 57 |
| v2 | 106 | 595 | 5.59 | 75 | **96** |

  * v4 retires about 104 more instructions per call than v3: the integer words, plus extra setup and
    wind-down. That makes it limited by instruction issue, at 7.15 per cycle against a maximum of 8.
    Its floor of 71 cycles is above v3's floor of 64 (`Roofline.issue_floors_measured`).
  * v3 stays limited by its vector units.
  * The integer units would only help if the extra instructions cost less than the vector work they
    replace, and on 1,020 letters they don't.
* **The width probe agrees.** `perf/probes/width.c` shows the core sustains 8 instructions per cycle on
  a plain mix of 4 vector and 4 integer adds per group: 8.2 natively and 8.2 in the VM
  (`probes/results/width_Linux.txt`, `perf/results_bench_Darwin.txt`).

### Where that leaves things

* **For this input,** v3 takes 73 cycles natively, 9 above its proved floor of 64.
* **To go below 64**, a block would need fewer than four vector instructions. That means a shape
  outside every structure checked above.
* **The integer units** can lift the ceiling to 55 cycles at most, and in practice they have not
  helped.
* **Process start-up** (about 1 ms) dwarfs all of it.

## On x86: AVX-512 in the cloud workspace

The machine here is the cloud workspace, not the Linux VM on the Mac (that one is AArch64): an Intel
Xeon, family 6 model 207 (Emerald Rapids class), 2 vCPUs under KVM, measured at 3.2–3.4 GHz. It has
AVX-512 with BW, VBMI, VBMI2 and GFNI. Its cores fold chains of immediate adds, so the clock probe in
`perf/day02_fast.c` adds a register instead. Raw output: `perf/results_bench_x86.txt`,
`perf/probes/results/x86ports.txt`, `perf/probes/results/x86blocks.txt`.

### One instruction maps a letter to its number (`Day02/X86.lean`)

* **GFNI.** `vgf2p8affineqb` multiplies every byte by an 8×8 bit matrix and XORs a constant. The low
  five bits of the six letters' bytes are affinely independent, so some matrix sends the six letters to
  any six values. `superopt/gfni.py` solves for the orange-first numbers (o 1, y 2, g 3, b 4, v 5,
  r 6): the matrix is `0x043E210000000000` with constant 0. `gf_rot` checks this in the Lean kernel
  against the instruction's definition in Intel's manual.
* **Two tables do the same.** The 64-entry `vpermb` table (`vb_rot`) and the AVX2 `vpshufb` table
  indexed by `(byte >> 1) & 15` (`pshufb_rot`).
* **So the kernels are the one pass exactly.** They compute the numbers themselves, not just something
  in the same order. `answer_rLaps` proves part 1 = 6 · laps + rot(last) − 6, with laps counted block
  by block from red (`blockLaps_eq`, `rLapsFrom_append`). Part 2 is 6n − 5 once the first 64 letters
  show an orange (`answer2_of_orange`).
* **The shifts in x6 and x7.** `x6prev_eq` proves that `valignq` by seven qwords, then `vpshldq` by
  eight bits, puts in each byte the byte before it, with the previous block's last byte in byte 0.
  `x7prev_eq` proves the same for a `vpermb` rotation with byte 0 blended in from the previous
  block's rotation.

### The kernels (`perf/day02_fast.c`)

All of them agree with v0 on the input and on 3 × 1,101 + 200 random programs.

| Version | Per 64 letters | 1,020 letters | cycles | cycles per letter at 10,200 | at 61,200 |
|---|---|---:|---:|---:|---:|
| v0, from memory | | 39,998 ns | 127,036 | 138 | 136 |
| v1, scalar one pass | | 934 ns | 2,968 | 2.8 | 3.0 |
| x1, AVX2 | `vpshufb` map, signed compare, 32 letters per step | 64.1 ns | 204 | 0.106 | 0.111 |
| x2, AVX-512 | GFNI map of both loads, masked compare and add, `vpminub` for part 2 | 27.9 ns | 89 | 0.079 | 0.098 |
| x3 | x2 with the orange shortcut (no part 2 work per block) | 25.4 ns | 81 | 0.064 | 0.079 |
| x4 | x3 with `vpermb` maps | 25.1 ns | 80 | 0.063 | 0.081 |
| x5 | GFNI on the current letters (port 0), `vpermb` on the load one byte back (port 5); unrolled by four, no masks or branches inside | 19.1 ns | 61 | 0.048 | 0.065 |
| x6 | one aligned load, GFNI, `valignq` + `vpshldq` for the previous letters | 18.2 ns | 58 | 0.046 | 0.050 |
| **x7** | one aligned load, GFNI, `vpermb` rotation + `vpblendmb` for the previous letters, count in `popcnt` | **17.3 ns** | **55** | **0.044** | **0.048** |
| x8 | a 4-slot block (rotation, byte 0 skipped) with the cross-line pair in scalar code; slower | 20.1 ns | 64 | 0.049 | 0.058 |

Timing in this VM varies from run to run. Over ten runs on the input:

| | x5 | x6 | x7 | x8 |
|---|---:|---:|---:|---:|
| cycles, mean | 62.6 | 63.9 | **53.7** | 63.7 |
| cycles, range | 55–66 | 59–88 | **49–57** | 61–66 |

### The ports (`perf/probes/x86ports.c`)

Eight independent copies of each instruction per iteration, on registers only:

| Instructions | Per cycle |
|---|---:|
| `vgf2p8affineqb`, `vpermb`, `vpcmpub`, `valignq`, `vpshldq`, `kmovq` + `popcnt`, each alone | 1 |
| `vpaddb` alone | 2 |
| `vgf2p8affineqb` with `vpermb`, or with `vpcmpub` | 1 of each |
| `vpermb` with `vpcmpub` | ½ of each |
| `vgf2p8affineqb` with `vpshldq` | ½ of each |
| `vpshldq` with `vpcmpub` | 1 of each |
| `valignq` with `vpcmpub` | ½ of each |
| `vgf2p8affineqb` with `valignq` | 1 of each |
| `vpblendmb` alone | 2 |
| `vpermt2b` alone | ½ |
| x5's set: GFNI, `vpermb`, `vpcmpub`, `kmovq` + `popcnt` | one set per 2 cycles |
| x6's set: GFNI, `valignq`, `vpshldq`, `vpcmpub`, masked `vpaddb` | one set per 2.5 cycles |
| x7's set: GFNI, `vpermb`, `vpblendmb`, `vpcmpub`, `kmovq` + `popcnt` | one set per 2.4–2.5 cycles |

So with 512-bit operations in flight, a cycle issues one vector operation on port 0 (GFNI, `vpshldq`,
`kmovq`) and one on port 5 (`vpermb`, `valignq`, `vpcmpub`), and `vpermt2b` takes two port-5 cycles.
`X86.lean` turns that into floors per 64-letter block (`x5_floor`, `x6_floor`, `pt2_floor`,
`four_op_floor`):

| Design | Vector operations per block | Floor per block | Floor for the input (16 blocks) | Measured (mean of ten runs) |
|---|---|---:|---:|---:|
| x5 | 4 (2 on each port) | 2 cycles | 32 | 63 |
| x6 | 5 (2 on port 0, 2 on port 5, 1 on either) | 2.5 cycles | 40 | 64 |
| x7 | 5 (2 on port 0, 2 on port 5, 1 on either) | 2.5 cycles | 40 | 54 |
| one `vpermt2b` for the shift | 3 on port 5 | 3 cycles | 48 | |

### Where the time goes (`perf/probes/x86blocks.c`)

| Inner block alone, 8 KB | Cycles per 64 letters |
|---|---:|
| x5 | 2.92–3.07 |
| x5's instructions with both loads aligned (wrong answer) | 2.21–2.36 |
| x5 counting in vector lanes instead of `popcnt` | 3.34–3.41 |
| x6 | 2.68–2.69 |
| x6 counting through memory (`kmovq` to the stack, `popcnt` from memory) | 3.10–3.69 |
| x7 | 2.67–2.76 |
| with a `vpermt2b` shift | 3.12–3.45 |
| one load one byte back with byte 0 masked off (so it reads one cache line), against a plain split load | 1.81–1.98 against 1.48–1.49 |
| one 16-element `vpgatherdd` | 8.1–8.3 |

Two runs each, `perf/probes/results/x86blocks.txt`.

* **x5 loses its floor to the load one byte back.** That load splits a cache line in every block. With
  the same instructions on aligned loads the block takes 2.21–2.36 cycles, close to its floor of 2; with
  the split it takes 2.92–3.07.
* **x6 and x7 trade the split for one more operation.** Their floor is 2.5, and alone their blocks
  measure 2.67–2.76. On long programs they run about 2.8–3.2 cycles per block (0.044–0.050 cycles per
  letter).
* **On the 1,020-letter input**, x7's 54 cycles are 40 for its blocks at the floor plus about 14 more:
  the orange check, the single blocks and the masked last block, and the call. x6 counts in vector
  lanes and needs a vector sum at the end, which costs it several cycles.
* **Tried and dropped.** Counting through memory to free port 0 made x6's block slower (3.10–3.69
  cycles), and so did counting in vector lanes in x5 (3.34–3.41). x2–x4 also load one byte back, and
  they compute a mask and test for the first block inside the loop; x5 moved those out.

### Superoptimizing the AVX-512 block (`superopt/x86lanes.py`, `Day02/X86.lean`)

GFNI gives the letters any six byte values in one instruction, so on x86 the searches range over
every map, not over one-instruction maps as the NEON search did. Output: `superopt/results/x86_report.txt`.

* **A. No compare with one side unmapped.** If the compare could take the raw letters on one side, a
  block would save its second map. The compare depends on the mapped value only through its place
  among the six raw bytes (13 places), so trying all 13⁶ patterns, on either side, in either operand
  order, with every predicate (equal, not equal, less, less or equal, greater, greater or equal,
  signed or unsigned) tries every map. Meet in the middle makes it 116 million patterns in 2 seconds.
  None counts laps. A control run with the raw side replaced by values already in cycle order finds
  112, so the search does find solutions when they exist.
* **B. No single instruction that both combines and counts.**
  * Among byte-lane instructions, the ones that read an accumulator and two data registers are the
    dot products (`vpdpbusd`), which add a product of two maps (ruled out by `Limits.product_no`), and
    `vpternlogd`. The 52-bit multiply-adds and the funnel shifts work on whole qwords, outside this
    lane model, and are not covered.
  * `vpternlogd` is bitwise, so each counter bit is a two-state machine, and every map `Bool → Bool`
    satisfies f(f(f(b))) = f(b). `ternlog_cannot_count` builds two programs of 256 letters with the same
    length and last letter. For every possible bitwise update, every lane's counter ends in the same
    state, yet part 1 is 1525 for one and 1513 for the other.
* **C. Every block design from the measured port table.** Per 64 letters a block needs:
  * a map (by A);
  * a compare and a separate count (by B);
  * either a second load one byte back with its own map, or a shift of the mapped block in registers
    (two slots: `valignq` + `vpshldq`, `vpermb` + `vpblendmb`, or `vpermt2b`, which takes two port-5
    cycles).

  `aligned_floor` turns that into 5 slots on two ports, 2.5 cycles per block, for any kernel without a
  split load. x6 already met it.
* **What the search found: x7.** Among the 2.5-cycle designs, only `vpermb` + `vpblendmb` keeps the
  floor when the count is `kmovq` + `popcnt`, because the blend can run on either port. Counting in
  `popcnt` means no vector sum at the end. Its block costs the same as x6's, but its whole run on the
  input is shorter: **54 cycles on average over ten runs (about 17 ns)**, the fastest version here.
* **Ideas that measured slower** (`perf/probes/x86blocks.c`, x8 in `perf/day02_fast.c`).
  * A load one byte back with the first byte masked off, so it reads only one cache line: costs more
    than the split load (1.81–1.98 cycles against 1.48–1.49).
  * A 4-slot block that rotates with `vpermb` and leaves the one cross-line pair per block to scalar
    code (x8): it agrees with v0, but the scalar work costs more than the slot it saves (64 cycles on
    the input on average).
  * Gathering those pairs afterwards: a 16-element gather takes about 8 cycles.

### Compared with the M2

x7 takes about 17 ns on the input, against v3's 21.1 ns natively on the M2 (54 cycles against 73). Each
AVX-512 instruction covers 64 letters where NEON covers 16, but the Xeon issues only two of these
vector operations per cycle where the M2 issues four NEON operations. Both are within about 15 cycles
of their proved floors (40 and 64).

## Memory safety of the emitted assembly (`Day02/Safety.lean`, `Day02/Safety/*.lean`)

The question here is whether the code the compiler actually emits ever reads or writes outside its
allowed memory:
* the input, `p[0..n)`;
* the two answer slots;
* its own stack;
* its constant tables.

That is proved, in Lean, for every optimized kernel on both machines, exactly as the compilers
emitted them: 13 functions and 1,364 loads and stores. The only input is the assembly. Nobody wrote
annotations, loop invariants or proofs: the tool infers what the proof needs.

### How it works

* **A verified checker (`Safety.lean`).** A small language of integer variables with five
  instructions: `set`, `havoc`, `assume`, `check` and `access region addr len`. Programs are pieces
  of straight-line code between cut points (the entry, the loop heads, the exit). `sound` proves,
  once, that if every piece's verification condition holds, no run makes an access outside its
  region (`Safe`).
* **Lifting the assembly (trusted).** `asmsafe.py` (kept outside this repo, in
  `~/agent/coreutils/smt_solvers/_incoming/asmsafe_day02/`) turns each instruction into a few of these:
  * General registers hold their unsigned 64-bit values. Arithmetic is exact integer arithmetic plus
    a `check` that it does not wrap; 32-bit operations add a `check` that their inputs fit.
  * Compares and branches become `assume`s on each path. A conditional move (`cmov`, `csel`,
    `csinc`, `cinc`) whose result reaches an address or a branch splits the path in two.
  * Some operations are kept exact, as linear facts:
    * shifts right, as floor division;
    * `and` with a low or a high mask;
    * the low 32 bits of a register used as an index;
    * division by a constant (`umulh` by a constant built with `mov`/`movk`).
  * Loads, stores, `push`, `pop` and `ret` become accesses.
  * Values the lifter does not follow (vector data, loaded bytes, popcounts) are havocked within
    their range. A NEON byte or halfword reduction (`uminv b0`, `addv h0`, ...) bounds what
    `fmov` then reads out of that register.
  * Mask registers carry two ghost variables, the lowest and highest lane they can select, so a
    masked load reads only those bytes.
* **Inferring the invariants (not trusted).** At each loop head:
  * Affine equalities (Karr's algorithm), over the registers and a ghost copy of each register at
    loop entry. Inequalities that the other facts force to be equalities are fed back in as
    equalities. This happens, for instance, when an exit test `x11 <= x13` meets a loop that keeps
    `x13 <= x11`.
  * Bounds on `v`, `v − w`, `v − n`, `p − v` and on relations that hold on some entering paths but
    not all (`x19 + x4 − x18`, one side of a `min`). Each bound is the largest value over the
    paths that enter the loop, computed by linear programming (HiGHS) under the facts at their
    start, plus the next two constants of the program.
  * Branch facts on the entering paths, carried through values the path overwrites by
    Fourier–Motzkin elimination. That is how `72 · x14 ≤ n` survives `umulh` and two shifts.
  * Divisibility of each register's distance from its entry value (`32 | rax − rax@3`).

  Houdini, with Z3, keeps the candidates that hold on entry and survive every path. Then the
  equalities and bounds are recomputed under what was kept, and the cycle repeats until nothing
  new appears. Arithmetic whose result never reaches an address, a branch or a callee is widened to
  "any value". Unsat cores then prune the invariants to what the proof uses. They also cut each
  piece down to the assumes and writes its proof needs; dropping an assume only adds runs.
* **The certificate.** One generated Lean file per kernel (`Day02/Safety/ArmV1.lean` …
  `X86X8.lean`) holds the lifted program and the invariants as Lean terms. One generic tactic
  proves every piece: unfold, split, `omega`. Each file ends in a theorem such as
  `solve_v4_safe : Safe solve_v4_prog`.

### Results

| Kernel | Compiler | Paths | Loop heads | Accesses | Facts kept | Inference | Lean check |
|---|---|---:|---:|---:|---|---:|---:|
| ARM `solve_v1` | clang 18 `-O3 -mcpu=apple-m2` | 8 | 2 | 42 | 46 + 26 | 1.5 min | 19 s |
| ARM `solve_v2` | | 26 | 4 | 72 | 21 + 32 + 44 + 50 | 4.2 min | 49 s |
| ARM `solve_v3` | | 27 | 4 | 66 | 21 + 30 + 42 + 48 | 2.8 min | 43 s |
| ARM `solve_v4` | | 49 | 5 | 279 | 73 + 100 + 64 + 32 + 37 | 18 min | 4.1 min |
| x86 `solve_v1` | gcc 13.3 `-O3 -march=native` | 6 | 1 | 27 | 26 | 11 s | 8 s |
| x86 `solve_x1` | | 24 | 6 | 123 | 34 + 57 + 30 + 37 + 36 + 27 | 2.9 min | 52 s |
| x86 `solve_x2` | | 23 | 2 | 84 | 21 + 40 | 2.0 min | 31 s |
| x86 `solve_x3` | | 26 | 2 | 89 | 21 + 39 | 2.0 min | 34 s |
| x86 `solve_x4` | | 26 | 2 | 89 | 21 + 39 | 1.9 min | 34 s |
| x86 `solve_x5` | | 9 | 2 | 55 | 34 + 32 | 24 s | 12 s |
| x86 `solve_x6` | | 22 | 3 | 122 | 14 + 24 + 26 | 59 s | 21 s |
| x86 `solve_x7` | | 11 | 2 | 66 | 27 + 28 | 24 s | 14 s |
| x86 `solve_x8` | | 18 | 2 | 250 | 55 + 36 | 5.5 min | 48 s |

* **Every access of every optimized kernel is proved: 459 on ARM, 905 on x86.** That includes:
  * v4's two regions, split at 8·⌊n/72⌋ bytes, which the code computes with a multiply-high;
  * the 64 KB pair table of x8;
  * v2's table lookup indexed by a NEON `uminv` result shifted right by 4;
  * the masked AVX-512 tails, and the loads that start one byte before the current block.
* **Time.** Inference ran on the 2-core cloud workspace. Lean checks run one per file, so
  `lake build` checks them in parallel; the whole of `Day02` builds in 9 min there. The theorems use
  only the standard axioms (`#print axioms` in `run_day02.command`).
* **Tail calls.** x5, x6 and x7 fall back to `solve_x2` by tail call, and ARM v4 falls back to
  `solve_v3`. The certificate checks that they pass the same p, n, answer slots and stack; the
  callee has its own proof.
* **Not proved: the plain C reference v0.** On x86, 52 of 62 accesses are proved; on ARM, 192 of
  220. v0 indexes its color counts by `x mod 6`, computed with signed 32-bit multiply-high
  arithmetic (`imul` by 715827883, `sar`, `movslq`). The lifter does not model signed 32-bit
  values.

### What is assumed

* **The contract:** n < 2³¹; the pointers lie in [4096, 2⁴⁷]; the stack has 4 KB of room below the
  return address.
* **The lifter's reading of each instruction.** This includes:
  * that masked-off lanes of a masked load are not accessed;
  * that a scalar write to a NEON register clears its other lanes;
  * the sizes of the constant tables and of `.comm` data, taken from the assembly.
* **The rest of the toolchain:** the assembler, the linker and the hardware.

## Beyond Day 2: memory safety for any well-written kernel

The Day 2 tool knew its kernels: one contract (`p[0..n)`, two answer slots, n < 2³¹) and a few
templates tuned to their loops. The next step was to make it work for any ordinary kernel. You give
it the assembly and a C prototype; it gives back a Lean proof. The general tool lives outside this
repo, in `~/agent/coreutils/smt_solvers/_incoming/asmsafe/` (frozen Day 2 version:
`_incoming/asmsafe_day02/`). Its own README has the details. What changed:

* **The contract comes from the C prototype.** Pointer bounds use the annotations of clang's
  `-fbounds-safety`, and extra facts go in `__requires(...)`:

  ```c
  uint32_t max_u32(const uint32_t *__counted_by(n) p, size_t n) __requires(n >= 1);
  void merge_u32(const uint32_t *__counted_by(na) a, size_t na,
                 const uint32_t *__counted_by(nb) b, size_t nb,
                 uint32_t *__counted_by(na + nb) out);
  ```

  Integer parameters range over their C type: for a narrow one, only the low bits of the register
  are defined, and signed 64-bit values are read as two's complement. Calls are proved modularly
  against the callee's contract. That includes tail calls and gcc's tail call to `memcpy`
  (built-in contracts for `memcpy`, `memmove`, `memset` and `memcmp`). A call with no contract
  stays unproved.
* **More of the instruction set is lifted exactly:**
  * x86 `setcc`, and AArch64 `ccmp`/`ccmn` (clang's `i < na && j < nb` loop test);
  * masks and right shifts sharing one bit split of a value;
  * flags taken from the result register.

  Where code really does wrap, the lifter uses modular arithmetic `r = e − 2⁶⁴k` instead of
  failing. Examples are the pointer differences of clang's runtime alias checks, and `neg`.
  Indirect jumps and calls end the path with an unproved obligation.
* **Inference handles ordinary loops** without templates for one kernel:
  * stride divisibility filtered by each loop's steps, carried from an outer loop into its inner loops;
  * exit bounds of `!=` loops, last-trip access bounds, and wrapped (negative) counters;
  * implied equalities pinned before the first Karr pass;
  * LP bounds that skip wrapped paths and offer the one-tighter integer bound;
  * Karr skips paths whose own conditions contradict each other. That is how `k = i + j` survives
    the two `cinc`s of the merge loop.
* **Checks are assert-then-assume** in the verified checker (`check c` proves c, then lets the
  rest of the piece use it). The generated certificates check against the tool's own copy of
  `Safety.lean`, namespace `AsmSafe.Safety`.

### The corpus

28 kernels in plain C, compiled by gcc and clang for x86-64 (AVX2) and AArch64 at `-O2`/`-O3`. They
include:
* sums, dot products, `saxpy`, copies and fills;
* a prefix sum, a histogram, `find_first`, `max`, `reverse`;
* a binary search and an insertion sort;
* a 4×4 matmul and a stencil, and a ring buffer;
* SWAR `memchr`, a number parser, RLE encode, a merge, CRC-32 by table;
* a 64-wide blur, a bounds-checked gather, `add_rows` and `count_lt_u16`.

Results: seven builds, with a 10-minute limit per function, on the 2-core cloud workspace.

| Build | Proved | Accesses proved | Not proved |
|---|---:|---:|---|
| x86-64 gcc 13.3 `-O2 -march=x86-64-v3` | 27 / 28 | 330 | `ring_push` |
| x86-64 gcc 13.3 `-O3` | 26 / 28 | 2,609 | `ring_push`, `merge_u32` (timeout) |
| x86-64 clang 18.1 `-O2 -march=x86-64-v3` | 27 / 28 | 1,829 | `ring_push` |
| x86-64 clang 18.1 `-O3` | 26 / 28 | 1,373 | `ring_push`, `merge_u32` (timeout) |
| AArch64 gcc 13.3 `-O2 -mcpu=neoverse-n1` | 27 / 28 | 215 | `ring_push` |
| AArch64 clang 18.1 `-O2 -mcpu=apple-m2` | 27 / 28 | 663 | `ring_push` |
| AArch64 clang 18.1 `-O3` | 26 / 28 | 444 | `ring_push`, `merge_u32` (timeout) |

**186 of 196 functions are proved, covering 7,463 loads and stores.** The median time per function is
3–25 s. The six-loop `merge_u32` proves at `-O2` (about 20 min with clang's vectorized tails), but
not within 10 min at `-O3`.

Each proved function has a Lean certificate, `theorem <fn>_safe : Safe <fn>_prog`. Lean has
checked 185 of them, and `#print axioms` shows only the standard three. The one left,
ARM clang `merge_u32` (460 KB), needs more than the workspace's 7 GB. `check_all.command` in the
tool's `lean/` folder builds all of them on the Mac.

**The one real limit found: counters that wrap mod 2⁶⁴ on purpose.** In `ring_push`,
`ring[(h + i) & 255]` has h loaded from memory, and gcc turns it into the pointer `p − h` plus the
counter `h + i`, both of which wrap. A proof would need a ghost iteration count, which the
inference does not introduce yet.
