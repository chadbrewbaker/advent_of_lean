# Day 5, parts 1 and 2

<!-- advent-riddle:start -->
## The riddle: Door 5 · The Fancy Microwave

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down and in [`index.html`](index.html).

![Inside a brick factory, two tall tanks labeled magic smoke leak curly puffs. On a counter sits a microwave whose screen shows 0 and whose buttons say [4], [*2], [oct], [/2], [bksp] and [1→9]. One elf jabs a button and asks how to make it say 30, and another reads a manual that only says press fancily. The train waits through a doorway.](images/day05-story1.svg)

The train chugs past mountains and into a yard \
where a factory puffs, and it's puffing quite hard: \
great tanks of **magic smoke**, stacked to the roof \
(the stuff inside gadgets, and here is the proof).

But inside, in a break room, some Elves are in pain. \
Their lunch is still frozen. They've pressed and in vain! \
The microwave's *fancy*. Its buttons are strange, \
and the screen (starting at **0**) is quite hard to arrange.

A button with **digits**, like **[4]**, sticks them on \
at the end of the screen (if the screen showed a zero, it's gone). \
**[\*2]** multiplies, **[/2]** halves and rounds down, \
**[1→9]** swaps every **1** for a **9** in the town, \
**[bksp]** nibbles the last digit away, \
and **[oct]** writes the number in *eights*, as they say: \
count in eights, not in tens, and then read what you see. \
(So an **8** becomes **10**, and a **9** becomes **11**, you'll agree.)

"Please," say the Elves, "we can't phone you each time. \
Just tell us *each number* that's ours for a dime, \
reachable in at most three little pushes, \
and add them all up." (They are tired of fusses.)

> #### The riddle
>
> A small fancy microwave has only three keys: \
> **[4]**, then **[\*2]**, then **[oct]**, if you please. \
> From **0**, in at most three presses, which numbers appear? \
> Add each one just once. What's the total, my dear?

---

### The second door: the four-digit screen

![While a big computer cabinet shows COMPILING with an hourglass on top, an elf presses a button on the fancy microwave. Its screen shows 8748 under a sign saying 4 digits max, and the [*9] button goes boop and does nothing, because the answer would be too big. A bearded elf naps on a crate.](images/day05-story2.svg)

Now the Elves' code is compiling. They've time on their hands, \
so they press and they press, as much as it stands. \
"Not three, but as many as ever we please!" \
But the screen is quite small. It shows **four digits**, with ease,

and no more. If a press would make five, it just *won't*: \
the button goes *boop*, and the number? It don't \
change at all. So the numbers stay under ten thousand, \
however you press (and the Elves pressed a thousand).

> #### The riddle
>
> A microwave with just **[12]** and **[\*5]**, \
> and a screen of four digits, starts at **0**, all alive. \
> Press as often as you like. Every number you've seen, \
> add each one once. What's the sum on the screen?

---
<!-- advent-riddle:end -->

AI-assisted (Claude), human review required.

**Problem.** A screen shows a number, starting at 0. Each button changes it: `[A]` appends the digits of A,
`[*A]` multiplies, `[/A]` divides rounding down, `[A->B]` replaces every occurrence of the digits A with B,
`[oct]` reads the octal digits as a decimal number, and `[bksp]` drops the last digit. The answer is the sum
of the distinct numbers reachable with at most three presses.
In part 2 any number of presses is allowed, but the screen shows at most four digits: a press that would go
past 9999 does nothing. The answer is the sum of the distinct numbers reachable that way.

## Lean (`Day05/`, core Lean 4.30, no Mathlib)

| File | What it holds |
|---|---|
| `Spec.lean` | The buttons and what a press does (`press`, on decimal digit lists). `Reachable bs k v` says some sequence of at most k presses shows v. `reach bs k` lists the reachable numbers without repeats (`reach_nodup`), and `mem_reach` proves it lists exactly them. `answer_spec`: every repeat-free list of the reachable numbers has the same sum, `answer bs`, so the answer is determined. |
| `Examples.lean` | Every button behaviour the puzzle text shows (`ex_buttons`), the example's 22 reachable numbers, exactly (`ex_reach`), total 4268 (`ex_answer`), and some of the listed methods run press by press. |
| `Part2Spec.lean` | `press2` (a press that would pass 9999 does nothing) and `Reachable2` (some sequence of presses, any length). The reachable set comes from a certificate: a mask m of numbers. `reachable_le_mask`: if m holds 0 and is closed under every button (`Closed`, checked in ten blocks of 1,000), every reachable number is in m. `mask_le_reachable`: a list of steps, each pressing a button on an earlier number, shows every number in m is reachable (`certB`). `answer2_spec`: then every repeat-free list of the reachable numbers sums to the sum of m. |
| `Part2Cert.lean` | The generated masks and step lists for the example (8,040 numbers) and the input (8,837). The kernel checks them, so they need no review. |
| `Part2.lean` | The puzzle's 4096 / 8192 example of the limit (`ex2_limit`), the example's total 35332647 (`ex2_answer`), and `part2`: any repeat-free list of the input's reachable numbers sums to 40676585. Checking the certificates takes about 3.5 minutes. |
| `Input.lean` | The nine buttons of `input.txt`, with `render` to print them back for the check. Then `input_answer : answer input = 23672` (kernel) and `part1`: any repeat-free list of the reachable numbers sums to 23672. |
| `Roofline.lean` | The floor for every algorithm (decision trees asking what a button does to a number). See the roofline section below. |

Axioms: at most `propext`, `Classical.choice` and `Quot.sound`. The sources use no `sorry` and no `native_decide`.

## C (`day05.c`)

A direct solver. For part 1 it presses every button on every number of the previous level three times, and
keeps a sorted, deduplicated array of the numbers seen. For part 2 it searches from 0 over the 10,000 possible
screens and marks each one it reaches. It checks both examples (4268, 35332647) first.

    cc -O2 -o day05 05/day05.c && ./day05 05/input.txt    # part 1: 23672, part 2: 40676585 (8837 numbers)

## Fast versions and assembly (`perf/day05_fast.c`, `asm/`)

| Version | Part 1 | Part 2 |
|---|---|---|
| `ref` | `day05.c` | `day05.c` |
| `v3` (C) | part 1 as `v2`, with the loop unswitched: the level's numbers go through one button at a time, so the button kind is fixed for a whole inner loop, and [A] is compiled once | |
| `v2` (C) | breadth-first to depth 3: 19 numbers × 9 buttons pressed in integer arithmetic (instead of 819 string presses), a small hash set | level by level (12 levels): each level presses all 9 buttons on 8 (NEON) or 32 (AVX-512) frontier numbers at once in 16-bit lanes, marks every result in a byte array, then one pass makes the next frontier |
| `asm` | | the same levels in three assembly functions per machine (`asm/day05_aarch64.S`, `asm/day05_x86_64.S`): presses, marks, pass, and one sum at the end |

Every button is a short lane formula on a screen 0 ≤ v ≤ 9999. A press past 9999 does nothing.

| Button | Lane formula |
|---|---|
| `[A]` | v ≤ (9999 − A) / 10^L ? 10^L·v + A : v (L = the number of digits of A, leading zeros included) |
| `[*A]` | v ≤ 9999 / A ? v·A : v |
| `[/A]` | one multiply-high when a constant works for every v ≤ 9999 (21 divisors on NEON, 39 on x86, besides powers of two), else (v·c) >> (14 + l) with c = ⌈2^(14+l) / A⌉, l = ⌈log2 A⌉ |
| `[oct]` | v < 4096 ? v + 2·d1 + 36·d2 + 488·d3 : v, with d_k = (v >> 3k) & 7 |
| `[a->b]` (one digit each) | v + (b − a)·Σ 10^k over the digits k equal to a (for a = 0: the units digit, or digits below the leading one) |
| `[bksp]` | v / 10: one `sqdmulh` by 3277 (NEON) or `vpmulhuw` by 6554 (x86). Both constants are the only ones that work. |

**Dropping the presses that do nothing.** 61% of the input's 79,533 presses leave the screen as it was. Both
kernels drop those before marking. AVX-512 uses `vpcompressw`. For app, mul and oct the kernel builds the
"changed" mask with one unsigned compare (lo ≤ v ≤ k), so no second compare is needed. NEON has no compress
instruction. One `addv` over lane weights 256 + 2^i gives both the changed-lane byte and the count. The byte
picks a `tbl` pattern that packs the changed lanes. Marks went from 81,216 to 32,457 per run: on the M2 the
marks went from about 51,000 cycles to 17,000, and the presses from about 21,000 to 34,000.

**Checks.**
* `asm/check/simd_search.py` checks every formula above against the spec on every v. For the divisions it
  searches every constant: the full interval of working constants for each divisor, and whether the C side's
  test finds it. The test is sound and misses 1 divisor on NEON and 2 on x86. Those take the two-step
  fallback, which is exact.
* `perf/day05_fast.c` checks the formulas against `press` on every v for 300 random button sets. It checks the
  assembly's presses on every v for the input and 299 random button sets. Every version must agree with
  `day05.c` on the input and on random button sets.

* `asm/check/press_equiv.py` (z3) reads `.Lp_app`, `.Lp_mul` and `.Lp_div` out of `day05_x86_64.S` and proves
  them for **every** parameter, not only the tested button sets: [A] for every a < 10^L (L = 1..4), [*A] for
  every A = 2..9999, [/A] for every A = 3..9999 that is not a power of two, with the constants `compile_asm`
  computes. On a symbolic screen v ≤ 9999 each block gives the formula's value and its "changed" mask.
* `Day05/Lanes.lean` (core Lean, `bv_decide`): [oct] in both written forms is the octal digits read as decimal
  for v < 4096, its change mask is exactly 8 ≤ v < 4096, and [bksp] is one `vpmulhuw` by 6554 for v ≤ 9999.
* [oct] in the x86 assembly now takes 10 operations: 2·d1 is `(v >> 2) & 14`, one add fewer (equality
  saturation, costkit egraph), and d3 needs no mask, since v >> 9 is at most 7 where the press applies (a
  stochastic search from the kernel, costkit stoke). Both are checked on every v and proved in `Day05/Lanes.lean`;
  the timing difference is within the noise.

    bash 05/perf/run_bench.command      # writes perf/results_bench_<OS>_<arch>.txt and the disassembly
    python3 05/asm/check/simd_search.py
    python3 05/asm/check/press_equiv.py  # about 6 minutes (the division proof)

## A roofline for part 2 (`Day05/Roofline.lean`)

**The floor for every algorithm.** An algorithm sees the buttons only through questions: "what does button i
do to v?" (`DT`). It must be right on every press table. For part 2 that means every table whose results stay
below 10000. The proof is an adversary argument. Suppose a correct algorithm never asks (v, i) for some
reachable v. Change that one answer two ways: to v itself, and to an unreachable w > 0. The algorithm cannot
tell the tables apart, so it answers the same. But the second table reaches everything the first does, plus w,
so the true sums differ.

| Theorem | What it says |
|---|---|
| `part1_must_ask`, `part2_must_ask` | A correct algorithm asks every (v, i) with v reachable within 2 presses (part 1), or reachable at all (part 2). |
| `part1_queries` | On the input's table it asks at least 9 · 19 = **171** questions. |
| `part2_queries` | On the input's table it asks at least 9 · 8837 = **79,533** questions. |
| `part2_floor_m2` | If each answer comes from one lane of a SIMD instruction (8 lanes, at most 4 per cycle): at least **2,486 cycles**. |
| `part2_floor_x86` | With 32 lanes and ports 0 and 5: at least **1,243 cycles**. |

Bookkeeping is free in this model: remembering what has been reached, and adding up. Our kernels spend most
of their time there.

### How the times improved

![Cycles for each part of the input, per version, on a log scale. On the M2: part 1 34,588 and 2,055 cycles for day05.c and the fast C (v3); part 2 9,429,695, 132,251 and 76,264 for day05.c, the fast C and the assembly, against floors of 55,723 (every assembly instruction counted) and 2,486 (any algorithm). On the Xeon: part 1 41,505 and 2,730; part 2 9,194,401, 154,976 and 54,972, against 1,243 for any algorithm.](images/speed.svg)

Each point is the cycles for one part of the input, on a log scale. Part 1 is the solid line with dots, and
part 2 is the dashed line with squares. The dashed horizontal lines are floors. Part 1 has no assembly
version: the fast C (v3) takes about 2,000 to 2,700 cycles.

### Measured (cycles, best of three)

| | M2 native (Apple clang) | M2 VM (gcc) | Xeon |
|---|---:|---:|---:|
| **Part 1** | | | |
| floor, any algorithm | 171 questions | | |
| C (`v3`, unswitched) | **2,055** | **2,159** | **2,730** |
| C (`v2`) | 3,913 | 3,644 | 4,669 |
| `day05.c` | 34,588 | 30,501 | 41,505 |
| **Part 2** | | | |
| floor, any algorithm | 2,486 | 2,486 | 1,243 |
| floor, every assembly instruction counted (445,778 at 8 per cycle) | 55,723 | | |
| **assembly** | **76,264** | **75,609** | **54,972** |
| C (`v2`) | 132,251 | 175,585 | 154,976 |
| `day05.c` | 9,429,695 | 7,936,883 | 9,194,401 |

**Part 1: branches (v2 -> v3).** valgrind's branch simulator (costkit `branchsim`, on an AVX2 build) put
`v2` at about 120 conditional and 150 indirect mispredicts per run, near the whole run at 15 to 20 cycles each:
the `switch` on the button kind sits inside the loop over numbers. `v3` loops button by button instead (loop
unswitching), so each inner loop has one kind. On the Xeon, compiling [A] once takes v2 from 2,518 to 1,924 TSC
ticks and unswitching from 1,924 to 1,474 (23%); natively v3 runs 11,739 instructions against 20,923. The
level's set does not depend on the order of the presses, so the answer is the same (checked against `day05.c`
on the input and 300 random button sets).

**How close.** Natively the assembly is 1.37× its counted-instruction floor, so the M2 is issuing nearly 6
instructions per cycle. To get faster it needs fewer instructions.

The kernels are 31× (M2) and 44× (Xeon) the any-algorithm floor. Most of that gap is bookkeeping, which the
floor does not count. One run, broken down by phase:

| Phase | M2 VM (cycles) | Xeon (cycles) |
|---|---:|---:|
| presses (about 10,000 blocks of 8 on the M2, 2,500 of 32 on the Xeon) | about 34,000 | about 21,000 |
| marks (32,457 byte stores) | about 17,000 | about 20,000 |
| the 12 passes over 10,048 flags, and the sum | the rest | the rest |

On the Xeon the presses are port-bound. With 512-bit operations only ports 0 and 5 take vector work:
`vpcompressw` needs 2 port-5 µops, and the `[a->b]` kernel needs about 28 µops per block.

## Checking on the Mac

`05/run_day05.command` builds the `Day05` library (with `Roofline.lean`) and prints the axioms. It checks that the buttons in
`Input.lean` print back as `input.txt`, then builds and runs the C code and compares both answers with the
Lean ones. The output goes to `05/results_mac.txt`.
