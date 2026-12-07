# Day 1 (Dusty Shed): the Lean model, parts 1 and 2

<!-- advent-riddle:start -->
## The riddle: Door 1 · The Dusty Shed

*From* The Advent Train, *the picture-book companion to* Roof to Proof. Text and illustrations © 2026 Chad Brewbaker, personal use only. Answers and analysis are further down.

![In a dusty shed full of cobwebs, elves load numbered crates onto an old steam train. One elf reads a long list of numbers from a scroll, and another points at the tallest stack of crates.](images/day01-story1.svg)

The wind stole the hat of an elf they call Pru. \
"The planes are all grounded! The parts are past due! \
No parts and no presents!" She grabbed you, and then \
she dragged you through snowdrifts again and again,

past a sign reading KEEP OUT (EXCEPT IN A PINCH) \
to a door that would only creak open an inch. \
Inside: dust to your knees and a cobwebby gloom, \
and a TRAIN, big and sleeping, that filled the whole room.

"We'll ride the old rails to get all that we need! \
But first we must load it, and load it with speed." \
The crates were all stamped with a number, it's true, \
but the list of what each of the numbers meant? *Phew.*

That list had been nibbled, then nibbled some more, \
by a mouse who'd moved in in the year '84. \
"We need gizmos! Contraptions! Apparatuses too! \
We had *heaps* of all three," says an elf. "Yes, it's true!"

So if heaps is the clue, then the answer is plain: \
find the numbers stamped *most* on the crates for the train.

> #### The riddle
>
> Twenty-one crates in a long dusty line, \
> stamped with numbers: please count them, and count them just fine:
>
> **5 9 4 8 8 8 2 5 4 9 4 5 3 5 3 3 3 3 8 3 5**
>
> The three that turn up the most often of all: \
> multiply them to open the door in the wall.

---

### The second door: thingamajigs

![An elf in a big coat trudges far across the shed, past tall stacks of crates, toward three lonely little crates at the very back labeled with question marks. A tiny mouse watches from a crate.](images/day01-story2.svg)

The gizmos are loaded! Hooray! *Chuff-a-chuff!* \
But the head elf just frowns: "That is not quite enough. \
We still need some thingamajigs, and some bobs, \
and some screws, for the screwiest screw-turning jobs."

Now Grandpa Elf grumbled, for years, so they say, \
"Those screws are so rare! I must walk all the day \
past heaps upon heaps to the back of the shed \
for one lonely crate!" (and then went back to bed).

So flip it around: hunt the rare, not the many. \
(But a number that's *never* stamped doesn't count any.)

> #### The riddle
>
> The same twenty-one crates, the same dusty line: \
> which three numbers turn up the *least* often? Then shine \
> your torch on all three, multiply them, and you \
> have the key to the caboose. (Grandpa thanks you too.)

---
<!-- advent-riddle:end -->

AI-assisted (Claude), human review required.

**Part 1: 51261734** (514 × 551 × 181), `Day01.input_answer`.
**Part 2: 317759715** (585 × 889 × 611), `Day01.input_answer2`.

Both are checked by the Lean kernel; the
proofs never use `native_decide` or `sorry`, and `#print axioms` lists only `propext`, `Classical.choice`
and `Quot.sound`.

Part 1 asks for the product of the three IDs that occur most often, and part 2 for the three that occur
least often (among the IDs in the list). Neither says how to break ties, so the model makes explicit when
the answer is determined.

Build from the repository root with `lake build`; core Lean 4.30, no Mathlib. To run the executable:
`.lake/build/bin/day01 01/input.txt`. To build, check and time everything on the Mac:
`01/run_day01.command`. The C performance work (17× fewer cycles than a straightforward C version) is in
the last section, [Performance in C](#performance-in-c-from-the-straightforward-version-v0-to-v55-01perf).

Everything for Day 1 is in this directory (paths below are relative to `01/`; `lakefile.toml` at the
repository root points the `Day01` library and the `day01` executable here with `srcDir = "01"`):

| Path | What it is |
|---|---|
| `problem1.txt`, `problem2.txt`, `input.txt` | puzzle statements and input |
| `Day01.lean`, `Day01/*.lean` | the Lean library: model, proofs, verified fast solver |
| `Main.lean` | the `day01` executable |
| `bench/ref.c` | unverified C baseline used by `run_day01.command` |
| `run_day01.command` | build, check axioms and time on the Mac (run from Finder or a terminal) |
| `perf/` | C performance work: `day01_perf.c` (v0–v9), `day01_tricks.c` (v10–v59), `day01_fast.c`, `run_perf.command`, `run_tricks.command`, `gen/` (count-loop generator), `probes/` (machine microbenchmarks), `tools/` |

## 1. Counting facts (`Day01/Spec.lean`)

| theorem | statement |
|---|---|
| `IsTop3`, `StrictTop3` | a, b, c are distinct IDs of the list, and no other ID occurs more often (`IsTop3`) or as often (`StrictTop3`) than any of them |
| `StrictTop3.unique` | under the strict condition, every qualifying triple is the same set of IDs |
| `StrictTop3.prod_eq` | so the product is determined |
| `IsTop3.swap_of_not_strict` | without the strict gap, a different qualifying triple exists: the gap is exactly the condition for a unique answer |
| `sum_count_range` | the counts of all IDs below M add up to n |
| `pigeonhole` | at most n / k IDs occur k or more times |
| `example_strict`, `example_answer` | the worked example: 57, 43, 76; product 186276 |

## 2. Correct algorithms (`Day01/Algo.lean`, `Day01/Input.lean`)

| theorem | statement |
|---|---|
| `top3_correct` | take the maximum three times (each time among the rest): this returns a qualifying triple whenever the candidates cover the list and the key is the true count |
| `solveDistinct_correct` | candidates = the distinct IDs, key = `List.count` (O(n·d)) |
| `hist_getD`, `solveHist_correct` | counting array of size M built in one pass: it holds the true counts, and the algorithm is correct (O(n + M)) |
| `solveHist_answer`, `solveDistinct_answer` | whenever the puzzle has an answer, both algorithms return it |
| `input_strict` | your input: 514 (7 times), 551 and 181 (6 each); every other ID at most 5 times (kernel-checked in ten chunks) |
| `input_answer`, `input_solveHist` | the answer is 51261734, and the counting-array algorithm returns it |

## 3. Optimality (`Day01/Lower.lean`)

The model is an adaptive algorithm that reads entries one at a time (`DT`, a decision tree).

| theorem | statement |
|---|---|
| `lower_bound` | for n ≥ 7 and IDs below any M ≥ 8, every correct algorithm reads **all n entries** on some input |
| `readAll_correct`, `readAll_reads` | reading each entry exactly once and then counting is correct, so n reads is the exact worst-case optimum, and the counting-array algorithm attains it |

The proof is an adversary. It answers the algorithm's k-th new question with the k-th value of
1 × (t+1), 2 × (t+1), 3 × t, 4 × t, then up to three single values (t = ⌊(n−3)/4⌋).
If the algorithm stops with an entry unread, filling that entry with 3 or with 4 gives two valid inputs
that agree with everything it saw, with answers 6 and 8, so it is wrong on one of them. All values are
below 8, so the bound holds for this puzzle (n = 1970, IDs below 1000).

Not formalized: in models where only comparisons between IDs are allowed, sorting-style algorithms need
about n log n steps. A full Lean proof of that would be a project of its own.

## 4. The implementation that runs (`Day01/Fast.lean`, `Main.lean`)

| theorem | statement |
|---|---|
| `fastHist_eq` | one pass over the raw bytes (digits accumulate; any other byte ends a number and bumps its counter in place) gives the same counts as parsing first and then counting |
| `histLoopFast_eq` | the compiled loop (state in scalar arguments, no allocation per byte) equals that pass |
| `scan_correct` | one pass over the M counters keeping the best three returns a qualifying triple |
| `fastSolve_answer` | **the function the executable runs returns the answer whenever the input has one** |

The executable also checks at run time that the file parses to exactly the kernel-checked list
`Day01.input`, and that the answer is determined.

What is proved and what is measured: Lean proves that the fast code computes the specified answer, and
that it touches each byte once and each counter once (O(bytes + M)), matching the n-read lower bound.
Lean cannot prove that this code is the fastest possible on an M2; that part is measurement
(`01/run_day01.command`), which compares it with an unverified C baseline (`bench/ref.c`).

Measured on the Apple M2 Ultra (macOS 26.5, Lean 4.30.0; all proofs rebuilt and re-checked in 57 s):

| per run (in-process) | time |
|---|---|
| verified `fastSolve` (Lean) | 17.9 µs |
| parse + counting-array spec | 68.9 µs |
| parse + distinct-values spec | 13.9 ms |
| C baseline (unverified) | 6.0 µs |

| whole process, startup included (mean of 100) | time |
|---|---|
| verified Lean executable | 4.0 ms |
| C baseline | 2.4 ms |

The answer is computed in microseconds, and process startup dominates the total (the Lean runtime adds
about 1.6 ms over C). The remaining 3× gap in the hot loop comes from Lean's checked `Nat` arithmetic and
its boxed counter array. Closing it would need machine-integer counters, with overflow side conditions in
the proofs.

## Part 2: the three least common IDs (`Day01/Part2*.lean`)

The same four layers, reusing part 1's machinery where possible.

| theorem | statement |
|---|---|
| `IsBot3`, `StrictBot3` | a, b, c are distinct IDs of the list, and every other ID **in the list** occurs at least as often (`IsBot3`) or strictly more often (`StrictBot3`); an ID that doesn't occur is not a container type |
| `StrictBot3.unique`, `.prod_eq`, `IsBot3.swap_of_not_strict` | the answer is determined exactly when the strict gap holds |
| `example2_answer` | the worked example: 45 · 78 · 55 = 193050 |
| `top3_spec` | what the generic selection guarantees, for any key |
| `bot3Distinct_correct`, `bot3Distinct_answer` | selection over the distinct IDs with key n − count |
| `scanRare_correct`, `fastSolve2_answer` | **the executable path** (part 1's verified byte loop, then one pass over the counters with key "absent ↦ 0, present ↦ B + 1 − count") returns the answer whenever there is one; `parse_length_le` supplies the bound B |
| `input_strict2`, `input_answer2` | your input: 585 and 889 occur once, 611 twice, every other ID in the list at least 3 times (kernel-checked in ten chunks); answer 317759715 |
| `adv_completion` | part 1's adversary, factored out: if an entry goes unread, then for any value z there is a consistent input whose counts are the sequence's plus one z |
| `lower_bound2` | for n ≥ 10 and IDs below any M ≥ 8, every correct algorithm reads all n entries on some input. The adversary hands out 1, 2, 3, 3, 4, 4, 5, 5, …; the last entry being 3 or 4 gives answers 8 and 6 |
| `readAll2_correct`, `readAll2_reads` | reading each entry once, then selecting, is correct with exactly n reads |

On the M2 Ultra (all proofs for both parts rebuilt and re-checked in 99 s): verified `fastSolve2`
18.7 µs per run (part 1: 17.8 µs), distinct-values spec 24.1 ms, C baseline 6.6 µs (part 1: 6.0 µs).
On Linux x86: `fastSolve2` ≈ 27 µs, C baseline ≈ 5.9 µs.
Telling Lean to specialize the scan to its key function (`@[specialize]`, no effect on the proofs)
took it from 37 µs to 27 µs.

## Performance in C: from the straightforward version (v0) to v55 (`01/perf`)

The fastest version, v55, solves both parts in **1,512 cycles (450 ns)** on one M2 Ultra performance
core. The straightforward C version, v0, takes **26,355 cycles (7.7 µs)**: v55 needs 17.4× fewer
cycles. It executes 11,161 instructions per run against 117,207, at 7.38 per cycle against 4.45, and
sits 19% above the 1,266-cycle floor that `Day01/Machine.lean` proves for its counting loop.

All numbers are from the Mac's hardware counters (Apple clang 21, `-O3 -mcpu=apple-m2`, minimum over 9
repeats of 20,000 runs, on `01/input.txt`). Rerun with `01/perf/run_tricks.command` (v7 on) and
`01/perf/run_perf.command` (v0–v9).

### The starting point

v0 (`solve_general` in `perf/day01_perf.c`) is what most people would write first:

- **Parsing:** one byte at a time, with `cur = cur * 10 + d` for each digit; any other byte ends the number.
- **Counting:** `cnt[id]++` in a `uint32_t cnt[1000]` table.
- **Selection:** one pass over all 1,000 counters, keeping the top three and bottom three with
  compare-and-shift insertion.

It accepts any whitespace-separated IDs below 1000, and it costs 15 instructions per input byte. The
first easy step, v1, assumes the fixed `ddd\n` format and loads each record with one 32-bit load
(21,148 cycles). The other 79% of the gain came from changing how IDs are parsed, how counts are stored
and how the answers are picked.

### Milestones

| Version | What changed | Instructions | Cycles | IPC |
|---|---|---:|---:|---:|
| v0 | straightforward C | 117,207 | 26,355 | 4.45 |
| v1 | fixed-width records, one load each | 106,232 | 21,148 | 5.02 |
| v2 | NEON `udot`: four record IDs per instruction | 62,042 | 15,638 | 3.97 |
| v6 | per-block maxima: skip blocks that cannot beat third place | 22,395 | 5,283 | 4.24 |
| v7 | IDs moved to integer registers with `umov` | 21,596 | 4,193 | 5.15 |
| v12 | merge and select in vector code | 18,330 | 3,033 | 6.04 |
| v21 | pipelined counting into one 16-bit table | 17,200 | 2,491 | 6.90 |
| v26 | raw dot product as the table index; counting loop in assembly | 13,742 | 2,211 | 6.21 |
| v29 | 16-bit (count, ID) keys, blocks of 32 IDs | 12,046 | 1,894 | 6.36 |
| v35 | byte counters with a sum check; only the 3 best blocks are rescanned | 11,738 | 1,747 | 6.72 |
| v41 | three-stage software-pipelined counting loop | 11,458 | 1,631 | 7.02 |
| v47 | vector sorting networks for the selection | 11,312 | 1,544 | 7.33 |
| v50 | counters start at 255 (cheaper summaries) | 11,309 | 1,535 | 7.37 |
| v55 | threshold shortcut; summaries in assembly | 11,161 | 1,512 | 7.38 |

v0–v7 are from `perf/results_perf.txt`, v12–v55 from `perf/build/results_tricks_run10_native.txt`.
Later variants (v57, v58) tie v55 at 1,515–1,517 cycles (`results_tricks_run11_native.txt`).

### The ideas that mattered

**Picking the answers.** The largest single drop (v5 → v6, 16,081 → 5,283 cycles) came from not
scanning every counter:

- **v13, v27–v29:** packing (count, ID) into one integer, so each comparison is one compare.
- **v35:** the three best IDs always lie in the three best blocks (`Cand.top3_in_top3_blocks`), so
  only 96 candidates are examined after one summary pass.
- **v47–v53:** vector sorting and merge networks, then a threshold rule that settles both answers with
  a few byte compares in the common case (`CandModel.pick_threshold`).

**Parsing.**

- **v2:** `udot` with weights 100, 10, 1, 0 turns four records into four numbers at once.
- **v25:** a valid record's raw dot product is 5328 + ID, and any input stays inside a 28 KB table, so
  the IDs need no subtraction or mask (`Pack16.raw_dot_bound`).
- **Validation:** every byte is checked with two vector instructions per 16 bytes and one test at the
  end.

**Counting.**

- **v7:** IDs move to integer registers with `umov`/`fmov` instead of a store and reload.
- **v17–v21, v41–v43:** the counter updates of one group overlap the parsing of the next. The final
  hand-scheduled loop has three to five stages and runs at 7.7 instructions per cycle.
- **v35, v50:** a 1 KB table of byte counters (overflow caught by a sum identity, `Cand.sum_mod_eq`),
  started at 255 so the summaries skip one instruction per 16 counters (`Cand.bias_check`).

**Code generation.** v49, v54 and v55 remove what the compiler added: data-dependent branches and
vector registers spilled to the stack.

### What did not work

| Version | Idea | Cycles | Built on |
|---|---|---:|---:|
| v8, v46 | atomic increments (`ldaddb`, `staddb`) | 7,941 / 6,108 | 4,193 / 1,629 |
| v44 | nibble-indexed sparse table | 5,182 | 1,623 |
| v24 | SWAR parsing, two records per 64-bit word | 3,335 | 2,491 |
| v31 | validation as a separate pass | 2,105 | 1,894 |
| v39 | counter updates before the next parse | 2,041 | 1,722 |
| v56a | two counter tables used in turn | 1,536 | 1,512 |
| v58 | table reset with `DC ZVA` (104 fewer instructions) | 1,515 | 1,517 |

Atomics are serialized on this core. The sparse table puts 100 hot counters on 10 cache sets of 10
lines, more than the cache's 8 ways. v59 (blocks of 16 IDs) is slower in the Linux VM and has not yet
been measured natively.

### Where it stands

About 250 cycles separate v55 from the 1,266-cycle floor:

- **Counting, about 70 cycles over.** One load and one store per record. The core sustains about 1.5
  such random byte updates per cycle and issues 7.7 of a possible 8 instructions per cycle; both limits
  land near 1,290 cycles.
- **After counting, about 180 cycles.** The summary pass, picking the three best blocks and the final
  pick form a chain, and the summary pass cannot start until the last counter stores have landed. v53
  through v58 all measure 1,514–1,517 cycles.

A floor that only counts the reads of the 7,880 input bytes is 132 cycles (`Day01/Lower.lean`); the
gap between the two is the cost of building a histogram one record at a time. For the whole process,
startup dominates: the `mmap` build runs 93–139 µs above an empty program that takes 3.1–3.4 ms.

### Correctness

Every version is checked on every run against the Lean-proved answers. It is also checked against v0 on
6,000 random inputs, 8 large ones (up to 65,535 records) and 68 with counts around the byte-counter
limits. All 51 versions pass. The algorithms behind the fast versions are proved in Lean as models:

- `Day01/Blocked.lean` models v29/v33.
- `Day01/CandModel.lean` models v35–v58: block summaries, candidate blocks, the threshold shortcut, and
  `network_eq_pick` for the merge networks.
- `Day01/Cand.lean` proves both overflow checks.

Stating `Blocked`'s theorem exposed a real bug (inputs with more than 4,096 copies of one ID). The
boundary test exposed a harness bug (v10 reading counts that v7 left in a shared table). The C code is
not generated from the models: the correspondence is by construction, backed by the tests.

## x86 in assembly (`perf/day01_x86.S`, `perf/day01_x86.c`, `Day01/MachineX86.lean`)

The core is the Linux container's Xeon: Sapphire Rapids, with AVX-512 and VNNI. `day01_avx512` is a hand-written
kernel for both parts.

    cc -O3 -march=native -o day01_x86 01/perf/day01_x86.c 01/perf/day01_x86.S && ./day01_x86 01/input.txt

**How it works:**
* **Parsing, 16 records per instruction.** One VPDPBUSD multiplies each record's four bytes by 100, 10, 1, 0.
  The accumulator starts at the counter region's address, so each result is directly the address of its byte
  counter. That is the M2's v22/v25 trick: for any input bytes the address stays inside a 28 KB region mapped
  below 4 GB, so a corrupt record cannot write outside it.
* **Counting in two passes per chunk of 1,024 records.**
  1. Compute and store the addresses, and do the format check (VPSUBB, VPMAXUB, one compare at the end).
  2. One `mov edx, [addresses]` and one `add byte [rdx], 1` per record.
* **Byte counters.** Their sum (VPSADBW) must equal the number of records, or a counter wrapped and the slow path
  runs.
* **Selection by levels.** The largest count, then the number of IDs at or above each level (VPCMPUB into mask
  registers) until three. The answer is the IDs above that level and the smallest IDs at it. Part 2 works the
  same way on count − 1, where absent IDs wrap to 255. Ties go to the smaller ID, as in v0.

**Checked per record** (AI-assisted, human review required):
* `Day01/AsmLanes.lean` (core Lean, `bv_decide`): the format check (`vpsubb` of "000\n", then at most 9, 9, 9, 0
  per byte) passes exactly on three digits and a newline (`format_iff`), and then the dot product with 100,
  10, 1, 0 is 5328 + the ID, with the ID below 1000 (`addr_eq`).
* `asm/check/lane_equiv_x86.py` (z3) reads the constants and the instructions of `.Lpass1` and `.Lcheck` out
  of `day01_x86.S` and proves the same for the running maximum over several records, so the text that runs is
  what the Lean lemma is about. A changed limit byte is caught.

**What was tried first, and why it was slower:**
* Reading the addresses back from a 64-byte store right away. Store forwarding failed at 133 cycles per 16
  records, 16,400 cycles in all.
* Moving the addresses to integer registers with VMOVQ/VPEXTRQ, as GCC does for the intrinsics version. Ports 0
  and 5 then set the pace, about 3,250 cycles. That version is kept under `EXTRACT_REGS`.

The two-pass loop reads its addresses from L1 instead. Each record then costs two loads and one store, and the
stores set the pace.

**Measured** (`perf/results_x86.txt`, three runs, best of 15 × 20,000 calls, clock from dependent adds):

| Version | ns | Cycles |
|---|---:|---:|
| v0, straightforward C | 6,760–7,080 | 20,400–22,100 |
| x86, C intrinsics (same algorithm) | 947–976 | 2,860–3,120 |
| **x86, assembly** | **713–733** | **2,210–2,340** |

The assembly kernel is about 9.5× faster than v0, and about 25% faster than the same algorithm written with
intrinsics. All three return the Lean-proved answers. On 6,121 random and boundary inputs, which include corrupt
bytes, cut records, counts of 254–513 and fewer than three IDs, both fast versions agree with v0.

**How close it is:**
* `MachineX86.lean` proves 985 cycles for any histogram of 1,970 records, and 1,055 for this kernel's 2,110 stores.
  These use the published two stores per cycle.
* Measured, the 1,970 counter stores alone, to the input's own addresses, take 1,840–1,940 cycles (0.93–0.98 per
  store). Byte stores to scattered addresses retire at about 1.1 per cycle on this core, not 2.
* So the kernel is about 1.2× the cost of its own counter stores. Going lower would need fewer stores than one per
  record, which no read-modify-write histogram allows.
* On this core x86 lands at about 1.5× the M2's 1,512 cycles. The M2 retires about 1.5 scattered byte updates per
  cycle.
