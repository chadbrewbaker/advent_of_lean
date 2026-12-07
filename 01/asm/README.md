# Day 1 as one assembly program

AI-assisted (Claude), human review required.

The whole Day 1 executable is written in assembly: it opens and reads the input, parses it, counts,
picks both answers with the determinacy check, prints them and exits, all through raw system calls.
There is no C, no libc and no Lean runtime in it. It is built with `as` and `ld` only.

| File | What it is |
|---|---|
| `day01_x86_64_linux.s` | x86-64 Linux (System V system calls) |
| `day01_aarch64_linux.s` | AArch64 Linux (`svc #0`) |
| `build.sh` | assembles and links the file for this machine into `build/day01` |
| `check/difftest.py` | the program against a Python model of the puzzle on random inputs |
| `check/memsafe.sh` | regenerates the memory-safety certificates (asmsafe), then has Lean check them |
| `certs/AsmSafe01/` | the certificates for both ISAs, checked by `lake build AsmSafe01` |

## Run it

    sh 01/asm/build.sh
    01/asm/build/day01 01/input.txt         # part 1: 51261734, part 2: 317759715
    python3 01/asm/check/difftest.py
    lake build AsmSafe01                    # check the memory-safety certificates

## What it does

    part 1: <the product of the three most common IDs>
    part 2: <the product of the three least common IDs, among those that occur>

A part whose answer is not unique (a tie at third place) prints `not determined (a tie at third
place)`. That is the condition `Day01.StrictTop3` / `Day01.StrictBot3` proves is exactly the
condition for a unique answer. Exit status: 0 on success, 1 if the file can't be read, 2 for an ID of
1000 or more or an input over 1 MiB.

The input is read the way `Day01.fastHist` reads it: digits accumulate, and any other byte ends a
number. So fixed-width records, plain numbers, commas or Windows line ends all work.

## How it is put together

| Part | Lines | Does |
|---|---|---|
| `_start` | about 90 | `openat`, a `read` loop into a 1 MiB buffer, `close`, the two kernels, formatting, one `write`, `exit_group` |
| `d1_count(p, n, counts)` | about 30 | one pass over the bytes: digits accumulate, a non-digit bumps `counts[id]`; rejects an ID of 1000 or more before it is used as an index |
| `d1_select(counts, keys)` | about 60 | one pass over the 1000 counters keeping the four largest and four smallest nonzero keys `count << 32 \| id`, each counter through a branch-free chain of compare-exchanges (`cmov` / `csel`) |
| `d1_answers(keys, out)` | about 25 | the two products and the two determinacy bits: third largest count above the fourth, third smallest below the fourth |

In the book's web pages, the listings mark every line that reads or writes memory and every system
call. This program has five system calls (`openat`, `read`, `close`, `write`, `exit_group`), all in `_start`.

## What is checked

| Claim | Status |
|---|---|
| The output matches the puzzle | **tested**: 600 random inputs plus edge cases (empty, ties, leading zeros, separators, an ID of 1000, a missing file) against a Python model, on both machines; and the Lean-proved answers on `input.txt` |
| `d1_count`, `d1_select` and `d1_answers` only touch their buffers and the stack | **proved** by asmsafe on both ISAs (x86: 9, 23 and 13 accesses; AArch64: 8, 6 and 12), certificates checked by the Lean kernel with the standard axioms only |
| `_start` | not proved: system calls are outside asmsafe's model |

## Measured

| Machine | Whole process, `01/input.txt` |
|---|---|
| AArch64 Linux VM on the M2 Ultra (binary and input in `/tmp`) | about 131 µs (`/bin/true`: 213 µs) |
| x86-64 cloud VM | about 190 µs (`/bin/true`: about 1 ms) |

The process starts faster than `/bin/true` because there is no dynamic loader and no libc to
initialize. The kernels themselves are the simple scalar versions: the 1,512-cycle NEON counting
loop of `01/perf` (v55) is not in this program yet.

## Written for the prover

Three choices in the kernels are there so the proofs go through, and each is noted in the source:

* **The selection is branch-free.** With branches, every insertion is a separate path, and the loop
  has hundreds of paths per trip. With `cmov` / `csel` it has one.
* **The products are a separate function.** The lifter checks multiplications for overflow, which
  made the keys "relevant" and split every `csel` into cases (1,792 path-accesses on AArch64,
  against 6 now).
* **Loops end with `<= 999`, not `< 1000`.** The lifter keeps the bound `i <= 999` through
  `add` and `cmp #999` / `jbe` (`b.ls`), but loses it through `inc` and `cmp #1000` / `jb` (`b.lo`).
  That is a gap in the tool, not in the program: both forms compute the same thing.

## Not yet

* **macOS.** Apple doesn't support static executables or direct system calls; a macOS build has to
  link `libSystem` and call `open`/`read`/`write` through it. The kernels would be unchanged.
* **The fast kernels.** Swapping in v55's counting loop (hand-written assembly already) and its
  selection network is the next step.
