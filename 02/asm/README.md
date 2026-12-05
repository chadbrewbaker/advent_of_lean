# Day 2 from math to machine code, with no C

AI-assisted (Claude), human review required.

Both parts of Day 2 are computed by hand-written assembly, one file per instruction set, and Lean
calls the assembly directly. Every link between the puzzle statement and the bytes that run is either
proved or tested, and this page says which.

| File | What it is |
|---|---|
| `day02_x86_64.S` | x86-64 kernels (AVX-512 BW/VBMI, GFNI, BMI2): the x7 design, written as assembly |
| `day02_aarch64.S` | AArch64 kernels (NEON): the v3 design (`pmul` by 25), written as assembly |
| `build.sh` | assembles the file for this machine into `build/day02.o` (for Lean) and `build/day02.so` (for the tests) |
| `../Day02/AsmModel.lean` | the per-letter formulas the kernels compute, proved equal to the specification |
| `../Day02Main.lean` | the `day02` executable: reads the input, calls the assembly, checks it against the proved closed forms |
| `check/blockeq.py` | Z3 proofs that each loop body computes exactly one step of those formulas |
| `check/memsafe.sh` | memory-safety certificates via asmsafe, checked by Lean |
| `certs/AsmSafe/` | the verified checker (`Safety.lean`, 199 lines) and the certificates it checks |
| `check/difftest.py`, `check/model.py` | the kernels against a step-by-step model of the puzzle, through Python's ctypes |

The `.S` files go through the C preprocessor only to spell symbol names (`_` on macOS) and ELF sizes.
There is no C code anywhere in the chain.

## Run it

    sh 02/asm/build.sh
    lake build day02
    lake exe day02 02/input.txt          # part 1: 3690, part 2: 6115, checked against the closed forms
    lake exe day02 --selftest 3000       # random programs, assembly vs the proved closed forms
    python3 02/asm/check/difftest.py     # assembly vs a step-by-step model of the puzzle
    python3 02/asm/check/blockeq.py      # block proofs (needs z3-solver)
    lake build AsmSafe                   # check the memory-safety certificates
    sh 02/asm/check/memsafe.sh           # regenerate them (needs asmsafe, z3-solver, scipy; ~30 min)
    shasum -a 256 02/asm/*.S; head -1 02/asm/certs/AsmSafe/Day02*.lean   # is each certificate current?

## The chain, link by link

| Link | Status | Where |
|---|---|---|
| The puzzle statement as a specification | **proved** to determine the answer | `Day02/Spec.lean`, `Day02/Part2.lean` |
| Closed forms: part 1 = 6·wraps + last color, part 2 = 6n − maxKey | **proved** | `answer_closed`, `answer2_closed` |
| Any rotation of the color numbering (a *frame*) gives part 1 as 6·laps + last − fr(red) | **proved** | `Asm.answer_frame`, `answer_x86` (frame 5), `answer_arm` (frame 4) |
| Part 2 = 6n − 5 with an orange, else 6n − 6 + least frame-5 number | **proved** | `Asm.answer2_orange`, `Asm.answer2_minFr` |
| x86: the GF(2) matrix gives frame 5; one 64-letter block counts exactly its wrap-arounds and carries the last letter; the masked tail counts only real letters | **proved** for all inputs (Z3), constants read from the object file | `check/blockeq.py` X1–X4 |
| AArch64: `pmul` by 25 orders the letters as frame 4; one 16-letter block counts exactly its wrap-arounds; the overlapping tail counts only fresh letters; byte counters can't wrap | **proved** for all inputs (Z3), constants read from the object file | `check/blockeq.py` A1–A4 |
| The loops string the blocks together correctly (block order, counter sums, tail selection) | **tested** | `difftest.py` (4,000 programs on each machine, lengths 0 to 65,537, every block and counter boundary), `day02 --selftest` |
| Every load and store stays inside p[0..n), the stack or the constant tables | **proved**, certificate checked by the Lean kernel (standard axioms only) | `certs/AsmSafe/Day02X86.lean`, `Day02Arm.lean` |
| Lean's ByteArray layout (size at +8, data at +24) for the two-instruction entry points | **trusted** (Lean 4.30 `lean.h`) | top of each `.S` |
| The instruction semantics used by blockeq.py and by asmsafe's lifters | **trusted**, transcribed from the vendors' pseudocode and exercised by the differential tests | |

What is not proved yet is the loop-level functional statement: "the whole of `d2_part1` returns
`Day02.answer`". The pieces are there: the block lemmas are the loop bodies, and the loop invariant
is "the counters add up to `Asm.laps` of the letters done, and the carried byte is the last letter's
frame number". Stating that invariant at asmsafe's cut points, over the same lifted program, is the
next step.

## Measured

| | x86 (cloud Xeon, model 207) |
|---|---|
| `lake exe day02 --bench 02/input.txt` | about 27 ns per call of both kernels, Lean's loop and call included |

The C version of the same x86 kernel (x7, `02/perf/day02_fast.c`) measured 17.3 ns for both parts,
with part 2 by formula and no call overhead.

## Status by machine

| | x86-64 Linux | AArch64 Linux (VM on the M2 Ultra) | macOS (M2 Ultra) |
|---|---|---|---|
| assembles, difftest 0 mismatches | yes | yes | not yet run |
| `lake exe day02` (Lean driver) | yes | not yet: the VM had no room for Lean | not yet run |
| memory-safety certificate (Lean-checked) | yes: 15/15 and 12/12 accesses | yes: 21/21 and 12/12 accesses | same instructions; Mach-O spelling not certified separately |
