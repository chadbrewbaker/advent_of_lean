# Probes and timing harnesses (runs 8–11)

AI-assisted (Claude), human review required.

These are the small programs used to find out where the time goes. They were run in the Linux VM on
the M2 Ultra (no hardware counters there, so they report nanoseconds; the VM clock is about 3.15 GHz).
The solver versions themselves are in `../day01_perf.c` (v0–v9) and `../day01_tricks.c` (v10–v59).

Build from this folder, for example:

```
gcc -O3 -march=armv8.4-a+dotprod -I.. -Wno-unused-function ab.c -o ab && ./ab ../../input.txt
```

On the Mac, use `cc -O3 -mcpu=apple-m2 -I..` instead. `exp3.c` needs `-DSEL=select_net3` (or another
selection function).

| File | What it measures |
|---|---|
| `ab.c` | Interleaved A/B timing of chosen versions: 41 batches × 4,000 calls, min / p25 / median. Edit the `F[]` and `nm[]` lists. |
| `ab2.c` | Phase split of v55: count + refill, + summaries, + stage 1, whole, and summaries alone. |
| `ab3.c` | The counting loops on their own: v43's table against v50's biased and v51's paired tables. |
| `ab4.c` | Cost of extra stores after a call (v55 plus 1 KB or 2 KB of unrelated stores). |
| `ab5.c` | Blocks of 32 IDs against blocks of 16 (v57 against v59): summaries, stage 1, whole. |
| `exp.c` | Count + zero, count + summaries, and full v43 (`measure()` harness). |
| `exp2.c` | Counting speed on synthetic inputs: no repeats, uniform, period 50, period 8. |
| `exp3.c` | Latency of a selection function in a dependent chain. |
| `drain.c` | Whether independent work after counting is free (it is: the summaries wait for the stores). |
| `ph.c`, `ph2.c` | Phase splits of v50 and v55. |
| `lat.c` | Latencies of single instructions: `umax`, `ext`, `umaxv`, `dup`, SIMD-to-GPR moves, `mul`. |
| `tp.c` | Throughput of SIMD-to-GPR moves, byte loads, and byte read-modify-writes. |
| `ldtp.c` | Load and store port throughput: `ldr q`, `ldp q`, `ld1`, `strb`, and mixes. |
| `bank.c` | Store commit rate by address pattern; pairs in the same 16-byte chunk commit faster. |
| `clk.c` | Clock estimate from a dependent add chain, and fixed-address store and RMW rates. |
| `dcz.c` | `DC ZVA` block size and cost (trapped in the VM). |
| `sm.c`, `sm2.c`, `sm3.c`, `sm4.c` | Wrappers to inspect the generated assembly (`-S`) for spills and branches. |

The counting-loop variants (memory extraction, 16/32-bit counters, stores only, copy-increment,
counting down) come from `../gen/gen_count.py`; `../build/expc.c` with `../build/cnt_variants.h` is
the last probe set it generated.
