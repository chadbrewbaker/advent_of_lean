/* Day 3, the repository's fastest: v8 (v7 with 48-byte line slots on AArch64). Part 1 alone from three 192-bit masks per tree (column, row and diagonal
   through it, no tables); part 2 alone by the v4 sweep (4 units a step, NEON on AArch64, 128-bit AVX-512 on
   x86-64) over three line families instead of five; rows read with the width known (64 characters per compare
   on AVX-512BW, 16 on NEON, the last block overlapping). On the M2 48-byte slots beat 40 (0.925x, santa tune
   job 4094); on the Xeon 40 is faster. Elsewhere the same kernels in C. AI-assisted (Claude), human review required. */
// bench-step-part1: Reads the rows as bit masks, then for each tree counts the steps a with trees down its column, along its row and down its diagonal (three shifted masks ANDed, a popcount).
// bench-step-part2: Reads the rows, builds eight shifted copies of the rows, columns and anti-diagonals, and sweeps each tree's squares four steps at a time with vector loads, ANDs and popcounts.
#include "../../bench.h"
#define BENCH_NO_MAIN
#if defined(__aarch64__)
#define SLOT 48
#endif
#include "../../../03/perf/day03_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { unsigned long long a, b; p1_v7((const uint8_t *)t, n, &a, &b); return BENCH_ANS1(a); }
static bench_answer bench_p2(const char *t, size_t n) { unsigned long long a, b; p2_v7((const uint8_t *)t, n, &a, &b); return BENCH_ANS1(b); }
BENCH_SOLUTION(3, "repo_best", "advent_of_lean", "v8: part 1 from masks per tree; part 2 the v4 sweep on three line families; SIMD row reading", NULL, bench_p1, bench_p2);
