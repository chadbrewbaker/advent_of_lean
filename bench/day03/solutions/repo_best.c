/* Day 3, the repository's fastest: the v4 sweep (4 units a step), NEON on AArch64, 128-bit AVX-512 on
   x86-64; else the v3 sweep in C. One pass gives both parts. AI-assisted (Claude), human review required. */
// bench-step-part1: Sweeps the tree map once, row by row, counting squares with a tree on all four corners (upright for part 1; tilted ones too for part 2).
// bench-step-part2: The same sweep again (it gives both counts), this time reporting squares at any angle.
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../03/perf/day03_fast.c"
#if defined(__aarch64__)
#define KERNEL solve_sweep4_neon
#elif defined(HAVE_AVX512)
#define KERNEL solve_sweep4_x86
#else
#define KERNEL solve_sweep3
#endif
static bench_answer bench_p1(const char *t, size_t n) { unsigned long long a, b; KERNEL((const uint8_t *)t, n, &a, &b); return BENCH_ANS1(a); }
static bench_answer bench_p2(const char *t, size_t n) { unsigned long long a, b; KERNEL((const uint8_t *)t, n, &a, &b); return BENCH_ANS1(b); }
BENCH_SOLUTION(3, "repo_best", "advent_of_lean", "v4 sweep (NEON / AVX-512), else v3 in C", NULL, bench_p1, bench_p2);
