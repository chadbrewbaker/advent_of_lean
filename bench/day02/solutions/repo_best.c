/* Day 2, the repository's fastest: v3 (NEON, superoptimized) on AArch64; x7 (AVX-512 vpermb + blend) on
   x86-64 with AVX-512 VBMI and GFNI, else x1 (AVX2), else v1 (scalar one pass). One pass gives both parts.
   AI-assisted (Claude), human review required. */
// bench-step-part1: Turns the robot's letters into rainbow colors, 16 (NEON) or 64 (AVX-512) at a time, and adds up the steps it rolls.
// bench-step-part2: The same pass again (it gives both answers): with the letters reordered to go furthest, the distance is 6 per letter minus how far back the farthest color is.
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../02/perf/day02_fast.c"
#if defined(__aarch64__)
#define KERNEL solve_v3
#elif defined(__x86_64__) && defined(__AVX512BW__) && defined(__GFNI__) && defined(__AVX512VBMI__)
#define KERNEL solve_x7
#elif defined(__x86_64__) && defined(__AVX2__)
#define KERNEL solve_x1
#else
#define KERNEL solve_v1
#endif
static size_t bench_trim(const char *t, size_t n) { while (n && (t[n - 1] == '\n' || t[n - 1] == '\r' || t[n - 1] == ' ')) n--; return n; }
static bench_answer bench_p1(const char *t, size_t n) { unsigned long long a, b; KERNEL((const uint8_t *)t, bench_trim(t, n), &a, &b); return BENCH_ANS1(a); }
static bench_answer bench_p2(const char *t, size_t n) { unsigned long long a, b; KERNEL((const uint8_t *)t, bench_trim(t, n), &a, &b); return BENCH_ANS1(b); }
BENCH_SOLUTION(2, "repo_best", "advent_of_lean", "AArch64: v3 NEON; x86-64: x7 AVX-512 (x1 AVX2 without)", NULL, bench_p1, bench_p2);
