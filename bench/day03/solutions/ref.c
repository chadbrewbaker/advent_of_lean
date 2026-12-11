/* Day 3, the plain loops of 03/day03.c (solve_ref in 03/perf/day03_fast.c). AI-assisted (Claude), human review required. */
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../03/perf/day03_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { unsigned long long a, b; solve_ref((const uint8_t *)t, n, &a, &b); return BENCH_ANS1(a); }
static bench_answer bench_p2(const char *t, size_t n) { unsigned long long a, b; solve_ref((const uint8_t *)t, n, &a, &b); return BENCH_ANS1(b); }
BENCH_SOLUTION(3, "ref", "advent_of_lean", "03/day03.c loops", NULL, bench_p1, bench_p2);
