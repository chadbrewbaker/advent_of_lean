/* Day 6, 06/day06.c (p1_ref, p2_ref in 06/perf/day06_fast.c). AI-assisted (Claude), human review required. */
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../06/perf/day06_fast.c"
static void bench_init(void) { init_tab(); }
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p1_ref()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; unsigned long long a = p2_ref(); return BENCH_ANS2(a / 100000, a % 100000); }
BENCH_SOLUTION(6, "ref", "advent_of_lean", "06/day06.c", bench_init, bench_p1, bench_p2);
