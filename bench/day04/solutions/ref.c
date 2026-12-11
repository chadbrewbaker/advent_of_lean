/* Day 4, the plain C of 04/day04.c (p1_ref, p2_ref in 04/perf/day04_fast.c). AI-assisted (Claude), human review required. */
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../04/perf/day04_fast.c"
static void bench_init(void) { init_tables(); init_v2(); }
static bench_answer bench_p1(const char *t, size_t n) { return BENCH_ANS1(p1_ref((const uint8_t *)t, n)); }
static bench_answer bench_p2(const char *t, size_t n) { return BENCH_ANS1(p2_ref((const uint8_t *)t, n)); }
BENCH_SOLUTION(4, "ref", "advent_of_lean", "04/day04.c", bench_init, bench_p1, bench_p2);
