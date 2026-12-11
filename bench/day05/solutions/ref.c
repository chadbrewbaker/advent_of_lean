/* Day 5, 05/day05.c (p1_ref, p2_ref), including reading the buttons. AI-assisted (Claude), human review required. */
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../05/perf/day05_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { (void)n; button b[64]; int nb = parse(t, b, 64); return BENCH_ANS1(p1_ref(b, nb)); }
static bench_answer bench_p2(const char *t, size_t n) { (void)n; button b[64]; int nb = parse(t, b, 64); return BENCH_ANS1(p2_ref(b, nb)); }
BENCH_SOLUTION(5, "ref", "advent_of_lean", "05/day05.c", NULL, bench_p1, bench_p2);
