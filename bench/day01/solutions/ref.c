/* Day 1, the plain C baseline (01/bench/ref.c): one pass of counting, then the top and bottom three.
   AI-assisted (Claude), human review required. */
#include "../../bench.h"
#define main day01_ref_main
#include "../../../01/bench/ref.c"
#undef main
static bench_answer bench_p1(const char *t, size_t n) { return BENCH_ANS1(solve((const unsigned char *)t, n, 0)); }
static bench_answer bench_p2(const char *t, size_t n) { return BENCH_ANS1(solve((const unsigned char *)t, n, 1)); }
BENCH_SOLUTION(1, "ref", "advent_of_lean", "01/bench/ref.c: count, then pick", NULL, bench_p1, bench_p2);
