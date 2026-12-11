/* Day 7, 07/day07.c: a fixed point (part 1), exact Gauss-Jordan (part 2). AI-assisted (Claude), human review required. */
#include "../../bench.h"
#define DAY07_NO_MAIN
#include "../../../07/perf/day07_fast.c"
static bench_answer bench_unpack(unsigned long long a)
{
    return BENCH_ANS2((long long)(a / 100000000ULL) - 50000000LL, (long long)(a % 100000000ULL) - 50000000LL);
}
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return bench_unpack(p1_ref()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; return bench_unpack(p2_ref()); }
BENCH_SOLUTION(7, "ref", "advent_of_lean", "07/day07.c", NULL, bench_p1, bench_p2);
