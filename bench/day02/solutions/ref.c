/* Day 2, the plain C version (02/day02.c, v0 in 02/perf/day02_fast.c). AI-assisted (Claude), human review required. */
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../02/perf/day02_fast.c"
static size_t bench_trim(const char *t, size_t n) { while (n && (t[n - 1] == '\n' || t[n - 1] == '\r' || t[n - 1] == ' ')) n--; return n; }
static bench_answer bench_p1(const char *t, size_t n) { unsigned long long a, b; solve_v0((const uint8_t *)t, bench_trim(t, n), &a, &b); return BENCH_ANS1(a); }
static bench_answer bench_p2(const char *t, size_t n) { unsigned long long a, b; solve_v0((const uint8_t *)t, bench_trim(t, n), &a, &b); return BENCH_ANS1(b); }
BENCH_SOLUTION(2, "ref", "advent_of_lean", "02/day02.c (v0)", NULL, bench_p1, bench_p2);
