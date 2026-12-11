/* Day 11, 11/day11.c's method: strtoll parse; part 1 runs the program; part 2 runs it backwards on sorted
   interval lists, both pieces of every line qsorted and joined. AI-assisted (Claude), human review required. */
// bench-step-part1: Parses the program with strtoll and runs it from 2026.
// bench-step-part2: Parses the program, then from [2026, 2026] at the bottom walks up, splitting each interval at the guard, qsorting and joining, and adds up the lengths.
#include "../../bench.h"
#define DAY11_NO_MAIN
#include "../../../11/perf/day11_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p1_ref()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p2_ref()); }
BENCH_SOLUTION(11, "ref", "advent_of_lean", "11/day11.c: strtoll parse; backward pass on qsorted interval lists", NULL, bench_p1, bench_p2);
