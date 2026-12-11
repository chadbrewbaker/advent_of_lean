/* Day 6, the repository's fastest: v3 (SIMD parse, walks in the grid). AI-assisted (Claude), human review required. */
// bench-step-init: Builds the table that decodes digits in the vector parser.
// bench-step-part1: Reads the wiring list with vector instructions, walks around the edge of the grid, then steps down the diagonal to the middle light.
// bench-step-part2: Reads the wiring again, walks the edge, finds each anchor's cell, and turns and flips the grid onto the three given points to place light 2026.
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../06/perf/day06_fast.c"
static void bench_init(void) { init_tab(); }
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p1_v3()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; unsigned long long a = p2_v3(); return BENCH_ANS2(a / 100000, a % 100000); }
BENCH_SOLUTION(6, "repo_best", "advent_of_lean", "v3: SIMD parse, walks", bench_init, bench_p1, bench_p2);
