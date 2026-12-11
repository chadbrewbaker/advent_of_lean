/* Day 9, the repository's fastest: v9, which is v7 (bit-parallel rows in alternating sweeps; part 2 pairs path
   ends, in bulk after part 1's propagation, then incrementally) with rows sized to the board: one 64-bit word
   up to 64 columns, two up to 128, else four. AI-assisted (Claude), human review required. */
// bench-step-part1: Measures the board's width and picks rows of one, two or four words; reads the board into bit masks per row (one table lookup per 32 characters), then updates the rows in alternating sweeps until no edge changes, and adds up the print time by popcounts.
// bench-step-part2: As part 1, then pairs the two ends of every path of connections, closes no loop too early, and sweeps again, pairing each new connection.
#include "../../bench.h"
#define DAY09_NO_MAIN
#include "../../../09/perf/day09_fast.c"
static void bench_init(void) { d9_init(); init3(); init3_n2(); init3_n1(); }
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p1_v9()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p2_v9()); }
BENCH_SOLUTION(9, "repo_best", "advent_of_lean", "v9: v7 with rows sized to the board (1, 2 or 4 words)", bench_init, bench_p1, bench_p2);
