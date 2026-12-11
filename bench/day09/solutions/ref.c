/* Day 9, 09/day09.c's method: sweeps over the whole board until nothing changes; part 2 alternates them with
   walking every chain from its ends. AI-assisted (Claude), human review required. */
// bench-step-part1: Reads the board, then sweeps every tile with the two rules until nothing changes, and adds up the print time.
// bench-step-part2: As part 1, alternating the sweeps with walking every chain of connections to close no loop too early.
#include "../../bench.h"
#define DAY09_NO_MAIN
#include "../../../09/perf/day09_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p1_ref()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p2_ref()); }
BENCH_SOLUTION(9, "ref", "advent_of_lean", "09/day09.c: sweeps; part 2 also walks every chain", NULL, bench_p1, bench_p2);
