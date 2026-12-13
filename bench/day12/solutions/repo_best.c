/* Day 12, the repository's fastest: v11 (only the rooms the workshop uses; each room's block compiled once
   into a straight-line program over lengths: dead doors dropped, two-way chains folded into one edge, the
   inner doors eliminated fewest-neighbours first; per level, each room is its edge sums, that program and a
   4 x 4 closure). Part 2 asks nothing of the input. AI-assisted (Claude), human review required. */
// bench-step-part1: Parses the schematic, finds the rooms each level needs, measures the mundane rooms, compiles each block into a min-plus program once, then runs it per level.
// bench-step-part2: Returns 23, the stars before the last one: part 2 reads nothing.
#include "../../bench.h"
#define DAY12_NO_MAIN
#include "../../../12/perf/day12_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(solve_v11()); }
static bench_answer bench_p2(const char *t, size_t n) { (void)t; (void)n; return BENCH_ANS1(23); }
BENCH_SOLUTION(12, "repo_best", "advent_of_lean", "v11: min-plus elimination programs per room, compiled once, run per level", NULL, bench_p1, bench_p2);
