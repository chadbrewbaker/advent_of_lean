/* Day 12, 12/day12.c's method (solve_ref in 12/perf/day12_fast.c): line-by-line parsing, then for every room
   at every level four searches (one per door) by Dijkstra with a linear scan for the nearest node. Part 2
   asks nothing of the input (the last star needs the other 23). AI-assisted (Claude), human review required. */
// bench-step-part1: Parses the schematic line by line, then for every room and level runs four O(V^2) Dijkstras over the children's doors.
// bench-step-part2: Returns 23, the stars before the last one: part 2 reads nothing.
#include "../../bench.h"
#define DAY12_NO_MAIN
#include "../../../12/perf/day12_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(solve_ref()); }
static bench_answer bench_p2(const char *t, size_t n) { (void)t; (void)n; return BENCH_ANS1(23); }
BENCH_SOLUTION(12, "ref", "advent_of_lean", "12/day12.c: four O(V^2) Dijkstras per room per level", NULL, bench_p1, bench_p2);
