/* Day 10, 10/day10.c's method: BFS distances; part 2 by A* over joint states (estimate: the farthest robot's
   distance), packed per maze in a 2^24-slot hash table cleared for every region. AI-assisted (Claude), human
   review required. */
// bench-step-init: Allocates the 2^24-slot hash table.
// bench-step-part1: Splits the regions, copies each into a grid and adds up each robot's distance from a BFS out of the shelters.
// bench-step-part2: For each region, clears the hash table and runs A* over the robots' joint positions until all are on shelters.
#include "../../bench.h"
#define DAY10_NO_MAIN
#include "../../../10/perf/day10_fast.c"
static void bench_init(void) { rhkey = malloc(rhcap * sizeof *rhkey); rhval = malloc(rhcap * sizeof *rhval); }
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p1_ref()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p2_ref()); }
BENCH_SOLUTION(10, "ref", "advent_of_lean", "10/day10.c: BFS; A* with the farthest-robot estimate", bench_init, bench_p1, bench_p2);
