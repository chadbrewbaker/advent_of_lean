/* Day 10, the repository's fastest: part 1 v2 (one BFS wave from the shelters over a padded copy of each
   region), part 2 v14 (A* whose estimate is the largest of each robot's distance, exact pair databases for the
   four farthest robots when their mazes are small (built on 64-bit boards), and lazy shortest-common-
   supersequence bounds for pairs of tree mazes otherwise, the bound table's previous cell kept in a register
   and its start-path block computed 64 columns at a time (bit-vector LCS, unpacked a byte at a time, 8 cells per two 64-bit adds); states queued with their tiles; one fused
   maze builder;
   a dense stamped table when the joint space is small).
   AI-assisted (Claude), human review required. */
// bench-step-part1: Splits the regions, pads each with walls, runs one BFS wave out of the shelters and adds up the robots' distances.
// bench-step-part2: For each region, builds each robot's maze table, the pair bounds (exact tables for small mazes, lazy LCS tables for tree mazes), then A* over the joint positions.
#include "../../bench.h"
#define DAY10_NO_MAIN
#include "../../../10/perf/day10_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p1_v2()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p2_v14()); }
BENCH_SOLUTION(10, "repo_best", "advent_of_lean", "v14: pair databases on bit boards, bit-vector LCS bounds (unpacked a byte at a time), dense A*", NULL, bench_p1, bench_p2);
