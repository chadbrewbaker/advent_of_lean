/* Day 11, the repository's fastest: part 1 v7 (a hand parser, two digits per step, fused with the run), part 2 v7 (the same parser; the backward
   set as a shared tree of earlier sets seen through maps v -> +-v + t: an unguarded line changes only the
   root's map, a guarded line cuts the tree twice at its threshold, walking one path down each time, and
   joins the two pieces; the count is kept in the nodes). AI-assisted (Claude), human review required. */
// bench-step-part1: Parses each line by its fixed shape, two digits per step, and runs it at once from 2026.
// bench-step-part2: Parses the program, then walks up from the leaf [2026, 2026]: unguarded lines compose the root's map, guarded lines cut the tree at the threshold twice and join the pieces.
#include "../../bench.h"
#define DAY11_NO_MAIN
#include "../../../11/perf/day11_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p1_v7()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; return BENCH_ANS1(p2_v7()); }
BENCH_SOLUTION(11, "repo_best", "advent_of_lean", "v7: hand parser, two digits a step; backward set as a shared tree of mapped pieces, cut along one path", NULL, bench_p1, bench_p2);
