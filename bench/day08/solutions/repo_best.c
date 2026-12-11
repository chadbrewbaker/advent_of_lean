/* Day 8, the repository's fastest: v7 for part 1, v8 for part 2 (the password walked back as segments; the
   levels above 2^14 in double precision, below from tables; the last 1,024 letters from a table of origins;
   the gather as one byte shuffle; a leaf with a SWAR parse). AI-assisted (Claude), human review required. */
// bench-step-init: Builds two tables that depend on no input: the step of every position below 16,384, and where each of the first 1,024 letters comes from, for seeds of 2 to 16 letters.
// bench-step-part1: Finds the seed's end with one vector compare and reads the numbers in SWAR, walks the 16 letters back as one segment (the step from a square root, the jump in one multiply) until it is below letter 1,024, then reads all 16 with one byte shuffle of the seed.
// bench-step-part2: The same from 100,000,000,000,000 letters further on: three jumps instead of one, the first two kept in double precision (a square root, a floor and three fused multiply-adds per level).
// bench-cflags: -fno-math-errno
#include "../../bench_text.h"
#define DAY08_NO_MAIN
#include "../../../08/perf/day08_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { char o[OUTBUF]; (void)n; TEXT = t; p1_v7(o); return bench_text(o, strlen(o)); }
static bench_answer bench_p2(const char *t, size_t n) { char o[OUTBUF]; (void)n; TEXT = t; p2_v8(o); return bench_text(o, strlen(o)); }
BENCH_SOLUTION(8, "repo_best", "advent_of_lean", "v7 (part 1), v8 (part 2): segments, FP levels, a table of origins below 1,024, one byte shuffle", d8_init, bench_p1, bench_p2);
