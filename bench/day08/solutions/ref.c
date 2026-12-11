/* Day 8, 08/day08.c's method: part 1 by building the string, part 2 by walking each letter back with a
   binary search for its step. AI-assisted (Claude), human review required. */
// bench-step-part1: Builds the string step by step until it holds the password, then reads the letters.
// bench-step-part2: Walks each letter back to the seed: finds the step that wrote it (binary search) and jumps to the letter it copied.
// bench-cflags: -fno-math-errno
#include "../../bench_text.h"
#define DAY08_NO_MAIN
#include "../../../08/perf/day08_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { char o[OUTBUF]; (void)n; TEXT = t; p1_ref(o); return bench_text(o, strlen(o)); }
static bench_answer bench_p2(const char *t, size_t n) { char o[OUTBUF]; (void)n; TEXT = t; p2_v1(o); return bench_text(o, strlen(o)); }
BENCH_SOLUTION(8, "ref", "advent_of_lean", "08/day08.c: build (part 1), walk with binary search (part 2)", NULL, bench_p1, bench_p2);
