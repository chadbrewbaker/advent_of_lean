/* Day 7, the repository's fastest: v3 (line passes in assembly, worklist / groups mod p).
   AI-assisted (Claude), human review required. */
// bench-step-part1: Reads the lines in four passes (assembly), then places each location once its inputs are known, until the SHOVEL is placed.
// bench-step-part2: Reads the lines again, merges the 'dx,dy from' lines into groups, and solves the 'between' lines as equations to pin down X.
// bench-cflags: -DD7ASM
// bench-sources: ../../../07/asm/day07_${ISA}.S
#include "../../bench.h"
#define DAY07_NO_MAIN
#include "../../../07/perf/day07_fast.c"
static bench_answer bench_unpack(unsigned long long a)
{
    return BENCH_ANS2((long long)(a / 100000000ULL) - 50000000LL, (long long)(a % 100000000ULL) - 50000000LL);
}
static bench_answer bench_p1(const char *t, size_t n) { TEXT = t; TLEN = n; return bench_unpack(p1_v3()); }
static bench_answer bench_p2(const char *t, size_t n) { TEXT = t; TLEN = n; return bench_unpack(p2_v3()); }
BENCH_SOLUTION(7, "repo_best", "advent_of_lean", "v3: line passes in asm, worklist, groups mod p", NULL, bench_p1, bench_p2);
