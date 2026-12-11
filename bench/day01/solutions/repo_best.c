/* Day 1, the repository's fastest: on AArch64 01/perf/day01_tricks.c v55 (NEON counting, summaries in
   assembly); on x86-64 the AVX-512 + VNNI assembly kernel of 01/perf/day01_x86.c (the scalar fixed-format
   version on CPUs without AVX-512 VNNI). One pass gives both
   parts, so each part's time is the whole solve. AI-assisted (Claude), human review required. */
// bench-step-init: x86-64: check the CPU for AVX-512 and set up the counting area. AArch64: nothing to set up.
// bench-step-part1: One vector pass counts how often each crate number occurs, then multiplies the three most common.
// bench-step-part2: The same pass again (it gives both answers), this time multiplying the three least common.
// bench-sources-x86_64: ../../../01/perf/day01_x86.S
// bench-cflags: -std=gnu11
#include "../../bench.h"
#if defined(__x86_64__)
#define BENCH_NO_MAIN
#include "../../../01/perf/day01_x86.c"
static int have512;
static ans_t KERNEL(const uint8_t *p, size_t n) { return have512 ? solve_x86_asm(p, n) : solve_fixed_scalar(p, n); }
static void bench_init(void)
{
    have512 = __builtin_cpu_supports("avx512bw") && __builtin_cpu_supports("avx512vnni");
    if (have512) region_init();
}
#else
#define TRICKS_NO_MAIN
#include "../../../01/perf/day01_tricks.c"
#define KERNEL solve_v55
static void bench_init(void) { }
#endif
static bench_answer bench_p1(const char *t, size_t n) { return BENCH_ANS1(KERNEL((const uint8_t *)t, n).p1); }
static bench_answer bench_p2(const char *t, size_t n) { return BENCH_ANS1(KERNEL((const uint8_t *)t, n).p2); }
BENCH_SOLUTION(1, "repo_best", "advent_of_lean", "AArch64: day01_tricks v55; x86-64: day01_x86 AVX-512 asm", bench_init, bench_p1, bench_p2);
