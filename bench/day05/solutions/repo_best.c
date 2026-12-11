/* Day 5, the repository's fastest: part 1 v3 (breadth first, unswitched), part 2 the assembly
   (05/asm/day05_<isa>.S); both include reading the buttons. AI-assisted (Claude), human review required. */
// bench-step-init: x86-64: check the CPU for AVX-512. AArch64: nothing to set up.
// bench-step-part1: Reads the nine buttons, presses every one up to three times starting from 0, and adds up the different numbers reached.
// bench-step-part2: Reads the buttons again, then presses them on 8 or 32 numbers at once, level by level, marking every 4-digit number it can reach.
// bench-cflags: -DD5ASM
// bench-sources: ../../../05/asm/day05_${ISA}.S
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../05/perf/day05_fast.c"
static bench_answer bench_p1(const char *t, size_t n) { (void)n; button b[64]; int nb = parse(t, b, 64); return BENCH_ANS1(p1_v3(b, nb)); }
#if defined(__x86_64__)             /* the x86 assembly is AVX-512: without it, the C version */
static int have512;
static void bench_init(void) { have512 = __builtin_cpu_supports("avx512bw"); }
static unsigned long long p2_fallback(const button *b, int nb)
{
#ifdef LANES
    return p2_v2(b, nb);
#else
    return p2_ref(b, nb);
#endif
}
static bench_answer bench_p2(const char *t, size_t n) { (void)n; button b[64]; int nb = parse(t, b, 64); return BENCH_ANS1(have512 ? p2_asm(b, nb) : p2_fallback(b, nb)); }
#else
static void bench_init(void) { }
static bench_answer bench_p2(const char *t, size_t n) { (void)n; button b[64]; int nb = parse(t, b, 64); return BENCH_ANS1(p2_asm(b, nb)); }
#endif
BENCH_SOLUTION(5, "repo_best", "advent_of_lean", "part 1 v3 in C, part 2 05/asm", bench_init, bench_p1, bench_p2);
