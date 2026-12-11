/* Day 4, the repository's fastest: the assembly kernels (04/asm/day04_<isa>.S). AI-assisted (Claude), human review required. */
// bench-step-init: Builds the lookup tables the barcode kernels use.
// bench-step-part1: For each barcode, finds the shortest instruction list that prints it, by checking which cells clash at each distance.
// bench-step-part2: Treats the whole file as one 20,000-cell barcode and finds the shortest list that prints it.
// bench-cflags: -DD4ASM
// bench-sources: ../../../04/asm/day04_${ISA}.S
#include "../../bench.h"
#define BENCH_NO_MAIN
#include "../../../04/perf/day04_fast.c"
#if defined(__x86_64__)             /* the x86 assembly is AVX-512 (BW, VBMI): without it, the C versions */
static int have512;
static void bench_init(void) { init_tables(); init_v2(); have512 = __builtin_cpu_supports("avx512bw") && __builtin_cpu_supports("avx512vbmi"); }
static bench_answer bench_p1(const char *t, size_t n) { return BENCH_ANS1(have512 ? p1_asm((const uint8_t *)t, n) : p1_swar((const uint8_t *)t, n)); }
static bench_answer bench_p2(const char *t, size_t n) { return BENCH_ANS1(have512 ? p2_asm((const uint8_t *)t, n) : p2_probe((const uint8_t *)t, n)); }
#else
static void bench_init(void) { init_tables(); init_v2(); }
static bench_answer bench_p1(const char *t, size_t n) { return BENCH_ANS1(p1_asm((const uint8_t *)t, n)); }
static bench_answer bench_p2(const char *t, size_t n) { return BENCH_ANS1(p2_asm((const uint8_t *)t, n)); }
#endif
BENCH_SOLUTION(4, "repo_best", "advent_of_lean", "04/asm kernels", bench_init, bench_p1, bench_p2);
