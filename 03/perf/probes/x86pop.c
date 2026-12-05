/* Day 3: throughput of the AVX-512 instructions of the day03_fast.c kernel on this core.
   AI-assisted (Claude), human review required.
   cc -O2 -march=native -o x86pop 03/perf/probes/x86pop.c && ./x86pop
   Each test runs 8 independent copies of an instruction (or a mix) per iteration on registers;
   "loads" runs 8 independent 64-byte loads from a 4 KB buffer in L1; "kernel" is the inner loop
   of solve_avx512 (4 loads, vpandq, vpternlogq, vpopcntq, vpaddq per 4 rows) on L1-resident rows,
   aligned and with three of its four loads splitting a cache line; then the 128-bit forms the v3
   sweep kernel uses (16-byte loads at a 48-byte stride, as its line slots). Cycles come from the
   clock measured with dependent adds, as in day03_fast.c. */
#define _POSIX_C_SOURCE 200809L
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static volatile uint64_t sink;
static uint64_t buf[4][4096] __attribute__((aligned(64)));

static double ghz(void)
{
    double best = 0;
    for (int k = 0; k < 5; k++) {
        unsigned long long x = 0, it = 2000000;
        double t0 = now();
        for (unsigned long long i = 0; i < it; i++) {
#define A1 "add %1, %0\n"
#define A8 A1 A1 A1 A1 A1 A1 A1 A1
            __asm__ volatile(A8 A8 A8 A8 A8 A8 A8 A8 : "+r"(x) : "r"(1UL));
        }
        double g = 64.0 * it / (now() - t0);
        sink += x;
        if (g > best) best = g;
    }
    return best;
}

#define ITERS 1000000
#define REG8(INS) INS(0) INS(1) INS(2) INS(3) INS(4) INS(5) INS(6) INS(7)
#define POP(i) "vpopcntq %%zmm" #i ", %%zmm" #i "\n"
#define TERN(i) "vpternlogq $128, %%zmm8, %%zmm9, %%zmm" #i "\n"
#define AND(i) "vpandq %%zmm8, %%zmm" #i ", %%zmm" #i "\n"
#define ADD(i) "vpaddq %%zmm8, %%zmm" #i ", %%zmm" #i "\n"
#define LD(i) "vmovdqu64 " #i "*64(%0), %%zmm" #i "\n"
#define XPOP(i) "vpopcntq %%xmm" #i ", %%xmm" #i "\n"
#define XTERN(i) "vpternlogq $128, %%xmm8, %%xmm9, %%xmm" #i "\n"
#define XADD(i) "vpaddq %%xmm8, %%xmm" #i ", %%xmm" #i "\n"
#define XLD(i) "vmovdqu " #i "*48+5(%0), %%xmm" #i "\n"

#define RUN(NAME, BODY, NOPS)                                                              \
    do {                                                                                    \
        double best = 1e30;                                                                 \
        for (int rep = 0; rep < 7; rep++) {                                                 \
            double t0 = now();                                                              \
            for (long i = 0; i < ITERS; i++)                                                \
                __asm__ volatile(BODY ::"r"(buf[0])                                         \
                                 : "memory", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", \
                                   "xmm6", "xmm7", "xmm8", "xmm9");                         \
            double t = (now() - t0) / ITERS;                                                \
            if (t < best) best = t;                                                         \
        }                                                                                   \
        printf("%-34s %6.2f cycles per iteration: %5.2f per cycle\n", NAME, best * G,       \
               (double)(NOPS) / (best * G));                                                \
    } while (0)

int main(void)
{
    for (int j = 0; j < 4; j++)
        for (int i = 0; i < 4096; i++) buf[j][i] = (uint64_t)i * 0x9E3779B97F4A7C15ULL + (uint64_t)j;
    double G = ghz();
    printf("clock %.2f GHz\n", G);
    RUN("vpopcntq (8)", REG8(POP), 8);
    RUN("vpternlogq (8)", REG8(TERN), 8);
    RUN("vpandq (8)", REG8(AND), 8);
    RUN("vpaddq (8)", REG8(ADD), 8);
    RUN("64-byte loads (8)", REG8(LD), 8);
    RUN("vpopcntq + vpternlogq (8 each)", REG8(POP) REG8(TERN), 16);
    RUN("pop + tern + and + add (8 each)", REG8(POP) REG8(TERN) REG8(AND) REG8(ADD), 32);
    RUN("pop + tern + and + add + 4 loads (8 each)", REG8(POP) REG8(TERN) REG8(AND) REG8(ADD) REG8(LD) REG8(LD) REG8(LD) REG8(LD), 64);
    printf("128-bit (the v3 sweep kernel):\n");
    RUN("xmm vpopcntq (8)", REG8(XPOP), 8);
    RUN("xmm vpternlogq (8)", REG8(XTERN), 8);
    RUN("xmm vpaddq (8)", REG8(XADD), 8);
    RUN("16-byte loads, 48-byte stride (8)", REG8(XLD), 8);
    RUN("xmm tern + pop + add (8 each)", REG8(XTERN) REG8(XPOP) REG8(XADD), 24);
    RUN("xmm tern + pop + add + 3 loads (8 each)", REG8(XTERN) REG8(XPOP) REG8(XADD) REG8(XLD) REG8(XLD) REG8(XLD), 48);

    for (int off = 0; off < 2; off++) {
        double best = 1e30;
        int N = 240;
        for (int rep = 0; rep < 30; rep++) {
            double t0 = now();
            __m512i acc = _mm512_setzero_si512();
            for (int r = 0; r < 2000; r++) {
                const uint64_t *p0 = buf[0] + 2 * off, *p1 = buf[1] + 4 * off, *p2 = buf[2] + 6 * off, *p3 = buf[3];
                for (int s = 0; s < N; s += 4) {
                    __m512i x = _mm512_and_si512(_mm512_and_si512(_mm512_loadu_si512(p0 + 2 * s), _mm512_loadu_si512(p1 + 2 * s)),
                                                 _mm512_and_si512(_mm512_loadu_si512(p2 + 2 * s), _mm512_loadu_si512(p3 + 2 * s)));
                    acc = _mm512_add_epi64(acc, _mm512_popcnt_epi64(x));
                }
                __asm__ volatile("" : "+v"(acc));
            }
            double t = (now() - t0) / (2000.0 * N / 4);
            if (t < best) best = t;
            sink += (uint64_t)_mm512_reduce_add_epi64(acc);
        }
        printf("kernel, 4 rows, %-17s %6.2f cycles per iteration\n", off ? "3 split loads:" : "aligned loads:", best * G);
    }
    return 0;
}
