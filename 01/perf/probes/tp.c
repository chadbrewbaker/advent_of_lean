/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#include <arm_neon.h>
#include <stdio.h>
#include <stdint.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
#define N 20000000L
static uint8_t T[4096] __attribute__((aligned(64)));
int main(void) {
    double GHz = 3.15;
    { uint8x16_t a = vdupq_n_u8(1), b = vdupq_n_u8(2); double t0 = now();
      for (long i = 0; i < N; i++) __asm__ volatile(
        "fmov x1, %d0\n mov x2, %0.d[1]\n fmov x3, %d1\n mov x4, %1.d[1]\n fmov x5, %d0\n mov x6, %0.d[1]\n fmov x7, %d1\n mov x8, %1.d[1]\n"
        :: "w"(a), "w"(b) : "x1","x2","x3","x4","x5","x6","x7","x8");
      double t = (now() - t0) / N; printf("8 SIMD->GPR moves:        %.2f cycles/iter  (%.2f per cycle)\n", t * GHz, 8 / (t * GHz)); }
    { uint8x16_t a = vdupq_n_u8(1), b = vdupq_n_u8(2); double t0 = now();
      for (long i = 0; i < N; i++) __asm__ volatile(
        "umov w1, %0.s[0]\n umov w2, %0.s[1]\n umov w3, %0.s[2]\n umov w4, %0.s[3]\n umov w5, %1.s[0]\n umov w6, %1.s[1]\n umov w7, %1.s[2]\n umov w8, %1.s[3]\n"
        :: "w"(a), "w"(b) : "x1","x2","x3","x4","x5","x6","x7","x8");
      double t = (now() - t0) / N; printf("8 umov w,v.s[k]:          %.2f cycles/iter  (%.2f per cycle)\n", t * GHz, 8 / (t * GHz)); }
    /* byte loads with register offset, independent */
    { uint64_t a = 0, b = 100, c = 200, d = 300, e = 400, f = 500, g = 600, h = 700; double t0 = now();
      for (long i = 0; i < N; i++) __asm__ volatile(
        "ldrb w9, [%[t], %w[a], uxtw]\n ldrb w10, [%[t], %w[b], uxtw]\n ldrb w11, [%[t], %w[c], uxtw]\n ldrb w12, [%[t], %w[d], uxtw]\n"
        "ldrb w13, [%[t], %w[e], uxtw]\n ldrb w14, [%[t], %w[f], uxtw]\n ldrb w15, [%[t], %w[g], uxtw]\n ldrb w16, [%[t], %w[h], uxtw]\n"
        :: [t] "r"(T), [a] "r"(a), [b] "r"(b), [c] "r"(c), [d] "r"(d), [e] "r"(e), [f] "r"(f), [g] "r"(g), [h] "r"(h)
        : "x9","x10","x11","x12","x13","x14","x15","x16");
      double t = (now() - t0) / N; printf("8 ldrb [t,w,uxtw]:        %.2f cycles/iter  (%.2f per cycle)\n", t * GHz, 8 / (t * GHz)); }
    /* RMW to 8 fixed distinct addresses: each iteration depends on the previous via memory -> latency; use 4 addresses sets rotating */
    { double t0 = now(); uint64_t base = 0;
      for (long i = 0; i < N; i++) { uint64_t o = (i & 7) * 64;
        __asm__ volatile(
        "add x17, %[t], %[o]\n"
        "ldrb w9, [x17, #0]\n add w9, w9, #1\n strb w9, [x17, #0]\n ldrb w10, [x17, #1024]\n add w10, w10, #1\n strb w10, [x17, #1024]\n"
        "ldrb w11, [x17, #2048]\n add w11, w11, #1\n strb w11, [x17, #2048]\n ldrb w12, [x17, #3072]\n add w12, w12, #1\n strb w12, [x17, #3072]\n"
        "ldrb w13, [x17, #5]\n add w13, w13, #1\n strb w13, [x17, #5]\n ldrb w14, [x17, #1029]\n add w14, w14, #1\n strb w14, [x17, #1029]\n"
        "ldrb w15, [x17, #2053]\n add w15, w15, #1\n strb w15, [x17, #2053]\n ldrb w16, [x17, #3077]\n add w16, w16, #1\n strb w16, [x17, #3077]\n"
        :: [t] "r"(T), [o] "r"(o) : "x9","x10","x11","x12","x13","x14","x15","x16","x17","memory"); }
      double t = (now() - t0) / N; printf("8 RMW, addresses repeat every 8 iters: %.2f cycles/iter (%.2f RMW/cycle)\n", t * GHz, 8 / (t * GHz)); (void)base; }
    return 0;
}
