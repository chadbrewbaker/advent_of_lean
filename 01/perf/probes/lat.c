/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#include <arm_neon.h>
#include <stdio.h>
#include <stdint.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
#define N 10000000
#define BENCH(name, init, body) { init; double t0 = now(); for (long i = 0; i < N; i++) { body; } double t = (now() - t0) / N; printf("%-34s %.2f ns  (%.1f cyc @3.5)\n", name, t, t * 3.5); }
static uint8_t mem[4096] __attribute__((aligned(64)));
int main(void) {
    BENCH("nop loop (8 chained add w)", uint64_t x = 1, __asm__ volatile("add %0,%0,#1\n add %0,%0,#1\n add %0,%0,#1\n add %0,%0,#1\n add %0,%0,#1\n add %0,%0,#1\n add %0,%0,#1\n add %0,%0,#1" : "+r"(x)));
    BENCH("umax.8h x8 chained", uint16x8_t v = vdupq_n_u16(1); uint16x8_t w = vdupq_n_u16(2), __asm__ volatile("umax %0.8h,%0.8h,%1.8h\n umax %0.8h,%0.8h,%1.8h\n umax %0.8h,%0.8h,%1.8h\n umax %0.8h,%0.8h,%1.8h\n umax %0.8h,%0.8h,%1.8h\n umax %0.8h,%0.8h,%1.8h\n umax %0.8h,%0.8h,%1.8h\n umax %0.8h,%0.8h,%1.8h" : "+w"(v) : "w"(w)));
    BENCH("ext #4 x8 chained", uint16x8_t v = vdupq_n_u16(1), __asm__ volatile("ext %0.16b,%0.16b,%0.16b,#4\n ext %0.16b,%0.16b,%0.16b,#4\n ext %0.16b,%0.16b,%0.16b,#4\n ext %0.16b,%0.16b,%0.16b,#4\n ext %0.16b,%0.16b,%0.16b,#4\n ext %0.16b,%0.16b,%0.16b,#4\n ext %0.16b,%0.16b,%0.16b,#4\n ext %0.16b,%0.16b,%0.16b,#4" : "+w"(v)));
    BENCH("umaxv h + dup x4 chained", uint16x8_t v = vdupq_n_u16(1), __asm__ volatile("umaxv h1,%0.8h\n dup %0.8h,v1.h[0]\n umaxv h1,%0.8h\n dup %0.8h,v1.h[0]\n umaxv h1,%0.8h\n dup %0.8h,v1.h[0]\n umaxv h1,%0.8h\n dup %0.8h,v1.h[0]" : "+w"(v) :: "v1"));
    BENCH("dup v.8h,v.h[0] x8 chained", uint16x8_t v = vdupq_n_u16(1), __asm__ volatile("dup %0.8h,%0.h[1]\n dup %0.8h,%0.h[1]\n dup %0.8h,%0.h[1]\n dup %0.8h,%0.h[1]\n dup %0.8h,%0.h[1]\n dup %0.8h,%0.h[1]\n dup %0.8h,%0.h[1]\n dup %0.8h,%0.h[1]" : "+w"(v)));
    BENCH("fmov w,s + dup v,w x4 chained", uint16x8_t v = vdupq_n_u16(1); uint64_t x = 0, __asm__ volatile("fmov %w1,%s0\n dup %0.8h,%w1\n fmov %w1,%s0\n dup %0.8h,%w1\n fmov %w1,%s0\n dup %0.8h,%w1\n fmov %w1,%s0\n dup %0.8h,%w1" : "+w"(v), "+r"(x)));
    BENCH("umov w,v.h[0] + dup x4 chained", uint16x8_t v = vdupq_n_u16(1); uint64_t x = 0, __asm__ volatile("umov %w1,%0.h[0]\n dup %0.8h,%w1\n umov %w1,%0.h[0]\n dup %0.8h,%w1\n umov %w1,%0.h[0]\n dup %0.8h,%w1\n umov %w1,%0.h[0]\n dup %0.8h,%w1" : "+w"(v), "+r"(x)));
    BENCH("ldr x chase x4", uint64_t *pp = (uint64_t *)mem; pp[0] = 0; uint64_t x = 0, __asm__ volatile("ldr %0,[%1,%0]\n ldr %0,[%1,%0]\n ldr %0,[%1,%0]\n ldr %0,[%1,%0]" : "+r"(x) : "r"(pp)));
    BENCH("ldr q via fmov addr x4", uint64_t *pp = (uint64_t *)mem; uint8x16_t q = vdupq_n_u8(0); uint64_t x = 0, __asm__ volatile("ldr %q0,[%2,%1]\n fmov %1,%d0\n ldr %q0,[%2,%1]\n fmov %1,%d0\n ldr %q0,[%2,%1]\n fmov %1,%d0\n ldr %q0,[%2,%1]\n fmov %1,%d0" : "+w"(q), "+r"(x) : "r"(pp)));
    BENCH("umaxp.8h x8 chained", uint16x8_t v = vdupq_n_u16(1), __asm__ volatile("umaxp %0.8h,%0.8h,%0.8h\n umaxp %0.8h,%0.8h,%0.8h\n umaxp %0.8h,%0.8h,%0.8h\n umaxp %0.8h,%0.8h,%0.8h\n umaxp %0.8h,%0.8h,%0.8h\n umaxp %0.8h,%0.8h,%0.8h\n umaxp %0.8h,%0.8h,%0.8h\n umaxp %0.8h,%0.8h,%0.8h" : "+w"(v)));
    BENCH("mul x x4 chained", uint64_t x = 3, __asm__ volatile("mul %0,%0,%0\n mul %0,%0,%0\n mul %0,%0,%0\n mul %0,%0,%0" : "+r"(x)));
    return 0;
}
