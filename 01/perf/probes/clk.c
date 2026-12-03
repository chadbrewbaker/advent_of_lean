/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#include <stdio.h>
#include <stdint.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
int main(void) {
    for (int r = 0; r < 5; r++) {
        uint64_t x = 1; long N = 20000000; double t0 = now();
        for (long i = 0; i < N; i++) __asm__ volatile(
            ".rept 64\n add %0, %0, #1\n .endr" : "+r"(x));
        double t = now() - t0; printf("%.3f GHz (64 dependent adds per iteration)\n", 64.0 * N / t);
    }
    /* store throughput: 8 independent byte stores per iteration to a small table */
    static uint8_t T[1024];
    for (int r = 0; r < 3; r++) {
        long N = 20000000; double t0 = now(); uint64_t a = 0, b = 37, c = 101, d = 211, e = 307, f = 401, g = 503, h = 601;
        for (long i = 0; i < N; i++) __asm__ volatile(
            "strb w9, [%[t], %[a]]\n strb w9, [%[t], %[b]]\n strb w9, [%[t], %[c]]\n strb w9, [%[t], %[d]]\n"
            "strb w9, [%[t], %[e]]\n strb w9, [%[t], %[f]]\n strb w9, [%[t], %[g]]\n strb w9, [%[t], %[h]]\n"
            :: [t] "r"(T), [a] "r"(a), [b] "r"(b), [c] "r"(c), [d] "r"(d), [e] "r"(e), [f] "r"(f), [g] "r"(g), [h] "r"(h) : "memory");
        double t = now() - t0; printf("8 byte stores / iteration: %.2f ns per iteration = %.2f stores/ns\n", t / N, 8.0 * N / t);
    }
    for (int r = 0; r < 3; r++) {
        long N = 20000000; double t0 = now(); uint64_t a = 0, b = 37, c = 101, d = 211, e = 307, f = 401, g = 503, h = 601;
        for (long i = 0; i < N; i++) __asm__ volatile(
            "ldrb w10, [%[t], %[a]]\n add w10, w10, #1\n strb w10, [%[t], %[a]]\n ldrb w11, [%[t], %[b]]\n add w11, w11, #1\n strb w11, [%[t], %[b]]\n"
            "ldrb w12, [%[t], %[c]]\n add w12, w12, #1\n strb w12, [%[t], %[c]]\n ldrb w13, [%[t], %[d]]\n add w13, w13, #1\n strb w13, [%[t], %[d]]\n"
            :: [t] "r"(T), [a] "r"(a + (i & 512)), [b] "r"(b + (i & 256)), [c] "r"(c + (i & 128)), [d] "r"(d + (i & 64)), [e] "r"(e), [f] "r"(f), [g] "r"(g), [h] "r"(h) : "memory", "w10", "w11", "w12", "w13");
        double t = now() - t0; printf("4 RMW / iteration (addresses repeat often): %.2f ns per iteration\n", t / N);
    }
    return 0;
}
