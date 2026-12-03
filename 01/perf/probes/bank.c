/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static uint8_t T[65536] __attribute__((aligned(4096)));
static uint32_t OFF[1 << 16] __attribute__((aligned(64)));
static double run(int M) {
    double best = 1e9;
    for (int rep = 0; rep < 5; rep++) {
        double t0 = now();
        for (int it = 0; it < 200; it++) {
            const uint32_t *o = OFF;
            for (int i = 0; i < M; i += 8, o += 8) __asm__ volatile(
                "ldp w9, w10, [%1]\n ldp w11, w12, [%1, 8]\n ldp w13, w14, [%1, 16]\n ldp w15, w16, [%1, 24]\n"
                "strb wzr, [%0, w9, uxtw]\n strb wzr, [%0, w10, uxtw]\n strb wzr, [%0, w11, uxtw]\n strb wzr, [%0, w12, uxtw]\n"
                "strb wzr, [%0, w13, uxtw]\n strb wzr, [%0, w14, uxtw]\n strb wzr, [%0, w15, uxtw]\n strb wzr, [%0, w16, uxtw]\n"
                :: "r"(T), "r"(o) : "x9","x10","x11","x12","x13","x14","x15","x16","memory");
        }
        double t = (now() - t0) / (200.0 * M); if (t < best) best = t;
    }
    return best * 3.15;  /* cycles per store */
}
int main(void) {
    int M = 1 << 15; srand(1);
    const char *nm[] = {"random in 1 KB", "pair: same 16B, diff 8B", "pair: same 32B, diff 16B", "pair: same 64B line, diff 32B", "pair: same 128B, diff 64B", "triple-run same line", "quad-run same line", "4 same line then random"};
    for (int mode = 0; mode < 8; mode++) {
        for (int i = 0; i < M; i++) {
            uint32_t r = (uint32_t)rand();
            switch (mode) {
            case 0: OFF[i] = r & 1023; break;
                        case 1: OFF[i] = (i & 1) ? (OFF[i-1] ^ 8) : (r & 1023); break;
            case 2: OFF[i] = (i & 1) ? (OFF[i-1] ^ 16) : (r & 1023); break;
            case 3: OFF[i] = (i & 1) ? (OFF[i-1] ^ 32) : (r & 1023); break;
            case 4: OFF[i] = (i & 1) ? (OFF[i-1] ^ 64) : (r & 1023); break;
            case 5: OFF[i] = (i % 3) ? ((OFF[i-1] & ~63u) | (r & 63)) : (r & 1023); break;
            case 6: OFF[i] = (i % 4) ? ((OFF[i-1] & ~63u) | (r & 63)) : (r & 1023); break;
            case 7: OFF[i] = (i % 8 < 4 && i % 8) ? ((OFF[i-1] & ~63u) | (r & 63)) : (r & 1023); break;
            }
        }
        printf("%-32s %.3f cycles/store (%.2f stores/cycle)\n", nm[mode], run(M), 1 / run(M));
    }
    return 0;
}
