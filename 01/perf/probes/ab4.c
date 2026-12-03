/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }
static const uint8_t *P; static size_t N;
static uint8_t DUMMY[2048] __attribute__((aligned(64)));
static uint64_t f1(void) { ans_t a = solve_v55(P, N); return a.p1 ^ a.p2; }
static uint64_t f2(void) { ans_t a = solve_v55(P, N); const uint8x16_t f = vdupq_n_u8(0xFF);
    for (int v = 0; v < 1024; v += 32) { vst1q_u8(DUMMY + v, f); vst1q_u8(DUMMY + v + 16, f); } return a.p1 ^ a.p2; }
static uint64_t f3(void) { ans_t a = solve_v55(P, N); const uint8x16_t f = vdupq_n_u8(0xFF);
    for (int v = 0; v < 2048; v += 32) { vst1q_u8(DUMMY + v, f); vst1q_u8(DUMMY + v + 16, f); } return a.p1 ^ a.p2; }
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20]; FILE *fp = fopen(argv[1], "rb"); N = fread(buf, 1, sizeof buf, fp); fclose(fp); P = buf;
    uint64_t (*F[])(void) = {f1, f2, f3};
    const char *nm[] = {"v55", "v55 + 1 KB extra stores", "v55 + 2 KB extra stores"};
    enum { NF = 3, R = 41, K = 4000 }; static double t[NF][R]; uint64_t sink = 0;
    for (int r = 0; r < R; r++) for (int f = 0; f < NF; f++) {
        double t0 = now(); for (int k = 0; k < K; k++) { sink += F[f](); __asm__ volatile("" ::: "memory"); } t[f][r] = (now() - t0) / K; }
    for (int f = 0; f < NF; f++) { qsort(t[f], R, sizeof(double), cmpd); printf("%-26s min %.1f p25 %.1f  median %.1f ns\n", nm[f], t[f][0], t[f][R/4], t[f][R/2]); }
    return (int)(sink & 0);
}
