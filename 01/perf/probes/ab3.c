/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }
static const uint8_t *P; static size_t N;
static uint64_t f1(void) { int ok = count_raw8_p5(P, N); zero_window8(); return ok; }
static uint64_t f2(void) { int ok = count_raw8_p5f(P, N); fill_window8f(); return ok; }
static uint64_t f3(void) { int ok = count_raw8_p5t(P, N, TB8F2[0]); fill_win(TB8F2[0] + RAW_BIAS); return ok; }
static uint64_t f4(void) { int ok = count_raw8_p5(P, N); return ok; }
static uint64_t f5(void) { int ok = count_raw8_p5f(P, N); return ok; }
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20]; FILE *fp = fopen(argv[1], "rb"); N = fread(buf, 1, sizeof buf, fp); fclose(fp); P = buf;
    fill_window8f(); fill_win(TB8F2[0] + RAW_BIAS);
    printf("TB8 %% 64 = %lu, TB8F %% 64 = %lu, TB8F2 %% 64 = %lu, WIN8 %% 64 = %lu, WIN8F %% 64 = %lu, buf %% 64 = %lu\n",
        (unsigned long)((uintptr_t)TB8 % 64), (unsigned long)((uintptr_t)TB8F % 64), (unsigned long)((uintptr_t)TB8F2 % 64),
        (unsigned long)((uintptr_t)WIN8 % 64), (unsigned long)((uintptr_t)WIN8F % 64), (unsigned long)((uintptr_t)buf % 64));
    uint64_t (*F[])(void) = {f1, f2, f3, f4, f5};
    const char *nm[] = {"p5 + zero (TB8)", "p5f + fill (TB8F)", "p5t + fill (TB8F2)", "p5 only (wraps)", "p5f only (wraps)"};
    enum { NF = 5, R = 41, K = 4000 }; static double t[NF][R]; uint64_t sink = 0;
    for (int r = 0; r < R; r++) for (int f = 0; f < NF; f++) {
        double t0 = now(); for (int k = 0; k < K; k++) { sink += F[f](); __asm__ volatile("" ::: "memory"); } t[f][r] = (now() - t0) / K; }
    for (int f = 0; f < NF; f++) { qsort(t[f], R, sizeof(double), cmpd); printf("%-22s min %.1f p25 %.1f  median %.1f ns\n", nm[f], t[f][0], t[f][R/4], t[f][R/2]); }
    return (int)(sink & 0);
}
