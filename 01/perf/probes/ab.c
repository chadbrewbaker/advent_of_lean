/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20];
    FILE *fp = fopen(argv[1], "rb"); size_t n = fread(buf, 1, sizeof buf, fp); fclose(fp);
    solve_t F[] = {solve_v55, solve_v57, solve_v59};
    const char *nm[] = {"v55", "v57", "v59"};
    enum { NF = 3, R = 41, K = 4000 };
    static double t[NF][R]; uint64_t sink = 0;
    for (int r = 0; r < R; r++)
        for (int f = 0; f < NF; f++) {
            double t0 = now();
            for (int k = 0; k < K; k++) { ans_t a = F[f](buf, n); sink += a.p1 ^ a.p2; __asm__ volatile("" ::: "memory"); }
            t[f][r] = (now() - t0) / K;
        }
    for (int f = 0; f < NF; f++) { qsort(t[f], R, sizeof(double), cmpd); printf("%s  min %.1f  p25 %.1f  median %.1f ns\n", nm[f], t[f][0], t[f][R/4], t[f][R/2]); }
    return (int)(sink & 1) * 0;
}
