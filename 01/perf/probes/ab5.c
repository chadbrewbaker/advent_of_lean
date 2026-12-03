/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }
static const uint8_t *P; static size_t N;
static uint64_t s32(void) { uint16x8_t BT[4], BB[4]; int32_t t = summaries8z(BT, BB); BARRIER(BT); BARRIER(BB); return t; }
static uint64_t s16(void) { uint16x8_t BT[8], BB[8]; int32_t t = summaries16b(BT, BB); BARRIER(BT); BARRIER(BB); return t; }
static uint64_t c32(void) { int ok = count_raw8_p5f(P, N); uint16x8_t BT[4], BB[4]; int32_t t = summaries8z(BT, BB); uint16_t mt[3], mb[3]; lanes_top_s(tree4_top(BT), mt); lanes_bot_s(tree4_bot(BB), mb); fill_window8f(); return ok + t + mt[2] + mb[2]; }
static uint64_t c16(void) { int ok = count_raw8_p5f(P, N); uint16x8_t BT[8], BB[8]; int32_t t = summaries16b(BT, BB); int st[3], sbb[3]; uint32_t M3, m3; stage1_16(BT, BB, st, sbb, &M3, &m3); fill_window8f(); return ok + t + st[0] + sbb[2] + M3 + m3; }
static uint64_t w57(void) { ans_t a = solve_v57(P, N); return a.p1 ^ a.p2; }
static uint64_t w59(void) { ans_t a = solve_v59(P, N); return a.p1 ^ a.p2; }
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20]; FILE *fp = fopen(argv[1], "rb"); N = fread(buf, 1, sizeof buf, fp); fclose(fp); P = buf;
    solve_v59(P, N); solve_v57(P, N);
    uint64_t (*F[])(void) = {s32, s16, c32, c16, w57, w59};
    const char *nm[] = {"summaries, 32-ID blocks", "summaries, 16-ID blocks", "count+summ+stage1 (32)", "count+summ+stage1 (16)", "whole v57", "whole v59"};
    enum { NF = 6, R = 41, K = 4000 }; static double t[NF][R]; uint64_t sink = 0;
    for (int r = 0; r < R; r++) for (int f = 0; f < NF; f++) {
        double t0 = now(); for (int k = 0; k < K; k++) { sink += F[f](); __asm__ volatile("" ::: "memory"); } t[f][r] = (now() - t0) / K; }
    for (int f = 0; f < NF; f++) { qsort(t[f], R, sizeof(double), cmpd); printf("%-26s min %.1f p25 %.1f median %.1f ns\n", nm[f], t[f][0], t[f][R/4], t[f][R/2]); }
    return (int)(sink & 0);
}
