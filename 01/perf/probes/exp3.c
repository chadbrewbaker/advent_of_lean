/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static uint16x8_t BT0[4], BB0[4];
static volatile uint64_t VZ = 0;
__attribute__((noinline)) static double lat_full(int N) {
    uint16x8_t BT[4], BB[4]; memcpy(BT, BT0, sizeof BT); memcpy(BB, BB0, sizeof BB);
    uint64_t z = VZ, acc = 0; double t0 = now();
    for (int i = 0; i < N; i++) { ans_t a = SEL(BT, BB); uint64_t d = (a.p1 ^ a.p2) & z; acc += a.p1;
        BT[0] = veorq_u16(BT[0], vdupq_n_u16((uint16_t)d)); BB[0] = veorq_u16(BB[0], vdupq_n_u16((uint16_t)d)); }
    double t = (now() - t0) / N; if (acc == 1) printf("x"); return t;
}
__attribute__((noinline)) static double lat_stage1(int N) {
    uint16x8_t BT[4], BB[4]; memcpy(BT, BT0, sizeof BT); memcpy(BB, BB0, sizeof BB);
    uint64_t z = VZ, acc = 0; double t0 = now();
    for (int i = 0; i < N; i++) { uint16_t mt[3], mb[3]; net_top3(BT, 4, mt); net_bot3(BB, 4, mb);
        uint64_t r = (uint64_t)mt[2] * mb[2]; uint64_t d = r & z; acc += r;
        BT[0] = veorq_u16(BT[0], vdupq_n_u16((uint16_t)d)); BB[0] = veorq_u16(BB[0], vdupq_n_u16((uint16_t)d)); }
    double t = (now() - t0) / N; if (acc == 1) printf("x"); return t;
}
__attribute__((noinline)) static double lat_summ(int N) {
    uint16x8_t BT[4], BB[4]; uint64_t z = VZ, acc = 0; double t0 = now();
    for (int i = 0; i < N; i++) { uint32_t s = summaries8s(BT, BB); uint64_t d = (s + vgetq_lane_u16(BT[3], 7) + vgetq_lane_u16(BB[3], 7)) & z; acc += s;
        WIN8[0] += (uint8_t)d; }
    double t = (now() - t0) / N; if (acc == 1) printf("x"); return t;
}
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20];
    FILE *fp = fopen(argv[1], "rb"); size_t n = fread(buf, 1, sizeof buf, fp); fclose(fp);
    count_raw8_p5(buf, n);
    summaries8s(BT0, BB0);
    double f = 0, s1 = 0, sm;
    sm = lat_summ(200000);
    for (int r = 0; r < 3; r++) { sm = lat_summ(200000); }
    printf("summaries alone (chained)  %.1f ns\n", sm);
    for (int r = 0; r < 3; r++) { s1 = lat_stage1(200000); f = lat_full(200000); printf("select_net latency %.1f ns   stage1 only %.1f ns\n", f, s1); }
    return 0;
}
