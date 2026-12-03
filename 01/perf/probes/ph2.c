/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
static uint64_t t1(void) { int ok = count_raw8_p5f(G_P, G_N); fill_window8f(); return ok; }
static uint64_t t2(void) { int ok = count_raw8_p5f(G_P, G_N); uint16x8_t BT[4], BB[4]; int32_t t = summaries8a(BT, BB); BARRIER(BT); BARRIER(BB); fill_window8f(); return ok + t; }
static uint64_t t3(void) { ans_t a = solve_v55(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t t4(void) { int ok = count_raw8_p5f(G_P, G_N); uint16x8_t BT[4], BB[4]; int32_t t = summaries8a(BT, BB);
    uint16_t mt[3], mb[3]; lanes_top_s(tree4_top(BT), mt); lanes_bot_s(tree4_bot(BB), mb); fill_window8f(); return ok + t + mt[2] + mb[2]; }
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20]; FILE *fp = fopen(argv[1], "rb"); size_t n = fread(buf, 1, sizeof buf, fp); fclose(fp);
    G_P = buf; G_N = n; solve_v55(buf, n);
    for (int r = 0; r < 3; r++) {
        measure("T1 count+refill", t1, 20000, 9, 1); measure("T2 +summaries", t2, 20000, 9, 1);
        measure("T4 +stage 1", t4, 20000, 9, 1); measure("T3 whole v55", t3, 20000, 9, 1);
    }
    return 0;
}
