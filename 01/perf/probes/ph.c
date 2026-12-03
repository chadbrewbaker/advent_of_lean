/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
static uint64_t c50(void) { int ok = count_raw8_p5f(G_P, G_N); fill_window8f(); return ok; }
static uint64_t s50(void) { int ok = count_raw8_p5f(G_P, G_N); uint16x8_t BT[4], BB[4]; int32_t t = summaries8f(BT, BB); fill_window8f(); BARRIER(BT); return ok + t; }
static uint64_t f50(void) { ans_t a = solve_v50(G_P, G_N); return a.p1 ^ a.p2; }
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20]; FILE *fp = fopen(argv[1], "rb"); size_t n = fread(buf, 1, sizeof buf, fp); fclose(fp);
    G_P = buf; G_N = n; solve_v50(buf, n);
    for (int r = 0; r < 2; r++) { measure("v50 count + refill", c50, 20000, 9, 1); measure("v50 count + summaries + refill", s50, 20000, 9, 1); measure("v50 whole", f50, 20000, 9, 1); }
    return 0;
}
