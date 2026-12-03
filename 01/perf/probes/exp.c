/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
static uint64_t vA(void) { int ok = count_raw8_p5(G_P, G_N); zero_window8(); return ok; }
static uint64_t vB(void) { int ok = count_raw8_p5(G_P, G_N); uint16x8_t BT[4], BB[4]; uint32_t t = summaries8s(BT, BB); zero_window8(); BARRIER(BT); return ok + t; }
static uint64_t vC(void) { ans_t a = solve_v43(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t vD(void) { zero_window8(); return 1; }
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20];
    FILE *fp = fopen(argv[1], "rb"); size_t n = fread(buf, 1, sizeof buf, fp); fclose(fp);
    G_P = buf; G_N = n;
    for (int r = 0; r < 3; r++) {
        measure("A count + zero", vA, 20000, 9, 1);
        measure("B count + summaries + zero", vB, 20000, 9, 1);
        measure("C full v43", vC, 20000, 9, 1);
        measure("D zero only", vD, 20000, 9, 1);
    }
    return 0;
}
