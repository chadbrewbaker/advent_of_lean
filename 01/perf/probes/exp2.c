/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
static uint64_t vA(void) { int ok = count_raw8_p5(G_P, G_N); zero_window8(); return ok; }
static void mk(uint8_t *b, int R, int mode, uint32_t seed) {
    for (int i = 0; i < R; i++) {
        int id;
        if (mode == 0) id = (i * 7) % 1000;                 /* no repeat within 1000 */
        else if (mode == 1) { seed = seed * 1103515245u + 12345u; id = (seed >> 8) % 1000; }
        else if (mode == 2) id = (i * 7) % 50;              /* repeats every 50 */
        else id = (i * 7) % 8;                              /* repeats every 8 */
        b[4*i] = '0' + id / 100; b[4*i+1] = '0' + id / 10 % 10; b[4*i+2] = '0' + id % 10; b[4*i+3] = '\n';
    }
}
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20], gen[4][8000];
    FILE *fp = fopen(argv[1], "rb"); size_t n = fread(buf, 1, sizeof buf, fp); fclose(fp);
    for (int m = 0; m < 4; m++) mk(gen[m], 1970, m, 7);
    const char *nm[4] = {"stride-7 (no repeats <1000)", "uniform random", "period 50", "period 8"};
    for (int r = 0; r < 2; r++) {
        G_P = buf; G_N = n; measure("real input", vA, 20000, 9, 1);
        for (int m = 0; m < 4; m++) { G_P = gen[m]; G_N = 7880; measure(nm[m], vA, 20000, 9, 1); }
    }
    return 0;
}
