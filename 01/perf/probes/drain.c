/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
static inline void chain(int k) { uint64_t x = 1; for (int i = 0; i < k; i++) __asm__ volatile(".rept 25\n add %0, %0, #1\n .endr" : "+r"(x)); }
static uint64_t t1(void) { int ok = count_raw8_p5f(G_P, G_N); fill_window8f(); return ok; }
static uint64_t t2(void) { int ok = count_raw8_p5f(G_P, G_N); uint16x8_t BT[4], BB[4]; int32_t t = summaries8f(BT, BB); BARRIER(BT); BARRIER(BB); fill_window8f(); return ok + t; }
static uint64_t t3(void) { int ok = count_raw8_p5f(G_P, G_N); chain(4); uint16x8_t BT[4], BB[4]; int32_t t = summaries8f(BT, BB); BARRIER(BT); BARRIER(BB); fill_window8f(); return ok + t; }
static uint64_t t4(void) { int ok = count_raw8_p5f(G_P, G_N); chain(4); fill_window8f(); return ok; }
static uint64_t t5(void) { int ok = count_raw8_p5f(G_P, G_N); __asm__ volatile("dmb ish" ::: "memory"); uint16x8_t BT[4], BB[4]; int32_t t = summaries8f(BT, BB); BARRIER(BT); BARRIER(BB); fill_window8f(); return ok + t; }
static uint64_t t6(void) { int ok = count_raw8_p5f(G_P, G_N); __asm__ volatile("dmb ish" ::: "memory"); fill_window8f(); return ok; }
int main(int argc, char **argv) {
    static uint8_t buf[1 << 20]; FILE *fp = fopen(argv[1], "rb"); size_t n = fread(buf, 1, sizeof buf, fp); fclose(fp);
    G_P = buf; G_N = n; solve_v50(buf, n);
    for (int r = 0; r < 3; r++) {
        measure("T1 count+refill", t1, 20000, 9, 1); measure("T2 count+summ+refill", t2, 20000, 9, 1);
        measure("T4 count+100add+refill", t4, 20000, 9, 1); measure("T3 count+100add+summ+refill", t3, 20000, 9, 1);
        measure("T6 count+dmb+refill", t6, 20000, 9, 1); measure("T5 count+dmb+summ+refill", t5, 20000, 9, 1);
    }
    return 0;
}
