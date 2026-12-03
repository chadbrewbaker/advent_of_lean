/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
__attribute__((noinline)) ans_t thr2(const uint16x8_t *BT, const uint16x8_t *BB) { return select_thr2(BT, BB); }
