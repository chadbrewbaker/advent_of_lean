/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
__attribute__((noinline)) ans_t t16(const uint16x8_t *BT, const uint16x8_t *BB) { return select_thr16(BT, BB); }
__attribute__((noinline)) int32_t s16f(uint16x8_t *BT, uint16x8_t *BB) { return summaries16b(BT, BB); }
