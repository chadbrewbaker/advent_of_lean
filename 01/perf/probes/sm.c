/* AI-assisted (Claude), human review required. Probe from the run 8-11 VM sessions; see README.md. */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
__attribute__((noinline)) int32_t summ_f(uint16x8_t *BT, uint16x8_t *BB) { return summaries8f(BT, BB); }
__attribute__((noinline)) int32_t summ_g(uint16x8_t *BT, uint16x8_t *BB) { return summaries8g(BT, BB); }
__attribute__((noinline)) ans_t sel_thr(const uint16x8_t *BT, const uint16x8_t *BB) { return select_thr(BT, BB); }
__attribute__((noinline)) ans_t sel_6(const uint16x8_t *BT, const uint16x8_t *BB) { return select_net6(BT, BB); }
