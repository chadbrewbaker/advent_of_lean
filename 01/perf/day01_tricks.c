/* Day 1 on the M2: the ten tricks from the roofline report, as kernel versions v10..v17 next to v7.
   AI-assisted (Claude), human review required.  NOT verified by Lean, except the packed-key insert
   (trick 6, Day01/Pack.lean) and the update-count roofline (trick 9, Day01/Updates.lean).

   cc -O3 -mcpu=apple-m2 day01_tricks.c -o day01_tricks && ./day01_tricks ../input.txt [K] [mode]
   modes: (none) = answers + self-test + timings + phases;  check = answers + self-test only

   v10  trick 2   v7, but the merge stores zeros back into the tables (no separate memset)
   v11  trick 3   + lane table offsets added inside the vector; IDs moved two at a time (64-bit lane
                    move, low half used through the uxtw addressing mode, high half by one shift);
                    one base register for all tables
   v12  trick 4+5 + merge, zeroing and per-block packed summaries in one pass; top-3 / bottom-3
                    chosen by vector max/min over block summaries (3 rounds each), no scalar scan
   v13  trick 6   v11 counting + block-skipping scalar scan with packed keys and the 9-instruction
                    compare-exchange insert (proved equal to `ins` in Day01/Pack.lean)
   v14  trick 7   v12 with 4 tables of 16-bit counters
   v15  trick 7   v12 with 2 tables of 16-bit counters
   v16  trick 7   v12 with 8 byte tables staggered by 64 bytes (stride 1088)
   v17  trick 8   v12 with the counting loop software-pipelined (IDs of block i+1 before the
                    increments of block i)
   v18  trick 3   as intended, in assembly (clang turns the free uxtw address extension into an
                    `and`): tricks 2-5 with a 47-instruction counting loop
   v22  synth     v19 with the and+add pair replaced by one and (offset folded into the udot
                    accumulator), found by tools/vsynth.py (Z3, Minotaur-style)
   v23  SWAR      v21 with records 4-7 of each block parsed by Lemire/Mula SWAR multiplies
   v24  SWAR      v21 with every record parsed by SWAR, SWAR format check, no vector registers
   v25  run 4     no bias in the udot accumulator: the raw dot is < 28306 for any bytes, so one
                    wide 16-bit table needs no mask; the selection reads the table directly
   v26  run 4     v25 with the counting loop in assembly (42 uops per 8 IDs, two register sets)
   v27/v28        v26 + 16-bit packed keys built with orn (counts < 64, guarded), 16/32-ID blocks
   v29  run 4     v28 with a saturating-shift guard and a vector epilogue for the last block
   v30            v29 with 64-ID blocks
   v31            v29 with validation in a separate pass (slower: kept as a negative result)
   v32  run 5     count-level block summaries, packed with the block index (Blocked.blockKey_max)
   v33  run 5     v29 with the top and bottom rounds interleaved, no update after the last pick
   v34  run 5     v32 with the rounds interleaved
   Lean model of v29/v33: Day01/Blocked.lean (model_spec, model_input); the 16-bit keys:
   Day01/Pack16.lean and Blocked.bot16_order; machine floors: Day01/Machine.lean
   v19  7+8       the two winners of run 1 combined: v17's pipelined counting on v15's two
                    16-bit tables; v20 / v21 the same with four tables / one table
   Trick 1 (phases) is measured at the end for v7 and v12. Trick 9 is Lean. Trick 10 is day01_fast.c.

   Packed keys (trick 4 and 6), for an ID v < 1024 with count c:
     top    key = c * 1024 + (1023 - v)    larger key = larger count, ties to the smaller ID (= `ins`)
     bottom key = (c - 1) * 1024 + v       mod 2^32; smaller key = smaller present count, ties to the
                                           smaller ID; c = 0 wraps above every present key */
#define main perf_main
#include "day01_perf.c"
#undef main

static const uint8_t KW[16] = {100,10,1,0, 100,10,1,0, 100,10,1,0, 100,10,1,0};
static const uint8_t KP[16] = {48,48,48,10, 48,48,48,10, 48,48,48,10, 48,48,48,10};
static const uint8_t KL[16] = {9,9,9,0, 9,9,9,0, 9,9,9,0, 9,9,9,0};
static const uint32_t LANE4[4] = {0, 1, 2, 3};
/* bottom keys >= this belong to absent IDs: an absent ID's key is exactly 2^32 - 1024 + v, a
   present ID's (c - 1) * 1024 + v < 2^26 for c <= 65535 (Day01/Blocked.lean: bot_absent_split).
   Was 1 << 22 before run 5, which misread present IDs with more than 4096 occurrences as absent
   (found while stating the Lean theorem; such inputs have more than 4096 records). */
#define BOTTOM_ABSENT 0xFFFFFC00u

/* ======================= trick 2: v7 counting without the memset ======================= */
static int count8_umov_nz(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328);
    const uint16x8_t mask = vdupq_n_u16(1023);
    uint8x16_t mx = vdupq_n_u8(0);
    uint8_t *T0 = B8[0], *T1 = B8[1], *T2 = B8[2], *T3 = B8[3], *T4 = B8[4], *T5 = B8[5], *T6 = B8[6], *T7 = B8[7];
    __asm__("" : "+r"(T0), "+r"(T1), "+r"(T2), "+r"(T3), "+r"(T4), "+r"(T5), "+r"(T6), "+r"(T7));
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        uint8x16_t v0 = vld1q_u8(p + i), v1 = vld1q_u8(p + i + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint16x8_t id = vandq_u16(vuzp1q_u16(vreinterpretq_u16_u32(vdotq_u32(init, v0, w)),
                                             vreinterpretq_u16_u32(vdotq_u32(init, v1, w))), mask);
        T0[vgetq_lane_u16(id, 0)]++; T1[vgetq_lane_u16(id, 1)]++; T2[vgetq_lane_u16(id, 2)]++; T3[vgetq_lane_u16(id, 3)]++;
        T4[vgetq_lane_u16(id, 4)]++; T5[vgetq_lane_u16(id, 5)]++; T6[vgetq_lane_u16(id, 6)]++; T7[vgetq_lane_u16(id, 7)]++;
    }
    for (; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        B8[0][(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
/* v6 merge + block summaries, zeroing the tables as they are read */
static void merge_v6(int zero, uint16_t *bmax, uint16_t *bmin) {
    const uint16x8_t z16 = vdupq_n_u16(0), inf = vdupq_n_u16(0xFFFF);
    const uint8x16_t z8 = vdupq_n_u8(0);
    for (int blk = 0, v = 0; v < 1024; v += 16, blk++) {
        uint8x16_t x[8];
        for (int t = 0; t < 8; t++) x[t] = vld1q_u8(&B8[t][v]);
        if (zero) for (int t = 0; t < 8; t++) vst1q_u8(&B8[t][v], z8);
        uint16x8_t lo = vaddl_u8(vget_low_u8(x[0]), vget_low_u8(x[1])), hi = vaddl_high_u8(x[0], x[1]);
        for (int t = 2; t < 8; t += 2) { lo = vaddq_u16(lo, vaddl_u8(vget_low_u8(x[t]), vget_low_u8(x[t+1]))); hi = vaddq_u16(hi, vaddl_high_u8(x[t], x[t+1])); }
        vst1q_u16(&C[v], lo); vst1q_u16(&C[v + 8], hi);
        bmax[blk] = vmaxvq_u16(vmaxq_u16(lo, hi));
        uint16x8_t plo = vbslq_u16(vceqq_u16(lo, z16), inf, lo), phi = vbslq_u16(vceqq_u16(hi, z16), inf, hi);
        bmin[blk] = vminvq_u16(vminq_u16(plo, phi));
    }
}
static ans_t scan_v6(size_t n, const uint16_t *bmax, const uint16_t *bmin) {
    best_t t = {0}, b = {0}; uint32_t big = (uint32_t)(n / 4) + 1;
    for (int blk = 0; blk < 63; blk++) {
        uint32_t v0 = (uint32_t)blk * 16, v1 = v0 + 16 < 1000 ? v0 + 16 : 1000;
        if (bmax[blk] + 1u > t.kc) for (uint32_t v = v0; v < v1; v++) ins(&t, v, C[v] + 1u);
        if (bmin[blk] != 0xFFFF && big + 1 - bmin[blk] > b.kc)
            for (uint32_t v = v0; v < v1; v++) { uint32_t c = C[v]; ins(&b, v, c ? big + 1 - c : 0); }
    }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}
static ans_t solve_v10(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    uint16_t bmax[64], bmin[64];
    if (!count8_umov_nz(p, n)) { memset(B8, 0, sizeof B8); return solve_general(p, n); }
    merge_v6(1, bmax, bmin);
    return scan_v6(n, bmax, bmin);
}

/* ======================= trick 3: offsets in the vector, two IDs per lane move ======================= */
static uint8_t  A8[8 * 1088] __attribute__((aligned(64)));      /* byte tables, stride 1024 or 1088 */
static uint16_t A16[4 * 1024] __attribute__((aligned(64)));     /* 16-bit tables (2 or 4 used) */

/* one block of 32 bytes -> 8 table indices (lane offset already added), as two 64-bit pairs each */
#define IDS(v0, v1, A, B) do { \
    A = vreinterpretq_u64_u32(vaddq_u32(vandq_u32(vdotq_u32(init, v0, w), m), off0)); \
    B = vreinterpretq_u64_u32(vaddq_u32(vandq_u32(vdotq_u32(init, v1, w), m), off1)); } while (0)
#define INC8(T, A, B) do { \
    uint64_t a0 = vgetq_lane_u64(A, 0), a1 = vgetq_lane_u64(A, 1), b0 = vgetq_lane_u64(B, 0), b1 = vgetq_lane_u64(B, 1); \
    T[(uint32_t)a0]++; T[a0 >> 32]++; T[(uint32_t)a1]++; T[a1 >> 32]++; \
    T[(uint32_t)b0]++; T[b0 >> 32]++; T[(uint32_t)b1]++; T[b1 >> 32]++; } while (0)

#define COUNT_KERNEL(NAME, TY, PIPE) \
static inline __attribute__((always_inline)) int NAME(const uint8_t *p, size_t n, TY *base, uint32x4_t off0, uint32x4_t off1) { \
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL); \
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328), m = vdupq_n_u32(1023); \
    uint8x16_t mx = vdupq_n_u8(0); \
    TY *T = base; __asm__("" : "+r"(T)); \
    size_t i = 0; \
    if (!PIPE) { \
        for (; i + 32 <= n; i += 32) { \
            uint8x16_t v0 = vld1q_u8(p + i), v1 = vld1q_u8(p + i + 16); uint64x2_t A, B; \
            mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv))); \
            IDS(v0, v1, A, B); INC8(T, A, B); \
        } \
    } else if (n >= 32) { \
        uint8x16_t v0 = vld1q_u8(p), v1 = vld1q_u8(p + 16); uint64x2_t A, B; \
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv))); \
        IDS(v0, v1, A, B); \
        for (i = 32; i + 32 <= n; i += 32) { \
            uint8x16_t u0 = vld1q_u8(p + i), u1 = vld1q_u8(p + i + 16); uint64x2_t A2, B2; \
            mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(u0, pv), vsubq_u8(u1, pv))); \
            IDS(u0, u1, A2, B2); \
            INC8(T, A, B); A = A2; B = B2; \
        } \
        INC8(T, A, B); \
    } \
    for (; i < n; i += 4) {      /* tail: lane 0's table, whose offset is 0 in every layout */ \
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0; \
        base[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++; \
    } \
    return !vmaxvq_u8(vcgtq_u8(mx, lim)); \
}
COUNT_KERNEL(count_off_u8, uint8_t, 0)
COUNT_KERNEL(count_off_u8_pipe, uint8_t, 1)
COUNT_KERNEL(count_off_u16, uint16_t, 0)
COUNT_KERNEL(count_off_u16_pipe, uint16_t, 1)

static inline uint32x4_t offs(uint32_t a, uint32_t b, uint32_t c, uint32_t d) { uint32_t o[4] = {a, b, c, d}; return vld1q_u32(o); }

/* merge 8 byte tables of stride S (zeroing them), C = totals; v6-style u16 block summaries */
static inline __attribute__((always_inline)) void merge8_v6(uint8_t *base, int S, uint16_t *bmax, uint16_t *bmin) {
    const uint16x8_t z16 = vdupq_n_u16(0), inf = vdupq_n_u16(0xFFFF);
    const uint8x16_t z8 = vdupq_n_u8(0);
    for (int blk = 0, v = 0; v < 1024; v += 16, blk++) {
        uint8x16_t x[8];
        for (int t = 0; t < 8; t++) x[t] = vld1q_u8(base + t * S + v);
        for (int t = 0; t < 8; t++) vst1q_u8(base + t * S + v, z8);
        uint16x8_t lo = vaddl_u8(vget_low_u8(x[0]), vget_low_u8(x[1])), hi = vaddl_high_u8(x[0], x[1]);
        for (int t = 2; t < 8; t += 2) { lo = vaddq_u16(lo, vaddl_u8(vget_low_u8(x[t]), vget_low_u8(x[t+1]))); hi = vaddq_u16(hi, vaddl_high_u8(x[t], x[t+1])); }
        vst1q_u16(&C[v], lo); vst1q_u16(&C[v + 8], hi);
        bmax[blk] = vmaxvq_u16(vmaxq_u16(lo, hi));
        uint16x8_t plo = vbslq_u16(vceqq_u16(lo, z16), inf, lo), phi = vbslq_u16(vceqq_u16(hi, z16), inf, hi);
        bmin[blk] = vminvq_u16(vminq_u16(plo, phi));
    }
}
static ans_t solve_v11(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    uint16_t bmax[64], bmin[64];
    if (!count_off_u8(p, n, A8, offs(0, 1024, 2048, 3072), offs(4096, 5120, 6144, 7168))) { memset(A8, 0, sizeof A8); return solve_general(p, n); }
    merge8_v6(A8, 1024, bmax, bmin);
    return scan_v6(n, bmax, bmin);
}

/* ======================= tricks 4+5: fused merge/zero/summary, vector selection ======================= */
/* packed keys of one block of 16 IDs from its totals lo (IDs v..v+7) and hi (v+8..v+15) */
static inline __attribute__((always_inline)) void block_keys(uint16x8_t lo, uint16x8_t hi, int v, uint32x4_t s[4], uint32x4_t idx[4]) {
    s[0] = vshll_n_u16(vget_low_u16(lo), 10); s[1] = vshll_high_n_u16(lo, 10);
    s[2] = vshll_n_u16(vget_low_u16(hi), 10); s[3] = vshll_high_n_u16(hi, 10);
    uint32x4_t i0 = vaddq_u32(vdupq_n_u32((uint32_t)v), vld1q_u32(LANE4));
    idx[0] = i0; idx[1] = vaddq_u32(i0, vdupq_n_u32(4)); idx[2] = vaddq_u32(i0, vdupq_n_u32(8)); idx[3] = vaddq_u32(i0, vdupq_n_u32(12));
}
static inline __attribute__((always_inline)) uint32_t topkey_max(const uint32x4_t s[4], const uint32x4_t idx[4], uint32_t below) {
    const uint32x4_t c1023 = vdupq_n_u32(1023), g = vdupq_n_u32(below);
    uint32x4_t k0 = vaddq_u32(s[0], vsubq_u32(c1023, idx[0])), k1 = vaddq_u32(s[1], vsubq_u32(c1023, idx[1]));
    uint32x4_t k2 = vaddq_u32(s[2], vsubq_u32(c1023, idx[2])), k3 = vaddq_u32(s[3], vsubq_u32(c1023, idx[3]));
    k0 = vandq_u32(k0, vcltq_u32(k0, g)); k1 = vandq_u32(k1, vcltq_u32(k1, g));
    k2 = vandq_u32(k2, vcltq_u32(k2, g)); k3 = vandq_u32(k3, vcltq_u32(k3, g));
    return vmaxvq_u32(vmaxq_u32(vmaxq_u32(k0, k1), vmaxq_u32(k2, k3)));
}
/* minimum bottom key of a block; with `taken`, keys <= above are excluded (already chosen) */
static inline __attribute__((always_inline)) uint32_t botkey_min(const uint32x4_t s[4], const uint32x4_t idx[4], int taken, uint32_t above) {
    const uint32x4_t off = vdupq_n_u32((uint32_t)-1024), g = vdupq_n_u32(above);
    uint32x4_t k0 = vaddq_u32(s[0], vaddq_u32(idx[0], off)), k1 = vaddq_u32(s[1], vaddq_u32(idx[1], off));
    uint32x4_t k2 = vaddq_u32(s[2], vaddq_u32(idx[2], off)), k3 = vaddq_u32(s[3], vaddq_u32(idx[3], off));
    if (taken) {
        k0 = vorrq_u32(k0, vcleq_u32(k0, g)); k1 = vorrq_u32(k1, vcleq_u32(k1, g));   /* taken -> all ones */
        k2 = vorrq_u32(k2, vcleq_u32(k2, g)); k3 = vorrq_u32(k3, vcleq_u32(k3, g));
    }
    return vminvq_u32(vminq_u32(vminq_u32(k0, k1), vminq_u32(k2, k3)));
}

static inline uint32_t vmax64(const uint32_t *a) {
    uint32x4_t m0 = vld1q_u32(a), m1 = vld1q_u32(a + 4), m2 = vld1q_u32(a + 8), m3 = vld1q_u32(a + 12);
    for (int k = 16; k < 64; k += 16) {
        m0 = vmaxq_u32(m0, vld1q_u32(a + k)); m1 = vmaxq_u32(m1, vld1q_u32(a + k + 4));
        m2 = vmaxq_u32(m2, vld1q_u32(a + k + 8)); m3 = vmaxq_u32(m3, vld1q_u32(a + k + 12));
    }
    return vmaxvq_u32(vmaxq_u32(vmaxq_u32(m0, m1), vmaxq_u32(m2, m3)));
}
static inline uint32_t vmin64(const uint32_t *a) {
    uint32x4_t m0 = vld1q_u32(a), m1 = vld1q_u32(a + 4), m2 = vld1q_u32(a + 8), m3 = vld1q_u32(a + 12);
    for (int k = 16; k < 64; k += 16) {
        m0 = vminq_u32(m0, vld1q_u32(a + k)); m1 = vminq_u32(m1, vld1q_u32(a + k + 4));
        m2 = vminq_u32(m2, vld1q_u32(a + k + 8)); m3 = vminq_u32(m3, vld1q_u32(a + k + 12));
    }
    return vminvq_u32(vminq_u32(vminq_u32(m0, m1), vminq_u32(m2, m3)));
}
static inline __attribute__((always_inline)) void block_from_C(int blk, uint32x4_t s[4], uint32x4_t idx[4]) {
    block_keys(vld1q_u16(&C[blk * 16]), vld1q_u16(&C[blk * 16 + 8]), blk * 16, s, idx);
}
/* top-3 and bottom-3 from the block summaries; bt/bb are consumed */
static ans_t select3(uint32_t *bt, uint32_t *bb) {
    uint64_t p1 = 1, p2 = 1;
    for (int r = 0; r < 3; r++) {
        uint32_t g = vmax64(bt), v = 1023 - (g & 1023);
        p1 *= v;
        uint32x4_t s[4], idx[4]; block_from_C((int)(v >> 4), s, idx);
        bt[v >> 4] = topkey_max(s, idx, g);
    }
    /* bottom: keys of absent IDs are >= 2^22 (count 0 wraps); after a round, keys <= the chosen one
       are excluded from that block's recomputed minimum (keys are distinct, so that is exactly the
       chosen ones) */
    for (int r = 0; r < 3; r++) {
        uint32_t g = vmin64(bb);
        if (g >= BOTTOM_ABSENT) { p2 = 0; break; }               /* fewer than 3 present IDs */
        uint32_t v = g & 1023;
        p2 *= v;
        uint32x4_t s[4], idx[4]; block_from_C((int)(v >> 4), s, idx);
        bb[v >> 4] = botkey_min(s, idx, 1, g);
    }
    return (ans_t){ p1, p2 };
}
/* merge NT tables (byte tables of stride S, or 16-bit tables of stride S elements) + zero + summarize */
static inline __attribute__((always_inline)) void merge8_keys(uint8_t *base, int S, uint32_t *bt, uint32_t *bb) {
    const uint8x16_t z8 = vdupq_n_u8(0);
    for (int blk = 0, v = 0; v < 1024; v += 16, blk++) {
        uint8x16_t x[8];
        for (int t = 0; t < 8; t++) x[t] = vld1q_u8(base + t * S + v);
        for (int t = 0; t < 8; t++) vst1q_u8(base + t * S + v, z8);
        uint16x8_t lo = vaddl_u8(vget_low_u8(x[0]), vget_low_u8(x[1])), hi = vaddl_high_u8(x[0], x[1]);
        for (int t = 2; t < 8; t += 2) { lo = vaddq_u16(lo, vaddl_u8(vget_low_u8(x[t]), vget_low_u8(x[t+1]))); hi = vaddq_u16(hi, vaddl_high_u8(x[t], x[t+1])); }
        vst1q_u16(&C[v], lo); vst1q_u16(&C[v + 8], hi);
        uint32x4_t s[4], idx[4]; block_keys(lo, hi, v, s, idx);
        bt[blk] = topkey_max(s, idx, 0xFFFFFFFFu);
        bb[blk] = botkey_min(s, idx, 0, 0);
    }
}
static inline __attribute__((always_inline)) void merge16_keys(uint16_t *base, int NT, int S, uint32_t *bt, uint32_t *bb) {
    const uint16x8_t z = vdupq_n_u16(0);
    for (int blk = 0, v = 0; v < 1024; v += 16, blk++) {
        uint16x8_t lo = vld1q_u16(base + v), hi = vld1q_u16(base + v + 8);
        vst1q_u16(base + v, z); vst1q_u16(base + v + 8, z);
        for (int t = 1; t < NT; t++) {
            lo = vaddq_u16(lo, vld1q_u16(base + t * S + v)); hi = vaddq_u16(hi, vld1q_u16(base + t * S + v + 8));
            vst1q_u16(base + t * S + v, z); vst1q_u16(base + t * S + v + 8, z);
        }
        vst1q_u16(&C[v], lo); vst1q_u16(&C[v + 8], hi);
        uint32x4_t s[4], idx[4]; block_keys(lo, hi, v, s, idx);
        bt[blk] = topkey_max(s, idx, 0xFFFFFFFFu);
        bb[blk] = botkey_min(s, idx, 0, 0);
    }
}

/* ======================= the versions ======================= */
#define OFF8A offs(0, 1024, 2048, 3072)
#define OFF8B offs(4096, 5120, 6144, 7168)
static ans_t solve_v12(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    if (!count_off_u8(p, n, A8, OFF8A, OFF8B)) { memset(A8, 0, sizeof A8); return solve_general(p, n); }
    merge8_keys(A8, 1024, bt, bb);
    return select3(bt, bb);
}

/* trick 6: block-skipping scalar scan with packed keys and compare-exchange inserts.
   ins_top keeps a >= b >= c, the three largest keys seen (Day01/Pack.lean: net_eq_insK). */
static inline void ins_top(uint32_t *a, uint32_t *b, uint32_t *c, uint32_t x) {
    uint32_t hi = x > *a ? x : *a, lo = x > *a ? *a : x; *a = hi;
    uint32_t hi2 = lo > *b ? lo : *b, lo2 = lo > *b ? *b : lo; *b = hi2;
    *c = lo2 > *c ? lo2 : *c;
}
static inline void ins_bot(uint32_t *a, uint32_t *b, uint32_t *c, uint32_t x) {     /* a <= b <= c, smallest */
    uint32_t lo = x < *a ? x : *a, hi = x < *a ? *a : x; *a = lo;
    uint32_t lo2 = hi < *b ? hi : *b, hi2 = hi < *b ? *b : hi; *b = lo2;
    *c = hi2 < *c ? hi2 : *c;
}
static ans_t scan_packed(const uint32_t *bt, const uint32_t *bb) {
    uint32_t ta = 0, tb = 0, tc = 0, ba = ~0u, bm = ~0u, bc = ~0u;
    for (int blk = 0; blk < 63; blk++) {
        uint32_t v0 = (uint32_t)blk * 16, v1 = v0 + 16 < 1000 ? v0 + 16 : 1000;
        if (bt[blk] > tc) for (uint32_t v = v0; v < v1; v++) ins_top(&ta, &tb, &tc, ((uint32_t)C[v] << 10) + 1023 - v);
        if (bb[blk] < bc) for (uint32_t v = v0; v < v1; v++) ins_bot(&ba, &bm, &bc, ((uint32_t)C[v] << 10) + v - 1024);
    }
    uint64_t p1 = (uint64_t)(1023 - (ta & 1023)) * (1023 - (tb & 1023)) * (1023 - (tc & 1023));
    uint64_t p2 = (bc >= BOTTOM_ABSENT) ? 0 : (uint64_t)(ba & 1023) * (bm & 1023) * (bc & 1023);
    return (ans_t){ p1, p2 };
}
static ans_t solve_v13(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    if (!count_off_u8(p, n, A8, OFF8A, OFF8B)) { memset(A8, 0, sizeof A8); return solve_general(p, n); }
    merge8_keys(A8, 1024, bt, bb);
    return scan_packed(bt, bb);
}
static ans_t solve_v14(const uint8_t *p, size_t n) {           /* 4 x 16-bit tables */
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    uint32x4_t o = offs(0, 1024, 2048, 3072);
    if (!count_off_u16(p, n, A16, o, o)) { memset(A16, 0, sizeof A16); return solve_general(p, n); }
    merge16_keys(A16, 4, 1024, bt, bb);
    return select3(bt, bb);
}
static ans_t solve_v15(const uint8_t *p, size_t n) {           /* 2 x 16-bit tables */
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    uint32x4_t o = offs(0, 1024, 0, 1024);
    if (!count_off_u16(p, n, A16, o, o)) { memset(A16, 0, sizeof A16); return solve_general(p, n); }
    merge16_keys(A16, 2, 1024, bt, bb);
    return select3(bt, bb);
}
static ans_t solve_v16(const uint8_t *p, size_t n) {           /* 8 byte tables staggered by 64 B */
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    if (!count_off_u8(p, n, A8, offs(0, 1088, 2176, 3264), offs(4352, 5440, 6528, 7616))) { memset(A8, 0, sizeof A8); return solve_general(p, n); }
    merge8_keys(A8, 1088, bt, bb);
    return select3(bt, bb);
}
static ans_t solve_v17(const uint8_t *p, size_t n) {           /* v12, counting loop software-pipelined */
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    if (!count_off_u8_pipe(p, n, A8, OFF8A, OFF8B)) { memset(A8, 0, sizeof A8); return solve_general(p, n); }
    merge8_keys(A8, 1024, bt, bb);
    return select3(bt, bb);
}

/* v18: trick 3 as intended, in assembly: the low ID of each 64-bit pair is used through the
   `uxtw` addressing mode (no mask instruction), the high one after one shift; 4 lane moves per
   8 IDs instead of v9's 8; then tricks 2+4+5 as in v12 */
static int count_asm3(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328), m = vdupq_n_u32(1023), o0 = OFF8A, o1 = OFF8B;
    uint8x16_t mx = vdupq_n_u8(0);
    uint8_t *T = A8;
    const uint8_t *q = p;
    size_t iters = n / 32;
    if (iters) __asm__ volatile(
        "1:\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "mov    v18.16b, %[init].16b\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "mov    v19.16b, %[init].16b\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "and    v18.16b, v18.16b, %[m].16b\n"
        "and    v19.16b, v19.16b, %[m].16b\n"
        "add    v18.4s, v18.4s, %[o0].4s\n"
        "add    v19.4s, v19.4s, %[o1].4s\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x11, v18.d[1]\n"
        "fmov   x13, d19\n"
        "mov    x15, v19.d[1]\n"
        "lsr    x10, x9, #32\n"
        "lsr    x12, x11, #32\n"
        "lsr    x14, x13, #32\n"
        "lsr    x16, x15, #32\n"
        "ldrb   w17, [%[t], w9, uxtw]\n"
        "add    w17, w17, #1\n"
        "strb   w17, [%[t], w9, uxtw]\n"
        "ldrb   w8, [%[t], x10]\n"
        "add    w8, w8, #1\n"
        "strb   w8, [%[t], x10]\n"
        "ldrb   w17, [%[t], w11, uxtw]\n"
        "add    w17, w17, #1\n"
        "strb   w17, [%[t], w11, uxtw]\n"
        "ldrb   w8, [%[t], x12]\n"
        "add    w8, w8, #1\n"
        "strb   w8, [%[t], x12]\n"
        "ldrb   w17, [%[t], w13, uxtw]\n"
        "add    w17, w17, #1\n"
        "strb   w17, [%[t], w13, uxtw]\n"
        "ldrb   w8, [%[t], x14]\n"
        "add    w8, w8, #1\n"
        "strb   w8, [%[t], x14]\n"
        "ldrb   w17, [%[t], w15, uxtw]\n"
        "add    w17, w17, #1\n"
        "strb   w17, [%[t], w15, uxtw]\n"
        "ldrb   w8, [%[t], x16]\n"
        "add    w8, w8, #1\n"
        "strb   w8, [%[t], x16]\n"
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        : [q] "+r"(q), [it] "+r"(iters), [mx] "+w"(mx)
        : [w] "w"(w), [init] "w"(init), [pv] "w"(pv), [m] "w"(m), [o0] "w"(o0), [o1] "w"(o1), [t] "r"(T)
        : "v16", "v17", "v18", "v19", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "memory", "cc");
    for (size_t i = (n / 32) * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        A8[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
static ans_t solve_v18(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    if (!count_asm3(p, n)) { memset(A8, 0, sizeof A8); return solve_general(p, n); }
    merge8_keys(A8, 1024, bt, bb);
    return select3(bt, bb);
}

/* v19-v21: the two winners combined, trick 8 (pipelined counting) on trick 7's 16-bit tables */
static inline __attribute__((always_inline)) ans_t solve_u16_pipe(const uint8_t *p, size_t n, int nt, uint32x4_t o) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    if (!count_off_u16_pipe(p, n, A16, o, o)) { memset(A16, 0, sizeof A16); return solve_general(p, n); }
    merge16_keys(A16, nt, 1024, bt, bb);
    return select3(bt, bb);
}
static ans_t solve_v19(const uint8_t *p, size_t n) { return solve_u16_pipe(p, n, 2, offs(0, 1024, 0, 1024)); }
static ans_t solve_v20(const uint8_t *p, size_t n) { return solve_u16_pipe(p, n, 4, offs(0, 1024, 2048, 3072)); }
static ans_t solve_v21(const uint8_t *p, size_t n) { return solve_u16_pipe(p, n, 1, offs(0, 0, 0, 0)); }

/* ======================= Minotaur-style rewrite and Lemire SWAR (run 3) ======================= */
/* v22: vsynth (tools/vsynth.py, Z3) shows (d & 1023) + off == (d' & M) for valid records when the
   lane offset is folded into the udot accumulator (d' = d + off) and M = 2^k - 1 covers all tables;
   for any input the result stays below M + 1 (Day01/Swar.lean: fold_mask). One instruction per
   vector instead of two. Applied to v19 (two 16-bit tables, pipelined). */
static inline __attribute__((always_inline)) int count_fold_u16_pipe(const uint8_t *p, size_t n, uint16_t *base,
                                                                    uint32x4_t init0, uint32x4_t init1, uint32x4_t m) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    uint16_t *T = base; __asm__("" : "+r"(T));
    size_t i = 0;
#define FIDS(v0, v1, A, B) do { A = vreinterpretq_u64_u32(vandq_u32(vdotq_u32(init0, v0, w), m)); \
                                B = vreinterpretq_u64_u32(vandq_u32(vdotq_u32(init1, v1, w), m)); } while (0)
    if (n >= 32) {
        uint8x16_t v0 = vld1q_u8(p), v1 = vld1q_u8(p + 16); uint64x2_t A, B;
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        FIDS(v0, v1, A, B);
        for (i = 32; i + 32 <= n; i += 32) {
            uint8x16_t u0 = vld1q_u8(p + i), u1 = vld1q_u8(p + i + 16); uint64x2_t A2, B2;
            mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(u0, pv), vsubq_u8(u1, pv)));
            FIDS(u0, u1, A2, B2);
            INC8(T, A, B); A = A2; B = B2;
        }
        INC8(T, A, B);
    }
#undef FIDS
    for (; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        base[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
static ans_t solve_v22(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    const uint32_t b = (uint32_t)-5328;
    uint32x4_t init = offs(b, b + 1024, b, b + 1024);
    if (!count_fold_u16_pipe(p, n, A16, init, init, vdupq_n_u32(2047))) { memset(A16, 0, sizeof A16); return solve_general(p, n); }
    merge16_keys(A16, 2, 1024, bt, bb);
    return select3(bt, bb);
}

/* Lemire / Mula SWAR: two records "abc\ndef\n" in one 64-bit word (Day01/Swar.lean: swar_ids).
     X' = X - 0x0A3030300A303030          bytes a b c 0 d e f 0 (digit values)
     V  = X' * 0x0A01                     byte k += 10 * byte k-1: bytes 0 and 2 = a, 10b+c (4, 6 alike)
     Z  = (V & 0x00FF00FF00FF00FF) * 0x640001
     id0 = Z[16..25], id1 = Z[48..57]     = 100a + 10b + c, 100d + 10e + f
   Validation (swar_valid_short): (X + 0x7546464675464646) | X' has no byte with bit 7 set iff every
   byte is a digit / newline in place. */
static inline uint64_t ld64(const uint8_t *p) { uint64_t x; memcpy(&x, p, 8); return x; }
#define SWAR_IDS(X, ia, ib) do { uint64_t Xp_ = (X) - 0x0A3030300A303030ull; \
    uint64_t Z_ = ((Xp_ * 0x0A01ull) & 0x00FF00FF00FF00FFull) * 0x640001ull; \
    ia = (uint32_t)(Z_ >> 16) & 1023; ib = (uint32_t)(Z_ >> 48) & 1023; } while (0)
#define SWAR_BAD(X) (((X) + 0x7546464675464646ull) | ((X) - 0x0A3030300A303030ull))   /* | X is not needed: swar_valid_short */

/* v23: hybrid, each 32-byte block split between the units: records 0-3 by udot (vector), records
   4-7 by SWAR (scalar multiplies); the vector checks the format of all 32 bytes. One 16-bit table,
   pipelined (v21's layout). Halves the vector-to-scalar moves. */
static inline __attribute__((always_inline)) int count_hybrid(const uint8_t *p, size_t n, uint16_t *base) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328), m = vdupq_n_u32(1023);
    uint8x16_t mx = vdupq_n_u8(0);
    uint16_t *T = base; __asm__("" : "+r"(T));
    size_t i = 0;
#define HBLOCK(q, c0, c1, c2, c3, c4, c5, c6, c7) do { \
    uint8x16_t v0 = vld1q_u8(q), v1 = vld1q_u8((q) + 16); \
    mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv))); \
    uint64x2_t A = vreinterpretq_u64_u32(vandq_u32(vdotq_u32(init, v0, w), m)); \
    uint64_t a0 = vgetq_lane_u64(A, 0), a1 = vgetq_lane_u64(A, 1); \
    c0 = (uint32_t)a0; c1 = (uint32_t)(a0 >> 32); c2 = (uint32_t)a1; c3 = (uint32_t)(a1 >> 32); \
    SWAR_IDS(ld64((q) + 16), c4, c5); SWAR_IDS(ld64((q) + 24), c6, c7); } while (0)
#define HINC() do { T[c0]++; T[c1]++; T[c2]++; T[c3]++; T[c4]++; T[c5]++; T[c6]++; T[c7]++; } while (0)
    if (n >= 32) {
        uint32_t c0, c1, c2, c3, c4, c5, c6, c7;
        HBLOCK(p, c0, c1, c2, c3, c4, c5, c6, c7);
        for (i = 32; i + 32 <= n; i += 32) {
            uint32_t d0, d1, d2, d3, d4, d5, d6, d7;
            HBLOCK(p + i, d0, d1, d2, d3, d4, d5, d6, d7);
            HINC();
            c0 = d0; c1 = d1; c2 = d2; c3 = d3; c4 = d4; c5 = d5; c6 = d6; c7 = d7;
        }
        HINC();
    }
#undef HBLOCK
    for (; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        base[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
/* v24: SWAR only (no vector registers in the counting loop), SWAR validation, one 16-bit table,
   pipelined */
static inline __attribute__((always_inline)) int count_swar(const uint8_t *p, size_t n, uint16_t *base) {
    uint16_t *T = base; __asm__("" : "+r"(T));
    uint64_t bad = 0;
    size_t i = 0;
#define SBLOCK(q, c0, c1, c2, c3, c4, c5, c6, c7) do { \
    uint64_t X0 = ld64(q), X1 = ld64((q) + 8), X2 = ld64((q) + 16), X3 = ld64((q) + 24); \
    bad |= SWAR_BAD(X0) | SWAR_BAD(X1) | SWAR_BAD(X2) | SWAR_BAD(X3); \
    SWAR_IDS(X0, c0, c1); SWAR_IDS(X1, c2, c3); SWAR_IDS(X2, c4, c5); SWAR_IDS(X3, c6, c7); } while (0)
    if (n >= 32) {
        uint32_t c0, c1, c2, c3, c4, c5, c6, c7;
        SBLOCK(p, c0, c1, c2, c3, c4, c5, c6, c7);
        for (i = 32; i + 32 <= n; i += 32) {
            uint32_t d0, d1, d2, d3, d4, d5, d6, d7;
            SBLOCK(p + i, d0, d1, d2, d3, d4, d5, d6, d7);
            HINC();
            c0 = d0; c1 = d1; c2 = d2; c3 = d3; c4 = d4; c5 = d5; c6 = d6; c7 = d7;
        }
        HINC();
    }
#undef SBLOCK
#undef HINC
    for (; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        base[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !(bad & 0x8080808080808080ull);
}
static ans_t solve_v23(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    if (!count_hybrid(p, n, A16)) { memset(A16, 0, sizeof A16); return solve_general(p, n); }
    merge16_keys(A16, 1, 1024, bt, bb);
    return select3(bt, bb);
}
static ans_t solve_v24(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    uint32_t bt[64], bb[64];
    if (!count_swar(p, n, A16)) { memset(A16, 0, sizeof A16); return solve_general(p, n); }
    merge16_keys(A16, 1, 1024, bt, bb);
    return select3(bt, bb);
}

/* ======================= run 4: no bias, no mask, one wide table ======================= */
/* The udot of four bytes with weights {100,10,1,0} and a zero accumulator lies in
   [0, 255*111] = [0, 28305] for ANY input: indexing a 28306-entry table with it is always in
   bounds, so no mask is needed for memory safety (Day01/Swar.lean: raw_dot_bound). A valid record
   abc lands at 5328 + abc (5328 = 111 * '0'). Malformed input is caught by the format check and
   the whole table is cleared before the fallback. One 16-bit table: the selection reads the
   window [5328, 5328 + 1024) directly (no copy) and zeroes it afterwards. */
#define RAW_BIAS 5328
#define RAW_SIZE 28416
static uint16_t TB[RAW_SIZE] __attribute__((aligned(64)));
static uint16_t *const WIN = TB + RAW_BIAS;                 /* 10656 bytes in: 16-byte aligned */

static inline __attribute__((always_inline)) int count_raw_c(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    const uint32x4_t z = vdupq_n_u32(0);
    uint8x16_t mx = vdupq_n_u8(0);
    uint16_t *T = TB; __asm__("" : "+r"(T));
    size_t i = 0;
#define RIDS(v0, v1, A, B) do { A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)); B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w)); } while (0)
    if (n >= 32) {
        uint8x16_t v0 = vld1q_u8(p), v1 = vld1q_u8(p + 16); uint64x2_t A, B;
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        RIDS(v0, v1, A, B);
        for (i = 32; i + 32 <= n; i += 32) {
            uint8x16_t u0 = vld1q_u8(p + i), u1 = vld1q_u8(p + i + 16); uint64x2_t A2, B2;
            mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(u0, pv), vsubq_u8(u1, pv)));
            RIDS(u0, u1, A2, B2);
            INC8(T, A, B); A = A2; B = B2;
        }
        INC8(T, A, B);
    }
#undef RIDS
    for (; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}

/* the same loop in assembly: two blocks per iteration with alternating register sets (A: x9-x16,
   B: x17, x19-x25; x18 is reserved on Apple platforms), 42 uops per 8 IDs: ldp, 2 movi, 2 udot,
   4 format ops, 4 lane moves, 4 shifts, 8 x (ldrh, add, strh), fused subs+b.ne per 16 IDs */
#define ASM_PARSE(R0, R1, R2, R3, R4, R5, R6, R7) \
    "ldp    q16, q17, [%[q]], #32\n" \
    "movi   v18.2d, #0\n" \
    "udot   v18.4s, v16.16b, %[w].16b\n" \
    "movi   v19.2d, #0\n" \
    "udot   v19.4s, v17.16b, %[w].16b\n" \
    "sub    v16.16b, v16.16b, %[pv].16b\n" \
    "sub    v17.16b, v17.16b, %[pv].16b\n" \
    "umax   v16.16b, v16.16b, v17.16b\n" \
    "umax   %[mx].16b, %[mx].16b, v16.16b\n" \
    "fmov   " R0 ", d18\n" \
    "mov    " R2 ", v18.d[1]\n" \
    "fmov   " R4 ", d19\n" \
    "mov    " R6 ", v19.d[1]\n" \
    "lsr    " R1 ", " R0 ", #32\n" \
    "lsr    " R3 ", " R2 ", #32\n" \
    "lsr    " R5 ", " R4 ", #32\n" \
    "lsr    " R7 ", " R6 ", #32\n"
#define ASM_INC_LO(Wr, T) "ldrh   " T ", [%[t], " Wr ", uxtw #1]\nadd    " T ", " T ", #1\nstrh   " T ", [%[t], " Wr ", uxtw #1]\n"
#define ASM_INC_HI(Xr, T) "ldrh   " T ", [%[t], " Xr ", lsl #1]\nadd    " T ", " T ", #1\nstrh   " T ", [%[t], " Xr ", lsl #1]\n"
#define ASM_INC(W0, X1, W2, X3, W4, X5, W6, X7) \
    ASM_INC_LO(W0, "w26") ASM_INC_HI(X1, "w27") ASM_INC_LO(W2, "w26") ASM_INC_HI(X3, "w27") \
    ASM_INC_LO(W4, "w26") ASM_INC_HI(X5, "w27") ASM_INC_LO(W6, "w26") ASM_INC_HI(X7, "w27")
#define A_REGS "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16"
#define B_REGS "x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25"

static int count_raw_asm(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = nb ? ((nb - 1) | 1) : 0;     /* odd block count: 1 + 2k */
    const uint8_t *q = p;
    size_t pairs = nasm / 2;
    if (nasm) __asm__ volatile(
        ASM_PARSE("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        "cbz    %[it], 2f\n"
        "1:\n"
        ASM_PARSE("x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25")
        ASM_INC("w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16")
        ASM_PARSE("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        ASM_INC("w17", "x19", "w20", "x21", "w22", "x23", "w24", "x25")
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        ASM_INC("w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16")
        : [q] "+r"(q), [it] "+r"(pairs), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TB)
        : "v16", "v17", "v18", "v19", A_REGS, B_REGS, "x26", "x27", "memory", "cc");
    for (size_t i = nasm * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}

/* block summaries straight from the counting table (no copy, no zeroing yet) */
static inline __attribute__((always_inline)) void summaries(const uint16_t *cnt, uint32_t *bt, uint32_t *bb) {
    for (int blk = 0, v = 0; v < 1024; v += 16, blk++) {
        uint32x4_t s[4], idx[4]; block_keys(vld1q_u16(cnt + v), vld1q_u16(cnt + v + 8), v, s, idx);
        bt[blk] = topkey_max(s, idx, 0xFFFFFFFFu);
        bb[blk] = botkey_min(s, idx, 0, 0);
    }
}
static ans_t select3p(const uint16_t *cnt, uint32_t *bt, uint32_t *bb) {
    uint64_t p1 = 1, p2 = 1;
    for (int r = 0; r < 3; r++) {
        uint32_t g = vmax64(bt), v = 1023 - (g & 1023);
        p1 *= v;
        uint32x4_t s[4], idx[4]; int b = (int)(v >> 4);
        block_keys(vld1q_u16(cnt + b * 16), vld1q_u16(cnt + b * 16 + 8), b * 16, s, idx);
        bt[b] = topkey_max(s, idx, g);
    }
    for (int r = 0; r < 3; r++) {
        uint32_t g = vmin64(bb);
        if (g >= BOTTOM_ABSENT) { p2 = 0; break; }
        uint32_t v = g & 1023;
        p2 *= v;
        uint32x4_t s[4], idx[4]; int b = (int)(v >> 4);
        block_keys(vld1q_u16(cnt + b * 16), vld1q_u16(cnt + b * 16 + 8), b * 16, s, idx);
        bb[b] = botkey_min(s, idx, 1, g);
    }
    return (ans_t){ p1, p2 };
}
static inline void zero_window(void) {
    const uint16x8_t z = vdupq_n_u16(0);
    for (int v = 0; v < 1024; v += 16) { vst1q_u16(WIN + v, z); vst1q_u16(WIN + v + 8, z); }
}
static ans_t finish_raw(void) {
    uint32_t bt[64], bb[64];
    summaries(WIN, bt, bb);
    ans_t a = select3p(WIN, bt, bb);
    zero_window();
    return a;
}
static ans_t solve_v25(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw_c(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    return finish_raw();
}
static ans_t solve_v26(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw_asm(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    return finish_raw();
}

/* ======================= run 4b: 16-bit packed keys ======================= */
/* When every count is below 64, the packed keys fit in 16 bits (Day01/Pack16.lean):
     top    c*1024 + (1023 - v)  =  (c << 10) | ~bc        with bc = v - 1024 (mod 2^16)
     bottom (c-1)*1024 + v       =  (c << 10) + bc          (mod 2^16; c = 0 lands at >= 64512)
   so a block of 8 IDs costs shl, orn, add on one vector, and a running bc. A running maximum of
   the counts guards the bound; when it fails the 32-bit path (finish_raw) is used. BLK = IDs per
   summary block (16 or 32). */
static const uint16_t LANE8[8] = {0, 1, 2, 3, 4, 5, 6, 7};
#define BOT16_ABSENT 64512u

static inline __attribute__((always_inline)) int summaries16(const uint16_t *cnt, int BLK, uint16_t *bt, uint16_t *bb) {
    uint16x8_t bc = vsubq_u16(vld1q_u16(LANE8), vdupq_n_u16(1024)), cm = vdupq_n_u16(0);
    const uint16x8_t step = vdupq_n_u16(8);
    for (int blk = 0, v = 0; v < 1024; v += BLK, blk++) {
        uint16x8_t tmax = vdupq_n_u16(0), bmin = vdupq_n_u16(0xFFFF);
        for (int k = 0; k < BLK; k += 8) {
            uint16x8_t c = vld1q_u16(cnt + v + k);
            cm = vmaxq_u16(cm, c);
            uint16x8_t sh = vshlq_n_u16(c, 10);
            tmax = vmaxq_u16(tmax, vornq_u16(sh, bc));
            bmin = vminq_u16(bmin, vaddq_u16(sh, bc));
            bc = vaddq_u16(bc, step);
        }
        bt[blk] = vmaxvq_u16(tmax); bb[blk] = vminvq_u16(bmin);
    }
    return vmaxvq_u16(cm) < 64;
}
/* max top key / min bottom key of one block, excluding keys >= below (top) / <= above (bottom) */
static inline __attribute__((always_inline)) uint16_t top16(const uint16_t *cnt, int BLK, int blk, uint16_t below) {
    uint16x8_t bc = vaddq_u16(vsubq_u16(vld1q_u16(LANE8), vdupq_n_u16(1024)), vdupq_n_u16((uint16_t)(blk * BLK)));
    uint16x8_t m = vdupq_n_u16(0); const uint16x8_t g = vdupq_n_u16(below);
    for (int k = 0; k < BLK; k += 8) {
        uint16x8_t key = vornq_u16(vshlq_n_u16(vld1q_u16(cnt + blk * BLK + k), 10), bc);
        m = vmaxq_u16(m, vandq_u16(key, vcltq_u16(key, g)));
        bc = vaddq_u16(bc, vdupq_n_u16(8));
    }
    return vmaxvq_u16(m);
}
static inline __attribute__((always_inline)) uint16_t bot16(const uint16_t *cnt, int BLK, int blk, uint16_t above) {
    uint16x8_t bc = vaddq_u16(vsubq_u16(vld1q_u16(LANE8), vdupq_n_u16(1024)), vdupq_n_u16((uint16_t)(blk * BLK)));
    uint16x8_t m = vdupq_n_u16(0xFFFF); const uint16x8_t g = vdupq_n_u16(above);
    for (int k = 0; k < BLK; k += 8) {
        uint16x8_t key = vaddq_u16(vshlq_n_u16(vld1q_u16(cnt + blk * BLK + k), 10), bc);
        m = vminq_u16(m, vorrq_u16(key, vcleq_u16(key, g)));
        bc = vaddq_u16(bc, vdupq_n_u16(8));
    }
    return vminvq_u16(m);
}
static inline uint16_t vmax_n16(const uint16_t *a, int nb) {
    uint16x8_t m = vld1q_u16(a);
    for (int k = 8; k < nb; k += 8) m = vmaxq_u16(m, vld1q_u16(a + k));
    return vmaxvq_u16(m);
}
static inline uint16_t vmin_n16(const uint16_t *a, int nb) {
    uint16x8_t m = vld1q_u16(a);
    for (int k = 8; k < nb; k += 8) m = vminq_u16(m, vld1q_u16(a + k));
    return vminvq_u16(m);
}
static inline __attribute__((always_inline)) ans_t select16(const uint16_t *cnt, int BLK, uint16_t *bt, uint16_t *bb) {
    int nb = 1024 / BLK;
    uint64_t p1 = 1, p2 = 1;
    for (int r = 0; r < 3; r++) {
        uint16_t g = vmax_n16(bt, nb); uint32_t v = 1023u - (g & 1023u);
        p1 *= v;
        bt[v / BLK] = top16(cnt, BLK, (int)(v / BLK), g);
    }
    for (int r = 0; r < 3; r++) {
        uint16_t g = vmin_n16(bb, nb);
        if (g >= BOT16_ABSENT) { p2 = 0; break; }
        uint32_t v = g & 1023u;
        p2 *= v;
        bb[v / BLK] = bot16(cnt, BLK, (int)(v / BLK), g);
    }
    return (ans_t){ p1, p2 };
}
static inline __attribute__((always_inline)) ans_t finish16(int BLK) {
    uint16_t bt[64] __attribute__((aligned(16))), bb[64] __attribute__((aligned(16)));
    if (!summaries16(WIN, BLK, bt, bb)) return finish_raw();      /* some count >= 64 */
    ans_t a = select16(WIN, BLK, bt, bb);
    zero_window();
    return a;
}
static ans_t solve_v27(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw_asm(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    return finish16(16);
}
static ans_t solve_v28(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw_asm(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    return finish16(32);
}

/* ======================= run 4c: saturating guard, vector epilogue ======================= */
/* uqshl saturates: a count >= 64 gives the top key 0xFFFF, which the first selection round sees
   as its maximum; 0xFFFF is then treated as "overflow" and the 32-bit path is used (a genuine
   0xFFFF = count 63 at ID 0 also falls back, which is merely slower). No running max needed. */
static inline __attribute__((always_inline)) void summaries16s(const uint16_t *cnt, int BLK, uint16_t *bt, uint16_t *bb) {
    uint16x8_t bc = vsubq_u16(vld1q_u16(LANE8), vdupq_n_u16(1024));
    const uint16x8_t step = vdupq_n_u16(8);
    for (int blk = 0, v = 0; v < 1024; v += BLK, blk++) {
        uint16x8_t tmax = vdupq_n_u16(0), bmin = vdupq_n_u16(0xFFFF);
        for (int k = 0; k < BLK; k += 8) {
            uint16x8_t sh = vqshlq_n_u16(vld1q_u16(cnt + v + k), 10);
            tmax = vmaxq_u16(tmax, vornq_u16(sh, bc));
            bmin = vminq_u16(bmin, vaddq_u16(sh, bc));
            bc = vaddq_u16(bc, step);
        }
        bt[blk] = vmaxvq_u16(tmax); bb[blk] = vminvq_u16(bmin);
    }
}
static inline __attribute__((always_inline)) uint16_t top16s(const uint16_t *cnt, int BLK, int blk, uint16_t below) {
    uint16x8_t bc = vaddq_u16(vsubq_u16(vld1q_u16(LANE8), vdupq_n_u16(1024)), vdupq_n_u16((uint16_t)(blk * BLK)));
    uint16x8_t m = vdupq_n_u16(0); const uint16x8_t g = vdupq_n_u16(below);
    for (int k = 0; k < BLK; k += 8) {
        uint16x8_t key = vornq_u16(vqshlq_n_u16(vld1q_u16(cnt + blk * BLK + k), 10), bc);
        m = vmaxq_u16(m, vandq_u16(key, vcltq_u16(key, g)));
        bc = vaddq_u16(bc, vdupq_n_u16(8));
    }
    return vmaxvq_u16(m);
}
static inline __attribute__((always_inline)) uint16_t bot16s(const uint16_t *cnt, int BLK, int blk, uint16_t above) {
    uint16x8_t bc = vaddq_u16(vsubq_u16(vld1q_u16(LANE8), vdupq_n_u16(1024)), vdupq_n_u16((uint16_t)(blk * BLK)));
    uint16x8_t m = vdupq_n_u16(0xFFFF); const uint16x8_t g = vdupq_n_u16(above);
    for (int k = 0; k < BLK; k += 8) {
        uint16x8_t key = vaddq_u16(vqshlq_n_u16(vld1q_u16(cnt + blk * BLK + k), 10), bc);
        m = vminq_u16(m, vorrq_u16(key, vcleq_u16(key, g)));
        bc = vaddq_u16(bc, vdupq_n_u16(8));
    }
    return vminvq_u16(m);
}
/* returns 0 when the saturation flag shows up (some count >= 64) */
static inline __attribute__((always_inline)) int select16s(const uint16_t *cnt, int BLK, uint16_t *bt, uint16_t *bb, ans_t *out) {
    int nb = 1024 / BLK;
    uint64_t p1 = 1, p2 = 1;
    for (int r = 0; r < 3; r++) {
        uint16_t g = vmax_n16(bt, nb);
        if (r == 0 && g == 0xFFFF) return 0;
        uint32_t v = 1023u - (g & 1023u);
        p1 *= v;
        bt[v / BLK] = top16s(cnt, BLK, (int)(v / BLK), g);
    }
    for (int r = 0; r < 3; r++) {
        uint16_t g = vmin_n16(bb, nb);
        if (g >= BOT16_ABSENT) { p2 = 0; break; }
        uint32_t v = g & 1023u;
        p2 *= v;
        bb[v / BLK] = bot16s(cnt, BLK, (int)(v / BLK), g);
    }
    *out = (ans_t){ p1, p2 };
    return 1;
}
static inline __attribute__((always_inline)) ans_t finish16s(int BLK) {
    uint16_t bt[64] __attribute__((aligned(16))), bb[64] __attribute__((aligned(16)));
    summaries16s(WIN, BLK, bt, bb);
    ans_t a;
    if (!select16s(WIN, BLK, bt, bb, &a)) return finish_raw();
    zero_window();
    return a;
}
/* the asm counting loop handles an odd number of blocks (1 + 2k); an even count leaves one block,
   done here with the vector code instead of eight scalar records */
static int count_raw_asm2(const uint8_t *p, size_t n) {
    size_t nb = n / 32, nasm = nb ? ((nb - 1) | 1) : 0;
    if (nasm == nb || nb == 0) return count_raw_asm(p, n);
    if (!count_raw_asm(p, nasm * 32)) return 0;
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    const uint8_t *q = p + nasm * 32;
    uint8x16_t v0 = vld1q_u8(q), v1 = vld1q_u8(q + 16);
    uint8x16_t mx = vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv));
    if (vmaxvq_u8(vcgtq_u8(mx, lim))) return 0;
    const uint32x4_t z = vdupq_n_u32(0);
    uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
    uint16_t *T = TB;
    INC8(T, A, B);
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return 1;
}
static ans_t solve_v29(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw_asm2(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    return finish16s(32);
}
static ans_t solve_v30(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw_asm2(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    return finish16s(64);
}

/* v31: validation moved out of the counting loop. The raw-dot table is in bounds for ANY bytes
   (Pack16.raw_dot_bound), so counting first and validating after is memory-safe; a failed check
   clears the table and falls back. Counting loop: 38 uops per 8 IDs; the check: a light vector pass. */
#define ASM_PARSE_NV(R0, R1, R2, R3, R4, R5, R6, R7) \
    "ldp    q16, q17, [%[q]], #32\n" \
    "movi   v18.2d, #0\n" \
    "udot   v18.4s, v16.16b, %[w].16b\n" \
    "movi   v19.2d, #0\n" \
    "udot   v19.4s, v17.16b, %[w].16b\n" \
    "fmov   " R0 ", d18\n" \
    "mov    " R2 ", v18.d[1]\n" \
    "fmov   " R4 ", d19\n" \
    "mov    " R6 ", v19.d[1]\n" \
    "lsr    " R1 ", " R0 ", #32\n" \
    "lsr    " R3 ", " R2 ", #32\n" \
    "lsr    " R5 ", " R4 ", #32\n" \
    "lsr    " R7 ", " R6 ", #32\n"
static void count_raw_asm_nv(const uint8_t *p, size_t nblocks_odd) {
    const uint8x16_t w = vld1q_u8(KW);
    const uint8_t *q = p;
    size_t pairs = nblocks_odd / 2;
    if (nblocks_odd) __asm__ volatile(
        ASM_PARSE_NV("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        "cbz    %[it], 2f\n"
        "1:\n"
        ASM_PARSE_NV("x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25")
        ASM_INC("w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16")
        ASM_PARSE_NV("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        ASM_INC("w17", "x19", "w20", "x21", "w22", "x23", "w24", "x25")
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        ASM_INC("w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16")
        : [q] "+r"(q), [it] "+r"(pairs)
        : [w] "w"(w), [t] "r"(TB)
        : "v16", "v17", "v18", "v19", A_REGS, B_REGS, "x26", "x27", "memory", "cc");
}
static int valid_blocks(const uint8_t *p, size_t nb) {          /* every 32-byte block in format */
    const uint8x16_t pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t m0 = vdupq_n_u8(0), m1 = vdupq_n_u8(0);
    size_t b = 0;
    for (; b + 2 <= nb; b += 2) {                               /* 64 bytes per step, two chains */
        const uint8_t *q = p + 32 * b;
        m0 = vmaxq_u8(m0, vmaxq_u8(vsubq_u8(vld1q_u8(q), pv), vsubq_u8(vld1q_u8(q + 16), pv)));
        m1 = vmaxq_u8(m1, vmaxq_u8(vsubq_u8(vld1q_u8(q + 32), pv), vsubq_u8(vld1q_u8(q + 48), pv)));
    }
    if (b < nb) m0 = vmaxq_u8(m0, vmaxq_u8(vsubq_u8(vld1q_u8(p + 32 * b), pv), vsubq_u8(vld1q_u8(p + 32 * b + 16), pv)));
    return !vmaxvq_u8(vcgtq_u8(vmaxq_u8(m0, m1), lim));
}
static int count_v31(const uint8_t *p, size_t n) {
    size_t nb = n / 32, nasm = nb ? ((nb - 1) | 1) : 0;
    count_raw_asm_nv(p, nasm);
    if (nasm < nb) {                                            /* one block left: vector code */
        const uint8x16_t w = vld1q_u8(KW); const uint32x4_t z = vdupq_n_u32(0);
        const uint8_t *q = p + nasm * 32;
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, vld1q_u8(q), w)), B = vreinterpretq_u64_u32(vdotq_u32(z, vld1q_u8(q + 16), w));
        uint16_t *T = TB; INC8(T, A, B);
    }
    if (!valid_blocks(p, nb)) return 0;
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return 1;
}
static ans_t solve_v31(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_v31(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    return finish16s(32);
}

/* ======================= run 5: count-level block summaries ======================= */
/* v29's summaries spend 26 vector ops per 32-ID block building and reducing keys; they are bound
   by the 4 vector units (~208 cycles). Here a block is summarised by counts alone (12 ops):
     top    (max count << 5) | (31 - blk)       one umaxv over 32 of these gives the best count
     bottom (min present count - 1) << 5 | blk  and the earliest block holding it, which is the
                                                key order (count, then smaller ID) at block level
   (Day01/Blocked.lean: blockKey_max). Only the winning block is rescanned with v29's 16-bit keys;
   each block caches its best remaining key, so most rounds need one rescan. Counts must be below
   63 (keys below 0xFFFF); otherwise the 32-bit path is used. */
static inline __attribute__((always_inline)) void summaries_cnt(const uint16_t *cnt, uint32_t *bt, uint32_t *bb) {
    const uint16x8_t one = vdupq_n_u16(1);
    for (int blk = 0; blk < 32; blk++) {
        const uint16_t *q = cnt + 32 * blk;
        uint16x8_t c0 = vld1q_u16(q), c1 = vld1q_u16(q + 8), c2 = vld1q_u16(q + 16), c3 = vld1q_u16(q + 24);
        uint32_t mx = vmaxvq_u16(vmaxq_u16(vmaxq_u16(c0, c1), vmaxq_u16(c2, c3)));
        uint32_t mn = vminvq_u16(vminq_u16(vminq_u16(vsubq_u16(c0, one), vsubq_u16(c1, one)),
                                           vminq_u16(vsubq_u16(c2, one), vsubq_u16(c3, one))));
        bt[blk] = (mx << 5) | (uint32_t)(31 - blk);
        bb[blk] = (mn << 5) | (uint32_t)blk;
    }
}
static inline uint32_t vmax32x32(const uint32_t *a) {
    uint32x4_t m0 = vmaxq_u32(vld1q_u32(a), vld1q_u32(a + 4)), m1 = vmaxq_u32(vld1q_u32(a + 8), vld1q_u32(a + 12));
    uint32x4_t m2 = vmaxq_u32(vld1q_u32(a + 16), vld1q_u32(a + 20)), m3 = vmaxq_u32(vld1q_u32(a + 24), vld1q_u32(a + 28));
    return vmaxvq_u32(vmaxq_u32(vmaxq_u32(m0, m1), vmaxq_u32(m2, m3)));
}
static inline uint32_t vmin32x32(const uint32_t *a) {
    uint32x4_t m0 = vminq_u32(vld1q_u32(a), vld1q_u32(a + 4)), m1 = vminq_u32(vld1q_u32(a + 8), vld1q_u32(a + 12));
    uint32x4_t m2 = vminq_u32(vld1q_u32(a + 16), vld1q_u32(a + 20)), m3 = vminq_u32(vld1q_u32(a + 24), vld1q_u32(a + 28));
    return vminvq_u32(vminq_u32(vminq_u32(m0, m1), vminq_u32(m2, m3)));
}
/* unmasked bottom rescan (first visit of a block) */
static inline __attribute__((always_inline)) uint16_t bot16all(const uint16_t *cnt, int blk) {
    uint16x8_t bc = vaddq_u16(vsubq_u16(vld1q_u16(LANE8), vdupq_n_u16(1024)), vdupq_n_u16((uint16_t)(blk * 32)));
    uint16x8_t m = vdupq_n_u16(0xFFFF);
    for (int k = 0; k < 32; k += 8) {
        m = vminq_u16(m, vaddq_u16(vshlq_n_u16(vld1q_u16(cnt + blk * 32 + k), 10), bc));
        bc = vaddq_u16(bc, vdupq_n_u16(8));
    }
    return vminvq_u16(m);
}
static inline __attribute__((always_inline)) int select_cnt(const uint16_t *cnt, uint32_t *bt, uint32_t *bb, ans_t *out) {
    uint32_t kc[32], kb[32];                                    /* cached best remaining key per block */
    uint32_t vis = 0, visb = 0;                                 /* blocks with a valid cache */
    uint64_t p1 = 1, p2 = 1;
    for (int r = 0; r < 3; r++) {
        uint32_t g = vmax32x32(bt);
        if (r == 0 && (g >> 5) >= 63) return 0;                 /* a count >= 63: 32-bit path */
        int blk = 31 - (int)(g & 31);
        uint32_t k = (vis >> blk & 1) ? kc[blk] : top16s(cnt, 32, blk, 0xFFFF);
        p1 *= 1023u - (k & 1023u);
        uint32_t k2 = top16s(cnt, 32, blk, (uint16_t)k);        /* best key left in this block */
        kc[blk] = k2; vis |= 1u << blk;
        bt[blk] = ((k2 >> 10) << 5) | (uint32_t)(31 - blk);
    }
    for (int r = 0; r < 3; r++) {
        uint32_t g = vmin32x32(bb);
        if ((g >> 5) >= 63) { p2 = 0; break; }                  /* no present ID left */
        int blk = (int)(g & 31);
        uint32_t k = (visb >> blk & 1) ? kb[blk] : bot16all(cnt, blk);
        p2 *= k & 1023u;
        uint32_t k2 = bot16s(cnt, 32, blk, (uint16_t)k);
        kb[blk] = k2; visb |= 1u << blk;
        bb[blk] = ((k2 >> 10) << 5) | (uint32_t)blk;           /* absent keys >> 10 = 63 */
    }
    *out = (ans_t){ p1, p2 };
    return 1;
}
static ans_t solve_v32(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw_asm2(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    uint32_t bt[32] __attribute__((aligned(16))), bb[32] __attribute__((aligned(16)));
    summaries_cnt(WIN, bt, bb);
    ans_t a;
    if (!select_cnt(WIN, bt, bb, &a)) return finish_raw();
    zero_window();
    return a;
}

/* v33/v34: the top and bottom rounds are two independent dependency chains (each round waits for
   the previous rescan); running them in the same loop lets the core overlap them. The block
   update after the third pick is dropped (no fourth round reads it). */
static inline __attribute__((always_inline)) int select16i(const uint16_t *cnt, uint16_t *bt, uint16_t *bb, ans_t *out) {
    uint64_t p1 = 1, p2 = 1; int bdone = 0;
    for (int r = 0; r < 3; r++) {
        uint16_t g = vmax_n16(bt, 32);
        uint16_t h = vmin_n16(bb, 32);
        if (r == 0 && g == 0xFFFF) return 0;
        uint32_t v = 1023u - (g & 1023u), w = h & 1023u;
        p1 *= v;
        if (!bdone) { if (h >= BOT16_ABSENT) { p2 = 0; bdone = 1; } else p2 *= w; }
        if (r < 2) {
            bt[v / 32] = top16s(cnt, 32, (int)(v / 32), g);
            if (!bdone) bb[w / 32] = bot16s(cnt, 32, (int)(w / 32), h);
        }
    }
    *out = (ans_t){ p1, p2 };
    return 1;
}
static ans_t solve_v33(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw_asm2(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    uint16_t bt[64] __attribute__((aligned(16))), bb[64] __attribute__((aligned(16)));
    summaries16s(WIN, 32, bt, bb);
    ans_t a;
    if (!select16i(WIN, bt, bb, &a)) return finish_raw();
    zero_window();
    return a;
}
static inline __attribute__((always_inline)) int select_cnt_i(const uint16_t *cnt, uint32_t *bt, uint32_t *bb, ans_t *out) {
    uint32_t kc[32], kb[32], vis = 0, visb = 0;
    uint64_t p1 = 1, p2 = 1; int bdone = 0;
    for (int r = 0; r < 3; r++) {
        uint32_t g = vmax32x32(bt), h = vmin32x32(bb);
        if (r == 0 && (g >> 5) >= 63) return 0;
        int tb = 31 - (int)(g & 31), ub = (int)(h & 31);
        uint32_t k = (vis >> tb & 1) ? kc[tb] : top16s(cnt, 32, tb, 0xFFFF);
        p1 *= 1023u - (k & 1023u);
        uint32_t m = 0;
        if (!bdone) {
            if ((h >> 5) >= 63) { p2 = 0; bdone = 1; }
            else { m = (visb >> ub & 1) ? kb[ub] : bot16all(cnt, ub); p2 *= m & 1023u; }
        }
        if (r < 2) {
            uint32_t k2 = top16s(cnt, 32, tb, (uint16_t)k);
            kc[tb] = k2; vis |= 1u << tb; bt[tb] = ((k2 >> 10) << 5) | (uint32_t)(31 - tb);
            if (!bdone) {
                uint32_t m2 = bot16s(cnt, 32, ub, (uint16_t)m);
                kb[ub] = m2; visb |= 1u << ub; bb[ub] = ((m2 >> 10) << 5) | (uint32_t)ub;
            }
        }
    }
    *out = (ans_t){ p1, p2 };
    return 1;
}
static ans_t solve_v34(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw_asm2(p, n)) { memset(TB, 0, sizeof TB); return solve_general(p, n); }
    uint32_t bt[32] __attribute__((aligned(16))), bb[32] __attribute__((aligned(16)));
    summaries_cnt(WIN, bt, bb);
    ans_t a;
    if (!select_cnt_i(WIN, bt, bb, &a)) return finish_raw();
    zero_window();
    return a;
}

/* ======================= run 6: byte counters, candidate blocks ======================= */
/* v35. (1) Byte counters in the raw-dot table: the window is 1 KB, halving zeroing and summary
   loads. Overflow is caught by a sum identity: the table holds c_v mod 256, so the window's total
   equals the number of records exactly when no counter wrapped (Day01/Cand.lean: sum_mod_eq);
   otherwise the input is recounted on the 16-bit path. (2) The blocks holding the three best keys
   are the three best blocks by (max count, earlier block) (Cand.top3_in_top3_blocks; the whole
   algorithm, blocks then candidates, is proved correct in Day01/CandModel.lean: modelCand_spec,
   modelCand_input, and network_eq_pick for the merge networks of v48-v52), so the
   selection picks 3 blocks and then the top 3 of their 96 IDs. Inside those 96 the position needs
   7 bits: keys (c << 7) | (127 - pos) fit 16 bits for any byte count (one ushll #7 and an orr),
   so the counts-below-63 guard is gone. Bottom side alike with (c << 7) + pos - 128 (mod 2^16):
   absent IDs land at >= 65408. */
static uint8_t TB8[RAW_SIZE] __attribute__((aligned(64)));
static uint8_t *const WIN8 = TB8 + RAW_BIAS;                /* 5328 = 333 * 16: aligned */

#define ASM8_LO(Wr, T) "ldrb   " T ", [%[t], " Wr ", uxtw]\nadd    " T ", " T ", #1\nstrb   " T ", [%[t], " Wr ", uxtw]\n"
#define ASM8_HI(Xr, T) "ldrb   " T ", [%[t], " Xr "]\nadd    " T ", " T ", #1\nstrb   " T ", [%[t], " Xr "]\n"
#define ASM8_INC(W0, X1, W2, X3, W4, X5, W6, X7) \
    ASM8_LO(W0, "w26") ASM8_HI(X1, "w27") ASM8_LO(W2, "w26") ASM8_HI(X3, "w27") \
    ASM8_LO(W4, "w26") ASM8_HI(X5, "w27") ASM8_LO(W6, "w26") ASM8_HI(X7, "w27")
static int count_raw8_asm(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = nb ? ((nb - 1) | 1) : 0;
    const uint8_t *q = p;
    size_t pairs = nasm / 2;
    if (nasm) __asm__ volatile(
        ASM_PARSE("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        "cbz    %[it], 2f\n"
        "1:\n"
        ASM_PARSE("x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25")
        ASM8_INC("w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16")
        ASM_PARSE("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        ASM8_INC("w17", "x19", "w20", "x21", "w22", "x23", "w24", "x25")
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        ASM8_INC("w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16")
        : [q] "+r"(q), [it] "+r"(pairs), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TB8)
        : "v16", "v17", "v18", "v19", A_REGS, B_REGS, "x26", "x27", "memory", "cc");
    if (nasm < nb) {                                            /* last block: vector code */
        const uint8_t *r = p + nasm * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        const uint32x4_t z = vdupq_n_u32(0);
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        uint8_t *T = TB8; INC8(T, A, B);
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN8[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
/* per 32-ID block: (max count << 5) | (31 - blk), (min present count - 1) << 5 | blk; returns the
   window total (for the sum identity) */
static inline __attribute__((always_inline)) uint32_t summaries8(uint16_t *bt, uint16_t *bb) {
    const uint8x16_t one = vdupq_n_u8(1);
    uint16x8_t acc = vdupq_n_u16(0);
    for (int blk = 0; blk < 32; blk++) {
        uint8x16_t x0 = vld1q_u8(WIN8 + 32 * blk), x1 = vld1q_u8(WIN8 + 32 * blk + 16);
        uint32_t mx = vmaxvq_u8(vmaxq_u8(x0, x1));
        uint32_t mn = vminvq_u8(vminq_u8(vsubq_u8(x0, one), vsubq_u8(x1, one)));
        acc = vpadalq_u8(acc, x0); acc = vpadalq_u8(acc, x1);
        bt[blk] = (uint16_t)((mx << 5) | (uint32_t)(31 - blk));
        bb[blk] = (uint16_t)((mn << 5) | (uint32_t)blk);
    }
    return vaddlvq_u16(acc);
}
/* the three largest / smallest of 32 distinct u16 */
static inline __attribute__((always_inline)) void max3_32(const uint16_t *a, uint16_t *m) {
    uint16x8_t a0 = vld1q_u16(a), a1 = vld1q_u16(a + 8), a2 = vld1q_u16(a + 16), a3 = vld1q_u16(a + 24);
    uint16_t g = vmaxvq_u16(vmaxq_u16(vmaxq_u16(a0, a1), vmaxq_u16(a2, a3))); m[0] = g;
    for (int r = 1; r < 3; r++) {
        uint16x8_t G = vdupq_n_u16(g);
        g = vmaxvq_u16(vmaxq_u16(vmaxq_u16(vandq_u16(a0, vcltq_u16(a0, G)), vandq_u16(a1, vcltq_u16(a1, G))),
                                 vmaxq_u16(vandq_u16(a2, vcltq_u16(a2, G)), vandq_u16(a3, vcltq_u16(a3, G)))));
        m[r] = g;
    }
}
static inline __attribute__((always_inline)) void min3_32(const uint16_t *a, uint16_t *m) {
    uint16x8_t a0 = vld1q_u16(a), a1 = vld1q_u16(a + 8), a2 = vld1q_u16(a + 16), a3 = vld1q_u16(a + 24);
    uint16_t g = vminvq_u16(vminq_u16(vminq_u16(a0, a1), vminq_u16(a2, a3))); m[0] = g;
    for (int r = 1; r < 3; r++) {
        uint16x8_t G = vdupq_n_u16(g);
        g = vminvq_u16(vminq_u16(vminq_u16(vorrq_u16(a0, vcleq_u16(a0, G)), vorrq_u16(a1, vcleq_u16(a1, G))),
                                 vminq_u16(vorrq_u16(a2, vcleq_u16(a2, G)), vorrq_u16(a3, vcleq_u16(a3, G)))));
        m[r] = g;
    }
}
static const uint16_t POS96[96] __attribute__((aligned(16))) = {
     0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
    32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,
    64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95};
static inline void sort3(int *b) {
    int t; if (b[0] > b[1]) { t = b[0]; b[0] = b[1]; b[1] = t; }
    if (b[1] > b[2]) { t = b[1]; b[1] = b[2]; b[2] = t; }
    if (b[0] > b[1]) { t = b[0]; b[0] = b[1]; b[1] = t; }
}
/* counts of the 3 candidate blocks (in block order) shifted by 7, as 12 u16 vectors */
static inline __attribute__((always_inline)) void cand_shifted(const int *sb, uint16x8_t *S) {
    for (int j = 0; j < 3; j++) {
        uint8x16_t x0 = vld1q_u8(WIN8 + 32 * sb[j]), x1 = vld1q_u8(WIN8 + 32 * sb[j] + 16);
        S[4*j]     = vshll_n_u8(vget_low_u8(x0), 7); S[4*j + 1] = vshll_high_n_u8(x0, 7);
        S[4*j + 2] = vshll_n_u8(vget_low_u8(x1), 7); S[4*j + 3] = vshll_high_n_u8(x1, 7);
    }
}
static inline __attribute__((always_inline)) uint32_t pos_to_id(const int *sb, uint32_t pos) { return (uint32_t)sb[pos >> 5] * 32 + (pos & 31); }

static inline __attribute__((always_inline)) ans_t select_cand(const uint16_t *bt, const uint16_t *bb) {
    uint16_t mt[3], mb[3];
    max3_32(bt, mt); min3_32(bb, mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3(st); sort3(sbb);
    uint16x8_t T[12], B[12];
    cand_shifted(st, T); cand_shifted(sbb, B);
    const uint16x8_t c127 = vdupq_n_u16(127), c128 = vdupq_n_u16(128);
    for (int k = 0; k < 12; k++) {
        uint16x8_t pos = vld1q_u16(POS96 + 8 * k);
        T[k] = vorrq_u16(T[k], vsubq_u16(c127, pos));               /* (c << 7) | (127 - pos) */
        B[k] = vaddq_u16(B[k], vsubq_u16(pos, c128));               /* (c << 7) + pos - 128   */
    }
    uint64_t p1 = 1, p2 = 1;
    uint16_t gt = 0xFFFF, gb = 0; int bdone = 0;
    for (int r = 0; r < 3; r++) {                               /* top and bottom interleaved */
        uint16x8_t Gt = vdupq_n_u16(gt), Gb = vdupq_n_u16(gb);
        uint16x8_t mt0 = vdupq_n_u16(0), mb0 = vdupq_n_u16(0xFFFF);
        for (int k = 0; k < 12; k++) {
            mt0 = vmaxq_u16(mt0, r ? vandq_u16(T[k], vcltq_u16(T[k], Gt)) : T[k]);
            mb0 = vminq_u16(mb0, r ? vorrq_u16(B[k], vcleq_u16(B[k], Gb)) : B[k]);
        }
        gt = vmaxvq_u16(mt0); gb = vminvq_u16(mb0);
        p1 *= pos_to_id(st, 127u - (gt & 127u));
        if (!bdone) { if (gb >= 65408) { p2 = 0; bdone = 1; } else p2 *= pos_to_id(sbb, gb & 127u); }
    }
    return (ans_t){ p1, p2 };
}
static inline void zero_window8(void) {
    const uint8x16_t z = vdupq_n_u8(0);
    for (int v = 0; v < 1024; v += 32) { vst1q_u8(WIN8 + v, z); vst1q_u8(WIN8 + v + 16, z); }
}
static ans_t solve_v35(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_asm(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16_t bt[32] __attribute__((aligned(16))), bb[32] __attribute__((aligned(16)));
    if (summaries8(bt, bb) != n / 4) { zero_window8(); return solve_v33(p, n); }   /* a count >= 256 */
    ans_t a = select_cand(bt, bb);
    zero_window8();
    return a;
}

/* v36: v35's summaries without per-block reductions. umaxp/uminp trees transpose-reduce the 32
   block vectors (16 byte lanes each) into two vectors whose lane j is block j's max (min);
   lanes come out in block order (level 4 of the tree). The packed block keys are built in
   registers (ushll #5, orr). Four independent accumulators carry the sum identity. */
static const uint16_t BLK31[32] __attribute__((aligned(16))) = {
    31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0};
static const uint16_t BLK0[32] __attribute__((aligned(16))) = {
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31};
static inline __attribute__((always_inline)) uint32_t summaries8t(uint16x8_t *BT, uint16x8_t *BB) {
    const uint8x16_t one = vdupq_n_u8(1);
    uint16x8_t acc0 = vdupq_n_u16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    uint8x16_t MX[32], MN[32];
    for (int blk = 0; blk < 32; blk += 2) {
        uint8x16_t x0 = vld1q_u8(WIN8 + 32 * blk), x1 = vld1q_u8(WIN8 + 32 * blk + 16);
        uint8x16_t y0 = vld1q_u8(WIN8 + 32 * blk + 32), y1 = vld1q_u8(WIN8 + 32 * blk + 48);
        MX[blk] = vmaxq_u8(x0, x1); MX[blk + 1] = vmaxq_u8(y0, y1);
        MN[blk] = vminq_u8(vsubq_u8(x0, one), vsubq_u8(x1, one));
        MN[blk + 1] = vminq_u8(vsubq_u8(y0, one), vsubq_u8(y1, one));
        acc0 = vpadalq_u8(acc0, x0); acc1 = vpadalq_u8(acc1, x1);
        acc2 = vpadalq_u8(acc2, y0); acc3 = vpadalq_u8(acc3, y1);
    }
    for (int w = 16; w >= 2; w /= 2)                             /* 16 + 8 + 4 + 2 pairwise steps */
        for (int i = 0; i < w; i++) { MX[i] = vpmaxq_u8(MX[2 * i], MX[2 * i + 1]); MN[i] = vpminq_u8(MN[2 * i], MN[2 * i + 1]); }
    /* MX[0] lane j = max of block j (j < 16), MX[1] lane j = block 16 + j */
    for (int h = 0; h < 2; h++) {
        BT[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(MX[h]), 5), vld1q_u16(BLK31 + 16 * h));
        BT[2*h + 1] = vorrq_u16(vshll_high_n_u8(MX[h], 5), vld1q_u16(BLK31 + 16 * h + 8));
        BB[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(MN[h]), 5), vld1q_u16(BLK0 + 16 * h));
        BB[2*h + 1] = vorrq_u16(vshll_high_n_u8(MN[h], 5), vld1q_u16(BLK0 + 16 * h + 8));
    }
    return vaddlvq_u16(vaddq_u16(vaddq_u16(acc0, acc1), vaddq_u16(acc2, acc3)));
}
static inline __attribute__((always_inline)) ans_t select_cand_v(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t bt[32] __attribute__((aligned(16))), bb[32] __attribute__((aligned(16)));
    for (int k = 0; k < 4; k++) { vst1q_u16(bt + 8 * k, BT[k]); vst1q_u16(bb + 8 * k, BB[k]); }
    return select_cand(bt, bb);
}
static ans_t solve_v36(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_asm(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8t(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    ans_t a = select_cand_v(BT, BB);
    zero_window8();
    return a;
}

/* v37: v36, the window zeroed as soon as the 6 candidate blocks are in registers (the stores then
   overlap the selection's serial latency), and the sum identity taken with udot against ones */
static inline __attribute__((always_inline)) uint32_t summaries8u(uint16x8_t *BT, uint16x8_t *BB) {
    const uint8x16_t one = vdupq_n_u8(1);
    uint32x4_t acc0 = vdupq_n_u32(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    uint8x16_t MX[32], MN[32];
    for (int blk = 0; blk < 32; blk += 2) {
        uint8x16_t x0 = vld1q_u8(WIN8 + 32 * blk), x1 = vld1q_u8(WIN8 + 32 * blk + 16);
        uint8x16_t y0 = vld1q_u8(WIN8 + 32 * blk + 32), y1 = vld1q_u8(WIN8 + 32 * blk + 48);
        MX[blk] = vmaxq_u8(x0, x1); MX[blk + 1] = vmaxq_u8(y0, y1);
        MN[blk] = vminq_u8(vsubq_u8(x0, one), vsubq_u8(x1, one));
        MN[blk + 1] = vminq_u8(vsubq_u8(y0, one), vsubq_u8(y1, one));
        acc0 = vdotq_u32(acc0, x0, one); acc1 = vdotq_u32(acc1, x1, one);
        acc2 = vdotq_u32(acc2, y0, one); acc3 = vdotq_u32(acc3, y1, one);
    }
    for (int w = 16; w >= 2; w /= 2)
        for (int i = 0; i < w; i++) { MX[i] = vpmaxq_u8(MX[2 * i], MX[2 * i + 1]); MN[i] = vpminq_u8(MN[2 * i], MN[2 * i + 1]); }
    for (int h = 0; h < 2; h++) {
        BT[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(MX[h]), 5), vld1q_u16(BLK31 + 16 * h));
        BT[2*h + 1] = vorrq_u16(vshll_high_n_u8(MX[h], 5), vld1q_u16(BLK31 + 16 * h + 8));
        BB[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(MN[h]), 5), vld1q_u16(BLK0 + 16 * h));
        BB[2*h + 1] = vorrq_u16(vshll_high_n_u8(MN[h], 5), vld1q_u16(BLK0 + 16 * h + 8));
    }
    return vaddvq_u32(vaddq_u32(vaddq_u32(acc0, acc1), vaddq_u32(acc2, acc3)));
}
static inline __attribute__((always_inline)) void max3_v(const uint16x8_t *A, uint16_t *m) {
    uint16_t g = vmaxvq_u16(vmaxq_u16(vmaxq_u16(A[0], A[1]), vmaxq_u16(A[2], A[3]))); m[0] = g;
    for (int r = 1; r < 3; r++) {
        uint16x8_t G = vdupq_n_u16(g);
        g = vmaxvq_u16(vmaxq_u16(vmaxq_u16(vandq_u16(A[0], vcltq_u16(A[0], G)), vandq_u16(A[1], vcltq_u16(A[1], G))),
                                 vmaxq_u16(vandq_u16(A[2], vcltq_u16(A[2], G)), vandq_u16(A[3], vcltq_u16(A[3], G)))));
        m[r] = g;
    }
}
static inline __attribute__((always_inline)) void min3_v(const uint16x8_t *A, uint16_t *m) {
    uint16_t g = vminvq_u16(vminq_u16(vminq_u16(A[0], A[1]), vminq_u16(A[2], A[3]))); m[0] = g;
    for (int r = 1; r < 3; r++) {
        uint16x8_t G = vdupq_n_u16(g);
        g = vminvq_u16(vminq_u16(vminq_u16(vorrq_u16(A[0], vcleq_u16(A[0], G)), vorrq_u16(A[1], vcleq_u16(A[1], G))),
                                 vminq_u16(vorrq_u16(A[2], vcleq_u16(A[2], G)), vorrq_u16(A[3], vcleq_u16(A[3], G)))));
        m[r] = g;
    }
}
static inline __attribute__((always_inline)) ans_t select_cand_z(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    max3_v(BT, mt); min3_v(BB, mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3(st); sort3(sbb);
    uint16x8_t T[12], B[12];
    cand_shifted(st, T); cand_shifted(sbb, B);
    __asm__ volatile("" ::: "memory");                          /* candidate loads before the zeroing */
    zero_window8();
    const uint16x8_t c127 = vdupq_n_u16(127), c128 = vdupq_n_u16(128);
    for (int k = 0; k < 12; k++) {
        uint16x8_t pos = vld1q_u16(POS96 + 8 * k);
        T[k] = vorrq_u16(T[k], vsubq_u16(c127, pos));
        B[k] = vaddq_u16(B[k], vsubq_u16(pos, c128));
    }
    uint64_t p1 = 1, p2 = 1;
    uint16_t gt = 0xFFFF, gb = 0; int bdone = 0;
    for (int r = 0; r < 3; r++) {
        uint16x8_t Gt = vdupq_n_u16(gt), Gb = vdupq_n_u16(gb);
        uint16x8_t mt0 = vdupq_n_u16(0), mb0 = vdupq_n_u16(0xFFFF);
        for (int k = 0; k < 12; k++) {
            mt0 = vmaxq_u16(mt0, r ? vandq_u16(T[k], vcltq_u16(T[k], Gt)) : T[k]);
            mb0 = vminq_u16(mb0, r ? vorrq_u16(B[k], vcleq_u16(B[k], Gb)) : B[k]);
        }
        gt = vmaxvq_u16(mt0); gb = vminvq_u16(mb0);
        p1 *= pos_to_id(st, 127u - (gt & 127u));
        if (!bdone) { if (gb >= 65408) { p2 = 0; bdone = 1; } else p2 *= pos_to_id(sbb, gb & 127u); }
    }
    return (ans_t){ p1, p2 };
}
static ans_t solve_v37(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_asm(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8u(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_cand_z(BT, BB);                               /* zeroes the window itself */
}

/* v38: v36 with the transpose-reduction streamed (each group of 4 blocks is reduced at once, so
   only a few partial vectors are live and nothing spills), and the candidate rounds run as two
   independent 6-vector chains whose results are merged */
#define BLK4(b, ZX, ZN) do { \
    const uint8_t *q_ = WIN8 + 32 * (b); \
    uint8x16_t a0 = vld1q_u8(q_), a1 = vld1q_u8(q_ + 16), b0 = vld1q_u8(q_ + 32), b1 = vld1q_u8(q_ + 48); \
    uint8x16_t c0 = vld1q_u8(q_ + 64), c1 = vld1q_u8(q_ + 80), d0 = vld1q_u8(q_ + 96), d1 = vld1q_u8(q_ + 112); \
    acc0 = vpadalq_u8(acc0, a0); acc1 = vpadalq_u8(acc1, a1); acc2 = vpadalq_u8(acc2, b0); acc3 = vpadalq_u8(acc3, b1); \
    acc0 = vpadalq_u8(acc0, c0); acc1 = vpadalq_u8(acc1, c1); acc2 = vpadalq_u8(acc2, d0); acc3 = vpadalq_u8(acc3, d1); \
    ZX = vpmaxq_u8(vpmaxq_u8(vmaxq_u8(a0, a1), vmaxq_u8(b0, b1)), vpmaxq_u8(vmaxq_u8(c0, c1), vmaxq_u8(d0, d1))); \
    ZN = vpminq_u8(vpminq_u8(vminq_u8(vsubq_u8(a0, one), vsubq_u8(a1, one)), vminq_u8(vsubq_u8(b0, one), vsubq_u8(b1, one))), \
                   vpminq_u8(vminq_u8(vsubq_u8(c0, one), vsubq_u8(c1, one)), vminq_u8(vsubq_u8(d0, one), vsubq_u8(d1, one)))); \
} while (0)
static inline __attribute__((always_inline)) uint32_t summaries8s(uint16x8_t *BT, uint16x8_t *BB) {
    const uint8x16_t one = vdupq_n_u8(1);
    uint16x8_t acc0 = vdupq_n_u16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    for (int h = 0; h < 2; h++) {
        uint8x16_t z0, z1, z2, z3, n0, n1, n2, n3;
        BLK4(16 * h + 0, z0, n0); BLK4(16 * h + 4, z1, n1); BLK4(16 * h + 8, z2, n2); BLK4(16 * h + 12, z3, n3);
        uint8x16_t VX = vpmaxq_u8(vpmaxq_u8(z0, z1), vpmaxq_u8(z2, z3));
        uint8x16_t VN = vpminq_u8(vpminq_u8(n0, n1), vpminq_u8(n2, n3));
        BT[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VX), 5), vld1q_u16(BLK31 + 16 * h));
        BT[2*h + 1] = vorrq_u16(vshll_high_n_u8(VX, 5), vld1q_u16(BLK31 + 16 * h + 8));
        BB[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VN), 5), vld1q_u16(BLK0 + 16 * h));
        BB[2*h + 1] = vorrq_u16(vshll_high_n_u8(VN, 5), vld1q_u16(BLK0 + 16 * h + 8));
    }
    return vaddlvq_u16(vaddq_u16(vaddq_u16(acc0, acc1), vaddq_u16(acc2, acc3)));
}
static ans_t solve_v38(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_asm(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_cand_z(BT, BB);
}

/* v39/v40: counting-loop scheduling variants of v38 (byte table).
   v39: the increments of the pending block come before the next parse in program order.
   v40: the parse is split in halves interleaved with the increments (finer mixing of the vector,
        integer and load/store work within the 8-wide window). */
static int count_raw8_asm_v39(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = nb ? ((nb - 1) | 1) : 0;
    const uint8_t *q = p;
    size_t pairs = nasm / 2;
    if (nasm) __asm__ volatile(
        ASM_PARSE("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        "cbz    %[it], 2f\n"
        "1:\n"
        ASM8_INC("w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16")
        ASM_PARSE("x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25")
        ASM8_INC("w17", "x19", "w20", "x21", "w22", "x23", "w24", "x25")
        ASM_PARSE("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        ASM8_INC("w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16")
        : [q] "+r"(q), [it] "+r"(pairs), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TB8)
        : "v16", "v17", "v18", "v19", A_REGS, B_REGS, "x26", "x27", "memory", "cc");
    if (nasm < nb) {
        const uint8_t *r = p + nasm * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        const uint32x4_t z = vdupq_n_u32(0);
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        uint8_t *T = TB8; INC8(T, A, B);
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN8[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
/* parse halves: first the loads, dots and format check, then the lane moves and shifts */
#define PARSE_A \
    "ldp    q16, q17, [%[q]], #32\n" \
    "movi   v18.2d, #0\n" \
    "udot   v18.4s, v16.16b, %[w].16b\n" \
    "movi   v19.2d, #0\n" \
    "udot   v19.4s, v17.16b, %[w].16b\n" \
    "sub    v16.16b, v16.16b, %[pv].16b\n" \
    "sub    v17.16b, v17.16b, %[pv].16b\n" \
    "umax   v16.16b, v16.16b, v17.16b\n" \
    "umax   %[mx].16b, %[mx].16b, v16.16b\n"
#define PARSE_B(R0, R1, R2, R3, R4, R5, R6, R7) \
    "fmov   " R0 ", d18\n" "mov    " R2 ", v18.d[1]\n" "fmov   " R4 ", d19\n" "mov    " R6 ", v19.d[1]\n" \
    "lsr    " R1 ", " R0 ", #32\n" "lsr    " R3 ", " R2 ", #32\n" "lsr    " R5 ", " R4 ", #32\n" "lsr    " R7 ", " R6 ", #32\n"
#define INC8_FIRST(W0, X1, W2, X3) ASM8_LO(W0, "w26") ASM8_HI(X1, "w27") ASM8_LO(W2, "w26") ASM8_HI(X3, "w27")
#define INC8_SECOND(W4, X5, W6, X7) ASM8_LO(W4, "w26") ASM8_HI(X5, "w27") ASM8_LO(W6, "w26") ASM8_HI(X7, "w27")
static int count_raw8_asm_v40(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = nb ? ((nb - 1) | 1) : 0;
    const uint8_t *q = p;
    size_t pairs = nasm / 2;
    if (nasm) __asm__ volatile(
        PARSE_A PARSE_B("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        "cbz    %[it], 2f\n"
        "1:\n"
        PARSE_A
        INC8_FIRST("w9", "x10", "w11", "x12")
        PARSE_B("x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25")
        INC8_SECOND("w13", "x14", "w15", "x16")
        PARSE_A
        INC8_FIRST("w17", "x19", "w20", "x21")
        PARSE_B("x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16")
        INC8_SECOND("w22", "x23", "w24", "x25")
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        ASM8_INC("w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16")
        : [q] "+r"(q), [it] "+r"(pairs), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TB8)
        : "v16", "v17", "v18", "v19", A_REGS, B_REGS, "x26", "x27", "memory", "cc");
    if (nasm < nb) {
        const uint8_t *r = p + nasm * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        const uint32x4_t z = vdupq_n_u32(0);
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        uint8_t *T = TB8; INC8(T, A, B);
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN8[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
static ans_t solve_v39(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_asm_v39(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_cand_z(BT, BB);
}
static ans_t solve_v40(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_asm_v40(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_cand_z(BT, BB);
}

/* v41: three-stage counting pipeline (parse block k+2 before incrementing block k): three ID
   register sets A x9-x16, B x17/x19-x25, C x1-x8, one temporary (w26) for every increment */
#define ASM8_LO1(Wr) "ldrb   w26, [%[t], " Wr ", uxtw]\nadd    w26, w26, #1\nstrb   w26, [%[t], " Wr ", uxtw]\n"
#define ASM8_HI1(Xr) "ldrb   w26, [%[t], " Xr "]\nadd    w26, w26, #1\nstrb   w26, [%[t], " Xr "]\n"
#define ASM8_INC1(W0, X1, W2, X3, W4, X5, W6, X7) \
    ASM8_LO1(W0) ASM8_HI1(X1) ASM8_LO1(W2) ASM8_HI1(X3) ASM8_LO1(W4) ASM8_HI1(X5) ASM8_LO1(W6) ASM8_HI1(X7)
#define CALL8(m, ...) m(__VA_ARGS__)
#define PA "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16"
#define PB "x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25"
#define PC "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8"
#define IA "w9", "x10", "w11", "x12", "w13", "x14", "w15", "x16"
#define IB "w17", "x19", "w20", "x21", "w22", "x23", "w24", "x25"
#define IC "w1", "x2", "w3", "x4", "w5", "x6", "w7", "x8"
static int count_raw8_asm3(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = 0;
    if (nb >= 2) nasm = nb - ((nb - 2) % 3);                    /* 2 + 3k blocks in asm */
    const uint8_t *q = p;
    size_t trips = nasm >= 2 ? (nasm - 2) / 3 : 0;
    if (nasm) __asm__ volatile(
        CALL8(ASM_PARSE, PA)
        CALL8(ASM_PARSE, PB)
        "cbz    %[it], 2f\n"
        "1:\n"
        CALL8(ASM_PARSE, PC)
        CALL8(ASM8_INC1, IA)
        CALL8(ASM_PARSE, PA)
        CALL8(ASM8_INC1, IB)
        CALL8(ASM_PARSE, PB)
        CALL8(ASM8_INC1, IC)
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        CALL8(ASM8_INC1, IA)
        CALL8(ASM8_INC1, IB)
        : [q] "+r"(q), [it] "+r"(trips), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TB8)
        : "v16", "v17", "v18", "v19", A_REGS, B_REGS, "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x26", "memory", "cc");
    const uint32x4_t z = vdupq_n_u32(0);
    for (size_t b = nasm; b < nb; b++) {                        /* at most 2 blocks: vector code */
        const uint8_t *r = p + b * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        uint8_t *T = TB8; INC8(T, A, B);
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN8[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
static ans_t solve_v41(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_asm3(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_cand_z(BT, BB);
}

/* v42/v43: deeper counting pipelines, generated (01/perf/tools/gen_pipeline.py logic inlined):
   each stage keeps only the four 64-bit ID pairs; the split of a pair (lsr #32) happens in the
   increment stage. v42 parses 3 blocks ahead (4 stages), v43 4 blocks ahead (5 stages). */
static int count_raw8_p4(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = 0;
    if (nb >= 3) nasm = nb - ((nb - 3) % 4);              /* 3 + 4k blocks in asm */
    const uint8_t *q = p;
    size_t trips = nasm >= 3 ? (nasm - 3) / 4 : 0;
    if (nasm) __asm__ volatile(
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x17, d18\n"
        "mov    x19, v18.d[1]\n"
        "fmov   x20, d19\n"
        "mov    x21, v19.d[1]\n"
        "cbz    %[it], 2f\n"
        "1:\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x22, d18\n"
        "mov    x23, v18.d[1]\n"
        "fmov   x24, d19\n"
        "mov    x25, v19.d[1]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "lsr    x27, x17, #32\n"
        "ldrb   w26, [%[t], w17, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w17, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x19, #32\n"
        "ldrb   w26, [%[t], w19, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w19, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x20, #32\n"
        "ldrb   w26, [%[t], w20, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w20, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x21, #32\n"
        "ldrb   w26, [%[t], w21, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w21, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x17, d18\n"
        "mov    x19, v18.d[1]\n"
        "fmov   x20, d19\n"
        "mov    x21, v19.d[1]\n"
        "lsr    x27, x22, #32\n"
        "ldrb   w26, [%[t], w22, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w22, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x23, #32\n"
        "ldrb   w26, [%[t], w23, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w23, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x24, #32\n"
        "ldrb   w26, [%[t], w24, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w24, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x25, #32\n"
        "ldrb   w26, [%[t], w25, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w25, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x17, #32\n"
        "ldrb   w26, [%[t], w17, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w17, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x19, #32\n"
        "ldrb   w26, [%[t], w19, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w19, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x20, #32\n"
        "ldrb   w26, [%[t], w20, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w20, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x21, #32\n"
        "ldrb   w26, [%[t], w21, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w21, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        : [q] "+r"(q), [it] "+r"(trips), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TB8)
        : "v16", "v17", "v18", "v19", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "memory", "cc");
    const uint32x4_t z = vdupq_n_u32(0);
    for (size_t b = nasm; b < nb; b++) {
        const uint8_t *r = p + b * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        uint8_t *T = TB8; INC8(T, A, B);
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN8[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
static int count_raw8_p5(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = 0;
    if (nb >= 4) nasm = nb - ((nb - 4) % 5);              /* 4 + 5k blocks in asm */
    const uint8_t *q = p;
    size_t trips = nasm >= 4 ? (nasm - 4) / 5 : 0;
    if (nasm) __asm__ volatile(
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x1, d18\n"
        "mov    x2, v18.d[1]\n"
        "fmov   x3, d19\n"
        "mov    x4, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x5, d18\n"
        "mov    x6, v18.d[1]\n"
        "fmov   x7, d19\n"
        "mov    x8, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "cbz    %[it], 2f\n"
        "1:\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x17, d18\n"
        "mov    x19, v18.d[1]\n"
        "fmov   x20, d19\n"
        "mov    x21, v19.d[1]\n"
        "lsr    x27, x1, #32\n"
        "ldrb   w26, [%[t], w1, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w1, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x2, #32\n"
        "ldrb   w26, [%[t], w2, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w2, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x3, #32\n"
        "ldrb   w26, [%[t], w3, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w3, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x4, #32\n"
        "ldrb   w26, [%[t], w4, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w4, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x1, d18\n"
        "mov    x2, v18.d[1]\n"
        "fmov   x3, d19\n"
        "mov    x4, v19.d[1]\n"
        "lsr    x27, x5, #32\n"
        "ldrb   w26, [%[t], w5, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w5, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x6, #32\n"
        "ldrb   w26, [%[t], w6, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w6, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x7, #32\n"
        "ldrb   w26, [%[t], w7, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w7, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x8, #32\n"
        "ldrb   w26, [%[t], w8, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w8, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x5, d18\n"
        "mov    x6, v18.d[1]\n"
        "fmov   x7, d19\n"
        "mov    x8, v19.d[1]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "lsr    x27, x17, #32\n"
        "ldrb   w26, [%[t], w17, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w17, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x19, #32\n"
        "ldrb   w26, [%[t], w19, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w19, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x20, #32\n"
        "ldrb   w26, [%[t], w20, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w20, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x21, #32\n"
        "ldrb   w26, [%[t], w21, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w21, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        "lsr    x27, x1, #32\n"
        "ldrb   w26, [%[t], w1, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w1, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x2, #32\n"
        "ldrb   w26, [%[t], w2, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w2, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x3, #32\n"
        "ldrb   w26, [%[t], w3, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w3, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x4, #32\n"
        "ldrb   w26, [%[t], w4, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w4, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x5, #32\n"
        "ldrb   w26, [%[t], w5, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w5, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x6, #32\n"
        "ldrb   w26, [%[t], w6, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w6, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x7, #32\n"
        "ldrb   w26, [%[t], w7, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w7, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x8, #32\n"
        "ldrb   w26, [%[t], w8, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w8, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        : [q] "+r"(q), [it] "+r"(trips), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TB8)
        : "v16", "v17", "v18", "v19", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x19", "x20", "x21", "x26", "x27", "memory", "cc");
    const uint32x4_t z = vdupq_n_u32(0);
    for (size_t b = nasm; b < nb; b++) {
        const uint8_t *r = p + b * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        uint8_t *T = TB8; INC8(T, A, B);
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN8[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
static ans_t solve_v42(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_p4(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_cand_z(BT, BB);
}
static ans_t solve_v43(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_p5(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_cand_z(BT, BB);
}

/* ======================= run 6b: nibble indices into a sparse table ======================= */
/* v44/v45. After the format check's subtract u = byte - '0', a valid record's 32-bit lane IS an
   index: h + 256 t + 65536 u for ID = 100 h + 10 t + u (the hundreds digit is the first, lowest
   byte; the newline lane is 0). No movi/udot. The 1000 counters form 100 groups of 10 consecutive
   bytes: group g = 10 u + t at 256 (g % 10) + 65536 (g / 10), lane = h. In index order the groups
   are intervals, so the count-level block argument applies with ties broken by (u, t, h) -- see
   solve_general_rev. v44 masks lanes with 0x000F0F0F (any input stays in a 1 MB table).
   NEGATIVE RESULT: the count is ~5.7x slower. The strides 256 and 65536 map the 100 counter lines
   to about 10 L1 sets with 10 lines each, more than the cache's ways: every increment thrashes.
   (A 4 GB reservation indexed by the raw lane, which would also drop the mask, has the same
   problem and was removed.) */
#define NIB_SIZE (0x0F0F0F + 16)
static uint8_t TBN[NIB_SIZE] __attribute__((aligned(64)));
static inline uint32_t grp_off(int g) { return 256u * (uint32_t)(g % 10) + 65536u * (uint32_t)(g / 10); }
/* Tie order of v44/v45: equal counts are broken by the smaller index h + 256 t + 65536 u (ID = 100 h
   + 10 t + u), i.e. by (units, tens, hundreds). The puzzle leaves ties open: IsTop3 / IsBot3 accept
   any qualifying triple, and on strict inputs (such as the puzzle input) the answer is the same.
   This reference is solve_general with that scan order. */
static ans_t solve_general_rev(const uint8_t *p, size_t n) {
    uint32_t cnt[1000] = {0}; uint32_t cur = 0; int in = 0;
    for (size_t i = 0; i < n; i++) {
        unsigned d = (unsigned)p[i] - '0';
        if (d < 10) { cur = cur * 10 + d; in = 1; }
        else if (in) { if (cur < 1000) cnt[cur]++; cur = 0; in = 0; }
    }
    if (in && cur < 1000) cnt[cur]++;
    best_t t = {0}, b = {0};
    for (uint32_t u = 0; u < 10; u++)
        for (uint32_t tt = 0; tt < 10; tt++)
            for (uint32_t h = 0; h < 10; h++) {
                uint32_t v = 100 * h + 10 * tt + u;
                ins(&t, v, cnt[v] + 1);
                ins(&b, v, cnt[v] ? (uint32_t)n + 2 - cnt[v] : 0);
            }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}
static int count_nib_p4m(const uint8_t *p, size_t n, uint8_t *T0) {
    const uint8x16_t pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    const uint8x16_t m = vreinterpretq_u8_u32(vdupq_n_u32(0x000F0F0Fu));
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = 0;
    if (nb >= 3) nasm = nb - ((nb - 3) % 4);
    const uint8_t *q = p;
    size_t trips = nasm >= 3 ? (nasm - 3) / 4 : 0;
    (void)m;
    if (nasm) __asm__ volatile(
        "ldp    q16, q17, [%[q]], #32\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v20.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v20.16b\n"
        "and    v16.16b, v16.16b, %[m].16b\n"
        "and    v17.16b, v17.16b, %[m].16b\n"
        "fmov   x9, d16\n"
        "mov    x10, v16.d[1]\n"
        "fmov   x11, d17\n"
        "mov    x12, v17.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v20.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v20.16b\n"
        "and    v16.16b, v16.16b, %[m].16b\n"
        "and    v17.16b, v17.16b, %[m].16b\n"
        "fmov   x13, d16\n"
        "mov    x14, v16.d[1]\n"
        "fmov   x15, d17\n"
        "mov    x16, v17.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v20.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v20.16b\n"
        "and    v16.16b, v16.16b, %[m].16b\n"
        "and    v17.16b, v17.16b, %[m].16b\n"
        "fmov   x17, d16\n"
        "mov    x19, v16.d[1]\n"
        "fmov   x20, d17\n"
        "mov    x21, v17.d[1]\n"
        "cbz    %[it], 2f\n"
        "1:\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v20.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v20.16b\n"
        "and    v16.16b, v16.16b, %[m].16b\n"
        "and    v17.16b, v17.16b, %[m].16b\n"
        "fmov   x22, d16\n"
        "mov    x23, v16.d[1]\n"
        "fmov   x24, d17\n"
        "mov    x25, v17.d[1]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v20.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v20.16b\n"
        "and    v16.16b, v16.16b, %[m].16b\n"
        "and    v17.16b, v17.16b, %[m].16b\n"
        "fmov   x9, d16\n"
        "mov    x10, v16.d[1]\n"
        "fmov   x11, d17\n"
        "mov    x12, v17.d[1]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v20.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v20.16b\n"
        "and    v16.16b, v16.16b, %[m].16b\n"
        "and    v17.16b, v17.16b, %[m].16b\n"
        "fmov   x13, d16\n"
        "mov    x14, v16.d[1]\n"
        "fmov   x15, d17\n"
        "mov    x16, v17.d[1]\n"
        "lsr    x27, x17, #32\n"
        "ldrb   w26, [%[t], w17, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w17, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x19, #32\n"
        "ldrb   w26, [%[t], w19, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w19, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x20, #32\n"
        "ldrb   w26, [%[t], w20, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w20, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x21, #32\n"
        "ldrb   w26, [%[t], w21, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w21, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v20.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v20.16b\n"
        "and    v16.16b, v16.16b, %[m].16b\n"
        "and    v17.16b, v17.16b, %[m].16b\n"
        "fmov   x17, d16\n"
        "mov    x19, v16.d[1]\n"
        "fmov   x20, d17\n"
        "mov    x21, v17.d[1]\n"
        "lsr    x27, x22, #32\n"
        "ldrb   w26, [%[t], w22, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w22, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x23, #32\n"
        "ldrb   w26, [%[t], w23, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w23, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x24, #32\n"
        "ldrb   w26, [%[t], w24, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w24, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x25, #32\n"
        "ldrb   w26, [%[t], w25, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w25, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x17, #32\n"
        "ldrb   w26, [%[t], w17, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w17, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x19, #32\n"
        "ldrb   w26, [%[t], w19, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w19, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x20, #32\n"
        "ldrb   w26, [%[t], w20, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w20, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x21, #32\n"
        "ldrb   w26, [%[t], w21, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w21, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        : [q] "+r"(q), [it] "+r"(trips), [mx] "+w"(mx)
        : [pv] "w"(pv), [t] "r"(T0), [m] "w"(m)
        : "v16", "v17", "v20", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "memory", "cc");
    for (size_t b = nasm; b < nb; b++) {                        /* leftover blocks: vector code */
        const uint8_t *r = p + b * 32;
        uint8x16_t u0 = vsubq_u8(vld1q_u8(r), pv), u1 = vsubq_u8(vld1q_u8(r + 16), pv);
        mx = vmaxq_u8(mx, vmaxq_u8(u0, u1));
        uint64x2_t A = vreinterpretq_u64_u8(vandq_u8(u0, m)), B = vreinterpretq_u64_u8(vandq_u8(u1, m));
        uint8_t *T = T0; INC8(T, A, B);
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        T0[(p[i]-'0') + 256 * (p[i+1]-'0') + 65536 * (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}

/* group summaries: 100 groups (16-byte loads, lanes 10..15 are always 0 for a valid input),
   reduced 16 at a time; keys (max << 7) | (127 - g) and (min present - 1) << 7 | g; 7 x 16 lanes
   (lanes 100..111 padded so they never win) */
static const uint16_t G127[112] __attribute__((aligned(16))) = {
#define R16(b) 127-(b),126-(b),125-(b),124-(b),123-(b),122-(b),121-(b),120-(b),119-(b),118-(b),117-(b),116-(b),115-(b),114-(b),113-(b),112-(b)
    R16(0), R16(16), R16(32), R16(48), R16(64), R16(80), R16(96)};
#undef R16
static const uint16_t G0[112] __attribute__((aligned(16))) = {
#define R16(b) (b),(b)+1,(b)+2,(b)+3,(b)+4,(b)+5,(b)+6,(b)+7,(b)+8,(b)+9,(b)+10,(b)+11,(b)+12,(b)+13,(b)+14,(b)+15
    R16(0), R16(16), R16(32), R16(48), R16(64), R16(80), R16(96)};
#undef R16
static inline __attribute__((always_inline)) uint32_t summaries_nib(const uint8_t *T, uint16x8_t *BT, uint16x8_t *BB) {
    const uint8x16_t one = vdupq_n_u8(1), lanes10 = vcombine_u8(vdup_n_u8(0xFF), vcreate_u8(0x000000000000FFFFull));
    uint16x8_t acc0 = vdupq_n_u16(0), acc1 = acc0;
    for (int h = 0; h < 7; h++) {
        uint8x16_t X[16], N[16];
        for (int i = 0; i < 16; i++) {
            int g = 16 * h + i;
            if (g < 100) {
                uint8x16_t x = vandq_u8(vld1q_u8(T + grp_off(g)), lanes10);
                if (i & 1) acc1 = vpadalq_u8(acc1, x); else acc0 = vpadalq_u8(acc0, x);
                X[i] = x;
                N[i] = vorrq_u8(vsubq_u8(x, one), vmvnq_u8(lanes10));   /* lanes 10..15 -> 0xFF (absent) */
            } else { X[i] = vdupq_n_u8(0); N[i] = vdupq_n_u8(0xFF); }
        }
        for (int w = 8; w >= 1; w /= 2)
            for (int i = 0; i < w; i++) { X[i] = vpmaxq_u8(X[2 * i], X[2 * i + 1]); N[i] = vpminq_u8(N[2 * i], N[2 * i + 1]); }
        BT[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(X[0]), 7), vld1q_u16(G127 + 16 * h));
        BT[2*h + 1] = vorrq_u16(vshll_high_n_u8(X[0], 7), vld1q_u16(G127 + 16 * h + 8));
        BB[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(N[0]), 7), vld1q_u16(G0 + 16 * h));
        BB[2*h + 1] = vorrq_u16(vshll_high_n_u8(N[0], 7), vld1q_u16(G0 + 16 * h + 8));
    }
    return vaddlvq_u16(vaddq_u16(acc0, acc1));
}
static inline __attribute__((always_inline)) void max3_n(const uint16x8_t *A, int nv, uint16_t *m) {
    uint16x8_t t = A[0];
    for (int k = 1; k < nv; k++) t = vmaxq_u16(t, A[k]);
    uint16_t g = vmaxvq_u16(t); m[0] = g;
    for (int r = 1; r < 3; r++) {
        uint16x8_t G = vdupq_n_u16(g), u = vdupq_n_u16(0);
        for (int k = 0; k < nv; k++) u = vmaxq_u16(u, vandq_u16(A[k], vcltq_u16(A[k], G)));
        g = vmaxvq_u16(u); m[r] = g;
    }
}
static inline __attribute__((always_inline)) void min3_n(const uint16x8_t *A, int nv, uint16_t *m) {
    uint16x8_t t = A[0];
    for (int k = 1; k < nv; k++) t = vminq_u16(t, A[k]);
    uint16_t g = vminvq_u16(t); m[0] = g;
    for (int r = 1; r < 3; r++) {
        uint16x8_t G = vdupq_n_u16(g), u = vdupq_n_u16(0xFFFF);
        for (int k = 0; k < nv; k++) u = vminq_u16(u, vorrq_u16(A[k], vcleq_u16(A[k], G)));
        g = vminvq_u16(u); m[r] = g;
    }
}
static const uint16_t POS48[48] __attribute__((aligned(16))) = {
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
    32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47};
static const uint16_t LANEOK48[48] __attribute__((aligned(16))) = {
#define OK16 0xFFFF,0xFFFF,0xFFFF,0xFFFF,0xFFFF,0xFFFF,0xFFFF,0xFFFF,0xFFFF,0xFFFF,0,0,0,0,0,0
    OK16, OK16, OK16};
#undef OK16
/* group g holds (units, tens) = (g / 10, g % 10); lane j is the hundreds digit */
static inline uint32_t nib_id(int g, uint32_t j) { return 100u * j + 10u * (uint32_t)(g % 10) + (uint32_t)(g / 10); }
static inline __attribute__((always_inline)) ans_t select_nib(const uint8_t *T, const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    max3_n(BT, 14, mt); min3_n(BB, 14, mb);
    int st[3] = {127 - (mt[0] & 127), 127 - (mt[1] & 127), 127 - (mt[2] & 127)};
    int sbb[3] = {mb[0] & 127, mb[1] & 127, mb[2] & 127};
    sort3(st); sort3(sbb);
    uint16x8_t Tk[6], Bk[6];
    for (int j = 0; j < 3; j++) {
        uint8x16_t xt = vld1q_u8(T + grp_off(st[j])), xb = vld1q_u8(T + grp_off(sbb[j]));
        Tk[2*j] = vshll_n_u8(vget_low_u8(xt), 7); Tk[2*j + 1] = vshll_high_n_u8(xt, 7);
        Bk[2*j] = vshll_n_u8(vget_low_u8(xb), 7); Bk[2*j + 1] = vshll_high_n_u8(xb, 7);
    }
    const uint16x8_t c127 = vdupq_n_u16(127), c128 = vdupq_n_u16(128);
    for (int k = 0; k < 6; k++) {
        uint16x8_t pos = vld1q_u16(POS48 + 8 * k), ok = vld1q_u16(LANEOK48 + 8 * k);
        Tk[k] = vandq_u16(vorrq_u16(Tk[k], vsubq_u16(c127, pos)), ok);           /* non-ID lanes: 0 */
        Bk[k] = vorrq_u16(vaddq_u16(Bk[k], vsubq_u16(pos, c128)), vmvnq_u16(ok)); /* non-ID lanes: 0xFFFF */
    }
    uint64_t p1 = 1, p2 = 1;
    uint16_t gt = 0xFFFF, gb = 0; int bdone = 0;
    for (int r = 0; r < 3; r++) {
        uint16x8_t Gt = vdupq_n_u16(gt), Gb = vdupq_n_u16(gb);
        uint16x8_t a = vdupq_n_u16(0), b = vdupq_n_u16(0xFFFF);
        for (int k = 0; k < 6; k++) {
            a = vmaxq_u16(a, r ? vandq_u16(Tk[k], vcltq_u16(Tk[k], Gt)) : Tk[k]);
            b = vminq_u16(b, r ? vorrq_u16(Bk[k], vcleq_u16(Bk[k], Gb)) : Bk[k]);
        }
        gt = vmaxvq_u16(a); gb = vminvq_u16(b);
        uint32_t pt = 127u - (gt & 127u);
        p1 *= nib_id(st[pt >> 4], pt & 15);
        if (!bdone) {
            if (gb >= 65408) { p2 = 0; bdone = 1; }
            else { uint32_t pb = gb & 127u; p2 *= nib_id(sbb[pb >> 4], pb & 15); }
        }
    }
    return (ans_t){ p1, p2 };
}
static inline void zero_nib(uint8_t *T) {
    const uint8x16_t z = vdupq_n_u8(0);
    for (int g = 0; g < 100; g++) vst1q_u8(T + grp_off(g), z);
}
static ans_t solve_v44(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_general_rev(p, n);
    if (!count_nib_p4m(p, n, TBN)) { memset(TBN, 0, sizeof TBN); return solve_general_rev(p, n); }
    uint16x8_t BT[14], BB[14];
    if (summaries_nib(TBN, BT, BB) != n / 4) { zero_nib(TBN); return solve_general_rev(p, n); }
    ans_t a = select_nib(TBN, BT, BB);
    zero_nib(TBN);
    return a;
}

/* v46: the 4-stage pipeline with LSE store-atomics: one staddb per ID plus an address add
   (atomics take only a base register), 2 instructions per ID instead of 3 */
static int count_raw8_atomic4(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = 0;
    if (nb >= 3) nasm = nb - ((nb - 3) % 4);
    const uint8_t *q = p;
    size_t trips = nasm >= 3 ? (nasm - 3) / 4 : 0;
    if (nasm) __asm__ volatile(
        "mov    w28, #1\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x17, d18\n"
        "mov    x19, v18.d[1]\n"
        "fmov   x20, d19\n"
        "mov    x21, v19.d[1]\n"
        "cbz    %[it], 2f\n"
        "1:\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x22, d18\n"
        "mov    x23, v18.d[1]\n"
        "fmov   x24, d19\n"
        "mov    x25, v19.d[1]\n"
        "add    x26, %[t], w9, uxtw\n"
        "add    x27, %[t], x9, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w10, uxtw\n"
        "add    x27, %[t], x10, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w11, uxtw\n"
        "add    x27, %[t], x11, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w12, uxtw\n"
        "add    x27, %[t], x12, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "add    x26, %[t], w13, uxtw\n"
        "add    x27, %[t], x13, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w14, uxtw\n"
        "add    x27, %[t], x14, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w15, uxtw\n"
        "add    x27, %[t], x15, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w16, uxtw\n"
        "add    x27, %[t], x16, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "add    x26, %[t], w17, uxtw\n"
        "add    x27, %[t], x17, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w19, uxtw\n"
        "add    x27, %[t], x19, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w20, uxtw\n"
        "add    x27, %[t], x20, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w21, uxtw\n"
        "add    x27, %[t], x21, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x17, d18\n"
        "mov    x19, v18.d[1]\n"
        "fmov   x20, d19\n"
        "mov    x21, v19.d[1]\n"
        "add    x26, %[t], w22, uxtw\n"
        "add    x27, %[t], x22, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w23, uxtw\n"
        "add    x27, %[t], x23, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w24, uxtw\n"
        "add    x27, %[t], x24, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w25, uxtw\n"
        "add    x27, %[t], x25, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        "add    x26, %[t], w9, uxtw\n"
        "add    x27, %[t], x9, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w10, uxtw\n"
        "add    x27, %[t], x10, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w11, uxtw\n"
        "add    x27, %[t], x11, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w12, uxtw\n"
        "add    x27, %[t], x12, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w13, uxtw\n"
        "add    x27, %[t], x13, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w14, uxtw\n"
        "add    x27, %[t], x14, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w15, uxtw\n"
        "add    x27, %[t], x15, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w16, uxtw\n"
        "add    x27, %[t], x16, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w17, uxtw\n"
        "add    x27, %[t], x17, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w19, uxtw\n"
        "add    x27, %[t], x19, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w20, uxtw\n"
        "add    x27, %[t], x20, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        "add    x26, %[t], w21, uxtw\n"
        "add    x27, %[t], x21, lsr #32\n"
        "staddb w28, [x26]\n"
        "staddb w28, [x27]\n"
        : [q] "+r"(q), [it] "+r"(trips), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TB8)
        : "v16", "v17", "v18", "v19", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "memory", "cc");
    const uint32x4_t z = vdupq_n_u32(0);
    for (size_t b = nasm; b < nb; b++) {
        const uint8_t *r = p + b * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        uint8_t *T = TB8; INC8(T, A, B);
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN8[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
static ans_t solve_v46(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_atomic4(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_cand_z(BT, BB);
}

/* v47: v43 with the selection's serial passes replaced by lane-wise sorting networks.
   Each vector is folded into per-lane running top-3s (T1 >= T2 >= T3, independent max/min ops);
   the global top 3 then comes from three reductions: k1 = max T1; k2 = max of R1, where R1 is T1
   with k1's lane replaced by its T2; k3 likewise one level deeper (keys are distinct). */
static inline __attribute__((always_inline)) void net_top3(const uint16x8_t *A, int nv, uint16_t *k) {
    uint16x8_t T1 = A[0], T2 = vdupq_n_u16(0), T3 = vdupq_n_u16(0);
    for (int i = 1; i < nv; i++) {
        uint16x8_t x = A[i];
        uint16x8_t h1 = vmaxq_u16(T1, x), l1 = vminq_u16(T1, x);
        uint16x8_t h2 = vmaxq_u16(T2, l1), l2 = vminq_u16(T2, l1);
        T1 = h1; T2 = h2; T3 = vmaxq_u16(T3, l2);
    }
    uint16_t k1 = vmaxvq_u16(T1);
    uint16x8_t R1 = vbslq_u16(vceqq_u16(T1, vdupq_n_u16(k1)), T2, T1);
    uint16_t k2 = vmaxvq_u16(R1);
    uint16x8_t nx = vbslq_u16(vceqq_u16(R1, T1), T2, T3);
    uint16x8_t R2 = vbslq_u16(vceqq_u16(R1, vdupq_n_u16(k2)), nx, R1);
    k[0] = k1; k[1] = k2; k[2] = vmaxvq_u16(R2);
}
static inline __attribute__((always_inline)) void net_bot3(const uint16x8_t *A, int nv, uint16_t *k) {
    uint16x8_t T1 = A[0], T2 = vdupq_n_u16(0xFFFF), T3 = vdupq_n_u16(0xFFFF);
    for (int i = 1; i < nv; i++) {
        uint16x8_t x = A[i];
        uint16x8_t l1 = vminq_u16(T1, x), h1 = vmaxq_u16(T1, x);
        uint16x8_t l2 = vminq_u16(T2, h1), h2 = vmaxq_u16(T2, h1);
        T1 = l1; T2 = l2; T3 = vminq_u16(T3, h2);
    }
    uint16_t k1 = vminvq_u16(T1);
    uint16x8_t R1 = vbslq_u16(vceqq_u16(T1, vdupq_n_u16(k1)), T2, T1);
    uint16_t k2 = vminvq_u16(R1);
    uint16x8_t nx = vbslq_u16(vceqq_u16(R1, T1), T2, T3);
    uint16x8_t R2 = vbslq_u16(vceqq_u16(R1, vdupq_n_u16(k2)), nx, R1);
    k[0] = k1; k[1] = k2; k[2] = vminvq_u16(R2);
}
static inline __attribute__((always_inline)) ans_t select_net(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    net_top3(BT, 4, mt); net_bot3(BB, 4, mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3(st); sort3(sbb);
    uint16x8_t T[12], B[12];
    cand_shifted(st, T); cand_shifted(sbb, B);
    __asm__ volatile("" ::: "memory");
    zero_window8();
    const uint16x8_t c127 = vdupq_n_u16(127), c128 = vdupq_n_u16(128);
    for (int k = 0; k < 12; k++) {
        uint16x8_t pos = vld1q_u16(POS96 + 8 * k);
        T[k] = vorrq_u16(T[k], vsubq_u16(c127, pos));
        B[k] = vaddq_u16(B[k], vsubq_u16(pos, c128));
    }
    uint16_t kt[3], kb[3];
    net_top3(T, 12, kt); net_bot3(B, 12, kb);
    uint64_t p1 = (uint64_t)pos_to_id(st, 127u - (kt[0] & 127u)) * pos_to_id(st, 127u - (kt[1] & 127u)) *
                  pos_to_id(st, 127u - (kt[2] & 127u));
    uint64_t p2 = (kb[2] >= 65408) ? 0 :
                  (uint64_t)pos_to_id(sbb, kb[0] & 127u) * pos_to_id(sbb, kb[1] & 127u) * pos_to_id(sbb, kb[2] & 127u);
    return (ans_t){ p1, p2 };
}
static ans_t solve_v47(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_p5(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_net(BT, BB);
}

/* v48: v47 with merge networks instead of serial reductions. For sorted triples a1>=a2>=a3 and
   b1>=b2>=b3 the top 3 of the union are c_k = max over i+j=k of min(a_i, b_j) (a_0 = b_0 = inf):
     c1 = max(a1,b1), c2 = max(a2, b2, min(a1,b1)), c3 = max(a3, b3, min(a1,b2), min(a2,b1)).
   Lane-wise: pairs, then merges in a tree (depth 10 for 12 vectors instead of 13 serial steps).
   Across lanes: rotate by 4, 2, 1 lanes and merge, so lane 0 ends with the global triple
   (no serial max-reduce / compare / select chain). Bottom: the same with min and max swapped.
   Day01/Cand.lean: mergeTop_ge3 (the formula), rep_merge, tree4, tree12, lanes8 (the schedule),
   lanes8B (bottom side). */
typedef struct { uint16x8_t a, b, c; } tri16;
#define MRG(H, L, x, y) do { tri16 r_; \
    r_.a = H(x.a, y.a); \
    r_.b = H(H(x.b, y.b), L(x.a, y.a)); \
    r_.c = H(H(x.c, y.c), H(L(x.a, y.b), L(x.b, y.a))); x = r_; } while (0)
static inline __attribute__((always_inline)) tri16 pair_t(uint16x8_t x, uint16x8_t y, uint16x8_t pad) {
    return (tri16){ vmaxq_u16(x, y), vminq_u16(x, y), pad };
}
static inline __attribute__((always_inline)) tri16 pair_b(uint16x8_t x, uint16x8_t y, uint16x8_t pad) {
    return (tri16){ vminq_u16(x, y), vmaxq_u16(x, y), pad };
}
static inline __attribute__((always_inline)) tri16 rot_tri(tri16 t, int k) {
    switch (k) {
    case 4: return (tri16){ vextq_u16(t.a, t.a, 4), vextq_u16(t.b, t.b, 4), vextq_u16(t.c, t.c, 4) };
    case 2: return (tri16){ vextq_u16(t.a, t.a, 2), vextq_u16(t.b, t.b, 2), vextq_u16(t.c, t.c, 2) };
    default: return (tri16){ vextq_u16(t.a, t.a, 1), vextq_u16(t.b, t.b, 1), vextq_u16(t.c, t.c, 1) };
    }
}
static inline __attribute__((always_inline)) void lanes_top(tri16 t, uint16_t *k) {
    tri16 r;
    r = rot_tri(t, 4); MRG(vmaxq_u16, vminq_u16, t, r);
    r = rot_tri(t, 2); MRG(vmaxq_u16, vminq_u16, t, r);
    r = rot_tri(t, 1); MRG(vmaxq_u16, vminq_u16, t, r);
    k[0] = vgetq_lane_u16(t.a, 0); k[1] = vgetq_lane_u16(t.b, 0); k[2] = vgetq_lane_u16(t.c, 0);
}
static inline __attribute__((always_inline)) void lanes_bot(tri16 t, uint16_t *k) {
    tri16 r;
    r = rot_tri(t, 4); MRG(vminq_u16, vmaxq_u16, t, r);
    r = rot_tri(t, 2); MRG(vminq_u16, vmaxq_u16, t, r);
    r = rot_tri(t, 1); MRG(vminq_u16, vmaxq_u16, t, r);
    k[0] = vgetq_lane_u16(t.a, 0); k[1] = vgetq_lane_u16(t.b, 0); k[2] = vgetq_lane_u16(t.c, 0);
}
/* top 3 of 4 vectors / of 12 vectors, lane-wise, as a tree */
static inline __attribute__((always_inline)) tri16 tree4_top(const uint16x8_t *A) {
    const uint16x8_t z = vdupq_n_u16(0);
    tri16 x = pair_t(A[0], A[1], z), y = pair_t(A[2], A[3], z);
    MRG(vmaxq_u16, vminq_u16, x, y); return x;
}
static inline __attribute__((always_inline)) tri16 tree4_bot(const uint16x8_t *A) {
    const uint16x8_t f = vdupq_n_u16(0xFFFF);
    tri16 x = pair_b(A[0], A[1], f), y = pair_b(A[2], A[3], f);
    MRG(vminq_u16, vmaxq_u16, x, y); return x;
}
static inline __attribute__((always_inline)) ans_t select_net2(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top(tree4_top(BT), mt); lanes_bot(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3(st); sort3(sbb);
    uint16x8_t T[12], B[12];
    cand_shifted(st, T); cand_shifted(sbb, B);
    __asm__ volatile("" ::: "memory");
    zero_window8();
    const uint16x8_t c127 = vdupq_n_u16(127), c128 = vdupq_n_u16(128);
    for (int k = 0; k < 12; k++) {
        uint16x8_t pos = vld1q_u16(POS96 + 8 * k);
        T[k] = vorrq_u16(T[k], vsubq_u16(c127, pos));
        B[k] = vaddq_u16(B[k], vsubq_u16(pos, c128));
    }
    tri16 t0 = tree4_top(T), t1 = tree4_top(T + 4), t2 = tree4_top(T + 8);
    tri16 b0 = tree4_bot(B), b1 = tree4_bot(B + 4), b2 = tree4_bot(B + 8);
    MRG(vmaxq_u16, vminq_u16, t0, t1); MRG(vmaxq_u16, vminq_u16, t0, t2);
    MRG(vminq_u16, vmaxq_u16, b0, b1); MRG(vminq_u16, vmaxq_u16, b0, b2);
    uint16_t kt[3], kb[3];
    lanes_top(t0, kt); lanes_bot(b0, kb);
    uint64_t p1 = (uint64_t)pos_to_id(st, 127u - (kt[0] & 127u)) * pos_to_id(st, 127u - (kt[1] & 127u)) *
                  pos_to_id(st, 127u - (kt[2] & 127u));
    uint64_t p2 = (kb[2] >= 65408) ? 0 :
                  (uint64_t)pos_to_id(sbb, kb[0] & 127u) * pos_to_id(sbb, kb[1] & 127u) * pos_to_id(sbb, kb[2] & 127u);
    return (ans_t){ p1, p2 };
}
static ans_t solve_v48(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_p5(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_net2(BT, BB);
}

/* v49: v48 with the glue made branch-free and register-resident: sort3 by min/max (no
   data-dependent branches), the block lookup in pos_to_id by selects (so the block list is not
   spilled to the stack to be indexed), and no compiler memory barrier before zeroing (it forced
   the 24 key vectors through the stack; the loads and the zeroing stores alias, so the compiler
   keeps their order anyway). Day01/Cand.lean: sort3_perm, pos_order. */
static inline __attribute__((always_inline)) void sort3_bf(int *b) {
    int a0 = b[0], a1 = b[1], a2 = b[2];
    int lo = a0 < a1 ? a0 : a1, hi = a0 < a1 ? a1 : a0;
    int lo2 = lo < a2 ? lo : a2, hi2 = hi < a2 ? a2 : hi;
    b[0] = lo2; b[2] = hi2; b[1] = a0 + a1 + a2 - lo2 - hi2;
}
static inline __attribute__((always_inline)) uint32_t pos_to_id3(int s0, int s1, int s2, uint32_t pos) {
    uint32_t j = pos >> 5; int b = j == 0 ? s0 : (j == 1 ? s1 : s2);
    return (uint32_t)b * 32 + (pos & 31);
}
static const uint16_t TOPLOW96[96] __attribute__((aligned(16))) = {
#define R8(k) 127-(k),126-(k),125-(k),124-(k),123-(k),122-(k),121-(k),120-(k)
    R8(0),R8(8),R8(16),R8(24),R8(32),R8(40),R8(48),R8(56),R8(64),R8(72),R8(80),R8(88)
#undef R8
};
static inline __attribute__((always_inline)) ans_t select_net3(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top(tree4_top(BT), mt); lanes_bot(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint16x8_t T[12], B[12];
    cand_shifted(st, T); cand_shifted(sbb, B);
    for (int k = 0; k < 12; k++) {
        T[k] = vorrq_u16(T[k], vld1q_u16(TOPLOW96 + 8 * k));          /* (c << 7) | (127 - pos) */
        B[k] = vaddq_u16(B[k], vsubq_u16(vld1q_u16(POS96 + 8 * k), vdupq_n_u16(128)));
    }
    tri16 t0 = tree4_top(T), t1 = tree4_top(T + 4), t2 = tree4_top(T + 8);
    tri16 b0 = tree4_bot(B), b1 = tree4_bot(B + 4), b2 = tree4_bot(B + 8);
    MRG(vmaxq_u16, vminq_u16, t0, t1); MRG(vmaxq_u16, vminq_u16, t0, t2);
    MRG(vminq_u16, vmaxq_u16, b0, b1); MRG(vminq_u16, vmaxq_u16, b0, b2);
    uint16_t kt[3], kb[3];
    lanes_top(t0, kt); lanes_bot(b0, kb);
    zero_window8();
    uint64_t p1 = (uint64_t)pos_to_id3(st[0], st[1], st[2], 127u - (kt[0] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[1] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[2] & 127u));
    uint64_t q2 = (uint64_t)pos_to_id3(sbb[0], sbb[1], sbb[2], kb[0] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[1] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[2] & 127u);
    return (ans_t){ p1, kb[2] >= 65408 ? 0 : q2 };
}
static ans_t solve_v49(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_p5(p, n)) { memset(TB8, 0, sizeof TB8); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8s(BT, BB) != n / 4) { zero_window8(); return solve_v33(p, n); }
    return select_net3(BT, BB);
}

/* v50: counters biased by -1. The window starts at 0xFF, so a counter holds s = c - 1 (mod 256)
   and an absent ID holds 255.
   - min present count - 1 is the plain unsigned min of s (v38 subtracted 1 from every byte first);
   - the block max is the signed max of s (absent = -1 is the least), plus 1 once, after the
     transpose-reduction (an all-absent block gives 0);
   - the overflow test becomes signed: with sigma(s) the signed value of the byte,
       sum sigma(s) = R - 1024 - 256 K,  K = number of counters whose count is >= 129 (counted
     with multiplicity), so the sum equals R - 1024 iff every count is <= 128. This also makes
     the signed max exact. Inputs with a count >= 129 fall back to v33.
   Saves 64 vector subtractions in the summaries; the candidate keys add 1 to 6 vectors instead.
   Day01/Cand.lean: bias_sum, bias_check (the test), sgn8_biased_mono (signed max), biased_present /
   biased_lt_absent (unsigned min), candBias_split (absent bottom keys >= 32640). */
static uint8_t TB8F[RAW_SIZE] __attribute__((aligned(64)));
static uint8_t *const WIN8F = TB8F + RAW_BIAS;
static int tb8f_ready;
static inline void fill_window8f(void) {
    const uint8x16_t f = vdupq_n_u8(0xFF);
    for (int v = 0; v < 1024; v += 32) { vst1q_u8(WIN8F + v, f); vst1q_u8(WIN8F + v + 16, f); }
}
static int count_raw8_p5f(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = 0;
    if (nb >= 4) nasm = nb - ((nb - 4) % 5);              /* 4 + 5k blocks in asm */
    const uint8_t *q = p;
    size_t trips = nasm >= 4 ? (nasm - 4) / 5 : 0;
    if (nasm) __asm__ volatile(
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x1, d18\n"
        "mov    x2, v18.d[1]\n"
        "fmov   x3, d19\n"
        "mov    x4, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x5, d18\n"
        "mov    x6, v18.d[1]\n"
        "fmov   x7, d19\n"
        "mov    x8, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "cbz    %[it], 2f\n"
        "1:\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x17, d18\n"
        "mov    x19, v18.d[1]\n"
        "fmov   x20, d19\n"
        "mov    x21, v19.d[1]\n"
        "lsr    x27, x1, #32\n"
        "ldrb   w26, [%[t], w1, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w1, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x2, #32\n"
        "ldrb   w26, [%[t], w2, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w2, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x3, #32\n"
        "ldrb   w26, [%[t], w3, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w3, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x4, #32\n"
        "ldrb   w26, [%[t], w4, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w4, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x1, d18\n"
        "mov    x2, v18.d[1]\n"
        "fmov   x3, d19\n"
        "mov    x4, v19.d[1]\n"
        "lsr    x27, x5, #32\n"
        "ldrb   w26, [%[t], w5, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w5, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x6, #32\n"
        "ldrb   w26, [%[t], w6, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w6, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x7, #32\n"
        "ldrb   w26, [%[t], w7, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w7, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x8, #32\n"
        "ldrb   w26, [%[t], w8, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w8, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x5, d18\n"
        "mov    x6, v18.d[1]\n"
        "fmov   x7, d19\n"
        "mov    x8, v19.d[1]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "lsr    x27, x17, #32\n"
        "ldrb   w26, [%[t], w17, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w17, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x19, #32\n"
        "ldrb   w26, [%[t], w19, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w19, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x20, #32\n"
        "ldrb   w26, [%[t], w20, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w20, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x21, #32\n"
        "ldrb   w26, [%[t], w21, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w21, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        "lsr    x27, x1, #32\n"
        "ldrb   w26, [%[t], w1, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w1, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x2, #32\n"
        "ldrb   w26, [%[t], w2, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w2, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x3, #32\n"
        "ldrb   w26, [%[t], w3, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w3, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x4, #32\n"
        "ldrb   w26, [%[t], w4, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w4, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x5, #32\n"
        "ldrb   w26, [%[t], w5, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w5, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x6, #32\n"
        "ldrb   w26, [%[t], w6, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w6, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x7, #32\n"
        "ldrb   w26, [%[t], w7, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w7, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x8, #32\n"
        "ldrb   w26, [%[t], w8, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w8, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        : [q] "+r"(q), [it] "+r"(trips), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TB8F)
        : "v16", "v17", "v18", "v19", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x19", "x20", "x21", "x26", "x27", "memory", "cc");
    const uint32x4_t z = vdupq_n_u32(0);
    for (size_t b = nasm; b < nb; b++) {
        const uint8_t *r = p + b * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        uint8_t *T = TB8F; INC8(T, A, B);
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        WIN8F[(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
#define BLK4F(b, ZX, ZN) do { \
    const uint8_t *q_ = WIN8F + 32 * (b); \
    uint8x16_t a0 = vld1q_u8(q_), a1 = vld1q_u8(q_ + 16), b0 = vld1q_u8(q_ + 32), b1 = vld1q_u8(q_ + 48); \
    uint8x16_t c0 = vld1q_u8(q_ + 64), c1 = vld1q_u8(q_ + 80), d0 = vld1q_u8(q_ + 96), d1 = vld1q_u8(q_ + 112); \
    acc0 = vpadalq_s8(acc0, vreinterpretq_s8_u8(a0)); acc1 = vpadalq_s8(acc1, vreinterpretq_s8_u8(a1)); \
    acc2 = vpadalq_s8(acc2, vreinterpretq_s8_u8(b0)); acc3 = vpadalq_s8(acc3, vreinterpretq_s8_u8(b1)); \
    acc0 = vpadalq_s8(acc0, vreinterpretq_s8_u8(c0)); acc1 = vpadalq_s8(acc1, vreinterpretq_s8_u8(c1)); \
    acc2 = vpadalq_s8(acc2, vreinterpretq_s8_u8(d0)); acc3 = vpadalq_s8(acc3, vreinterpretq_s8_u8(d1)); \
    ZX = vpmaxq_s8(vpmaxq_s8(vmaxq_s8(S8(a0), S8(a1)), vmaxq_s8(S8(b0), S8(b1))), \
                   vpmaxq_s8(vmaxq_s8(S8(c0), S8(c1)), vmaxq_s8(S8(d0), S8(d1)))); \
    ZN = vpminq_u8(vpminq_u8(vminq_u8(a0, a1), vminq_u8(b0, b1)), vpminq_u8(vminq_u8(c0, c1), vminq_u8(d0, d1))); \
} while (0)
#define S8(x) vreinterpretq_s8_u8(x)
static inline __attribute__((always_inline)) int32_t summaries8f(uint16x8_t *BT, uint16x8_t *BB) {
    int16x8_t acc0 = vdupq_n_s16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    for (int h = 0; h < 2; h++) {
        int8x16_t z0, z1, z2, z3; uint8x16_t n0, n1, n2, n3;
        BLK4F(16 * h + 0, z0, n0); BLK4F(16 * h + 4, z1, n1); BLK4F(16 * h + 8, z2, n2); BLK4F(16 * h + 12, z3, n3);
        uint8x16_t VX = vaddq_u8(vreinterpretq_u8_s8(vpmaxq_s8(vpmaxq_s8(z0, z1), vpmaxq_s8(z2, z3))), vdupq_n_u8(1));
        uint8x16_t VN = vpminq_u8(vpminq_u8(n0, n1), vpminq_u8(n2, n3));
        BT[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VX), 5), vld1q_u16(BLK31 + 16 * h));
        BT[2*h + 1] = vorrq_u16(vshll_high_n_u8(VX, 5), vld1q_u16(BLK31 + 16 * h + 8));
        BB[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VN), 5), vld1q_u16(BLK0 + 16 * h));
        BB[2*h + 1] = vorrq_u16(vshll_high_n_u8(VN, 5), vld1q_u16(BLK0 + 16 * h + 8));
    }
    return vaddlvq_s16(vaddq_s16(vaddq_s16(acc0, acc1), vaddq_s16(acc2, acc3)));
}
/* candidate keys from the biased window: top (c << 7) | (127 - pos) with c = s + 1;
   bottom (s << 7) + pos = ((c - 1) << 7) + pos, absent 255 << 7 + pos >= 32640 */
static inline __attribute__((always_inline)) void cand_f(const int *sb, uint16x8_t *S, int top) {
    const uint8x16_t one = vdupq_n_u8(1);
    for (int j = 0; j < 3; j++) {
        uint8x16_t x0 = vld1q_u8(WIN8F + 32 * sb[j]), x1 = vld1q_u8(WIN8F + 32 * sb[j] + 16);
        if (top) { x0 = vaddq_u8(x0, one); x1 = vaddq_u8(x1, one); }
        S[4*j]     = vshll_n_u8(vget_low_u8(x0), 7); S[4*j + 1] = vshll_high_n_u8(x0, 7);
        S[4*j + 2] = vshll_n_u8(vget_low_u8(x1), 7); S[4*j + 3] = vshll_high_n_u8(x1, 7);
    }
}
static inline __attribute__((always_inline)) ans_t select_net4(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top(tree4_top(BT), mt); lanes_bot(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint16x8_t T[12], B[12];
    cand_f(st, T, 1); cand_f(sbb, B, 0);
    for (int k = 0; k < 12; k++) {
        T[k] = vorrq_u16(T[k], vld1q_u16(TOPLOW96 + 8 * k));
        B[k] = vaddq_u16(B[k], vld1q_u16(POS96 + 8 * k));
    }
    tri16 t0 = tree4_top(T), t1 = tree4_top(T + 4), t2 = tree4_top(T + 8);
    tri16 b0 = tree4_bot(B), b1 = tree4_bot(B + 4), b2 = tree4_bot(B + 8);
    MRG(vmaxq_u16, vminq_u16, t0, t1); MRG(vmaxq_u16, vminq_u16, t0, t2);
    MRG(vminq_u16, vmaxq_u16, b0, b1); MRG(vminq_u16, vmaxq_u16, b0, b2);
    uint16_t kt[3], kb[3];
    lanes_top(t0, kt); lanes_bot(b0, kb);
    fill_window8f();
    uint64_t p1 = (uint64_t)pos_to_id3(st[0], st[1], st[2], 127u - (kt[0] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[1] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[2] & 127u));
    uint64_t q2 = (uint64_t)pos_to_id3(sbb[0], sbb[1], sbb[2], kb[0] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[1] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[2] & 127u);
    return (ans_t){ p1, kb[2] >= 32640 ? 0 : q2 };
}
static ans_t solve_v50(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (__builtin_expect(!tb8f_ready, 0)) { fill_window8f(); tb8f_ready = 1; }
    if (!count_raw8_p5f(p, n)) { memset(TB8F, 0, sizeof TB8F); fill_window8f(); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8f(BT, BB) != (int32_t)(n / 4) - 1024) { fill_window8f(); return solve_v33(p, n); }
    return select_net4(BT, BB);
}

/* v51: v50 with two biased tables used in turn. In the counting loop the binding resource is the
   load/store units (about 1.5 increments per cycle): dropping the 4 validation instructions per 8
   records changes nothing, stores alone run at about 1.7 per cycle, and moving index extraction
   through memory is slower. After the loop the summaries' vector loads wait for the pending
   byte stores to drain (a 100-cycle independent add chain placed there costs nothing). v51
   refills the *other* table (used by the previous call) right after the summaries' loads, in
   that window, so the 64 refill stores leave the next call's critical store stream.
   Generated by gen/gen_count.py (count_raw8_p5t: v43's loop with the table as a parameter).
   RESULT (VM, median of 41 x 4,000): 478 ns, the same as v50 -- the refill was not on the
   critical path.
   Counting-loop probes behind the analysis (build/expc.c, variants from gen/gen_count.py; count +
   zeroing, ns): v43's loop 420; without the validation 423 (4 fewer instructions per 8 records);
   stores only, no loads 375; u16 counters 459 vs 462 (with the probe's extra clearing); u32
   counters about +30; explicit address add + base-only addressing 462-478; half of the indices
   through memory 480, all of them 526-541. */
static uint8_t TB8F2[2][RAW_SIZE] __attribute__((aligned(64)));
static int tb51_phase, tb51_ready;
static inline void fill_win(uint8_t *W) {
    const uint8x16_t f = vdupq_n_u8(0xFF);
    for (int v = 0; v < 1024; v += 32) { vst1q_u8(W + v, f); vst1q_u8(W + v + 16, f); }
}
static int count_raw8_p5t(const uint8_t *p, size_t n, uint8_t *T) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = 0;
    if (nb >= 4) nasm = nb - ((nb - 4) % 5);
    const uint8_t *q = p;
    size_t trips = nasm >= 4 ? (nasm - 4) / 5 : 0;
    if (nasm) __asm__ volatile(
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x1, d18\n"
        "mov    x2, v18.d[1]\n"
        "fmov   x3, d19\n"
        "mov    x4, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x5, d18\n"
        "mov    x6, v18.d[1]\n"
        "fmov   x7, d19\n"
        "mov    x8, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "cbz    %[it], 2f\n"
        "1:\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x17, d18\n"
        "mov    x19, v18.d[1]\n"
        "fmov   x20, d19\n"
        "mov    x21, v19.d[1]\n"
        "lsr    x27, x1, #32\n"
        "ldrb   w26, [%[t], w1, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w1, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x2, #32\n"
        "ldrb   w26, [%[t], w2, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w2, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x3, #32\n"
        "ldrb   w26, [%[t], w3, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w3, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x4, #32\n"
        "ldrb   w26, [%[t], w4, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w4, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x1, d18\n"
        "mov    x2, v18.d[1]\n"
        "fmov   x3, d19\n"
        "mov    x4, v19.d[1]\n"
        "lsr    x27, x5, #32\n"
        "ldrb   w26, [%[t], w5, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w5, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x6, #32\n"
        "ldrb   w26, [%[t], w6, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w6, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x7, #32\n"
        "ldrb   w26, [%[t], w7, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w7, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x8, #32\n"
        "ldrb   w26, [%[t], w8, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w8, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x5, d18\n"
        "mov    x6, v18.d[1]\n"
        "fmov   x7, d19\n"
        "mov    x8, v19.d[1]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "lsr    x27, x17, #32\n"
        "ldrb   w26, [%[t], w17, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w17, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x19, #32\n"
        "ldrb   w26, [%[t], w19, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w19, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x20, #32\n"
        "ldrb   w26, [%[t], w20, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w20, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x21, #32\n"
        "ldrb   w26, [%[t], w21, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w21, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        "lsr    x27, x1, #32\n"
        "ldrb   w26, [%[t], w1, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w1, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x2, #32\n"
        "ldrb   w26, [%[t], w2, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w2, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x3, #32\n"
        "ldrb   w26, [%[t], w3, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w3, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x4, #32\n"
        "ldrb   w26, [%[t], w4, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w4, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x5, #32\n"
        "ldrb   w26, [%[t], w5, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w5, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x6, #32\n"
        "ldrb   w26, [%[t], w6, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w6, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x7, #32\n"
        "ldrb   w26, [%[t], w7, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w7, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x8, #32\n"
        "ldrb   w26, [%[t], w8, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w8, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "add    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        : [q] "+r"(q), [it] "+r"(trips), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(T)
        : "v16", "v17", "v18", "v19", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x19", "x20", "x21", "x26", "x27", "x28", "memory", "cc");
    const uint32x4_t z = vdupq_n_u32(0);
    for (size_t b = nasm; b < nb; b++) {
        const uint8_t *r = p + b * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        { uint64_t a0 = vgetq_lane_u64(A, 0), a1 = vgetq_lane_u64(A, 1), b0 = vgetq_lane_u64(B, 0), b1 = vgetq_lane_u64(B, 1);
          T[(uint32_t)a0]++; T[a0 >> 32]++; T[(uint32_t)a1]++; T[a1 >> 32]++;
          T[(uint32_t)b0]++; T[b0 >> 32]++; T[(uint32_t)b1]++; T[b1 >> 32]++; }
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        T[RAW_BIAS + (p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
#define BLK4W(W, b, ZX, ZN) do { \
    const uint8_t *q_ = (W) + 32 * (b); \
    uint8x16_t a0 = vld1q_u8(q_), a1 = vld1q_u8(q_ + 16), b0 = vld1q_u8(q_ + 32), b1 = vld1q_u8(q_ + 48); \
    uint8x16_t c0 = vld1q_u8(q_ + 64), c1 = vld1q_u8(q_ + 80), d0 = vld1q_u8(q_ + 96), d1 = vld1q_u8(q_ + 112); \
    acc0 = vpadalq_s8(acc0, S8(a0)); acc1 = vpadalq_s8(acc1, S8(a1)); \
    acc2 = vpadalq_s8(acc2, S8(b0)); acc3 = vpadalq_s8(acc3, S8(b1)); \
    acc0 = vpadalq_s8(acc0, S8(c0)); acc1 = vpadalq_s8(acc1, S8(c1)); \
    acc2 = vpadalq_s8(acc2, S8(d0)); acc3 = vpadalq_s8(acc3, S8(d1)); \
    ZX = vpmaxq_s8(vpmaxq_s8(vmaxq_s8(S8(a0), S8(a1)), vmaxq_s8(S8(b0), S8(b1))), \
                   vpmaxq_s8(vmaxq_s8(S8(c0), S8(c1)), vmaxq_s8(S8(d0), S8(d1)))); \
    ZN = vpminq_u8(vpminq_u8(vminq_u8(a0, a1), vminq_u8(b0, b1)), vpminq_u8(vminq_u8(c0, c1), vminq_u8(d0, d1))); \
} while (0)
static inline __attribute__((always_inline)) int32_t summaries8w(const uint8_t *W, uint16x8_t *BT, uint16x8_t *BB) {
    int16x8_t acc0 = vdupq_n_s16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    for (int h = 0; h < 2; h++) {
        int8x16_t z0, z1, z2, z3; uint8x16_t n0, n1, n2, n3;
        BLK4W(W, 16 * h + 0, z0, n0); BLK4W(W, 16 * h + 4, z1, n1); BLK4W(W, 16 * h + 8, z2, n2); BLK4W(W, 16 * h + 12, z3, n3);
        uint8x16_t VX = vaddq_u8(vreinterpretq_u8_s8(vpmaxq_s8(vpmaxq_s8(z0, z1), vpmaxq_s8(z2, z3))), vdupq_n_u8(1));
        uint8x16_t VN = vpminq_u8(vpminq_u8(n0, n1), vpminq_u8(n2, n3));
        BT[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VX), 5), vld1q_u16(BLK31 + 16 * h));
        BT[2*h + 1] = vorrq_u16(vshll_high_n_u8(VX, 5), vld1q_u16(BLK31 + 16 * h + 8));
        BB[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VN), 5), vld1q_u16(BLK0 + 16 * h));
        BB[2*h + 1] = vorrq_u16(vshll_high_n_u8(VN, 5), vld1q_u16(BLK0 + 16 * h + 8));
    }
    return vaddlvq_s16(vaddq_s16(vaddq_s16(acc0, acc1), vaddq_s16(acc2, acc3)));
}
static inline __attribute__((always_inline)) void cand_w(const uint8_t *W, const int *sb, uint16x8_t *S, int top) {
    const uint8x16_t one = vdupq_n_u8(1);
    for (int j = 0; j < 3; j++) {
        uint8x16_t x0 = vld1q_u8(W + 32 * sb[j]), x1 = vld1q_u8(W + 32 * sb[j] + 16);
        if (top) { x0 = vaddq_u8(x0, one); x1 = vaddq_u8(x1, one); }
        S[4*j]     = vshll_n_u8(vget_low_u8(x0), 7); S[4*j + 1] = vshll_high_n_u8(x0, 7);
        S[4*j + 2] = vshll_n_u8(vget_low_u8(x1), 7); S[4*j + 3] = vshll_high_n_u8(x1, 7);
    }
}
static inline __attribute__((always_inline)) ans_t select_net5(const uint8_t *W, const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top(tree4_top(BT), mt); lanes_bot(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint16x8_t T[12], B[12];
    cand_w(W, st, T, 1); cand_w(W, sbb, B, 0);
    for (int k = 0; k < 12; k++) {
        T[k] = vorrq_u16(T[k], vld1q_u16(TOPLOW96 + 8 * k));
        B[k] = vaddq_u16(B[k], vld1q_u16(POS96 + 8 * k));
    }
    tri16 t0 = tree4_top(T), t1 = tree4_top(T + 4), t2 = tree4_top(T + 8);
    tri16 b0 = tree4_bot(B), b1 = tree4_bot(B + 4), b2 = tree4_bot(B + 8);
    MRG(vmaxq_u16, vminq_u16, t0, t1); MRG(vmaxq_u16, vminq_u16, t0, t2);
    MRG(vminq_u16, vmaxq_u16, b0, b1); MRG(vminq_u16, vmaxq_u16, b0, b2);
    uint16_t kt[3], kb[3];
    lanes_top(t0, kt); lanes_bot(b0, kb);
    uint64_t p1 = (uint64_t)pos_to_id3(st[0], st[1], st[2], 127u - (kt[0] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[1] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[2] & 127u));
    uint64_t q2 = (uint64_t)pos_to_id3(sbb[0], sbb[1], sbb[2], kb[0] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[1] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[2] & 127u);
    return (ans_t){ p1, kb[2] >= 32640 ? 0 : q2 };
}
static ans_t solve_v51(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (__builtin_expect(!tb51_ready, 0)) { fill_win(TB8F2[0] + RAW_BIAS); fill_win(TB8F2[1] + RAW_BIAS); tb51_ready = 1; }
    uint8_t *T = TB8F2[tb51_phase], *W = T + RAW_BIAS, *Wo = TB8F2[tb51_phase ^ 1] + RAW_BIAS;
    if (!count_raw8_p5t(p, n, T)) { memset(T, 0, RAW_SIZE); fill_win(W); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    int32_t sum = summaries8w(W, BT, BB);
    if (sum != (int32_t)(n / 4) - 1024) { fill_win(W); return solve_v33(p, n); }
    fill_win(Wo);                                   /* the previous call's table, for the next call */
    tb51_phase ^= 1;
    return select_net5(W, BT, BB);
}

/* v52: v50 with the cross-lane step done by serial reductions again (v47's chain:
   umaxv, then replace the winning lane by its next entry, twice), but on v48's tree outputs.
   About 11 instructions per side and stage instead of 36: the post-count code (summaries plus
   selection, about 670 instructions in v50) is larger than the reorder buffer, so the next call's
   counting cannot start under it; fewer instructions let it start sooner.
   RESULT: 473-475 ns vs v50's 476 (within noise).
   Where the time goes after run 9: the counting loop runs at about 1,290 cycles for 1,970
   records (3.15 GHz in the VM), which is both 98% of the 8-wide uop floor (Machine.lean:
   loop_floor_input >= 1,266) and the measured load/store limit for random byte read-modify-
   writes (about 1.5 per cycle; random byte stores alone about 1.7 per cycle, fixed addresses
   2.0). The two limits coincide, which is why removing instructions (validation) or loads
   (stores-only probe) alone moves it little. */
static inline __attribute__((always_inline)) void lanes_top_s(tri16 t, uint16_t *k) {
    uint16_t k1 = vmaxvq_u16(t.a);
    uint16x8_t R1 = vbslq_u16(vceqq_u16(t.a, vdupq_n_u16(k1)), t.b, t.a);
    uint16_t k2 = vmaxvq_u16(R1);
    uint16x8_t nx = vbslq_u16(vceqq_u16(R1, t.a), t.b, t.c);
    uint16x8_t R2 = vbslq_u16(vceqq_u16(R1, vdupq_n_u16(k2)), nx, R1);
    k[0] = k1; k[1] = k2; k[2] = vmaxvq_u16(R2);
}
static inline __attribute__((always_inline)) void lanes_bot_s(tri16 t, uint16_t *k) {
    uint16_t k1 = vminvq_u16(t.a);
    uint16x8_t R1 = vbslq_u16(vceqq_u16(t.a, vdupq_n_u16(k1)), t.b, t.a);
    uint16_t k2 = vminvq_u16(R1);
    uint16x8_t nx = vbslq_u16(vceqq_u16(R1, t.a), t.b, t.c);
    uint16x8_t R2 = vbslq_u16(vceqq_u16(R1, vdupq_n_u16(k2)), nx, R1);
    k[0] = k1; k[1] = k2; k[2] = vminvq_u16(R2);
}
static inline __attribute__((always_inline)) ans_t select_net6(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top_s(tree4_top(BT), mt); lanes_bot_s(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint16x8_t T[12], B[12];
    cand_f(st, T, 1); cand_f(sbb, B, 0);
    for (int k = 0; k < 12; k++) {
        T[k] = vorrq_u16(T[k], vld1q_u16(TOPLOW96 + 8 * k));
        B[k] = vaddq_u16(B[k], vld1q_u16(POS96 + 8 * k));
    }
    tri16 t0 = tree4_top(T), t1 = tree4_top(T + 4), t2 = tree4_top(T + 8);
    tri16 b0 = tree4_bot(B), b1 = tree4_bot(B + 4), b2 = tree4_bot(B + 8);
    MRG(vmaxq_u16, vminq_u16, t0, t1); MRG(vmaxq_u16, vminq_u16, t0, t2);
    MRG(vminq_u16, vmaxq_u16, b0, b1); MRG(vminq_u16, vmaxq_u16, b0, b2);
    uint16_t kt[3], kb[3];
    lanes_top_s(t0, kt); lanes_bot_s(b0, kb);
    fill_window8f();
    uint64_t p1 = (uint64_t)pos_to_id3(st[0], st[1], st[2], 127u - (kt[0] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[1] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[2] & 127u));
    uint64_t q2 = (uint64_t)pos_to_id3(sbb[0], sbb[1], sbb[2], kb[0] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[1] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[2] & 127u);
    return (ans_t){ p1, kb[2] >= 32640 ? 0 : q2 };
}
static ans_t solve_v52(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (__builtin_expect(!tb8f_ready, 0)) { fill_window8f(); tb8f_ready = 1; }
    if (!count_raw8_p5f(p, n)) { memset(TB8F, 0, sizeof TB8F); fill_window8f(); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8f(BT, BB) != (int32_t)(n / 4) - 1024) { fill_window8f(); return solve_v33(p, n); }
    return select_net6(BT, BB);
}

/* v53: a threshold shortcut for stage 2. Stage 1 gives the third block's maximum count M3. The
   three block maxima are three IDs with counts >= M3, so the third-best count is >= M3; if
   fewer than three candidates have a count above M3, the third-best count is exactly M3 and
   the top three are: every candidate above M3, then the earliest candidates at M3 (the product
   does not care about order). Two byte compares per candidate vector, a bit-pack, and three
   bit scans replace the 16-bit keys, trees and cross-lane steps. Bottom side alike with the
   third block's smallest present count. Otherwise (three or more candidates beyond the
   threshold, or fewer than three present IDs) the network path v52 runs.
   Day01/CandModel.lean: pick_threshold (both sides: h = count, h = 2^22 - count). 
   RESULT (VM, median of 41 x 4,000): 469-473 ns vs v52's 474 and v50's 477-481. The shortcut is
   taken on the puzzle input on both sides (top: M3 = 6, one candidate above it, 514;
   bottom: two candidates below the threshold, 585 and 889, then 611 at it). */
typedef struct { uint64_t lo, hi; } m128;
static inline __attribute__((always_inline)) m128 lowbit128(m128 x) {
    uint64_t l = x.lo & (0 - x.lo), h = x.hi & (0 - x.hi);
    return x.lo ? (m128){ l, 0 } : (m128){ 0, h };
}
static inline __attribute__((always_inline)) uint32_t ctz128(m128 x) {
    return x.lo ? (uint32_t)__builtin_ctzll(x.lo) : 64u + (uint32_t)__builtin_ctzll(x.hi);
}
static inline __attribute__((always_inline)) uint32_t msb128(m128 x) {
    return x.hi ? 127u - (uint32_t)__builtin_clzll(x.hi) : 63u - (uint32_t)__builtin_clzll(x.lo);
}
/* pack 12 byte masks (3 blocks x 2 halves, for masks A and B) into bits: returns A as
   {lo = blocks 0,1, hi = block 2} and B likewise */
static inline __attribute__((always_inline)) void pack_masks(const uint8x16_t *A, const uint8x16_t *B, m128 *ma, m128 *mb) {
    static const uint8_t BW[16] __attribute__((aligned(16))) = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    const uint8x16_t w = vld1q_u8(BW);
    uint8x16_t P0 = vpaddq_u8(vandq_u8(A[0], w), vandq_u8(A[1], w));
    uint8x16_t P1 = vpaddq_u8(vandq_u8(A[2], w), vandq_u8(A[3], w));
    uint8x16_t P2 = vpaddq_u8(vandq_u8(A[4], w), vandq_u8(A[5], w));
    uint8x16_t P3 = vpaddq_u8(vandq_u8(B[0], w), vandq_u8(B[1], w));
    uint8x16_t P4 = vpaddq_u8(vandq_u8(B[2], w), vandq_u8(B[3], w));
    uint8x16_t P5 = vpaddq_u8(vandq_u8(B[4], w), vandq_u8(B[5], w));
    uint8x16_t Q0 = vpaddq_u8(P0, P1), Q1 = vpaddq_u8(P2, P3), Q2 = vpaddq_u8(P4, P5);
    uint8x16_t R0 = vpaddq_u8(Q0, Q1), R1 = vpaddq_u8(Q2, Q2);
    uint64_t x0 = vgetq_lane_u64(vreinterpretq_u64_u8(R0), 0), x1 = vgetq_lane_u64(vreinterpretq_u64_u8(R0), 1);
    uint64_t x2 = vgetq_lane_u64(vreinterpretq_u64_u8(R1), 0);
    ma->lo = x0; ma->hi = (uint32_t)x1;
    mb->lo = (x1 >> 32) | (x2 << 32); mb->hi = x2 >> 32;
}
/* the three selected positions' product: sel = strict | (first k of eq), k = 3 - |strict| */
static inline __attribute__((always_inline)) uint64_t prod_sel(m128 st_, m128 eq, uint32_t k, int s0, int s1, int s2) {
    m128 e1 = lowbit128(eq); m128 r1 = { eq.lo ^ e1.lo, eq.hi ^ e1.hi };
    m128 e2 = lowbit128(r1); m128 r2 = { r1.lo ^ e2.lo, r1.hi ^ e2.hi };
    m128 e3 = lowbit128(r2);
    m128 f = e1;
    if (k >= 2) { f.lo |= e2.lo; f.hi |= e2.hi; }
    if (k >= 3) { f.lo |= e3.lo; f.hi |= e3.hi; }
    m128 sel = { st_.lo | f.lo, st_.hi | f.hi };
    m128 rest = { sel.lo, sel.hi };
    m128 lb = lowbit128(rest); rest.lo ^= lb.lo; rest.hi ^= lb.hi;
    uint32_t p0 = ctz128(sel), p1 = ctz128(rest), p2 = msb128(sel);
    return (uint64_t)pos_to_id3(s0, s1, s2, p0) * pos_to_id3(s0, s1, s2, p1) * pos_to_id3(s0, s1, s2, p2);
}
static inline __attribute__((always_inline)) ans_t select_thr(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top_s(tree4_top(BT), mt); lanes_bot_s(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint32_t M3 = mt[2] >> 5;                    /* third block's max count (0: no present ID) */
    uint32_t m3 = mb[2] >> 5;                    /* third block's min present count - 1 (255: none) */
    if (M3 == 0 || m3 > 127) return select_net6(BT, BB);
    uint8x16_t X[6], Y[6], G[6], E[6], L[6], F[6];
    for (int j = 0; j < 3; j++) {
        X[2*j] = vld1q_u8(WIN8F + 32 * st[j]); X[2*j + 1] = vld1q_u8(WIN8F + 32 * st[j] + 16);
        Y[2*j] = vld1q_u8(WIN8F + 32 * sbb[j]); Y[2*j + 1] = vld1q_u8(WIN8F + 32 * sbb[j] + 16);
    }
    const int8x16_t tT = vdupq_n_s8((int8_t)(M3 - 1));
    const uint8x16_t tTu = vdupq_n_u8((uint8_t)(M3 - 1)), tB = vdupq_n_u8((uint8_t)m3);
    int8x16_t ng = vdupq_n_s8(0), nl = vdupq_n_s8(0);
    for (int k = 0; k < 6; k++) {
        G[k] = vcgtq_s8(vreinterpretq_s8_u8(X[k]), tT);      /* count > M3 (absent: -1, never) */
        E[k] = vceqq_u8(X[k], tTu);                          /* count == M3 */
        L[k] = vcltq_u8(Y[k], tB);                           /* present count - 1 < m3 */
        F[k] = vceqq_u8(Y[k], tB);                           /* present count - 1 == m3 */
        ng = vaddq_s8(ng, vreinterpretq_s8_u8(G[k])); nl = vaddq_s8(nl, vreinterpretq_s8_u8(L[k]));
    }
    uint32_t ngt = (uint32_t)(-vaddvq_s8(ng)), nlt = (uint32_t)(-vaddvq_s8(nl));
    if (ngt > 2 || nlt > 2) return select_net6(BT, BB);
    m128 g, e, l, f;
    pack_masks(G, E, &g, &e); pack_masks(L, F, &l, &f);
    fill_window8f();
    uint64_t p1 = prod_sel(g, e, 3 - ngt, st[0], st[1], st[2]);
    uint64_t p2 = prod_sel(l, f, 3 - nlt, sbb[0], sbb[1], sbb[2]);
    return (ans_t){ p1, p2 };
}
static ans_t solve_v53(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (__builtin_expect(!tb8f_ready, 0)) { fill_window8f(); tb8f_ready = 1; }
    if (!count_raw8_p5f(p, n)) { memset(TB8F, 0, sizeof TB8F); fill_window8f(); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8f(BT, BB) != (int32_t)(n / 4) - 1024) { fill_window8f(); return solve_v33(p, n); }
    return select_thr(BT, BB);
}

/* v54: v53 with the summaries kept in registers: gcc hoisted all 32 loads of a half above the
   reductions and spilled 19 vectors to the stack. A compiler-only barrier after each group of
   four blocks keeps the next group's loads below it (no instruction is emitted). 
   RESULT: 464-468 ns (gcc 11 in the VM still spills 12 vectors here; 47 before). */
#define SBAR() __asm__ volatile("" ::: "memory")
static inline __attribute__((always_inline)) int32_t summaries8g(uint16x8_t *BT, uint16x8_t *BB) {
    int16x8_t acc0 = vdupq_n_s16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    for (int h = 0; h < 2; h++) {
        int8x16_t z0, z1, z2, z3; uint8x16_t n0, n1, n2, n3;
        BLK4F(16 * h + 0, z0, n0); SBAR(); BLK4F(16 * h + 4, z1, n1); SBAR();
        BLK4F(16 * h + 8, z2, n2); SBAR(); BLK4F(16 * h + 12, z3, n3); SBAR();
        uint8x16_t VX = vaddq_u8(vreinterpretq_u8_s8(vpmaxq_s8(vpmaxq_s8(z0, z1), vpmaxq_s8(z2, z3))), vdupq_n_u8(1));
        uint8x16_t VN = vpminq_u8(vpminq_u8(n0, n1), vpminq_u8(n2, n3));
        BT[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VX), 5), vld1q_u16(BLK31 + 16 * h));
        BT[2*h + 1] = vorrq_u16(vshll_high_n_u8(VX, 5), vld1q_u16(BLK31 + 16 * h + 8));
        BB[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VN), 5), vld1q_u16(BLK0 + 16 * h));
        BB[2*h + 1] = vorrq_u16(vshll_high_n_u8(VN, 5), vld1q_u16(BLK0 + 16 * h + 8));
    }
    return vaddlvq_s16(vaddq_s16(vaddq_s16(acc0, acc1), vaddq_s16(acc2, acc3)));
}
static ans_t solve_v54(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (__builtin_expect(!tb8f_ready, 0)) { fill_window8f(); tb8f_ready = 1; }
    if (!count_raw8_p5f(p, n)) { memset(TB8F, 0, sizeof TB8F); fill_window8f(); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8g(BT, BB) != (int32_t)(n / 4) - 1024) { fill_window8f(); return solve_v33(p, n); }
    return select_thr(BT, BB);
}

/* v55: v54 with the summaries in asm (one block per half: 32 loads as 16 ldp, sum, max and
   min trees, no spills) and the network fallback of the threshold shortcut kept out of line
   (gcc inlined select_net6 twice into select_thr, 1,100 lines with 62 stack accesses). 
   RESULT: 461-473 ns, the same as v54 within noise; kept because it does not depend on the
   compiler's register allocation. Phases (count + refill 419, + summaries about 430, + stage 1
   441, whole 462): stage 2 is about 21 ns of latency, stage 1 about 10. */
static inline __attribute__((always_inline)) void summ_half_asm(const uint8_t *q, int16x8_t *a0, int16x8_t *a1,
                                                                int16x8_t *a2, int16x8_t *a3,
                                                                uint8x16_t *VX, uint8x16_t *VN) {
    int16x8_t c0 = *a0, c1 = *a1, c2 = *a2, c3 = *a3; uint8x16_t vx, vn;
#define SGRP(ZX, ZN) \
        "ldp q0, q1, [%[q]], #32\n ldp q2, q3, [%[q]], #32\n ldp q4, q5, [%[q]], #32\n ldp q6, q7, [%[q]], #32\n" \
        "sadalp %[c0].8h, v0.16b\n sadalp %[c1].8h, v1.16b\n sadalp %[c2].8h, v2.16b\n sadalp %[c3].8h, v3.16b\n" \
        "sadalp %[c0].8h, v4.16b\n sadalp %[c1].8h, v5.16b\n sadalp %[c2].8h, v6.16b\n sadalp %[c3].8h, v7.16b\n" \
        "smax v24.16b, v0.16b, v1.16b\n smax v25.16b, v2.16b, v3.16b\n smax v26.16b, v4.16b, v5.16b\n smax v27.16b, v6.16b, v7.16b\n" \
        "umin v0.16b, v0.16b, v1.16b\n umin v2.16b, v2.16b, v3.16b\n umin v4.16b, v4.16b, v5.16b\n umin v6.16b, v6.16b, v7.16b\n" \
        "smaxp v24.16b, v24.16b, v25.16b\n smaxp v26.16b, v26.16b, v27.16b\n uminp v0.16b, v0.16b, v2.16b\n uminp v4.16b, v4.16b, v6.16b\n" \
        "smaxp " ZX ".16b, v24.16b, v26.16b\n uminp " ZN ".16b, v0.16b, v4.16b\n"
    __asm__(
        SGRP("v16", "v20") SGRP("v17", "v21") SGRP("v18", "v22") SGRP("v19", "v23")
        "smaxp v16.16b, v16.16b, v17.16b\n smaxp v18.16b, v18.16b, v19.16b\n"
        "uminp v20.16b, v20.16b, v21.16b\n uminp v22.16b, v22.16b, v23.16b\n"
        "smaxp %[vx].16b, v16.16b, v18.16b\n uminp %[vn].16b, v20.16b, v22.16b\n"
        : [q] "+r"(q), [c0] "+w"(c0), [c1] "+w"(c1), [c2] "+w"(c2), [c3] "+w"(c3), [vx] "=&w"(vx), [vn] "=&w"(vn)
        : "m"(*(const uint8_t (*)[512])q)
        : "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23",
          "v24", "v25", "v26", "v27");
#undef SGRP
    *a0 = c0; *a1 = c1; *a2 = c2; *a3 = c3;
    *VX = vaddq_u8(vx, vdupq_n_u8(1)); *VN = vn;
}
static inline __attribute__((always_inline)) int32_t summaries8a(uint16x8_t *BT, uint16x8_t *BB) {
    int16x8_t acc0 = vdupq_n_s16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    for (int h = 0; h < 2; h++) {
        uint8x16_t VX, VN;
        summ_half_asm(WIN8F + 512 * h, &acc0, &acc1, &acc2, &acc3, &VX, &VN);
        BT[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VX), 5), vld1q_u16(BLK31 + 16 * h));
        BT[2*h + 1] = vorrq_u16(vshll_high_n_u8(VX, 5), vld1q_u16(BLK31 + 16 * h + 8));
        BB[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VN), 5), vld1q_u16(BLK0 + 16 * h));
        BB[2*h + 1] = vorrq_u16(vshll_high_n_u8(VN, 5), vld1q_u16(BLK0 + 16 * h + 8));
    }
    return vaddlvq_s16(vaddq_s16(vaddq_s16(acc0, acc1), vaddq_s16(acc2, acc3)));
}
static __attribute__((noinline)) ans_t select_net6_ool(const uint16x8_t *BT, const uint16x8_t *BB) { return select_net6(BT, BB); }
#ifdef THR_STATS
static long thr_stat[3];
#define THR_STAT(i) (thr_stat[i]++)
#else
#define THR_STAT(i) ((void)0)
#endif
static inline __attribute__((always_inline)) ans_t select_thr2(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top_s(tree4_top(BT), mt); lanes_bot_s(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint32_t M3 = mt[2] >> 5;                    /* third block's max count (0: no present ID) */
    uint32_t m3 = mb[2] >> 5;                    /* third block's min present count - 1 (255: none) */
    if (M3 == 0 || m3 > 127) { THR_STAT(0); return select_net6_ool(BT, BB); }
    uint8x16_t X[6], Y[6], G[6], E[6], L[6], F[6];
    for (int j = 0; j < 3; j++) {
        X[2*j] = vld1q_u8(WIN8F + 32 * st[j]); X[2*j + 1] = vld1q_u8(WIN8F + 32 * st[j] + 16);
        Y[2*j] = vld1q_u8(WIN8F + 32 * sbb[j]); Y[2*j + 1] = vld1q_u8(WIN8F + 32 * sbb[j] + 16);
    }
    const int8x16_t tT = vdupq_n_s8((int8_t)(M3 - 1));
    const uint8x16_t tTu = vdupq_n_u8((uint8_t)(M3 - 1)), tB = vdupq_n_u8((uint8_t)m3);
    int8x16_t ng = vdupq_n_s8(0), nl = vdupq_n_s8(0);
    for (int k = 0; k < 6; k++) {
        G[k] = vcgtq_s8(vreinterpretq_s8_u8(X[k]), tT);      /* count > M3 (absent: -1, never) */
        E[k] = vceqq_u8(X[k], tTu);                          /* count == M3 */
        L[k] = vcltq_u8(Y[k], tB);                           /* present count - 1 < m3 */
        F[k] = vceqq_u8(Y[k], tB);                           /* present count - 1 == m3 */
        ng = vaddq_s8(ng, vreinterpretq_s8_u8(G[k])); nl = vaddq_s8(nl, vreinterpretq_s8_u8(L[k]));
    }
    uint32_t ngt = (uint32_t)(-vaddvq_s8(ng)), nlt = (uint32_t)(-vaddvq_s8(nl));
    if (ngt > 2 || nlt > 2) { THR_STAT(1); return select_net6_ool(BT, BB); }
    THR_STAT(2);
    m128 g, e, l, f;
    pack_masks(G, E, &g, &e); pack_masks(L, F, &l, &f);
    fill_window8f();
    uint64_t p1 = prod_sel(g, e, 3 - ngt, st[0], st[1], st[2]);
    uint64_t p2 = prod_sel(l, f, 3 - nlt, sbb[0], sbb[1], sbb[2]);
    return (ans_t){ p1, p2 };
}
static ans_t solve_v55(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (__builtin_expect(!tb8f_ready, 0)) { fill_window8f(); tb8f_ready = 1; }
    if (!count_raw8_p5f(p, n)) { memset(TB8F, 0, sizeof TB8F); fill_window8f(); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8a(BT, BB) != (int32_t)(n / 4) - 1024) { fill_window8f(); return solve_v33(p, n); }
    return select_thr2(BT, BB);
}

/* v56: v55 with two tables used in turn (as v51), the previous call's table refilled either right
   after counting (v56a) or between the summaries and the selection (v56b). 
   RESULT: v56a 473 ns (worse: the refill stores sit ahead of the summaries), v56b 467 (same).
   DC ZVA for the refill (with counters counting down from 0) is no option in the VM: 16 of them
   take 178 ns there (trapped), against 10 ns for 32 stp. */
static __attribute__((noinline)) ans_t select_net5_ool(const uint8_t *W, const uint16x8_t *BT, const uint16x8_t *BB) {
    return select_net5(W, BT, BB);
}
static inline __attribute__((always_inline)) int32_t summaries8aw(const uint8_t *W, uint16x8_t *BT, uint16x8_t *BB) {
    int16x8_t acc0 = vdupq_n_s16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    for (int h = 0; h < 2; h++) {
        uint8x16_t VX, VN;
        summ_half_asm(W + 512 * h, &acc0, &acc1, &acc2, &acc3, &VX, &VN);
        BT[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VX), 5), vld1q_u16(BLK31 + 16 * h));
        BT[2*h + 1] = vorrq_u16(vshll_high_n_u8(VX, 5), vld1q_u16(BLK31 + 16 * h + 8));
        BB[2*h]     = vorrq_u16(vshll_n_u8(vget_low_u8(VN), 5), vld1q_u16(BLK0 + 16 * h));
        BB[2*h + 1] = vorrq_u16(vshll_high_n_u8(VN, 5), vld1q_u16(BLK0 + 16 * h + 8));
    }
    return vaddlvq_s16(vaddq_s16(vaddq_s16(acc0, acc1), vaddq_s16(acc2, acc3)));
}
static inline __attribute__((always_inline)) ans_t select_thrW(const uint8_t *W, const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top_s(tree4_top(BT), mt); lanes_bot_s(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint32_t M3 = mt[2] >> 5;                    /* third block's max count (0: no present ID) */
    uint32_t m3 = mb[2] >> 5;                    /* third block's min present count - 1 (255: none) */
    if (M3 == 0 || m3 > 127) return select_net5_ool(W, BT, BB);
    uint8x16_t X[6], Y[6], G[6], E[6], L[6], F[6];
    for (int j = 0; j < 3; j++) {
        X[2*j] = vld1q_u8(W + 32 * st[j]); X[2*j + 1] = vld1q_u8(W + 32 * st[j] + 16);
        Y[2*j] = vld1q_u8(W + 32 * sbb[j]); Y[2*j + 1] = vld1q_u8(W + 32 * sbb[j] + 16);
    }
    const int8x16_t tT = vdupq_n_s8((int8_t)(M3 - 1));
    const uint8x16_t tTu = vdupq_n_u8((uint8_t)(M3 - 1)), tB = vdupq_n_u8((uint8_t)m3);
    int8x16_t ng = vdupq_n_s8(0), nl = vdupq_n_s8(0);
    for (int k = 0; k < 6; k++) {
        G[k] = vcgtq_s8(vreinterpretq_s8_u8(X[k]), tT);      /* count > M3 (absent: -1, never) */
        E[k] = vceqq_u8(X[k], tTu);                          /* count == M3 */
        L[k] = vcltq_u8(Y[k], tB);                           /* present count - 1 < m3 */
        F[k] = vceqq_u8(Y[k], tB);                           /* present count - 1 == m3 */
        ng = vaddq_s8(ng, vreinterpretq_s8_u8(G[k])); nl = vaddq_s8(nl, vreinterpretq_s8_u8(L[k]));
    }
    uint32_t ngt = (uint32_t)(-vaddvq_s8(ng)), nlt = (uint32_t)(-vaddvq_s8(nl));
    if (ngt > 2 || nlt > 2) return select_net5_ool(W, BT, BB);
    m128 g, e, l, f;
    pack_masks(G, E, &g, &e); pack_masks(L, F, &l, &f);
    uint64_t p1 = prod_sel(g, e, 3 - ngt, st[0], st[1], st[2]);
    uint64_t p2 = prod_sel(l, f, 3 - nlt, sbb[0], sbb[1], sbb[2]);
    return (ans_t){ p1, p2 };
}
static inline __attribute__((always_inline)) ans_t solve_v56x(const uint8_t *p, size_t n, int early) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (__builtin_expect(!tb51_ready, 0)) { fill_win(TB8F2[0] + RAW_BIAS); fill_win(TB8F2[1] + RAW_BIAS); tb51_ready = 1; }
    uint8_t *T = TB8F2[tb51_phase], *W = T + RAW_BIAS, *Wo = TB8F2[tb51_phase ^ 1] + RAW_BIAS;
    if (!count_raw8_p5t(p, n, T)) { memset(T, 0, RAW_SIZE); fill_win(W); return solve_general(p, n); }
    if (early) fill_win(Wo);
    uint16x8_t BT[4], BB[4];
    int32_t sum = summaries8aw(W, BT, BB);
    if (sum != (int32_t)(n / 4) - 1024) { fill_win(W); if (!early) fill_win(Wo); return solve_v33(p, n); }
    if (!early) fill_win(Wo);
    tb51_phase ^= 1;
    return select_thrW(W, BT, BB);
}
static ans_t solve_v56a(const uint8_t *p, size_t n) { return solve_v56x(p, n, 1); }
static ans_t solve_v56b(const uint8_t *p, size_t n) { return solve_v56x(p, n, 0); }

/* v57: v55 with the block keys built by one zip per 8 blocks: (count << 8) | (31 - blk) and
   (min - 1) << 8 | blk instead of a shift and an or (the same orders; the block index is still
   the low 5 bits). 8 vector instructions and 4 constant loads fewer. 
   RESULT (VM): the same as v55 within noise (457-458 vs 458-460 ns). */
static const uint8_t BLK31B[32] __attribute__((aligned(16))) = {
    31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0};
static const uint8_t BLK0B[32] __attribute__((aligned(16))) = {
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31};
static inline __attribute__((always_inline)) int32_t summaries8z(uint16x8_t *BT, uint16x8_t *BB) {
    int16x8_t acc0 = vdupq_n_s16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    for (int h = 0; h < 2; h++) {
        uint8x16_t VX, VN;
        summ_half_asm(WIN8F + 512 * h, &acc0, &acc1, &acc2, &acc3, &VX, &VN);
        uint8x16_t bt = vld1q_u8(BLK31B + 16 * h), bb = vld1q_u8(BLK0B + 16 * h);
        BT[2*h]     = vreinterpretq_u16_u8(vzip1q_u8(bt, VX));
        BT[2*h + 1] = vreinterpretq_u16_u8(vzip2q_u8(bt, VX));
        BB[2*h]     = vreinterpretq_u16_u8(vzip1q_u8(bb, VN));
        BB[2*h + 1] = vreinterpretq_u16_u8(vzip2q_u8(bb, VN));
    }
    return vaddlvq_s16(vaddq_s16(vaddq_s16(acc0, acc1), vaddq_s16(acc2, acc3)));
}
static inline __attribute__((always_inline)) ans_t select_thr3(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top_s(tree4_top(BT), mt); lanes_bot_s(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint32_t M3 = mt[2] >> 8;                    /* third block's max count (0: no present ID) */
    uint32_t m3 = mb[2] >> 8;                    /* third block's min present count - 1 (255: none) */
    if (M3 == 0 || m3 > 127) { THR_STAT(0); return select_net6_ool(BT, BB); }
    uint8x16_t X[6], Y[6], G[6], E[6], L[6], F[6];
    for (int j = 0; j < 3; j++) {
        X[2*j] = vld1q_u8(WIN8F + 32 * st[j]); X[2*j + 1] = vld1q_u8(WIN8F + 32 * st[j] + 16);
        Y[2*j] = vld1q_u8(WIN8F + 32 * sbb[j]); Y[2*j + 1] = vld1q_u8(WIN8F + 32 * sbb[j] + 16);
    }
    const int8x16_t tT = vdupq_n_s8((int8_t)(M3 - 1));
    const uint8x16_t tTu = vdupq_n_u8((uint8_t)(M3 - 1)), tB = vdupq_n_u8((uint8_t)m3);
    int8x16_t ng = vdupq_n_s8(0), nl = vdupq_n_s8(0);
    for (int k = 0; k < 6; k++) {
        G[k] = vcgtq_s8(vreinterpretq_s8_u8(X[k]), tT);      /* count > M3 (absent: -1, never) */
        E[k] = vceqq_u8(X[k], tTu);                          /* count == M3 */
        L[k] = vcltq_u8(Y[k], tB);                           /* present count - 1 < m3 */
        F[k] = vceqq_u8(Y[k], tB);                           /* present count - 1 == m3 */
        ng = vaddq_s8(ng, vreinterpretq_s8_u8(G[k])); nl = vaddq_s8(nl, vreinterpretq_s8_u8(L[k]));
    }
    uint32_t ngt = (uint32_t)(-vaddvq_s8(ng)), nlt = (uint32_t)(-vaddvq_s8(nl));
    if (ngt > 2 || nlt > 2) { THR_STAT(1); return select_net6_ool(BT, BB); }
    THR_STAT(2);
    m128 g, e, l, f;
    pack_masks(G, E, &g, &e); pack_masks(L, F, &l, &f);
    fill_window8f();
    uint64_t p1 = prod_sel(g, e, 3 - ngt, st[0], st[1], st[2]);
    uint64_t p2 = prod_sel(l, f, 3 - nlt, sbb[0], sbb[1], sbb[2]);
    return (ans_t){ p1, p2 };
}
static ans_t solve_v57(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (__builtin_expect(!tb8f_ready, 0)) { fill_window8f(); tb8f_ready = 1; }
    if (!count_raw8_p5f(p, n)) { memset(TB8F, 0, sizeof TB8F); fill_window8f(); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8z(BT, BB) != (int32_t)(n / 4) - 1024) { fill_window8f(); return solve_v33(p, n); }
    return select_thr3(BT, BB);
}

/* v58: counters count DOWN from 0, so a counter holds s = -c (mod 256) and ~s = c - 1 is v50's
   biased byte. The window then starts at zero, which DC ZVA writes one 64-byte line per
   instruction (16 for the window instead of 64 vector stores): extra stores cost about 10 ns per
   KB per call here, since stores bound the whole loop. The summaries need no extra work: the
   block maximum count is -(signed min of s), the smallest present count minus 1 is
   ~(unsigned max of s), and the overflow test is sum sigma(s) = -R. The selection inverts the
   loaded candidate bytes (one mvn each) and is otherwise v57's. DC ZVA is used on Apple
   (the Linux VM traps it: 16 take 178 ns there); elsewhere the zeroing is 32 stp. 
   RESULT (VM, stp zeroing): the same as v57. Extra stores were measured to cost about 9-10 ns
   per KB per call even after the selection (v55 + 1 KB of unrelated stores: 471.7 vs 462.6 ns),
   so the native DC ZVA path should save part of the refill; it needs the Mac run to tell.
   Store-buffer probe (build/bank.c): random byte stores commit at about 1.65 per cycle, pairs
   in the same 16-byte chunk at about 2.1; the same 32- or 64-byte line does not help. */
static uint8_t TBD_raw[RAW_SIZE + 64] __attribute__((aligned(64)));
#define TBD (TBD_raw + 48)                          /* window TBD + 5328 is 64-byte aligned */
#define WIND (TBD + RAW_BIAS)
static inline __attribute__((always_inline)) void zero_wind(void) {
#if defined(__APPLE__) && !defined(NO_DCZVA)
    for (int v = 0; v < 1024; v += 64) __asm__ volatile("dc zva, %0" :: "r"(WIND + v) : "memory");
#else
    const uint8x16_t z = vdupq_n_u8(0);
    for (int v = 0; v < 1024; v += 32) { vst1q_u8(WIND + v, z); vst1q_u8(WIND + v + 16, z); }
#endif
}
static int count_raw8_p5d(const uint8_t *p, size_t n) {
    const uint8x16_t w = vld1q_u8(KW), pv = vld1q_u8(KP), lim = vld1q_u8(KL);
    uint8x16_t mx = vdupq_n_u8(0);
    size_t nb = n / 32, nasm = 0;
    if (nb >= 4) nasm = nb - ((nb - 4) % 5);
    const uint8_t *q = p;
    size_t trips = nasm >= 4 ? (nasm - 4) / 5 : 0;
    if (nasm) __asm__ volatile(
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x1, d18\n"
        "mov    x2, v18.d[1]\n"
        "fmov   x3, d19\n"
        "mov    x4, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x5, d18\n"
        "mov    x6, v18.d[1]\n"
        "fmov   x7, d19\n"
        "mov    x8, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "cbz    %[it], 2f\n"
        "1:\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x17, d18\n"
        "mov    x19, v18.d[1]\n"
        "fmov   x20, d19\n"
        "mov    x21, v19.d[1]\n"
        "lsr    x27, x1, #32\n"
        "ldrb   w26, [%[t], w1, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w1, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x2, #32\n"
        "ldrb   w26, [%[t], w2, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w2, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x3, #32\n"
        "ldrb   w26, [%[t], w3, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w3, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x4, #32\n"
        "ldrb   w26, [%[t], w4, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w4, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x1, d18\n"
        "mov    x2, v18.d[1]\n"
        "fmov   x3, d19\n"
        "mov    x4, v19.d[1]\n"
        "lsr    x27, x5, #32\n"
        "ldrb   w26, [%[t], w5, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w5, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x6, #32\n"
        "ldrb   w26, [%[t], w6, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w6, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x7, #32\n"
        "ldrb   w26, [%[t], w7, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w7, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x8, #32\n"
        "ldrb   w26, [%[t], w8, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w8, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x5, d18\n"
        "mov    x6, v18.d[1]\n"
        "fmov   x7, d19\n"
        "mov    x8, v19.d[1]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x9, d18\n"
        "mov    x10, v18.d[1]\n"
        "fmov   x11, d19\n"
        "mov    x12, v19.d[1]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "movi   v18.2d, #0\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "movi   v19.2d, #0\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "fmov   x13, d18\n"
        "mov    x14, v18.d[1]\n"
        "fmov   x15, d19\n"
        "mov    x16, v19.d[1]\n"
        "lsr    x27, x17, #32\n"
        "ldrb   w26, [%[t], w17, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w17, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x19, #32\n"
        "ldrb   w26, [%[t], w19, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w19, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x20, #32\n"
        "ldrb   w26, [%[t], w20, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w20, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x21, #32\n"
        "ldrb   w26, [%[t], w21, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w21, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        "2:\n"
        "lsr    x27, x1, #32\n"
        "ldrb   w26, [%[t], w1, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w1, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x2, #32\n"
        "ldrb   w26, [%[t], w2, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w2, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x3, #32\n"
        "ldrb   w26, [%[t], w3, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w3, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x4, #32\n"
        "ldrb   w26, [%[t], w4, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w4, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x5, #32\n"
        "ldrb   w26, [%[t], w5, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w5, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x6, #32\n"
        "ldrb   w26, [%[t], w6, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w6, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x7, #32\n"
        "ldrb   w26, [%[t], w7, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w7, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x8, #32\n"
        "ldrb   w26, [%[t], w8, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w8, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x9, #32\n"
        "ldrb   w26, [%[t], w9, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w9, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x10, #32\n"
        "ldrb   w26, [%[t], w10, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w10, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x11, #32\n"
        "ldrb   w26, [%[t], w11, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w11, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x12, #32\n"
        "ldrb   w26, [%[t], w12, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w12, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x13, #32\n"
        "ldrb   w26, [%[t], w13, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w13, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x14, #32\n"
        "ldrb   w26, [%[t], w14, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w14, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x15, #32\n"
        "ldrb   w26, [%[t], w15, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w15, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        "lsr    x27, x16, #32\n"
        "ldrb   w26, [%[t], w16, uxtw]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], w16, uxtw]\n"
        "ldrb   w26, [%[t], x27]\n"
        "sub    w26, w26, #1\n"
        "strb   w26, [%[t], x27]\n"
        : [q] "+r"(q), [it] "+r"(trips), [mx] "+w"(mx)
        : [w] "w"(w), [pv] "w"(pv), [t] "r"(TBD)
        : "v16", "v17", "v18", "v19", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x19", "x20", "x21", "x26", "x27", "x28", "memory", "cc");
    const uint32x4_t z = vdupq_n_u32(0);
    for (size_t b = nasm; b < nb; b++) {
        const uint8_t *r = p + b * 32;
        uint8x16_t v0 = vld1q_u8(r), v1 = vld1q_u8(r + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint64x2_t A = vreinterpretq_u64_u32(vdotq_u32(z, v0, w)), B = vreinterpretq_u64_u32(vdotq_u32(z, v1, w));
        { uint64_t a0 = vgetq_lane_u64(A, 0), a1 = vgetq_lane_u64(A, 1), b0 = vgetq_lane_u64(B, 0), b1 = vgetq_lane_u64(B, 1);
          TBD[(uint32_t)a0]--; TBD[a0 >> 32]--; TBD[(uint32_t)a1]--; TBD[a1 >> 32]--;
          TBD[(uint32_t)b0]--; TBD[b0 >> 32]--; TBD[(uint32_t)b1]--; TBD[b1 >> 32]--; }
    }
    for (size_t i = nb * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        TBD[RAW_BIAS + (p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]--;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}
static inline __attribute__((always_inline)) void summ_half_asm_dec(const uint8_t *q, int16x8_t *a0, int16x8_t *a1,
                                                                    int16x8_t *a2, int16x8_t *a3,
                                                                    uint8x16_t *VX, uint8x16_t *VN) {
    int16x8_t c0 = *a0, c1 = *a1, c2 = *a2, c3 = *a3; uint8x16_t vx, vn;
#define SGRPD(ZX, ZN) \
        "ldp q0, q1, [%[q]], #32\n ldp q2, q3, [%[q]], #32\n ldp q4, q5, [%[q]], #32\n ldp q6, q7, [%[q]], #32\n" \
        "sadalp %[c0].8h, v0.16b\n sadalp %[c1].8h, v1.16b\n sadalp %[c2].8h, v2.16b\n sadalp %[c3].8h, v3.16b\n" \
        "sadalp %[c0].8h, v4.16b\n sadalp %[c1].8h, v5.16b\n sadalp %[c2].8h, v6.16b\n sadalp %[c3].8h, v7.16b\n" \
        "smin v24.16b, v0.16b, v1.16b\n smin v25.16b, v2.16b, v3.16b\n smin v26.16b, v4.16b, v5.16b\n smin v27.16b, v6.16b, v7.16b\n" \
        "umax v0.16b, v0.16b, v1.16b\n umax v2.16b, v2.16b, v3.16b\n umax v4.16b, v4.16b, v5.16b\n umax v6.16b, v6.16b, v7.16b\n" \
        "sminp v24.16b, v24.16b, v25.16b\n sminp v26.16b, v26.16b, v27.16b\n umaxp v0.16b, v0.16b, v2.16b\n umaxp v4.16b, v4.16b, v6.16b\n" \
        "sminp " ZX ".16b, v24.16b, v26.16b\n umaxp " ZN ".16b, v0.16b, v4.16b\n"
    __asm__(
        SGRPD("v16", "v20") SGRPD("v17", "v21") SGRPD("v18", "v22") SGRPD("v19", "v23")
        "sminp v16.16b, v16.16b, v17.16b\n sminp v18.16b, v18.16b, v19.16b\n"
        "umaxp v20.16b, v20.16b, v21.16b\n umaxp v22.16b, v22.16b, v23.16b\n"
        "sminp %[vx].16b, v16.16b, v18.16b\n umaxp %[vn].16b, v20.16b, v22.16b\n"
        : [q] "+r"(q), [c0] "+w"(c0), [c1] "+w"(c1), [c2] "+w"(c2), [c3] "+w"(c3), [vx] "=&w"(vx), [vn] "=&w"(vn)
        : "m"(*(const uint8_t (*)[512])q)
        : "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23",
          "v24", "v25", "v26", "v27");
#undef SGRPD
    *a0 = c0; *a1 = c1; *a2 = c2; *a3 = c3;
    *VX = vreinterpretq_u8_s8(vnegq_s8(vreinterpretq_s8_u8(vx)));   /* max count */
    *VN = vmvnq_u8(vn);                                              /* min present count - 1, 255 if none */
}
static inline __attribute__((always_inline)) int32_t summaries8d(uint16x8_t *BT, uint16x8_t *BB) {
    int16x8_t acc0 = vdupq_n_s16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    for (int h = 0; h < 2; h++) {
        uint8x16_t VX, VN;
        summ_half_asm_dec(WIND + 512 * h, &acc0, &acc1, &acc2, &acc3, &VX, &VN);
        uint8x16_t bt = vld1q_u8(BLK31B + 16 * h), bb = vld1q_u8(BLK0B + 16 * h);
        BT[2*h]     = vreinterpretq_u16_u8(vzip1q_u8(bt, VX));
        BT[2*h + 1] = vreinterpretq_u16_u8(vzip2q_u8(bt, VX));
        BB[2*h]     = vreinterpretq_u16_u8(vzip1q_u8(bb, VN));
        BB[2*h + 1] = vreinterpretq_u16_u8(vzip2q_u8(bb, VN));
    }
    return vaddlvq_s16(vaddq_s16(vaddq_s16(acc0, acc1), vaddq_s16(acc2, acc3)));
}
/* candidate keys from the down-counting window: ~s is the biased byte, then as cand_f */
static inline __attribute__((always_inline)) void cand_d(const int *sb, uint16x8_t *S, int top) {
    const uint8x16_t one = vdupq_n_u8(1);
    for (int j = 0; j < 3; j++) {
        uint8x16_t x0 = vmvnq_u8(vld1q_u8(WIND + 32 * sb[j])), x1 = vmvnq_u8(vld1q_u8(WIND + 32 * sb[j] + 16));
        if (top) { x0 = vaddq_u8(x0, one); x1 = vaddq_u8(x1, one); }
        S[4*j]     = vshll_n_u8(vget_low_u8(x0), 7); S[4*j + 1] = vshll_high_n_u8(x0, 7);
        S[4*j + 2] = vshll_n_u8(vget_low_u8(x1), 7); S[4*j + 3] = vshll_high_n_u8(x1, 7);
    }
}
static inline __attribute__((always_inline)) ans_t select_net_dec(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top_s(tree4_top(BT), mt); lanes_bot_s(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint16x8_t T[12], B[12];
    cand_d(st, T, 1); cand_d(sbb, B, 0);
    for (int k = 0; k < 12; k++) {
        T[k] = vorrq_u16(T[k], vld1q_u16(TOPLOW96 + 8 * k));
        B[k] = vaddq_u16(B[k], vld1q_u16(POS96 + 8 * k));
    }
    tri16 t0 = tree4_top(T), t1 = tree4_top(T + 4), t2 = tree4_top(T + 8);
    tri16 b0 = tree4_bot(B), b1 = tree4_bot(B + 4), b2 = tree4_bot(B + 8);
    MRG(vmaxq_u16, vminq_u16, t0, t1); MRG(vmaxq_u16, vminq_u16, t0, t2);
    MRG(vminq_u16, vmaxq_u16, b0, b1); MRG(vminq_u16, vmaxq_u16, b0, b2);
    uint16_t kt[3], kb[3];
    lanes_top_s(t0, kt); lanes_bot_s(b0, kb);
    
    uint64_t p1 = (uint64_t)pos_to_id3(st[0], st[1], st[2], 127u - (kt[0] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[1] & 127u)) *
                  pos_to_id3(st[0], st[1], st[2], 127u - (kt[2] & 127u));
    uint64_t q2 = (uint64_t)pos_to_id3(sbb[0], sbb[1], sbb[2], kb[0] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[1] & 127u) *
                  pos_to_id3(sbb[0], sbb[1], sbb[2], kb[2] & 127u);
    return (ans_t){ p1, kb[2] >= 32640 ? 0 : q2 };
}
static __attribute__((noinline)) ans_t select_net_dec_ool(const uint16x8_t *BT, const uint16x8_t *BB) {
    ans_t a = select_net_dec(BT, BB); zero_wind(); return a;
}
static inline __attribute__((always_inline)) ans_t select_thr_dec(const uint16x8_t *BT, const uint16x8_t *BB) {
    uint16_t mt[3], mb[3];
    lanes_top_s(tree4_top(BT), mt); lanes_bot_s(tree4_bot(BB), mb);
    int st[3] = {31 - (mt[0] & 31), 31 - (mt[1] & 31), 31 - (mt[2] & 31)};
    int sbb[3] = {mb[0] & 31, mb[1] & 31, mb[2] & 31};
    sort3_bf(st); sort3_bf(sbb);
    uint32_t M3 = mt[2] >> 8;                    /* third block's max count (0: no present ID) */
    uint32_t m3 = mb[2] >> 8;                    /* third block's min present count - 1 (255: none) */
    if (M3 == 0 || m3 > 127) { THR_STAT(0); return select_net_dec_ool(BT, BB); }
    uint8x16_t X[6], Y[6], G[6], E[6], L[6], F[6];
    for (int j = 0; j < 3; j++) {
        X[2*j] = vld1q_u8(WIND + 32 * st[j]); X[2*j + 1] = vld1q_u8(WIND + 32 * st[j] + 16);
        Y[2*j] = vld1q_u8(WIND + 32 * sbb[j]); Y[2*j + 1] = vld1q_u8(WIND + 32 * sbb[j] + 16);
    }
    for (int k = 0; k < 6; k++) { X[k] = vmvnq_u8(X[k]); Y[k] = vmvnq_u8(Y[k]); }   /* ~(-c) = c - 1 */
    const int8x16_t tT = vdupq_n_s8((int8_t)(M3 - 1));
    const uint8x16_t tTu = vdupq_n_u8((uint8_t)(M3 - 1)), tB = vdupq_n_u8((uint8_t)m3);
    int8x16_t ng = vdupq_n_s8(0), nl = vdupq_n_s8(0);
    for (int k = 0; k < 6; k++) {
        G[k] = vcgtq_s8(vreinterpretq_s8_u8(X[k]), tT);      /* count > M3 (absent: -1, never) */
        E[k] = vceqq_u8(X[k], tTu);                          /* count == M3 */
        L[k] = vcltq_u8(Y[k], tB);                           /* present count - 1 < m3 */
        F[k] = vceqq_u8(Y[k], tB);                           /* present count - 1 == m3 */
        ng = vaddq_s8(ng, vreinterpretq_s8_u8(G[k])); nl = vaddq_s8(nl, vreinterpretq_s8_u8(L[k]));
    }
    uint32_t ngt = (uint32_t)(-vaddvq_s8(ng)), nlt = (uint32_t)(-vaddvq_s8(nl));
    if (ngt > 2 || nlt > 2) { THR_STAT(1); return select_net_dec_ool(BT, BB); }
    THR_STAT(2);
    m128 g, e, l, f;
    pack_masks(G, E, &g, &e); pack_masks(L, F, &l, &f);
    zero_wind();
    uint64_t p1 = prod_sel(g, e, 3 - ngt, st[0], st[1], st[2]);
    uint64_t p2 = prod_sel(l, f, 3 - nlt, sbb[0], sbb[1], sbb[2]);
    return (ans_t){ p1, p2 };
}
static ans_t solve_v58(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (!count_raw8_p5d(p, n)) { memset(TBD_raw, 0, sizeof TBD_raw); return solve_general(p, n); }
    uint16x8_t BT[4], BB[4];
    if (summaries8d(BT, BB) != -(int32_t)(n / 4)) { zero_wind(); return solve_v33(p, n); }
    return select_thr_dec(BT, BB);
}

/* v59: blocks of 16 IDs (64 blocks). Each 16-byte vector of the window is one block, so the
   summaries are four pairwise levels per group of 16 blocks (60 smaxp + 60 uminp in all), the
   block keys are (count << 8) | (63 - blk), and stage 1 merges 8 key vectors instead of 4. The
   payoff is in stage 2: the three candidate blocks hold 48 IDs, so every candidate mask fits in
   one 64-bit register (no two-word bit scans), and only 3 vectors per side are loaded. The
   network fallback works on 48 candidate keys (6 vectors). Same counting loop and biased
   counters as v57. 
   RESULT (VM, medians of 41 x 4,000): no gain. The summaries cost more (20.7 vs 18.5 ns alone:
   every level is pairwise, and twice the block keys to build), count + summaries + stage 1 is
   6-13 ns slower (8 key vectors to merge instead of 4), and the shorter stage 2 does not win it
   back: whole v59 476-486 ns against v57's 468-484 in the same runs. Correct on 20,000 extra
   random inputs (13,770 taking the shortcut, 5,200 the network). Native numbers: next run. */
static const uint8_t BLK63B[64] __attribute__((aligned(16))) = {
    63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,
    31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0};
static const uint8_t BLK0B64[64] __attribute__((aligned(16))) = {
    0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,
    32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63};
/* one group of 16 blocks (256 bytes): per-block signed max and unsigned min, sum into the accumulators */
static inline __attribute__((always_inline)) void summ16_group_asm(const uint8_t *q, int16x8_t *a0, int16x8_t *a1,
                                                                   int16x8_t *a2, int16x8_t *a3,
                                                                   uint8x16_t *VX, uint8x16_t *VN) {
    int16x8_t c0 = *a0, c1 = *a1, c2 = *a2, c3 = *a3; uint8x16_t vx, vn;
    __asm__(
        "ldp q0, q1, [%[q]]\n ldp q2, q3, [%[q], #32]\n ldp q4, q5, [%[q], #64]\n ldp q6, q7, [%[q], #96]\n"
        "ldp q16, q17, [%[q], #128]\n ldp q18, q19, [%[q], #160]\n ldp q20, q21, [%[q], #192]\n ldp q22, q23, [%[q], #224]\n"
        "sadalp %[c0].8h, v0.16b\n sadalp %[c1].8h, v1.16b\n sadalp %[c2].8h, v2.16b\n sadalp %[c3].8h, v3.16b\n"
        "sadalp %[c0].8h, v4.16b\n sadalp %[c1].8h, v5.16b\n sadalp %[c2].8h, v6.16b\n sadalp %[c3].8h, v7.16b\n"
        "sadalp %[c0].8h, v16.16b\n sadalp %[c1].8h, v17.16b\n sadalp %[c2].8h, v18.16b\n sadalp %[c3].8h, v19.16b\n"
        "sadalp %[c0].8h, v20.16b\n sadalp %[c1].8h, v21.16b\n sadalp %[c2].8h, v22.16b\n sadalp %[c3].8h, v23.16b\n"
        "smaxp v24.16b, v0.16b, v1.16b\n smaxp v25.16b, v2.16b, v3.16b\n smaxp v26.16b, v4.16b, v5.16b\n smaxp v27.16b, v6.16b, v7.16b\n"
        "smaxp v28.16b, v16.16b, v17.16b\n smaxp v29.16b, v18.16b, v19.16b\n smaxp v30.16b, v20.16b, v21.16b\n smaxp v31.16b, v22.16b, v23.16b\n"
        "uminp v0.16b, v0.16b, v1.16b\n uminp v2.16b, v2.16b, v3.16b\n uminp v4.16b, v4.16b, v5.16b\n uminp v6.16b, v6.16b, v7.16b\n"
        "uminp v16.16b, v16.16b, v17.16b\n uminp v18.16b, v18.16b, v19.16b\n uminp v20.16b, v20.16b, v21.16b\n uminp v22.16b, v22.16b, v23.16b\n"
        "smaxp v24.16b, v24.16b, v25.16b\n smaxp v26.16b, v26.16b, v27.16b\n smaxp v28.16b, v28.16b, v29.16b\n smaxp v30.16b, v30.16b, v31.16b\n"
        "uminp v0.16b, v0.16b, v2.16b\n uminp v4.16b, v4.16b, v6.16b\n uminp v16.16b, v16.16b, v18.16b\n uminp v20.16b, v20.16b, v22.16b\n"
        "smaxp v24.16b, v24.16b, v26.16b\n smaxp v28.16b, v28.16b, v30.16b\n uminp v0.16b, v0.16b, v4.16b\n uminp v16.16b, v16.16b, v20.16b\n"
        "smaxp %[vx].16b, v24.16b, v28.16b\n uminp %[vn].16b, v0.16b, v16.16b\n"
        : [c0] "+w"(c0), [c1] "+w"(c1), [c2] "+w"(c2), [c3] "+w"(c3), [vx] "=&w"(vx), [vn] "=&w"(vn)
        : [q] "r"(q), "m"(*(const uint8_t (*)[256])q)
        : "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23",
          "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31");
    *a0 = c0; *a1 = c1; *a2 = c2; *a3 = c3;
    *VX = vaddq_u8(vx, vdupq_n_u8(1)); *VN = vn;
}
static inline __attribute__((always_inline)) int32_t summaries16b(uint16x8_t *BT, uint16x8_t *BB) {
    int16x8_t acc0 = vdupq_n_s16(0), acc1 = acc0, acc2 = acc0, acc3 = acc0;
    for (int g = 0; g < 4; g++) {
        uint8x16_t VX, VN;
        summ16_group_asm(WIN8F + 256 * g, &acc0, &acc1, &acc2, &acc3, &VX, &VN);
        uint8x16_t bt = vld1q_u8(BLK63B + 16 * g), bb = vld1q_u8(BLK0B64 + 16 * g);
        BT[2*g]     = vreinterpretq_u16_u8(vzip1q_u8(bt, VX));
        BT[2*g + 1] = vreinterpretq_u16_u8(vzip2q_u8(bt, VX));
        BB[2*g]     = vreinterpretq_u16_u8(vzip1q_u8(bb, VN));
        BB[2*g + 1] = vreinterpretq_u16_u8(vzip2q_u8(bb, VN));
    }
    return vaddlvq_s16(vaddq_s16(vaddq_s16(acc0, acc1), vaddq_s16(acc2, acc3)));
}
static inline __attribute__((always_inline)) tri16 tree8_top(const uint16x8_t *A) {
    tri16 x = tree4_top(A), y = tree4_top(A + 4);
    MRG(vmaxq_u16, vminq_u16, x, y); return x;
}
static inline __attribute__((always_inline)) tri16 tree8_bot(const uint16x8_t *A) {
    tri16 x = tree4_bot(A), y = tree4_bot(A + 4);
    MRG(vminq_u16, vmaxq_u16, x, y); return x;
}
static inline __attribute__((always_inline)) tri16 tree6_top(const uint16x8_t *A) {
    const uint16x8_t z = vdupq_n_u16(0);
    tri16 x = tree4_top(A), y = pair_t(A[4], A[5], z);
    MRG(vmaxq_u16, vminq_u16, x, y); return x;
}
static inline __attribute__((always_inline)) tri16 tree6_bot(const uint16x8_t *A) {
    const uint16x8_t f = vdupq_n_u16(0xFFFF);
    tri16 x = tree4_bot(A), y = pair_b(A[4], A[5], f);
    MRG(vminq_u16, vmaxq_u16, x, y); return x;
}
static inline __attribute__((always_inline)) uint32_t pos_to_id16(int s0, int s1, int s2, uint32_t pos) {
    uint32_t j = pos >> 4; int b = j == 0 ? s0 : (j == 1 ? s1 : s2);
    return (uint32_t)b * 16 + (pos & 15);
}
/* stage 1 for 64 blocks: the three best blocks (sorted by index) and the threshold values */
static inline __attribute__((always_inline)) void stage1_16(const uint16x8_t *BT, const uint16x8_t *BB, int *st, int *sbb,
                                                            uint32_t *M3, uint32_t *m3) {
    uint16_t mt[3], mb[3];
    lanes_top_s(tree8_top(BT), mt); lanes_bot_s(tree8_bot(BB), mb);
    st[0] = 63 - (mt[0] & 63); st[1] = 63 - (mt[1] & 63); st[2] = 63 - (mt[2] & 63);
    sbb[0] = mb[0] & 63; sbb[1] = mb[1] & 63; sbb[2] = mb[2] & 63;
    sort3_bf(st); sort3_bf(sbb);
    *M3 = mt[2] >> 8; *m3 = mb[2] >> 8;
}
static const uint16_t TOPLOW48[48] __attribute__((aligned(16))) = {
    127,126,125,124,123,122,121,120,119,118,117,116,115,114,113,112,111,110,109,108,107,106,105,104,
    103,102,101,100,99,98,97,96,95,94,93,92,91,90,89,88,87,86,85,84,83,82,81,80};
/* the network path on 48 candidates (any input the shortcut does not settle) */
static __attribute__((noinline)) ans_t select_net16(const uint16x8_t *BT, const uint16x8_t *BB) {
    int st[3], sbb[3]; uint32_t M3, m3;
    stage1_16(BT, BB, st, sbb, &M3, &m3);
    uint16x8_t T[6], B[6];
    const uint8x16_t one = vdupq_n_u8(1);
    for (int j = 0; j < 3; j++) {
        uint8x16_t x = vaddq_u8(vld1q_u8(WIN8F + 16 * st[j]), one), y = vld1q_u8(WIN8F + 16 * sbb[j]);
        T[2*j] = vshll_n_u8(vget_low_u8(x), 7); T[2*j + 1] = vshll_high_n_u8(x, 7);
        B[2*j] = vshll_n_u8(vget_low_u8(y), 7); B[2*j + 1] = vshll_high_n_u8(y, 7);
    }
    for (int k = 0; k < 6; k++) {
        T[k] = vorrq_u16(T[k], vld1q_u16(TOPLOW48 + 8 * k));            /* (c << 7) | (127 - pos) */
        B[k] = vaddq_u16(B[k], vld1q_u16(POS96 + 8 * k));               /* ((c - 1) << 7) + pos   */
    }
    uint16_t kt[3], kb[3];
    lanes_top_s(tree6_top(T), kt); lanes_bot_s(tree6_bot(B), kb);
    fill_window8f();
    uint64_t p1 = (uint64_t)pos_to_id16(st[0], st[1], st[2], 127u - (kt[0] & 127u)) *
                  pos_to_id16(st[0], st[1], st[2], 127u - (kt[1] & 127u)) *
                  pos_to_id16(st[0], st[1], st[2], 127u - (kt[2] & 127u));
    uint64_t q2 = (uint64_t)pos_to_id16(sbb[0], sbb[1], sbb[2], kb[0] & 127u) *
                  pos_to_id16(sbb[0], sbb[1], sbb[2], kb[1] & 127u) *
                  pos_to_id16(sbb[0], sbb[1], sbb[2], kb[2] & 127u);
    return (ans_t){ p1, kb[2] >= 32640 ? 0 : q2 };
}
/* 12 byte masks (A, B, C, D: 3 blocks each) to four 48-bit masks */
static inline __attribute__((always_inline)) void pack48(const uint8x16_t *A, const uint8x16_t *B, const uint8x16_t *C,
                                                         const uint8x16_t *D, uint64_t *ma, uint64_t *mb, uint64_t *mc, uint64_t *md) {
    static const uint8_t BW[16] __attribute__((aligned(16))) = {1,2,4,8,16,32,64,128,1,2,4,8,16,32,64,128};
    const uint8x16_t w = vld1q_u8(BW);
    uint8x16_t P0 = vpaddq_u8(vandq_u8(A[0], w), vandq_u8(A[1], w));
    uint8x16_t P1 = vpaddq_u8(vandq_u8(A[2], w), vandq_u8(B[0], w));
    uint8x16_t P2 = vpaddq_u8(vandq_u8(B[1], w), vandq_u8(B[2], w));
    uint8x16_t P3 = vpaddq_u8(vandq_u8(C[0], w), vandq_u8(C[1], w));
    uint8x16_t P4 = vpaddq_u8(vandq_u8(C[2], w), vandq_u8(D[0], w));
    uint8x16_t P5 = vpaddq_u8(vandq_u8(D[1], w), vandq_u8(D[2], w));
    uint8x16_t Q0 = vpaddq_u8(P0, P1), Q1 = vpaddq_u8(P2, P3), Q2 = vpaddq_u8(P4, P5);
    uint8x16_t R0 = vpaddq_u8(Q0, Q1), R1 = vpaddq_u8(Q2, Q2);
    uint64_t x0 = vgetq_lane_u64(vreinterpretq_u64_u8(R0), 0), x1 = vgetq_lane_u64(vreinterpretq_u64_u8(R0), 1);
    uint64_t y0 = vgetq_lane_u64(vreinterpretq_u64_u8(R1), 0);
    *ma = x0 & 0xFFFFFFFFFFFFull;
    *mb = (x0 >> 48) | ((x1 & 0xFFFFFFFFull) << 16);
    *mc = (x1 >> 32) | ((y0 & 0xFFFFull) << 32);
    *md = y0 >> 16;
}
static inline __attribute__((always_inline)) uint64_t prod_sel64(uint64_t strict, uint64_t eq, uint32_t k, int s0, int s1, int s2) {
    uint64_t e1 = eq & (0 - eq), r1 = eq ^ e1, e2 = r1 & (0 - r1), r2 = r1 ^ e2, e3 = r2 & (0 - r2);
    uint64_t f = e1 | (k >= 2 ? e2 : 0) | (k >= 3 ? e3 : 0);
    uint64_t sel = strict | f, rest = sel & (sel - 1);
    uint32_t p0 = (uint32_t)__builtin_ctzll(sel), p1 = (uint32_t)__builtin_ctzll(rest), p2 = 63u - (uint32_t)__builtin_clzll(sel);
    return (uint64_t)pos_to_id16(s0, s1, s2, p0) * pos_to_id16(s0, s1, s2, p1) * pos_to_id16(s0, s1, s2, p2);
}
static inline __attribute__((always_inline)) ans_t select_thr16(const uint16x8_t *BT, const uint16x8_t *BB) {
    int st[3], sbb[3]; uint32_t M3, m3;
    stage1_16(BT, BB, st, sbb, &M3, &m3);
    if (M3 == 0 || m3 > 127) { THR_STAT(0); return select_net16(BT, BB); }
    uint8x16_t X[3], Y[3], G[3], E[3], L[3], F[3];
    for (int j = 0; j < 3; j++) { X[j] = vld1q_u8(WIN8F + 16 * st[j]); Y[j] = vld1q_u8(WIN8F + 16 * sbb[j]); }
    const int8x16_t tT = vdupq_n_s8((int8_t)(M3 - 1));
    const uint8x16_t tTu = vdupq_n_u8((uint8_t)(M3 - 1)), tB = vdupq_n_u8((uint8_t)m3);
    for (int j = 0; j < 3; j++) {
        G[j] = vcgtq_s8(vreinterpretq_s8_u8(X[j]), tT);
        E[j] = vceqq_u8(X[j], tTu);
        L[j] = vcltq_u8(Y[j], tB);
        F[j] = vceqq_u8(Y[j], tB);
    }
    int8x16_t ng = vaddq_s8(vaddq_s8(vreinterpretq_s8_u8(G[0]), vreinterpretq_s8_u8(G[1])), vreinterpretq_s8_u8(G[2]));
    int8x16_t nl = vaddq_s8(vaddq_s8(vreinterpretq_s8_u8(L[0]), vreinterpretq_s8_u8(L[1])), vreinterpretq_s8_u8(L[2]));
    uint32_t ngt = (uint32_t)(-vaddvq_s8(ng)), nlt = (uint32_t)(-vaddvq_s8(nl));
    if (ngt > 2 || nlt > 2) { THR_STAT(1); return select_net16(BT, BB); }
    THR_STAT(2);
    uint64_t g, e, l, f;
    pack48(G, E, L, F, &g, &e, &l, &f);
    fill_window8f();
    return (ans_t){ prod_sel64(g, e, 3 - ngt, st[0], st[1], st[2]), prod_sel64(l, f, 3 - nlt, sbb[0], sbb[1], sbb[2]) };
}
static ans_t solve_v59(const uint8_t *p, size_t n) {
    if (n % 4 || n / 4 > 65535) return solve_neon3(p, n);
    if (__builtin_expect(!tb8f_ready, 0)) { fill_window8f(); tb8f_ready = 1; }
    if (!count_raw8_p5f(p, n)) { memset(TB8F, 0, sizeof TB8F); fill_window8f(); return solve_general(p, n); }
    uint16x8_t BT[8], BB[8];
    if (summaries16b(BT, BB) != (int32_t)(n / 4) - 1024) { fill_window8f(); return solve_v33(p, n); }
    return select_thr16(BT, BB);
}

typedef ans_t (*solve_t)(const uint8_t *, size_t);
static const struct { const char *name; solve_t f; int rev; } VERS[] = {
    {"v7  baseline (umov IDs, memset, v6 scan)", solve_v7},
    {"v10 trick 2: zero in the merge", solve_v10},
    {"v11 trick 3: offsets in vector, 64-bit moves", solve_v11},
    {"v12 tricks 4+5: fused merge, vector select", solve_v12},
    {"v13 trick 6: packed keys, 9-instr insert", solve_v13},
    {"v14 trick 7: 4 x 16-bit tables", solve_v14},
    {"v15 trick 7: 2 x 16-bit tables", solve_v15},
    {"v16 trick 7: 8 byte tables, stride 1088", solve_v16},
    {"v17 trick 8: pipelined counting", solve_v17},
    {"v18 tricks 2-5, counting loop in assembly", solve_v18},
    {"v19 v17 + v15: pipelined, 2 x 16-bit tables", solve_v19},
    {"v20 pipelined, 4 x 16-bit tables", solve_v20},
    {"v21 pipelined, 1 x 16-bit table", solve_v21},
    {"v22 v19 + synthesized mask (offset in udot)", solve_v22},
    {"v23 v21, half the records by SWAR", solve_v23},
    {"v24 v21, all records by SWAR (no vector)", solve_v24},
    {"v25 raw dot, no mask, 1 table, no copy (C)", solve_v25},
    {"v26 v25 with the counting loop in asm (42 uops/8)", solve_v26},
    {"v27 v26 + 16-bit keys (orn), 16-ID blocks", solve_v27},
    {"v28 v26 + 16-bit keys (orn), 32-ID blocks", solve_v28},
    {"v29 v28 + saturating guard + vector epilogue", solve_v29},
    {"v30 v29 with 64-ID blocks", solve_v30},
    {"v31 v29, validation in a separate pass", solve_v31},
    {"v32 v29 + count-level block summaries", solve_v32},
    {"v33 v29, top/bottom rounds interleaved", solve_v33},
    {"v34 v32, top/bottom rounds interleaved", solve_v34},
    {"v35 byte counters + sum check, candidate blocks", solve_v35},
    {"v36 v35 with transpose-reduced summaries", solve_v36},
    {"v37 v36 + zero during select, udot sum", solve_v37},
    {"v38 v37 with streamed reduction (no spills)", solve_v38},
    {"v39 v38, increments before the next parse", solve_v39},
    {"v40 v38, parse halves interleaved with increments", solve_v40},
    {"v41 v38 with a three-stage counting pipeline", solve_v41},
    {"v42 four-stage pipeline (pairs split late)", solve_v42},
    {"v43 five-stage pipeline (pairs split late)", solve_v43},
    {"v44 nibble indices, masked, sparse 1 MB table", solve_v44, 1},
    {"v46 four-stage pipeline with LSE staddb", solve_v46},
    {"v47 v43 + sorting-network selection", solve_v47},
    {"v48 v47 with merge trees across lanes", solve_v48},
    {"v49 v48 with branch-free, spill-free glue", solve_v49},
    {"v50 v49 with counters biased by -1", solve_v50},
    {"v51 v50 with two tables in turn", solve_v51},
    {"v52 v50 with serial cross-lane reductions", solve_v52},
    {"v53 v52 with the threshold shortcut", solve_v53},
    {"v54 v53 with spill-free summaries", solve_v54},
    {"v55 v54 with asm summaries, fallback out of line", solve_v55},
    {"v56a v55, two tables, refill before summaries", solve_v56a},
    {"v56b v55, two tables, refill before selection", solve_v56b},
    {"v57 v55 with zipped block keys", solve_v57},
    {"v58 v57 counting down, zeroed window (DC ZVA on Apple)", solve_v58},
    {"v59 v57 with blocks of 16 IDs, 64-bit masks", solve_v59},
};
#define NV (int)(sizeof VERS / sizeof VERS[0])
/* v7/v8 clear the shared byte tables B8 on entry and leave their counts behind; v10 clears them
   on exit instead and expects them clear on entry. The tests clear B8 after every call so one
   version's leftovers do not reach the next (before the boundary test, v10 read v7's counts on
   top of its own: doubled counts rank the same, so only counts above 127 exposed it). */
static ans_t test_ver(int k, const uint8_t *p, size_t n) {
    ans_t a = VERS[k].f(p, n);
    memset(B8, 0, sizeof B8);
    return a;
}

/* ======================= randomized self-test against the general solver ======================= */
static uint64_t rs = 88172645463325252ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static long selftest(int cases) {
    static uint8_t in[4 * 2200];
    long bad = 0;
    for (int c = 0; c < cases; c++) {
        int kind = c % 6;
        size_t r = 1 + rnd() % (kind == 5 ? 2100 : 1975);           /* kind 5 also covers the fallbacks */
        uint32_t range = kind == 0 ? 1000 : kind == 1 ? 10 : kind == 2 ? 2 : kind == 3 ? 1 : kind == 4 ? 37 : 1000;
        for (size_t i = 0; i < r; i++) {
            uint32_t v = kind == 4 && (rnd() & 1) ? 999 - (uint32_t)(rnd() % 3) : (uint32_t)(rnd() % range) * (kind == 1 ? 97 : 1) % 1000;
            in[4*i] = '0' + v / 100; in[4*i+1] = '0' + v / 10 % 10; in[4*i+2] = '0' + v % 10; in[4*i+3] = '\n';
        }
        if (c % 97 == 0) in[4 * (rnd() % r) + 1] = 'x';                 /* malformed: fallback path */
        if (c % 13 == 5) in[rnd() % (4 * r)] = (uint8_t)rnd();            /* any byte, anywhere (incl. >= 0x80) */
        ans_t ref0 = solve_general(in, 4 * r), refr = solve_general_rev(in, 4 * r);
        for (int k = 0; k < NV; k++) {
            ans_t a = test_ver(k, in, 4 * r), ref = VERS[k].rev ? refr : ref0;
            if (a.p1 != ref.p1 || a.p2 != ref.p2) {
                if (bad < 5) printf("  MISMATCH %s: case %d (kind %d, %zu records): %llu %llu vs %llu %llu\n", VERS[k].name, c, kind, r,
                                    (unsigned long long)a.p1, (unsigned long long)a.p2, (unsigned long long)ref.p1, (unsigned long long)ref.p2);
                bad++;
            }
        }
    }
    return bad;
}

/* inputs with tens of thousands of records and heavily repeated IDs (counts far above 255 and
   4096): exercises the 16-bit tables, the 32-bit selection path and the bottom-key threshold */
static long selftest_big(void) {
    static uint8_t in[4 * 65535];
    long bad = 0;
    static const struct { int distinct; int records; } C[] = {
        {3, 15000}, {4, 20000}, {5, 65535}, {1000, 65535}, {3, 12299}, {7, 30001}, {2, 9000}, {1, 5000}};
    for (unsigned c = 0; c < sizeof C / sizeof C[0]; c++) {
        size_t r = (size_t)C[c].records;
        for (size_t i = 0; i < r; i++) {
            uint32_t v = (uint32_t)((rnd() % (uint64_t)C[c].distinct) * 137 + 11) % 1000;
            if (C[c].distinct <= 7 && (i % 3) == 0) v = (uint32_t)(11 + 137 * (i % (size_t)C[c].distinct)) % 1000;
            in[4*i] = '0' + v / 100; in[4*i+1] = '0' + v / 10 % 10; in[4*i+2] = '0' + v % 10; in[4*i+3] = '\n';
        }
        ans_t ref0 = solve_general(in, 4 * r), refr = solve_general_rev(in, 4 * r);
        for (int k = 0; k < NV; k++) {
            ans_t a = test_ver(k, in, 4 * r), ref = VERS[k].rev ? refr : ref0;
            if (a.p1 != ref.p1 || a.p2 != ref.p2) {
                if (bad < 5) printf("  MISMATCH (big) %s: %d distinct, %zu records: %llu %llu vs %llu %llu\n", VERS[k].name,
                                    C[c].distinct, r, (unsigned long long)a.p1, (unsigned long long)a.p2,
                                    (unsigned long long)ref.p1, (unsigned long long)ref.p2);
                bad++;
            }
        }
    }
    return bad;
}

/* counts at the byte-counter boundaries: one or two IDs repeated k times (k around 128, 256, 384,
   512) among random filler, with ties at the boundary; every version against the general solver */
static long selftest_edge(void) {
    static uint8_t in[4 * 4096];
    static const int K[] = {1, 2, 127, 128, 129, 130, 254, 255, 256, 257, 258, 383, 384, 385, 511, 512, 513};
    long bad = 0, cases = 0;
    for (unsigned a = 0; a < sizeof K / sizeof K[0]; a++)
        for (int variant = 0; variant < 4; variant++) {
            size_t r = 0;
            uint32_t ida = (uint32_t)(rnd() % 1000), idb = (uint32_t)(rnd() % 1000);
            int ka = K[a], kb = variant == 0 ? 0 : variant == 1 ? K[a] : variant == 2 ? K[a] + 1 : 3;
            for (int i = 0; i < ka; i++) { uint32_t v = ida; in[4*r] = '0' + v / 100; in[4*r+1] = '0' + v / 10 % 10; in[4*r+2] = '0' + v % 10; in[4*r+3] = '\n'; r++; }
            for (int i = 0; i < kb; i++) { uint32_t v = idb; in[4*r] = '0' + v / 100; in[4*r+1] = '0' + v / 10 % 10; in[4*r+2] = '0' + v % 10; in[4*r+3] = '\n'; r++; }
            size_t fill = 8 + rnd() % 600;
            for (size_t i = 0; i < fill; i++) { uint32_t v = (uint32_t)(rnd() % 1000); in[4*r] = '0' + v / 100; in[4*r+1] = '0' + v / 10 % 10; in[4*r+2] = '0' + v % 10; in[4*r+3] = '\n'; r++; }
            for (size_t i = r - 1; i > 0; i--) { size_t j = rnd() % (i + 1); uint32_t t; memcpy(&t, in + 4*i, 4); memcpy(in + 4*i, in + 4*j, 4); memcpy(in + 4*j, &t, 4); }
            ans_t ref0 = solve_general(in, 4 * r), refr = solve_general_rev(in, 4 * r);
            for (int k = 0; k < NV; k++) {
                ans_t x = test_ver(k, in, 4 * r), ref = VERS[k].rev ? refr : ref0;
                if (x.p1 != ref.p1 || x.p2 != ref.p2) {
                    if (bad < 5) printf("  MISMATCH (edge) %s: k=%d,%d records %zu\n", VERS[k].name, ka, kb, r);
                    bad++;
                }
            }
            cases++;
        }
    printf("boundary counts (k in 1..513 around 128/256/384/512), %ld inputs x %d versions: %ld mismatches\n", cases, NV, bad);
    return bad;
}

/* ======================= trick 1: phase counters ======================= */
static uint16_t P7MAX[64], P7MIN[64];
static uint32_t P12T[64], P12B[64], W12T[64], W12B[64];
static uint64_t ph7_zero(void)   { memset(B8, 0, sizeof B8); BARRIER(B8); return 1; }
static uint64_t ph7_count(void)  { return (uint64_t)count8_umov_nz(G_P, G_N); }
static uint64_t ph7_merge(void)  { merge_v6(0, P7MAX, P7MIN); BARRIER(P7MAX); return P7MAX[3]; }
static uint64_t ph7_scan(void)   { ans_t a = scan_v6(G_N, P7MAX, P7MIN); return a.p1 ^ a.p2; }
static uint64_t ph12_count(void) { return (uint64_t)count_off_u8(G_P, G_N, A8, OFF8A, OFF8B); }
static uint64_t ph12_merge(void) { merge8_keys(A8, 1024, W12T, W12B); BARRIER(W12T); return W12T[3]; }
static uint64_t ph12_copy(void)  { memcpy(W12T, P12T, sizeof P12T); memcpy(W12B, P12B, sizeof P12B); BARRIER(W12T); return W12T[1]; }
static uint64_t ph12_select(void){ memcpy(W12T, P12T, sizeof P12T); memcpy(W12B, P12B, sizeof P12B); BARRIER(W12T); ans_t a = select3(W12T, W12B); return a.p1 ^ a.p2; }

static uint64_t ph19_count(void) { return (uint64_t)count_off_u16_pipe(G_P, G_N, A16, offs(0, 1024, 0, 1024), offs(0, 1024, 0, 1024)); }
static uint64_t ph19_merge(void) { merge16_keys(A16, 2, 1024, W12T, W12B); BARRIER(W12T); return W12T[3]; }
static uint32_t P26T[64], P26B[64];
static uint64_t ph26_count(void) { return (uint64_t)count_raw_asm(G_P, G_N); }
static uint64_t ph26_summ(void)  { summaries(WIN, P26T, P26B); BARRIER(P26T); return P26T[3]; }
static uint64_t ph26_select(void){ memcpy(W12T, P26T, sizeof P26T); memcpy(W12B, P26B, sizeof P26B); BARRIER(W12T); ans_t a = select3p(WIN, W12T, W12B); return a.p1 ^ a.p2; }
static uint64_t ph26_zero(void)  { zero_window(); BARRIER(TB); return 1; }
static uint16_t P27T[64] __attribute__((aligned(16))), P27B[64] __attribute__((aligned(16)));
static uint16_t W27T[64] __attribute__((aligned(16))), W27B[64] __attribute__((aligned(16)));
static uint64_t ph27_summ(void)  { int ok = summaries16(WIN, 32, P27T, P27B); BARRIER(P27T); return P27T[3] + ok; }
static uint64_t ph27_select(void){ memcpy(W27T, P27T, sizeof P27T); memcpy(W27B, P27B, sizeof P27B); BARRIER(W27T); ans_t a = select16(WIN, 32, W27T, W27B); return a.p1 ^ a.p2; }
static uint64_t ph29_count(void) { return (uint64_t)count_raw_asm2(G_P, G_N); }
static uint64_t ph29_summ(void)  { summaries16s(WIN, 32, P27T, P27B); BARRIER(P27T); return P27T[3]; }
static uint64_t ph29_select(void){ memcpy(W27T, P27T, sizeof P27T); memcpy(W27B, P27B, sizeof P27B); BARRIER(W27T); ans_t a = {0, 0}; select16s(WIN, 32, W27T, W27B, &a); return a.p1 ^ a.p2; }
static uint32_t P32T[32] __attribute__((aligned(16))), P32B[32] __attribute__((aligned(16)));
static uint32_t W32T[32] __attribute__((aligned(16))), W32B[32] __attribute__((aligned(16)));
static uint64_t ph32_summ(void)  { summaries_cnt(WIN, P32T, P32B); BARRIER(P32T); return P32T[3]; }
static uint64_t ph32_select(void){ memcpy(W32T, P32T, sizeof P32T); memcpy(W32B, P32B, sizeof P32B); BARRIER(W32T); ans_t a = {0, 0}; select_cnt(WIN, W32T, W32B, &a); return a.p1 ^ a.p2; }
static uint64_t ph33_select(void){ memcpy(W27T, P27T, sizeof P27T); memcpy(W27B, P27B, sizeof P27B); BARRIER(W27T); ans_t a = {0, 0}; select16i(WIN, W27T, W27B, &a); return a.p1 ^ a.p2; }
static uint64_t ph34_select(void){ memcpy(W32T, P32T, sizeof P32T); memcpy(W32B, P32B, sizeof P32B); BARRIER(W32T); ans_t a = {0, 0}; select_cnt_i(WIN, W32T, W32B, &a); return a.p1 ^ a.p2; }
static uint16_t P35T[32] __attribute__((aligned(16))), P35B[32] __attribute__((aligned(16)));
static uint64_t ph35_count(void) { return (uint64_t)count_raw8_asm(G_P, G_N); }
static uint64_t ph35_summ(void)  { uint32_t t = summaries8(P35T, P35B); BARRIER(P35T); return t; }
static uint64_t ph35_select(void){ ans_t a = select_cand(P35T, P35B); return a.p1 ^ a.p2; }
static uint64_t ph35_zero(void)  { zero_window8(); BARRIER(TB8); return 1; }
static uint16x8_t P36T[4], P36B[4];
static uint64_t ph36_summ(void)  { uint32_t t = summaries8t(P36T, P36B); BARRIER(P36T); return t; }
static uint64_t ph38_summ(void)  { uint32_t t = summaries8s(P36T, P36B); BARRIER(P36T); return t; }
static uint64_t ph39_count(void) { return (uint64_t)count_raw8_asm_v39(G_P, G_N); }
static uint64_t ph40_count(void) { return (uint64_t)count_raw8_asm_v40(G_P, G_N); }
static uint64_t ph41_count(void) { return (uint64_t)count_raw8_asm3(G_P, G_N); }
static uint64_t ph42_count(void) { return (uint64_t)count_raw8_p4(G_P, G_N); }
static uint64_t ph43_count(void) { return (uint64_t)count_raw8_p5(G_P, G_N); }
static uint64_t ph44_count(void) { return (uint64_t)count_nib_p4m(G_P, G_N, TBN); }
static uint16x8_t P44T[14], P44B[14];
static uint64_t ph44_summ(void)  { uint32_t t = summaries_nib(TBN, P44T, P44B); BARRIER(P44T); return t; }
static uint64_t ph44_select(void){ ans_t a = select_nib(TBN, P44T, P44B); return a.p1 ^ a.p2; }
static uint64_t ph46_count(void) { return (uint64_t)count_raw8_atomic4(G_P, G_N); }
static solve_t G_F;
static uint64_t run_ver(void) { ans_t a = G_F(G_P, G_N); return a.p1 ^ a.p2; }

#ifndef TRICKS_NO_MAIN
int main(int argc, char **argv) {
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
    const char *path = argc > 1 ? argv[1] : "input.txt";
    long K = argc > 2 ? atol(argv[2]) : 20000;
    static uint8_t buf[1 << 20];
    FILE *fp = fopen(path, "rb"); if (!fp) { perror(path); return 1; }
    size_t n = fread(buf, 1, sizeof buf, fp); fclose(fp);
    G_P = buf; G_N = n;
    int ok = 1;
    printf("bytes %zu, IDs %zu\n", n, n / 4);
    for (int k = 0; k < NV; k++) {
        ans_t a = test_ver(k, buf, n);
        int good = a.p1 == 51261734 && a.p2 == 317759715;
        ok &= good;
        printf("  %-46s %llu %llu %s\n", VERS[k].name, (unsigned long long)a.p1, (unsigned long long)a.p2, good ? "ok" : "WRONG");
    }
    long badsmall = selftest(6000);
    long badbig = selftest_big();
    badbig += selftest_edge();
    long bad = badsmall + badbig;
    printf("all versions equal the Lean-proved answers (51261734, 317759715): %s\n", ok ? "yes" : "NO");
    printf("random self-test, 6000 inputs x %d versions against the general solver: %ld mismatches\n", NV, badsmall);
    printf("large inputs (up to 65535 records, counts up to ~22000), 8 inputs x %d versions: %ld mismatches\n", NV, badbig);
    if (argc > 3 && !strcmp(argv[3], "check")) return !(ok && bad == 0);

    printf("\n-- versions (min over 9 repeats of %ld runs; cycles from hardware counters) --\n", K);
    for (int k = 0; k < NV; k++) { G_F = VERS[k].f; measure(VERS[k].name, run_ver, K, 9, 1); }

    printf("\n-- trick 1: phases of v7 (each phase alone, same data) --\n");
    memset(B8, 0, sizeof B8); count8_umov_nz(buf, n); merge_v6(0, P7MAX, P7MIN);
    measure("v7 scan (block-skipping, scalar)", ph7_scan, K, 9, 1);
    measure("v7 merge + summaries", ph7_merge, K, 9, 1);
    measure("v7 zero tables (memset 8 KB)", ph7_zero, K, 9, 1);
    measure("v7 count (parse + 1970 increments)", ph7_count, K, 9, 1);
    memset(B8, 0, sizeof B8);
    printf("\n-- trick 1: phases of v12 --\n");
    memset(A8, 0, sizeof A8); count_off_u8(buf, n, A8, OFF8A, OFF8B); merge8_keys(A8, 1024, P12T, P12B);
    measure("v12 select (incl. 512 B copy)", ph12_select, K, 9, 1);
    measure("v12   of which the copy", ph12_copy, K, 9, 1);
    measure("v12 merge + zero + summaries", ph12_merge, K, 9, 1);
    measure("v12 count (parse + 1970 increments)", ph12_count, K, 9, 1);
    memset(A8, 0, sizeof A8);
    printf("\n-- trick 1: phases of v19 (select as v12) --\n");
    measure("v19 merge + zero + summaries (2 tables)", ph19_merge, K, 9, 1);
    measure("v19 count (pipelined, 16-bit)", ph19_count, K, 9, 1);
    memset(A16, 0, sizeof A16);
    printf("\n-- trick 1: phases of v26 --\n");
    memset(TB, 0, sizeof TB); count_raw_asm(buf, n); summaries(WIN, P26T, P26B);
    measure("v26 select (incl. 512 B copy)", ph26_select, K, 9, 1);
    measure("v26 summaries (from the table)", ph26_summ, K, 9, 1);
    measure("v26 zero window (2 KB)", ph26_zero, K, 9, 1);
    measure("v26 count (asm, 42 uops / 8 IDs)", ph26_count, K, 9, 1);
    memset(TB, 0, sizeof TB); count_raw_asm(buf, n); summaries16(WIN, 32, P27T, P27B);
    measure("v28 summaries (16-bit keys, 32-ID blocks)", ph27_summ, K, 9, 1);
    measure("v28 select (incl. 256 B copy)", ph27_select, K, 9, 1);
    printf("\n-- trick 1: phases of v29 (zero window as v26) --\n");
    memset(TB, 0, sizeof TB); count_raw_asm2(buf, n); summaries16s(WIN, 32, P27T, P27B);
    measure("v29 summaries (uqshl keys, 32-ID blocks)", ph29_summ, K, 9, 1);
    measure("v29 select (incl. 256 B copy)", ph29_select, K, 9, 1);
    measure("v29 count (asm + vector epilogue)", ph29_count, K, 9, 1);
    memset(TB, 0, sizeof TB); count_raw_asm2(buf, n); summaries_cnt(WIN, P32T, P32B);
    measure("v32 summaries (counts only, packed)", ph32_summ, K, 9, 1);
    measure("v32 select (cached rescans, incl. copy)", ph32_select, K, 9, 1);
    measure("v34 select (interleaved, incl. copy)", ph34_select, K, 9, 1);
    memset(TB, 0, sizeof TB); count_raw_asm2(buf, n); summaries16s(WIN, 32, P27T, P27B);
    measure("v33 select (interleaved, incl. copy)", ph33_select, K, 9, 1);
    printf("\n-- phases of v35 --\n");
    memset(TB8, 0, sizeof TB8); count_raw8_asm(buf, n); summaries8(P35T, P35B);
    measure("v35 summaries (bytes, sum identity)", ph35_summ, K, 9, 1);
    measure("v35 select (candidate blocks)", ph35_select, K, 9, 1);
    measure("v35 zero window (1 KB)", ph35_zero, K, 9, 1);
    measure("v36 summaries (transpose-reduced)", ph36_summ, K, 9, 1);
    measure("v38 summaries (streamed)", ph38_summ, K, 9, 1);
    measure("v35 count (asm, byte counters)", ph35_count, K, 9, 1);
    measure("v39 count (increments first)", ph39_count, K, 9, 1);
    measure("v40 count (interleaved halves)", ph40_count, K, 9, 1);
    measure("v41 count (three-stage pipeline)", ph41_count, K, 9, 1);
    measure("v42 count (four stages)", ph42_count, K, 9, 1);
    measure("v43 count (five stages)", ph43_count, K, 9, 1);
    measure("v44 count (nibbles, masked)", ph44_count, K, 9, 1);
    measure("v46 count (staddb)", ph46_count, K, 9, 1);
    memset(TBN, 0, sizeof TBN); count_nib_p4m(buf, n, TBN); summaries_nib(TBN, P44T, P44B);
    measure("v44 summaries (100 groups)", ph44_summ, K, 9, 1);
    measure("v44 select (candidate groups)", ph44_select, K, 9, 1);
    memset(TBN, 0, sizeof TBN);

    memset(TB8, 0, sizeof TB8);
    memset(TB, 0, sizeof TB);
    memset(TB, 0, sizeof TB);
    measure("empty call (harness overhead)", mb_empty, K * 10, 9, 1);
    return 0;
}
#endif
