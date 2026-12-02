/* Day 1 on the M2: implementations, machine microbenchmarks and a counter harness.
   AI-assisted (Claude), human review required.  NOT verified by Lean (see README: trust boundary).

   cc -O3 -mcpu=apple-m2 day01_perf.c -o day01_perf && ./day01_perf ../input.txt

   Counters: proc_pid_rusage(RUSAGE_INFO_V4) gives this process's instructions retired and core
   cycles without root. Every measurement runs K iterations between two counter reads; the harness
   repeats that R times and reports the minimum cycles (noise only adds cycles) and the
   instruction count (deterministic up to loop overhead). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <arm_neon.h>
#ifdef __APPLE__
#include <libproc.h>
#include <sys/resource.h>
#include <pthread.h>
#include <unistd.h>
#endif

#define BARRIER(p) __asm__ volatile("" : : "r"(p) : "memory")
#ifdef MCA            /* region markers for llvm-mca (separate compile; not used for timing) */
#define MCA_BEGIN __asm__ volatile("// LLVM-MCA-BEGIN neon2_loop")
#define MCA_END   __asm__ volatile("// LLVM-MCA-END")
#else
#define MCA_BEGIN
#define MCA_END
#endif

/* ---------------- counters ---------------- */
static void counters(uint64_t *ins, uint64_t *cyc) {
#ifdef __APPLE__
    struct rusage_info_v4 ri;
    proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ri);
    *ins = ri.ri_instructions; *cyc = ri.ri_cycles;
#else
    *ins = 0; *cyc = 0;           /* not available here (qemu correctness runs) */
#endif
}
static uint64_t now_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000ull + t.tv_nsec; }

/* ---------------- result of both parts ---------------- */
typedef struct { uint64_t p1, p2; } ans_t;

/* top-3 / bottom-3 insertion with keys (key 0 = empty), as in Day01/Fast.lean `ins` */
typedef struct { uint32_t a, ka, b, kb, c, kc; } best_t;
static inline void ins(best_t *s, uint32_t x, uint32_t k) {
    if (k > s->ka)      { s->c = s->b; s->kc = s->kb; s->b = s->a; s->kb = s->ka; s->a = x; s->ka = k; }
    else if (k > s->kb) { s->c = s->b; s->kc = s->kb; s->b = x; s->kb = k; }
    else if (k > s->kc) { s->c = x; s->kc = k; }
}

/* ---------------- v0: general scalar (any whitespace-separated decimal IDs < 1000) ---------------- */
static ans_t solve_general(const uint8_t *p, size_t n) {
    uint32_t cnt[1000] = {0}; uint32_t cur = 0; int in = 0;
    for (size_t i = 0; i < n; i++) {
        unsigned d = (unsigned)p[i] - '0';
        if (d < 10) { cur = cur * 10 + d; in = 1; }
        else if (in) { if (cur < 1000) cnt[cur]++; cur = 0; in = 0; }
    }
    if (in && cur < 1000) cnt[cur]++;
    best_t t = {0}, b = {0};
    for (uint32_t v = 0; v < 1000; v++) {
        ins(&t, v, cnt[v] + 1);
        ins(&b, v, cnt[v] ? (uint32_t)n + 2 - cnt[v] : 0);
    }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}

/* fixed-width format: every record is 3 digits + '\n' */
static int fixed_format(const uint8_t *p, size_t n) {
    if (n % 4) return 0;
    for (size_t i = 0; i < n; i += 4)
        if ((unsigned)(p[i] - '0') > 9 || (unsigned)(p[i+1] - '0') > 9 || (unsigned)(p[i+2] - '0') > 9 || p[i+3] != '\n') return 0;
    return 1;
}

/* ---------------- v1: fixed-width scalar (one 32-bit load per record) ---------------- */
static ans_t solve_fixed_scalar(const uint8_t *p, size_t n) {
    if (!fixed_format(p, n)) return solve_general(p, n);
    uint16_t cnt[1024] = {0};
    for (size_t i = 0; i < n; i += 4) {
        uint32_t x; memcpy(&x, p + i, 4);
        uint32_t id = (x & 255) * 100 + ((x >> 8) & 255) * 10 + ((x >> 16) & 255) - 5328u;
        cnt[id]++;
    }
    best_t t = {0}, b = {0}; uint32_t big = (uint32_t)(n / 4) + 1;
    for (uint32_t v = 0; v < 1000; v++) { uint32_t c = cnt[v]; ins(&t, v, c + 1); ins(&b, v, c ? big + 1 - c : 0); }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}

/* ---------------- v2: NEON UDOT parse (16 bytes -> 4 IDs), 4 sub-histograms ---------------- */
static uint16_t H[4][1024] __attribute__((aligned(64)));
static ans_t solve_neon(const uint8_t *p, size_t n) {
    if (n % 4) return solve_general(p, n);
    memset(H, 0, sizeof H);
    static const uint8_t W[16] = {100,10,1,0, 100,10,1,0, 100,10,1,0, 100,10,1,0};
    static const uint8_t P[16] = {48,48,48,10, 48,48,48,10, 48,48,48,10, 48,48,48,10};
    static const uint8_t L[16] = {9,9,9,0, 9,9,9,0, 9,9,9,0, 9,9,9,0};
    const uint8x16_t w = vld1q_u8(W), pv = vld1q_u8(P), lim = vld1q_u8(L);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328), mask = vdupq_n_u32(1023);
    uint8x16_t bad = vdupq_n_u8(0);
    size_t i = 0;
    for (; i + 16 <= n; i += 16) {
        uint8x16_t v = vld1q_u8(p + i);
        bad = vorrq_u8(bad, vcgtq_u8(vsubq_u8(v, pv), lim));        /* format check, branch-free */
        uint32x4_t id = vandq_u32(vdotq_u32(init, v, w), mask);     /* 4 IDs; masked: always in bounds */
        H[0][vgetq_lane_u32(id, 0)]++; H[1][vgetq_lane_u32(id, 1)]++;
        H[2][vgetq_lane_u32(id, 2)]++; H[3][vgetq_lane_u32(id, 3)]++;
    }
    for (; i < n; i += 4) {                                          /* tail records (scalar) */
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return solve_general(p, n);
        H[0][(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    if (vmaxvq_u8(bad)) return solve_general(p, n);
    best_t t = {0}, b = {0}; uint32_t big = (uint32_t)(n / 4) + 1;
    for (uint32_t v = 0; v < 1000; v++) {
        uint32_t c = (uint32_t)H[0][v] + H[1][v] + H[2][v] + H[3][v];
        ins(&t, v, c + 1); ins(&b, v, c ? big + 1 - c : 0);
    }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}

/* ---------------- v3: v2 + vectorised merge, scan skips IDs that cannot change the answer ---------------- */
static uint16_t C[1024] __attribute__((aligned(64)));
static ans_t solve_neon2(const uint8_t *p, size_t n) {
    if (n % 4) return solve_general(p, n);
    memset(H, 0, sizeof H);
    static const uint8_t W[16] = {100,10,1,0, 100,10,1,0, 100,10,1,0, 100,10,1,0};
    static const uint8_t P[16] = {48,48,48,10, 48,48,48,10, 48,48,48,10, 48,48,48,10};
    static const uint8_t L[16] = {9,9,9,0, 9,9,9,0, 9,9,9,0, 9,9,9,0};
    const uint8x16_t w = vld1q_u8(W), pv = vld1q_u8(P), lim = vld1q_u8(L);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328), mask = vdupq_n_u32(1023);
    uint8x16_t bad = vdupq_n_u8(0);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {                                    /* 2 blocks per iteration */
        uint8x16_t v0 = vld1q_u8(p + i), v1 = vld1q_u8(p + i + 16);
        bad = vorrq_u8(bad, vorrq_u8(vcgtq_u8(vsubq_u8(v0, pv), lim), vcgtq_u8(vsubq_u8(v1, pv), lim)));
        uint32x4_t a = vandq_u32(vdotq_u32(init, v0, w), mask), c = vandq_u32(vdotq_u32(init, v1, w), mask);
        H[0][vgetq_lane_u32(a, 0)]++; H[1][vgetq_lane_u32(a, 1)]++; H[2][vgetq_lane_u32(a, 2)]++; H[3][vgetq_lane_u32(a, 3)]++;
        H[0][vgetq_lane_u32(c, 0)]++; H[1][vgetq_lane_u32(c, 1)]++; H[2][vgetq_lane_u32(c, 2)]++; H[3][vgetq_lane_u32(c, 3)]++;
    }
    for (; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return solve_general(p, n);
        H[0][(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    if (vmaxvq_u8(bad)) return solve_general(p, n);
    uint16x8_t mx = vdupq_n_u16(0);
    for (int v = 0; v < 1024; v += 8) {                              /* merge + running max (vector) */
        uint16x8_t s = vaddq_u16(vaddq_u16(vld1q_u16(&H[0][v]), vld1q_u16(&H[1][v])),
                                 vaddq_u16(vld1q_u16(&H[2][v]), vld1q_u16(&H[3][v])));
        vst1q_u16(&C[v], s); mx = vmaxq_u16(mx, s);
    }
    best_t t = {0}, b = {0}; uint32_t big = (uint32_t)(n / 4) + 1;
    for (uint32_t v = 0; v < 1000; v++) { uint32_t c = C[v]; ins(&t, v, c + 1); ins(&b, v, c ? big + 1 - c : 0); }
    (void)mx;
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}

/* ---------------- v4: IDs narrowed to 16 bits and reloaded (no lane moves, scaled addressing) ---------------- */
static ans_t solve_neon3(const uint8_t *p, size_t n) {
    if (n % 4) return solve_general(p, n);
    memset(H, 0, sizeof H);
    static const uint8_t W[16] = {100,10,1,0, 100,10,1,0, 100,10,1,0, 100,10,1,0};
    static const uint8_t P[16] = {48,48,48,10, 48,48,48,10, 48,48,48,10, 48,48,48,10};
    static const uint8_t L[16] = {9,9,9,0, 9,9,9,0, 9,9,9,0, 9,9,9,0};
    const uint8x16_t w = vld1q_u8(W), pv = vld1q_u8(P), lim = vld1q_u8(L);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328);
    const uint16x8_t mask = vdupq_n_u16(1023);
    uint8x16_t bad = vdupq_n_u8(0);
    uint16_t ids[8] __attribute__((aligned(16)));
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        uint8x16_t v0 = vld1q_u8(p + i), v1 = vld1q_u8(p + i + 16);
        bad = vorrq_u8(bad, vorrq_u8(vcgtq_u8(vsubq_u8(v0, pv), lim), vcgtq_u8(vsubq_u8(v1, pv), lim)));
        uint16x8_t id = vandq_u16(vcombine_u16(vmovn_u32(vdotq_u32(init, v0, w)), vmovn_u32(vdotq_u32(init, v1, w))), mask);
        vst1q_u16(ids, id);
        BARRIER(ids);
        H[0][ids[0]]++; H[1][ids[1]]++; H[2][ids[2]]++; H[3][ids[3]]++;
        H[0][ids[4]]++; H[1][ids[5]]++; H[2][ids[6]]++; H[3][ids[7]]++;
    }
    for (; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return solve_general(p, n);
        H[0][(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    if (vmaxvq_u8(bad)) return solve_general(p, n);
    for (int v = 0; v < 1024; v += 8)
        vst1q_u16(&C[v], vaddq_u16(vaddq_u16(vld1q_u16(&H[0][v]), vld1q_u16(&H[1][v])),
                                   vaddq_u16(vld1q_u16(&H[2][v]), vld1q_u16(&H[3][v]))));
    best_t t = {0}, b = {0}; uint32_t big = (uint32_t)(n / 4) + 1;
    for (uint32_t v = 0; v < 1000; v++) { uint32_t c = C[v]; ins(&t, v, c + 1); ins(&b, v, c ? big + 1 - c : 0); }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}

/* ---------------- v5: 8 byte-counter tables (the ID is the byte offset: no scaling) ---------------- */
static uint8_t B8[8][1024] __attribute__((aligned(64)));
/* the v5 counting pass; returns 0 when the input is not in the fixed-width format */
static int count8(const uint8_t *p, size_t n) {
    memset(B8, 0, sizeof B8);
    static const uint8_t W[16] = {100,10,1,0, 100,10,1,0, 100,10,1,0, 100,10,1,0};
    static const uint8_t P[16] = {48,48,48,10, 48,48,48,10, 48,48,48,10, 48,48,48,10};
    static const uint8_t L[16] = {9,9,9,0, 9,9,9,0, 9,9,9,0, 9,9,9,0};
    const uint8x16_t w = vld1q_u8(W), pv = vld1q_u8(P), lim = vld1q_u8(L);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328);
    const uint16x8_t mask = vdupq_n_u16(1023);
    uint8x16_t bad = vdupq_n_u8(0);
    uint16_t ids[8] __attribute__((aligned(16)));
    /* one pointer per table, kept in registers (an opaque copy stops the compiler re-deriving them
       from one base with an add per access) */
    uint8_t *T0 = B8[0], *T1 = B8[1], *T2 = B8[2], *T3 = B8[3], *T4 = B8[4], *T5 = B8[5], *T6 = B8[6], *T7 = B8[7];
    __asm__("" : "+r"(T0), "+r"(T1), "+r"(T2), "+r"(T3), "+r"(T4), "+r"(T5), "+r"(T6), "+r"(T7));
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        uint8x16_t v0 = vld1q_u8(p + i), v1 = vld1q_u8(p + i + 16);
        bad = vorrq_u8(bad, vorrq_u8(vcgtq_u8(vsubq_u8(v0, pv), lim), vcgtq_u8(vsubq_u8(v1, pv), lim)));
        uint16x8_t id = vandq_u16(vcombine_u16(vmovn_u32(vdotq_u32(init, v0, w)), vmovn_u32(vdotq_u32(init, v1, w))), mask);
        vst1q_u16(ids, id);
        BARRIER(ids);
        MCA_BEGIN;
        T0[ids[0]]++; T1[ids[1]]++; T2[ids[2]]++; T3[ids[3]]++;
        T4[ids[4]]++; T5[ids[5]]++; T6[ids[6]]++; T7[ids[7]]++;
        MCA_END;
    }
    for (; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        B8[0][(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(bad);
}

static ans_t solve_neon4(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);     /* byte counters cannot overflow */
    if (!count8(p, n)) return solve_general(p, n);
    for (int v = 0; v < 1024; v += 16) {                 /* widen and add the 8 tables: 16 IDs per step */
        uint16x8_t lo = vaddl_u8(vget_low_u8(vld1q_u8(&B8[0][v])), vget_low_u8(vld1q_u8(&B8[1][v])));
        uint16x8_t hi = vaddl_high_u8(vld1q_u8(&B8[0][v]), vld1q_u8(&B8[1][v]));
        for (int t = 2; t < 8; t += 2) {
            uint8x16_t x = vld1q_u8(&B8[t][v]), y = vld1q_u8(&B8[t + 1][v]);
            lo = vaddq_u16(lo, vaddl_u8(vget_low_u8(x), vget_low_u8(y)));
            hi = vaddq_u16(hi, vaddl_high_u8(x, y));
        }
        vst1q_u16(&C[v], lo); vst1q_u16(&C[v + 8], hi);
    }
    best_t t = {0}, b = {0}; uint32_t big = (uint32_t)(n / 4) + 1;
    for (uint32_t v = 0; v < 1000; v++) { uint32_t c = C[v]; ins(&t, v, c + 1); ins(&b, v, c ? big + 1 - c : 0); }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}

/* ---------------- v6: v5 + block summaries; the scan skips blocks that cannot change the result ---------------- */
static ans_t solve_neon5(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    if (!count8(p, n)) return solve_general(p, n);
    uint16_t bmax[64], bmin[64];                       /* per 16 IDs: max count, min present count */
    const uint16x8_t zero = vdupq_n_u16(0), inf = vdupq_n_u16(0xFFFF);
    for (int blk = 0, v = 0; v < 1024; v += 16, blk++) {
        uint16x8_t lo = vaddl_u8(vget_low_u8(vld1q_u8(&B8[0][v])), vget_low_u8(vld1q_u8(&B8[1][v])));
        uint16x8_t hi = vaddl_high_u8(vld1q_u8(&B8[0][v]), vld1q_u8(&B8[1][v]));
        for (int t = 2; t < 8; t += 2) {
            uint8x16_t x = vld1q_u8(&B8[t][v]), y = vld1q_u8(&B8[t + 1][v]);
            lo = vaddq_u16(lo, vaddl_u8(vget_low_u8(x), vget_low_u8(y)));
            hi = vaddq_u16(hi, vaddl_high_u8(x, y));
        }
        vst1q_u16(&C[v], lo); vst1q_u16(&C[v + 8], hi);
        bmax[blk] = vmaxvq_u16(vmaxq_u16(lo, hi));
        uint16x8_t plo = vbslq_u16(vceqq_u16(lo, zero), inf, lo), phi = vbslq_u16(vceqq_u16(hi, zero), inf, hi);
        bmin[blk] = vminvq_u16(vminq_u16(plo, phi));
    }
    best_t t = {0}, b = {0}; uint32_t big = (uint32_t)(n / 4) + 1;
    for (int blk = 0; blk < 63; blk++) {             /* IDs 0..1007 in blocks; IDs >= 1000 never occur */
        uint32_t v0 = (uint32_t)blk * 16, v1 = v0 + 16 < 1000 ? v0 + 16 : 1000;
        if (bmax[blk] + 1u > t.kc)                                   /* some entry may enter the top 3 */
            for (uint32_t v = v0; v < v1; v++) ins(&t, v, C[v] + 1u);
        if (bmin[blk] != 0xFFFF && big + 1 - bmin[blk] > b.kc)       /* some entry may enter the bottom 3 */
            for (uint32_t v = v0; v < v1; v++) { uint32_t c = C[v]; ins(&b, v, c ? big + 1 - c : 0); }
    }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}

/* ---------------- v7: IDs taken from the vector with umov (no store/reload), format check as a
   lane-wise running maximum compared once at the end ---------------- */
static int count8_umov(const uint8_t *p, size_t n) {
    memset(B8, 0, sizeof B8);
    static const uint8_t W[16] = {100,10,1,0, 100,10,1,0, 100,10,1,0, 100,10,1,0};
    static const uint8_t P[16] = {48,48,48,10, 48,48,48,10, 48,48,48,10, 48,48,48,10};
    static const uint8_t L[16] = {9,9,9,0, 9,9,9,0, 9,9,9,0, 9,9,9,0};
    const uint8x16_t w = vld1q_u8(W), pv = vld1q_u8(P), lim = vld1q_u8(L);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328);
    const uint16x8_t mask = vdupq_n_u16(1023);
    uint8x16_t mx = vdupq_n_u8(0);                      /* lane-wise max of (byte - P) over all blocks */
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

/* ---------------- v8: as v7, but each count is one LSE atomic add to memory (staddb) ---------------- */
static int count8_atomic(const uint8_t *p, size_t n) {
    memset(B8, 0, sizeof B8);
    static const uint8_t W[16] = {100,10,1,0, 100,10,1,0, 100,10,1,0, 100,10,1,0};
    static const uint8_t P[16] = {48,48,48,10, 48,48,48,10, 48,48,48,10, 48,48,48,10};
    static const uint8_t L[16] = {9,9,9,0, 9,9,9,0, 9,9,9,0, 9,9,9,0};
    const uint8x16_t w = vld1q_u8(W), pv = vld1q_u8(P), lim = vld1q_u8(L);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328);
    const uint16x8_t mask = vdupq_n_u16(1023);
    uint8x16_t mx = vdupq_n_u8(0);
    uint8_t *T0 = B8[0], *T1 = B8[1], *T2 = B8[2], *T3 = B8[3], *T4 = B8[4], *T5 = B8[5], *T6 = B8[6], *T7 = B8[7];
    __asm__("" : "+r"(T0), "+r"(T1), "+r"(T2), "+r"(T3), "+r"(T4), "+r"(T5), "+r"(T6), "+r"(T7));
#define AINC(T, k) __atomic_fetch_add(&(T)[vgetq_lane_u16(id, k)], 1, __ATOMIC_RELAXED)
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        uint8x16_t v0 = vld1q_u8(p + i), v1 = vld1q_u8(p + i + 16);
        mx = vmaxq_u8(mx, vmaxq_u8(vsubq_u8(v0, pv), vsubq_u8(v1, pv)));
        uint16x8_t id = vandq_u16(vuzp1q_u16(vreinterpretq_u16_u32(vdotq_u32(init, v0, w)),
                                             vreinterpretq_u16_u32(vdotq_u32(init, v1, w))), mask);
        AINC(T0, 0); AINC(T1, 1); AINC(T2, 2); AINC(T3, 3); AINC(T4, 4); AINC(T5, 5); AINC(T6, 6); AINC(T7, 7);
    }
#undef AINC
    for (; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        B8[0][(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}

/* ---------------- v9: the v7 loop written in assembly: post-increment load, down-counting
   loop (45 instructions per 8 IDs instead of clang's 48), four rotating temporaries ---------------- */
static int count8_asm(const uint8_t *p, size_t n) {
    memset(B8, 0, sizeof B8);
    static const uint8_t W[16] = {100,10,1,0, 100,10,1,0, 100,10,1,0, 100,10,1,0};
    static const uint8_t P[16] = {48,48,48,10, 48,48,48,10, 48,48,48,10, 48,48,48,10};
    static const uint8_t L[16] = {9,9,9,0, 9,9,9,0, 9,9,9,0, 9,9,9,0};
    const uint8x16_t w = vld1q_u8(W), pv = vld1q_u8(P), lim = vld1q_u8(L);
    const uint32x4_t init = vdupq_n_u32((uint32_t)-5328);
    uint8x16_t mx = vdupq_n_u8(0);
    uint8_t *T0 = B8[0], *T1 = B8[1], *T2 = B8[2], *T3 = B8[3], *T4 = B8[4], *T5 = B8[5], *T6 = B8[6], *T7 = B8[7];
    const uint8_t *q = p;
    size_t iters = n / 32;
    if (iters) __asm__ volatile(
        "1:\n"
        "ldp    q16, q17, [%[q]], #32\n"
        "mov    v18.16b, %[init].16b\n"
        "udot   v18.4s, v16.16b, %[w].16b\n"
        "mov    v19.16b, %[init].16b\n"
        "udot   v19.4s, v17.16b, %[w].16b\n"
        "uzp1   v18.8h, v18.8h, v19.8h\n"
        "bic    v18.8h, #252, lsl #8\n"
        "sub    v16.16b, v16.16b, %[pv].16b\n"
        "sub    v17.16b, v17.16b, %[pv].16b\n"
        "umax   v16.16b, v16.16b, v17.16b\n"
        "umax   %[mx].16b, %[mx].16b, v16.16b\n"
        "umov   w9, v18.h[0]\n"
        "ldrb   w10, [%[t0], x9]\n"
        "add    w10, w10, #1\n"
        "strb   w10, [%[t0], x9]\n"
        "umov   w11, v18.h[1]\n"
        "ldrb   w12, [%[t1], x11]\n"
        "add    w12, w12, #1\n"
        "strb   w12, [%[t1], x11]\n"
        "umov   w13, v18.h[2]\n"
        "ldrb   w14, [%[t2], x13]\n"
        "add    w14, w14, #1\n"
        "strb   w14, [%[t2], x13]\n"
        "umov   w15, v18.h[3]\n"
        "ldrb   w16, [%[t3], x15]\n"
        "add    w16, w16, #1\n"
        "strb   w16, [%[t3], x15]\n"
        "umov   w9, v18.h[4]\n"
        "ldrb   w10, [%[t4], x9]\n"
        "add    w10, w10, #1\n"
        "strb   w10, [%[t4], x9]\n"
        "umov   w11, v18.h[5]\n"
        "ldrb   w12, [%[t5], x11]\n"
        "add    w12, w12, #1\n"
        "strb   w12, [%[t5], x11]\n"
        "umov   w13, v18.h[6]\n"
        "ldrb   w14, [%[t6], x13]\n"
        "add    w14, w14, #1\n"
        "strb   w14, [%[t6], x13]\n"
        "umov   w15, v18.h[7]\n"
        "ldrb   w16, [%[t7], x15]\n"
        "add    w16, w16, #1\n"
        "strb   w16, [%[t7], x15]\n"
        "subs   %[it], %[it], #1\n"
        "b.ne   1b\n"
        : [q] "+r"(q), [it] "+r"(iters), [mx] "+w"(mx)
        : [w] "w"(w), [init] "w"(init), [pv] "w"(pv), [t0] "r"(T0), [t1] "r"(T1), [t2] "r"(T2), [t3] "r"(T3),
          [t4] "r"(T4), [t5] "r"(T5), [t6] "r"(T6), [t7] "r"(T7)
        : "v16", "v17", "v18", "v19", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "memory", "cc");
    for (size_t i = (n / 32) * 32; i < n; i += 4) {
        if ((unsigned)(p[i]-'0') > 9 || (unsigned)(p[i+1]-'0') > 9 || (unsigned)(p[i+2]-'0') > 9 || p[i+3] != '\n') return 0;
        B8[0][(p[i]-'0')*100 + (p[i+1]-'0')*10 + (p[i+2]-'0')]++;
    }
    return !vmaxvq_u8(vcgtq_u8(mx, lim));
}

/* the block-summary scan of v6, after any counting pass */
static ans_t scan_blocks(size_t n) {
    uint16_t bmax[64], bmin[64];
    const uint16x8_t zero = vdupq_n_u16(0), inf = vdupq_n_u16(0xFFFF);
    for (int blk = 0, v = 0; v < 1024; v += 16, blk++) {
        uint16x8_t lo = vaddl_u8(vget_low_u8(vld1q_u8(&B8[0][v])), vget_low_u8(vld1q_u8(&B8[1][v])));
        uint16x8_t hi = vaddl_high_u8(vld1q_u8(&B8[0][v]), vld1q_u8(&B8[1][v]));
        for (int t = 2; t < 8; t += 2) {
            uint8x16_t x = vld1q_u8(&B8[t][v]), y = vld1q_u8(&B8[t + 1][v]);
            lo = vaddq_u16(lo, vaddl_u8(vget_low_u8(x), vget_low_u8(y)));
            hi = vaddq_u16(hi, vaddl_high_u8(x, y));
        }
        vst1q_u16(&C[v], lo); vst1q_u16(&C[v + 8], hi);
        bmax[blk] = vmaxvq_u16(vmaxq_u16(lo, hi));
        uint16x8_t plo = vbslq_u16(vceqq_u16(lo, zero), inf, lo), phi = vbslq_u16(vceqq_u16(hi, zero), inf, hi);
        bmin[blk] = vminvq_u16(vminq_u16(plo, phi));
    }
    best_t t = {0}, b = {0}; uint32_t big = (uint32_t)(n / 4) + 1;
    for (int blk = 0; blk < 63; blk++) {
        uint32_t v0 = (uint32_t)blk * 16, v1 = v0 + 16 < 1000 ? v0 + 16 : 1000;
        if (bmax[blk] + 1u > t.kc) for (uint32_t v = v0; v < v1; v++) ins(&t, v, C[v] + 1u);
        if (bmin[blk] != 0xFFFF && big + 1 - bmin[blk] > b.kc)
            for (uint32_t v = v0; v < v1; v++) { uint32_t c = C[v]; ins(&b, v, c ? big + 1 - c : 0); }
    }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}
static ans_t solve_v7(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    if (!count8_umov(p, n)) return solve_general(p, n);
    return scan_blocks(n);
}
static ans_t solve_v9(const uint8_t *p, size_t n);
static ans_t solve_v8(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    if (!count8_atomic(p, n)) return solve_general(p, n);
    return scan_blocks(n);
}

static ans_t solve_v9(const uint8_t *p, size_t n) {
    if (n % 4 || n / 32 + 8 > 255) return solve_neon3(p, n);
    if (!count8_asm(p, n)) return solve_general(p, n);
    return scan_blocks(n);
}

/* ---------------- machine microbenchmarks (L1-resident) ---------------- */
static uint8_t MB[8192] __attribute__((aligned(64)));
static uint64_t mb_vload(void) {           /* 512 independent 16-byte loads, combined by a 4-way xor tree */
    uint8x16_t a = vdupq_n_u8(0), b = a, c = a, d = a;
    for (int i = 0; i < 8192; i += 64) {
        a = veorq_u8(a, vld1q_u8(MB + i)); b = veorq_u8(b, vld1q_u8(MB + i + 16));
        c = veorq_u8(c, vld1q_u8(MB + i + 32)); d = veorq_u8(d, vld1q_u8(MB + i + 48));
    }
    return vaddlvq_u8(veorq_u8(veorq_u8(a, b), veorq_u8(c, d)));
}
static uint16_t MH[4096] __attribute__((aligned(64)));
static uint32_t PERM[2048];
static uint64_t mb_hist_distinct(void) { /* 2048 increments of distinct counters: RMW throughput, no repeats */
    for (int i = 0; i < 2048; i++) MH[PERM[i]]++;
    return MH[7];
}
static uint64_t mb_store(void) {         /* 2048 independent 16-bit stores */
    for (int i = 0; i < 2048; i++) MH[PERM[i]] = (uint16_t)i;
    return MH[9];
}
static uint64_t mb_scalar_load(void) {   /* 2048 independent 16-bit loads */
    uint32_t s0 = 0, s1 = 0, s2 = 0, s3 = 0;
    for (int i = 0; i < 2048; i += 4) { s0 += MH[PERM[i]]; s1 += MH[PERM[i+1]]; s2 += MH[PERM[i+2]]; s3 += MH[PERM[i+3]]; }
    return s0 + s1 + s2 + s3;
}
static uint64_t mb_empty(void) { return 1; }

/* ---------------- harness ---------------- */
static const uint8_t *G_P; static size_t G_N;
typedef uint64_t (*fn_t)(void);
static uint64_t run_general(void) { ans_t a = solve_general(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t run_fixed(void)   { ans_t a = solve_fixed_scalar(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t run_neon(void)    { ans_t a = solve_neon(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t run_neon2(void)   { ans_t a = solve_neon2(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t run_neon3(void)   { ans_t a = solve_neon3(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t run_neon4(void)   { ans_t a = solve_neon4(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t run_neon5(void)   { ans_t a = solve_neon5(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t run_v7(void)      { ans_t a = solve_v7(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t run_v8(void)      { ans_t a = solve_v8(G_P, G_N); return a.p1 ^ a.p2; }
static uint64_t run_v9(void)      { ans_t a = solve_v9(G_P, G_N); return a.p1 ^ a.p2; }

static void measure(const char *name, fn_t f, long K, int R, double per) {
    uint64_t best_c = ~0ull, best_i = ~0ull, best_ns = ~0ull, acc = 0;
    for (int w = 0; w < 1000; w++) acc += f();
    for (int r = 0; r < R; r++) {
        uint64_t i0, c0, i1, c1; counters(&i0, &c0); uint64_t t0 = now_ns();
        for (long k = 0; k < K; k++) { BARRIER(G_P); acc += f(); }
        uint64_t t1 = now_ns(); counters(&i1, &c1);
        if (c1 - c0 < best_c) best_c = c1 - c0;
        if (i1 - i0 < best_i) best_i = i1 - i0;
        if (t1 - t0 < best_ns) best_ns = t1 - t0;
    }
    printf("%-46s %8.1f instr  %9.1f cycles  %8.1f ns   per %s%s   (IPC %.2f; chk %llu)\n", name,
           (double)best_i / K / per, (double)best_c / K / per, (double)best_ns / K / per,
           per == 1 ? "run" : "op", per == 1 ? "" : "  ", best_c ? (double)best_i / best_c : 0.0,
           (unsigned long long)(acc % 7));
}

int main(int argc, char **argv) {
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);      /* prefer a P-core */
#endif
    const char *path = argc > 1 ? argv[1] : "input.txt";
    long K = argc > 2 ? atol(argv[2]) : 20000;
    static uint8_t buf[1 << 20];
    FILE *fp = fopen(path, "rb"); if (!fp) { perror(path); return 1; }
    size_t n = fread(buf, 1, sizeof buf, fp); fclose(fp);
    G_P = buf; G_N = n;
    if (argc > 3 && !strcmp(argv[3], "answer")) {      /* whole-process timing: answers only */
        ans_t a = solve_neon5(buf, n);
        printf("%llu %llu\n", (unsigned long long)a.p1, (unsigned long long)a.p2);
        return 0;
    }
    ans_t a0 = solve_general(buf, n), a1 = solve_fixed_scalar(buf, n), a2 = solve_neon(buf, n), a3 = solve_neon2(buf, n), a4 = solve_neon3(buf, n), a5 = solve_neon4(buf, n), a6 = solve_neon5(buf, n), a7 = solve_v7(buf, n), a8 = solve_v8(buf, n), a9 = solve_v9(buf, n);
    printf("bytes %zu, IDs %zu, fixed-width format: %s\n", n, n / 4, fixed_format(buf, n) ? "yes" : "no");
    ans_t all[10] = {a0, a1, a2, a3, a4, a5, a6, a7, a8, a9};
    printf("answers (v0..v9):");
    for (int k = 0; k < 10; k++) printf(" %llu %llu |", (unsigned long long)all[k].p1, (unsigned long long)all[k].p2);
    printf("\n");
    int ok = a0.p1 == 51261734 && a0.p2 == 317759715 && a1.p1 == a0.p1 && a2.p1 == a0.p1 && a3.p1 == a0.p1 &&
             a1.p2 == a0.p2 && a2.p2 == a0.p2 && a3.p2 == a0.p2 && a4.p1 == a0.p1 && a4.p2 == a0.p2 && a5.p1 == a0.p1 && a5.p2 == a0.p2 && a6.p1 == a0.p1 && a6.p2 == a0.p2 && a7.p1 == a0.p1 && a7.p2 == a0.p2 && a8.p1 == a0.p1 && a8.p2 == a0.p2 && a9.p1 == a0.p1 && a9.p2 == a0.p2;
    printf("all equal to the Lean-proved answers (51261734, 317759715): %s\n", ok ? "yes" : "NO");
    if (argc > 3 && !strcmp(argv[3], "check")) return !ok;

    /* exhaustive check of the record kernel: every record 000..999 in every lane position */
    long bad = 0;
    static const uint8_t WK[16] = {100,10,1,0,100,10,1,0,100,10,1,0,100,10,1,0};
    for (int lane = 0; lane < 4; lane++)
        for (int v = 0; v < 1000; v++) {
            uint8_t blk[16]; for (int j = 0; j < 4; j++) { int u = (j == lane) ? v : (v * 7 + j) % 1000;
                blk[4*j] = '0' + u / 100; blk[4*j+1] = '0' + u / 10 % 10; blk[4*j+2] = '0' + u % 10; blk[4*j+3] = '\n'; }
            uint32x4_t id = vandq_u32(vdotq_u32(vdupq_n_u32((uint32_t)-5328), vld1q_u8(blk),
                vld1q_u8(WK)), vdupq_n_u32(1023));
            uint32_t got[4]; vst1q_u32(got, id); if (got[lane] != (uint32_t)v) bad++;
        }
    printf("record kernel, all 1000 records x 4 lanes: %ld mismatches\n", bad);

    printf("\n-- implementations (min over repeats; %ld runs each) --\n", K);
    measure("general scalar (v0)", run_general, K, 9, 1);
    measure("fixed-width scalar (v1)", run_fixed, K, 9, 1);
    measure("NEON udot + 4 tables (v2)", run_neon, K, 9, 1);
    measure("NEON x2 + vector merge (v3)", run_neon2, K, 9, 1);
    measure("NEON, IDs via 16-bit reload (v4)", run_neon3, K, 9, 1);
    measure("NEON, 8 byte-counter tables (v5)", run_neon4, K, 9, 1);
    measure("v5 + block-skipping scan (v6)", run_neon5, K, 9, 1);
    measure("v6 with umov IDs (v7)", run_v7, K, 9, 1);
    measure("v7 with LSE ldaddb (v8)", run_v8, K, 9, 1);
    measure("v7 loop in assembly (v9)", run_v9, K, 9, 1);

    printf("\n-- machine microbenchmarks (per operation) --\n");
    for (int i = 0; i < 8192; i++) MB[i] = (uint8_t)(i * 31);
    for (int i = 0; i < 2048; i++) PERM[i] = (uint32_t)((i * 1237u) % 2048u) * 2u;   /* distinct, spread */
    measure("empty call (overhead/run)", mb_empty, K * 10, 9, 1);
    measure("16-byte vector load", mb_vload, K, 9, 512);
    measure("16-bit scalar load", mb_scalar_load, K, 9, 2048);
    measure("16-bit scalar store", mb_store, K, 9, 2048);
    measure("histogram increment (RMW)", mb_hist_distinct, K, 9, 2048);
    return 0;
}
