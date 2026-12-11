/* Advent of Code 2026, Day 5: fast versions and their benchmark.
   AI-assisted (Claude), human review required.

     cc -O3 -std=c11 -o day05_fast 05/perf/day05_fast.c && ./day05_fast 05/input.txt    (x86: -march=native)

   ref   05/day05.c: string-based presses (snprintf / strtoull).
   Part 1, v2: breadth-first to depth 3, each number pressed once (19 numbers x 9 buttons on the input instead
         of 819 presses), presses in integer arithmetic, a small hash set.
   Part 2, v2: level by level (12 levels on the input). Each level presses all 9 buttons on 8 (NEON) or 32
         (AVX-512) numbers of the frontier at once in 16-bit lanes, with the formulas below; every result w gets
         next[w] = 1 (AVX-512 first drops the presses that do nothing, w = v: 61% of them on the input); then a
         pass over the 10,000 flags makes the new frontier (next and not reached) and clears next.
   Part 2, asm (-DD5ASM, 05/asm/day05_<isa>.S): the same levels in three functions. Both drop the presses that
         do nothing before the marks (AVX-512: vpcompressw; NEON: a tbl pattern per changed-lane byte); the sum
         is taken once, at the end.
   Formulas, for 0 <= v <= 9999 (a press past 9999 does nothing: the result stays v):
     [A]      v <= K ? 10^L v + A : v,  K = (9999 - A) / 10^L   (L = digits of A; v = 0 gives A)
     [*A]     v <= 9999 / A ? v A : v
     [/A]     (v c) >> s with c = ceil(2^(14+l) / A), l = ceil(log2 A): exact for v < 2^14 (Granlund-Montgomery);
              v / 10 is one sqdmulh by 3277 (NEON) or vpmulhuw by 6554 (x86), exact for v <= 9999
     [oct]    v < 4096 ? v + 2 d1 + 36 d2 + 488 d3 : v,  d_k = (v >> 3k) & 7
     [a->b]   one digit each: v + (b - a) * sum of 10^k over the digits k equal to a (for a = 0: the units
              digit, or k below the leading digit); several digits: the whole call goes to ref
     [bksp]   v / 10
   05/asm/check/simd_search.py checks these formulas against the spec for every v (and every A, digit string). */
#define _POSIX_C_SOURCE 200809L
#ifdef __APPLE__
#define _DARWIN_C_SOURCE 1
#endif
#define main day05_ref_main
#include "../day05.c"
#undef main
#include <time.h>
#if defined(__aarch64__)
#include <arm_neon.h>
#elif defined(__AVX512BW__)
#include <immintrin.h>
#endif
#ifdef __APPLE__
#include <libproc.h>
#include <sys/resource.h>
#include <unistd.h>
#endif

typedef unsigned long long (*solver)(const button *b, int nb);

static unsigned long long p1_ref(const button *b, int nb) { size_t c; return solve(b, nb, 3, &c); }
static unsigned long long p2_ref(const button *b, int nb) { size_t c; return solve2(b, nb, &c); }

/* ---------------------------------------------------------------- part 1, v2 */

static uint64_t pow10u(int k) { uint64_t p = 1; while (k-- > 0) p *= 10; return p; }

static int ndig(uint64_t v) { int n = 1; while (v >= 10) { v /= 10; n++; } return n; }

/* the same semantics as press() in 05/day05.c, in integers */
static uint64_t press_int(uint64_t v, const button *b)
{
    switch (b->kind) {
    case APP: {
        int L = (int)strlen(b->s);
        uint64_t a = strtoull(b->s, 0, 10);
        return v == 0 ? a : v * pow10u(L) + a;
    }
    case MUL: return v * b->a;
    case DIV: return b->a ? v / b->a : 0;
    case OCT: {
        uint64_t r = 0, p = 1;
        do { r += (v & 7) * p; p *= 10; v >>= 3; } while (v);
        return r;
    }
    case BKSP: return v / 10;
    default: {                                       /* REP: on the digits, left to right */
        char d[24], r[64];
        int n = ndig(v);
        for (int i = n - 1; i >= 0; i--) { d[i] = (char)('0' + v % 10); v /= 10; }
        d[n] = 0;
        size_t m = strlen(b->s), k = 0;
        for (const char *p = d; *p;) {
            if (m && !strncmp(p, b->s, m)) { memcpy(r + k, b->t, strlen(b->t)); k += strlen(b->t); p += m; }
            else r[k++] = *p++;
        }
        uint64_t x = 0;
        for (size_t i = 0; i < k; i++) x = 10 * x + (uint64_t)(r[i] - '0');
        return x;
    }
    }
}

#define HB 2048
static unsigned long long p1_v2(const button *b, int nb)
{
    uint64_t key[HB];
    unsigned char used[HB];
    memset(used, 0, sizeof used);
    uint64_t q[HB];
    int head = 0, tail = 0, depth_end[4];
    unsigned long long sum = 0;
    used[0] = 1; key[0] = 0; q[tail++] = 0;            /* 0 hashes to slot 0 */
    for (int d = 0; d < 3; d++) {
        depth_end[d] = tail;
        while (head < depth_end[d]) {
            uint64_t v = q[head++];
            for (int j = 0; j < nb; j++) {
                uint64_t w = press_int(v, &b[j]);
                uint64_t h = (w * 0x9E3779B97F4A7C15ULL) >> 53;
                if (w == 0) h = 0;
                while (used[h] && key[h] != w) h = (h + 1) & (HB - 1);
                if (!used[h]) {
                    if (tail >= HB - 1) return p1_ref(b, nb);
                    used[h] = 1; key[h] = w; q[tail++] = w; sum += w;
                }
            }
        }
    }
    return sum;
}

/* v3: part 1 with the loop unswitched (AI-assisted, human review required). The level's numbers go through one
   button at a time, so the button kind is the same for a whole inner loop: v2's switch per press (an indirect
   branch the predictor must learn as a cycle of nb targets) becomes one dispatch per button and level. [A] is
   compiled once (strlen + strtoull per press in v2). The level's set does not depend on the order of the presses,
   so the sum is the same. */
static inline int p1_insert(uint64_t w, uint64_t *key, unsigned char *used, uint64_t *q, int *tail,
                            unsigned long long *sum)
{
    uint64_t h = (w * 0x9E3779B97F4A7C15ULL) >> 53;
    if (w == 0) h = 0;
    while (used[h] && key[h] != w) h = (h + 1) & (HB - 1);
    if (!used[h]) {
        if (*tail >= HB - 1) return 0;
        used[h] = 1; key[h] = w; q[(*tail)++] = w; *sum += w;
    }
    return 1;
}

static unsigned long long p1_v3(const button *b, int nb)
{
    uint64_t key[HB];
    unsigned char used[HB];
    memset(used, 0, sizeof used);
    uint64_t q[HB];
    int head = 0, tail = 0;
    unsigned long long sum = 0;
    uint64_t appA[64], appM[64];
    for (int j = 0; j < nb; j++)
        if (b[j].kind == APP) { appA[j] = strtoull(b[j].s, 0, 10); appM[j] = pow10u((int)strlen(b[j].s)); }
    used[0] = 1; key[0] = 0; q[tail++] = 0;
    for (int d = 0; d < 3; d++) {
        int lo = head, hi = tail;
        for (int j = 0; j < nb; j++) {
            const button *bj = &b[j];
            int ok = 1;
            switch (bj->kind) {
            case APP: { uint64_t A = appA[j], M = appM[j];
                for (int i = lo; i < hi && ok; i++) { uint64_t v = q[i]; ok = p1_insert(v == 0 ? A : v * M + A, key, used, q, &tail, &sum); } break; }
            case MUL: { uint64_t A = bj->a;
                for (int i = lo; i < hi && ok; i++) ok = p1_insert(q[i] * A, key, used, q, &tail, &sum); break; }
            case DIV: { uint64_t A = bj->a;
                for (int i = lo; i < hi && ok; i++) ok = p1_insert(A ? q[i] / A : 0, key, used, q, &tail, &sum); break; }
            case BKSP:
                for (int i = lo; i < hi && ok; i++) ok = p1_insert(q[i] / 10, key, used, q, &tail, &sum); break;
            default:
                for (int i = lo; i < hi && ok; i++) ok = p1_insert(press_int(q[i], bj), key, used, q, &tail, &sum); break;
            }
            if (!ok) return p1_ref(b, nb);
        }
        head = hi;
    }
    return sum;
}

/* ---------------------------------------------------------------- part 2, v2: buttons compiled to lane formulas */

typedef struct { int kind; uint16_t k, a, mult, c, s, d1, delta; } lane_op;
enum { L_APP, L_MUL, L_DIVC, L_SHR, L_ZERO, L_ID, L_OCT, L_REP, L_BKSP };

static int compile(const button *b, int nb, lane_op *op)
{
    for (int j = 0; j < nb; j++) {
        lane_op *o = &op[j];
        memset(o, 0, sizeof *o);
        switch (b[j].kind) {
        case APP: {
            int L = (int)strlen(b[j].s);
            uint64_t a = strtoull(b[j].s, 0, 10);
            o->kind = L_APP;
            if (L > 4 || a > 9999) { o->kind = L_ID; break; }    /* never fits */
            o->a = (uint16_t)a;
            o->mult = (uint16_t)pow10u(L);
            o->k = (uint16_t)((9999 - a) / pow10u(L));
            break;
        }
        case MUL:
            if (b[j].a == 0) { o->kind = L_ZERO; break; }
            if (b[j].a > 9999) { o->kind = L_MUL; o->k = 0; o->a = 0; break; }   /* only v = 0 fits */
            o->kind = L_MUL; o->a = (uint16_t)b[j].a; o->k = (uint16_t)(9999 / b[j].a);
            break;
        case DIV: {
            uint64_t A = b[j].a;
            if (A == 0) { o->kind = L_ZERO; break; }
            if (A == 1) { o->kind = L_ID; break; }
            if (A > 9999) { o->kind = L_ZERO; break; }
            if ((A & (A - 1)) == 0) { o->kind = L_SHR; o->s = (uint16_t)__builtin_ctzll(A); break; }
            int l = 64 - __builtin_clzll(A - 1);                  /* ceil(log2 A) */
            o->kind = L_DIVC;
            o->c = (uint16_t)(((1ULL << (14 + l)) + A - 1) / A);  /* < 2^15 */
            o->s = (uint16_t)(14 + l);
            break;
        }
        case OCT: o->kind = L_OCT; break;
        case BKSP: o->kind = L_BKSP; break;
        default:
            if (strlen(b[j].s) != 1 || strlen(b[j].t) != 1) return 0;  /* several digits: ref */
            o->kind = L_REP;
            o->d1 = (uint16_t)(b[j].s[0] - '0');
            o->delta = (uint16_t)((b[j].t[0] - '0') - (b[j].s[0] - '0'));
            if (o->delta == 0) o->kind = 5;
            break;
        }
    }
    return 1;
}

/* the scalar meaning of a compiled op (for the tests of the formulas) */
static uint16_t lane_scalar(uint16_t v, const lane_op *o)
{
    unsigned q1 = v / 10, q2 = q1 / 10, q3 = q2 / 10;
    unsigned e[4] = { v % 10, q1 % 10, q2 % 10, q3 };
    unsigned q[4] = { 1, q1, q2, q3 };
    switch (o->kind) {
    case L_APP: return v <= o->k ? (uint16_t)(v * o->mult + o->a) : v;
    case L_MUL: return v <= o->k ? (uint16_t)(v * o->a) : v;
    case L_DIVC: return (uint16_t)(((uint32_t)v * o->c) >> o->s);
    case L_SHR: return (uint16_t)(v >> o->s);
    case L_ZERO: return 0;
    case L_ID: return v;
    case L_OCT: return v < 4096 ? (uint16_t)(v + 2 * ((v >> 3) & 7) + 36 * ((v >> 6) & 7) + 488 * ((v >> 9) & 7)) : v;
    case L_BKSP: return (uint16_t)q1;
    default: {
        unsigned w = v, p = 1;
        for (int k = 0; k < 4; k++, p *= 10)
            if (e[k] == o->d1 && (k == 0 || q[k] != 0)) w += (unsigned)o->delta * p;
        return (uint16_t)w;
    }
    }
}

static unsigned char REACH[10048] __attribute__((aligned(64))), NEXT[10048] __attribute__((aligned(64)));
static uint16_t FR[2][10112 + 64] __attribute__((aligned(64)));
static uint16_t CAND[64 * 16 + 64] __attribute__((aligned(64)));
static int CNT[16];

/* the new frontier: next and not reached; reached |= next; next = 0. Returns its length. */
static int level_pass(uint16_t *out)
{
    int n = 0;
    for (int v = 0; v < 10000; v += 16) {
        uint64_t a, b, r, s;
        memcpy(&a, NEXT + v, 8); memcpy(&b, NEXT + v + 8, 8);
        memcpy(&r, REACH + v, 8); memcpy(&s, REACH + v + 8, 8);
        uint64_t na = a & ~r, nb2 = b & ~s;
        r |= a; s |= b;
        memcpy(REACH + v, &r, 8); memcpy(REACH + v + 8, &s, 8);
        memset(NEXT + v, 0, 16);
        while (na) { int i = __builtin_ctzll(na) >> 3; out[n++] = (uint16_t)(v + i); na &= na - 1; }
        while (nb2) { int i = __builtin_ctzll(nb2) >> 3; out[n++] = (uint16_t)(v + 8 + i); nb2 &= nb2 - 1; }
    }
    return n;
}

#if defined(__aarch64__)
#define LANES 8
static void press_block(const uint16_t *src, const lane_op *op, int nb)
{
    uint16x8_t V = vld1q_u16(src);
    uint16x8_t q1 = vreinterpretq_u16_s16(vqdmulhq_n_s16(vreinterpretq_s16_u16(V), 3277));
    uint16x8_t q2 = vreinterpretq_u16_s16(vqdmulhq_n_s16(vreinterpretq_s16_u16(q1), 3277));
    uint16x8_t q3 = vreinterpretq_u16_s16(vqdmulhq_n_s16(vreinterpretq_s16_u16(q2), 3277));
    uint16x8_t e[4] = { vmlsq_n_u16(V, q1, 10), vmlsq_n_u16(q1, q2, 10), vmlsq_n_u16(q2, q3, 10), q3 };
    uint16x8_t nz[4] = { vdupq_n_u16(0xffff), vtstq_u16(q1, q1), vtstq_u16(q2, q2), vtstq_u16(q3, q3) };
    for (int j = 0; j < nb; j++) {
        const lane_op *o = &op[j];
        uint16x8_t W;
        switch (o->kind) {
        case L_APP: W = vbslq_u16(vcleq_u16(V, vdupq_n_u16(o->k)), vmlaq_n_u16(vdupq_n_u16(o->a), V, o->mult), V); break;
        case L_MUL: W = vbslq_u16(vcleq_u16(V, vdupq_n_u16(o->k)), vmulq_n_u16(V, o->a), V); break;
        case L_DIVC: {
            uint32x4_t lo = vmull_n_u16(vget_low_u16(V), o->c), hi = vmull_high_n_u16(V, o->c);
            int32x4_t sh = vdupq_n_s32(-(int)o->s);
            W = vuzp1q_u16(vreinterpretq_u16_u32(vshlq_u32(lo, sh)), vreinterpretq_u16_u32(vshlq_u32(hi, sh)));
            break;
        }
        case L_SHR: W = vshlq_u16(V, vdupq_n_s16((int16_t)-(int)o->s)); break;
        case L_ZERO: W = vdupq_n_u16(0); break;
        case L_ID: W = V; break;
        case L_OCT: {
            uint16x8_t d1 = vandq_u16(vshrq_n_u16(V, 3), vdupq_n_u16(7));
            uint16x8_t d2 = vandq_u16(vshrq_n_u16(V, 6), vdupq_n_u16(7));
            uint16x8_t d3 = vandq_u16(vshrq_n_u16(V, 9), vdupq_n_u16(7));
            uint16x8_t w = vmlaq_n_u16(vmlaq_n_u16(vmlaq_n_u16(V, d1, 2), d2, 36), d3, 488);
            W = vbslq_u16(vcltq_u16(V, vdupq_n_u16(4096)), w, V);
            break;
        }
        case L_BKSP: W = q1; break;
        default: {
            uint16x8_t w = V, d = vdupq_n_u16(o->d1);
            uint16_t p = 1;
            for (int k = 0; k < 4; k++, p = (uint16_t)(p * 10)) {
                uint16x8_t eq = vceqq_u16(e[k], d);
                if (o->d1 == 0) eq = vandq_u16(eq, nz[k]);
                w = vmlsq_n_u16(w, eq, (uint16_t)(o->delta * p));     /* eq = -1: adds delta 10^k */
            }
            W = w;
        }
        }
        vst1q_u16(CAND + LANES * j, W);
    }
}
#elif defined(__AVX512BW__)
#define LANES 32
static void press_block(const uint16_t *src, const lane_op *op, int nb)
{
    __m512i V = _mm512_loadu_si512(src);
    const __m512i C10 = _mm512_set1_epi16(6554), TEN = _mm512_set1_epi16(10);
    __m512i q1 = _mm512_mulhi_epu16(V, C10), q2 = _mm512_mulhi_epu16(q1, C10), q3 = _mm512_mulhi_epu16(q2, C10);
    __m512i e[4] = { _mm512_sub_epi16(V, _mm512_mullo_epi16(q1, TEN)), _mm512_sub_epi16(q1, _mm512_mullo_epi16(q2, TEN)),
                     _mm512_sub_epi16(q2, _mm512_mullo_epi16(q3, TEN)), q3 };
    __mmask32 nz[4] = { 0xffffffffu, _mm512_test_epi16_mask(q1, q1), _mm512_test_epi16_mask(q2, q2), _mm512_test_epi16_mask(q3, q3) };
    for (int j = 0; j < nb; j++) {
        const lane_op *o = &op[j];
        __m512i W;
        switch (o->kind) {
        case L_APP: W = _mm512_mask_blend_epi16(_mm512_cmple_epu16_mask(V, _mm512_set1_epi16((short)o->k)), V,
                        _mm512_add_epi16(_mm512_mullo_epi16(V, _mm512_set1_epi16((short)o->mult)), _mm512_set1_epi16((short)o->a))); break;
        case L_MUL: W = _mm512_mask_blend_epi16(_mm512_cmple_epu16_mask(V, _mm512_set1_epi16((short)o->k)), V,
                        _mm512_mullo_epi16(V, _mm512_set1_epi16((short)o->a))); break;
        case L_DIVC: {
            __m512i hi = _mm512_mulhi_epu16(V, _mm512_set1_epi16((short)o->c));      /* (v c) >> 16 */
            W = o->s >= 16 ? _mm512_srlv_epi16(hi, _mm512_set1_epi16((short)(o->s - 16)))
                           : _mm512_or_si512(_mm512_srlv_epi16(hi, _mm512_setzero_si512()),
                                             _mm512_srlv_epi16(_mm512_mullo_epi16(V, _mm512_set1_epi16((short)o->c)), _mm512_set1_epi16((short)o->s)));
            if (o->s < 16) W = _mm512_or_si512(_mm512_sllv_epi16(hi, _mm512_set1_epi16((short)(16 - o->s))),
                                               _mm512_srlv_epi16(_mm512_mullo_epi16(V, _mm512_set1_epi16((short)o->c)), _mm512_set1_epi16((short)o->s)));
            break;
        }
        case L_SHR: W = _mm512_srlv_epi16(V, _mm512_set1_epi16((short)o->s)); break;
        case L_ZERO: W = _mm512_setzero_si512(); break;
        case L_ID: W = V; break;
        case L_OCT: {
            const __m512i S7 = _mm512_set1_epi16(7);
            __m512i d1 = _mm512_and_si512(_mm512_srli_epi16(V, 3), S7), d2 = _mm512_and_si512(_mm512_srli_epi16(V, 6), S7);
            __m512i d3 = _mm512_and_si512(_mm512_srli_epi16(V, 9), S7);
            __m512i w = _mm512_add_epi16(_mm512_add_epi16(V, _mm512_add_epi16(d1, d1)),
                        _mm512_add_epi16(_mm512_mullo_epi16(d2, _mm512_set1_epi16(36)), _mm512_mullo_epi16(d3, _mm512_set1_epi16(488))));
            W = _mm512_mask_blend_epi16(_mm512_cmplt_epu16_mask(V, _mm512_set1_epi16(4096)), V, w);
            break;
        }
        case L_BKSP: W = q1; break;
        default: {
            __m512i w = V, d = _mm512_set1_epi16((short)o->d1);
            uint16_t p = 1;
            for (int k = 0; k < 4; k++, p = (uint16_t)(p * 10)) {
                __mmask32 eq = _mm512_cmpeq_epi16_mask(e[k], d);
                if (o->d1 == 0) eq &= nz[k];
                w = _mm512_mask_add_epi16(w, eq, w, _mm512_set1_epi16((short)(o->delta * p)));
            }
            W = w;
        }
        }
        /* keep only the presses that change the number */
        __mmask32 ch = _mm512_cmpneq_epi16_mask(W, V);
        _mm512_storeu_si512(CAND + LANES * j, _mm512_maskz_compress_epi16(ch, W));
        CNT[j] = __builtin_popcount(ch);
    }
}
#endif

#ifdef LANES
static unsigned long long p2_v2(const button *b, int nb)
{
    lane_op op[16];
    if (nb > 16 || !compile(b, nb, op)) return p2_ref(b, nb);
    memset(REACH, 0, sizeof REACH);
    memset(NEXT, 0, sizeof NEXT);
    REACH[0] = 1;
    uint16_t *F = FR[0], *G = FR[1];
    int nf = 1;
    F[0] = 0;
    unsigned long long sum = 0;
    while (nf) {
        for (int i = nf; i % LANES; i++) F[i] = F[0];                 /* pad with a repeat */
        for (int i = 0; i < nf; i += LANES) {
            press_block(F + i, op, nb);
#if defined(__AVX512BW__)
            for (int j = 0; j < nb; j++) {
                int c = CNT[j];
                for (int k = 0; k < c; k++) NEXT[CAND[LANES * j + k]] = 1;
            }
#else
            for (int k = 0; k < LANES * nb; k++) NEXT[CAND[k]] = 1;
#endif
        }
        nf = level_pass(G);
        for (int i = 0; i < nf; i++) sum += G[i];
        uint16_t *t = F; F = G; G = t;
    }
    return sum;
}
#endif


/* ---------------------------------------------------------------- the assembly (05/asm/day05_<isa>.S), with -DD5ASM */
#ifdef D5ASM
typedef struct { uint16_t kind, k, a, mult, c, s, d1, delta; } d5_op;
extern uint64_t d5_presses(const uint16_t *F, uint64_t nblk, const d5_op *ops, uint64_t nb, uint16_t *cand);
extern void d5_mark(const uint16_t *cand, uint64_t n, uint8_t *next);
extern uint64_t d5_pass(uint8_t *next, uint8_t *reach, uint16_t *out);
extern uint64_t d5_sum(const uint8_t *reach);
#if defined(__x86_64__)
#define ALANES 32
#define MHK 16                     /* vpmulhuw: (v c) >> 16 */
#else
#define ALANES 8
#define MHK 15                     /* sqdmulh: (2 v c) >> 16 = (v c) >> 15 */
#endif

/* the buttons as d5_op (kinds: 0 app, 1 mul, 2 div, 3 shr, 4 zero, 5 id, 6 oct, 7 rep); 0 if not supported */
static int compile_asm(const button *b, int nb, d5_op *op)
{
    for (int j = 0; j < nb; j++) {
        d5_op *o = &op[j];
        memset(o, 0, sizeof *o);
        uint64_t A = b[j].a;
        switch (b[j].kind) {
        case APP: {
            int L = (int)strlen(b[j].s);
            uint64_t a = strtoull(b[j].s, 0, 10);
            if (L > 4 || a > 9999) { o->kind = 5; break; }
            o->kind = 0; o->a = (uint16_t)a; o->mult = (uint16_t)pow10u(L); o->k = (uint16_t)((9999 - a) / pow10u(L));
            o->c = a == 0;                         /* lo: with a = 0 the press keeps v = 0 */
            if (o->k < o->c) o->kind = 5;
            break;
        }
        case MUL:
            if (A == 0) { o->kind = 4; break; }
            if (A == 1 || A > 9999) { o->kind = 5; break; }   /* *1 keeps v; so does *A > 9999 (0 stays 0) */
            o->kind = 1; o->a = (uint16_t)A; o->k = (uint16_t)(9999 / A); o->c = 1;
            break;
        case BKSP: A = 10; /* fall through */
        case DIV:
            if (A == 0 || A > 9999) { o->kind = 4; break; }
            if (A == 1) { o->kind = 5; break; }
            if ((A & (A - 1)) == 0) { o->kind = 3; o->s = (uint16_t)__builtin_ctzll(A); break; }
            {
                /* one multiply-high, exactly when it is right for every v <= 9999: c = ceil(2^K / A), and at the
                   largest v <= 9999 with v mod A = A - 1, q = A floor(10000 / A) - 1, c A q < 2^K (q + 1)
                   (Theorem 15.5's exact interval; the old sufficient test 9999 (c A - 2^K) < 2^K missed A = 5462
                   with K = 15 and A = 5042, 5462 with K = 16; checked against every v for every A <= 9999) */
                uint64_t c1 = ((1ULL << MHK) + A - 1) / A, q = A * ((9999 + 1) / A) - 1;
                if (c1 < (1ULL << 15) && c1 * A * q < (1ULL << MHK) * (q + 1)) { o->kind = 2; o->c = (uint16_t)c1; o->s = 0; break; }
                int l = 64 - __builtin_clzll(A - 1);
                o->kind = 2;
                o->c = (uint16_t)(((1ULL << (14 + l)) + A - 1) / A);
                o->s = (uint16_t)(14 + l - MHK);
            }
            break;
        case OCT: o->kind = 6; break;
        default:
            if (strlen(b[j].s) != 1 || strlen(b[j].t) != 1) return 0;
            o->kind = 7; o->d1 = (uint16_t)(b[j].s[0] - '0');
            o->delta = (uint16_t)((b[j].t[0] - '0') - (b[j].s[0] - '0'));
            if (o->delta == 0) o->kind = 5;
            break;
        }
    }
    return 1;
}

static uint16_t ACAND[10048 * 16 + 64] __attribute__((aligned(64)));

#ifndef CHUNK
#define CHUNK (1024 / ALANES)        /* 1024 screens: at most 16 x 2 KB of candidates */
#endif
static unsigned long long p2_asm(const button *b, int nb)
{
    d5_op op[16];
    if (nb > 16 || !compile_asm(b, nb, op)) return p2_ref(b, nb);
    memset(REACH, 0, sizeof REACH);
    memset(NEXT, 0, sizeof NEXT);
    REACH[0] = 1;
    uint16_t *F = FR[0], *G = FR[1];
    uint64_t nf = 1, sum = 0;
    F[0] = 0;
    while (nf) {
        for (uint64_t i = nf; i % ALANES; i++) F[i] = F[0];
        /* presses then marks, a chunk of the frontier at a time, so the candidates stay in L1 */
        uint64_t nblk = (nf + ALANES - 1) / ALANES;
        for (uint64_t c = 0; c < nblk; c += CHUNK) {
            uint64_t k = nblk - c < CHUNK ? nblk - c : CHUNK;
            uint64_t n = d5_presses(F + c * ALANES, k, op, (uint64_t)nb, ACAND);
            d5_mark(ACAND, n, NEXT);
        }
        nf = d5_pass(NEXT, REACH, G);
        uint16_t *t = F; F = G; G = t;
    }
    (void)sum;
    return d5_sum(REACH);
}
#endif

/* ---------------------------------------------------------------- tests */

static uint64_t rng = 0x9e3779b97f4a7c15ULL;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static int random_buttons(char *t)
{
    int n = 1 + (int)(next() % 12), k = 0;
    t[0] = 0;
    for (int i = 0; i < n; i++) {
        char x[32];
        switch (next() % 7) {
        case 0: snprintf(x, sizeof x, "[%llu]", (unsigned long long)(next() % 4 == 0 ? next() % 1000 : next() % 10)); break;
        case 1: snprintf(x, sizeof x, "[*%llu]", (unsigned long long)(next() % 20)); break;
        case 2: snprintf(x, sizeof x, "[/%llu]", (unsigned long long)(next() % 4 == 0 ? next() % 200 : 1 + next() % 12)); break;
        case 3: if (next() % 8 == 0) snprintf(x, sizeof x, "[%llu->%llu]", (unsigned long long)(next() % 100), (unsigned long long)(next() % 10));
                else snprintf(x, sizeof x, "[%llu->%llu]", (unsigned long long)(next() % 10), (unsigned long long)(next() % 10));
                break;
        case 4: snprintf(x, sizeof x, "[oct]"); break;
        case 5: snprintf(x, sizeof x, "[bksp]"); break;
        default: snprintf(x, sizeof x, "[0%llu]", (unsigned long long)(next() % 10)); break;
        }
        k += snprintf(t + k, 600 - (size_t)k, "%s ", x);
    }
    return n;
}

static int test_formulas(void)
{
    /* every compiled op against press() with the four-digit rule, on every v */
    char t[700];
    for (int r = 0; r < 300; r++) {
        random_buttons(t);
        button b[64];
        lane_op op[64];
        int nb = parse(t, b, 64);
        if (!compile(b, nb, op)) continue;
        for (int j = 0; j < nb; j++)
            for (unsigned v = 0; v < 10000; v++) {
                uint64_t w = press(v, &b[j]);
                if (w > 9999) w = v;
                if (lane_scalar((uint16_t)v, &op[j]) != w) {
                    printf("formula for button %d of %s wrong at v = %u: %u, not %llu\n", j, t, v,
                           lane_scalar((uint16_t)v, &op[j]), (unsigned long long)w);
                    return 0;
                }
            }
    }
    return 1;
}

/* ---------------------------------------------------------------- timing */

static double now_ns(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}
static void counters(uint64_t *ins, uint64_t *cyc)
{
#ifdef __APPLE__
    struct rusage_info_v4 ri;
    proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ri);
    *ins = ri.ri_instructions; *cyc = ri.ri_cycles;
#else
    *ins = 0; *cyc = 0;
#endif
}
static volatile unsigned long long sink;
static double g_ins, g_cyc;
static double time_solver(solver f, const button *b, int nb)
{
    long iters = 1;
    for (;;) {
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) sink += f(b, nb);
        if (now_ns() - t0 > 5e7 || iters > (1L << 30)) break;
        iters *= 2;
    }
    double best = 1e300;
    g_ins = g_cyc = 1e300;
    for (int k = 0; k < 7; k++) {
        uint64_t i0, c0, i1, c1;
        counters(&i0, &c0);
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) { sink += f(b, nb); __asm__ volatile("" ::: "memory"); }
        double t = (now_ns() - t0) / (double)iters;
        counters(&i1, &c1);
        if (t < best) best = t;
        if ((double)(c1 - c0) / iters < g_cyc) g_cyc = (double)(c1 - c0) / iters;
        if ((double)(i1 - i0) / iters < g_ins) g_ins = (double)(i1 - i0) / iters;
    }
    return best;
}
static double measure_ghz(void)
{
    double best = 0;
    for (int k = 0; k < 5; k++) {
        unsigned long long x = 0, iters = 2000000;
        double t0 = now_ns();
        for (unsigned long long i = 0; i < iters; i++) {
#if defined(__aarch64__)
#define A1 "add %0, %0, #1\n"
#else
#define A1 "add %1, %0\n"
#endif
#define A8 A1 A1 A1 A1 A1 A1 A1 A1
            __asm__ volatile(A8 A8 A8 A8 A8 A8 A8 A8 : "+r"(x) : "r"(1UL));
#undef A8
#undef A1
        }
        double ghz = 64.0 * (double)iters / (now_ns() - t0);
        sink += x;
        if (ghz > best) best = ghz;
    }
    return best;
}

#ifndef BENCH_NO_MAIN   /* bench/ includes this file for its solvers */
int main(int argc, char **argv)
{
    const char *path = argc > 1 ? argv[1] : "05/input.txt";
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); return 1; }
    static char text[1 << 16];
    size_t n = fread(text, 1, sizeof text - 1, f);
    fclose(f);
    text[n] = 0;
    button b[64];
    int nb = parse(text, b, 64);

    struct { const char *name; solver f, ref; } S[] = {
        { "part 1 ref (05/day05.c)", p1_ref, p1_ref },
        { "part 1 v2 (bfs, integers)", p1_v2, p1_ref },
        { "part 1 v3 (bfs, unswitched)", p1_v3, p1_ref },
        { "part 2 ref (05/day05.c)", p2_ref, p2_ref },
#ifdef LANES
        { "part 2 v2 (levels, SIMD)", p2_v2, p2_ref },
#endif
#ifdef D5ASM
        { "part 2 asm", p2_asm, p2_ref },
#endif
    };
    int ns = (int)(sizeof S / sizeof S[0]);
    printf("answers: part 1 %llu, part 2 %llu\n", p1_ref(b, nb), p2_ref(b, nb));
    if (!test_formulas()) return 1;
    char t[700];
    for (int r = 0; r < 300; r++) {
        random_buttons(t);
        button rb[64];
        int rn = parse(t, rb, 64);
        for (int i = 0; i < ns; i++)
            if (S[i].f != S[i].ref && (r < 60 || S[i].ref == p1_ref) && S[i].f(rb, rn) != S[i].ref(rb, rn)) {
                printf("%s: wrong on %s\n", S[i].name, t);
                return 1;
            }
    }
    for (int i = 0; i < ns; i++)
        if (S[i].f != S[i].ref && S[i].f(b, nb) != S[i].ref(b, nb)) { printf("%s: wrong on the input\n", S[i].name); return 1; }
#ifdef D5ASM
    {   /* the assembly's presses on every v = 0..9999, against press() with the four-digit rule */
        static uint16_t all[10048], exp_[10048 * 16];
        for (int v = 0; v < 10048; v++) all[v] = (uint16_t)(v < 10000 ? v : 0);
        for (int r = 0; r < 300; r++) {
            button rb[64];
            d5_op op[16];
            int rn = r == 0 ? nb : (random_buttons(t), parse(t, rb, 64));
            const button *bb = r == 0 ? b : rb;
            if (rn > 16 || !compile_asm(bb, rn, op)) continue;
            uint64_t blocks = (10000 + ALANES - 1) / ALANES, m = 0;
            for (int j = 0; j < rn; j++)
                for (uint64_t v = 0; v < blocks * ALANES && op[j].kind != 5; v++) {   /* id: no candidates */
                    uint64_t x = all[v], w = press(x, &bb[j]);
                    if (w > 9999) w = x;
                    if (w != x) exp_[m++] = (uint16_t)w;      /* the kernels keep only changes */
                }
            uint64_t got = d5_presses(all, blocks, op, (uint64_t)rn, ACAND);
            if (got != m || memcmp(ACAND, exp_, m * 2)) { printf("asm presses wrong on %s\n", r ? t : "the input"); return 1; }
        }
    }
#endif
    (void)CNT;
    printf("tests: the formulas match press on every v for 300 random button sets; every version agrees with ref\n"
           "       on the input and on random button sets (300 for part 1, 60 for part 2)%s\n",
#ifdef D5ASM
           "; the assembly's presses match on every v for the input and 299 random button sets"
#else
           ""
#endif
           );
    double ghz = measure_ghz();
    printf("clock: %.2f GHz (dependent adds)\n", ghz);
    printf("%-30s %12s %12s %14s %14s\n", "", "ns", "cycles", "instructions", "counter cycles");
    for (int i = 0; i < ns; i++) {
        double tt = time_solver(S[i].f, b, nb);
        printf("%-30s %12.0f %12.0f", S[i].name, tt, tt * ghz);
        if (g_cyc > 0 && g_cyc < 1e299) printf(" %14.0f %14.0f", g_ins, g_cyc);
        printf("\n");
    }
    return 0;
}
#endif
