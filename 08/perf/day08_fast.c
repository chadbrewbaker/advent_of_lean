/* AI-assisted (Claude), human review required.
   Day 8 ("Word Pass"), fast versions. Both parts read letters far into the extension of the seed; none of
   them builds the string (only `ref1`, part 1 as day08.c does it).

   The extension, for a seed of L0 >= 2 letters: after k steps it has L0 + tri(k) letters, tri(k) = k(k+1)/2.
   A position p >= L0 (0-based) was written by step n, the smallest n with tri(n) > q, q = p - L0, as a copy
   of position p' = (n - 1) + (n - 1 - j), j = q - tri(n - 1). Written in q:

       n  = the smallest n with tri(n) > q
       q' = p' - L0 = (n + 4)(n - 1) / 2 - q - L0                                    (the "jump")

   and the letter at p is the seed's letter at p' once p' < L0 (q' < 0). Day08/Spec2.lean proves the jump
   (`step_new`, `walk_sound`); costkit synth proves (n + 4)(n - 1) / 2 - q the shortest form (check/).

   versions (each solves both parts):
     ref1   part 1 by building the string (day08.c); part 2 as v1
     v1     each letter walked back on its own; n by binary search (day08.c's part 2)
     v2     each letter walked back on its own; n in closed form: n = floor((sqrt(8q + 1) + 1) / 2) in
            double precision, exact for q < 2^51 (check/fpstep.c proves it at every boundary)
     v3     the password as one segment: consecutive positions inside one step's copy map to consecutive
            positions (reversed) one level down, so the whole slice walks back as one or two segments, not
            16 letters; n in closed form as v2
     v4     v3 with n from a table (built once, by d8_init) for q < 2^14: the last levels of every walk
     v5     v4 down to position 1024, then a table of where each of the first 1024 letters comes from (it
            depends only on the seed's length): a segment below 1024 is read in one gather
     v6     v5 with the gather as one byte shuffle of the seed in a vector register (NEON tbl, SSSE3 pshufb),
            and the parse at the format's fixed offsets
     v7     v6 as a leaf: a vector compare for the seed's end, SWAR numbers, pending segments on a stack, one
            multiply per level, and (s + 1) / 2 as one fused multiply-add
     v8     v7 with the levels above 2^14 done in double precision end to end (exact below 2^53): no
            round trip between the integer and floating-point registers on the chain
   Tried and dropped: v4 with the first 256 letters built per call and read directly (the walk stops a few
   levels early): building them costs more than the levels it saves (165 ns against 60-90 for part 1, x86).
   The parse reads the fixed three-line format: "Seed: <letters>\nPassword start: <n>\nPassword length: <n>\n". */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__aarch64__)
#include <arm_neon.h>
#define D8_VEC 1
#elif defined(__SSSE3__)
#include <immintrin.h>
#define D8_VEC 1
#endif

typedef uint64_t u64;
typedef int64_t i64;

#define PART2_OFFSET 100000000000000ULL
#define MAXLEN 64
#define OUTBUF (MAXLEN + 32)                     /* output buffers: v6 writes 16 bytes at a time */

typedef struct { const char *seed; u64 L0, start, len; } d8_in;

static const char *TEXT;
static size_t TLEN;

/* ---------------------------------------------------------------- parse */

static d8_in parse(const char *t)
{
    d8_in in;
    const char *s = t + 6;                              /* "Seed: " */
    const char *e = s;
    while ((unsigned char)*e >= 'a') e++;               /* letters end at '\n' (or '\r') */
    in.seed = s; in.L0 = (u64)(e - s);
    const char *q = e;
    while (*q != ':') q++;                              /* "Password start: " */
    q += 2;
    u64 v = 0;
    while ((unsigned)(*q - '0') < 10) v = v * 10 + (u64)(*q++ - '0');
    in.start = v;
    while (*q != ':') q++;                              /* "Password length: " */
    q += 2;
    v = 0;
    while ((unsigned)(*q - '0') < 10) v = v * 10 + (u64)(*q++ - '0');
    in.len = v > MAXLEN ? MAXLEN : v;
    return in;
}

/* ---------------------------------------------------------------- the steps */

static inline u64 tri(u64 k) { return k * (k + 1) / 2; }

/* the smallest n with tri(n) > q, by binary search */
static inline u64 step_bs(u64 q)
{
    u64 lo = 0, hi = 1;
    while (tri(hi) <= q) hi *= 2;
    while (hi - lo > 1) { u64 mid = (lo + hi) / 2; if (tri(mid) > q) hi = mid; else lo = mid; }
    return hi;
}

/* the same in closed form; exact for q < 2^51 (check/fpstep.c) */
static inline u64 step_fp(u64 q)
{
    return (u64)((sqrt((double)(8 * q + 1)) + 1.0) * 0.5);
}

/* ---------------------------------------------------------------- ref1: part 1 by building the string */

static void part1_build(const d8_in *in, char *out)
{
    u64 need = in->start - 1 + in->len, n = in->L0;
    char *s = malloc(2 * need + 2 * in->L0 + 128);     /* the last step overshoots by less than need */
    memcpy(s, in->seed, in->L0);
    for (u64 step = 1; n < need; step++) {
        u64 from = step - 1, cnt = step;
        if (from >= n) break;
        if (from + cnt > n) cnt = n - from;
        for (u64 i = 0; i < cnt; i++) s[n + i] = s[from + cnt - 1 - i];
        n += cnt;
    }
    memcpy(out, s + in->start - 1, in->len);
    out[in->len] = 0;
    free(s);
}

/* ---------------------------------------------------------------- v1, v2: one letter at a time */

static void walk_bs(const d8_in *in, u64 start, char *out)
{
    for (u64 i = 0; i < in->len; i++) {
        i64 q = (i64)(start - 1 + i) - (i64)in->L0;
        while (q >= 0) {
            u64 n = step_bs((u64)q);
            q = (i64)((n + 4) * (n - 1) / 2) - q - (i64)in->L0;
        }
        out[i] = in->seed[q + (i64)in->L0];
    }
    out[in->len] = 0;
}

static void walk_fp(const d8_in *in, u64 start, char *out)
{
    for (u64 i = 0; i < in->len; i++) {
        i64 q = (i64)(start - 1 + i) - (i64)in->L0;
        while (q >= 0) {
            u64 n = step_fp((u64)q);
            q = (i64)((n + 4) * (n - 1) / 2) - q - (i64)in->L0;
        }
        out[i] = in->seed[q + (i64)in->L0];
    }
    out[in->len] = 0;
}

/* ---------------------------------------------------------------- v3, v4: segments */

/* Positions q, q + d, ..., q + (m - 1) d (q-coordinates, d = +1 or -1) that lie in one step n's copy map to
   consecutive positions one level down, in the other direction: the jump of q + i d is the jump of q minus
   i d. So a segment walks back as a segment, split only where it crosses from one step's copy into the
   next (at most once per level for a password shorter than the step). out gets its letters in order. */
static inline void seg_with(u64 (*stepf)(u64), const char *seed, i64 L0, i64 q, i64 m, i64 d, char *out)
{
    while (m > 0) {
        if (d > 0) {
            if (q < 0) {                                /* the first letters are the seed's own */
                i64 k = -q < m ? -q : m;
                for (i64 i = 0; i < k; i++) out[i] = seed[q + i + L0];
                out += k; q += k; m -= k;
                continue;
            }
            u64 n = stepf((u64)q);
            i64 run = (i64)tri(n) - q;                  /* letters left in step n's copy */
            i64 qj = (i64)((n + 4) * (n - 1) / 2) - q - L0;
            if (run >= m) { q = qj; d = -1; continue; }
            seg_with(stepf, seed, L0, qj, run, -1, out);
            out += run; q += run; m -= run;
        } else {
            if (q < 0) {                                /* all the seed's own, going down */
                for (i64 i = 0; i < m; i++) out[i] = seed[q - i + L0];
                return;
            }
            if (q + 1 < m) {                            /* the last letters are the seed's own */
                for (i64 i = q + 1; i < m; i++) out[i] = seed[q - i + L0];
                m = q + 1;
            }
            u64 n = stepf((u64)q);
            i64 run = q - (i64)tri(n - 1) + 1;          /* letters down to the start of step n's copy */
            i64 qj = (i64)((n + 4) * (n - 1) / 2) - q - L0;
            if (run >= m) { q = qj; d = 1; continue; }
            seg_with(stepf, seed, L0, qj, run, 1, out);
            out += run; q -= run; m -= run;
        }
    }
}

/* v4's step: a table for q < 2^14 (n <= 181, one byte), built once by init; the closed form above */
#define TAB_BITS 14
static uint8_t STEP_TAB[1 << TAB_BITS];
static void orig_init(void);
static void origp_init(void);
static void d8_init(void)
{
    u64 n = 1;
    for (u64 q = 0; q < (1u << TAB_BITS); q++) { while (tri(n) <= q) n++; STEP_TAB[q] = (uint8_t)n; }
    orig_init();
#ifdef D8_VEC
    origp_init();
#endif
}
static inline u64 step_tab(u64 q) { return q < (1u << TAB_BITS) ? STEP_TAB[q] : step_fp(q); }

static void seg_fp(const char *seed, i64 L0, i64 q, i64 m, i64 d, char *out) { seg_with(step_fp, seed, L0, q, m, d, out); }
static void seg_tab(const char *seed, i64 L0, i64 q, i64 m, i64 d, char *out) { seg_with(step_tab, seed, L0, q, m, d, out); }

/* v5: where every letter of the first ORIG_P comes from. The position a letter at p < ORIG_P copies from, all
   the way back to the seed, depends only on the seed's length L0, not on its letters: ORIG[L0][p] is that
   seed position, for L0 = 2 .. ORIG_L (built once by d8_init, 15 x 1024 bytes). A segment whose positions
   are all below ORIG_P is then 16 table loads and 16 seed loads, or one byte shuffle (tbl / pshufb) of the
   seed held in a register; above ORIG_P it walks as in v4. Seeds longer than ORIG_L walk as v4. */
#define ORIG_P 1024
#define ORIG_L 16
static uint8_t ORIG[ORIG_L + 1][ORIG_P];
static void orig_init(void)
{
    for (u64 L0 = 2; L0 <= ORIG_L; L0++) {
        for (u64 p = 0; p < ORIG_P; p++) {
            i64 q = (i64)p - (i64)L0;
            while (q >= 0) { u64 n = step_tab((u64)q); q = (i64)((n + 4) * (n - 1) / 2) - q - (i64)L0; }
            ORIG[L0][p] = (uint8_t)(q + (i64)L0);
        }
    }
}

static void seg_orig(const char *seed, const uint8_t *orig, i64 L0, i64 q, i64 m, i64 d, char *out)
{
    while (m > 0) {
        i64 top = d > 0 ? q + m - 1 : q;                /* the segment's highest q */
        if (top + L0 < ORIG_P) {
            const uint8_t *o = orig + q + L0;
            if (d > 0) for (i64 i = 0; i < m; i++) out[i] = seed[o[i]];
            else for (i64 i = 0; i < m; i++) out[i] = seed[o[-i]];
            return;
        }
        u64 n = step_tab((u64)q);
        i64 qj = (i64)((n + 4) * (n - 1) / 2) - q - L0;
        i64 run = d > 0 ? (i64)tri(n) - q : q - (i64)tri(n - 1) + 1;
        if (run >= m) { q = qj; d = -d; continue; }
        seg_orig(seed, orig, L0, qj, run, -d, out);
        out += run; q += d * run; m -= run;
    }
}

static void walk_orig(const d8_in *in, u64 start, char *out)
{
    if (in->L0 > ORIG_L) { seg_tab(in->seed, (i64)in->L0, (i64)(start - 1) - (i64)in->L0, (i64)in->len, 1, out); }
    else seg_orig(in->seed, ORIG[in->L0], (i64)in->L0, (i64)(start - 1) - (i64)in->L0, (i64)in->len, 1, out);
    out[in->len] = 0;
}

/* v6: v5 with the seed in a vector register and the gather as one byte shuffle (NEON tbl, SSSE3 pshufb):
   16 letters from 16 table bytes in one instruction. The tables get 16 bytes of padding on each side so a
   16-byte load at any position below ORIG_P stays inside; a backward segment loads the 16 bytes ending at
   its first position and reverses them. The parse reads the fixed format at fixed offsets. */
#ifdef D8_VEC
static uint8_t ORIGP[ORIG_L + 1][16 + ORIG_P + 16];
static void origp_init(void)
{
    for (int L0 = 2; L0 <= ORIG_L; L0++) memcpy(ORIGP[L0] + 16, ORIG[L0], ORIG_P);
}

#if defined(__aarch64__)
typedef uint8x16_t v16;
static inline v16 vload(const void *p) { return vld1q_u8((const uint8_t *)p); }
static inline void vstore(void *p, v16 v) { vst1q_u8((uint8_t *)p, v); }
static inline v16 vrev(v16 v) { v = vrev64q_u8(v); return vextq_u8(v, v, 8); }
static inline v16 vgather(v16 seed, v16 idx) { return vqtbl1q_u8(seed, idx); }
#else
typedef __m128i v16;
static inline v16 vload(const void *p) { return _mm_loadu_si128((const __m128i *)p); }
static inline void vstore(void *p, v16 v) { _mm_storeu_si128((__m128i *)p, v); }
static inline v16 vrev(v16 v) { return _mm_shuffle_epi8(v, _mm_setr_epi8(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0)); }
static inline v16 vgather(v16 seed, v16 idx) { return _mm_shuffle_epi8(seed, idx); }
#endif

static void seg_vec(v16 seedv, const uint8_t *origp, i64 L0, i64 q, i64 m, i64 d, char *out)
{
    while (m > 0) {
        i64 top = d > 0 ? q + m - 1 : q;
        if (top + L0 < ORIG_P) {
            const uint8_t *o = origp + 16 + q + L0;     /* the table byte of the segment's first position */
            while (m > 0) {                             /* 16 at a time; out has room for the overrun */
                v16 idx = d > 0 ? vload(o) : vrev(vload(o - 15));
                vstore(out, vgather(seedv, idx));
                out += 16; o += 16 * d; m -= 16;
            }
            return;
        }
        u64 n = step_tab((u64)q);
        i64 qj = (i64)((n + 4) * (n - 1) / 2) - q - L0;
        i64 run = d > 0 ? (i64)tri(n) - q : q - (i64)tri(n - 1) + 1;
        if (run >= m) { q = qj; d = -d; continue; }
        seg_vec(seedv, origp, L0, qj, run, -d, out);
        out += run; q += d * run; m -= run;
    }
}
#endif

/* the fixed format at fixed offsets: "Seed: " (6), the letters, "\nPassword start: " (17), digits,
   "\nPassword length: " (18), digits */
static d8_in parse_fixed(const char *t)
{
    d8_in in;
    const char *s = t + 6, *e = s;
    while ((unsigned char)*e >= 'a') e++;
    in.seed = s; in.L0 = (u64)(e - s);
    const char *q = e + 17;
    u64 v = 0;
    while ((unsigned)(*q - '0') < 10) v = v * 10 + (u64)(*q++ - '0');
    in.start = v;
    q += 18;
    u64 w = 0;
    while ((unsigned)(*q - '0') < 10) w = w * 10 + (u64)(*q++ - '0');
    in.len = w > MAXLEN ? MAXLEN : w;
    return in;
}

static void walk_vec(const d8_in *in, u64 start, char *out)
{
#ifdef D8_VEC
    if (in->L0 <= ORIG_L) {
        seg_vec(vload(in->seed), ORIGP[in->L0], (i64)in->L0, (i64)(start - 1) - (i64)in->L0, (i64)in->len, 1, out);
        out[in->len] = 0;
        return;
    }
#endif
    walk_orig(in, start, out);
}

/* v7: v6 made a leaf. The parse finds the seed's end with one vector compare and reads each number with
   one 8-byte load and three multiplies (SWAR); the walk keeps its pending segments on a small stack instead
   of recursing, so it saves no registers; and one multiply gives both tri(n - 1) and the jump:
       a = n - 1,  t = a n / 2 = tri(n - 1),  jump = t + 2a - (q + L0),  run up = t + n - q,  run down = q - t + 1.
   Inputs v7 can't take this way (a seed longer than 16 letters, a number of 8 digits or more) go to v6. */
#ifdef D8_VEC
static inline int seed_len16(const char *s)            /* letters before the first byte below 'a', or 16 */
{
#if defined(__aarch64__)
    uint8x16_t m = vcltq_u8(vld1q_u8((const uint8_t *)s), vdupq_n_u8('a'));
    u64 bits = vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(m), 4)), 0);
    return bits ? __builtin_ctzll(bits) >> 2 : 16;
#else
    unsigned bits = (unsigned)_mm_movemask_epi8(_mm_cmpgt_epi8(_mm_set1_epi8('a'), _mm_loadu_si128((const __m128i *)s)));
    return bits ? __builtin_ctz(bits) : 16;
#endif
}
#endif

/* the number at p (up to 7 digits) and its digit count; 8 if there are 8 or more (the caller falls back) */
static inline u64 swar_num(const char *p, int *nd)
{
    u64 x;
    memcpy(&x, p, 8);
    u64 d = x - 0x3030303030303030ULL;
    u64 non = (d | (x + 0x4646464646464646ULL)) & 0x8080808080808080ULL;
    if (!non) { *nd = 8; return 0; }
    int k = __builtin_ctzll(non) >> 3;                  /* digits before the first non-digit */
    *nd = k;
    if (!k) return 0;
    d <<= 8 * (8 - k);                                  /* the digits into the top bytes, zeros below */
    d = (d * 10 + (d >> 8)) & 0x00FF00FF00FF00FFULL;
    d = (d * 100 + (d >> 16)) & 0x0000FFFF0000FFFFULL;
    return (d * 10000 + (d >> 32)) & 0xFFFFFFFFULL;
}

/* v7's step: (s + 1) / 2 as one fused multiply-add, 0.5 s + 0.5 (one rounding; check/fpstep.c -DFUSED
   checks it at every boundary below 2^51 too). A cycle or two shorter on the chain from one level to the next. */
static inline u64 step_v7(u64 q)
{
    if (q < (1u << TAB_BITS)) return STEP_TAB[q];
    double s = sqrt((double)(8 * q + 1));
#if defined(__aarch64__) || defined(__FMA__)
    return (u64)__builtin_fma(s, 0.5, 0.5);
#else
    return (u64)((s + 1.0) * 0.5);
#endif
}

#ifdef D8_VEC
typedef struct { i64 q, m, d; char *out; } d8_seg;
static void seg_leaf_d(v16 seedv, const uint8_t *origp, i64 L0, i64 q, i64 m, i64 d, char *out)
{
    d8_seg st[64];
    int sp = 0;
    for (;;) {
        while (m > 0) {
            i64 top = d > 0 ? q + m - 1 : q;
            if (top + L0 < ORIG_P) {
                const uint8_t *o = origp + 16 + q + L0;
                do {
                    v16 idx = d > 0 ? vload(o) : vrev(vload(o - 15));
                    vstore(out, vgather(seedv, idx));
                    out += 16; o += 16 * d; m -= 16;
                } while (m > 0);
                break;
            }
            u64 n = step_v7((u64)q);
            i64 a = (i64)n - 1, t = (a * (i64)n) >> 1;
            i64 qj = t + 2 * a - (q + L0);
            i64 run = d > 0 ? t + (i64)n - q : q - t + 1;
            if (run < m) {                              /* the rest of this segment waits on the stack */
                st[sp].q = q + d * run; st[sp].m = m - run; st[sp].d = d; st[sp].out = out + run; sp++;
                m = run;
            }
            q = qj; d = -d;
        }
        if (!sp) return;
        sp--; q = st[sp].q; m = st[sp].m; d = st[sp].d; out = st[sp].out;
    }
}

static void seg_leaf(v16 seedv, const uint8_t *origp, i64 L0, i64 q, i64 m, char *out)
{
    seg_leaf_d(seedv, origp, L0, q, m, 1, out);
}
#endif

/* v8: v7 with the big levels (q >= 2^14) kept in the floating-point registers. The level is exact in double
   precision while every value is an integer below 2^53:
       s = sqrt(fma(q, 8, 1)),  n = floor(fma(s, 0.5, 0.5)),  jump = fma(n - 1, fma(n, 0.5, 2), -(q + L0))
   ((n - 1)(n / 2 + 2) = (n + 4)(n - 1) / 2, one rounding of an integer: exact), so the chain from one level
   to the next never leaves the FP unit (no fcvtzu / ucvtf round trip). The next level's 8q + 1 comes straight
   from n, 8(n - 1)(n / 2 + 2) + (1 - 8(q + L0)), beside the jump rather than after it: the chain is sqrt,
   fma, floor, fma, fma. It drops to v7's integer walk below 2^14 (the table) or if the segment splits (it
   does not on the puzzle's input). */
#ifdef D8_VEC
static void p_v8_walk(v16 seedv, const uint8_t *origp, i64 L0, i64 q0, i64 m, char *out)
{
    i64 d = 1;
    if (q0 >= (1 << TAB_BITS)) {
        double q = (double)q0, L = (double)L0, mf = (double)m;
        double w = __builtin_fma(q, 8.0, 1.0);          /* 8q + 1, carried: the next level's square root */
        for (;;) {
            double s = __builtin_sqrt(w);
            double n = __builtin_floor(__builtin_fma(s, 0.5, 0.5));
            double a = n - 1.0;
            double t = 0.5 * a * n;                     /* exact: a n < 2^53, even */
            double run = d > 0 ? t + n - q : q - t + 1.0;
            if (run < mf) break;                        /* the segment splits here: the integer walk takes it */
            double c = q + L, u = __builtin_fma(n, 0.5, 2.0);
            w = __builtin_fma(__builtin_fma(n, 8.0, -8.0), u, __builtin_fma(c, -8.0, 1.0));  /* 8 jump + 1 */
            q = __builtin_fma(a, u, -c);                                                    /* the jump */
            d = -d;
            if (q < (double)(1 << TAB_BITS)) break;
        }
        q0 = (i64)q;
    }
    seg_leaf_d(seedv, origp, L0, q0, m, d, out);
}
#endif

static void p_v8(u64 extra, char *out)
{
#ifdef D8_VEC
    const char *t = TEXT;
    int L0 = seed_len16(t + 6), nd1, nd2;
    if (L0 >= 2 && L0 < 16) {
        const char *p = t + 6 + L0 + 17;
        u64 start = swar_num(p, &nd1);
        u64 len = swar_num(p + nd1 + 18, &nd2);
        if (nd1 > 0 && nd1 < 8 && nd2 > 0 && nd2 < 8 && len <= MAXLEN) {
            p_v8_walk(vload(t + 6), ORIGP[L0], L0, (i64)(start + extra - 1) - L0, (i64)len, out);
            out[len] = 0;
            return;
        }
    }
#endif
    d8_in in = parse_fixed(TEXT);
    walk_vec(&in, in.start + extra, out);
}

static void p_v7(u64 extra, char *out)
{
#ifdef D8_VEC
    const char *t = TEXT;
    int L0 = seed_len16(t + 6), nd1, nd2;
    if (L0 >= 2 && L0 < 16) {
        const char *p = t + 6 + L0 + 17;
        u64 start = swar_num(p, &nd1);
        u64 len = swar_num(p + nd1 + 18, &nd2);
        if (nd1 > 0 && nd1 < 8 && nd2 > 0 && nd2 < 8 && len <= MAXLEN) {
            seg_leaf(vload(t + 6), ORIGP[L0], L0, (i64)(start + extra - 1) - L0, (i64)len, out);
            out[len] = 0;
            return;
        }
    }
#endif
    d8_in in = parse_fixed(TEXT);
    walk_vec(&in, in.start + extra, out);
}

static void walk_seg(const d8_in *in, u64 start, char *out)
{
    seg_fp(in->seed, (i64)in->L0, (i64)(start - 1) - (i64)in->L0, (i64)in->len, 1, out);
    out[in->len] = 0;
}

static void walk_seg_tab(const d8_in *in, u64 start, char *out)
{
    seg_tab(in->seed, (i64)in->L0, (i64)(start - 1) - (i64)in->L0, (i64)in->len, 1, out);
    out[in->len] = 0;
}

/* ---------------------------------------------------------------- the parts */

static void p_ref1(char *o1, char *o2) { d8_in in = parse(TEXT); part1_build(&in, o1); walk_bs(&in, in.start + PART2_OFFSET, o2); }
static void p1_v1(char *o) { d8_in in = parse(TEXT); walk_bs(&in, in.start, o); }
static void p2_v1(char *o) { d8_in in = parse(TEXT); walk_bs(&in, in.start + PART2_OFFSET, o); }
static void p1_v2(char *o) { d8_in in = parse(TEXT); walk_fp(&in, in.start, o); }
static void p2_v2(char *o) { d8_in in = parse(TEXT); walk_fp(&in, in.start + PART2_OFFSET, o); }
static void p1_v3(char *o) { d8_in in = parse(TEXT); walk_seg(&in, in.start, o); }
static void p2_v3(char *o) { d8_in in = parse(TEXT); walk_seg(&in, in.start + PART2_OFFSET, o); }
static void p1_v4(char *o) { d8_in in = parse(TEXT); walk_seg_tab(&in, in.start, o); }
static void p2_v4(char *o) { d8_in in = parse(TEXT); walk_seg_tab(&in, in.start + PART2_OFFSET, o); }
static void p1_v5(char *o) { d8_in in = parse(TEXT); walk_orig(&in, in.start, o); }
static void p2_v5(char *o) { d8_in in = parse(TEXT); walk_orig(&in, in.start + PART2_OFFSET, o); }
static void p1_v6(char *o) { d8_in in = parse_fixed(TEXT); walk_vec(&in, in.start, o); }
static void p2_v6(char *o) { d8_in in = parse_fixed(TEXT); walk_vec(&in, in.start + PART2_OFFSET, o); }
static void p1_v7(char *o) { p_v7(0, o); }
static void p2_v7(char *o) { p_v7(PART2_OFFSET, o); }
static void p1_v8(char *o) { p_v8(0, o); }
static void p2_v8(char *o) { p_v8(PART2_OFFSET, o); }
static void p1_ref(char *o) { d8_in in = parse(TEXT); part1_build(&in, o); }

#ifndef DAY08_NO_MAIN
/* ---------------------------------------------------------------- tests and timing */
#include <time.h>
#ifdef __APPLE__
#include <libproc.h>
#include <unistd.h>
static void counters(u64 *ins, u64 *cyc)
{
    struct rusage_info_v4 ri;
    proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ri);
    *ins = ri.ri_instructions; *cyc = ri.ri_cycles;
}
#else
static void counters(u64 *ins, u64 *cyc) { *ins = 0; *cyc = 0; }
#endif
static double now_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }

static char *load(const char *path, size_t *n)
{
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    fseek(f, 0, SEEK_END); long m = ftell(f); fseek(f, 0, SEEK_SET);
    char *b = calloc((size_t)m + 1024, 1);
    if (fread(b, 1, (size_t)m, f) != (size_t)m) exit(1);
    fclose(f); *n = (size_t)m; return b;
}

static u64 rng = 88172645463325252ULL;
static u64 rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

/* random inputs: part 1 against the built string, every version against v1 at random far positions */
static int test_random(int count)
{
    char buf[512], a[OUTBUF], b[OUTBUF];
    int bad = 0;
    for (int t = 0; t < count; t++) {
        int L0 = 2 + (int)(rnd() % 19);           /* 2 .. 20: past v5's table (16) too */
        char seed[32];
        for (int i = 0; i < L0; i++) seed[i] = (char)('a' + rnd() % 26);
        seed[L0] = 0;
        u64 start = 1 + rnd() % (t % 3 == 0 ? 50 : t % 3 == 1 ? 5000 : 200000);
        u64 len = rnd() % 17;
        snprintf(buf, sizeof buf, "Seed: %s\nPassword start: %llu\nPassword length: %llu\n", seed,
                 (unsigned long long)start, (unsigned long long)len);
        TEXT = buf; TLEN = strlen(buf);
        p1_ref(a);
        void (*fs[])(char *) = { p1_v1, p1_v2, p1_v3, p1_v4, p1_v5, p1_v6, p1_v7, p1_v8 };
        for (int k = 0; k < 8; k++) { fs[k](b); if (strcmp(a, b)) { if (bad++ < 5) printf("part 1 v%d: %s -> %s, want %s\n", k + 1, buf, b, a); } }
        p2_v1(a);
        void (*gs[])(char *) = { p2_v2, p2_v3, p2_v4, p2_v5, p2_v6, p2_v7, p2_v8 };
        for (int k = 0; k < 7; k++) { gs[k](b); if (strcmp(a, b)) { if (bad++ < 5) printf("part 2 v%d: %s -> %s, want %s\n", k + 2, buf, b, a); } }
        /* far: a random start up to 2^46 */
        u64 far = 1 + rnd() % (1ULL << 46);
        d8_in in = parse(buf);
        walk_bs(&in, far, a); walk_fp(&in, far, b);
        if (strcmp(a, b) && bad++ < 5) printf("far v2: %s at %llu\n", seed, (unsigned long long)far);
        walk_seg(&in, far, b);
        if (strcmp(a, b) && bad++ < 5) printf("far v3: %s at %llu: %s want %s\n", seed, (unsigned long long)far, b, a);
        walk_seg_tab(&in, far, b);
        if (strcmp(a, b) && bad++ < 5) printf("far v4: %s at %llu: %s want %s\n", seed, (unsigned long long)far, b, a);
        walk_orig(&in, far, b);
        if (strcmp(a, b) && bad++ < 5) printf("far v5: %s at %llu: %s want %s\n", seed, (unsigned long long)far, b, a);
        walk_vec(&in, far, b);
        if (strcmp(a, b) && bad++ < 5) printf("far v6: %s at %llu: %s want %s\n", seed, (unsigned long long)far, b, a);
    }
    return bad;
}

typedef void (*pfn)(char *);
typedef struct { double ns, cyc, ins; } timing;
/* best of 7 batches of reps calls: ns per call, and (macOS) counter cycles and instructions per call */
static timing best(pfn f, int reps)
{
    char o[OUTBUF];
    timing b = { 1e30, 1e30, 1e30 };
    for (int r = 0; r < 7; r++) {
        u64 i0, c0, i1, c1;
        counters(&i0, &c0);
        double t0 = now_ns();
        for (int i = 0; i < reps; i++) {               /* an opaque input and a used output: no call is hoisted */
            const char *t = TEXT;
            __asm__ volatile("" : "+r"(t) :: "memory");
            TEXT = t;
            f(o);
            __asm__ volatile("" :: "r"(o) : "memory");
        }
        double t = (now_ns() - t0) / reps;
        counters(&i1, &c1);
        if (t < b.ns) b.ns = t;
        if ((double)(c1 - c0) / reps < b.cyc) b.cyc = (double)(c1 - c0) / reps;
        if ((double)(i1 - i0) / reps < b.ins) b.ins = (double)(i1 - i0) / reps;
    }
    return b;
}
static void row(const char *name, pfn f, int reps)
{
    timing t = best(f, reps);
    printf("  %-14s %10.1f ns %10.0f ctr cycles %10.0f instructions\n", name, t.ns, t.cyc, t.ins);
}

int main(int argc, char **argv)
{
    size_t n;
    TEXT = load(argc > 1 ? argv[1] : "08/input.txt", &n); TLEN = n;
    char a[OUTBUF], b[OUTBUF];
    p_ref1(a, b);
    printf("ref: part 1 %s, part 2 %s\n", a, b);
    d8_init();
    struct { const char *name; pfn p1, p2; } V[] = { { "v1", p1_v1, p2_v1 }, { "v2", p1_v2, p2_v2 }, { "v3", p1_v3, p2_v3 }, { "v4", p1_v4, p2_v4 }, { "v5", p1_v5, p2_v5 }, { "v6", p1_v6, p2_v6 }, { "v7", p1_v7, p2_v7 }, { "v8", p1_v8, p2_v8 } };
    int bad = 0;
    for (int k = 0; k < 8; k++) {
        char x[OUTBUF], y[OUTBUF];
        V[k].p1(x); V[k].p2(y);
        int ok = !strcmp(x, a) && !strcmp(y, b);
        bad += !ok;
        printf("%s: part 1 %s, part 2 %s %s\n", V[k].name, x, y, ok ? "ok" : "WRONG");
    }
    const char *keep = TEXT;
    int rb = test_random(argc > 2 ? atoi(argv[2]) : 20000);
    printf("random: %d wrong\n", rb);
    bad += rb;
    TEXT = keep;
    printf("per call, best of 7 batches (counters: macOS only):\n");
    row("part 1 ref1", p1_ref, 20000);
    char name[32];
    for (int k = 0; k < 8; k++) { snprintf(name, sizeof name, "part 1 %s", V[k].name); row(name, V[k].p1, 200000); }
    for (int k = 0; k < 8; k++) { snprintf(name, sizeof name, "part 2 %s", V[k].name); row(name, V[k].p2, 200000); }
    return bad != 0;
}
#endif
