/* Day 7 (Lava Flows): fast versions of both parts, tests and timing.
   AI-assisted (Claude), human review required.

   ref  07/day07.c: part 1 applies every line until nothing changes; part 2 is Gauss-Jordan elimination over
        exact rationals on all 825 lines as equations (825 x 939).
   v1   one pass over the text, byte by byte: names become 8-byte keys (their letters) in a hash table, lines
        become records.
          * part 1: a worklist. Each line counts its inputs not yet placed; placing a name lowers the counts
            of the lines that read it, and a line whose count reaches 0 places its subject.
          * part 2: the lines `n is d from m` say n and m differ by a constant, so a union-find with offsets
            folds them away (939 names -> 612 groups). The `at` lines fix 124 groups. The `between` lines
            are then equations 2 n - a - b = c between groups. A worklist places a group when an equation has
            one unknown left; when it is stuck, a group gets a free parameter, and groups are kept as affine
            forms in the parameters (at most 11 terms here; past 24 the solvers fall back to 07/day07.c). Equations with nothing unknown left become
            constraints on the parameters (43 here, over 157 parameters), reduced by sparse elimination. X is
            forced when its form reduces to a constant. Arithmetic is mod p = 2^61 - 1, exact in that field;
            whole coordinates are read back from the residues (|v| < 2^40).
   v2   the text in three passes, so one line's work does not wait on the line before: the newline positions
        (a bitmap of each 64 bytes: one AVX-512 compare, or four NEON compares and pairwise adds), then each line without a branch on its kind (keys and numbers by SWAR,
        selects), then the keys into ids. Part 2's forms live in arrays, equations count their unknowns, and
        constraints are reduced fraction-free (one inverse at the end).
        Part 1 lists records by kind and places a subject by one formula for both relative and between
        lines (no branch on the kind).
   v3   v2 with the line pass in assembly (07/asm/day07_<isa>.S; build with -DD7ASM and the .S file).

   Timing, two ways. "same input": the input solved again and again, as usual; the branch predictor then
   learns much of the text (the byte-by-byte parse of v1 runs 3x faster than on text it has not seen).
   "fresh": the solvers rotate through 8 orders of the input's lines (same answers), which the predictor
   cannot learn; this is the cost of solving an input once.

       cc -O3 -std=c11 -o day07_fast 07/perf/day07_fast.c && ./day07_fast 07/input.txt
       cc -O3 -std=c11 -DD7ASM -o day07_fast 07/perf/day07_fast.c 07/asm/day07_<isa>.S
*/
#ifndef __APPLE__
#define _POSIX_C_SOURCE 200809L              /* clock_gettime, fmemopen under -std=c11 */
#endif
#define main day07_ref_main
#include "../day07.c"
#undef main

#include <stdint.h>
#include <time.h>
#ifdef __APPLE__
#include <libproc.h>
#include <unistd.h>
#endif

typedef unsigned long long (*solver)(void);
static const char *TEXT;
static size_t TLEN;

/* ---------------------------------------------------------------- parsing (v1, byte by byte) */

#define NN 2048                       /* names */
#define NL 2048                       /* lines */
#define HB 12                         /* hash table of 4096 slots */
enum { K_AT, K_REL, K_MID };
typedef struct { int32_t n, a, b, kind, x, y; } rec;

static rec R[NL];
static int nrec, nname;
static uint64_t HKEY[1 << HB];
static int16_t HVAL[1 << HB];
static uint32_t HGEN[1 << HB], gen;
static uint64_t NAMEKEY[NN];

static inline int name_id(uint64_t key)
{
    uint32_t h = (uint32_t)((key * 0x9E3779B97F4A7C15ull) >> (64 - HB));
    for (;;) {
        if (HGEN[h] != gen) { HGEN[h] = gen; HKEY[h] = key; NAMEKEY[nname] = key; return HVAL[h] = (int16_t)nname++; }
        if (HKEY[h] == key) return HVAL[h];
        h = (h + 1) & ((1 << HB) - 1);
    }
}

static inline const char *rd_name(const char *p, int *id)
{
    uint64_t k = 0;
    int i = 0;
    while (*p >= 'A' && *p <= 'Z') k |= (uint64_t)(unsigned char)*p++ << (8 * i++);
    *id = name_id(k);
    return p;
}
static inline const char *rd_int(const char *p, int32_t *v)
{
    int neg = 0;
    if (*p == '+') p++;
    else if (*p == '-') { neg = 1; p++; }
    int32_t x = 0;
    while (*p >= '0' && *p <= '9') x = x * 10 + (*p++ - '0');
    *v = neg ? -x : x;
    return p;
}

static void parse_v1(void)
{
    gen++; nrec = nname = 0;
    const char *p = TEXT, *e = TEXT + TLEN;
    while (p < e) {
        if (*p == '\n') { p++; continue; }
        rec *r = &R[nrec++];
        p = rd_name(p, &r->n) + 4;                         /* " is " */
        if (*p == 'a') {                                   /* at x,y */
            r->kind = K_AT; p = rd_int(p + 3, &r->x); p = rd_int(p + 1, &r->y);
        } else if (*p == 'b') {                            /* between A and B */
            r->kind = K_MID; p = rd_name(p + 8, &r->a); p = rd_name(p + 5, &r->b);
        } else {                                           /* dx,dy from A */
            r->kind = K_REL; p = rd_int(p, &r->x); p = rd_int(p + 1, &r->y); p = rd_name(p + 6, &r->a);
        }
        while (p < e && *p != '\n') p++;
    }
}

static inline uint64_t ld8(const char *p) { uint64_t w; memcpy(&w, p, 8); return w; }
static inline uint64_t digits8(uint64_t d)             /* 8 digit values, first in the low byte (SWAR) */
{
    d = d * 10 + (d >> 8);
    return (((d & 0x000000FF000000FFull) * (100 + (1000000ull << 32))) +
            (((d >> 16) & 0x000000FF000000FFull) * (1 + (10000ull << 32)))) >> 32;
}

/* v2: in three passes, so the work of one line does not wait on the line before.
     1. the newline positions: a bitmap of the text (one compare per 64 bytes with AVX-512, 16 with NEON),
        flattened into a list with four unconditional writes per 64-bit word;
     2. each line, without branches: its first name from the line start, its last name from the newline
        backwards, the name after `between`, two signed numbers; selects pick what the kind needs. Keys are
        the raw letters (no hashing yet), so lines are independent and overlap in the core;
     3. the keys into ids, the table updated with selects (an empty slot takes the key) rather than a
        branch on new-or-seen; only a collision loops. */
#if defined(__AVX512BW__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif
static uint32_t NLPOS[NL + 8];
static uint64_t K1[NL], KA[NL], KB[NL];
static int KL[3][NL], KC[3];             /* v2, v3: the records of each kind, in order */

static int newline_list(void)
{
    int k = 0;
    size_t nw = (TLEN + 63) / 64;
    for (size_t w = 0; w < nw; w++) {
        const char *b = TEXT + 64 * w;
        uint64_t m;
#if defined(__AVX512BW__)
        m = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512((const void *)b), _mm512_set1_epi8('\n'));
#elif defined(__aarch64__)
        /* NEON: four compares, each byte weighted by its bit, then three pairwise adds (simdjson's way) */
        static const uint8_t wb[16] = { 1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128 };
        const uint8x16_t W8 = vld1q_u8(wb), NLV = vdupq_n_u8('\n');
        const uint8_t *u = (const uint8_t *)b;
        uint8x16_t t0 = vandq_u8(vceqq_u8(vld1q_u8(u), NLV), W8), t1 = vandq_u8(vceqq_u8(vld1q_u8(u + 16), NLV), W8);
        uint8x16_t t2 = vandq_u8(vceqq_u8(vld1q_u8(u + 32), NLV), W8), t3 = vandq_u8(vceqq_u8(vld1q_u8(u + 48), NLV), W8);
        uint8x16_t s0 = vpaddq_u8(vpaddq_u8(t0, t1), vpaddq_u8(t2, t3));
        s0 = vpaddq_u8(s0, s0);
        m = vgetq_lane_u64(vreinterpretq_u64_u8(s0), 0);
#else
        m = 0;
        for (int j = 0; j < 64; j++) m |= (uint64_t)(b[j] == '\n') << j;
#endif
        if (64 * w + 64 > TLEN) m &= (TLEN % 64) ? (1ull << (TLEN % 64)) - 1 : ~0ull;
        uint32_t base = (uint32_t)(64 * w);
        int n = __builtin_popcountll(m);
        NLPOS[k + 0] = base + (uint32_t)__builtin_ctzll(m | (1ull << 63)); m &= m - 1;
        NLPOS[k + 1] = base + (uint32_t)__builtin_ctzll(m | (1ull << 63)); m &= m - 1;
        NLPOS[k + 2] = base + (uint32_t)__builtin_ctzll(m | (1ull << 63)); m &= m - 1;
        NLPOS[k + 3] = base + (uint32_t)__builtin_ctzll(m | (1ull << 63)); m &= m - 1;
        if (n > 4) for (int t = 4; t < n; t++) { NLPOS[k + t] = base + (uint32_t)__builtin_ctzll(m); m &= m - 1; }
        k += n;
    }
    if (k == 0 || NLPOS[k - 1] != TLEN - 1) NLPOS[k++] = (uint32_t)TLEN;   /* the last line may lack a newline */
    return k;
}

static inline uint64_t lowbytes(uint64_t w, int n) { return n >= 8 ? w : w & ((1ull << (8 * n)) - 1); }

/* one line [L, E): fills K1, KA, KB, kind, x, y of record i. Selects are written as masks, so the compiler
   emits no branch on the kind (which is unpredictable: 15% at, 45% between, 40% relative). */
static inline uint64_t sel(uint64_t m, uint64_t a, uint64_t b) { return (a & m) | (b & ~m); }
static inline int32_t num3(const char **pp)            /* [+-]digits */
{
    const char *s = *pp;
    unsigned c = (unsigned char)*s;
    int neg = c == '-', sg = neg | (c == '+');
    s += sg;
    uint64_t x = ld8(s) ^ 0x3030303030303030ull;
    int l = __builtin_ctzll(x & 0xF0F0F0F0F0F0F0F0ull) >> 3;
    int32_t v = (int32_t)digits8(x << (64 - 8 * l));
    *pp = s + l;
    return (v ^ -neg) + neg;
}
static inline void line3(const char *T, uint32_t L, uint32_t E, int i)
{
    const char *p = T + L;
    uint64_t w0 = ld8(p);
    int n1 = __builtin_ctzll(~w0 & 0x4040404040404040ull) >> 3;
    uint64_t key1 = lowbytes(w0, n1);
    unsigned k = (unsigned char)p[n1 + 4];
    uint64_t isA = k == 'a', isB = k == 'b', mA = -isA, mB = -isB;
    uint64_t wl = ld8(T + E - 8);                        /* the last name, if the line ends in one */
    int nl = __builtin_clzll((~wl & 0x4040404040404040ull) | 1) >> 3;
    uint64_t keyL = (wl >> 1) >> (63 - 8 * nl);
    uint64_t wa = ld8(p + n1 + 12);                      /* the name after "between " */
    int na = __builtin_ctzll(~wa & 0x4040404040404040ull) >> 3;
    uint64_t keyA = lowbytes(wa, na);
    const char *xs = p + n1 + 4 + 3 * isA;               /* first number: "at X" or "+dx" */
    int32_t X = num3(&xs);
    xs++;                                                /* the comma */
    int32_t Y = num3(&xs);
    K1[i] = key1;
    KA[i] = sel(mB, keyA, sel(mA, key1, keyL));
    KB[i] = sel(mA, key1, keyL);
    R[i].kind = (int32_t)(K_REL - isA + isB);            /* K_AT 0, K_REL 1, K_MID 2 */
    R[i].x = X;
    R[i].y = Y;
}


#ifndef NAMEID
#define NAMEID name_id
#endif
static inline int name_id3(uint64_t key)
{
    /* one branch per probe: stop at a match or an empty slot (taken almost always, so predictable); new or
       seen is then a select, not a branch */
    uint32_t h = (uint32_t)((key * 0x9E3779B97F4A7C15ull) >> (64 - HB));
    for (;;) {
        int stop = (HGEN[h] != gen) | (HKEY[h] == key);
        if (__builtin_expect(stop, 1)) break;
        h = (h + 1) & ((1 << HB) - 1);
    }
    int fresh = HGEN[h] != gen;
    int v = fresh ? nname : HVAL[h];
    HGEN[h] = gen; HKEY[h] = key; HVAL[h] = (int16_t)v;
    NAMEKEY[v] = key;
    nname += fresh;
    return v;
}

/* v3: v2's line passes in assembly (07/asm/day07_<isa>.S, build with -DD7ASM and the .S file) */
typedef struct {
    const char *T; const uint32_t *nl; uint64_t n;
    uint64_t *K1, *KA, *KB; rec *R; int *KL; int *KC; uint32_t *Q;
} d7_io;
static uint32_t QOFF[NL];
#ifdef D7ASM
void d7_parse(d7_io *io);
static void hash_records(void);
static void parse_v3(void)
{
    gen++; nname = 0;
    int n = newline_list();
    nrec = n;
    d7_io io = { TEXT, NLPOS, (uint64_t)n, K1, KA, KB, R, &KL[0][0], KC, QOFF };
    d7_parse(&io);
    hash_records();
}
#endif

static inline uint64_t last_name(const char *T, uint32_t E)   /* the name that ends at E */
{
    uint64_t wl = ld8(T + E - 8);
    int nl = __builtin_clzll((~wl & 0x4040404040404040ull) | 1) >> 3;
    return (wl >> 1) >> (63 - 8 * nl);
}
static inline uint64_t first_name(const char *p, int *n)       /* the name that starts at p */
{
    uint64_t w = ld8(p);
    *n = __builtin_ctzll(~w & 0x4040404040404040ull) >> 3;
    return lowbytes(w, *n);
}

static void hash_records(void);
static void parse_v2(void)
{
    gen++; nname = 0;
    int n = newline_list();
    nrec = n;
    const char *T = TEXT;
    int ca = 0, cr = 0, cb = 0;
    uint32_t L = 0;
    for (int i = 0; i < n; i++) {                        /* sort the lines by kind, without branches */
        uint32_t E = NLPOS[i];
        int n1;
        K1[i] = first_name(T + L, &n1);
        uint32_t q = L + (uint32_t)n1;
        unsigned k = (unsigned char)T[q + 4];
        int isA = k == 'a', isB = k == 'b', isR = 1 - isA - isB;
        int kind = K_REL - isA + isB;
        QOFF[i] = q; R[i].kind = kind;
        KL[kind][isA ? ca : isB ? cb : cr] = i;
        ca += isA; cb += isB; cr += isR;
        L = E + 1;
    }
    KC[K_AT] = ca; KC[K_REL] = cr; KC[K_MID] = cb;
    for (int t = 0; t < ca; t++) {                       /* NAME is at X,Y */
        int i = KL[K_AT][t];
        const char *s = T + QOFF[i] + 7;
        R[i].x = num3(&s); s++; R[i].y = num3(&s);
    }
    for (int t = 0; t < cr; t++) {                       /* NAME is +DX,-DY from M */
        int i = KL[K_REL][t];
        const char *s = T + QOFF[i] + 4;
        R[i].x = num3(&s); s++; R[i].y = num3(&s);
        KA[i] = last_name(T, NLPOS[i]);
    }
    for (int t = 0; t < cb; t++) {                       /* NAME is between A and B */
        int i = KL[K_MID][t], na;
        KA[i] = first_name(T + QOFF[i] + 12, &na);
        KB[i] = last_name(T, NLPOS[i]);
        R[i].x = R[i].y = 0;
    }
    hash_records();
}

static void hash_records(void)                         /* the keys into ids */
{
    for (int t = 0; t < KC[K_AT]; t++) { int i = KL[K_AT][t]; R[i].n = R[i].a = R[i].b = NAMEID(K1[i]); }
    for (int t = 0; t < KC[K_REL]; t++) { int i = KL[K_REL][t]; R[i].n = NAMEID(K1[i]); R[i].a = R[i].b = NAMEID(KA[i]); }
    for (int t = 0; t < KC[K_MID]; t++) {
        int i = KL[K_MID][t];
        R[i].n = NAMEID(K1[i]); R[i].a = NAMEID(KA[i]); R[i].b = NAMEID(KB[i]);
    }
}

#ifdef D7ASM
/* the assembly against parse_v2 on every line of a text (whose lines are not empty) */
static int test_lines(const char *t, size_t len, const char *what)
{
    static uint64_t a1[NL], aa[NL], ab[NL]; static rec ar[NL]; static int akl[3][NL], akc[3]; static uint32_t aq[NL];
    TEXT = t; TLEN = len;
    parse_v2();
    int n = newline_list();
    d7_io io = { t, NLPOS, (uint64_t)n, a1, aa, ab, ar, &akl[0][0], akc, aq };
    d7_parse(&io);
    for (int k = 0; k < 3; k++) {
        if (akc[k] != KC[k]) { fprintf(stderr, "%s: kind %d: %d lines, want %d\n", what, k, akc[k], KC[k]); return 0; }
        for (int j = 0; j < KC[k]; j++) {
            int i = KL[k][j];
            int bad = akl[k][j] != i || a1[i] != K1[i] || ar[i].kind != R[i].kind || aq[i] != QOFF[i];
            if (k != K_MID) bad |= ar[i].x != R[i].x || ar[i].y != R[i].y;
            if (k != K_AT) bad |= aa[i] != KA[i];
            if (k == K_MID) bad |= ab[i] != KB[i] || ar[i].x != 0 || ar[i].y != 0;
            if (bad) {
                uint32_t L = i ? NLPOS[i - 1] + 1 : 0;
                fprintf(stderr, "%s: line %d differs: %.*s\n", what, i + 1, (int)(NLPOS[i] - L), t + L);
                return 0;
            }
        }
    }
    return 1;
}
#endif

static int find_name(const char *s)
{
    uint64_t k = 0;
    for (int i = 0; s[i]; i++) k |= (uint64_t)(unsigned char)s[i] << (8 * i);
    uint32_t h = (uint32_t)((k * 0x9E3779B97F4A7C15ull) >> (64 - HB));
    while (HGEN[h] == gen) { if (HKEY[h] == k) return HVAL[h]; h = (h + 1) & ((1 << HB) - 1); }
    return -1;
}

#define PACK(x, y) ((unsigned long long)((x) + 50000000LL) * 100000000ULL + (unsigned long long)((y) + 50000000LL))
#define NONE 0ULL

/* ---------------------------------------------------------------- part 1: worklist */

static int cnt[NL], dstart[NN + 2], dlist[2 * NL], q[NN];
static uint8_t placed[NN];
static int32_t px1[NN], py1[NN];

static unsigned long long part1_solve(void)
{
    memset(dstart, 0, sizeof(int) * (nname + 1));
    memset(placed, 0, nname);
    for (int i = 0; i < nrec; i++) {
        const rec *r = &R[i];
        if (r->kind == K_REL) { dstart[r->a]++; cnt[i] = 1; }
        else if (r->kind == K_MID) { dstart[r->a]++; dstart[r->b]++; cnt[i] = 2; }
        else cnt[i] = 0;
    }
    for (int k = 0, s = 0; k <= nname; k++) { int t = dstart[k]; dstart[k] = s; s += t; }
    for (int i = 0; i < nrec; i++) {
        const rec *r = &R[i];
        if (r->kind != K_AT) { dlist[dstart[r->a]++] = i; if (r->kind == K_MID) dlist[dstart[r->b]++] = i; }
    }
    for (int k = nname; k > 0; k--) dstart[k] = dstart[k - 1];
    dstart[0] = 0;
    int qh = 0, qt = 0;
    for (int i = 0; i < nrec; i++) {
        const rec *r = &R[i];
        if (r->kind == K_AT && !placed[r->n]) { placed[r->n] = 1; px1[r->n] = r->x; py1[r->n] = r->y; q[qt++] = r->n; }
    }
    while (qh < qt) {
        int m = q[qh++];
        for (int j = dstart[m]; j < dstart[m + 1]; j++) {
            int i = dlist[j];
            if (--cnt[i] || placed[R[i].n]) continue;
            const rec *r = &R[i];
            int n = r->n;
            if (r->kind == K_REL) { px1[n] = px1[r->a] + r->x; py1[n] = py1[r->a] + r->y; }
            else { px1[n] = (px1[r->a] + px1[r->b]) / 2; py1[n] = (py1[r->a] + py1[r->b]) / 2; }
            placed[n] = 1; q[qt++] = n;
        }
    }
    int s = find_name("SHOVEL");
    return s >= 0 && placed[s] ? PACK(px1[s], py1[s]) : NONE;
}


/* part 1, v2: the same worklist with the records listed by kind. A relative line has b = a (and its offset
   in x, y), a between line x = y = 0, so both place their subject at (pos a + pos b + 2 (x, y)) / 2: one
   formula, no branch on the kind. */
static unsigned long long part1_lean(void)
{
    memset(dstart, 0, sizeof(int) * (nname + 2));
    memset(placed, 0, nname);
    for (int t = 0; t < KC[K_REL]; t++) { int i = KL[K_REL][t]; dstart[R[i].a + 1]++; cnt[i] = 1; }
    for (int t = 0; t < KC[K_MID]; t++) { int i = KL[K_MID][t]; dstart[R[i].a + 1]++; dstart[R[i].b + 1]++; cnt[i] = 2; }
    for (int k = 0; k < nname; k++) dstart[k + 1] += dstart[k];
    static int fill[NN];
    memcpy(fill, dstart, sizeof(int) * nname);
    for (int t = 0; t < KC[K_REL]; t++) { int i = KL[K_REL][t]; dlist[fill[R[i].a]++] = i; }
    for (int t = 0; t < KC[K_MID]; t++) { int i = KL[K_MID][t]; dlist[fill[R[i].a]++] = i; dlist[fill[R[i].b]++] = i; }
    int qh = 0, qt = 0;
    for (int t = 0; t < KC[K_AT]; t++) {
        const rec *r = &R[KL[K_AT][t]];
        int n = r->n, fresh = !placed[n];
        px1[n] = fresh ? r->x : px1[n]; py1[n] = fresh ? r->y : py1[n];
        placed[n] = 1; q[qt] = n; qt += fresh;
    }
    while (qh < qt) {
        int m = q[qh++];
        for (int j = dstart[m]; j < dstart[m + 1]; j++) {
            int i = dlist[j];
            if (--cnt[i] || placed[R[i].n]) continue;
            const rec *r = &R[i];
            int n = r->n;
            px1[n] = (px1[r->a] + px1[r->b] + 2 * r->x) / 2;
            py1[n] = (py1[r->a] + py1[r->b] + 2 * r->y) / 2;
            placed[n] = 1; q[qt++] = n;
        }
    }
    int s = find_name("SHOVEL");
    return s >= 0 && placed[s] ? PACK(px1[s], py1[s]) : NONE;
}

/* ---------------------------------------------------------------- part 2: groups, parameters, mod p */

#define P61 ((1ULL << 61) - 1)
static inline uint64_t mred(unsigned __int128 v)
{
    uint64_t lo = (uint64_t)v & P61, hi = (uint64_t)(v >> 61);
    uint64_t s = lo + hi;
    return s >= P61 ? s - P61 : s;
}
static inline uint64_t mmul(uint64_t a, uint64_t b) { return mred((unsigned __int128)a * b); }
static inline uint64_t madd(uint64_t a, uint64_t b) { uint64_t s = a + b; return s >= P61 ? s - P61 : s; }
static inline uint64_t mneg(uint64_t a) { return a ? P61 - a : 0; }
static inline uint64_t mof(int64_t v) { return v >= 0 ? (uint64_t)v : P61 - (uint64_t)(-v); }   /* |v| < 2^61 */
static uint64_t minv(uint64_t a)
{
    uint64_t r = 1, e = P61 - 2;
    while (e) { if (e & 1) r = mmul(r, a); a = mmul(a, a); e >>= 1; }
    return r;
}
static uint64_t INVS[17];                /* inverses of -8..8 (index c + 8) */
static inline uint64_t minv_small(int64_t c)
{
    if (c >= -8 && c <= 8) return INVS[c + 8];
    return minv(mof(c));
}
static inline int64_t msigned(uint64_t v) { return v > P61 / 2 ? -(int64_t)(P61 - v) : (int64_t)v; }

#define MT 24                         /* terms of an affine form (11 on the input, up to 16 on reorderings of it;
                                         more: the solvers fall back to 07/day07.c) */
typedef struct { int nt; int32_t par[MT]; uint64_t co[MT]; uint64_t cx, cy; } aff;

static int up[NN];
static int64_t ox[NN], oy[NN];        /* position = position of up + offset */
static int find(int x)
{
    int r = x;
    int64_t sx = 0, sy = 0;
    while (up[r] != r) { sx += ox[r]; sy += oy[r]; r = up[r]; }
    /* compress: every node on the path points at r with its full offset */
    while (up[x] != x) {
        int nx = up[x];
        int64_t tx = ox[x], ty = oy[x];
        up[x] = r; ox[x] = sx; oy[x] = sy;
        sx -= tx; sy -= ty; x = nx;
    }
    return r;
}

typedef struct { int nr; int32_t r[3]; int64_t c[3]; int64_t kx, ky; } eqn;   /* sum c_i pos(r_i) = k */
static eqn EQ[NL];
static int neq, estart[NN + 1], elist[3 * NL], eunk[NL], q2[NN], qh2, qt2;
static uint8_t edone[NL], gknown[NN], ganch[NN];
static aff G[NN];
static aff CONS[NL];
static int ncons, npar, overflow, cand[NL], ncand;

/* out = sum s_i * in_i (+ the constants), merging terms */
static void comb(aff *out, int k, const aff *const *in, const uint64_t *s)
{
    int32_t par[3 * MT]; uint64_t co[3 * MT]; int nt = 0;
    uint64_t cx = 0, cy = 0;
    for (int i = 0; i < k; i++) {
        cx = madd(cx, mmul(s[i], in[i]->cx)); cy = madd(cy, mmul(s[i], in[i]->cy));
        for (int t = 0; t < in[i]->nt; t++) {
            int p = in[i]->par[t], j = 0;
            uint64_t v = mmul(s[i], in[i]->co[t]);
            while (j < nt && par[j] != p) j++;
            if (j == nt) { par[nt] = p; co[nt++] = v; } else co[j] = madd(co[j], v);
        }
    }
    out->nt = 0; out->cx = cx; out->cy = cy;
    for (int j = 0; j < nt; j++)
        if (co[j]) {
            if (out->nt == MT) { overflow = 1; return; }
            out->par[out->nt] = par[j]; out->co[out->nt++] = co[j];
        }
}

static void know(int g) { gknown[g] = 1; q2[qt2++] = g; }

/* look at equation e: solve it if one group is unknown, record a constraint if none */
static void visit(int e)
{
    if (edone[e]) return;
    const eqn *E = &EQ[e];
    int unk = -1, nu = 0;
    for (int i = 0; i < E->nr; i++) if (!gknown[E->r[i]]) { nu++; unk = i; }
    eunk[e] = nu;
    if (nu == 2) cand[ncand++] = e;
    if (nu > 1) return;
    edone[e] = 1;
    const aff *in[4]; uint64_t s[4]; int k = 0;
    static aff kc;
    kc.nt = 0; kc.cx = mof(E->kx); kc.cy = mof(E->ky);
    if (nu == 0) {                                       /* sum c_i g_i - k = 0 */
        for (int i = 0; i < E->nr; i++) { in[k] = &G[E->r[i]]; s[k++] = mof(E->c[i]); }
        in[k] = &kc; s[k++] = mneg(1);
        comb(&CONS[ncons++], k, in, s);
        return;
    }
    uint64_t inv = minv_small(E->c[unk]);                /* g_u = (k - sum_{i != u} c_i g_i) / c_u */
    for (int i = 0; i < E->nr; i++) if (i != unk) { in[k] = &G[E->r[i]]; s[k++] = mmul(mneg(mof(E->c[i])), inv); }
    in[k] = &kc; s[k++] = inv;
    comb(&G[E->r[unk]], k, in, s);
    know(E->r[unk]);
}

static unsigned long long part2_solve(int ff)
{
    overflow = 0;
    for (int i = 0; i < nname; i++) { up[i] = i; ox[i] = oy[i] = 0; }
    for (int i = 0; i < nrec; i++) {                     /* n = m + d */
        const rec *r = &R[i];
        if (r->kind != K_REL) continue;
        int a = find(r->n), b = find(r->a);
        if (a == b) continue;
        /* pos(a) + ox[n] = pos(b) + ox[m] + d */
        int64_t dx = ox[r->a] + r->x - (r->n == a ? 0 : ox[r->n]), dy = oy[r->a] + r->y - (r->n == a ? 0 : oy[r->n]);
        up[a] = b; ox[a] = dx; oy[a] = dy;
    }
    for (int i = 0; i < nname; i++) find(i);             /* every name points at its group, full offset */
    memset(gknown, 0, nname); memset(ganch, 0, nname);
    qh2 = qt2 = 0; ncons = 0; npar = 0; neq = 0; ncand = 0;
    if (!INVS[9]) for (int c = -8; c <= 8; c++) if (c) INVS[c + 8] = minv(mof(c));
    for (int i = 0; i < nrec; i++) {
        const rec *r = &R[i];
        if (r->kind == K_AT) {
            int g = up[r->n];
            if (!ganch[g]) {
                ganch[g] = 1;
                G[g].nt = 0; G[g].cx = mof(r->x - ox[r->n]); G[g].cy = mof(r->y - oy[r->n]);
                know(g);
            }
        } else if (r->kind == K_MID) {                   /* 2 n - a - b = 0 over groups */
            eqn *E = &EQ[neq];
            int nm[3] = { r->n, r->a, r->b }; int64_t cf[3] = { 2, -1, -1 };
            E->nr = 0; E->kx = E->ky = 0;
            for (int t = 0; t < 3; t++) {
                int g = up[nm[t]], j = 0;
                E->kx -= cf[t] * ox[nm[t]]; E->ky -= cf[t] * oy[nm[t]];
                while (j < E->nr && E->r[j] != g) j++;
                if (j == E->nr) { E->r[E->nr] = g; E->c[E->nr++] = cf[t]; } else E->c[j] += cf[t];
            }
            int w = 0;                                   /* drop zero coefficients */
            for (int j = 0; j < E->nr; j++) if (E->c[j]) { E->r[w] = E->r[j]; E->c[w++] = E->c[j]; }
            E->nr = w;
            edone[neq] = 0;
            neq++;
        }
    }
    memset(estart, 0, sizeof(int) * (nname + 1));
    for (int e = 0; e < neq; e++) for (int j = 0; j < EQ[e].nr; j++) estart[EQ[e].r[j]]++;
    for (int k = 0, s = 0; k <= nname; k++) { int t = estart[k]; estart[k] = s; s += t; }
    for (int e = 0; e < neq; e++) for (int j = 0; j < EQ[e].nr; j++) elist[estart[EQ[e].r[j]]++] = e;
    for (int k = nname; k > 0; k--) estart[k] = estart[k - 1];
    estart[0] = 0;
    for (int e = 0; e < neq; e++) if (EQ[e].nr == 0) visit(e);
    int scan = 0;
    for (;;) {
        while (qh2 < qt2) {
            int g = q2[qh2++];
            for (int j = estart[g]; j < estart[g + 1]; j++) visit(elist[j]);
        }
        /* stuck: give a free parameter to an unknown group of a pending equation, one with two unknowns if
           any (the equations last seen with two unknowns are on a stack) */
        int pick = -1;
        while (ncand && pick < 0) {
            int e = cand[--ncand], nu = 0;
            if (edone[e]) continue;
            for (int i = 0; i < EQ[e].nr; i++) nu += !gknown[EQ[e].r[i]];
            if (nu == 2) pick = e;
        }
        for (int t = 0; t < neq && pick < 0; t++) {
            int e = (scan + t) % neq;
            if (edone[e]) continue;
            for (int i = 0; i < EQ[e].nr; i++) if (!gknown[EQ[e].r[i]]) { pick = e; scan = e; break; }
        }
        if (pick < 0) break;
        for (int i = 0; i < EQ[pick].nr; i++) {
            int g = EQ[pick].r[i];
            if (!gknown[g]) { G[g].nt = 1; G[g].par[0] = npar++; G[g].co[0] = 1; G[g].cx = G[g].cy = 0; know(g); break; }
        }
    }
    if (overflow) return 1;                              /* forms too long: caller falls back */
    /* sparse elimination on the constraints: row i gets pivot pv[i], later rows lose it */
    static int pv[NL];
    static uint64_t pc[NL];                              /* ff: the pivot's coefficient (rows not normalized) */
    static aff tb;
    int nrow = 0;
    static aff buf[2];
    for (int c = 0; c < ncons; c++) {
        const aff *A = &CONS[c];
        int w = 0;
        for (int i = 0; i < nrow; i++) {                 /* reduce by earlier rows */
            int j = 0;
            while (j < A->nt && A->par[j] != pv[i]) j++;
            if (j == A->nt) continue;
            const aff *in[2] = { A, &CONS[i] };
            uint64_t s[2] = { ff ? pc[i] : 1, mneg(A->co[j]) };     /* ff: p_i A - a_j row_i, no inverse */
            comb(&buf[w], 2, in, s); A = &buf[w]; w ^= 1;
        }
        if (A->nt == 0) continue;                        /* (0 = constant: consistent input, so 0) */
        if (ff) { if (A != &CONS[nrow]) CONS[nrow] = *A; pv[nrow] = CONS[nrow].par[0]; pc[nrow] = CONS[nrow].co[0]; nrow++; continue; }
        uint64_t inv = minv(A->co[0]);                   /* v1: normalize on its first term */
        const aff *in[1] = { A }; uint64_t s[1] = { inv };
        comb(&tb, 1, in, s);
        CONS[nrow] = tb; pv[nrow++] = tb.par[0];
    }
    if (overflow) return 1;
    int x = find_name("X");
    if (x < 0) return NONE;
    int g = up[x];
    if (!gknown[g]) return NONE;
    const aff *E = &G[g];
    int w = 0;
    uint64_t D = 1;                                      /* ff: E is D times the true form */
    for (int i = 0; i < nrow; i++) {
        int j = 0;
        while (j < E->nt && E->par[j] != pv[i]) j++;
        if (j == E->nt) continue;
        const aff *in[2] = { E, &CONS[i] };
        uint64_t s[2] = { ff ? pc[i] : 1, mneg(E->co[j]) };
        if (ff) D = mmul(D, pc[i]);
        comb(&buf[w], 2, in, s); E = &buf[w]; w ^= 1;
    }
    if (overflow) return 1;
    if (E->nt) return NONE;
    uint64_t cx = E->cx, cy = E->cy;
    if (ff && D != 1) { uint64_t inv = minv(D); cx = mmul(cx, inv); cy = mmul(cy, inv); }
    int64_t vx = msigned(madd(cx, mof(ox[x]))), vy = msigned(madd(cy, mof(oy[x])));
    if (vx > (1LL << 40) || vx < -(1LL << 40) || vy > (1LL << 40) || vy < -(1LL << 40)) return 2;   /* off the grid */
    return PACK(vx, vy);
}


/* ---------------------------------------------------------------- part 2, v2: the same method, leaner

   Affine forms live in arrays per group (no copies). Each equation keeps a count of its groups not yet
   known; a group becoming known lowers the counts of its equations, and an equation reaching 1 is solved,
   reaching 0 gives a constraint. Stuck: an equation last seen with 2 unknowns gets a parameter (else the
   first equation not done, by a pointer that only moves forwards). Constraints are reduced fraction-free
   (p_i A - a_j row_i), with one inverse at the end. */

static int32_t FPAR[NN + NL][MT];      /* forms: groups 0..nname-1, then constraints */
static uint64_t FCO[NN + NL][MT], FCX[NN + NL], FCY[NN + NL];
static uint8_t FNT[NN + NL];
static int ecnt[NL], ready[NL], nready;

/* form o = s0 f0 + s1 f1 + s2 f2 + (kx, ky), merging terms */
static inline void comb3(int o, int nf, const int *f, const uint64_t *sc, uint64_t kx, uint64_t ky)
{
    int32_t par[3 * MT]; uint64_t co[3 * MT]; int nt = 0;
    uint64_t cx = kx, cy = ky;
    for (int i = 0; i < nf; i++) {
        int g = f[i]; uint64_t s = sc[i];
        cx = madd(cx, mmul(s, FCX[g])); cy = madd(cy, mmul(s, FCY[g]));
        for (int t = 0, n = FNT[g]; t < n; t++) {
            int pp = FPAR[g][t], j = 0;
            uint64_t v = mmul(s, FCO[g][t]);
            while (j < nt && par[j] != pp) j++;
            if (j == nt) { par[nt] = pp; co[nt++] = v; } else co[j] = madd(co[j], v);
        }
    }
    int m = 0;
    for (int j = 0; j < nt; j++)
        if (co[j]) {
            if (m == MT) { overflow = 1; return; }
            FPAR[o][m] = par[j]; FCO[o][m++] = co[j];
        }
    FNT[o] = (uint8_t)m; FCX[o] = cx; FCY[o] = cy;
}

static inline void know3(int g) { gknown[g] = 1; q2[qt2++] = g; }

static void solve_eq3(int e)                          /* one unknown left: solve for it */
{
    const eqn *E = &EQ[e];
    int u = 0;
    while (gknown[E->r[u]]) u++;
    uint64_t inv = minv_small(E->c[u]);
    int f[3], nf = 0; uint64_t sc[3];
    for (int i = 0; i < E->nr; i++) if (i != u) { f[nf] = E->r[i]; sc[nf++] = mmul(mneg(mof(E->c[i])), inv); }
    comb3(E->r[u], nf, f, sc, mmul(mof(E->kx), inv), mmul(mof(E->ky), inv));
    edone[e] = 1;
    know3(E->r[u]);
}

static unsigned long long part2_lean(void)
{
    overflow = 0;
    for (int i = 0; i < nname; i++) { up[i] = i; ox[i] = oy[i] = 0; }
    for (int t = 0; t < KC[K_REL]; t++) {               /* (the v2 and v3 parses list records by kind) */
        const rec *r = &R[KL[K_REL][t]];
        int a = find(r->n), b = find(r->a);
        if (a == b) continue;
        int64_t dx = ox[r->a] + r->x - (r->n == a ? 0 : ox[r->n]), dy = oy[r->a] + r->y - (r->n == a ? 0 : oy[r->n]);
        up[a] = b; ox[a] = dx; oy[a] = dy;
    }
    for (int i = 0; i < nname; i++) find(i);
    memset(gknown, 0, nname); memset(ganch, 0, nname);
    qh2 = qt2 = 0; ncons = 0; npar = 0; neq = 0; ncand = 0; nready = 0;
    if (!INVS[9]) for (int c = -8; c <= 8; c++) if (c) INVS[c + 8] = minv(mof(c));
    for (int t = 0; t < KC[K_AT]; t++) {
        const rec *r = &R[KL[K_AT][t]];
        int g = up[r->n];
        if (!ganch[g]) { ganch[g] = 1; FNT[g] = 0; FCX[g] = mof(r->x - ox[r->n]); FCY[g] = mof(r->y - oy[r->n]); }
    }
    for (int t = 0; t < KC[K_MID]; t++) {
        const rec *r = &R[KL[K_MID][t]];
        {
            eqn *E = &EQ[neq];
            int g0 = up[r->n], g1 = up[r->a], g2 = up[r->b];
            E->kx = -2 * ox[r->n] + ox[r->a] + ox[r->b]; E->ky = -2 * oy[r->n] + oy[r->a] + oy[r->b];
            int64_t c0 = 2, c1 = -1, c2 = -1;
            if (g1 == g0) { c0 += c1; c1 = 0; }
            if (g2 == g0) { c0 += c2; c2 = 0; } else if (g2 == g1 && c1) { c1 += c2; c2 = 0; }
            int w = 0;
            if (c0) { E->r[w] = g0; E->c[w++] = c0; }
            if (c1) { E->r[w] = g1; E->c[w++] = c1; }
            if (c2) { E->r[w] = g2; E->c[w++] = c2; }
            E->nr = w; edone[neq] = 0; ecnt[neq] = w;
            if (w == 1) ready[nready++] = neq; else if (w == 2) cand[ncand++] = neq;
            else if (w == 0) edone[neq] = 1;
            neq++;
        }
    }
    memset(estart, 0, sizeof(int) * (nname + 1));
    for (int e = 0; e < neq; e++) for (int j = 0; j < EQ[e].nr; j++) estart[EQ[e].r[j] + 1]++;
    for (int k = 0; k < nname; k++) estart[k + 1] += estart[k];
    static int fill[NN];
    memcpy(fill, estart, sizeof(int) * nname);
    for (int e = 0; e < neq; e++) for (int j = 0; j < EQ[e].nr; j++) elist[fill[EQ[e].r[j]]++] = e;
    for (int g = 0; g < nname; g++) if (ganch[g]) know3(g);
    int scan = 0;
    for (;;) {
        for (;;) {
            if (qh2 < qt2) {
                int g = q2[qh2++];
                for (int j = estart[g]; j < estart[g + 1]; j++) {
                    int e = elist[j];
                    if (edone[e]) continue;
                    int k = --ecnt[e];
                    if (k == 1) ready[nready++] = e;
                    else if (k == 2) cand[ncand++] = e;
                    else if (k == 0) {                   /* constraint: sum c_i g_i - k = 0 */
                        const eqn *E = &EQ[e];
                        int f[3]; uint64_t sc[3];
                        for (int i = 0; i < E->nr; i++) { f[i] = E->r[i]; sc[i] = mof(E->c[i]); }
                        comb3(nname + ncons++, E->nr, f, sc, mneg(mof(E->kx)), mneg(mof(E->ky)));
                        edone[e] = 1;
                    }
                }
            } else if (nready) {
                int e = ready[--nready];
                if (!edone[e] && ecnt[e] == 1) solve_eq3(e);
            } else break;
        }
        int pick = -1;
        while (ncand && pick < 0) { int e = cand[--ncand]; if (!edone[e] && ecnt[e] == 2) pick = e; }
        while (pick < 0 && scan < neq) { if (!edone[scan]) pick = scan; else scan++; }
        if (pick < 0) break;
        const eqn *E = &EQ[pick];
        int u = 0;
        while (gknown[E->r[u]]) u++;
        int g = E->r[u];
        FNT[g] = 1; FPAR[g][0] = npar++; FCO[g][0] = 1; FCX[g] = FCY[g] = 0;
        know3(g);
    }
    if (overflow) return 1;
    static int pv[NL], rowf[NL];
    static uint64_t pc[NL];
    int nrow = 0, tmp = nname + ncons;                   /* two scratch forms after the constraints */
    for (int c = 0; c < ncons; c++) {
        int A = nname + c, w = 0;
        for (int i = 0; i < nrow; i++) {
            int j = 0, n = FNT[A];
            while (j < n && FPAR[A][j] != pv[i]) j++;
            if (j == n) continue;
            int f[2] = { A, rowf[i] }; uint64_t sc[2] = { pc[i], mneg(FCO[A][j]) };
            comb3(tmp + w, 2, f, sc, 0, 0); A = tmp + w; w ^= 1;
        }
        if (FNT[A] == 0) continue;
        if (A != nname + c) { int f[1] = { A }; uint64_t sc[1] = { 1 }; comb3(nname + c, 1, f, sc, 0, 0); A = nname + c; }
        rowf[nrow] = A; pv[nrow] = FPAR[A][0]; pc[nrow++] = FCO[A][0];
    }
    if (overflow) return 1;
    int x = find_name("X");
    if (x < 0) return NONE;
    int g = up[x];
    if (!gknown[g]) return NONE;
    int E = g, w = 0;
    uint64_t D = 1;
    for (int i = 0; i < nrow; i++) {
        int j = 0, n = FNT[E];
        while (j < n && FPAR[E][j] != pv[i]) j++;
        if (j == n) continue;
        int f[2] = { E, rowf[i] }; uint64_t sc[2] = { pc[i], mneg(FCO[E][j]) };
        D = mmul(D, pc[i]);
        comb3(tmp + w, 2, f, sc, 0, 0); E = tmp + w; w ^= 1;
    }
    if (overflow) return 1;
    if (FNT[E]) return NONE;
    uint64_t cx = FCX[E], cy = FCY[E];
    if (D != 1) { uint64_t inv = minv(D); cx = mmul(cx, inv); cy = mmul(cy, inv); }
    int64_t vx = msigned(madd(cx, mof(ox[x]))), vy = msigned(madd(cy, mof(oy[x])));
    if (vx > (1LL << 40) || vx < -(1LL << 40) || vy > (1LL << 40) || vy < -(1LL << 40)) return 2;
    return PACK(vx, vy);
}

static unsigned long long p2_ref(void);       /* the fallback when the forms grow past MT terms */
static unsigned long long parse_only(void) { parse_v1(); return (unsigned long long)nrec; }
static unsigned long long p2_v2(void) { parse_v2(); unsigned long long r = part2_lean(); return r == 1 ? p2_ref() : r; }
static unsigned long long p1_v2(void) { parse_v2(); return part1_lean(); }
static unsigned long long parse2_only(void) { parse_v2(); return (unsigned long long)nrec; }
#ifdef D7ASM
static unsigned long long parse3_only(void) { parse_v3(); return (unsigned long long)nrec; }
static unsigned long long p1_v3(void) { parse_v3(); return part1_lean(); }
static unsigned long long p2_v3(void) { parse_v3(); unsigned long long r = part2_lean(); return r == 1 ? p2_ref() : r; }
#endif
static unsigned long long p1_v1(void) { parse_v1(); return part1_solve(); }
static unsigned long long p2_v1(void) { parse_v1(); unsigned long long r = part2_solve(0); return r == 1 ? p2_ref() : r; }

/* ---------------------------------------------------------------- the reference, as solvers */

static answers ref_answers(const char *t, size_t n)
{
    answers A;
    FILE *f = fmemopen((void *)t, n, "r");
    if (!f || solve(f, &A, 0)) { fprintf(stderr, "ref failed\n"); exit(1); }
    fclose(f);
    return A;
}
static unsigned long long p1_ref(void) { answers A = ref_answers(TEXT, TLEN); return A.p1 ? PACK(A.p1x, A.p1y) : NONE; }
static unsigned long long p2_ref(void)
{
    answers A = ref_answers(TEXT, TLEN);
    return A.p2 == 1 ? PACK(A.p2x, A.p2y) : A.p2 == 2 ? 2 : NONE;
}

typedef struct { const char *name; solver f, ref; } entry;
static const entry S[] = {
    { "parse v1 (alone)", parse_only, parse_only },
    { "parse v2 (alone)", parse2_only, parse2_only },
#ifdef D7ASM
    { "parse v3 (alone)", parse3_only, parse3_only },
#endif
    { "part 1 ref (07/day07.c)", p1_ref, p1_ref },
    { "part 1 v1 (bytes, worklist)", p1_v1, p1_ref },
    { "part 1 v2 (line passes, worklist)", p1_v2, p1_ref },
#ifdef D7ASM
    { "part 1 v3 (asm lines, worklist)", p1_v3, p1_ref },
#endif
    { "part 2 ref (07/day07.c)", p2_ref, p2_ref },
    { "part 2 v1 (bytes, groups mod p)", p2_v1, p2_ref },
    { "part 2 v2 (line passes, lean forms)", p2_v2, p2_ref },
#ifdef D7ASM
    { "part 2 v3 (asm lines, lean forms)", p2_v3, p2_ref },
#endif
};
#define NS ((int)(sizeof S / sizeof S[0]))

/* ---------------------------------------------------------------- random instructions */

static uint64_t rs = 88172645463325252ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static int rn(int n) { return (int)(rnd() % (uint64_t)n); }

/* Random true positions; every line is true of them, so the instructions are consistent. Some names are
   placed forwards, some only backwards (an input of a line whose subject is known), some nowhere. */
static size_t random_instr(char *out)
{
    enum { MAXR = 600 };
    static char nm[MAXR][8]; static int64_t X[MAXR], Y[MAXR];
    int n = 20 + rn(400);
    for (int i = 0; i < n; i++) {
        for (;;) {
            int len = 1 + rn(6);
            for (int k = 0; k < len; k++) nm[i][k] = (char)('A' + rn(26));
            nm[i][len] = 0;
            int dup = !strcmp(nm[i], "SHOVEL") || !strcmp(nm[i], "X");
            for (int j = 0; j < i && !dup; j++) dup = !strcmp(nm[i], nm[j]);
            if (!dup) break;
        }
    }
    strcpy(nm[rn(n)], "SHOVEL");
    int xi; do xi = rn(n); while (!strcmp(nm[xi], "SHOVEL")); strcpy(nm[xi], "X");
    static char line[4 * MAXR][64]; int nl = 0;
    int nroot = 1 + rn(4);
    for (int i = 0; i < n; i++) {
        int kind = i < nroot ? 0 : rn(10);
        if (kind == 0 || kind == 1) {                    /* anchored, or a root left free */
            X[i] = 2 * (rn(20000)); Y[i] = 2 * (rn(20000));
            if (kind == 0 && rn(4)) { snprintf(line[nl++], 64, "%s is at %lld,%lld", nm[i], (long long)X[i], (long long)Y[i]); }
        } else if (kind < 6) {                           /* relative to an earlier name */
            int m = rn(i), dx = rn(801) - 400, dy = rn(801) - 400;
            X[i] = X[m] + dx; Y[i] = Y[m] + dy;
            snprintf(line[nl++], 64, "%s is %c%d,%c%d from %s", nm[i], dx < 0 ? '-' : '+', abs(dx), dy < 0 ? '-' : '+', abs(dy), nm[m]);
        } else if (kind < 9) {                           /* between two earlier names of matching parity */
            int a = rn(i), b = rn(i), tries = 0;
            while (((X[a] + X[b]) & 1 || (Y[a] + Y[b]) & 1) && tries++ < 20) b = rn(i);
            if ((X[a] + X[b]) & 1 || (Y[a] + Y[b]) & 1) { X[i] = X[a]; Y[i] = Y[a]; snprintf(line[nl++], 64, "%s is +0,-0 from %s", nm[i], nm[a]); continue; }
            X[i] = (X[a] + X[b]) / 2; Y[i] = (Y[a] + Y[b]) / 2;
            snprintf(line[nl++], 64, "%s is between %s and %s", nm[i], nm[a], nm[b]);
        } else {                                          /* backwards: an earlier name is between this one and another */
            int z = rn(i), b = rn(i);
            X[i] = 2 * X[z] - X[b]; Y[i] = 2 * Y[z] - Y[b];
            snprintf(line[nl++], 64, "%s is between %s and %s", nm[z], nm[i], nm[b]);
        }
    }
    int extra = rn(n);                                   /* redundant lines */
    for (int k = 0; k < extra; k++) {
        int a = rn(n), b = rn(n);
        if (rn(3)) {
            long long dx = X[a] - X[b], dy = Y[a] - Y[b];
            if (llabs(dx) > 99999 || llabs(dy) > 99999) continue;
            snprintf(line[nl++], 64, "%s is %c%lld,%c%lld from %s", nm[a], dx < 0 ? '-' : '+', llabs(dx), dy < 0 ? '-' : '+', llabs(dy), nm[b]);
        } else snprintf(line[nl++], 64, "%s is at %lld,%lld", nm[a], (long long)X[a], (long long)Y[a]);
    }
    for (int i = nl - 1; i > 0; i--) { int j = rn(i + 1); char t[64]; memcpy(t, line[i], 64); memcpy(line[i], line[j], 64); memcpy(line[j], t, 64); }
    size_t len = 0;
    for (int i = 0; i < nl; i++) len += (size_t)sprintf(out + len, "%s%s", line[i], i + 1 < nl ? "\n" : "");
    out[len] = 0;
    return len;
}

static long STAT[2][3];
static int check_all(const char *t, size_t n, const char *what)
{
    TEXT = t; TLEN = n;
    answers A = ref_answers(t, n);
    unsigned long long w1 = A.p1 ? PACK(A.p1x, A.p1y) : NONE;
    unsigned long long w2 = A.p2 == 1 ? PACK(A.p2x, A.p2y) : A.p2 == 2 ? 2 : NONE;
    for (int i = 0; i < NS; i++) {
        if (S[i].f == S[i].ref) continue;
        unsigned long long got = S[i].f(), want = S[i].ref == p1_ref ? w1 : w2;
        if (got == 1) continue;                          /* fell back (forms too long): not a wrong answer */
        STAT[S[i].ref == p1_ref][got == NONE ? 0 : got == 2 ? 1 : 2]++;
        if (got != want) { fprintf(stderr, "%s: %s gives %llu, ref %llu\n", what, S[i].name, got, want); return 0; }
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
static double time_solver(solver f)
{
    long iters = 1;
    for (;;) {
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) sink += f();
        if (now_ns() - t0 > 5e7 || iters > (1L << 30)) break;
        iters *= 2;
    }
    double best = 1e300;
    g_ins = g_cyc = 1e300;
    for (int k = 0; k < 7; k++) {
        uint64_t i0, c0, i1, c1;
        counters(&i0, &c0);
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) { sink += f(); __asm__ volatile("" ::: "memory"); }
        double t = (now_ns() - t0) / (double)iters;
        counters(&i1, &c1);
        if (t < best) best = t;
        if ((double)(c1 - c0) / iters < g_cyc) g_cyc = (double)(c1 - c0) / iters;
        if ((double)(i1 - i0) / iters < g_ins) g_ins = (double)(i1 - i0) / iters;
    }
    return best;
}
/* "fresh": TEXT rotates through 8 orders of the lines */
static char SHUF[8][1 << 16];
static size_t SHUFLEN[8];
static int shuf_cur;
static solver fresh_f;
static unsigned long long fresh(void)
{
    shuf_cur = (shuf_cur + 1) & 7;
    TEXT = SHUF[shuf_cur]; TLEN = SHUFLEN[shuf_cur];
    return fresh_f();
}
static void make_shuffles(const char *t, size_t n)
{
    static uint32_t st[NL], en[NL];
    int nl = 0;
    for (size_t i = 0; i < n; ) {
        size_t j = i;
        while (j < n && t[j] != '\n') j++;
        if (j > i) { st[nl] = (uint32_t)i; en[nl++] = (uint32_t)j; }
        i = j + 1;
    }
    uint64_t r = 12345;
    for (int k = 0; k < 8; k++) {
        static int ord[NL];
        for (int i = 0; i < nl; i++) ord[i] = i;
        for (int i = nl - 1; i > 0 && k; i--) {
            r ^= r << 13; r ^= r >> 7; r ^= r << 17;
            int j = (int)(r % (uint64_t)(i + 1)), x = ord[i]; ord[i] = ord[j]; ord[j] = x;
        }
        size_t len = 0;
        for (int i = 0; i < nl; i++) {
            memcpy(SHUF[k] + len, t + st[ord[i]], en[ord[i]] - st[ord[i]]);
            len += en[ord[i]] - st[ord[i]];
            if (i + 1 < nl) SHUF[k][len++] = '\n';
        }
        memset(SHUF[k] + len, 0, 64);
        SHUFLEN[k] = len;
    }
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

#ifdef D7ASM
/* the pieces of v3, each timed alone on the parsed input */
static d7_io PIO;
static unsigned long long piece_newlines(void) { return (unsigned long long)newline_list(); }
static unsigned long long piece_lines(void) { d7_parse(&PIO); return (unsigned long long)KC[0]; }
static unsigned long long piece_hash(void) { gen++; nname = 0; hash_records(); return (unsigned long long)nname; }
static unsigned long long piece_solve1(void) { return part1_lean(); }
static unsigned long long piece_solve2(void) { return part2_lean(); }
#endif

#ifndef DAY07_NO_MAIN
int main(int argc, char **argv)
{
    FILE *f = fopen(argc > 1 ? argv[1] : "07/input.txt", "rb");
    if (!f) { perror("input"); return 1; }
    static char text[1 << 16];
    size_t len = fread(text, 1, sizeof text - 64, f);
    fclose(f);
    memset(text + len, 0, 64);
    static char rt[1 << 18];
    int nrand = argc > 2 ? atoi(argv[2]) : 200;
    for (int k = 0; k < nrand; k++) {
        size_t rl = random_instr(rt);
        char what[48]; snprintf(what, sizeof what, "random instructions %d", k);
#ifdef D7ASM
        if (!test_lines(rt, rl, what)) return 1;
#endif
        if (!check_all(rt, rl, what)) { FILE *o = fopen("/tmp/day07_fail.txt", "w"); if (o) { fwrite(rt, 1, rl, o); fclose(o); } return 1; }
    }
#ifdef D7ASM
    if (!test_lines(text, len, "input")) return 1;
#endif
    if (!check_all(text, len, "input")) return 1;
    TEXT = text; TLEN = len;
    unsigned long long a1 = p1_v1(), a2 = p2_v1();
    printf("answers: part 1 %lld,%lld, part 2 %lld,%lld\n", (long long)(a1 / 100000000ULL) - 50000000LL,
           (long long)(a1 % 100000000ULL) - 50000000LL, (long long)(a2 / 100000000ULL) - 50000000LL,
           (long long)(a2 % 100000000ULL) - 50000000LL);
    printf("random + input outcomes: part 1 none %ld / placed %ld; part 2 not forced %ld / off grid %ld / forced %ld\n",
           STAT[1][0], STAT[1][2], STAT[0][0], STAT[0][1], STAT[0][2]);
    printf("tests: every version agrees with ref on the input and on %d random instruction sets\n"
           "       (consistent by construction; names placed forwards, only backwards, or nowhere)\n", nrand);
#ifdef COUNT
    p2_v2(); printf("count: %d lines (trips of the line loop), %d names, %d equations, %d parameters, %d constraints\n", nrec, nname, neq, npar, ncons);
    return 0;
#endif
    double ghz = measure_ghz();
    printf("clock: %.2f GHz (dependent adds)\n", ghz);
    make_shuffles(text, len);
    for (int k = 0; k < 8; k++) {                        /* every order gives the same answers */
        TEXT = SHUF[k]; TLEN = SHUFLEN[k];
        if (p1_v1() != a1 || p2_v1() != a2 || p1_v2() != a1 || p2_v2() != a2) { fprintf(stderr, "line order %d changes the answers\n", k); return 1; }
    }
    printf("%-36s %10s %10s %12s %12s %12s %12s\n", "", "same input", "", "", "", "fresh", "");
    printf("%-36s %10s %10s %12s %12s %12s %12s\n", "", "ns", "cycles", "instructions", "ctr cycles", "cycles", "ctr cycles");
    for (int i = 0; i < NS; i++) {
        TEXT = text; TLEN = len;
        double tt = time_solver(S[i].f);
        printf("%-36s %10.0f %10.0f", S[i].name, tt, tt * ghz);
        if (g_cyc > 0 && g_cyc < 1e299) printf(" %12.0f %12.0f", g_ins, g_cyc); else printf(" %12s %12s", "", "");
        if (S[i].f != p1_ref && S[i].f != p2_ref) {
            fresh_f = S[i].f;
            double tf = time_solver(fresh);
            printf(" %12.0f", tf * ghz);
            if (g_cyc > 0 && g_cyc < 1e299) printf(" %12.0f", g_cyc);
        }
        printf("\n");
    }
#ifdef D7ASM
    TEXT = text; TLEN = len;
    int nl = newline_list();
    PIO = (d7_io){ TEXT, NLPOS, (uint64_t)nl, K1, KA, KB, R, &KL[0][0], KC, QOFF };
    parse_v3();
    static const struct { const char *name; solver f; } P[] = {
        { "v3 piece: newlines", piece_newlines }, { "v3 piece: line passes (asm)", piece_lines },
        { "v3 piece: keys to ids", piece_hash }, { "v3 piece: part 1 worklist", piece_solve1 },
        { "v3 piece: part 2 forms", piece_solve2 } };
    for (int i = 0; i < 5; i++) {
        double tt = time_solver(P[i].f);
        printf("%-36s %10.0f %10.0f", P[i].name, tt, tt * ghz);
        if (g_cyc > 0 && g_cyc < 1e299) printf(" %12.0f %12.0f", g_ins, g_cyc);
        printf("\n");
    }
#endif
    return 0;
}
#endif
