/* Advent of Code 2026, Day 3: fast versions of both parts, a test harness and a benchmark.
   AI-assisted (Claude), human review required.

   Build and run:   cc -O3 -o day03_fast 03/perf/day03_fast.c && ./day03_fast 03/input.txt
   (on x86 add -march=native: the AVX-512 kernel needs AVX-512F and VPOPCNTDQ).

   All versions take the input text as it is in the file (rows of '#' and '.', one per line) and
   return both answers. Each one is tested against the plain one (`solve_ref`, the loops of
   03/day03.c) on the input and on random maps of many shapes before it is timed.

   The algorithm (03/Day03/Part2Fast.lean, `fast2_eq`). Rows are bit masks (bit c = tree in column
   c). A canonical square with edge (a, b), a >= 1, b >= 0, and top corner in row s has its corners
   in rows s+b, s+a+b, s+a, s, and the columns where all four are trees are the set bits of

       R[s+b] & (R[s+a+b] >> b) & (R[s+a] >> (a+b)) & (R[s] >> a)

   so part 2 is a sum of popcounts over (a, b, s): 467,180 of them for a 141 x 141 map
   (03/Day03/Roofline.lean, `quads_input`). Part 1 is the same sum with b = 0 only: for b = 0 the
   four rows are s, s+a, s+a, s with shifts 0, 0, a, a, which is the part 1 test for side d = a
   (`Fast.lean`). So one pass gives both answers.

   Every version first builds a table T[k][r] = R[r] >> k for all shifts k, so the inner loop is
   four loads, three ANDs and a popcount, with no shifts. When W - a - b <= 128 (a + b >= 13 for
   W = 141) every set bit is below bit 128 and only the low 128 bits are kept: the narrow table,
   16 bytes per row, and consecutive s are consecutive 16-byte rows. Otherwise the wide table,
   32 bytes per row (W <= 192 here; wider maps fall back to the plain loops).

     solve_ref      the plain loops of day03.c (part 1: every (d, r, c); part 2: every tree and
                    canonical edge).
     solve_bits     the tables and the inner loop in portable C: two 64-bit words per narrow row,
                    __builtin_popcountll.
     solve_neon     (AArch64) the inner loop on q registers: 4 loads, 3 AND, CNT, UADALP per row.
     solve_avx512   (x86, AVX-512F + VPOPCNTDQ) four consecutive rows per 64-byte load: 4 loads,
                    VPANDQ + VPTERNLOGQ (the compiler merges two of the three ANDs), VPOPCNTQ,
                    VPADDQ per four rows; wide rows two per load.
     v3 (below, "the corner sweep") counts part 2 per tree and row step instead, 68,812 popcounts
     instead of 467,180, with no shift tables:
     solve_sweep3       portable C;
     solve_sweep3_neon  (AArch64) per unit 3 loads, 2 AND, CNT, and ADD/UADALP shared by two units;
     solve_sweep3_x86   (x86, AVX-512VL + VPOPCNTDQ) per unit 3 loads, VPTERNLOGQ, VPOPCNTQ, VPADDQ
                        on 128-bit registers.
     solve_sweep4_neon, solve_sweep4_x86: v4, the same with four units per step and two accumulators, and
                        40-byte line slots (all v3 versions use them too).

   Proofs about this file: 03/Day03/SweepRoofline.lean (floors), 03/Day03/Optimal.lean (no shorter block),
   03/Day03/MemSafety.lean (every index the sweep computes is in bounds, for every map up to 192 x 192). */

#define _POSIX_C_SOURCE 200809L   /* clock_gettime under -std=c11 */
#ifdef __APPLE__
#define _DARWIN_C_SOURCE 1        /* keep the BSD types and rusage_info (libproc.h) visible */
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(DAY03_NEON_SHIM)
#include DAY03_NEON_SHIM                 /* NEON intrinsics as checked C, for the bounded model check only */
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif
#if defined(__x86_64__) && defined(__AVX512F__) && defined(__AVX512VPOPCNTDQ__)
#include <immintrin.h>
#define HAVE_AVX512 1
#endif
#ifdef __APPLE__
#include <libproc.h>
#include <sys/resource.h>
#include <unistd.h>
#endif

typedef void (*solver)(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2);

#ifndef MAXD                           /* (overridable for the bounded model check, CBMC) */
#define MAXD 192                       /* fast versions: at most 192 rows and 192 columns */
#endif

/* ---- reading the map ---- */

/* Rows of the text: start of each row and its length; returns the number of rows, or -1 if the
   rows differ in length, a character is not '#' or '.', or there are more than maxr rows. */
static int split_rows(const uint8_t *p, size_t n, const uint8_t **row, int maxr, int *w)
{
    int h = 0;
    *w = -1;
    size_t i = 0;
    while (i < n) {
        size_t j = i;
        while (j < n && p[j] != '\n') j++;
        size_t len = j;
        if (len > i && p[len - 1] == '\r') len--;
        if (len > i) {
            if (h >= maxr) return -1;
            if (*w < 0) *w = (int)(len - i);
            else if (*w != (int)(len - i)) return -1;
            for (size_t k = i; k < len; k++)
                if (p[k] != '#' && p[k] != '.') return -1;
            row[h++] = p + i;
        }
        i = j + 1;
    }
    if (*w < 0) *w = 0;
    return h;
}

/* ---- the plain loops (03/day03.c) ---- */

static void solve_ref(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    static const uint8_t *row[4096];
    int w, h = split_rows(p, n, row, 4096, &w);
    unsigned long long n1 = 0, n2 = 0;
    if (h < 0) { *a1 = *a2 = ~0ULL; return; }
#define T(r, c) ((r) >= 0 && (r) < h && (c) >= 0 && (c) < w && row[r][c] == '#')
    for (int d = 1; d < w; d++)
        for (int r = 0; r + d < h; r++)
            for (int c = 0; c + d < w; c++)
                n1 += T(r, c) && T(r, c + d) && T(r + d, c) && T(r + d, c + d);
    for (int r = 0; r < h; r++)
        for (int c = 0; c < w; c++) {
            if (!T(r, c)) continue;
            for (int a = 1; a < h; a++)
                for (int b = 0; a + b < h && a + b < w; b++)
                    n2 += T(r + a, c + b) && T(r + a - b, c + b + a) && T(r - b, c + a);
        }
#undef T
    *a1 = n1;
    *a2 = n2;
}

/* ---- the tables ---- */

static uint64_t RW[MAXD][3];                                   /* rows as 192-bit masks */
#ifndef TILE
#define TILE 6
#endif
#define PAD 4                          /* zero rows after the last row of each table */
static uint64_t TN[MAXD][MAXD + PAD][2] __attribute__((aligned(64))); /* narrow: low 128 bits of R >> k */
static uint64_t TW[MAXD][MAXD + PAD][4] __attribute__((aligned(64))); /* wide: R >> k (k < W - 128) */

/* Rows to masks, eight characters at a time. Returns h, or -1 if the map is not one the fast
   versions take (they then fall back to solve_ref, which also reports bad input).
   x ^ "........" is 0 in a '.' byte and 0x0D in a '#' byte; any other character gives another
   value, caught by comparing with 13 * (bit 0 of each byte). */
static int load_masks(const uint8_t *p, size_t n, int *wp)
{
    const uint64_t DOTS = 0x2E2E2E2E2E2E2E2EULL, ONES = 0x0101010101010101ULL;
    int h = 0, w = -1;
    size_t i = 0;
    while (i < n) {
        const uint8_t *nl = memchr(p + i, '\n', n - i);
        size_t j = nl ? (size_t)(nl - p) : n, len = j - i;
        if (len > 0 && p[j - 1] == '\r') len--;
        if (len > 0) {
            if (h >= MAXD || len > MAXD || (w >= 0 && (size_t)w != len)) return -1;
            w = (int)len;
            uint64_t m[3] = {0, 0, 0};
            size_t c = 0;
            for (; c + 8 <= len; c += 8) {
                uint64_t x;
                memcpy(&x, p + i + c, 8);
                uint64_t t = x ^ DOTS, u = t & ONES;
                if (t != u * 13) return -1;
                m[c >> 6] |= ((u * 0x0102040810204080ULL) >> 56) << (c & 63);
            }
            for (; c < len; c++) {
                uint8_t ch = p[i + c];
                if (ch != '#' && ch != '.') return -1;
                m[c >> 6] |= (uint64_t)(ch == '#') << (c & 63);
            }
            RW[h][0] = m[0]; RW[h][1] = m[1]; RW[h][2] = m[2];
            h++;
        }
        i = j + 1;
    }
    *wp = w < 0 ? 0 : w;
    return h;
}

/* Build both tables; returns kw = W - 128 (the wide table holds shifts k < kw: a + b < kw needs
   bits >= 128). Each row is shifted one bit at a time in three registers. */
static int build_tables(int h, int w)
{
    int kw = w - 128 > 0 ? w - 128 : 0;
    static uint64_t M[MAXD][3];
    memcpy(M, RW, sizeof(uint64_t) * 3 * (size_t)h);
    for (int k = 0; k < w; k++) {          /* table k, written in order; then shift every row */
        for (int r = 0; r < h; r++) {
            uint64_t m0 = M[r][0], m1 = M[r][1], m2 = M[r][2];
            TN[k][r][0] = m0;
            TN[k][r][1] = m1;
            if (k < kw) {
                TW[k][r][0] = m0; TW[k][r][1] = m1; TW[k][r][2] = m2; TW[k][r][3] = 0;
            }
            M[r][0] = (m0 >> 1) | (m1 << 63);
            M[r][1] = (m1 >> 1) | (m2 << 63);
            M[r][2] = m2 >> 1;
        }
        memset(TN[k][h], 0, sizeof TN[k][h] * PAD);
        if (k < kw) memset(TW[k][h], 0, sizeof TW[k][h] * PAD);
    }
    return kw;
}

/* Wide quads (a + b < kw) in portable C; the wide table is small and rarely used. */
static unsigned long long wide_count(int h, int a, int b)
{
    unsigned long long t = 0;
    for (int s = 0; s + a + b < h; s++)
        for (int i = 0; i < 4; i++)
            t += (unsigned long long)__builtin_popcountll(TW[0][s + b][i] & TW[b][s + a + b][i]
                                                          & TW[a + b][s + a][i] & TW[a][s][i]);
    return t;
}

/* The driver: for each edge (a, b), add the popcounts over s; b = 0 also counts for part 1.
   The edges are visited in TILE x TILE tiles of (a, b), so the tables a tile uses (tables 0, a, b
   and a + b: about 4 TILE tables of 16 bytes x H) stay in the L1 cache. The inner loops run over
   whole groups of 2 or 4 rows: past the last row they read the zero rows after the table (row
   s + a + b >= H of table b is zero), which add nothing. */
#define EDGES(...)                                                                      \
    for (int A = 1; A < m; A += TILE)                                                   \
        for (int B = 0; A + B < m; B += TILE)                                           \
            for (int a = A; a < A + TILE && a < m; a++)                                 \
                for (int b = B; b < B + TILE && a + b < m; b++) { __VA_ARGS__ }

static void solve_bits(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    int w, h = load_masks(p, n, &w);
    if (h < 0) { solve_ref(p, n, a1, a2); return; }
    int kw = build_tables(h, w), m = h < w ? h : w;
    unsigned long long n1 = 0, n2 = 0;
    EDGES(
        unsigned long long t = 0;
        if (a + b < kw) t = wide_count(h, a, b);
        else {
            const uint64_t (*p0)[2] = TN[0] + b, (*p1)[2] = TN[b] + a + b,
                           (*q2)[2] = TN[a + b] + a, (*p3)[2] = TN[a];
            for (int s = 0; s < h - a - b; s++)
                t += (unsigned long long)__builtin_popcountll(p0[s][0] & p1[s][0] & q2[s][0] & p3[s][0])
                   + (unsigned long long)__builtin_popcountll(p0[s][1] & p1[s][1] & q2[s][1] & p3[s][1]);
        }
        n2 += t;
        if (b == 0) n1 += t;
    )
    *a1 = n1;
    *a2 = n2;
}

#if defined(__aarch64__)
static void solve_neon(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    int w, h = load_masks(p, n, &w);
    if (h < 0) { solve_ref(p, n, a1, a2); return; }
    int kw = build_tables(h, w), m = h < w ? h : w;
    unsigned long long n1 = 0;
    uint32x4_t tot = vdupq_n_u32(0);
    EDGES(
        if (a + b < kw) {                      /* wide rows: two q registers each */
            const uint8_t *p0 = (const uint8_t *)TW[0][b], *p1 = (const uint8_t *)TW[b][a + b],
                          *q2 = (const uint8_t *)TW[a + b][a], *p3 = (const uint8_t *)TW[a][0];
            uint16x8_t acc = vdupq_n_u16(0);
            for (int s = 0; s < h - a - b; s++) {
                uint8x16_t x0 = vandq_u8(vandq_u8(vld1q_u8(p0 + 32 * s), vld1q_u8(p1 + 32 * s)),
                                         vandq_u8(vld1q_u8(q2 + 32 * s), vld1q_u8(p3 + 32 * s)));
                uint8x16_t x1 = vandq_u8(vandq_u8(vld1q_u8(p0 + 32 * s + 16), vld1q_u8(p1 + 32 * s + 16)),
                                         vandq_u8(vld1q_u8(q2 + 32 * s + 16), vld1q_u8(p3 + 32 * s + 16)));
                acc = vpadalq_u8(acc, vaddq_u8(vcntq_u8(x0), vcntq_u8(x1)));
            }
            if (b == 0) n1 += vaddlvq_u16(acc);
            tot = vpadalq_u16(tot, acc);
        } else {
            const uint8_t *p0 = (const uint8_t *)TN[0][b], *p1 = (const uint8_t *)TN[b][a + b],
                          *q2 = (const uint8_t *)TN[a + b][a], *p3 = (const uint8_t *)TN[a][0];
            int L = h - a - b;
            uint16x8_t acc0 = vdupq_n_u16(0), acc1 = vdupq_n_u16(0);
            for (int s = 0; s < L; s += 2) {   /* two rows per step */
                uint8x16_t x0 = vandq_u8(vandq_u8(vld1q_u8(p0 + 16 * s), vld1q_u8(p1 + 16 * s)),
                                         vandq_u8(vld1q_u8(q2 + 16 * s), vld1q_u8(p3 + 16 * s)));
                uint8x16_t x1 = vandq_u8(vandq_u8(vld1q_u8(p0 + 16 * s + 16), vld1q_u8(p1 + 16 * s + 16)),
                                         vandq_u8(vld1q_u8(q2 + 16 * s + 16), vld1q_u8(p3 + 16 * s + 16)));
                acc0 = vpadalq_u8(acc0, vcntq_u8(x0));
                acc1 = vpadalq_u8(acc1, vcntq_u8(x1));
            }
            uint16x8_t acc = vaddq_u16(acc0, acc1);    /* at most 2 x 70 x 16 per lane: no overflow */
            if (b == 0) n1 += vaddlvq_u16(acc);
            tot = vpadalq_u16(tot, acc);
        }
    )
    *a1 = n1;
    *a2 = vaddlvq_u32(tot);
}
#endif

#ifdef HAVE_AVX512
static void solve_avx512(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    int w, h = load_masks(p, n, &w);
    if (h < 0) { solve_ref(p, n, a1, a2); return; }
    int kw = build_tables(h, w), m = h < w ? h : w;
    unsigned long long n1 = 0;
    __m512i tot = _mm512_setzero_si512();
    EDGES(
        __m512i acc = _mm512_setzero_si512();
        if (a + b < kw) {                      /* wide rows: two per 64-byte load */
            const uint64_t *p0 = TW[0][b], *p1 = TW[b][a + b], *q2 = TW[a + b][a], *p3 = TW[a][0];
            for (int s = 0; s < h - a - b; s += 2) {
                __m512i x = _mm512_and_si512(_mm512_and_si512(_mm512_loadu_si512(p0 + 4 * s),
                                                              _mm512_loadu_si512(p1 + 4 * s)),
                                             _mm512_and_si512(_mm512_loadu_si512(q2 + 4 * s),
                                                              _mm512_loadu_si512(p3 + 4 * s)));
                acc = _mm512_add_epi64(acc, _mm512_popcnt_epi64(x));
            }
        } else {
            const uint64_t *p0 = TN[0][b], *p1 = TN[b][a + b], *q2 = TN[a + b][a], *p3 = TN[a][0];
            for (int s = 0; s < h - a - b; s += 4) {   /* four rows per 64-byte load */
                __m512i x = _mm512_and_si512(_mm512_and_si512(_mm512_loadu_si512(p0 + 2 * s),
                                                              _mm512_loadu_si512(p1 + 2 * s)),
                                             _mm512_and_si512(_mm512_loadu_si512(q2 + 2 * s),
                                                              _mm512_loadu_si512(p3 + 2 * s)));
                acc = _mm512_add_epi64(acc, _mm512_popcnt_epi64(x));
            }
        }
        if (b == 0) n1 += (unsigned long long)_mm512_reduce_add_epi64(acc);
        tot = _mm512_add_epi64(tot, acc);
    )
    *a1 = n1;
    *a2 = (unsigned long long)_mm512_reduce_add_epi64(tot);
}
#endif

/* ---- v3: the corner sweep ----

   Part 2 again, with far less work. Fix the first corner p0 = (r, c), a tree, and the row step a of
   the edge. The other three corners are p1 = (r+a, c+b), p2 = (r+a-b, c+a+b), p3 = (r-b, c+a), and
   as b runs over 0, 1, 2, ... each of them moves along a line of the map: p1 along row r+a, p3 up
   column c+a, p2 up the anti-diagonal r+c+2a. So the squares with first corner p0 and row step a
   are the set bits of three shifted lines ANDed: one popcount per unit (p0, a), 68,812 units for
   the input against 467,180 rows in v1 (03/Day03/Sweep.lean, `answer2_eq_sweep2`;
   03/Day03/SweepRoofline.lean, `sweep_work_input`). Bits at b >= 128 exist only when r >= 128 and
   c + a <= W - 129; those few are counted directly (sweep_high).

   (A first version, v2, kept shift tables for all three line families, 79,000 entries of 16
   bytes: building them cost more than the sweep saved. v3 below needs no shift tables.) */

static uint64_t CR[MAXD + 8][3];                    /* Crev[col]: bit j = tree(H-1-j, col) */

static inline int treeat(int r, int c) { return (int)((RW[r][c >> 6] >> (c & 63)) & 1); }

/* Squares with first corner (r, c) and row step a whose b is 128 or more. */
static unsigned long long sweep_high(int h, int w, int r, int c, int A)
{
    unsigned long long t = 0;
    (void)h;
    if (r < 128) return 0;
    for (int a = 1; a <= A && w - 1 - c - a >= 128; a++)
        for (int b = 128; b <= r && c + a + b < w; b++)
            t += treeat(r + a, c + b) & treeat(r + a - b, c + a + b) & treeat(r - b, c + a);
    return t;
}

/* The lines, shifted by loading at a byte offset.

   Index each anti-diagonal by j = floor((col - row + H - 1) / 2) instead of by row: along the
   anti-diagonal, p2 = (r+a-b, c+a+b) has col - row = c - r + 2b, so its index is j0 + b with
   j0 = floor((c - r + H - 1) / 2) the same for every a. Now all three shifts are fixed for a
   given first corner p0 = (r, c):
     p1: bit b of R[r+a] >> c,  p3: bit b of Crev[c+a] >> (H-1-r),  p2: bit b of AJ[r+c+2a] >> j0
   (03/Day03/Sweep.lean, `sweep_eq`). A shift by k is a load of 16 bytes at byte k / 8 from a copy
   of the line already shifted by k % 8: eight copies of every line (48-byte slots) replace the big
   shift tables. Lines are stored one after another, so along a the three loads move by a fixed
   stride (one slot for rows and columns, two for anti-diagonals). Part 1 uses the same trick with
   three more line families: the steps a with trees at (r+a, c), (r, c+a) and (r+a, c+a) are the
   set bits of C[c] >> (r+1), R[r] >> (c+1) and MD[c-r+H-1] >> (r+1) (column c, row r, and the
   diagonal through p0, each indexed by row or column). */

/* A slot holds one shifted copy of a line: 24 bytes written (192 bits), and a load reads 16 bytes at byte
   k >> 3 <= 23 (k < 192), so bytes 0 .. 39 are read and 40 bytes suffice (03/Day03/MemSafety.lean, `slot_ok`).
   v3 used 48; 40 cuts the lines' footprint by a sixth and the whole solve by about 6% on the M2. */
#ifndef SLOT
#define SLOT 40
#endif
#define NLINE (2 * MAXD + 8)
static uint8_t LR[8][NLINE][SLOT] __attribute__((aligned(64)));   /* rows R[i], bit = column */
static uint8_t LC[8][NLINE][SLOT] __attribute__((aligned(64)));   /* Crev[col], bit j = row H-1-j */
static uint8_t LA[8][NLINE][SLOT] __attribute__((aligned(64)));   /* AJ[d], bit j as above */
static uint8_t LK[8][NLINE][SLOT] __attribute__((aligned(64)));   /* columns C[col], bit = row */
static uint8_t LM[8][NLINE][SLOT] __attribute__((aligned(64)));   /* diagonals MD[c-r+H-1], bit = row */

static uint64_t CK[NLINE][3], AJ[NLINE][3], MD[NLINE][3];

static void put_line(uint8_t (*L)[NLINE][SLOT], int i, const uint64_t m[3])
{
    uint64_t m0 = m[0], m1 = m[1], m2 = m[2];
    for (int s = 0; s < 8; s++) {
        memcpy(L[s][i], &m0, 8); memcpy(L[s][i] + 8, &m1, 8); memcpy(L[s][i] + 16, &m2, 8);
        m0 = (m0 >> 1) | (m1 << 63); m1 = (m1 >> 1) | (m2 << 63); m2 >>= 1;
    }
}

static void build_lines_masks(int h, int w)
{
    int nd = h + w - 1;
    memset(CR, 0, sizeof CR[0] * (size_t)(w + 4));
    memset(CK, 0, sizeof CK[0] * (size_t)(w + 4));
    memset(AJ, 0, sizeof AJ[0] * (size_t)(nd + 8));
    memset(MD, 0, sizeof MD[0] * (size_t)(nd + 4));
    for (int r = 0; r < h; r++)
        for (int q = 0; q < 3; q++)
            for (uint64_t m = RW[r][q]; m; m &= m - 1) {
                int c = 64 * q + __builtin_ctzll(m), j = h - 1 - r, jj = (c - r + h - 1) >> 1;
                CR[c][j >> 6] |= 1ULL << (j & 63);
                CK[c][r >> 6] |= 1ULL << (r & 63);
                AJ[r + c][jj >> 6] |= 1ULL << (jj & 63);
                MD[c - r + h - 1][r >> 6] |= 1ULL << (r & 63);
            }
}

static void build_lines(int h, int w)
{
    int nd = h + w - 1;
    build_lines_masks(h, w);
    static const uint64_t Z[3] = {0, 0, 0};
    for (int i = 0; i < h + 4; i++) put_line(LR, i, i < h ? RW[i] : Z);
    for (int i = 0; i < w + 4; i++) { put_line(LC, i, CR[i]); put_line(LK, i, CK[i]); }
    for (int i = 0; i < nd + 8; i++) put_line(LA, i, AJ[i]);
    for (int i = 0; i < nd + 4; i++) put_line(LM, i, MD[i]);
}

static inline const uint8_t *at(uint8_t (*L)[NLINE][SLOT], int line, int k)
{
    /* from the start of the whole array: the loads walk across slots */
    return (const uint8_t *)L + ((size_t)(k & 7) * NLINE + (size_t)line) * SLOT + (size_t)(k >> 3);
}

/* Part 1 at p0: steps a = 1 .. A with trees at (r+a, c), (r, c+a), (r+a, c+a); bit a-1. */
static inline uint64_t p1_bits(int h, int r, int c, int half)
{
    uint64_t x, y, z;
    memcpy(&x, at(LK, c, r + 1) + 8 * half, 8);
    memcpy(&y, at(LR, r, c + 1) + 8 * half, 8);
    memcpy(&z, at(LM, c - r + h - 1, r + 1) + 8 * half, 8);
    return x & y & z;
}

#ifndef SWEEP_MASKS     /* hooks for the bounded model check (CBMC), which replaces the parser by symbolic rows */
#define SWEEP_MASKS load_masks
#endif
#ifndef SWEEP_BUILD     /* and, when it checks the sweep's reads, the line building by symbolic tree positions */
#define SWEEP_BUILD build_lines
#endif
#define SWEEP3(...)                                                                     \
    int w, h = SWEEP_MASKS(p, n, &w);                                                   \
    if (h < 0) { solve_ref(p, n, a1, a2); return; }                                     \
    SWEEP_BUILD(h, w);                                                                  \
    unsigned long long n1 = 0, n2 = 0;                                                  \
    for (int c = 0; c < w; c++)                 /* column by column: reuses row lines */ \
        for (int q = 0; q < 3; q++)                                                     \
            for (uint64_t m = CK[c][q]; m; m &= m - 1) {                                \
                int r = 64 * q + __builtin_ctzll(m);                                    \
                int A = h - 1 - r < w - 1 - c ? h - 1 - r : w - 1 - c;                  \
                if (A <= 0) continue;                                                   \
                n1 += (unsigned long long)__builtin_popcountll(p1_bits(h, r, c, 0))     \
                    + (unsigned long long)__builtin_popcountll(p1_bits(h, r, c, 1));    \
                if (A > 128)                                                            \
                    for (int a = 129; a <= A; a++)                                      \
                        n1 += treeat(r + a, c) & treeat(r, c + a) & treeat(r + a, c + a); \
                int j0 = (c - r + h - 1) >> 1;                                          \
                const uint8_t *pR = at(LR, r + 1, c), *pC = at(LC, c + 1, h - 1 - r),   \
                              *pA = at(LA, r + c + 2, j0);                              \
                __VA_ARGS__                                                             \
                n2 += sweep_high(h, w, r, c, A);                                        \
            }                                                                           \
    *a1 = n1;                                                                           \
    *a2 = n2;

static void solve_sweep3(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    SWEEP3(
        for (int a = 0; a < A; a++) {
            uint64_t x[2], y[2], z[2];
            memcpy(x, pR + SLOT * a, 16); memcpy(y, pC + SLOT * a, 16); memcpy(z, pA + 2 * SLOT * a, 16);
            n2 += (unsigned long long)__builtin_popcountll(x[0] & y[0] & z[0])
                + (unsigned long long)__builtin_popcountll(x[1] & y[1] & z[1]);
        }
    )
}

#if defined(__aarch64__) || defined(DAY03_NEON_SHIM)
static void solve_sweep3_neon(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    uint32x4_t tot = vdupq_n_u32(0);
    SWEEP3(
        {
            uint16x8_t acc = vdupq_n_u16(0);
            for (int a = 0; a < A; a += 2) {   /* two units per step; past A the lines are zero */
                uint8x16_t x = vandq_u8(vandq_u8(vld1q_u8(pR + SLOT * a), vld1q_u8(pC + SLOT * a)),
                                        vld1q_u8(pA + 2 * SLOT * a));
                uint8x16_t y = vandq_u8(vandq_u8(vld1q_u8(pR + SLOT * a + SLOT), vld1q_u8(pC + SLOT * a + SLOT)),
                                        vld1q_u8(pA + 2 * SLOT * a + 2 * SLOT));
                acc = vpadalq_u8(acc, vaddq_u8(vcntq_u8(x), vcntq_u8(y)));
            }
            tot = vpadalq_u16(tot, acc);       /* at most 71 x 32 per lane */
        }
    )
    *a2 += vaddlvq_u32(tot);
}

/* v4: four units per step into two accumulators (the issue floor of v3's loop is 17 instructions per two units,
   above its load and SIMD floors), then at most one step of two units and one of one: exactly the A units of
   each tree, none past it (v3 also reads unit A when A is odd, a zero contribution). Per unit 2 AND, CNT and
   one combining op: 4 SIMD ops, the least any program in the model of 03/Day03/Optimal.lean can issue.
   Reads units 0 .. A-1 (MemSafety.lean, `v4_reads`). */
#define UNIT_NEON(a) vandq_u8(vandq_u8(vld1q_u8(pR + SLOT * (a)), vld1q_u8(pC + SLOT * (a))), vld1q_u8(pA + 2 * SLOT * (a)))
static void solve_sweep4_neon(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    uint32x4_t tot = vdupq_n_u32(0);
    SWEEP3(
        {
            uint16x8_t acc0 = vdupq_n_u16(0), acc1 = vdupq_n_u16(0);
            int a = 0;
            for (; a + 4 <= A; a += 4) {
                acc0 = vpadalq_u8(acc0, vaddq_u8(vcntq_u8(UNIT_NEON(a)), vcntq_u8(UNIT_NEON(a + 1))));
                acc1 = vpadalq_u8(acc1, vaddq_u8(vcntq_u8(UNIT_NEON(a + 2)), vcntq_u8(UNIT_NEON(a + 3))));
            }
            if (a + 2 <= A) {
                acc0 = vpadalq_u8(acc0, vaddq_u8(vcntq_u8(UNIT_NEON(a)), vcntq_u8(UNIT_NEON(a + 1))));
                a += 2;
            }
            if (a < A) acc1 = vpadalq_u8(acc1, vcntq_u8(UNIT_NEON(a)));
            tot = vpadalq_u16(tot, vaddq_u16(acc0, acc1));    /* each lane at most 96 x 32 */
        }
    )
    *a2 += vaddlvq_u32(tot);
}
#endif

#ifdef HAVE_AVX512
static void solve_sweep3_x86(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    __m128i tot = _mm_setzero_si128();
    SWEEP3(
        for (int a = 0; a < A; a += 2) {       /* one unit per 128-bit vector, two per step */
            __m128i x = _mm_ternarylogic_epi64(_mm_loadu_si128((const __m128i *)(pR + SLOT * a)),
                                               _mm_loadu_si128((const __m128i *)(pC + SLOT * a)),
                                               _mm_loadu_si128((const __m128i *)(pA + 2 * SLOT * a)), 0x80);
            __m128i y = _mm_ternarylogic_epi64(_mm_loadu_si128((const __m128i *)(pR + SLOT * a + SLOT)),
                                               _mm_loadu_si128((const __m128i *)(pC + SLOT * a + SLOT)),
                                               _mm_loadu_si128((const __m128i *)(pA + 2 * SLOT * a + 2 * SLOT)), 0x80);
            tot = _mm_add_epi64(tot, _mm_add_epi64(_mm_popcnt_epi64(x), _mm_popcnt_epi64(y)));
        }
    )
    *a2 += (unsigned long long)(_mm_cvtsi128_si64(tot) + _mm_extract_epi64(tot, 1));
}

/* v4 on x86: four units per step into two accumulators, then two, then one: exactly A units per tree. */
#define UNIT_X86(a) _mm_popcnt_epi64(_mm_ternarylogic_epi64(_mm_loadu_si128((const __m128i *)(pR + SLOT * (a))), \
                        _mm_loadu_si128((const __m128i *)(pC + SLOT * (a))), _mm_loadu_si128((const __m128i *)(pA + 2 * SLOT * (a))), 0x80))
static void solve_sweep4_x86(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    __m128i t0 = _mm_setzero_si128(), t1 = _mm_setzero_si128();
    SWEEP3(
        {
            int a = 0;
            for (; a + 4 <= A; a += 4) {
                t0 = _mm_add_epi64(t0, _mm_add_epi64(UNIT_X86(a), UNIT_X86(a + 1)));
                t1 = _mm_add_epi64(t1, _mm_add_epi64(UNIT_X86(a + 2), UNIT_X86(a + 3)));
            }
            if (a + 2 <= A) { t0 = _mm_add_epi64(t0, _mm_add_epi64(UNIT_X86(a), UNIT_X86(a + 1))); a += 2; }
            if (a < A) t1 = _mm_add_epi64(t1, UNIT_X86(a));
        }
    )
    __m128i tot = _mm_add_epi64(t0, t1);
    *a2 += (unsigned long long)(_mm_cvtsi128_si64(tot) + _mm_extract_epi64(tot, 1));
}
#endif


/* ---- v6: the rows read with the width known ----

   load_masks looks for every newline (memchr) and builds a row 8 characters at a time. All rows have the
   same width, so after the first newline every row starts at r (W + 1) and only its last byte needs checking.
   A row is then read 64 characters per compare on x86 (AVX-512BW: one mask register is 64 bits of the row)
   and 16 per compare on NEON (bit weights and two across-vector adds give 16 bits). Any byte other than '#'
   and '.', a carriage return, a blank line or a short row sends the map to load_masks, which decides. The
   text may be read up to 63 bytes past its end (bench.h guarantees 64 readable bytes there). */
#if defined(__x86_64__) && defined(__AVX512BW__)
static inline int row_bits(const uint8_t *q, int w, uint64_t m[3])
{
    const __m512i H = _mm512_set1_epi8('#'), D = _mm512_set1_epi8('.');
    int ok = 1;
    for (int k = 0; k < 3; k++) {
        int left = w - 64 * k;
        if (left <= 0) { m[k] = 0; continue; }
        __mmask64 lane = left >= 64 ? ~0ULL : (1ULL << left) - 1;
        __m512i v = _mm512_maskz_loadu_epi8(lane, q + 64 * k);
        __mmask64 t = _mm512_mask_cmpeq_epi8_mask(lane, v, H), d = _mm512_mask_cmpeq_epi8_mask(lane, v, D);
        ok &= (t | d) == lane;
        m[k] = t;
    }
    return ok;
}
#elif defined(__aarch64__)
static inline int row_bits(const uint8_t *q, int w, uint64_t m[3])
{
    static const uint8_t WT[16] = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};
    const uint8x16_t wt = vld1q_u8(WT), H = vdupq_n_u8('#'), D = vdupq_n_u8('.');
    uint8x16_t bad = vdupq_n_u8(0);
    m[0] = m[1] = m[2] = 0;
    int c = 0;
    for (; c + 16 <= w; c += 16) {
        uint8x16_t v = vld1q_u8(q + c), t = vceqq_u8(v, H);
        bad = vorrq_u8(bad, vmvnq_u8(vorrq_u8(t, vceqq_u8(v, D))));
        uint8x16_t b = vandq_u8(t, wt);
        uint64_t bits = (uint64_t)vaddv_u8(vget_low_u8(b)) | ((uint64_t)vaddv_u8(vget_high_u8(b)) << 8);
        m[c >> 6] |= bits << (c & 63);
    }
    int ok = vmaxvq_u8(bad) == 0;
    for (; c < w; c++) {
        uint8_t ch = q[c];
        ok &= ch == '#' || ch == '.';
        m[c >> 6] |= (uint64_t)(ch == '#') << (c & 63);
    }
    return ok;
}
#endif

static int load_masks6(const uint8_t *p, size_t n, int *wp)
{
#if (defined(__x86_64__) && defined(__AVX512BW__)) || defined(__aarch64__)
    const uint8_t *nl = memchr(p, '\n', n < MAXD + 1 ? n : MAXD + 1);
    if (!nl) return load_masks(p, n, wp);
    size_t w = (size_t)(nl - p), stride = w + 1;
    if (w == 0 || w > MAXD || p[w - 1] == '\r') return load_masks(p, n, wp);
    size_t h = n / stride;
    if (n % stride == w) h++;                      /* no newline after the last row */
    else if (n % stride != 0) return load_masks(p, n, wp);
    if (h > MAXD) return load_masks(p, n, wp);
    int ok = 1;
    for (size_t r = 0; r < h; r++) {
        const uint8_t *q = p + r * stride;
        if (r + 1 < h || n % stride == 0) ok &= q[w] == '\n';
        ok &= row_bits(q, (int)w, RW[r]);
    }
    if (!ok) return load_masks(p, n, wp);
    *wp = (int)w;
    return (int)h;
#else
    return load_masks(p, n, wp);
#endif
}


/* ---- v7: the row reader without a scalar tail ----

   A row of W >= 16 characters is read as whole 16-character blocks and one more block ending at its last
   character, overlapping the one before: ORing the same bits twice changes nothing, and the overlap is
   checked for stray characters like the rest. On the input (W = 141) that replaces 13 characters a row
   done one at a time (1,833 per call, half of v6's reading) by one NEON block. On x86 v6's masked 64-byte
   compares already have no tail, so v7 reads the same way there. */
#if defined(__aarch64__)
static inline int row_bits7(const uint8_t *q, int w, uint64_t m[3])
{
    if (w < 16) return row_bits(q, w, m);
    static const uint8_t WT[16] = {1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128};
    const uint8x16_t wt = vld1q_u8(WT), H = vdupq_n_u8('#'), D = vdupq_n_u8('.');
    uint8x16_t bad = vdupq_n_u8(0);
    m[0] = m[1] = m[2] = 0;
    for (int c = 0;; c += 16) {
        if (c + 16 > w) c = w - 16;
        uint8x16_t v = vld1q_u8(q + c), t = vceqq_u8(v, H);
        bad = vorrq_u8(bad, vmvnq_u8(vorrq_u8(t, vceqq_u8(v, D))));
        uint8x16_t b = vandq_u8(t, wt);
        uint64_t bits = (uint64_t)vaddv_u8(vget_low_u8(b)) | ((uint64_t)vaddv_u8(vget_high_u8(b)) << 8);
        m[c >> 6] |= bits << (c & 63);
        if ((c & 63) > 48) m[(c >> 6) + 1] |= bits >> (64 - (c & 63));
        if (c + 16 >= w) break;
    }
    return vmaxvq_u8(bad) == 0;
}
#else
#define row_bits7 row_bits
#endif

static int load_masks7(const uint8_t *p, size_t n, int *wp)
{
#if (defined(__x86_64__) && defined(__AVX512BW__)) || defined(__aarch64__)
    const uint8_t *nl = memchr(p, '\n', n < MAXD + 1 ? n : MAXD + 1);
    if (!nl) return load_masks(p, n, wp);
    size_t w = (size_t)(nl - p), stride = w + 1;
    if (w == 0 || w > MAXD || p[w - 1] == '\r') return load_masks(p, n, wp);
    size_t h = n / stride;
    if (n % stride == w) h++;
    else if (n % stride != 0) return load_masks(p, n, wp);
    if (h > MAXD) return load_masks(p, n, wp);
    int ok = 1;
    for (size_t r = 0; r < h; r++) {
        const uint8_t *q = p + r * stride;
        if (r + 1 < h || n % stride == 0) ok &= q[w] == '\n';
        ok &= row_bits7(q, (int)w, RW[r]);
    }
    if (!ok) return load_masks(p, n, wp);
    *wp = (int)w;
    return (int)h;
#else
    return load_masks(p, n, wp);
#endif
}

/* ---- v5: each part on its own ----

   The bench times the two parts separately, and v4 computes both every time. Part 1 needs none of the
   shifted lines: at a tree (r, c) its squares' steps a are the set bits of C[c] >> (r+1), R[r] >> (c+1) and
   MD[c-r+H-1] >> (r+1) (column, row and diagonal through the tree; bit a-1), so part 1 is three 192-bit
   shifts and ANDs and a popcount per tree, about 1,500 of them, with no tables at all (p1_v5). Part 2
   (p2_v5) is v4's sweep without part 1's three loads per tree, and without building part 1's two line
   families (columns and diagonals, 8 shifted copies each): three families instead of five. */

/* Part 1's masks as bytes, 40 per line (24 used, the rest zero): a shift by k is an 8-byte load at byte k / 8
   and a shift by k % 8, which leaves 57 good bits; a tree's A steps take ceil(A / 56) such chunks. Bits past a
   line's end are zero, so nothing past step A survives the AND. The largest byte read is 191 / 8 + 7 = 30. */
static uint8_t KB[MAXD][40], DB[2 * MAXD][40], RB[MAXD][40];

static inline uint64_t ld8(const uint8_t *q) { uint64_t x; memcpy(&x, q, 8); return x; }

static void p1_v5(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    int w, h = load_masks(p, n, &w);
    if (h < 0) { solve_ref(p, n, a1, a2); *a2 = 0; return; }
    if (h == 0 || w == 0) { *a1 = *a2 = 0; return; }
    int nd = h + w - 1;
    memset(KB, 0, sizeof KB[0] * (size_t)w);
    memset(DB, 0, sizeof DB[0] * (size_t)nd);
    for (int r = 0; r < h; r++) {
        memcpy(RB[r], RW[r], 24);
        memset(RB[r] + 24, 0, 16);
        for (int q = 0; q < 3; q++)
            for (uint64_t m = RW[r][q]; m; m &= m - 1) {
                int c = 64 * q + __builtin_ctzll(m);
                KB[c][r >> 3] |= (uint8_t)(1u << (r & 7));
                DB[c - r + h - 1][r >> 3] |= (uint8_t)(1u << (r & 7));
            }
    }
    const uint64_t M56 = (1ULL << 56) - 1;
    unsigned long long n1 = 0;
    for (int r = 0; r < h; r++)
        for (int q = 0; q < 3; q++)
            for (uint64_t m = RW[r][q]; m; m &= m - 1) {
                int c = 64 * q + __builtin_ctzll(m);
                int A = h - 1 - r < w - 1 - c ? h - 1 - r : w - 1 - c;
                const uint8_t *col = KB[c], *dia = DB[c - r + h - 1], *row = RB[r];
                for (int off = 0; off < A; off += 56) {
                    int kc = r + 1 + off, kr = c + 1 + off;
                    uint64_t x = (ld8(col + (kc >> 3)) >> (kc & 7)) & (ld8(dia + (kc >> 3)) >> (kc & 7))
                               & (ld8(row + (kr >> 3)) >> (kr & 7));
                    n1 += (unsigned long long)__builtin_popcountll(x & M56);
                }
            }
    *a1 = n1;
    *a2 = 0;
}

static void p1_v6(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    int w, h = load_masks6(p, n, &w);
    if (h < 0) { solve_ref(p, n, a1, a2); *a2 = 0; return; }
    if (h == 0 || w == 0) { *a1 = *a2 = 0; return; }
    int nd = h + w - 1;
    memset(KB, 0, sizeof KB[0] * (size_t)w);
    memset(DB, 0, sizeof DB[0] * (size_t)nd);
    for (int r = 0; r < h; r++) {
        memcpy(RB[r], RW[r], 24);
        memset(RB[r] + 24, 0, 16);
        for (int q = 0; q < 3; q++)
            for (uint64_t m = RW[r][q]; m; m &= m - 1) {
                int c = 64 * q + __builtin_ctzll(m);
                KB[c][r >> 3] |= (uint8_t)(1u << (r & 7));
                DB[c - r + h - 1][r >> 3] |= (uint8_t)(1u << (r & 7));
            }
    }
    const uint64_t M56 = (1ULL << 56) - 1;
    unsigned long long n1 = 0;
    for (int r = 0; r < h; r++)
        for (int q = 0; q < 3; q++)
            for (uint64_t m = RW[r][q]; m; m &= m - 1) {
                int c = 64 * q + __builtin_ctzll(m);
                int A = h - 1 - r < w - 1 - c ? h - 1 - r : w - 1 - c;
                const uint8_t *col = KB[c], *dia = DB[c - r + h - 1], *row = RB[r];
                for (int off = 0; off < A; off += 56) {
                    int kc = r + 1 + off, kr = c + 1 + off;
                    uint64_t x = (ld8(col + (kc >> 3)) >> (kc & 7)) & (ld8(dia + (kc >> 3)) >> (kc & 7))
                               & (ld8(row + (kr >> 3)) >> (kr & 7));
                    n1 += (unsigned long long)__builtin_popcountll(x & M56);
                }
            }
    *a1 = n1;
    *a2 = 0;
}

static void p1_v7(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    int w, h = load_masks7(p, n, &w);
    if (h < 0) { solve_ref(p, n, a1, a2); *a2 = 0; return; }
    if (h == 0 || w == 0) { *a1 = *a2 = 0; return; }
    int nd = h + w - 1;
    memset(KB, 0, sizeof KB[0] * (size_t)w);
    memset(DB, 0, sizeof DB[0] * (size_t)nd);
    for (int r = 0; r < h; r++) {
        memcpy(RB[r], RW[r], 24);
        memset(RB[r] + 24, 0, 16);
        for (int q = 0; q < 3; q++)
            for (uint64_t m = RW[r][q]; m; m &= m - 1) {
                int c = 64 * q + __builtin_ctzll(m);
                KB[c][r >> 3] |= (uint8_t)(1u << (r & 7));
                DB[c - r + h - 1][r >> 3] |= (uint8_t)(1u << (r & 7));
            }
    }
    const uint64_t M56 = (1ULL << 56) - 1;
    unsigned long long n1 = 0;
    for (int r = 0; r < h; r++)
        for (int q = 0; q < 3; q++)
            for (uint64_t m = RW[r][q]; m; m &= m - 1) {
                int c = 64 * q + __builtin_ctzll(m);
                int A = h - 1 - r < w - 1 - c ? h - 1 - r : w - 1 - c;
                const uint8_t *col = KB[c], *dia = DB[c - r + h - 1], *row = RB[r];
                for (int off = 0; off < A; off += 56) {
                    int kc = r + 1 + off, kr = c + 1 + off;
                    uint64_t x = (ld8(col + (kc >> 3)) >> (kc & 7)) & (ld8(dia + (kc >> 3)) >> (kc & 7))
                               & (ld8(row + (kr >> 3)) >> (kr & 7));
                    n1 += (unsigned long long)__builtin_popcountll(x & M56);
                }
            }
    *a1 = n1;
    *a2 = 0;
}

static void build_lines5(int h, int w)
{
    int nd = h + w - 1;
    memset(CR, 0, sizeof CR[0] * (size_t)(w + 4));
    memset(CK, 0, sizeof CK[0] * (size_t)(w + 4));
    memset(AJ, 0, sizeof AJ[0] * (size_t)(nd + 8));
    for (int r = 0; r < h; r++)
        for (int q = 0; q < 3; q++)
            for (uint64_t m = RW[r][q]; m; m &= m - 1) {
                int c = 64 * q + __builtin_ctzll(m), j = h - 1 - r, jj = (c - r + h - 1) >> 1;
                CR[c][j >> 6] |= 1ULL << (j & 63);
                CK[c][r >> 6] |= 1ULL << (r & 63);
                AJ[r + c][jj >> 6] |= 1ULL << (jj & 63);
            }
    static const uint64_t Z[3] = {0, 0, 0};
    for (int i = 0; i < h + 4; i++) put_line(LR, i, i < h ? RW[i] : Z);
    for (int i = 0; i < w + 4; i++) put_line(LC, i, CR[i]);
    for (int i = 0; i < nd + 8; i++) put_line(LA, i, AJ[i]);
}

/* The sweep for part 2 alone: the same trees, loads and bounds as v4 (MemSafety.lean's reads), no part 1. */
#define SWEEP5(...) SWEEP5L(load_masks, __VA_ARGS__)
#define SWEEP5L(LOAD, ...)                                                              \
    int w, h = LOAD(p, n, &w);                                                          \
    if (h < 0) { solve_ref(p, n, a1, a2); *a1 = 0; return; }                            \
    build_lines5(h, w);                                                                 \
    unsigned long long n2 = 0;                                                          \
    for (int c = 0; c < w; c++)                                                         \
        for (int q = 0; q < 3; q++)                                                     \
            for (uint64_t m = CK[c][q]; m; m &= m - 1) {                                \
                int r = 64 * q + __builtin_ctzll(m);                                    \
                int A = h - 1 - r < w - 1 - c ? h - 1 - r : w - 1 - c;                  \
                if (A <= 0) continue;                                                   \
                int j0 = (c - r + h - 1) >> 1;                                          \
                const uint8_t *pR = at(LR, r + 1, c), *pC = at(LC, c + 1, h - 1 - r),   \
                              *pA = at(LA, r + c + 2, j0);                              \
                __VA_ARGS__                                                             \
                n2 += sweep_high(h, w, r, c, A);                                        \
            }                                                                           \
    *a1 = 0;                                                                            \
    *a2 = n2;

static void p2_v5_c(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    SWEEP5(
        for (int a = 0; a < A; a++) {
            uint64_t x[2], y[2], z[2];
            memcpy(x, pR + SLOT * a, 16); memcpy(y, pC + SLOT * a, 16); memcpy(z, pA + 2 * SLOT * a, 16);
            n2 += (unsigned long long)__builtin_popcountll(x[0] & y[0] & z[0])
                + (unsigned long long)__builtin_popcountll(x[1] & y[1] & z[1]);
        }
    )
}

#if defined(__aarch64__)
static void p2_v5(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    uint32x4_t tot = vdupq_n_u32(0);
    SWEEP5(
        {
            uint16x8_t acc0 = vdupq_n_u16(0), acc1 = vdupq_n_u16(0);
            int a = 0;
            for (; a + 4 <= A; a += 4) {
                acc0 = vpadalq_u8(acc0, vaddq_u8(vcntq_u8(UNIT_NEON(a)), vcntq_u8(UNIT_NEON(a + 1))));
                acc1 = vpadalq_u8(acc1, vaddq_u8(vcntq_u8(UNIT_NEON(a + 2)), vcntq_u8(UNIT_NEON(a + 3))));
            }
            if (a + 2 <= A) {
                acc0 = vpadalq_u8(acc0, vaddq_u8(vcntq_u8(UNIT_NEON(a)), vcntq_u8(UNIT_NEON(a + 1))));
                a += 2;
            }
            if (a < A) acc1 = vpadalq_u8(acc1, vcntq_u8(UNIT_NEON(a)));
            tot = vpadalq_u16(tot, vaddq_u16(acc0, acc1));
        }
    )
    *a2 += vaddlvq_u32(tot);
}
#elif defined(HAVE_AVX512)
static void p2_v5(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    __m128i t0 = _mm_setzero_si128(), t1 = _mm_setzero_si128();
    SWEEP5(
        {
            int a = 0;
            for (; a + 4 <= A; a += 4) {
                t0 = _mm_add_epi64(t0, _mm_add_epi64(UNIT_X86(a), UNIT_X86(a + 1)));
                t1 = _mm_add_epi64(t1, _mm_add_epi64(UNIT_X86(a + 2), UNIT_X86(a + 3)));
            }
            if (a + 2 <= A) { t0 = _mm_add_epi64(t0, _mm_add_epi64(UNIT_X86(a), UNIT_X86(a + 1))); a += 2; }
            if (a < A) t1 = _mm_add_epi64(t1, UNIT_X86(a));
        }
    )
    __m128i tot = _mm_add_epi64(t0, t1);
    *a2 += (unsigned long long)(_mm_cvtsi128_si64(tot) + _mm_extract_epi64(tot, 1));
}
#else
#define p2_v5 p2_v5_c
#endif

#if defined(__aarch64__)
static void p2_v6(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    uint32x4_t tot = vdupq_n_u32(0);
    SWEEP5L(load_masks6, 
        {
            uint16x8_t acc0 = vdupq_n_u16(0), acc1 = vdupq_n_u16(0);
            int a = 0;
            for (; a + 4 <= A; a += 4) {
                acc0 = vpadalq_u8(acc0, vaddq_u8(vcntq_u8(UNIT_NEON(a)), vcntq_u8(UNIT_NEON(a + 1))));
                acc1 = vpadalq_u8(acc1, vaddq_u8(vcntq_u8(UNIT_NEON(a + 2)), vcntq_u8(UNIT_NEON(a + 3))));
            }
            if (a + 2 <= A) {
                acc0 = vpadalq_u8(acc0, vaddq_u8(vcntq_u8(UNIT_NEON(a)), vcntq_u8(UNIT_NEON(a + 1))));
                a += 2;
            }
            if (a < A) acc1 = vpadalq_u8(acc1, vcntq_u8(UNIT_NEON(a)));
            tot = vpadalq_u16(tot, vaddq_u16(acc0, acc1));
        }
    )
    *a2 += vaddlvq_u32(tot);
}
#elif defined(HAVE_AVX512)
static void p2_v6(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    __m128i t0 = _mm_setzero_si128(), t1 = _mm_setzero_si128();
    SWEEP5L(load_masks6, 
        {
            int a = 0;
            for (; a + 4 <= A; a += 4) {
                t0 = _mm_add_epi64(t0, _mm_add_epi64(UNIT_X86(a), UNIT_X86(a + 1)));
                t1 = _mm_add_epi64(t1, _mm_add_epi64(UNIT_X86(a + 2), UNIT_X86(a + 3)));
            }
            if (a + 2 <= A) { t0 = _mm_add_epi64(t0, _mm_add_epi64(UNIT_X86(a), UNIT_X86(a + 1))); a += 2; }
            if (a < A) t1 = _mm_add_epi64(t1, UNIT_X86(a));
        }
    )
    __m128i tot = _mm_add_epi64(t0, t1);
    *a2 += (unsigned long long)(_mm_cvtsi128_si64(tot) + _mm_extract_epi64(tot, 1));
}
#else
#define p2_v6 p2_v5_c
#endif

#if defined(__aarch64__)
static void p2_v7(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    uint32x4_t tot = vdupq_n_u32(0);
    SWEEP5L(load_masks7, 
        {
            uint16x8_t acc0 = vdupq_n_u16(0), acc1 = vdupq_n_u16(0);
            int a = 0;
            for (; a + 4 <= A; a += 4) {
                acc0 = vpadalq_u8(acc0, vaddq_u8(vcntq_u8(UNIT_NEON(a)), vcntq_u8(UNIT_NEON(a + 1))));
                acc1 = vpadalq_u8(acc1, vaddq_u8(vcntq_u8(UNIT_NEON(a + 2)), vcntq_u8(UNIT_NEON(a + 3))));
            }
            if (a + 2 <= A) {
                acc0 = vpadalq_u8(acc0, vaddq_u8(vcntq_u8(UNIT_NEON(a)), vcntq_u8(UNIT_NEON(a + 1))));
                a += 2;
            }
            if (a < A) acc1 = vpadalq_u8(acc1, vcntq_u8(UNIT_NEON(a)));
            tot = vpadalq_u16(tot, vaddq_u16(acc0, acc1));
        }
    )
    *a2 += vaddlvq_u32(tot);
}
#elif defined(HAVE_AVX512)
static void p2_v7(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    __m128i t0 = _mm_setzero_si128(), t1 = _mm_setzero_si128();
    SWEEP5L(load_masks7, 
        {
            int a = 0;
            for (; a + 4 <= A; a += 4) {
                t0 = _mm_add_epi64(t0, _mm_add_epi64(UNIT_X86(a), UNIT_X86(a + 1)));
                t1 = _mm_add_epi64(t1, _mm_add_epi64(UNIT_X86(a + 2), UNIT_X86(a + 3)));
            }
            if (a + 2 <= A) { t0 = _mm_add_epi64(t0, _mm_add_epi64(UNIT_X86(a), UNIT_X86(a + 1))); a += 2; }
            if (a < A) t1 = _mm_add_epi64(t1, UNIT_X86(a));
        }
    )
    __m128i tot = _mm_add_epi64(t0, t1);
    *a2 += (unsigned long long)(_mm_cvtsi128_si64(tot) + _mm_extract_epi64(tot, 1));
}
#else
#define p2_v7 p2_v5_c
#endif

/* both answers from the two v5 kernels (for the tests) */
static void solve_v7(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    unsigned long long x, y;
    p1_v7(p, n, a1, &x);
    p2_v7(p, n, &y, a2);
}
static void solve_v6(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    unsigned long long x, y;
    p1_v6(p, n, a1, &x);
    p2_v6(p, n, &y, a2);
}
static void solve_v5(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    unsigned long long x, y;
    p1_v5(p, n, a1, &x);
    p2_v5(p, n, &y, a2);
}
static void solve_v5_c(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    unsigned long long x, y;
    p1_v5(p, n, a1, &x);
    p2_v5_c(p, n, &y, a2);
}

/* ---- tests ---- */

static int check(const char *name, solver f, const uint8_t *p, size_t n)
{
    unsigned long long r1, r2, x1, x2;
    solve_ref(p, n, &r1, &r2);
    f(p, n, &x1, &x2);
    if (r1 != x1 || r2 != x2) {
        printf("%s: got %llu %llu, expected %llu %llu on a map of %zu bytes\n", name, x1, x2, r1, r2, n);
        return 0;
    }
    return 1;
}

static uint64_t rng = 0x9e3779b97f4a7c15ULL;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static int test_random(const char *name, solver f)
{
    static uint8_t buf[200 * 201];
    int ok = 1;
    for (int t = 0; t < 400 && ok; t++) {
        int h = 1 + (int)(next() % (t < 300 ? 40 : 192)), w = 1 + (int)(next() % (t < 300 ? 40 : 192));
        int dens = 1 + (int)(next() % 100);
        size_t n = 0;
        for (int r = 0; r < h; r++) {
            for (int c = 0; c < w; c++) buf[n++] = (int)(next() % 100) < dens ? '#' : '.';
            buf[n++] = '\n';
        }
        ok = check(name, f, buf, n);
    }
    return ok;
}

/* ---- timing ---- */

static double now_ns(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static volatile unsigned long long sink;
static const uint8_t *g_p;
static size_t g_n;

static void counters(uint64_t *ins, uint64_t *cyc)
{
#ifdef __APPLE__
    struct rusage_info_v4 ri;
    proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ri);
    *ins = ri.ri_instructions;
    *cyc = ri.ri_cycles;
#else
    *ins = 0;
    *cyc = 0;
#endif
}
static double g_ins, g_cyc;

static double time_solver(solver f)
{
    unsigned long long a, b;
    long iters = 1;
    for (;;) {
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) { f(g_p, g_n, &a, &b); sink += a + b; }
        if (now_ns() - t0 > 5e7 || iters > (1L << 30)) break;
        iters *= 2;
    }
    double best = 1e300;
    g_ins = g_cyc = 1e300;
    for (int k = 0; k < 9; k++) {
        uint64_t i0, c0, i1, c1;
        counters(&i0, &c0);
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) {
            f(g_p, g_n, &a, &b);
            sink += a + b;
            __asm__ volatile("" ::: "memory");
        }
        double t = (now_ns() - t0) / (double)iters;
        counters(&i1, &c1);
        if (t < best) best = t;
        if ((double)(c1 - c0) / iters < g_cyc) g_cyc = (double)(c1 - c0) / iters;
        if ((double)(i1 - i0) / iters < g_ins) g_ins = (double)(i1 - i0) / iters;
    }
    return best;
}

/* Clock: 64 dependent adds per iteration take 64 cycles. */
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

/* v3's masks and lines alone. */
static void lines_only(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    int w, h = load_masks(p, n, &w);
    build_lines(h, w);
    *a1 = (unsigned long long)h;
    *a2 = LA[3][5][7];
}

/* Time the table building alone (part of every table version). */
static void tables_only(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    int w, h = load_masks(p, n, &w);
    *a1 = (unsigned long long)build_tables(h, w);
    *a2 = TN[w / 2][h / 2][0];
}

#ifndef BENCH_NO_MAIN   /* bench/ includes this file for its solvers */
int main(int argc, char **argv)
{
    const char *path = argc > 1 ? argv[1] : "03/input.txt";
#ifdef D03_ONLY_BUILD
    /* santa tune: time one version's part 1 and part 2 kernels after checking both answers */
    {
        FILE *g = fopen(path, "rb");
        if (!g) { perror(path); return 1; }
        static uint8_t d[1 << 16] __attribute__((aligned(64)));
        size_t nn = fread(d, 1, sizeof d - 1024, g);
        fclose(g);
        solver f1, f2;
        const char *v = D03_ONLY_BUILD;
#if defined(__aarch64__)
        solver v4 = solve_sweep4_neon;
#elif defined(HAVE_AVX512)
        solver v4 = solve_sweep4_x86;
#else
        solver v4 = solve_sweep3;
#endif
        if (!strcmp(v, "v4")) { f1 = v4; f2 = v4; }
        else if (!strcmp(v, "v5")) { f1 = p1_v5; f2 = p2_v5; }
        else if (!strcmp(v, "v7")) { f1 = p1_v7; f2 = p2_v7; }
        else { f1 = p1_v6; f2 = p2_v6; }
        unsigned long long r1, r2, x1, x2, y1, y2;
        solve_ref(d, nn, &r1, &r2);
        f1(d, nn, &x1, &y1);
        f2(d, nn, &y1, &x2);
        if (x1 != r1 || x2 != r2) { printf("MISMATCH %s\n", v); return 1; }
        printf("answers agree\n");
        g_p = d; g_n = nn;
        printf("part 1 us  %.3f\n", time_solver(f1) / 1000);
        printf("part 2 us  %.3f\n", time_solver(f2) / 1000);
        return 0;
    }
#endif
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); return 1; }
    static uint8_t data[1 << 16] __attribute__((aligned(64)));
    size_t n = fread(data, 1, sizeof data, f);
    fclose(f);

    struct { const char *name; solver f; } S[] = {
        { "ref (03/day03.c loops)", solve_ref },
        { "v1 tables (C popcount)", solve_bits },
        { "v3 sweep (C popcount)", solve_sweep3 },
#if defined(__aarch64__)
        { "v1 tables (NEON)", solve_neon },
        { "v3 sweep (NEON)", solve_sweep3_neon },
        { "v4 sweep (NEON, 4 units/step)", solve_sweep4_neon },
#endif
#ifdef HAVE_AVX512
        { "v1 tables (AVX-512)", solve_avx512 },
        { "v3 sweep (x86, 128-bit)", solve_sweep3_x86 },
        { "v4 sweep (x86, 4 units/step)", solve_sweep4_x86 },
#endif
        { "v5 both kernels (C)", solve_v5_c },
        { "v5 both kernels", solve_v5 },
        { "v5 part 1 alone (masks)", p1_v5 },
        { "v5 part 2 alone (sweep)", p2_v5 },
        { "v6 both kernels", solve_v6 },
        { "v6 part 1 alone", p1_v6 },
        { "v6 part 2 alone", p2_v6 },
        { "v7 both kernels", solve_v7 },
        { "v7 part 1 alone", p1_v7 },
        { "v7 part 2 alone", p2_v7 },
    };
    int ns = (int)(sizeof S / sizeof S[0]);
    unsigned long long a1, a2;
    solve_ref(data, n, &a1, &a2);
    printf("answers: part 1 %llu, part 2 %llu\n", a1, a2);
    for (int i = 1; i < ns; i++) {
        if (S[i].f == p1_v5 || S[i].f == p2_v5 || S[i].f == p1_v6 || S[i].f == p2_v6 || S[i].f == p1_v7 || S[i].f == p2_v7) continue;   /* one answer each: tested through solve_v5 */
        if (!check(S[i].name, S[i].f, data, n) || !test_random(S[i].name, S[i].f)) return 1;
    }
    printf("tests: every version agrees with ref on the input and 400 random maps\n");

    double ghz = measure_ghz();
    g_p = data;
    g_n = n;
    printf("clock: %.2f GHz (dependent adds)\n", ghz);
    printf("%-30s %12s %12s %14s %14s\n", "", "ns", "cycles", "instructions", "counter cycles");
    for (int i = 0; i < ns; i++) {
        double t = time_solver(S[i].f);
        printf("%-30s %12.0f %12.0f", S[i].name, t, t * ghz);
        if (g_cyc > 0 && g_cyc < 1e299) printf(" %14.0f %14.0f", g_ins, g_cyc);
        printf("\n");
    }
    double t = time_solver(tables_only);
    printf("%-30s %12.0f %12.0f\n", "  v1: masks + shift tables", t, t * ghz);
    t = time_solver(lines_only);
    printf("%-30s %12.0f %12.0f\n", "  v3: masks + shifted lines", t, t * ghz);
    if (n == 20021 && a1 == 314) {             /* the puzzle input: 141 x 141 */
#if defined(__aarch64__)
        printf("floors (03/Day03/Roofline.lean, SweepRoofline.lean; M2 model: 3 loads and 4 SIMD ops per cycle): "
               "any algorithm 415 cycles (any_floor_m2); v1 NEON 643,275 (neon_floor); v3 NEON 69,516 (neon_v3_floor); "
               "v4 NEON 69,532 SIMD (Optimal.v4_floor) against 68,812 for any program in the model (any_model_floor); "
               "issue (costkit floorgen): v3 73,861; v4 68,690 for its 16,652 four-unit steps (33 instructions each)\n");
#elif defined(HAVE_AVX512)
        printf("floors (03/Day03/Roofline.lean, SweepRoofline.lean): any algorithm 156 cycles (any_floor_x86); "
               "v1 AVX-512 246,230 (avx512_floor), 382,289 counting split loads (avx512_floor_split); "
               "v3 x86 69,516 (x86_v3_floor: 3 loads and 1 VPOPCNTQ per cycle); v4 x86 68,812, the model floor (Optimal.v4_x86_floor)\n");
#endif
    }
    return 0;
}
#endif
