/* Advent of Code 2026, Day 4, fast versions and their benchmark.
   AI-assisted (Claude), human review required.

     cc -O3 -std=c11 -o day04_fast 04/perf/day04_fast.c && ./day04_fast 04/input.txt     (x86: add -march=native)

   Each version is tested against the plain loops of 04/day04.c (`ref`) on the input and on random documents
   before it is timed. Part 1 and part 2 are timed separately; each time includes reading the text.

   Part 1 (4022 lines of at most 8 cells):
     ref      04/day04.c: for p = 1, 2, ... test every residue class.
     swar     each line as one 64-bit word (cell i in byte i, '?' and padding 0). For each shift d = 1..7,
              cells i and i + d conflict when both are known and differ: byte tests on x and x >> 8d. The
              shifts with a conflict form a 7-bit set D, and the cost is the least p none of whose multiples
              is in D: a 128-entry table (`cost_of_D`). Branch-free. (Tested against ref, not proved:
              lines of at most 8 cells only; longer lines go to ref.)
     simd     the same on two lines per 128-bit register (NEON, or SSE2 on x86): per shift 7 vector
              operations, then a horizontal OR per line.
   Part 2 (one barcode of 20000 cells, cost 1597):
     ref      04/day04.c's cost on the joined lines: for each p, residue class by residue class.
     scan     for each p, one pass in order with the first color of each class in `rep[0..p)`, stopping at
              the first conflict. Most p fail within the first 1,612 cells, so this does about 1.3 million
              cell steps instead of the 32 million of ref.
     simd     the same pass 16 cells at a time for p >= 16: load 16 cells and 16 entries of rep, conflict =
              both known and different, fill the empty entries, stop at the first chunk with a conflict.

   Floors for these loops: 04/Day04/Roofline.lean (any algorithm) and costkit floorgen (the compiled loops),
   as in 04/README.md. */

#define _POSIX_C_SOURCE 200809L
#ifdef __APPLE__
#define _DARWIN_C_SOURCE 1
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#if defined(__aarch64__)
#include <arm_neon.h>
#elif defined(__SSE2__)
#include <emmintrin.h>
#endif
#ifdef __APPLE__
#include <libproc.h>
#include <sys/resource.h>
#include <unistd.h>
#endif

typedef unsigned long long (*solver)(const uint8_t *p, size_t n);

#define MAXN (1 << 16)                 /* at most 64 KiB of text */

#ifdef COUNT
static unsigned long long trips_p1, trips_p2, trips_p2s, trips_probe, trips_probe_loop;   /* loop trip counts, for floorgen */
#define TRIP(x) ((x)++)
#else
#define TRIP(x) ((void)0)
#endif

/* ---------------------------------------------------------------- ref: 04/day04.c */

static int fits_ref(const uint8_t *s, int n, int p)
{
    for (int r = 0; r < p; r++) {
        uint8_t seen = 0;
        for (int i = r; i < n; i += p)
            if (s[i] != '?') {
                if (seen && s[i] != seen) return 0;
                seen = s[i];
            }
    }
    return 1;
}

static int cost_ref(const uint8_t *s, int n)
{
    for (int p = 1; p < n; p++)
        if (fits_ref(s, n, p)) return p;
    return n > 0 ? n : 1;
}

static unsigned long long p1_ref(const uint8_t *s, size_t n)
{
    unsigned long long total = 0;
    size_t start = 0;
    for (size_t i = 0; i <= n; i++)
        if (i == n || s[i] == '\n' || s[i] == '\r') {
            if (i > start) total += (unsigned long long)cost_ref(s + start, (int)(i - start));
            start = i + 1;
        }
    return total;
}

static uint8_t JREF[MAXN];
static unsigned long long p2_ref(const uint8_t *s, size_t n)
{
    int m = 0;
    for (size_t i = 0; i < n; i++)
        if (s[i] != '\n' && s[i] != '\r') JREF[m++] = s[i];
    return (unsigned long long)cost_ref(JREF, m);
}

/* ---------------------------------------------------------------- reading the lines, 8 bytes at a time */

#define ONES 0x0101010101010101ULL
#define HIGH 0x8080808080808080ULL
#define LOW7 0x7f7f7f7f7f7f7f7fULL

/* 0x80 in each byte of v that is zero, exactly (no borrow between bytes) */
static inline uint64_t zero_bytes(uint64_t v) { return ~(((v & LOW7) + LOW7) | v | LOW7); }

typedef uint64_t u64_unaligned __attribute__((aligned(1), may_alias));   /* plain loads and stores, never a */
static inline uint64_t load64(const uint8_t *p) { return *(const u64_unaligned *)p; }   /* memcpy call */
static inline void store64(uint8_t *p, uint64_t v) { *(u64_unaligned *)p = v; }

/* The text has a padding of at least 8 bytes after n. Calls line(word, len) for each nonempty line, with
   the line's cells in the low bytes of word, '?' and everything past the line as 0. Returns -1 if a line is
   longer than 8 cells (the fast versions then fall back to ref), else the number of lines. */
#define FOR_LINES(s, n, BODY)                                                                     \
    do {                                                                                          \
        size_t start_ = 0;                                                                        \
        for (size_t o_ = 0; o_ <= (n); o_ += 8) {                                                 \
            uint64_t w_ = load64((s) + o_);                                                       \
            uint64_t m_ = zero_bytes(w_ ^ (0x0a * ONES)) | zero_bytes(w_ ^ (0x0d * ONES));        \
            if (o_ + 8 > (n)) m_ |= 0x80ULL << (8 * ((n) - o_));   /* the end ends the last line */ \
            while (m_) {                                                                          \
                size_t e_ = o_ + ((size_t)__builtin_ctzll(m_) >> 3);                              \
                m_ &= m_ - 1;                                                                     \
                if (e_ > (n)) break;                                                              \
                size_t len_ = e_ - start_;                                                        \
                if (len_ > 8) return -1;                                                          \
                if (len_ > 0) {                                                                   \
                    uint64_t x_ = load64((s) + start_);                                           \
                    if (len_ < 8) x_ &= (1ULL << (8 * len_)) - 1;                                 \
                    x_ &= ~((zero_bytes(x_ ^ (0x3f * ONES)) >> 7) * 0xff);   /* '?' -> 0 */        \
                    uint64_t word = x_; int len = (int)len_;                                      \
                    (void)len; BODY                                                               \
                }                                                                                 \
                start_ = e_ + 1;                                                                  \
            }                                                                                     \
        }                                                                                         \
    } while (0)

/* ---------------------------------------------------------------- part 1: swar */

static uint8_t cost_of_D[128];          /* least p in 1..8 with no multiple of p in D (bit d-1 = shift d) */

static void init_tables(void)
{
    for (int D = 0; D < 128; D++) {
        int p = 1;
        for (; p < 8; p++) {
            int bad = 0;
            for (int d = p; d < 8; d += p) bad |= (D >> (d - 1)) & 1;
            if (!bad) break;
        }
        cost_of_D[D] = (uint8_t)p;
    }
}

/* the conflicting shifts of one line */
static inline unsigned conflicts(uint64_t x)
{
    uint64_t k = ~zero_bytes(x) & HIGH;                     /* known cells */
    unsigned D = 0;
    for (int d = 1; d < 8; d++) {
        uint64_t y = x >> (8 * d), ky = k >> (8 * d);
        uint64_t c = k & ky & ~zero_bytes(x ^ y);           /* both known, different */
        D |= (unsigned)(c != 0) << (d - 1);
    }
    return D;
}

static long long swar_sum(const uint8_t *s, size_t n)
{
    long long total = 0;
    FOR_LINES(s, n, { total += cost_of_D[conflicts(word)]; TRIP(trips_p1); });
    return total;
}

static unsigned long long p1_swar(const uint8_t *s, size_t n)
{
    long long t = swar_sum(s, n);
    return t < 0 ? p1_ref(s, n) : (unsigned long long)t;
}

/* ---------------------------------------------------------------- part 1: simd, two lines per register */

static uint64_t WORDS[MAXN / 2 + 2] __attribute__((aligned(16)));

static inline unsigned hor7(uint64_t v) { v |= v >> 32; v |= v >> 16; v |= v >> 8; return (unsigned)(v & 0x7f); }

/* the lines as words (noinline here and below: one loop per function, for floorgen) */
__attribute__((noinline)) static long read_words(const uint8_t *s, size_t n)
{
    long nl = 0;
    FOR_LINES(s, n, { WORDS[nl++] = word; });
    WORDS[nl] = 0;
    return nl;
}

__attribute__((noinline)) static unsigned long long p1_kernel(long nl)
{
    unsigned long long total = 0;
    for (long i = 0; i < nl; i += 2) {
        TRIP(trips_p1);
#if defined(__aarch64__)
        uint8x16_t x = vld1q_u8((const uint8_t *)(WORDS + i));
        uint8x16_t k = vtstq_u8(x, x), acc = vdupq_n_u8(0);
#define STEP(d)                                                                                    \
        {                                                                                          \
            uint8x16_t y = vreinterpretq_u8_u64(vshrq_n_u64(vreinterpretq_u64_u8(x), 8 * d));      \
            uint8x16_t ky = vreinterpretq_u8_u64(vshrq_n_u64(vreinterpretq_u64_u8(k), 8 * d));     \
            uint8x16_t c = vbicq_u8(vandq_u8(k, ky), vceqq_u8(x, y));                              \
            acc = vorrq_u8(acc, vandq_u8(c, vdupq_n_u8(1 << (d - 1))));                            \
        }
        STEP(1) STEP(2) STEP(3) STEP(4) STEP(5) STEP(6) STEP(7)
#undef STEP
        uint64_t a0 = vgetq_lane_u64(vreinterpretq_u64_u8(acc), 0);
        uint64_t a1 = vgetq_lane_u64(vreinterpretq_u64_u8(acc), 1);
#elif defined(__SSE2__)
        __m128i x = _mm_load_si128((const __m128i *)(WORDS + i));
        __m128i z = _mm_setzero_si128();
        __m128i k = _mm_xor_si128(_mm_cmpeq_epi8(x, z), _mm_set1_epi8(-1)), acc = z;
#define STEP(d)                                                                                    \
        {                                                                                          \
            __m128i y = _mm_srli_epi64(x, 8 * d), ky = _mm_srli_epi64(k, 8 * d);                   \
            __m128i c = _mm_andnot_si128(_mm_cmpeq_epi8(x, y), _mm_and_si128(k, ky));              \
            acc = _mm_or_si128(acc, _mm_and_si128(c, _mm_set1_epi8(1 << (d - 1))));                \
        }
        STEP(1) STEP(2) STEP(3) STEP(4) STEP(5) STEP(6) STEP(7)
#undef STEP
        uint64_t a0 = (uint64_t)_mm_cvtsi128_si64(acc);
        uint64_t a1 = (uint64_t)_mm_cvtsi128_si64(_mm_unpackhi_epi64(acc, acc));
#else
        uint64_t a0 = 0, a1 = 0;
        for (int d = 1; d < 8; d++) {
            if (conflicts(WORDS[i]) >> (d - 1) & 1) a0 |= 1ULL << (d - 1);
            if (conflicts(WORDS[i + 1]) >> (d - 1) & 1) a1 |= 1ULL << (d - 1);
        }
#endif
        total += cost_of_D[hor7(a0)] + (i + 1 < nl ? cost_of_D[hor7(a1)] : 0);
    }
    return total;
}

static unsigned long long p1_simd(const uint8_t *s, size_t n)
{
    long nl = read_words(s, n);
    if (nl < 0) return p1_ref(s, n);
    return p1_kernel(nl);
}

/* ---------------------------------------------------------------- part 2 */

static uint8_t J[2 * MAXN + 64] __attribute__((aligned(16)));    /* joined cells, '?' = 0, zero padding */
static uint8_t REP[MAXN + 64] __attribute__((aligned(16)));

/* join the lines into J; returns the number of cells, or -1 */
__attribute__((noinline)) static long join(const uint8_t *s, size_t n)
{
    long m = 0;
    static long dirty = 0;                 /* J is zero from here on, except what earlier calls wrote */
    FOR_LINES(s, n, { store64(J + m, word); m += len; });
    long e = m + 8 > dirty ? m + 8 : dirty;
    memset(J + m, 0, (size_t)(e - m));     /* the zero padding fits_simd reads past the last cell */
    dirty = m + 8;
    return m;
}

/* does p fit J[0..m)? one pass in order, stopping at the first conflict */
static int fits_scan(long m, int p)
{
    memset(REP, 0, (size_t)p);
    int r = 0;
    for (long i = 0; i < m; i++) {
        TRIP(trips_p2s);
        uint8_t c = J[i];
        if (c) {
            uint8_t v = REP[r];
            if (!v) REP[r] = c;
            else if (v != c) return 0;
        }
        if (++r == p) r = 0;
    }
    return 1;
}

static unsigned long long p2_scan(const uint8_t *s, size_t n)
{
    long m = join(s, n);
    if (m < 0) return p2_ref(s, n);
    for (int p = 1; p < m; p++)
        if (fits_scan(m, p)) return (unsigned long long)p;
    return m > 0 ? (unsigned long long)m : 1;
}

/* p >= 16: block by block (base = 0, p, 2p, ...), 16 cells per step */
static const uint8_t RAMP[16] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};

__attribute__((noinline)) static int fits_simd(long m, int p)
{
    memset(REP, 0, (size_t)p + 16);
    for (long base = 0; base < m; base += p) {
        for (int off = 0; off < p; off += 16) {
            TRIP(trips_p2);
            int lim = p - off < 16 ? p - off : 16;               /* lanes in this class block */
#if defined(__aarch64__)
            uint8x16_t c = vld1q_u8(J + base + off), v = vld1q_u8(REP + off);
            uint8x16_t ok = vcltq_u8(vld1q_u8(RAMP), vdupq_n_u8((uint8_t)lim));
            c = vandq_u8(c, ok);
            uint8x16_t kc = vtstq_u8(c, c), kv = vtstq_u8(v, v);
            uint8x16_t bad = vbicq_u8(vandq_u8(kc, kv), vceqq_u8(c, v));
            vst1q_u8(REP + off, vorrq_u8(v, vbicq_u8(c, kv)));
            if (vmaxvq_u8(bad)) return 0;
#elif defined(__SSE2__)
            __m128i z = _mm_setzero_si128();
            __m128i c = _mm_loadu_si128((const __m128i *)(J + base + off));
            __m128i v = _mm_loadu_si128((const __m128i *)(REP + off));
            __m128i ok = _mm_cmplt_epi8(_mm_loadu_si128((const __m128i *)RAMP), _mm_set1_epi8((char)lim));
            c = _mm_and_si128(c, ok);
            __m128i ec = _mm_cmpeq_epi8(c, z), ev = _mm_cmpeq_epi8(v, z);   /* unknown */
            __m128i bad = _mm_andnot_si128(_mm_or_si128(_mm_or_si128(ec, ev), _mm_cmpeq_epi8(c, v)),
                                           _mm_set1_epi8(-1));
            _mm_storeu_si128((__m128i *)(REP + off), _mm_or_si128(v, _mm_and_si128(c, ev)));
            if (_mm_movemask_epi8(bad)) return 0;
#else
            for (int l = 0; l < lim; l++) {
                uint8_t c = J[base + off + l], v = REP[off + l];
                if (c && v && c != v) return 0;
                if (!v) REP[off + l] = c;
            }
#endif
        }
    }
    return 1;
}

/* probe: the classes in order, as ref does, but at most `budget` cells; 0 = a conflict found (p fails),
   1 = none found within the budget (p may still fail) */
__attribute__((noinline)) static int probe(long m, int p, int budget)
{
    for (int r = 0; r < p; r++) {
        uint8_t seen = 0;
        for (long i = r; i < m; i += p) {
            TRIP(trips_probe);
#ifdef COUNT
            if (i != r && p >= 2) trips_probe_loop++;   /* the compiled loop's trips: the first cell of each */
#endif                                                  /* class is read before it, and p = 1 has its own copy */
            uint8_t c = J[i];
            if ((c != 0) & (seen != 0) & (c != seen)) return 0;   /* branch-free apart from the exit */
            seen = c ? c : seen;
            if (--budget == 0) return 1;
        }
    }
    return 1;
}

/* probe first (most p fail within a few cells of class 0), then the exact pass in order, 16 cells at a time */
static unsigned long long p2_probe(const uint8_t *s, size_t n)
{
    long m = join(s, n);
    if (m < 0) return p2_ref(s, n);
    for (int p = 1; p < m; p++) {
        if (!probe(m, p, 64)) continue;
        if (p < 16 ? fits_scan(m, p) : fits_simd(m, p)) return (unsigned long long)p;
    }
    return m > 0 ? (unsigned long long)m : 1;
}

static unsigned long long p2_simd(const uint8_t *s, size_t n)
{
    long m = join(s, n);
    if (m < 0) return p2_ref(s, n);
    int p = 1;
    for (; p < m && p < 16; p++)
        if (fits_scan(m, p)) return (unsigned long long)p;
    for (; p < m; p++)
        if (fits_simd(m, p)) return (unsigned long long)p;
    return m > 0 ? (unsigned long long)m : 1;
}

/* ---------------------------------------------------------------- v2: branch-free, column-major (the roofline push)

   Shared:
     split_pos    the line ends, 8 bytes at a time with no data-dependent branch: the newline bytes of a word
                  give an 8-bit mask, and two 256-entry tables give their positions (up to 4, as 16-bit
                  numbers) and their count. A word with more than 4 newlines (only possible with an empty
                  line) gets a position list that makes a line of length -1, which sends the call to ref.
     split_slots  one 8-byte slot per line, cells past the line's end set to '?', also branch-free.
   Part 1, v2:
     16 lines (NEON) or 64 lines (AVX-512) at a time, column-major: register R[j] holds cell j of every line.
     Codes are the bytes doubled (x + x): a color becomes 0xc4..0xf2 (top bit set), '?' becomes 0x7e. Then
     for two cells a, b: (2a ^ 2b), read as a signed byte, is > 0 exactly when both are colors and they
     differ (Day04/Roofline2.lean: `code_conflict`). For each shift d, M_d = signed max over j of
     R[j] ^ R[j+d], and D_d = (M_d > 0): the lines with a conflict at distance d.
     bad_p = OR of D_d over the multiples d of p (bad_1 = all seven). A line's cost is 1 + the number of
     q in 1..7 with bad_1 & ... & bad_q, so the total is the line count plus seven popcounts per group
     (Day04/Roofline2.lean: `cost_eq_one_add_count`).
   Part 2, v2:
     join   the cells without newlines, doubled as above: a table shuffle per 8 bytes (NEON tbl) or
            vpcompressb per 64 bytes (AVX-512 VBMI2).
     probe  for each p: J[0..64) against J[p..p+64). Lane l compares cells l and l + p, which are in the
            same class mod p, so a conflict proves p fails. On the input only p = 897 and p = 1597 get
            past it.
     exact  for the p that get past the probe: per column chunk of 16, unsigned max over the rows of the
            codes and unsigned min of the codes ^ 0x80; a column is consistent exactly when max ^ 0x80 =
            min (Day04/Roofline2.lean: `exact_column`). Lanes past p hold later rows of class lane - p, so
            no lane needs masking; J is padded with '?' codes. */

static uint64_t PT[256];        /* positions of the newline bytes of a word, 4 x 16 bits */
static uint8_t CT[256];         /* how many (at most 4) */
static uint64_t SH[256];        /* tbl indices of the non-newline bytes, then 0xff */
static uint8_t NN[256];         /* how many non-newline bytes */
#define MAG 0x0102040810204080ULL   /* gathers bit 7 of each byte into the top byte */
#define K16 0x0001000100010001ULL
#define QQ  0x3f3f3f3f3f3f3f3fULL

static void init_v2(void)
{
    for (int m = 0; m < 256; m++) {
        uint64_t pt = 0, sh = ~0ULL;
        int c = 0, nn = 0;
        for (int i = 0; i < 8; i++)
            if (m >> i & 1) {
                if (c < 4) pt |= (uint64_t)i << (16 * c);
                c++;
            } else {
                sh &= ~(0xffULL << (8 * nn));
                sh |= (uint64_t)i << (8 * nn);
                nn++;
            }
        if (c > 4) pt = (pt & 0xffffffffffffULL) | (pt & 0xffff00000000ULL) << 16;   /* 4th = 3rd: a line of length -1 */
        PT[m] = pt;
        CT[m] = (uint8_t)(c > 4 ? 4 : c);
        SH[m] = sh;
        NN[m] = (uint8_t)nn;
    }
}

static uint64_t SLOT[MAXN / 2 + 192] __attribute__((aligned(64)));

static inline unsigned nl_mask8(uint64_t w) { return (unsigned)(((zero_bytes(w ^ (0x0a * ONES)) >> 7) * MAG) >> 56); }

static uint16_t POSB[MAXN / 2 + 128];
#define POS (POSB + 8)                                       /* POS[-1] = 0xffff, so POS[-1] + 1 = 0 in 16 bits */

#if defined(__AVX512VBMI2__) && defined(__AVX512BW__)
#include <immintrin.h>
/* line ends, 64 bytes per step: vpcompressb of the byte numbers under the newline mask */
static long split_pos(const uint8_t *s, size_t n)
{
    if (n == 0 || n > 60000) return -1;
    static const uint8_t iota[64] = { 0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15,
                                     16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
                                     32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
                                     48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63 };
    const __m512i IO = _mm512_loadu_si512(iota), NLV = _mm512_set1_epi8('\n');
    long cnt = 0;
    uint64_t over = 0;
    for (size_t o = 0; o < n; o += 64) {
        __mmask64 k = _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(s + o), NLV);
        if (o + 64 > n) k &= (~0ULL) >> (64 - (n - o));
        __m512i c = _mm512_maskz_compress_epi8(k, IO);
        __m512i w = _mm512_add_epi16(_mm512_cvtepu8_epi16(_mm512_castsi512_si256(c)), _mm512_set1_epi16((short)o));
        _mm512_storeu_si512(POS + cnt, w);
        long c1 = __builtin_popcountll(k);
        over |= (uint64_t)(c1 > 32);                          /* more than 32 line ends in 64 bytes: empty lines */
        cnt += c1;
    }
    if (over) return -1;
    if (s[n - 1] != '\n') POS[cnt++] = (uint16_t)n;
    return cnt;
}

/* slots, 8 lines per step: gather the 8 words, keep each line's cells, '?' after */
static int split_slots(const uint8_t *s, long nl, long pad_to)
{
    POS[-1] = 0xffff;
    __mmask8 bad = 0;
    const __m512i ONE = _mm512_set1_epi64(1), ALL = _mm512_set1_epi64(-1), Q = _mm512_set1_epi64((long long)QQ);
    const __m512i C64 = _mm512_set1_epi64(64), C63 = _mm512_set1_epi64(63), C7 = _mm512_set1_epi64(7);
    for (long k = 0; k < pad_to; k += 8) {
        __mmask8 live = (__mmask8)(k + 8 <= nl ? 0xff : (k >= nl ? 0 : (1u << (nl - k)) - 1));
        __m128i e16 = _mm_loadu_si128((const __m128i *)(POS + k));
        __m128i s16 = _mm_add_epi16(_mm_loadu_si128((const __m128i *)(POS + k - 1)), _mm_set1_epi16(1));
        __m512i E = _mm512_cvtepu16_epi64(e16), S = _mm512_cvtepu16_epi64(s16);
        __m512i L = _mm512_sub_epi64(E, S);
        bad |= _mm512_mask_cmpgt_epu64_mask(live, _mm512_sub_epi64(L, ONE), C7);
        __m512i W = _mm512_mask_i64gather_epi64(Q, live, S, s, 1);
        __m512i low = _mm512_srlv_epi64(ALL, _mm512_and_si512(_mm512_sub_epi64(C64, _mm512_slli_epi64(L, 3)), C63));
        __m512i slot = _mm512_ternarylogic_epi64(low, W, Q, 0xCA);
        _mm512_store_si512(SLOT + k, _mm512_mask_mov_epi64(Q, live, slot));
    }
    return bad != 0;
}
#else
/* line ends; returns the line count, -1 if the text needs ref */
static long split_pos(const uint8_t *s, size_t n)
{
    if (n == 0 || n > 60000) return -1;
    long cnt = 0;
    uint64_t ok = 0;
    size_t o = 0;
    for (; o + 8 <= n; o += 8, ok += 8 * K16) {
        unsigned m = nl_mask8(load64(s + o));
        store64((uint8_t *)(POS + cnt), PT[m] + ok);
        cnt += CT[m];
    }
    if (o < n) {                                             /* the last partial word */
        unsigned m = nl_mask8(load64(s + o)) & ((1u << (n - o)) - 1);   /* bytes past n are not newlines */
        store64((uint8_t *)(POS + cnt), PT[m] + ok);
        cnt += CT[m];
    }
    if (s[n - 1] != '\n') POS[cnt++] = (uint16_t)n;        /* the last line has no newline */
    return cnt;
}

/* one slot per line; returns 0 if every line has 1..8 cells */
static int split_slots(const uint8_t *s, long nl, long pad_to)
{
    uint64_t bad = 0;
    long start = 0;
    for (long k = 0; k < nl; k++) {
        long e = POS[k];
        uint64_t len = (uint64_t)(e - start);
        bad |= (len - 1) > 7;
        uint64_t w = load64(s + start), low = ~0ULL >> ((64 - 8 * len) & 63);
        SLOT[k] = (w & low) | (QQ & ~low);
        start = e + 1;
    }
    for (long k = nl; k < pad_to; k++) SLOT[k] = QQ;          /* all-'?' lines: cost 1, counted in nl */
    return (int)bad;
}
#endif

#if defined(__aarch64__)
static unsigned long long p1_kernel_v2(long groups)
{
    uint16x8_t acc = vdupq_n_u16(0);
    for (long g = 0; g < groups; g++) {
        uint8x16x4_t A = vld4q_u8((const uint8_t *)(SLOT + 16 * g)), B = vld4q_u8((const uint8_t *)(SLOT + 16 * g + 8));
        uint8x16_t R[8];
        for (int i = 0; i < 4; i++) {
            R[i] = vuzp1q_u8(A.val[i], B.val[i]);
            R[i + 4] = vuzp2q_u8(A.val[i], B.val[i]);
        }
        for (int i = 0; i < 8; i++) R[i] = vaddq_u8(R[i], R[i]);
        uint8x16_t D[8];
        for (int d = 1; d < 8; d++) {
            int8x16_t M = vreinterpretq_s8_u8(veorq_u8(R[0], R[d]));
            for (int j = 1; j + d < 8; j++) M = vmaxq_s8(M, vreinterpretq_s8_u8(veorq_u8(R[j], R[j + d])));
            D[d] = vcgtzq_s8(M);
        }
        uint8x16_t b2 = vorrq_u8(vorrq_u8(D[2], D[4]), D[6]), b3 = vorrq_u8(D[3], D[6]);
        uint8x16_t b1 = vorrq_u8(vorrq_u8(vorrq_u8(b2, b3), vorrq_u8(D[1], D[5])), D[7]);
        uint8x16_t P = b1, t = vsubq_u8(vdupq_n_u8(0), P);
        P = vandq_u8(P, b2); t = vsubq_u8(t, P);
        P = vandq_u8(P, b3); t = vsubq_u8(t, P);
        P = vandq_u8(P, D[4]); t = vsubq_u8(t, P);
        P = vandq_u8(P, D[5]); t = vsubq_u8(t, P);
        P = vandq_u8(P, D[6]); t = vsubq_u8(t, P);
        P = vandq_u8(P, D[7]); t = vsubq_u8(t, P);
        acc = vpadalq_u8(acc, t);
    }
    return vaddlvq_u16(acc);
}
#define GROUP 16
#elif defined(__AVX512VBMI__) && defined(__AVX512BW__)
#include <immintrin.h>
static unsigned long long p1_kernel_v2(long groups)
{
    uint8_t pidx[64];
    for (int j = 0; j < 8; j++) for (int i = 0; i < 8; i++) pidx[8 * j + i] = (uint8_t)(8 * i + j);
    const __m512i PI = _mm512_loadu_si512(pidx), Z = _mm512_setzero_si512();
    const __m512i IA = _mm512_set_epi64(13, 12, 5, 4, 9, 8, 1, 0), IB = _mm512_set_epi64(15, 14, 7, 6, 11, 10, 3, 2);
    const __m512i IL = _mm512_set_epi64(11, 10, 9, 8, 3, 2, 1, 0), IH = _mm512_set_epi64(15, 14, 13, 12, 7, 6, 5, 4);
    unsigned long long total = 0;
    for (long g = 0; g < groups; g++) {
        const uint64_t *b = SLOT + 64 * g;
        __m512i B[8], T[8], U[8], R[8];
        for (int i = 0; i < 8; i++) B[i] = _mm512_permutexvar_epi8(PI, _mm512_load_si512(b + 8 * i));
        for (int i = 0; i < 8; i += 2) {
            T[i] = _mm512_unpacklo_epi64(B[i], B[i + 1]);
            T[i + 1] = _mm512_unpackhi_epi64(B[i], B[i + 1]);
        }
        for (int h = 0; h < 8; h += 4) {                         /* B[h..h+3] */
            U[h] = _mm512_permutex2var_epi64(T[h], IA, T[h + 2]);       /* q0, q4 */
            U[h + 1] = _mm512_permutex2var_epi64(T[h], IB, T[h + 2]);   /* q2, q6 */
            U[h + 2] = _mm512_permutex2var_epi64(T[h + 1], IA, T[h + 3]); /* q1, q5 */
            U[h + 3] = _mm512_permutex2var_epi64(T[h + 1], IB, T[h + 3]); /* q3, q7 */
        }
        R[0] = _mm512_permutex2var_epi64(U[0], IL, U[4]); R[4] = _mm512_permutex2var_epi64(U[0], IH, U[4]);
        R[2] = _mm512_permutex2var_epi64(U[1], IL, U[5]); R[6] = _mm512_permutex2var_epi64(U[1], IH, U[5]);
        R[1] = _mm512_permutex2var_epi64(U[2], IL, U[6]); R[5] = _mm512_permutex2var_epi64(U[2], IH, U[6]);
        R[3] = _mm512_permutex2var_epi64(U[3], IL, U[7]); R[7] = _mm512_permutex2var_epi64(U[3], IH, U[7]);
        for (int i = 0; i < 8; i++) R[i] = _mm512_add_epi8(R[i], R[i]);
        uint64_t D[8];
        for (int d = 1; d < 8; d++) {
            __m512i M = _mm512_xor_si512(R[0], R[d]);
            for (int j = 1; j + d < 8; j++) M = _mm512_max_epi8(M, _mm512_xor_si512(R[j], R[j + d]));
            D[d] = _mm512_cmpgt_epi8_mask(M, Z);
        }
        uint64_t b2 = D[2] | D[4] | D[6], b3 = D[3] | D[6], P = b2 | b3 | D[1] | D[5] | D[7];
        total += (unsigned long long)__builtin_popcountll(P);
        P &= b2; total += (unsigned long long)__builtin_popcountll(P);
        P &= b3; total += (unsigned long long)__builtin_popcountll(P);
        P &= D[4]; total += (unsigned long long)__builtin_popcountll(P);
        P &= D[5]; total += (unsigned long long)__builtin_popcountll(P);
        P &= D[6]; total += (unsigned long long)__builtin_popcountll(P);
        P &= D[7]; total += (unsigned long long)__builtin_popcountll(P);
    }
    return total;
}
#define GROUP 64
#endif

#ifdef GROUP
static unsigned long long p1_v2(const uint8_t *s, size_t n)
{
    long nl = split_pos(s, n);
    if (nl <= 0) return p1_ref(s, n);
    long groups = (nl + GROUP - 1) / GROUP;
    if (split_slots(s, nl, groups * GROUP)) return p1_ref(s, n);
    return (unsigned long long)nl + p1_kernel_v2(groups);
}
#endif

/* ---- part 2, v2 */

static uint8_t J2[2 * MAXN + 256] __attribute__((aligned(64)));

#if defined(__aarch64__)
static long join_v2(const uint8_t *s, size_t n)
{
    long m = 0;
    size_t o = 0;
    for (; o + 8 <= n; o += 8) {
        unsigned k = nl_mask8(load64(s + o));
        uint8x8_t v = vld1_u8(s + o);
        v = vtbl1_u8(v, vcreate_u8(SH[k]));
        vst1_u8(J2 + m, vadd_u8(v, v));
        m += NN[k];
    }
    for (; o < n; o++)
        if (s[o] != '\n') J2[m++] = (uint8_t)(2 * s[o]);
    return m;
}

static inline int probe_v2(int p)                    /* rows J[0..64) and J[p..p+64): 1 = no conflict found */
{
    int8x16_t x = vdupq_n_s8(0);
    for (int i = 0; i < 64; i += 16)
        x = vmaxq_s8(x, vreinterpretq_s8_u8(veorq_u8(vld1q_u8(J2 + i), vld1q_u8(J2 + p + i))));
    return vmaxvq_s8(x) <= 0;
}

static int exact_v2(long m, int p)
{
    long rows = (m + p - 1) / p;
    uint8x16_t bad = vdupq_n_u8(0), h = vdupq_n_u8(0x80);
    for (int c = 0; c < p; c += 16) {
        uint8x16_t mx = vdupq_n_u8(0x7e), mn = vdupq_n_u8(0xfe);
        for (long k = 0; k < rows; k++) {
            uint8x16_t v = vld1q_u8(J2 + k * p + c);
            mx = vmaxq_u8(mx, v);
            mn = vminq_u8(mn, veorq_u8(v, h));
        }
        bad = vorrq_u8(bad, veorq_u8(veorq_u8(mx, h), mn));
    }
    return vmaxvq_u8(bad) == 0;
}
#elif defined(__AVX512VBMI2__) && defined(__AVX512BW__)
static long join_v2(const uint8_t *s, size_t n)
{
    long m = 0;
    const __m512i NLV = _mm512_set1_epi8('\n');
    for (size_t o = 0; o < n; o += 64) {
        __m512i v = _mm512_loadu_si512(s + o);
        __mmask64 k = _mm512_cmpneq_epi8_mask(v, NLV);
        if (o + 64 > n) k &= (~0ULL) >> (64 - (n - o));
        __m512i c = _mm512_maskz_compress_epi8(k, v);
        _mm512_storeu_si512(J2 + m, _mm512_add_epi8(c, c));
        m += __builtin_popcountll(k);
    }
    return m;
}

static inline int probe_v2(int p)                    /* rows J[0..64) and J[p..p+64): 1 = no conflict found */
{
    __m512i x = _mm512_xor_si512(_mm512_loadu_si512(J2), _mm512_loadu_si512(J2 + p));
    return _mm512_cmpgt_epi8_mask(x, _mm512_setzero_si512()) == 0;
}

static int exact_v2(long m, int p)
{
    long rows = (m + p - 1) / p;
    __m512i bad = _mm512_setzero_si512(), h = _mm512_set1_epi8((char)0x80);
    for (int c = 0; c < p; c += 64) {
        __m512i mx = _mm512_set1_epi8(0x7e), mn = _mm512_set1_epi8((char)0xfe);
        for (long k = 0; k < rows; k++) {
            __m512i v = _mm512_loadu_si512(J2 + k * p + c);
            mx = _mm512_max_epu8(mx, v);
            mn = _mm512_min_epu8(mn, _mm512_xor_si512(v, h));
        }
        bad = _mm512_or_si512(bad, _mm512_xor_si512(_mm512_xor_si512(mx, h), mn));
    }
    return _mm512_test_epi8_mask(bad, bad) == 0;
}
#endif

#if defined(__aarch64__) || (defined(__AVX512VBMI2__) && defined(__AVX512BW__))
#define HAVE_P2V2 1
static unsigned long long p2_v2(const uint8_t *s, size_t n)
{
    if (n == 0 || n > MAXN) return p2_ref(s, n);
    long m = join_v2(s, n);
    if (m == 0) return 1;
    memset(J2 + m, 0x7e, 128);                                 /* '?' codes past the end, for the probe */
    for (int p = 1; p < m; p++)
        if (probe_v2(p)) {
            memset(J2 + m, 0x7e, (size_t)p + 128);             /* and for the rows of this p */
            if (exact_v2(m, p)) return (unsigned long long)p;
        }
    return (unsigned long long)m;
}
#endif


/* ---------------------------------------------------------------- the assembly (04/asm/day04_<isa>.S), with -DD4ASM */
#ifdef D4ASM
#if defined(__x86_64__)
extern long d4_split_pos(const uint8_t *s, uint64_t n, uint16_t *pos);
extern long d4_p1(const uint8_t *s, const uint16_t *pos, uint64_t nl, uint64_t n);
extern uint64_t d4_join(const uint8_t *s, uint64_t n, uint8_t *J);
extern uint64_t d4_probe(const uint8_t *J, uint64_t m, uint64_t p);
extern uint64_t d4_exact(const uint8_t *J, uint64_t m, uint64_t p);
#define AGROUP 64
static unsigned long long p1_asm(const uint8_t *s, size_t n)
{
    long nl = n >= 1 && n <= 60000 ? d4_split_pos(s, n, POS) : -1;
    if (nl <= 0) return p1_ref(s, n);
    long padded = (nl + AGROUP - 1) / AGROUP * AGROUP;
    POS[-1] = 0xffff;
    for (long j = 0; nl + j < padded + 72; j++) POS[nl + j] = (uint16_t)(POS[nl - 1] + 1 + j);   /* empty lines */
    long r = d4_p1(s, POS, (uint64_t)padded, n);
    return r < 0 ? p1_ref(s, n) : (unsigned long long)r;
}
#elif defined(__aarch64__)
extern long d4_split_pos(const uint8_t *s, uint64_t n, uint16_t *pos);
extern long d4_check(const uint16_t *pos, uint64_t nl, uint64_t n);
extern void d4_slots(const uint8_t *s, const uint16_t *pos, uint64_t nl, uint64_t *slots);
extern uint64_t d4_p1k(const uint64_t *slots, uint64_t groups);
extern uint64_t d4_join(const uint8_t *s, uint64_t n, uint8_t *J);
extern uint64_t d4_probe(const uint8_t *J, uint64_t m, uint64_t p);
extern uint64_t d4_exact(const uint8_t *J, uint64_t m, uint64_t p);
static unsigned long long p1_asm(const uint8_t *s, size_t n)
{
    long nl = n >= 1 && n <= 32000 ? d4_split_pos(s, n, POS) : -1;
    if (nl <= 0) return p1_ref(s, n);
    POS[-1] = 0xffff;
    for (long j = 0; j < 8; j++) POS[nl + j] = (uint16_t)(POS[nl - 1] + 1 + j);   /* lanes past nl: d = 1 */
    long empty = d4_check(POS, (uint64_t)nl, n);
    if (empty < 0) return p1_ref(s, n);
    long groups = (nl + 15) / 16;
    d4_slots(s, POS, (uint64_t)nl, SLOT);
    if (s[n - 1] != '\n') {                                   /* the last line: '\n' after its cells */
        long len = (long)n - (nl > 1 ? POS[nl - 2] + 1 : 0);
        uint64_t keep = len >= 8 ? ~0ULL : (1ULL << (8 * len)) - 1;
        SLOT[nl - 1] = (SLOT[nl - 1] & keep) | (0x1414141414141414ULL & ~keep);   /* doubled '\n' */
    }
    for (long k = nl; k < groups * 16; k++) SLOT[k] = 0x1414141414141414ULL;   /* no cells */
    return (unsigned long long)(nl - empty) + d4_p1k(SLOT, (uint64_t)groups);
}
#endif
static unsigned long long p2_asm(const uint8_t *s, size_t n)
{
    if (n > MAXN) return p2_ref(s, n);
    uint64_t m = d4_join(s, n, J2);
    if (m == 0) return 1;
    memset(J2 + m, 0x7e, 128);
    for (uint64_t p = 1;; p++) {
        p = d4_probe(J2, m, p);
        if (p >= m) return m;
        memset(J2 + m, 0x7e, p + 128);
        if (d4_exact(J2, m, p)) return p;
    }
}
#endif

/* ---------------------------------------------------------------- tests */

static uint64_t rng = 0x9e3779b97f4a7c15ULL;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static const char COL[7] = "roygbv?";

/* a random document: a hidden pattern of period q, cells copied from it, some blanked, some changed */
static size_t random_doc(uint8_t *buf, int lines, int maxlen, int empties)
{
    size_t n = 0;
    int q = 1 + (int)(next() % 40), blank = (int)(next() % 100), noise = (int)(next() % 3);
    char pat[64];
    for (int i = 0; i < q; i++) pat[i] = COL[next() % 6];
    long pos = 0;
    for (int l = 0; l < lines; l++) {
        int len = 1 + (int)(next() % (unsigned)maxlen);
        if (empties && next() % 8 == 0) len = 0;                /* an empty line */
        for (int i = 0; i < len; i++, pos++) {
            char c = pat[pos % q];
            if ((int)(next() % 100) < blank) c = '?';
            if ((int)(next() % 1000) < noise) c = COL[next() % 6];
            buf[n++] = (uint8_t)c;
        }
        if (l + 1 < lines || next() % 2) buf[n++] = '\n';
    }
    memset(buf + n, 0, 256);
    return n;
}

static int check(const char *name, solver f, solver ref, const uint8_t *p, size_t n)
{
    unsigned long long a = ref(p, n), b = f(p, n);
    if (a != b) { printf("%s: got %llu, expected %llu (document of %zu bytes)\n", name, b, a, n); return 0; }
    return 1;
}

static int test_random(const char *name, solver f, solver ref)
{
    static uint8_t buf[MAXN + 512];
    for (int t = 0; t < 600; t++) {
        int lines = 1 + (int)(next() % (t < 500 ? 60 : 2000));
        size_t n = random_doc(buf, lines, t % 10 == 9 ? 12 : 8, t % 5 == 4);   /* some lines too long, some empty */
        if (!check(name, f, ref, buf, n)) return 0;
    }
    return 1;
}

/* ---------------------------------------------------------------- timing (as in 03/perf/day03_fast.c) */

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
    long iters = 1;
    for (;;) {
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) sink += f(g_p, g_n);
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
            sink += f(g_p, g_n);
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

/* reading the text alone (the line pass), for the breakdown */
static long long lines_sum(const uint8_t *s, size_t n)
{
    unsigned long long t = 0;                                      /* wraps: a checksum, not a sum */
    FOR_LINES(s, n, { t += word ^ (uint64_t)len; });
    return (long long)t;
}
static unsigned long long lines_only(const uint8_t *s, size_t n) { return (unsigned long long)lines_sum(s, n); }

#ifdef GROUP
static unsigned long long v2_pos_only(const uint8_t *s, size_t n) { return (unsigned long long)split_pos(s, n) + POS[100]; }
static unsigned long long v2_slots_only(const uint8_t *s, size_t n)
{
    long nl = split_pos(s, n);
    return (unsigned long long)split_slots(s, nl, (nl + GROUP - 1) / GROUP * GROUP) + SLOT[100];
}
#endif
#ifdef HAVE_P2V2
static unsigned long long v2_join_only(const uint8_t *s, size_t n) { return (unsigned long long)join_v2(s, n) + J2[100]; }
#endif

#ifdef HAVE_P2V2
static unsigned long long v2_probe_only(const uint8_t *s, size_t n)
{
    long m = join_v2(s, n);
    memset(J2 + m, 0x7e, 128);
    unsigned long long c = 0;
    for (int p = 1; p < 1597; p++) c += (unsigned long long)probe_v2(p);
    return c;
}
#endif

#ifndef BENCH_NO_MAIN   /* bench/ includes this file for its solvers */
int main(int argc, char **argv)
{
    const char *path = argc > 1 ? argv[1] : "04/input.txt";
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); return 1; }
    static uint8_t data[MAXN + 512] __attribute__((aligned(64)));
    size_t n = fread(data, 1, MAXN, f);
    fclose(f);
    init_tables();
    init_v2();

    struct { const char *name; solver f, ref; } S[] = {
        { "part 1 ref (04/day04.c)", p1_ref, p1_ref },
        { "part 1 swar (8 cells/word)", p1_swar, p1_ref },
#if defined(__aarch64__) || defined(__SSE2__)
#if defined(__aarch64__)
        { "part 1 simd (NEON, 2 lines)", p1_simd, p1_ref },
#else
        { "part 1 simd (SSE2, 2 lines)", p1_simd, p1_ref },
#endif
#endif
#ifdef GROUP
        { "part 1 v2 (column-major)", p1_v2, p1_ref },
#endif
#ifdef D4ASM
        { "part 1 asm", p1_asm, p1_ref },
#endif
        { "part 2 ref (04/day04.c)", p2_ref, p2_ref },
        { "part 2 scan (early exit)", p2_scan, p2_ref },
#if defined(__aarch64__)
        { "part 2 simd (NEON, 16 cells)", p2_simd, p2_ref },
        { "part 2 probe + simd (NEON)", p2_probe, p2_ref },
#elif defined(__SSE2__)
        { "part 2 simd (SSE2, 16 cells)", p2_simd, p2_ref },
        { "part 2 probe + simd (SSE2)", p2_probe, p2_ref },
#else
        { "part 2 probe + scan", p2_probe, p2_ref },
#endif
#ifdef HAVE_P2V2
        { "part 2 v2 (probe 64, max/min)", p2_v2, p2_ref },
#endif
#ifdef D4ASM
        { "part 2 asm", p2_asm, p2_ref },
#endif
    };
    int ns = (int)(sizeof S / sizeof S[0]);
    printf("answers: part 1 %llu, part 2 %llu\n", p1_ref(data, n), p2_ref(data, n));
    for (int i = 0; i < ns; i++)
        if (S[i].f != S[i].ref && (!check(S[i].name, S[i].f, S[i].ref, data, n) || !test_random(S[i].name, S[i].f, S[i].ref)))
            return 1;
    printf("tests: every version agrees with ref on the input and 600 random documents\n");
    if (argc > 2 && strcmp(argv[2], "--exhaustive") == 0) {
        /* every line of 1..8 cells over r o y g b v ?, alone (with and without its newline), for each version:
           5,764,801 lines of 8 cells and 960,800 shorter ones */
        static uint8_t one[64 + 512];
        unsigned long long lines = 0;
        for (int len = 1; len <= 8; len++) {
            long total = 1;
            for (int i = 0; i < len; i++) total *= 7;
            for (long code = 0; code < total; code++) {
                long c = code;
                for (int i = 0; i < len; i++) { one[i] = (uint8_t)COL[c % 7]; c /= 7; }
                for (int nlf = 0; nlf < 2; nlf++) {
                    size_t n1 = (size_t)len + (size_t)nlf;
                    one[len] = nlf ? '\n' : 0;
                    memset(one + n1, 0, 256);
                    for (int i = 0; i < ns; i++) {
                        if (S[i].f == S[i].ref || S[i].ref != p1_ref && S[i].ref != p2_ref) continue;
                        if (S[i].f(one, n1) != S[i].ref(one, n1)) {
                            printf("exhaustive: %s differs on the line %.*s\n", S[i].name, len, (const char *)one);
                            return 1;
                        }
                    }
                }
                lines++;
            }
        }
        printf("exhaustive: every version agrees with ref on all %llu lines of 1..8 cells (part 1 and part 2), "
               "with and without a newline\n", lines);
        return 0;
    }
#ifdef COUNT
    trips_p1 = trips_p2 = trips_p2s = 0;
    p1_swar(data, n);
    printf("trips: part 1 swar %llu lines", trips_p1);
    trips_p1 = 0; p1_simd(data, n);
    printf(", simd %llu pairs", trips_p1);
    trips_p2s = 0; p2_scan(data, n);
    printf("; part 2 scan %llu cell steps", trips_p2s);
    trips_p2 = trips_p2s = 0; p2_simd(data, n);
    printf(", simd %llu chunks + %llu scalar steps (p < 16)", trips_p2, trips_p2s);
    trips_p2 = trips_p2s = trips_probe = trips_probe_loop = 0; p2_probe(data, n);
    printf("; probe %llu probe steps (%llu in the loop), %llu chunks, %llu scalar steps\n", trips_probe,
           trips_probe_loop, trips_p2, trips_p2s);
    return 0;
#endif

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
    double t = time_solver(lines_only);
#ifdef GROUP
    t = time_solver(v2_pos_only); printf("%-30s %12.0f %12.0f\n", "  v2: line ends (split_pos)", t, t * ghz);
    t = time_solver(v2_slots_only); printf("%-30s %12.0f %12.0f\n", "  v2: + slots (split_slots)", t, t * ghz);
#endif
#ifdef HAVE_P2V2
    t = time_solver(v2_probe_only); printf("%-30s %12.0f %12.0f\n", "  v2: join + probes", t, t * ghz);
    t = time_solver(v2_join_only); printf("%-30s %12.0f %12.0f\n", "  v2: join", t, t * ghz);
#endif
    t = time_solver(lines_only);
    printf("%-30s %12.0f %12.0f\n", "  reading the lines alone", t, t * ghz);
    return 0;
}
#endif
