/* Day 6 (Obscured Airfield): fast versions of both parts, tests and timing.
   AI-assisted (Claude), human review required.

   ref  06/day06.c: part 1 searches breadth-first from every light (the light whose farthest light is
        nearest); part 2 lays the grid out with two searches from corners and solves for the placement.
   v1   one pass over the text, byte by byte, into a table of up to 4 neighbours per light; then walks in
        the grid instead of searches:
          * a corner A is a light with 2 wires; walking the boundary (lights with fewer than 4 wires) from A
            gives the side n and the cell of every boundary light;
          * part 1: the diagonal from A. Cell (k+1, k+1) is the common neighbour of (k, k+1) and (k+1, k)
            other than (k, k); n / 2 steps reach the middle;
          * part 2: from each anchor and the target, a straight walk to the boundary. The straight step from
            prev -> cur is the neighbour of cur that shares no neighbour with prev except cur. The boundary
            light reached, and the number of steps, give the cell; then the 2 x 2 solve of 06/day06.c.
   v2   the same walks; the text is read 8 bytes at a time. Digits are the bytes with bit 4 set, so the
        token ends are a mask; each token is one 4-byte load, xor '0', a mask that keeps its digits, and two
        multiplies (SWAR). Whether it starts a line or adds a wire is decided without branches.

       cc -O3 -std=c11 -o day06_fast 06/perf/day06_fast.c && ./day06_fast 06/input.txt
*/
#ifndef __APPLE__
#define _POSIX_C_SOURCE 200809L              /* clock_gettime under -std=c11 (macOS has it anyway) */
#endif
#define main day06_ref_main
#include "../day06.c"
#undef main

#include <stdint.h>
#include <time.h>
#if defined(__AVX512BW__)
#include <immintrin.h>
#elif defined(__aarch64__)
#include <arm_neon.h>
#endif
#ifdef __APPLE__
#include <libproc.h>
#include <unistd.h>
#endif

#define NID 10000                     /* light ids are at most 4 digits */
#ifndef XWIRE
#define XWIRE 2                       /* x86 wire step: 0 shifts, 1 wv << 16 as imul (port 1), 2 also no select on
                                         the listed path (chain 2 cycles, not 3) */
#endif
#ifndef WIRE
#define WIRE 4                        /* aarch64 wire step: 0 shift and mask, 1 extr + selects, 2 extr + forced csel,
                                         3 extr + mask table, two tokens per trip, 4 the same in asm */
#endif

typedef struct { int mid; long x, y; } answer;

static const int AL[3] = {1, 2, 3};
static long AX[3] = {47, 29, 56}, AY[3] = {30, 59, 35};
static int TARGET = 2026;

/* ---------------------------------------------------------------- the table of neighbours */

/* The neighbours of light x: up to four 16-bit fields of W[x], newest lowest, 0xffff where empty. A wire is
   added by shifting it in: W[x] = W[x] << 16 | y. No count is read to find the slot, so no store waits for
   a load of a count (a store whose address comes from a load makes the core hold back later loads). */
static uint64_t W[NID];
#define NB(x, k) ((unsigned)(W[x] >> (16 * (k))) & 0xffff)

static inline unsigned degw(unsigned x)
{
    uint64_t f = W[x] ^ ~0ull;                                     /* empty fields become 0 */
    uint64_t t = ((f & 0x7fff7fff7fff7fffull) + 0x7fff7fff7fff7fffull) | f;
    return (unsigned)__builtin_popcountll(t & 0x8000800080008000ull);
}

#ifdef COUNT
static long c_bytes, c_tokens, c_diag, c_bound, c_straight;
#define CNT(x) (x++)
#else
#define CNT(x) ((void)0)
#endif

/* v1: byte by byte. */
static inline void addwire(unsigned a, unsigned b)
{
    W[a] = W[a] << 16 | b;
    W[b] = W[b] << 16 | a;
}

static unsigned FIRST;                 /* some light: the first line's owner */
static void parse_v1(const char *s, size_t len)
{
    memset(W, 0xff, sizeof W);
    FIRST = 0;
    unsigned owner = 0, val = 0;
    int start = 1;                    /* the token starts a line */
    for (size_t i = 0; i < len; i++) {
        unsigned c = (unsigned char)s[i];
        CNT(c_bytes);
        if (c - '0' < 10) { val = val * 10 + (c - '0'); continue; }
        if (c == '-') { owner = val; FIRST = FIRST ? FIRST : val; }
        else if (!start) addwire(owner, val);        /* ',' or '\n' after a listed light */
        start = c == '\n';
        val = 0;
    }
    if (!start && len && (unsigned char)s[len - 1] - '0' < 10) addwire(owner, val);   /* no final newline */
}

/* v2: 8 bytes at a time. The text is copied into BUF after PAD newlines, with a final newline and at least
   160 more after it (the passes read whole 64-byte blocks, and the block before and after). */
#define PAD 64
static unsigned char BUF[1 << 16] __attribute__((aligned(64)));
static size_t buf_len;

/* Needs len <= sizeof BUF - PAD - 193 (65,279 bytes): PAD bytes before, a newline added, 192 after. */
static void load_text(const char *s, size_t len)
{
    memset(BUF, '\n', PAD);
    memcpy(BUF + PAD, s, len);
    if (len == 0 || s[len - 1] != '\n') BUF[PAD + len++] = '\n';
    memset(BUF + PAD + len, '\n', 192);
    buf_len = len;
}

/* __builtin_memcpy: inlined even where _FORTIFY_SOURCE turns memcpy into a checked call */
static inline uint64_t ld64(const unsigned char *p) { uint64_t v; __builtin_memcpy(&v, p, 8); return v; }
static inline uint32_t ld32(const unsigned char *p) { uint32_t v; __builtin_memcpy(&v, p, 4); return v; }
static inline void st64(void *p, uint64_t v) { __builtin_memcpy(p, &v, 8); }

/* The value of the token whose last digit is at p (1 to 4 digits; the byte before them is not a digit). */
static inline unsigned token_value(const unsigned char *p)
{
    uint32_t w = ld32(p - 3);
    uint32_t nd = ~w & 0x10101010u;                       /* non-digit bytes */
    int lz = __builtin_clzll((uint64_t)nd << 1 | 1) - 31;    /* clz of nd, 32 when nd = 0: no branch */
    uint32_t keep = 0xffffffffu << (((31 - lz) | 7) + 1); /* the bytes above the last non-digit */
    uint32_t v = (w ^ 0x30303030u) & keep;                /* the digits, leading zeros below */
    v = (v * 10 + (v >> 8)) & 0x00ff00ffu;                /* two 2-digit numbers */
    return (v * 0x640001u) >> 16 & 0xffff;                /* 100 * high pair + low pair */
}

/* The token ends of each 8 bytes, as positions: TAB[m] holds the set bits of m (at most 4: a token end is
   followed by a non-digit). */
static uint16_t ENDS[1 << 15] __attribute__((aligned(64)));
static uint64_t TAB[256];
static void init_tab(void)
{
    for (int m = 0; m < 256; m++) {
        uint64_t t = 0; int k = 0;
        for (int i = 0; i < 8; i++) if (m >> i & 1) { if (k < 4) t |= (uint64_t)i << (16 * k); k++; }   /* m from text has <= 4 */
        TAB[m] = t;
    }
}

/* Pass 1: the positions of the token ends, 8 bytes at a time, without branches. Returns how many. The masks
   of 64 bytes are all computed before any of their 8 stores: a store whose address comes from loaded data
   holds back later loads until its address is known, so the loads go first. */
__attribute__((noinline)) static size_t token_ends(void)
{
    const unsigned char *b = BUF + PAD;
    uint16_t *out = ENDS;
    for (size_t i = 0; i < buf_len; i += 64) {
        uint64_t pos[8];
        unsigned cnt[8];
        for (int j = 0; j < 8; j++) {
            uint64_t w = ld64(b + i + 8 * j), wn = ld64(b + i + 8 * j + 1);
            uint64_t e = (w & ~wn) >> 4 & 0x0101010101010101ull;      /* bit 0 of each end byte */
            unsigned m = (unsigned)((e * 0x0102040810204080ull) >> 56); /* one bit per byte */
            pos[j] = TAB[m] + (uint64_t)(i + 8 * j) * 0x0001000100010001ull;  /* 4 positions, extra ones junk */
            cnt[j] = (unsigned)__builtin_popcount(m);
        }
        for (int j = 0; j < 8; j++) { st64(out, pos[j]); out += cnt[j]; }
    }
    return (size_t)(out - ENDS);
}

/* Pass 2: the tokens in order. A token after '-' or ',' is a listed light: wire it to the owner. A token
   followed by '-' starts a line and becomes the owner; its word is kept in a register while its line lasts.
   A token after a newline and before a newline is a light with a line of its own and no list. */
static void parse_v2(void)
{
    memset(W, 0xff, sizeof W);
    size_t nt = token_ends();
    const unsigned char *b = BUF + PAD;
    FIRST = token_value(b + ENDS[0]);
    unsigned owner = 0, before = '\n';
    uint64_t ow = W[0];
    for (size_t t = 0; t < nt; t++) {
        const unsigned char *p = b + ENDS[t];
        unsigned val = token_value(p), after = p[1];
        CNT(c_tokens);
        unsigned item = before != '\n', isnew = after == '-';
        W[owner] = ow;                                     /* before reading W[val]: val may be that owner */
        uint64_t wv = W[val];
        ow = isnew ? wv : ow;
        owner = isnew ? val : owner;
        ow = item ? ow << 16 | val : ow;
        W[val] = item ? wv << 16 | owner : wv;
        before = after;
    }
    W[owner] = ow;
}

/* v3: the same passes, split so that the per-token work is in vector lanes.
   (a) token ends, as in v2; (b) for each token one 8-byte load from 3 bytes before its last digit: bytes
   0..3 hold the digits (and what comes before them), byte 4 the character after; (c) in vector lanes, the
   value (keep the digit bytes above the last non-digit, then pairs and the 4-digit number) and the largest
   id; (d) clear the words of ids up to the largest only; (e) the wires, as in v2. */
static uint64_t WIN[1 << 14] __attribute__((aligned(64)));
static uint16_t VAL[1 << 14] __attribute__((aligned(64)));
#ifndef S5
#define S5 2                          /* scan512: 1 smear and masked max (as first measured), 2 the port-cut version */
#endif
#if defined(__AVX512VBMI2__) && S5 == 2
static uint32_t VAL32[1 << 14] __attribute__((aligned(64)));   /* scan512's values, 32 bits: no vpmovdw */
#define WVAL VAL32
#else
#define WVAL VAL
#endif
static uint8_t AFT[1 << 14] __attribute__((aligned(64)));
#if defined(__aarch64__) && (WIRE == 3 || WIRE == 4)
static const uint64_t MSK[256] = {[0 ... '\n' - 1] = ~0ull, ['\n' + 1 ... 255] = ~0ull};   /* listed next unless after a newline */
#endif

/* One window's value: as token_value, without a count of leading zeros: the non-digit bytes are smeared
   down to byte 0, and y * 255 = (y << 8) - y turns their bit 0 into whole bytes. */
static inline unsigned window_value(uint32_t w)
{
    uint32_t x = ~w & 0x10101010u;
    x |= x >> 8; x |= x >> 16;
    uint32_t y = x >> 4, clear = (y << 8) - y;
    uint32_t v = (w ^ 0x30303030u) & ~clear;
    v = (v * 10 + (v >> 8)) & 0x00ff00ffu;
    return (v * 0x640001u) >> 16 & 0xffff;
}

#if defined(__AVX512BW__) && defined(__AVX512CD__) && S5 == 2
/* The digit bytes of 16 windows, in 5 operations instead of 9: digits + 0x50 have bit 7 set and separators
   (and padding) do not; the highest separator's bit 7 is at 8k + 7, so lzcnt = 24 - 8k, and all-ones >> lzcnt
   covers bytes 0..k exactly (a shift by 32, no separator, gives 0). Then (w ^ '0') & ~clear in one ternlog. */
static inline __m512i digits512(__m512i w)
{
    const __m512i c50 = _mm512_set1_epi8(0x50), c80 = _mm512_set1_epi8((char)0x80), c30 = _mm512_set1_epi8(0x30);
    __m512i m = _mm512_andnot_si512(_mm512_add_epi8(w, c50), c80);
    __m512i clr = _mm512_srlv_epi32(_mm512_set1_epi32(-1), _mm512_lzcnt_epi32(m));
    return _mm512_ternarylogic_epi32(w, c30, clr, 0x14);
}
#elif defined(__AVX512BW__)
static inline __m512i digits512(__m512i w)
{
    const __m512i c30 = _mm512_set1_epi32(0x30303030), c10 = _mm512_set1_epi32(0x10101010);
    __m512i x = _mm512_andnot_si512(w, c10);
    x = _mm512_or_si512(x, _mm512_srli_epi32(x, 8));
    x = _mm512_or_si512(x, _mm512_srli_epi32(x, 16));
    __m512i y = _mm512_srli_epi32(x, 4), clr = _mm512_sub_epi32(_mm512_slli_epi32(y, 8), y);
    return _mm512_andnot_si512(clr, _mm512_xor_si512(w, c30));
}
#endif

__attribute__((noinline)) static unsigned convert(size_t nt)
{
    size_t t = 0;
    unsigned maxid = 0;
#if defined(__AVX512BW__)
    const __m512i m1 = _mm512_set1_epi32(0x010A010A), m2 = _mm512_set1_epi32(0x00010064);
    const __m512i lo = _mm512_setr_epi32(0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
    const __m512i hi = _mm512_setr_epi32(1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31);
    __m512i mx = _mm512_setzero_si512();
    for (; t + 16 <= nt; t += 16) {
        __m512i a = _mm512_loadu_si512(WIN + t), b = _mm512_loadu_si512(WIN + t + 8);
        __m512i w = _mm512_permutex2var_epi32(a, lo, b), af = _mm512_permutex2var_epi32(a, hi, b);
        __m512i v = _mm512_madd_epi16(_mm512_maddubs_epi16(digits512(w), m1), m2);   /* pairs, then 100 * pair + pair */
        mx = _mm512_max_epu32(mx, v);
        _mm256_storeu_si256((__m256i *)(VAL + t), _mm512_cvtepi32_epi16(v));
        _mm_storeu_si128((__m128i *)(AFT + t), _mm512_cvtepi32_epi8(af));
    }
    maxid = _mm512_reduce_max_epu32(mx);
#elif defined(__aarch64__)
    const uint32x4_t c30 = vdupq_n_u32(0x30303030), c10 = vdupq_n_u32(0x10101010), cm = vdupq_n_u32(0x00ff00ff);
    uint32x4_t mx = vdupq_n_u32(0);
    for (; t + 8 <= nt; t += 8) {
        uint32x4x2_t p = vld2q_u32((const uint32_t *)(WIN + t)), q = vld2q_u32((const uint32_t *)(WIN + t + 4));
        uint32x4_t r[2];
        for (int h = 0; h < 2; h++) {
            uint32x4_t w = h ? q.val[0] : p.val[0];
            uint32x4_t x = vbicq_u32(c10, w);
            x = vorrq_u32(x, vshrq_n_u32(x, 8));
            x = vorrq_u32(x, vshrq_n_u32(x, 16));
            uint32x4_t y = vshrq_n_u32(x, 4), clr = vsubq_u32(vshlq_n_u32(y, 8), y);
            uint32x4_t v = vbicq_u32(veorq_u32(w, c30), clr);
            v = vandq_u32(vmlaq_n_u32(vshrq_n_u32(v, 8), v, 10), cm);
            r[h] = vshrq_n_u32(vmulq_n_u32(v, 0x640001), 16);
            mx = vmaxq_u32(mx, r[h]);
        }
        vst1q_u16(VAL + t, vcombine_u16(vmovn_u32(r[0]), vmovn_u32(r[1])));
        uint16x8_t af = vcombine_u16(vmovn_u32(p.val[1]), vmovn_u32(q.val[1]));
        vst1_u8(AFT + t, vmovn_u16(af));
    }
    maxid = vmaxvq_u32(mx);
#endif
    for (; t < nt; t++) {
        unsigned v = window_value((uint32_t)WIN[t]);
        VAL[t] = (uint16_t)v; AFT[t] = (uint8_t)(WIN[t] >> 32);
        maxid = v > maxid ? v : maxid;
    }
    return maxid;
}

#if defined(__AVX512VBMI2__)
/* (a)-(c) in one pass on AVX-512 (VBMI2), 64 bytes per step: the token ends are a mask (digit and next not a
   digit); vpcompressb packs their offsets; vpermb repeats each offset 4 times and vpermi2b picks the 4-byte
   window ending there from the 128 bytes before and in the block (and the byte after, from the block and the
   next); the lanes then convert as in convert(). Up to 32 tokens per block (an end is followed by a
   non-digit), so two groups of 16. Returns the number of tokens; sets *maxid. */
__attribute__((noinline)) static size_t scan512(unsigned *maxid)
{
    const unsigned char *b = BUF + PAD;
    const __m512i c10b = _mm512_set1_epi8(0x10), iota = _mm512_set_epi8(
        63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36,
        35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8,
        7, 6, 5, 4, 3, 2, 1, 0);
    const __m512i rep0 = _mm512_set_epi32(0x0f0f0f0f, 0x0e0e0e0e, 0x0d0d0d0d, 0x0c0c0c0c, 0x0b0b0b0b, 0x0a0a0a0a,
        0x09090909, 0x08080808, 0x07070707, 0x06060606, 0x05050505, 0x04040404, 0x03030303, 0x02020202, 0x01010101, 0);
    const __m512i rep1 = _mm512_add_epi8(rep0, _mm512_set1_epi8(16));
    const __m512i woff = _mm512_set1_epi32(0x403f3e3d);              /* 64 + offset - 3 .. 64 + offset */
    const __m512i one = _mm512_set1_epi8(1);
#if S5 != 2
    const __m512i c30 = _mm512_set1_epi32(0x30303030), c10 = _mm512_set1_epi32(0x10101010);
#endif
    const __m512i m1 = _mm512_set1_epi32(0x010A010A), m2 = _mm512_set1_epi32(0x00010064);
    __m512i mx = _mm512_setzero_si512();
    size_t out = 0;
    for (size_t i = 0; i < buf_len; i += 64) {
        __m512i prev = _mm512_loadu_si512(b + i - 64), cur = _mm512_loadu_si512(b + i);
        __m512i nxt1 = _mm512_loadu_si512(b + i + 1), next = _mm512_loadu_si512(b + i + 64);
        __mmask64 e = _mm512_test_epi8_mask(cur, c10b) & ~_mm512_test_epi8_mask(nxt1, c10b);
        unsigned cnt = (unsigned)__builtin_popcountll(e);
        __m512i off = _mm512_maskz_compress_epi8(e, iota);              /* offsets of the ends, packed */
        _mm256_storeu_si256((__m256i *)(AFT + out),
                            _mm512_castsi512_si256(_mm512_permutex2var_epi8(cur, _mm512_add_epi8(off, one), next)));
        for (int h = 0; h < 2; h++) {
            __m512i idx = _mm512_add_epi8(_mm512_permutexvar_epi8(h ? rep1 : rep0, off), woff);
            __m512i w = _mm512_permutex2var_epi8(prev, idx, cur);       /* 16 windows */
#if S5 == 2
            /* The port cut (costkit flowcut, data/ports_xeon.json) put this loop on ports 0 and 5 together (48
               vector uops per 64 bytes). This form takes 18 away: the 5-op digits512, 32-bit stores instead of
               vpmovdw (2 uops on port 5 each), and an unmasked max with no kmov to port 5: a lane past the
               last end holds the window ending at byte 0 of the block, a prefix of a real token, never larger
               than the largest id. */
            __m512i v = _mm512_madd_epi16(_mm512_maddubs_epi16(digits512(w), m1), m2);
            mx = _mm512_max_epu32(mx, v);
            _mm512_storeu_si512((void *)(VAL32 + out + 16 * h), v);
#else
            __m512i x = _mm512_andnot_si512(w, c10);
            x = _mm512_or_si512(x, _mm512_srli_epi32(x, 8));
            x = _mm512_or_si512(x, _mm512_srli_epi32(x, 16));
            __m512i y = _mm512_srli_epi32(x, 4), clr = _mm512_sub_epi32(_mm512_slli_epi32(y, 8), y);
            __m512i v = _mm512_andnot_si512(clr, _mm512_xor_si512(w, c30));
            v = _mm512_madd_epi16(_mm512_maddubs_epi16(v, m1), m2);
            unsigned live = cnt > 16u * (unsigned)h ? cnt - 16u * (unsigned)h : 0;
            __mmask16 lm = (__mmask16)(live >= 16 ? 0xffff : (1u << live) - 1);
            mx = _mm512_mask_max_epu32(mx, lm, mx, v);
            _mm256_storeu_si256((__m256i *)(VAL + out + 16 * h), _mm512_cvtepi32_epi16(v));
#endif
        }
        out += cnt;
    }
    *maxid = _mm512_reduce_max_epu32(mx);
    return out;
}
#endif

/* (e) the wires, as in v2 (the owner's word in a register while its line lasts). */
__attribute__((noinline)) static void parse_v3(void)
{
#if defined(__AVX512VBMI2__)
    unsigned maxid;
    size_t nt = scan512(&maxid);
#else
    size_t nt = token_ends();
    const unsigned char *b = BUF + PAD;
    for (size_t t = 0; t < nt; t++) {
        WIN[t] = ld64(b + ENDS[t] - 3);
        __asm__("" : "+r"(t));                     /* keeps gcc from making this a gather (slow) */
    }
    unsigned maxid = convert(nt);
#endif
    memset(W, 0xff, (maxid + 1) * sizeof W[0]);
    FIRST = WVAL[0];
    unsigned owner = 0, before = '\n';
    uint64_t ow = W[0];
#if defined(__aarch64__) && (WIRE == 3 || WIRE == 4)
    /* The port model (costkit flowcut, M2) has this loop on the two units that run selects and shifted
       operands (5 csel per token, 2.5 cycles) with issue just behind (19 instructions, 2.4 cycles). Two of
       the selects only made 0 / all-ones and 0 / 16 from `before`: here one load from a table (the load
       pipes have room) gives the mask, and an and gives the shift. Two tokens per trip take away the copy
       of `before` and half the loop control. */
    {
        size_t t = 0;
        uint64_t m = 0;
#define WSTEP(T) do { \
            unsigned val = WVAL[T], after = AFT[T]; \
            CNT(c_tokens); \
            W[owner] = ow; \
            uint64_t wv = W[val], e, valh = (uint64_t)val << 48; \
            __asm__("extr %0, %1, %2, #48" : "=r"(e) : "r"(ow), "r"(valh)); \
            int isnew = after == '-'; \
            uint64_t alt = isnew ? wv : ow; \
            owner = isnew ? val : owner; \
            ow = m ? e : alt; \
            W[val] = wv << (m & 16) | (owner & m); \
            m = MSK[after]; \
        } while (0)
#if WIRE == 4
        /* The same step written out: clang moved the mask back to a compare and spent address arithmetic
           (21.5 instructions a token). Here 16 a token plus the loop control per two: `ands` makes the shift
           and the flags for the last select in one, so 3 selects (1.5 cycles on their two units) and 17
           instructions (2.1 cycles at 8 a cycle). */
        size_t np = nt / 2;
        if (np) {
            const uint16_t *pv = WVAL;
            const uint8_t *pa = AFT;
            uint64_t own = owner, V, A, wv, h, e, alt, sh, x, y;
#define WASM \
            "ldrh %w[V], [%[pv]], #2\n\t" \
            "ldrb %w[A], [%[pa]], #1\n\t" \
            "str  %[ow], [%[W], %[own], lsl #3]\n\t" \
            "ldr  %[wv], [%[W], %[V], lsl #3]\n\t" \
            "lsl  %[h], %[V], #48\n\t" \
            "extr %[e], %[ow], %[h], #48\n\t" \
            "cmp  %w[A], #0x2d\n\t" \
            "csel %[own], %[V], %[own], eq\n\t" \
            "csel %[alt], %[wv], %[ow], eq\n\t" \
            "ands %[sh], %[m], #16\n\t" \
            "csel %[ow], %[e], %[alt], ne\n\t" \
            "lsl  %[x], %[wv], %[sh]\n\t" \
            "and  %[y], %[own], %[m]\n\t" \
            "orr  %[x], %[x], %[y]\n\t" \
            "str  %[x], [%[W], %[V], lsl #3]\n\t" \
            "ldr  %[m], [%[MSK], %[A], lsl #3]\n\t"
            __asm__ volatile(
                "1:\n\t" WASM WASM
                "subs %[np], %[np], #1\n\t"
                "b.ne 1b\n\t"
                : [pv] "+r"(pv), [pa] "+r"(pa), [ow] "+r"(ow), [own] "+r"(own), [m] "+r"(m), [np] "+r"(np),
                  [V] "=&r"(V), [A] "=&r"(A), [wv] "=&r"(wv), [h] "=&r"(h), [e] "=&r"(e), [alt] "=&r"(alt),
                  [sh] "=&r"(sh), [x] "=&r"(x), [y] "=&r"(y)
                : [W] "r"(W), [MSK] "r"(MSK)
                : "cc", "memory");
#undef WASM
            owner = (unsigned)own;
            t = nt & ~(size_t)1;
#ifdef COUNT
            c_tokens += (long)t;
#endif
        }
#else
        for (; t + 2 <= nt; t += 2) { WSTEP(t); WSTEP(t + 1); }
#endif
        for (; t < nt; t++) WSTEP(t);
#undef WSTEP
        (void)before;
        W[owner] = ow;
        return;
    }
#endif
    for (size_t t = 0; t < nt; t++) {
        unsigned val = WVAL[t], after = AFT[t];
        CNT(c_tokens);
        unsigned item = before != '\n', isnew = after == '-';
        W[owner] = ow;
        uint64_t wv = W[val];
#if defined(__aarch64__)
        /* `item` as a shift (16 or 0) and a mask, not a select: a listed light shifts in, another token shifts
           by 0 and adds 0. That leaves two selects per token (the M2 starts at most two selects or
           shifted-operand ops per cycle). */
#if WIRE == 1 || WIRE == 2
        /* extr: ow << 16 | val in one instruction, from val << 48 made off the chain; the other choice,
           isnew ? wv : ow, is made beside it, so the chain is extr (or the select) then one select, two steps
           instead of three. Natively 4% faster than WIRE 0 (36,304 against 37,815 cycles, part 1): the loop
           is also held by the selects (at most two per cycle), so the shorter chain gives less than its
           1 cycle per token. Forcing the last select (WIRE 2) was slower: clang adds a compare. */
        uint64_t e, valh = (uint64_t)val << 48;
        __asm__("extr %0, %1, %2, #48" : "=r"(e) : "r"(ow), "r"(valh));
        uint64_t alt = isnew ? wv : ow;
        owner = isnew ? val : owner;
#if WIRE == 1
        ow = item ? e : alt;
#else
        __asm__("cmp %w2, #0\n\tcsel %0, %1, %3, ne" : "=r"(ow) : "r"(e), "r"(item), "r"(alt) : "cc");
#endif
        unsigned sh = 16 * item;
        W[val] = wv << sh | (owner & -(uint64_t)item);
#else
        unsigned sh = 16 * item;
        uint64_t im = -(uint64_t)item;
        uint64_t ow2 = ow << sh | (val & im);
        ow = isnew ? wv : ow2;
        owner = isnew ? val : owner;
        W[val] = wv << sh | (owner & im);
#endif
#else
#if XWIRE == 2
        /* costkit modsched (exact modulo scheduling) found the listed-token path held by its chain, 3 cycles
           (the select on isnew, then shift, or), above the ports' 2.5. A listed token is never followed by
           '-' (only a line's first token is), so on that path the select does nothing: take it out, and the
           chain is shift, or. The M2 asm loop relies on the same fact (06/perf/check/wire_equiv.py). */
        if (item) {
            ow = ow << 16 | val;
            uint64_t wvs = wv;
            __asm__("imul $65536, %0, %0" : "+r"(wvs));
            W[val] = wvs | owner;
        } else {
            ow = isnew ? wv : ow;
            owner = isnew ? val : owner;
            W[val] = wv;
        }
#else
        /* gcc branches on `item` here, which measured faster on the Xeon than the shift and mask above or
           than forced selects: the branch takes the select out of the chain from token to token. */
        ow = isnew ? wv : ow;
        owner = isnew ? val : owner;
        ow = item ? ow << 16 | val : ow;
#if XWIRE == 1
        /* wv << 16 as a multiply: the port model's minimum cut (costkit flowcut) puts this loop on ports 0
           and 6 (shifts, selects, branches); imul runs on port 1, and wv is off the token-to-token chain. */
        uint64_t wvs = wv;
        __asm__("imul $65536, %0, %0" : "+r"(wvs));
        W[val] = item ? wvs | owner : wv;
#else
        W[val] = item ? wv << 16 | owner : wv;
#endif
#endif
#endif
        before = after;
    }
    W[owner] = ow;
}

/* ---------------------------------------------------------------- walks */

static inline int has(unsigned x, unsigned y)          /* y is a neighbour of x */
{
    uint64_t f = W[x] ^ (y * 0x0001000100010001ull);    /* a zero field where y is */
    return ((f - 0x0001000100010001ull) & ~f & 0x8000800080008000ull) != 0;
}

/* The straight step prev -> cur -> next: the neighbour of cur, not prev, sharing no neighbour with prev
   other than cur. */
static inline unsigned straight(unsigned prev, unsigned cur)
{
    CNT(c_straight);
    unsigned dc = degw(cur), dp = degw(prev);
    for (unsigned k = 0; k < dc; k++) {
        unsigned c = NB(cur, k);
        if (c == prev) continue;
        int side = 0;
        for (unsigned j = 0; j < dp; j++) {
            unsigned w = NB(prev, j);
            side |= w != cur && has(w, c);
        }
        if (!side) return c;
    }
    return prev;   /* not reached in a grid */
}

/* The common neighbour of r and d other than p. */
static inline unsigned common(unsigned r, unsigned d, unsigned p)
{
    unsigned dr = degw(r);
    for (unsigned k = 0; k < dr; k++) {
        unsigned c = NB(r, k);
        if (c != p && has(d, c)) return c;
    }
    return p;
}

static int16_t brow[NID], bcol[NID];   /* cell of each boundary light, for the current layout */

/* A corner, and the boundary walk from it: the side n, and the cells of the boundary lights (only lights
   with fewer than 4 wires are looked up). The corner is found by walking: from a light straight to the
   boundary, then along it (lights with fewer than 4 wires) to a light with 2. Part 1 needs only n: one
   side (sides = 1); part 2 labels all four. Returns n, or 0. */
static int boundary(unsigned *corner, unsigned *right, unsigned *down, int sides)
{
    unsigned x = FIRST;
    if (W[x] == ~0ull) return 0;
    if (degw(x) == 4) {
        unsigned prev = x, cur = NB(x, 0);
        while (degw(cur) == 4) { unsigned nx = straight(prev, cur); prev = cur; cur = nx; }
        x = cur;
    }
    unsigned prev = x;
    while (degw(x) != 2) {
        CNT(c_bound);
        unsigned nx = prev;
        for (unsigned k = 0, d = degw(x); k < d; k++) {
            unsigned y = NB(x, k);
            if (y != prev && degw(y) < 4) { nx = y; break; }
        }
        prev = x; x = nx;
    }
    unsigned A = x;
    /* walk: along row 0 (towards NB(A, 0)), then down column n-1, row n-1 back, column 0 up */
    prev = A;
    unsigned cur = NB(A, 0);
    int n = 1, r = 0, c = 0, dr = 0, dc = 1, side = 0;
    brow[A] = 0; bcol[A] = 0;
    for (;;) {
        CNT(c_bound);
        r += dr; c += dc;
        brow[cur] = (int16_t)r; bcol[cur] = (int16_t)c;
        if (side == 0) n++;
        if (degw(cur) == 2) {                        /* a corner: turn */
            if (++side == sides) break;
            int t = dr; dr = dc; dc = -t;           /* right, down, left, up */
        }
        unsigned nx = prev;
        for (unsigned k = 0, d = degw(cur); k < d; k++) {
            unsigned y = NB(cur, k);
            if (y != prev && degw(y) < 4) { nx = y; break; }
        }
        prev = cur; cur = nx;
    }
    *corner = A; *right = NB(A, 0); *down = NB(A, 1);
    return n;
}

/* Part 1: the diagonal from the corner. */
static unsigned middle(unsigned A, unsigned r, unsigned d, int n)
{
    unsigned p = A;
    for (int k = 0; k < n / 2; k++) {
        CNT(c_diag);
        unsigned q = common(r, d, p);
        /* (k, k+1) and (k+1, k) -> (k+1, k+2) and (k+2, k+1): the neighbours of q other than r and d; the
           one next to a neighbour of r (other than p and q) is the right one */
        unsigned c1 = NID, c2 = NID;
        for (unsigned j = 0, dq = degw(q); j < dq; j++) {
            unsigned y = NB(q, j);
            if (y == r || y == d) continue;
            if (c1 == NID) c1 = y; else c2 = y;
        }
        int c1right = 0;
        for (unsigned j = 0, dr = degw(r); j < dr; j++) {
            unsigned w = NB(r, j);
            if (w != p && w != q && c1 != NID && has(w, c1)) c1right = 1;
        }
        p = q;
        if (k + 1 < n / 2) { r = c1right ? c1 : c2; d = c1right ? c2 : c1; }
    }
    return p;
}

/* The cell of light x: a straight walk to the boundary. */
static void cell(unsigned x, int n, int *row, int *col)
{
    if (degw(x) < 4) { *row = brow[x]; *col = bcol[x]; return; }
    unsigned prev = x, cur = NB(x, 0);
    int s = 1;
    while (degw(cur) == 4) { unsigned nx = straight(prev, cur); prev = cur; cur = nx; s++; }
    int er = brow[cur], ec = bcol[cur];
    if (er == 0) { *row = s; *col = ec; }
    else if (er == n - 1) { *row = n - 1 - s; *col = ec; }
    else if (ec == 0) { *row = er; *col = s; }
    else { *row = er; *col = n - 1 - s; }
}

/* Part 2 from the cells: o + i u + j v, v = s (-u.y, u.x); the first two anchors give u. */
static int place(const int ar[3], const int ac[3], int tr, int tc, long *tx, long *ty)
{
    int found = 0;
    for (int s = -1; s <= 1; s += 2) {
        long di = ar[1] - ar[0], dj = ac[1] - ac[0];
        long dx = AX[1] - AX[0], dy = AY[1] - AY[0], det = di * di + dj * dj;
        long nx = di * dx + s * dj * dy, ny = di * dy - s * dj * dx;
        if (det == 0 || nx % det || ny % det) continue;
        long ux = nx / det, uy = ny / det, vx = -s * uy, vy = s * ux;
        if (ux == 0 && uy == 0) continue;
        long ox = AX[0] - ar[0] * ux - ac[0] * vx, oy = AY[0] - ar[0] * uy - ac[0] * vy;
        int ok = 1;
        for (int k = 0; k < 3; k++)
            ok &= ox + ar[k] * ux + ac[k] * vx == AX[k] && oy + ar[k] * uy + ac[k] * vy == AY[k];
        if (!ok) continue;
        long px = ox + tr * ux + tc * vx, py = oy + tr * uy + tc * vy;
        if (found && (px != *tx || py != *ty)) return 0;
        *tx = px; *ty = py; found = 1;
    }
    return found;
}

static unsigned walk_part1(void)
{
    unsigned A, r, d;
    int n = boundary(&A, &r, &d, 1);
    return n ? middle(A, r, d, n) : 0;
}

static answer walk_part2(void)
{
    answer a = {0, 0, 0};
    unsigned A, r, d;
    int n = boundary(&A, &r, &d, 4);
    if (!n) return a;
    int ar[3], ac[3], tr, tc;
    for (int k = 0; k < 3; k++) cell(AL[k], n, &ar[k], &ac[k]);
    cell(TARGET, n, &tr, &tc);
    place(ar, ac, tr, tc, &a.x, &a.y);
    return a;
}

/* ---------------------------------------------------------------- the versions */

static const char *TEXT;
static size_t TLEN;

static unsigned long long p1_ref(void) { return (unsigned long long)solve(TEXT); }
static unsigned long long p2_ref(void)
{
    long x = 0, y = 0;
    solve2(TEXT, AL, AX, AY, TARGET, &x, &y);
    return (unsigned long long)(x * 100000 + y);
}
static unsigned long long p1_v1(void) { parse_v1(TEXT, TLEN); return walk_part1(); }
static unsigned long long p2_v1(void) { parse_v1(TEXT, TLEN); answer a = walk_part2(); return (unsigned long long)(a.x * 100000 + a.y); }
static unsigned long long p1_v2(void) { load_text(TEXT, TLEN); parse_v2(); return walk_part1(); }
static unsigned long long p2_v2(void) { load_text(TEXT, TLEN); parse_v2(); answer a = walk_part2(); return (unsigned long long)(a.x * 100000 + a.y); }
static unsigned long long p1_v3(void) { load_text(TEXT, TLEN); parse_v3(); return walk_part1(); }
static unsigned long long p2_v3(void) { load_text(TEXT, TLEN); parse_v3(); answer a = walk_part2(); return (unsigned long long)(a.x * 100000 + a.y); }

typedef unsigned long long (*solver)(void);
static const struct { const char *name; solver f; int part; } S[] = {
    {"part 1 ref (06/day06.c)", p1_ref, 1},
    {"part 1 v1 (bytes, walks)", p1_v1, 1},
    {"part 1 v2 (SWAR, walks)", p1_v2, 1},
    {"part 1 v3 (SIMD, walks)", p1_v3, 1},
    {"part 2 ref (06/day06.c)", p2_ref, 2},
    {"part 2 v1 (bytes, walks)", p2_v1, 2},
    {"part 2 v2 (SWAR, walks)", p2_v2, 2},
    {"part 2 v3 (SIMD, walks)", p2_v3, 2},
};
enum { NS = sizeof S / sizeof S[0] };

/* ---------------------------------------------------------------- random grid manuals */

static uint64_t rng = 0x9e3779b97f4a7c15ULL;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

/* A random manual of an odd n x n grid: random ids (1, 2, 3 among them), each wire on the line of one of its
   ends, lines in random order, some lights with a line of their own that lists nothing. Sets the anchors
   to a random placement and the target to a random light. Lights 1, 2 and 3 are never in one line of the
   grid (then two placements would fit them, mirror images, and the answer would not be unique). */
static size_t random_manual(char *t)
{
    int n = 3 + 2 * (int)(rnd() % 20);
    int cnt = n * n;
    static int id[1681], used[NID], perm[1681];
    memset(used, 0, sizeof used);
    id[0] = 1; id[1] = 2; id[2] = 3; used[1] = used[2] = used[3] = 1;
    for (int k = 3; k < cnt; k++) {
        int x;
        do x = 1 + (int)(rnd() % (NID - 1)); while (used[x]);
        used[x] = 1; id[k] = x;
    }
    for (;;) {
        for (int k = cnt - 1; k > 0; k--) { int j = (int)(rnd() % (k + 1)), z = id[k]; id[k] = id[j]; id[j] = z; }
        int c[3][2];
        for (int k = 0; k < 3; k++) { int a = 0; while (id[a] != AL[k]) a++; c[k][0] = a / n; c[k][1] = a % n; }
        long cross = (long)(c[1][0] - c[0][0]) * (c[2][1] - c[0][1]) - (long)(c[1][1] - c[0][1]) * (c[2][0] - c[0][0]);
        if (cross) break;
    }
    /* lists: wire (a, b) goes on a's line or b's */
    static int list[1681][4], nl[1681];
    memset(nl, 0, sizeof nl);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
            int a = i * n + j;
            if (j + 1 < n) { int b = a + 1; if (rnd() & 1) list[a][nl[a]++] = b; else list[b][nl[b]++] = a; }
            if (i + 1 < n) { int b = a + n; if (rnd() & 1) list[a][nl[a]++] = b; else list[b][nl[b]++] = a; }
        }
    for (int k = 0; k < cnt; k++) perm[k] = k;
    for (int k = cnt - 1; k > 0; k--) { int j = (int)(rnd() % (k + 1)), z = perm[k]; perm[k] = perm[j]; perm[j] = z; }
    size_t len = 0;
    int lines = 0;
    for (int q = 0; q < cnt; q++) {
        int a = perm[q];
        if (nl[a] == 0 && rnd() % 4) continue;          /* most lights with nothing to list have no line */
        if (lines++) t[len++] = '\n';
        len += (size_t)sprintf(t + len, "%d", id[a]);
        for (int k = 0; k < nl[a]; k++) len += (size_t)sprintf(t + len, "%c%d", k ? ',' : '-', id[list[a][k]]);
    }
    if (rnd() & 1) t[len++] = '\n';
    t[len] = 0;
    /* placement: o + i u + j v */
    long ux = (long)(rnd() % 7) - 3, uy = (long)(rnd() % 7) - 3;
    if (!ux && !uy) ux = 1;
    int s = rnd() & 1 ? 1 : -1;
    long vx = -s * uy, vy = s * ux, ox = (long)(rnd() % 200) - 100, oy = (long)(rnd() % 200) - 100;
    for (int k = 0; k < 3; k++) {
        int a = 0;
        while (id[a] != AL[k]) a++;
        AX[k] = ox + (a / n) * ux + (a % n) * vx; AY[k] = oy + (a / n) * uy + (a % n) * vy;
    }
    TARGET = id[rnd() % cnt];
    return len;
}

static int check_all(const char *text, size_t len, const char *what)
{
    TEXT = text; TLEN = len;
    unsigned long long want1 = p1_ref(), want2 = p2_ref();
    for (int i = 0; i < NS; i++) {
        unsigned long long got = S[i].f(), want = S[i].part == 1 ? want1 : want2;
        if (got != want) {
            fprintf(stderr, "%s: %s gives %llu, ref %llu\n", what, S[i].name, got, want);
            return 0;
        }
    }
    return 1;
}

/* Every 1- to 4-digit token, with every non-digit before it and after it. */
static int test_tokens(void)
{
    const char seps[3] = {'-', ',', '\n'};
    unsigned char t[16];
    for (int v = 0; v < 10000; v++)
        for (int l = 1; l <= 4; l++) {
            if (v >= (l == 1 ? 10 : l == 2 ? 100 : l == 3 ? 1000 : 10000)) continue;
            for (int a = 0; a < 3; a++) {
                memset(t, '7', sizeof t);
                if (l < 4) t[3 - l] = (unsigned char)seps[a];
                for (int k = 0, x = v; k < l; k++, x /= 10) t[3 - k + 4 - 4] = (unsigned char)('0' + x % 10);
                if (token_value(t + 3) != (unsigned)v || window_value(ld32(t)) != (unsigned)v) {
                    fprintf(stderr, "token %d (%d digits)\n", v, l); return 0;
                }
            }
        }
    return 1;
}

/* Every window the lane kernel can see: bytes 0..2 any digit or separator, byte 3 a digit (21,970), through
   convert() (the vector lanes and the scalar tail) against the value of the digits at the end. */
static int test_windows(void)
{
    const char ch[] = "0123456789-,\n";
    size_t t = 0, total = 0;
    static unsigned want[8192];
    for (int a = 0; a < 13; a++) for (int b = 0; b < 13; b++) for (int c = 0; c < 13; c++) for (int d = 0; d < 10; d++) {
        unsigned char w[4] = {(unsigned char)ch[a], (unsigned char)ch[b], (unsigned char)ch[c], (unsigned char)ch[d]};
        unsigned v = 0, p = 1;
        for (int j = 3; j >= 0 && w[j] >= '0' && w[j] <= '9'; j--) { v += (unsigned)(w[j] - '0') * p; p *= 10; }
        WIN[t] = (uint64_t)ld32(w) | (uint64_t)',' << 32;
        want[t++] = v;
        if (t == 8192 || (a == 12 && b == 12 && c == 12 && d == 9)) {
            convert(t);
            for (size_t k = 0; k < t; k++)
                if (VAL[k] != want[k]) { fprintf(stderr, "window %zu: %u, want %u\n", total + k, VAL[k], want[k]); return 0; }
            total += t; t = 0;
        }
    }
    return total == 21970;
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
    FILE *f = fopen(argc > 1 ? argv[1] : "06/input.txt", "rb");
    if (!f) { perror("input"); return 1; }
    static char text[1 << 16];
    size_t len = fread(text, 1, sizeof text - 32, f);
    fclose(f);
    if (len > sizeof BUF - PAD - 193) { fprintf(stderr, "input: the fast versions take at most %zu bytes\n", sizeof BUF - PAD - 193); return 1; }
    text[len] = 0;

    init_tab();
    if (!test_tokens() || !test_windows()) return 1;
    static char rt[1 << 16];
    long saveX[3], saveY[3];
    memcpy(saveX, AX, sizeof AX); memcpy(saveY, AY, sizeof AY);
    int nrand = argc > 2 ? atoi(argv[2]) : 200;
    for (int k = 0; k < nrand; k++) {
        size_t rl = random_manual(rt);
        char what[32]; snprintf(what, sizeof what, "random manual %d", k);
        if (!check_all(rt, rl, what)) return 1;
    }
    memcpy(AX, saveX, sizeof AX); memcpy(AY, saveY, sizeof AY); TARGET = 2026;
    if (!check_all(text, len, "input")) return 1;

    TEXT = text; TLEN = len;
    unsigned long long a1 = p1_v2(), a2 = p2_v2();
    printf("answers: part 1 %llu, part 2 %llu,%llu\n", a1, a2 / 100000, a2 % 100000);
    printf("tests: every token of 1-4 digits between any separators; all 21,970 windows through the lane kernel;\n"
           "       every version agrees with ref on the input\n"
           "       and on %d random grid manuals (odd sides 3..41, random ids, lines and placements)\n", nrand);
#ifdef COUNT
    c_bytes = c_tokens = c_diag = c_bound = c_straight = 0;
    p1_v1(); printf("count: part 1 v1: %ld bytes, %ld boundary steps, %ld diagonal steps\n", c_bytes, c_bound, c_diag);
    c_bytes = c_tokens = c_diag = c_bound = c_straight = 0;
    p2_v2(); printf("count: part 2 v2: %ld tokens, %ld boundary steps, %ld straight steps\n", c_tokens, c_bound, c_straight);
    c_bytes = c_tokens = c_diag = c_bound = c_straight = 0;
    p1_v3();
    printf("count: part 1 v3: %ld tokens, %ld boundary steps, %ld diagonal steps, %ld straight steps\n",
           c_tokens, c_bound, c_diag, c_straight);
    c_bytes = c_tokens = c_diag = c_bound = c_straight = 0;
    p2_v3();
    printf("count: part 2 v3: %ld tokens, %ld boundary steps, %ld straight steps\n", c_tokens, c_bound, c_straight);
    /* the trips of the v3 loops that floorgen floors */
    size_t nt = token_ends();
#if defined(__AVX512BW__)
    size_t vl = 16;
#elif defined(__aarch64__)
    size_t vl = 8;
#else
    size_t vl = 1;
#endif
    printf("trips: token_ends %zu (64-byte blocks), windows %zu, convert %zu (vector) + %zu (scalar), wires %zu\n",
           (buf_len + 63) / 64, nt, nt / vl, nt % vl, nt);
    return 0;
#endif
    double ghz = measure_ghz();
    printf("clock: %.2f GHz (dependent adds)\n", ghz);
    printf("%-30s %12s %12s %14s %14s\n", "", "ns", "cycles", "instructions", "counter cycles");
    for (int i = 0; i < NS; i++) {
        double tt = time_solver(S[i].f);
        printf("%-30s %12.0f %12.0f", S[i].name, tt, tt * ghz);
        if (g_cyc > 0 && g_cyc < 1e299) printf(" %14.0f %14.0f", g_ins, g_cyc);
        printf("\n");
    }
    return 0;
}
#endif
