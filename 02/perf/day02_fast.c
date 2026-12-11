/* Day 2: fast versions of both parts, tested against v0 and timed.
   AI-assisted (Claude), human review required.

   v1  scalar one pass (02/Day02/Fast.lean, `fused`): number the colors around the cycle starting
       at orange, red last (rot: o 1, y 2, g 3, b 4, v 5, r 6). Then
         part 1 = 6 * laps + rot(last) - 6,  laps = letters whose rot is at most the previous one's
                                              (red, 6, before the first letter)
         part 2 = 6 * n + min rot - 6.
   v2  NEON (AArch64): 16 letters per block. Lane value kmap(x) = (x & 30) * 56 mod 256 gives
       o y g b v r the values 16 64 80 112 208 240, in rot order (`kmap_le_iff`). Per block:
       load, and, mul, ext (previous letter), cmhs, sub (8-bit lane counters), umin. Four blocks
       per iteration with separate counters, so the 2-cycle vector latency does not serialize
       the loop; counters are widened at most every 255 blocks (`lanes_mod`). The last partial
       block is an overlapping load of the final 16 letters with the already-counted lanes
       masked off (n >= 16; shorter inputs use v1).

   v3  NEON, from the lane superoptimizer (superopt/lanes.py, outside this repo): one polynomial multiply,
       pmul #25, maps r o y g b v to 194 231 33 47 82 166, increasing around the cycle from yellow
       (y g b v r o). So part 1 needs four ops per block: pmul, ext, cmhs, sub. Numbering the cycle
       from yellow (rotY: y 1, g 2, b 3, v 4, r 5, o 6), part 1 = 6 * laps + rotY(last) - 5.
       Part 2 is 6n - 5 as soon as the program contains an orange (orange has the largest key,
       02/Day02/Fast3.lean); v3 looks for one in the first 16 letters and otherwise runs v2.

   v4  v3 plus the idle integer units: the first S = 8 * floor(n / 72) letters go through 64-bit
       registers, 8 letters at a time, interleaved with the NEON loop (one 8-letter word per four
       NEON blocks). The byte-wise map (x + 23) & 0x6C (found by superopt/swar.py, outside this repo) gives
       r o y g b v the values 8 4 0 108 104 12: below 128 and decreasing around the cycle from green,
       so bit 7 of each byte of (hc + 0x80..80) - hp is the lap bit for all eight letters at once.
       Each region telescopes on its own (02/Day02/Swar.lean): with green-first numbering rotG
       (g 1, b 2, v 3, r 4, o 5, y 6) the integer part travels 6 * laps + rotG(letter S-1) - 4, and
       the NEON part 6 * laps + rotY(last) - rotY(letter S-1).

   x86-64 (02/Day02/X86.lean): every x86 kernel maps letters straight to their orange-first numbers
   rot (o 1, y 2, g 3, b 4, v 5, r 6), so it is exactly the one-pass `fused` of 02/Day02/Fast.lean:
   lap = rot(c) <= rot(p), part 1 = 6 * laps + rot(last) - 6, part 2 = 6n + min rot - 6. In x1-x5 the
   previous letters come from a second, unaligned load one byte back, mapped the same way.
   x1  AVX2: map = vpsrlw 1, vpand 15, vpshufb (16-entry table); vpcmpgtb counts ascents; vpminub.
   x2  AVX-512BW + GFNI, 64 letters per block: map = one vgf2p8affineqb (matrix 0x043E210000000000);
       vpcmpub <= into a mask, masked byte add; vpminub. Masked loads handle the first and last block.
   x3  x2 with the orange shortcut of v3 for part 2 (no vpminub in the loop).
   x4  x3 with the map as one vpermb (64-entry table, AVX-512 VBMI) instead of GFNI.
   x5  ports balanced (02/perf/probes/x86ports.c): GFNI runs on port 0, vpermb and vpcmpub on port 5,
       so the current letters go through GFNI and the previous ones through vpermb; kmovq (p0) and
       popcnt count the mask. Unrolled by four with no masks or branches inside the loop.
   x6  aligned loads only: x5's load one byte back splits a cache line every time. x6 loads each
       block once, maps it with GFNI, and makes the previous letters' values with valignq (p5) and
       vpshldq (p0, AVX-512 VBMI2); `x6prev_eq` proves the shift.
   x7  from the design search of superopt/x86lanes.py (outside this repo): the shift as vpermb (rotate, p5) and
       vpblendmb (either port), which leaves room on port 0 for kmovq, so the count is popcnt and no
       vector sum is needed at the end. Same block cost as x6, less fixed cost: fastest here on the
       input. `x7prev_eq` proves the shift; `aligned_floor` that 2.5 cycles per block is the floor
       for any kernel without a split load.

   Build and run (from the repository root):
       AArch64: cc -O3 -o .lake/tmp/day02_fast 02/perf/day02_fast.c && .lake/tmp/day02_fast 02/input.txt
       x86-64:  cc -O3 -march=native ... (the x kernels are compiled in when the CPU has their features)
   It tests every version against v0 on the input and on random programs of every length up to 1100
   and some up to 9000, then times them and converts to cycles with a measured clock (a chain of
   dependent register adds, one per cycle). */
#define _POSIX_C_SOURCE 200809L
#if defined(__APPLE__)
#define _DARWIN_C_SOURCE 1     /* keep the BSD types and rusage_info (libproc.h) visible under -std=c11 */
#endif
#define DAY02_NO_MAIN
#include "../day02.c"

#include <stdint.h>
#include <time.h>
#ifdef __APPLE__
#include <libproc.h>
#include <pthread.h>
#include <sys/resource.h>
#include <unistd.h>
#endif
#if defined(__aarch64__)
#include <arm_neon.h>
#endif
#if defined(__x86_64__)
#include <immintrin.h>
#endif

/* rot of a letter, indexed by its byte & 31 (o 15, y 25, g 7, b 2, v 22, r 18). */
static const uint8_t ROT[32] = { [15] = 1, [25] = 2, [7] = 3, [2] = 4, [22] = 5, [18] = 6 };

/* ---- v0, from memory (the part 1 loop and part 2 of day02.c, no stdio) ---- */
static void solve_v0(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    struct robot r;
    robot_init(&r);
    for (size_t i = 0; i < n; i++)
        robot_move(&r, color_index(p[i]));
    *a1 = r.walked;
    *a2 = part2(r.count, NULL);
}

/* ---- v1: scalar one pass ---- */
static void solve_v1(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    unsigned long long laps = 0;
    unsigned prev = 6, mn = 6;
    for (size_t i = 0; i < n; i++) {
        unsigned r = ROT[p[i] & 31];
        laps += r <= prev;
        mn = r < mn ? r : mn;
        prev = r;
    }
    *a1 = 6 * laps + prev - 6;
    *a2 = 6 * (unsigned long long)n + mn - 6;
}

#if defined(__aarch64__)
/* rot from the smallest lane value (16 64 80 112 208 240 -> 1..6; 255 -> 6), by value >> 4. */
static const uint8_t KROT[16] = { [1] = 1, [4] = 2, [5] = 3, [7] = 4, [13] = 5, [15] = 6 };

/* ---- v2: NEON ---- */
static void solve_v2(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    if (n < 16) {
        solve_v1(p, n, a1, a2);
        return;
    }
    const uint8x16_t m30 = vdupq_n_u8(30), k56 = vdupq_n_u8(56);
#define KMAP(q) vmulq_u8(vandq_u8(vld1q_u8(q), m30), k56)
    uint8x16_t prev = vdupq_n_u8(240);                 /* red before the first letter */
    uint8x16_t mn0 = vdupq_n_u8(255), mn1 = mn0, mn2 = mn0, mn3 = mn0;
    uint32x4_t tot = vdupq_n_u32(0);
    size_t blocks = n / 16, i = 0;
    while (blocks > 0) {
        size_t chunk = blocks < 252 ? blocks : 252;    /* at most 252 blocks per 8-bit counter */
        uint8x16_t c0 = vdupq_n_u8(0), c1 = c0, c2 = c0, c3 = c0;
        size_t k = 0;
        for (; k + 4 <= chunk; k += 4, i += 64) {
            uint8x16_t g0 = KMAP(p + i), g1 = KMAP(p + i + 16);
            uint8x16_t g2 = KMAP(p + i + 32), g3 = KMAP(p + i + 48);
            c0 = vsubq_u8(c0, vcleq_u8(g0, vextq_u8(prev, g0, 15)));
            c1 = vsubq_u8(c1, vcleq_u8(g1, vextq_u8(g0, g1, 15)));
            c2 = vsubq_u8(c2, vcleq_u8(g2, vextq_u8(g1, g2, 15)));
            c3 = vsubq_u8(c3, vcleq_u8(g3, vextq_u8(g2, g3, 15)));
            mn0 = vminq_u8(mn0, g0); mn1 = vminq_u8(mn1, g1);
            mn2 = vminq_u8(mn2, g2); mn3 = vminq_u8(mn3, g3);
            prev = g3;
        }
        for (; k < chunk; k++, i += 16) {
            uint8x16_t g = KMAP(p + i);
            c0 = vsubq_u8(c0, vcleq_u8(g, vextq_u8(prev, g, 15)));
            mn0 = vminq_u8(mn0, g);
            prev = g;
        }
        /* each counter is at most 63 per lane here, so their sum fits in 8 bits */
        uint8x16_t c = vaddq_u8(vaddq_u8(c0, c1), vaddq_u8(c2, c3));
        tot = vpadalq_u16(tot, vpaddlq_u8(c));
        blocks -= chunk;
    }
    unsigned long long laps = vaddvq_u32(tot);
    uint8x16_t mn = vminq_u8(vminq_u8(mn0, mn1), vminq_u8(mn2, mn3));
    size_t r = n - i;
    if (r > 0) {                       /* the final 16 letters; lanes below 16 - r already counted */
        static const uint8_t LANE[16] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
        uint8x16_t g = KMAP(p + n - 16);
        uint8x16_t fresh = vcgeq_u8(vld1q_u8(LANE), vdupq_n_u8((uint8_t)(16 - r)));
        uint8x16_t c = vandq_u8(vcleq_u8(g, vextq_u8(g, g, 15)), fresh);
        laps += vaddvq_u8(vandq_u8(c, vdupq_n_u8(1)));
        mn = vminq_u8(mn, g);
    }
#undef KMAP
    *a1 = 6 * laps + ROT[p[n - 1] & 31] - 6;
    *a2 = 6 * (unsigned long long)n + KROT[vminvq_u8(mn) >> 4] - 6;
}

/* rotY of a letter, indexed by its byte & 31: y 1, g 2, b 3, v 4, r 5, o 6. */
static const uint8_t ROTY[32] = { [25] = 1, [7] = 2, [2] = 3, [22] = 4, [18] = 5, [15] = 6 };

/* ---- v3: NEON, four ops per block ---- */
static void solve_v3(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    if (n < 16) {
        solve_v1(p, n, a1, a2);
        return;
    }
    if (vmaxvq_u8(vceqq_u8(vld1q_u8(p), vdupq_n_u8('o'))) == 0) {
        solve_v2(p, n, a1, a2);                        /* no orange in the first 16 letters */
        return;
    }
    const poly8x16_t k25 = vdupq_n_p8(25);
#define HMAP(q) vreinterpretq_u8_p8(vmulq_p8(vreinterpretq_p8_u8(vld1q_u8(q)), k25))
    uint8x16_t prev = vdupq_n_u8(194);                 /* pmul('r', 25): red before the first letter */
    uint32x4_t tot = vdupq_n_u32(0);
    size_t blocks = n / 16, i = 0;
    while (blocks > 0) {
        size_t chunk = blocks < 252 ? blocks : 252;
        uint8x16_t c0 = vdupq_n_u8(0), c1 = c0, c2 = c0, c3 = c0;
        size_t k = 0;
        for (; k + 4 <= chunk; k += 4, i += 64) {
            uint8x16_t h0 = HMAP(p + i), h1 = HMAP(p + i + 16);
            uint8x16_t h2 = HMAP(p + i + 32), h3 = HMAP(p + i + 48);
            c0 = vsubq_u8(c0, vcleq_u8(h0, vextq_u8(prev, h0, 15)));
            c1 = vsubq_u8(c1, vcleq_u8(h1, vextq_u8(h0, h1, 15)));
            c2 = vsubq_u8(c2, vcleq_u8(h2, vextq_u8(h1, h2, 15)));
            c3 = vsubq_u8(c3, vcleq_u8(h3, vextq_u8(h2, h3, 15)));
            prev = h3;
        }
        for (; k < chunk; k++, i += 16) {
            uint8x16_t h = HMAP(p + i);
            c0 = vsubq_u8(c0, vcleq_u8(h, vextq_u8(prev, h, 15)));
            prev = h;
        }
        uint8x16_t c = vaddq_u8(vaddq_u8(c0, c1), vaddq_u8(c2, c3));
        tot = vpadalq_u16(tot, vpaddlq_u8(c));
        blocks -= chunk;
    }
    unsigned long long laps = vaddvq_u32(tot);
    size_t r = n - i;
    if (r > 0) {
        static const uint8_t LANE[16] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
        uint8x16_t h = HMAP(p + n - 16);
        uint8x16_t fresh = vcgeq_u8(vld1q_u8(LANE), vdupq_n_u8((uint8_t)(16 - r)));
        uint8x16_t c = vandq_u8(vcleq_u8(h, vextq_u8(h, h, 15)), fresh);
        laps += vaddvq_u8(vandq_u8(c, vdupq_n_u8(1)));
    }
#undef HMAP
    *a1 = 6 * laps + ROTY[p[n - 1] & 31] - 5;
    *a2 = 6 * (unsigned long long)n - 5;
}

/* rotG of a letter, indexed by its byte & 31: g 1, b 2, v 3, r 4, o 5, y 6. */
static const uint8_t ROTG[32] = { [7] = 1, [2] = 2, [22] = 3, [18] = 4, [15] = 5, [25] = 6 };
#define SW_ADD 0x1717171717171717ULL
#define SW_AND 0x6C6C6C6C6C6C6C6CULL
#define SW_H 0x8080808080808080ULL

/* ---- v4: NEON (v3) and 64-bit integer registers together ---- */
static void solve_v4(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    size_t w = n / 72;                                 /* integer words of 8 letters */
    if (w == 0 || vmaxvq_u8(vceqq_u8(vld1q_u8(p), vdupq_n_u8('o'))) == 0) {
        solve_v3(p, n, a1, a2);                        /* short, or no early orange */
        return;
    }
    const poly8x16_t k25 = vdupq_n_p8(25);
#define HMAP(q) vreinterpretq_u8_p8(vmulq_p8(vreinterpretq_p8_u8(vld1q_u8(q)), k25))
    size_t S = 8 * w;                                  /* integer region [0, S), NEON region [S, n) */
    const uint8_t *q = p + S;
    size_t m = n - S, nb = m / 16;
    size_t iters = nb / 4 < w ? nb / 4 : w;
    uint8x16_t prev = vreinterpretq_u8_p8(vmulq_p8(vdupq_n_p8(p[S - 1]), k25));
    uint32x4_t tot = vdupq_n_u32(0);
    uint64_t hprev = 8ULL << 56;                       /* (114 + 23) & 0x6C = 8: red before letter 0 */
    unsigned long long slaps = 0;
    size_t i = 0, word = 0, it = 0;
    while (it < iters) {                               /* at most 31 iterations per chunk */
        size_t chunk = iters - it < 31 ? iters - it : 31;
        uint8x16_t c0 = vdupq_n_u8(0), c1 = c0, c2 = c0, c3 = c0;
        uint64_t sacc = 0;
        for (size_t k = 0; k < chunk; k++, i += 64, word++) {
            uint8x16_t h0 = HMAP(q + i), h1 = HMAP(q + i + 16);
            uint8x16_t h2 = HMAP(q + i + 32), h3 = HMAP(q + i + 48);
            uint64_t x;
            memcpy(&x, p + 8 * word, 8);
            uint64_t hc = (x + SW_ADD) & SW_AND;
            uint64_t t = (hc + SW_H) - ((hc << 8) | (hprev >> 56));
            sacc += (t & SW_H) >> 7;
            hprev = hc;
            c0 = vsubq_u8(c0, vcleq_u8(h0, vextq_u8(prev, h0, 15)));
            c1 = vsubq_u8(c1, vcleq_u8(h1, vextq_u8(h0, h1, 15)));
            c2 = vsubq_u8(c2, vcleq_u8(h2, vextq_u8(h1, h2, 15)));
            c3 = vsubq_u8(c3, vcleq_u8(h3, vextq_u8(h2, h3, 15)));
            prev = h3;
        }
        uint8x16_t c = vaddq_u8(vaddq_u8(c0, c1), vaddq_u8(c2, c3));
        tot = vpadalq_u16(tot, vpaddlq_u8(c));
        slaps += (sacc * 0x0101010101010101ULL) >> 56; /* each byte <= 31: the sum fits in a byte */
        it += chunk;
    }
    for (; word < w; word++) {                         /* integer words left over */
        uint64_t x;
        memcpy(&x, p + 8 * word, 8);
        uint64_t hc = (x + SW_ADD) & SW_AND;
        uint64_t t = (hc + SW_H) - ((hc << 8) | (hprev >> 56));
        slaps += (unsigned long long)__builtin_popcountll(t & SW_H);
        hprev = hc;
    }
    unsigned long long laps = vaddvq_u32(tot);
    {                                                  /* NEON blocks left over, at most 252 */
        uint8x16_t c0 = vdupq_n_u8(0);
        for (; i + 16 <= m; i += 16) {
            uint8x16_t h = HMAP(q + i);
            c0 = vsubq_u8(c0, vcleq_u8(h, vextq_u8(prev, h, 15)));
            prev = h;
        }
        laps += vaddlvq_u8(c0);
    }
    size_t r = m - i;
    if (r > 0) {
        static const uint8_t LANE[16] = { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 };
        uint8x16_t h = HMAP(p + n - 16);
        uint8x16_t fresh = vcgeq_u8(vld1q_u8(LANE), vdupq_n_u8((uint8_t)(16 - r)));
        uint8x16_t c = vandq_u8(vcleq_u8(h, vextq_u8(h, h, 15)), fresh);
        laps += vaddvq_u8(vandq_u8(c, vdupq_n_u8(1)));
    }
#undef HMAP
    unsigned before = p[S - 1] & 31;
    *a1 = (6 * slaps + ROTG[before] - 4) + (6 * laps + ROTY[p[n - 1] & 31] - ROTY[before]);
    *a2 = 6 * (unsigned long long)n - 5;
}
#endif

#if defined(__x86_64__) && defined(__AVX2__)
/* ---- x1: AVX2 ---- */
static inline __m256i x1map(__m256i x)
{
    const __m256i tab = _mm256_setr_epi8(0, 4, 0, 3, 0, 0, 0, 1, 0, 6, 0, 5, 2, 0, 0, 0,
                                         0, 4, 0, 3, 0, 0, 0, 1, 0, 6, 0, 5, 2, 0, 0, 0);
    __m256i idx = _mm256_and_si256(_mm256_srli_epi16(x, 1), _mm256_set1_epi8(15));
    return _mm256_shuffle_epi8(tab, idx);       /* (x >> 1) & 15: b 1, g 3, o 7, r 9, v 11, y 12 */
}

static void solve_x1(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    if (n < 33) {
        solve_v1(p, n, a1, a2);
        return;
    }
    __m256i mn = _mm256_set1_epi8(6), tot = _mm256_setzero_si256(), zero = _mm256_setzero_si256();
    unsigned long long asc = 0;
    /* first letter: from red (6) it is never an ascent (rot <= 6) */
    size_t i = 1, n32 = (n - 1) / 32;
    mn = _mm256_min_epu8(mn, _mm256_set1_epi8((char)ROT[p[0] & 31]));
    while (n32 > 0) {
        size_t chunk = n32 < 255 ? n32 : 255;
        __m256i c = zero;
        for (size_t k = 0; k < chunk; k++, i += 32) {
            __m256i h = x1map(_mm256_loadu_si256((const __m256i *)(p + i)));
            __m256i hp = x1map(_mm256_loadu_si256((const __m256i *)(p + i - 1)));
            c = _mm256_sub_epi8(c, _mm256_cmpgt_epi8(h, hp));    /* ascents */
            mn = _mm256_min_epu8(mn, h);
        }
        tot = _mm256_add_epi64(tot, _mm256_sad_epu8(c, zero));
        n32 -= chunk;
    }
    __m128i t2 = _mm_add_epi64(_mm256_castsi256_si128(tot), _mm256_extracti128_si256(tot, 1));
    asc += (unsigned long long)_mm_cvtsi128_si64(t2) + (unsigned long long)_mm_extract_epi64(t2, 1);
    for (; i < n; i++)                          /* the last few letters */
        asc += ROT[p[i] & 31] > ROT[p[i - 1] & 31];
    __m128i m = _mm_min_epu8(_mm256_castsi256_si128(mn), _mm256_extracti128_si256(mn, 1));
    m = _mm_min_epu8(m, _mm_srli_si128(m, 8));
    m = _mm_min_epu8(m, _mm_srli_si128(m, 4));
    m = _mm_min_epu8(m, _mm_srli_si128(m, 2));
    m = _mm_min_epu8(m, _mm_srli_si128(m, 1));
    unsigned minrot = (unsigned)_mm_cvtsi128_si32(m) & 255;
    for (size_t j = (n - 1) / 32 * 32 + 1; j < n; j++)
        if (ROT[p[j] & 31] < minrot) minrot = ROT[p[j] & 31];
    *a1 = 6 * (n - asc) + ROT[p[n - 1] & 31] - 6;
    *a2 = 6 * (unsigned long long)n + minrot - 6;
}
#endif

#if defined(__x86_64__) && defined(__AVX512BW__) && defined(__GFNI__) && defined(__AVX512VBMI__)
/* ---- x2, x3, x4: AVX-512 ---- */
#define GF_A 0x043E210000000000ULL                  /* letters -> rot (superopt/gfni.py, outside this repo) */
static inline __m512i gfmap(__m512i x)
{
    return _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64((long long)GF_A), 0);
}
static inline __m512i vbmap(__m512i x)
{
    /* rot at position (letter & 63): b 34, g 39, o 47, r 50, v 54, y 57 */
    const __m512i tab = _mm512_set_epi8(0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 0, 0, 6, 0, 0,
                                        1, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 4, 0, 0,
                                        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    return _mm512_permutexvar_epi8(x, tab);
}

#define X512_KERNEL(NAME, MAP, WITH_MIN)                                                       \
static void NAME(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)   \
{                                                                                              \
    if (n == 0) { solve_v1(p, n, a1, a2); return; }                                            \
    int orange = 0;                                                                            \
    if (!(WITH_MIN)) {                                                                         \
        __mmask64 first = n >= 64 ? ~0ULL : (1ULL << n) - 1;                                   \
        orange = _mm512_cmpeq_epi8_mask(_mm512_maskz_loadu_epi8(first, p),                     \
                                        _mm512_set1_epi8('o')) != 0;                           \
        if (!orange) { solve_x2(p, n, a1, a2); return; }                                      \
    }                                                                                          \
    const __m512i one = _mm512_set1_epi8(1), zero = _mm512_setzero_si512();                    \
    __m512i mn = _mm512_set1_epi8(6), tot = zero;                                              \
    size_t i = 0;                                                                              \
    while (i < n) {                                                                            \
        __m512i c = zero;                                                                      \
        for (size_t k = 0; k < 255 && i < n; k++, i += 64) {                                   \
            __mmask64 m = n - i >= 64 ? ~0ULL : (1ULL << (n - i)) - 1;                         \
            __m512i x = m == ~0ULL ? _mm512_loadu_si512(p + i) : _mm512_maskz_loadu_epi8(m, p + i); \
            __m512i xp;                                                                        \
            if (i == 0)  /* red before the first letter; lane 0 is not read */                 \
                xp = _mm512_mask_loadu_epi8(_mm512_set1_epi8('r'), m & ~1ULL, p - 1);          \
            else                                                                               \
                xp = m == ~0ULL ? _mm512_loadu_si512(p + i - 1) : _mm512_maskz_loadu_epi8(m, p + i - 1); \
            __m512i h = MAP(x), hp = MAP(xp);                                                  \
            c = _mm512_mask_add_epi8(c, _mm512_mask_cmple_epu8_mask(m, h, hp), c, one);        \
            if (WITH_MIN) mn = _mm512_mask_min_epu8(mn, m, mn, h);                             \
        }                                                                                      \
        tot = _mm512_add_epi64(tot, _mm512_sad_epu8(c, zero));                                 \
    }                                                                                          \
    unsigned long long laps = (unsigned long long)_mm512_reduce_add_epi64(tot);               \
    *a1 = 6 * laps + ROT[p[n - 1] & 31] - 6;                                                   \
    if (WITH_MIN) {                                                                            \
        __m256i m2 = _mm256_min_epu8(_mm512_castsi512_si256(mn), _mm512_extracti64x4_epi64(mn, 1)); \
        __m128i m1 = _mm_min_epu8(_mm256_castsi256_si128(m2), _mm256_extracti128_si256(m2, 1)); \
        m1 = _mm_min_epu8(m1, _mm_srli_si128(m1, 8));                                          \
        m1 = _mm_min_epu8(m1, _mm_srli_si128(m1, 4));                                          \
        m1 = _mm_min_epu8(m1, _mm_srli_si128(m1, 2));                                          \
        m1 = _mm_min_epu8(m1, _mm_srli_si128(m1, 1));                                          \
        *a2 = 6 * (unsigned long long)n + ((unsigned)_mm_cvtsi128_si32(m1) & 255) - 6;         \
    } else {                                                                                   \
        *a2 = 6 * (unsigned long long)n - 5;                                                   \
    }                                                                                          \
}

X512_KERNEL(solve_x2, gfmap, 1)
X512_KERNEL(solve_x3, gfmap, 0)
X512_KERNEL(solve_x4, vbmap, 0)

/* ---- x5: AVX-512, ports balanced (02/perf/probes/x86ports.c) ----
   On this core vgf2p8affineqb runs on port 0 and vpermb and vpcmpub share port 5. So the current
   letters go through GFNI (p0) and the previous ones through vpermb (p5); the compare (p5) gives a
   mask that kmovq (p0) and popcnt (p1) count. Two operations on each of p0 and p5 per 64 letters:
   2 cycles per block. Main loop of four full blocks, no masks or branches inside; the first block
   (red before letter 0) and the last partial block use masked loads. */
static inline unsigned long long x5block(__m512i x, __m512i xp, __mmask64 m)
{
    return (unsigned long long)_mm_popcnt_u64(_cvtmask64_u64(
        _mm512_mask_cmple_epu8_mask(m, gfmap(x), vbmap(xp))));
}

static void solve_x5(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    if (n < 64 || _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p), _mm512_set1_epi8('o')) == 0) {
        solve_x2(p, n, a1, a2);                    /* short, or no orange in the first 64 */
        return;
    }
    unsigned long long laps = x5block(_mm512_loadu_si512(p),
                                      _mm512_mask_loadu_epi8(_mm512_set1_epi8('r'), ~1ULL, p - 1), ~0ULL);
    size_t i = 64;
    unsigned long long l0 = 0, l1 = 0, l2 = 0, l3 = 0;
    for (; i + 256 <= n; i += 256) {
        l0 += x5block(_mm512_loadu_si512(p + i), _mm512_loadu_si512(p + i - 1), ~0ULL);
        l1 += x5block(_mm512_loadu_si512(p + i + 64), _mm512_loadu_si512(p + i + 63), ~0ULL);
        l2 += x5block(_mm512_loadu_si512(p + i + 128), _mm512_loadu_si512(p + i + 127), ~0ULL);
        l3 += x5block(_mm512_loadu_si512(p + i + 192), _mm512_loadu_si512(p + i + 191), ~0ULL);
    }
    for (; i + 64 <= n; i += 64)
        l0 += x5block(_mm512_loadu_si512(p + i), _mm512_loadu_si512(p + i - 1), ~0ULL);
    if (i < n) {
        __mmask64 m = (1ULL << (n - i)) - 1;
        l1 += x5block(_mm512_maskz_loadu_epi8(m, p + i), _mm512_maskz_loadu_epi8(m, p + i - 1), m);
    }
    laps += l0 + l1 + l2 + l3;
    *a1 = 6 * laps + ROT[p[n - 1] & 31] - 6;
    *a2 = 6 * (unsigned long long)n - 5;
}

#if defined(__AVX512VBMI2__)   /* vpshldq */
/* ---- x6: AVX-512, aligned loads only ----
   x5's second load (p + i - 1) splits a cache line every time, and on this core a split 64-byte load
   costs about as much as a third port-5 operation. x6 loads each block once, aligned, maps it with GFNI
   (p0), and builds the previous letters' values from the mapped block: valignq (p5) moves each qword up
   one place, with the previous block's last qword in place 0, and vpshldq (p0) shifts each qword up one
   byte, filling byte 0 from the qword below. Then vpcmpub (p5) and a masked byte add (p0 or p5): five
   operations on two ports, 2.5 cycles per 64 letters (02/perf/probes/results/x86ports.txt). vpermt2b
   would do the shift in one instruction but takes two port-5 cycles. Byte counters are folded with
   vpsadbw at most every 252 blocks. */
static inline __m512i x6prev(__m512i h, __m512i last)
{
    return _mm512_shldi_epi64(h, _mm512_alignr_epi64(h, last, 7), 8);   /* byte j = h[j - 1] */
}

static void solve_x6(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    if (n < 64 || _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p), _mm512_set1_epi8('o')) == 0) {
        solve_x2(p, n, a1, a2);                    /* short, or no orange in the first 64 */
        return;
    }
    const __m512i one = _mm512_set1_epi8(1), zero = _mm512_setzero_si512();
#define X6(c, h, last) c = _mm512_mask_add_epi8(c, _mm512_cmple_epu8_mask((h), x6prev((h), (last))), c, one)
    __m512i last = _mm512_set1_epi8(6), tot = zero; /* red (6) before letter 0 */
    size_t i = 0;
    while (i + 256 <= n) {
        __m512i c0 = zero, c1 = zero, c2 = zero, c3 = zero;
        for (size_t k = 0; k < 63 && i + 256 <= n; k++, i += 256) {
            __m512i h0 = gfmap(_mm512_loadu_si512(p + i)), h1 = gfmap(_mm512_loadu_si512(p + i + 64));
            __m512i h2 = gfmap(_mm512_loadu_si512(p + i + 128)), h3 = gfmap(_mm512_loadu_si512(p + i + 192));
            X6(c0, h0, last);
            X6(c1, h1, h0);
            X6(c2, h2, h1);
            X6(c3, h3, h2);
            last = h3;
        }
        __m512i c = _mm512_add_epi8(_mm512_add_epi8(c0, c1), _mm512_add_epi8(c2, c3));
        tot = _mm512_add_epi64(tot, _mm512_sad_epu8(c, zero));
    }
#undef X6
    unsigned long long laps = (unsigned long long)_mm512_reduce_add_epi64(tot);
    for (; i + 64 <= n; i += 64) {
        __m512i h = gfmap(_mm512_loadu_si512(p + i));
        laps += (unsigned long long)_mm_popcnt_u64(_cvtmask64_u64(_mm512_cmple_epu8_mask(h, x6prev(h, last))));
        last = h;
    }
    if (i < n) {
        __mmask64 m = (1ULL << (n - i)) - 1;
        __m512i h = gfmap(_mm512_maskz_loadu_epi8(m, p + i));
        laps += (unsigned long long)_mm_popcnt_u64(_cvtmask64_u64(_mm512_mask_cmple_epu8_mask(m, h, x6prev(h, last))));
    }
    *a1 = 6 * laps + ROT[p[n - 1] & 31] - 6;
    *a2 = 6 * (unsigned long long)n - 5;
}
#endif /* __AVX512VBMI2__ */

/* ---- x7: AVX-512, the shift as vpermb + blend (found by superopt/x86lanes.py, outside this repo) ----
   x6's shift is valignq (p5) + vpshldq (p0). x7 rotates the mapped block by one byte with vpermb
   (p5): byte j gets byte j - 1 and byte 0 gets byte 63, which is the previous byte for the next
   block's byte 0. A byte blend (p0 or p5) takes byte 0 from the previous block's rotation. Same five
   operations as x6, but two of them (blend, masked add) can go to either port, so the scheduler
   balances them better. `x7prev_eq` in 02/Day02/X86.lean proves the shift. */
static void solve_x7(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2)
{
    if (n < 64 || _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p), _mm512_set1_epi8('o')) == 0) {
        solve_x2(p, n, a1, a2);                    /* short, or no orange in the first 64 */
        return;
    }
    const __m512i rot1 = _mm512_set_epi8(62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47,
                                         46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31,
                                         30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15,
                                         14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 63);
    /* s = h rotated up one byte; the compare uses s with byte 0 from the previous block's s. The
       count is kmovq (p0) + popcnt (p1): with the blend free to take either port, that keeps two
       operations on each of p0 and p5 plus one on either, and needs no vector sum at the end. */
#define X7(l, h, s, sp) do { s = _mm512_permutexvar_epi8(rot1, h); \
        l += (unsigned long long)_mm_popcnt_u64(_cvtmask64_u64( \
            _mm512_cmple_epu8_mask(h, _mm512_mask_blend_epi8(1ULL, s, sp)))); } while (0)
    __m512i sp = _mm512_set1_epi8(6), s0, s1, s2;  /* red (6) before letter 0 */
    unsigned long long l0 = 0, l1 = 0, l2 = 0, l3 = 0;
    size_t i = 0;
    for (; i + 256 <= n; i += 256) {
        __m512i h0 = gfmap(_mm512_loadu_si512(p + i)), h1 = gfmap(_mm512_loadu_si512(p + i + 64));
        __m512i h2 = gfmap(_mm512_loadu_si512(p + i + 128)), h3 = gfmap(_mm512_loadu_si512(p + i + 192));
        X7(l0, h0, s0, sp);
        X7(l1, h1, s1, s0);
        X7(l2, h2, s2, s1);
        X7(l3, h3, sp, s2);
    }
#undef X7
    unsigned long long laps = l0 + l1 + l2 + l3;
    for (; i + 64 <= n; i += 64) {
        __m512i h = gfmap(_mm512_loadu_si512(p + i)), s = _mm512_permutexvar_epi8(rot1, h);
        laps += (unsigned long long)_mm_popcnt_u64(_cvtmask64_u64(
            _mm512_cmple_epu8_mask(h, _mm512_mask_blend_epi8(1ULL, s, sp))));
        sp = s;
    }
    if (i < n) {
        __mmask64 m = (1ULL << (n - i)) - 1;
        __m512i h = gfmap(_mm512_maskz_loadu_epi8(m, p + i)), s = _mm512_permutexvar_epi8(rot1, h);
        laps += (unsigned long long)_mm_popcnt_u64(_cvtmask64_u64(
            _mm512_mask_cmple_epu8_mask(m, h, _mm512_mask_blend_epi8(1ULL, s, sp))));
    }
    *a1 = 6 * laps + ROT[p[n - 1] & 31] - 6;
    *a2 = 6 * (unsigned long long)n - 5;
}
#endif

#if defined(__x86_64__) && defined(__AVX512BW__) && defined(__GFNI__) && defined(__AVX512VBMI__)
/* ---- x8 (tried, slower): four vector slots, the cross-line pair in scalar code ----
   vpermb rotates the mapped block and the compare skips byte 0, so each block needs only a map, the
   rotation, the compare and the count (design C's 4-slot shape from superopt/x86lanes.py, outside this repo,
   without a split load). The pair across each cache line, the previous block's last letter and this block's
   first, goes through a 64 KB table indexed by the two bytes. It agrees with v0 but is slower than x7:
   the scalar work costs more than the slot it saves. */
static uint8_t LAP16[65536];            /* LAP16[prev | cur << 8] = lap(prev, cur) for letter bytes */
static void x8_init(void)
{
    static int done;
    if (done) return;
    done = 1;
    const char *cyc = "oygbvr";
    for (int a = 0; a < 6; a++)
        for (int c = 0; c < 6; c++) LAP16[(uint8_t)cyc[a] | (uint8_t)cyc[c] << 8] = (uint8_t)(c <= a);
}
#define X8_BODY(BND)                                                                                    \
    if (n < 64 || _mm512_cmpeq_epi8_mask(_mm512_loadu_si512(p), _mm512_set1_epi8('o')) == 0) {          \
        solve_x2(p, n, a1, a2);                                                                          \
        return;                                                                                          \
    }                                                                                                    \
    x8_init();                                                                                           \
    const __m512i rot1 = _mm512_set_epi8(62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, \
        46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23,   \
        22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 63);            \
    unsigned long long l0 = 1, l1 = 0, l2 = 0, l3 = 0, sb = 0;  /* red before letter 0: always a lap */ \
    size_t i = 0;                                                                                        \
    for (; i + 256 <= n; i += 256) {                                                                     \
        __m512i h0 = gfmap(_mm512_loadu_si512(p + i)), h1 = gfmap(_mm512_loadu_si512(p + i + 64));      \
        __m512i h2 = gfmap(_mm512_loadu_si512(p + i + 128)), h3 = gfmap(_mm512_loadu_si512(p + i + 192));\
        l0 += _mm_popcnt_u64(_cvtmask64_u64(_mm512_mask_cmple_epu8_mask(~1ULL, h0, _mm512_permutexvar_epi8(rot1, h0)))); \
        l1 += _mm_popcnt_u64(_cvtmask64_u64(_mm512_mask_cmple_epu8_mask(~1ULL, h1, _mm512_permutexvar_epi8(rot1, h1)))); \
        l2 += _mm_popcnt_u64(_cvtmask64_u64(_mm512_mask_cmple_epu8_mask(~1ULL, h2, _mm512_permutexvar_epi8(rot1, h2)))); \
        l3 += _mm_popcnt_u64(_cvtmask64_u64(_mm512_mask_cmple_epu8_mask(~1ULL, h3, _mm512_permutexvar_epi8(rot1, h3)))); \
        if (i) sb += BND(p + i);                                                                         \
        sb += BND(p + i + 64) + BND(p + i + 128) + BND(p + i + 192);                                     \
    }                                                                                                    \
    for (; i < n; i += 64) {                                                                             \
        __mmask64 m = n - i >= 64 ? ~0ULL : (1ULL << (n - i)) - 1;                                       \
        __m512i h = gfmap(_mm512_maskz_loadu_epi8(m, p + i));                                            \
        l0 += _mm_popcnt_u64(_cvtmask64_u64(_mm512_mask_cmple_epu8_mask(m & ~1ULL, h, _mm512_permutexvar_epi8(rot1, h)))); \
        if (i) sb += BND(p + i);                                                                         \
    }                                                                                                    \
    *a1 = 6 * (l0 + l1 + l2 + l3 + sb) + ROT[p[n - 1] & 31] - 6;                                         \
    *a2 = 6 * (unsigned long long)n - 5;
static inline unsigned bnd_word(const uint8_t *q) { uint16_t w; memcpy(&w, q - 1, 2); return LAP16[w]; }
static void solve_x8(const uint8_t *p, size_t n, unsigned long long *a1, unsigned long long *a2) { X8_BODY(bnd_word) }
#endif

/* ---- tests ---- */

static unsigned long long rng = 88172645463325252ULL;
static unsigned long long xorshift(void)
{
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    return rng;
}

typedef void (*solver)(const uint8_t *, size_t, unsigned long long *, unsigned long long *);

static int check(const char *name, solver f, const uint8_t *p, size_t n)
{
    unsigned long long w1, w2, g1, g2;
    solve_v0(p, n, &w1, &w2);
    f(p, n, &g1, &g2);
    if (g1 != w1 || g2 != w2) {
        fprintf(stderr, "%s wrong at n = %zu: got %llu %llu, v0 %llu %llu\n", name, n, g1, g2, w1, w2);
        return 0;
    }
    return 1;
}

static int run_tests(const uint8_t *input, size_t n_input, solver f, const char *name)
{
    static uint8_t buf[9000];
    int ok = check(name, f, input, n_input);
    const char *alphabets[] = { "roygbv", "rob", "r", "o", "yg", "rv", "ogbv" };
    for (int round = 0; round < 3 && ok; round++)
        for (size_t n = 0; n <= 1100 && ok; n++) {
            const char *al = alphabets[xorshift() % 7];
            size_t m = strlen(al);
            for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)al[xorshift() % m];
            ok = check(name, f, buf, n);
        }
    for (int t = 0; t < 200 && ok; t++) {
        size_t n = 4000 + xorshift() % 5000;
        const char *al = alphabets[xorshift() % 7];
        size_t m = strlen(al);
        for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)al[xorshift() % m];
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

/* macOS: this process's instructions retired and core cycles (proc_pid_rusage, no root needed,
   as in Day 1). Elsewhere both read 0 and only the clock-based cycles are shown. */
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
static double g_ins, g_cyc;                       /* per call, from the counters (best repeat) */

static double time_solver(solver f)
{
    unsigned long long a, b;
    long iters = 1;
    for (;;) {
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) { f(g_p, g_n, &a, &b); sink += a + b; }
        if (now_ns() - t0 > 2e7 || iters > (1L << 30)) break;
        iters *= 2;
    }
    double best = 1e300;
    g_ins = g_cyc = 1e300;
    for (int k = 0; k < 15; k++) {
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
#define A1 "add %1, %0\n"   /* register operand: Golden Cove-class cores fold immediate adds */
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
    const char *path = argc > 1 ? argv[1] : "02/input.txt";
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); return 1; }
    static uint8_t data[1 << 16] __attribute__((aligned(64)));
    size_t n = fread(data, 1, sizeof data, f);
    fclose(f);
    while (n > 0 && (data[n - 1] == '\n' || data[n - 1] == '\r' || data[n - 1] == ' ')) n--;

    unsigned long long a1, a2;
    solve_v0(data, n, &a1, &a2);
    printf("input %s: %zu letters; part 1 %llu, part 2 %llu\n", path, n, a1, a2);

    struct { const char *name; solver f; } v[] = {
        { "v0 (day02.c, from memory)", solve_v0 },
        { "v1 scalar one pass", solve_v1 },
#if defined(__aarch64__)
        { "v2 NEON", solve_v2 },
        { "v3 NEON, superoptimized", solve_v3 },
        { "v4 NEON + integer units", solve_v4 },
#endif
#if defined(__x86_64__) && defined(__AVX2__)
        { "x1 AVX2 (vpshufb)", solve_x1 },
#endif
#if defined(__x86_64__) && defined(__AVX512BW__) && defined(__GFNI__) && defined(__AVX512VBMI__)
        { "x2 AVX-512 + GFNI", solve_x2 },
        { "x3 AVX-512 + GFNI, orange", solve_x3 },
        { "x4 AVX-512 vpermb, orange", solve_x4 },
        { "x5 AVX-512, ports balanced", solve_x5 },
#if defined(__AVX512VBMI2__)
        { "x6 AVX-512, aligned loads", solve_x6 },
#endif
        { "x7 AVX-512, vpermb + blend", solve_x7 },
        { "x8 rotate + scalar pair (slower)", solve_x8 },
#endif
    };
    size_t nv = sizeof v / sizeof v[0];
    for (size_t k = 1; k < nv; k++) {
        if (!run_tests(data, n, v[k].f, v[k].name)) return 2;
        printf("%s: agrees with v0 on the input and on 3 x 1101 + 200 random programs\n", v[k].name);
    }

#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);   /* prefer a performance core */
#endif
    double ghz = measure_ghz();
    g_p = data;
    g_n = n;
    printf("clock: %.2f GHz (dependent adds)\n", ghz);
    printf("%-28s %10s %10s %14s %12s %14s %6s\n", "", "ns", "cycles", "cycles/letter",
           "instructions", "counter cycles", "IPC");
    for (size_t k = 0; k < nv; k++) {
        double t = time_solver(v[k].f);
        printf("%-28s %10.1f %10.0f %14.3f", v[k].name, t, t * ghz, t * ghz / (double)n);
        if (g_cyc > 0 && g_cyc < 1e299)
            printf(" %12.0f %14.0f %6.2f", g_ins, g_cyc, g_ins / g_cyc);
        printf("\n");
    }
#if defined(__x86_64__)
    size_t b64 = (n + 63) / 64;
    printf("floors (02/Day02/X86.lean, ports 0 and 5): x5 %zu cycles (%zu blocks of 64, 4 vector ops each); "
           "x6, x7 %zu cycles (5 each; any kernel without a split load, `aligned_floor`); vpermt2b shift %zu cycles\n",
           2 * b64, b64, (5 * b64 + 1) / 2, 3 * b64);
#else
    size_t blocks = (n + 15) / 16;
    printf("floors (02/Day02/Roofline.lean): any algorithm %zu cycles (%zu loads, 3 per cycle); "
           "the v2 kernel %zu cycles (%zu SIMD ops, 4 per cycle); the v3 kernel %zu cycles "
           "(%zu SIMD ops)\n", (blocks + 2) / 3, blocks, (6 * blocks + 3) / 4, 6 * blocks,
           (4 * blocks + 3) / 4, 4 * blocks);
#endif
    return 0;
}
#endif
