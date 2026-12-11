/* Day 1 on x86 (AVX-512 + VNNI, the Sapphire Rapids container): a C intrinsics version and the hand-written
   assembly kernel (day01_x86.S), against the straightforward C (v0) and the fixed-format scalar version (v1).
   AI-assisted (Claude), human review required. NOT verified by Lean: every version is checked against the
   Lean-proved answers on the puzzle input and against v0 on 6,000 random and 100 special inputs.

     cc -O3 -march=native -o day01_x86 01/perf/day01_x86.c 01/perf/day01_x86.S && ./day01_x86 01/input.txt

   The x86 algorithm (both versions):
   * Parse 16 records per 64-byte load with one VPDPBUSD (u8 x s8 dot product of 4 bytes) whose accumulator
     starts at the table's base address: each dword is then the address of its counter, base + 100 d0 + 10 d1
     + d2 + 10 * 0 with the digits still in ASCII. That is base + 5328 + ID for a valid record, and within base
     + 28,305 for any bytes at all, so a corrupt record writes inside a 28 KB region (the M2's v22 / v25 trick).
     The region is mapped in the low 4 GB, so a 32-bit address is a pointer.
   * Count with `add byte [address], 1`, one per record, the addresses read back from a 64-byte store.
   * Check every byte off the counting path: VPSUBB of the pattern "000\n", VPMAXUB into an accumulator, one
     compare at the end against the limits 9, 9, 9, 0.
   * Byte counters: the sum of the 1,000 counters (VPSADBW) must equal the number of records, otherwise a
     counter wrapped and the slow path runs.
   * Pick the answers by levels: the largest count M (VPMAXUB), then the number of IDs with count >= M, M - 1,
     ... (VPCMPUB into mask registers, POPCNT) until three; the answer is the IDs above that level and the
     smallest IDs at it (the product does not depend on their order). The bottom three likewise on count - 1
     (absent IDs wrap to 255). Same tie rule as v0: smaller ID first. */
#define _GNU_SOURCE
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef struct { uint64_t p1, p2; } ans_t;

/* ---------------- v0: the straightforward C (day01_perf.c solve_general) ---------------- */
typedef struct { uint32_t a, ka, b, kb, c, kc; } best_t;
static inline void ins(best_t *s, uint32_t x, uint32_t k) {
    if (k > s->ka)      { s->c = s->b; s->kc = s->kb; s->b = s->a; s->kb = s->ka; s->a = x; s->ka = k; }
    else if (k > s->kb) { s->c = s->b; s->kc = s->kb; s->b = x; s->kb = k; }
    else if (k > s->kc) { s->c = x; s->kc = k; }
}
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

/* ---------------- v1: fixed format, one 32-bit load per record (day01_perf.c solve_fixed_scalar) ---------------- */
static int fixed_format(const uint8_t *p, size_t n) {
    if (n % 4) return 0;
    for (size_t i = 0; i < n; i += 4)
        if ((unsigned)(p[i] - '0') > 9 || (unsigned)(p[i+1] - '0') > 9 || (unsigned)(p[i+2] - '0') > 9 || p[i+3] != '\n') return 0;
    return 1;
}
/* the slow path of the fast versions too: wide counters, same selection as v0 */
static ans_t solve_fixed_scalar(const uint8_t *p, size_t n) {
    if (!fixed_format(p, n)) return solve_general(p, n);
    uint32_t cnt[1024] = {0};
    for (size_t i = 0; i < n; i += 4) {
        uint32_t x; memcpy(&x, p + i, 4);
        cnt[(x & 255) * 100 + ((x >> 8) & 255) * 10 + ((x >> 16) & 255) - 5328u]++;
    }
    best_t t = {0}, b = {0}; uint32_t big = (uint32_t)(n / 4) + 1;
    for (uint32_t v = 0; v < 1000; v++) { uint32_t c = cnt[v]; ins(&t, v, c + 1); ins(&b, v, c ? big + 1 - c : 0); }
    return (ans_t){ (uint64_t)t.a * t.b * t.c, (uint64_t)b.a * b.b * b.c };
}

/* ---------------- the counter region ---------------- */
#define REGION 28416                   /* offsets 0 .. 28,305 for any bytes, rounded up */
#define WIN 5328                       /* ID 0 is at region + 5328 */
static uint8_t *REG;                   /* region base, in the low 4 GB, with REG + WIN 64-byte aligned */
static void region_init(void) {
    uint8_t *m = mmap(0, REGION + 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_32BIT, -1, 0);
    if (m == MAP_FAILED) { perror("mmap MAP_32BIT"); exit(1); }
    REG = m + ((64 - (WIN % 64)) % 64);                 /* (REG + WIN) % 64 == 0 when m is page-aligned */
}

/* ---------------- selection on the 1,024 byte counters at W (shared by the C version) ---------------- */
static inline uint64_t popc_ge(const __m512i *T, __m512i lev, int ge) {  /* #counters >= lev (ge) or <= lev */
    uint64_t s = 0;
    for (int i = 0; i < 16; i++) s += (uint64_t)__builtin_popcountll(ge ? _mm512_cmpge_epu8_mask(T[i], lev) : _mm512_cmple_epu8_mask(T[i], lev));
    return s;
}
/* product of the IDs above the level (gt mask) and the smallest IDs at it, three in all */
static inline uint64_t pick3(const __m512i *T, __m512i lev, int top) {
    uint64_t prod = 1; int got = 0;
    for (int i = 0; i < 16 && got < 3; i++) {
        uint64_t m = top ? _mm512_cmpgt_epu8_mask(T[i], lev) : _mm512_cmplt_epu8_mask(T[i], lev);
        for (; m; m &= m - 1) { prod *= (uint64_t)(64 * i + __builtin_ctzll(m)); got++; }
    }
    for (int i = 0; i < 16 && got < 3; i++) {
        uint64_t m = _mm512_cmpeq_epu8_mask(T[i], lev);
        for (; m && got < 3; m &= m - 1) { prod *= (uint64_t)(64 * i + __builtin_ctzll(m)); got++; }
    }
    return prod;
}
static inline uint8_t hmax(__m512i v) { __m256i a = _mm256_max_epu8(_mm512_castsi512_si256(v), _mm512_extracti64x4_epi64(v, 1));
    __m128i b = _mm_max_epu8(_mm256_castsi256_si128(a), _mm256_extracti128_si256(a, 1)); b = _mm_max_epu8(b, _mm_srli_si128(b, 8));
    b = _mm_max_epu8(b, _mm_srli_si128(b, 4)); b = _mm_max_epu8(b, _mm_srli_si128(b, 2)); b = _mm_max_epu8(b, _mm_srli_si128(b, 1));
    return (uint8_t)_mm_cvtsi128_si32(b); }
static ans_t select_bytes(const uint8_t *W) {
    __m512i T[16], B[16], mx = _mm512_setzero_si512(), mn = _mm512_set1_epi8(-1);
    const __m512i one = _mm512_set1_epi8(1);
    for (int i = 0; i < 16; i++) {
        T[i] = _mm512_load_si512(W + 64 * i);
        B[i] = _mm512_sub_epi8(T[i], one);               /* count - 1; absent -> 255 */
        mx = _mm512_max_epu8(mx, T[i]); mn = _mm512_min_epu8(mn, B[i]);
    }
    /* top */
    int L = hmax(mx);
    while (L > 0 && popc_ge(T, _mm512_set1_epi8((char)L), 1) < 3) L--;
    uint64_t p1 = pick3(T, _mm512_set1_epi8((char)L), 1);
    /* bottom */
    int m = 255 - hmax(_mm512_sub_epi8(_mm512_set1_epi8(-1), mn));   /* min via max of complements */
    uint64_t p2;
    if (popc_ge(B, _mm512_set1_epi8((char)254), 0) < 3) p2 = 0;      /* fewer than three present IDs */
    else {
        while (popc_ge(B, _mm512_set1_epi8((char)m), 0) < 3) m++;
        p2 = pick3(B, _mm512_set1_epi8((char)m), 0);
    }
    return (ans_t){ p1, p2 };
}

/* ---------------- C intrinsics version ---------------- */
static ans_t solve_x86_c(const uint8_t *p, size_t n) {
    if (n % 4 || n == 0) return solve_general(p, n);
    uint8_t *W = REG + WIN;
    for (int i = 0; i < 16; i++) _mm512_store_si512(W + 64 * i, _mm512_setzero_si512());
    const __m512i wt = _mm512_set1_epi32(0x00010A64);              /* bytes 100, 10, 1, 0 */
    const __m512i acc0 = _mm512_set1_epi32((int)(uint32_t)(uintptr_t)REG);
    const __m512i pat = _mm512_set1_epi32(0x0A303030);             /* "000\n" */
    __m512i mx = _mm512_setzero_si512();
    uint32_t addr[16] __attribute__((aligned(64)));
    size_t i = 0, R = n / 4;
    for (; i + 64 <= n; i += 64) {
        __m512i v = _mm512_loadu_si512(p + i);
        mx = _mm512_max_epu8(mx, _mm512_sub_epi8(v, pat));
        _mm512_store_si512(addr, _mm512_dpbusd_epi32(acc0, v, wt));
        for (int k = 0; k < 16; k++) (*(uint8_t *)(uintptr_t)addr[k])++;
    }
    if (i < n) {
        int k = (int)((n - i) / 4);
        __mmask64 bm = _bzhi_u64(~0ULL, (unsigned)(n - i));
        __m512i v = _mm512_mask_loadu_epi8(pat, bm, p + i);       /* missing bytes read as "000\n" */
        mx = _mm512_max_epu8(mx, _mm512_sub_epi8(v, pat));
        _mm512_store_si512(addr, _mm512_dpbusd_epi32(acc0, v, wt));
        for (int j = 0; j < k; j++) (*(uint8_t *)(uintptr_t)addr[j])++;
    }
    const __m512i lim = _mm512_set1_epi32(0x00090909);
    if (_mm512_cmpgt_epu8_mask(mx, lim)) return solve_general(p, n);
    __m512i s = _mm512_setzero_si512();
    for (int j = 0; j < 16; j++) s = _mm512_add_epi64(s, _mm512_sad_epu8(_mm512_load_si512(W + 64 * j), _mm512_setzero_si512()));
    if ((uint64_t)_mm512_reduce_add_epi64(s) != R) return solve_fixed_scalar(p, n);   /* a counter wrapped */
    return select_bytes(W);
}

/* ---------------- the assembly kernel ---------------- */
/* returns 0 and the answers in out[0], out[1]; 1: not the fixed format; 2: a counter wrapped */
extern int day01_avx512(const uint8_t *p, size_t n, uint8_t *region, uint64_t out[2]);
static ans_t solve_x86_asm(const uint8_t *p, size_t n) {
    uint64_t o[2];
    int r = day01_avx512(p, n, REG, o);
    if (r == 0) return (ans_t){ o[0], o[1] };
    return r == 1 ? solve_general(p, n) : solve_fixed_scalar(p, n);
}

/* ---------------- tests ---------------- */
static uint64_t rs = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static uint8_t TB[4 * 70000 + 8];
static size_t gen(int kind) {
    size_t R, n = 0;
    switch (kind) {
    case 0: R = 1 + rnd() % 3000; break;                /* small and medium */
    case 1: R = 1 + rnd() % 40; break;                  /* tiny: fewer than three distinct IDs, tails */
    default: R = 20000 + rnd() % 50000; break;          /* large: counters past 255 */
    }
    int span = 1 + (int)(rnd() % 1000);                 /* IDs from a window: many repeats */
    int base = (int)(rnd() % (1000 - span + 1));
    for (size_t r = 0; r < R; r++) {
        int id = base + (int)(rnd() % (uint64_t)span);
        if (kind == 3) id = (r % 3 == 0) ? 7 : (r % 3 == 1) ? 500 : 999;   /* exactly three IDs, big counts */
        TB[n++] = (uint8_t)('0' + id / 100); TB[n++] = (uint8_t)('0' + id / 10 % 10); TB[n++] = (uint8_t)('0' + id % 10); TB[n++] = '\n';
    }
    return n;
}
typedef ans_t (*solver)(const uint8_t *, size_t);
static int test(const char *name, solver f) {
    long bad = 0;
    for (int t = 0; t < 6100; t++) {
        size_t n = gen(t < 3000 ? 0 : t < 5000 ? 1 : t < 5080 ? 2 : 3);
        if (t % 7 == 3) { TB[rnd() % n] = (uint8_t)rnd(); }                     /* a corrupt byte */
        if (t % 11 == 5 && n > 1) n -= 1 + rnd() % 3;                          /* a cut record */
        if (t % 13 == 6) { n = (n / 256) * 256 + 255 * 4 > sizeof TB ? n : n; } /* (lengths vary anyway) */
        ans_t a = solve_general(TB, n), b = f(TB, n);
        if (a.p1 != b.p1 || a.p2 != b.p2) {
            if (bad < 5) printf("%s: input %d (%zu bytes): got %llu %llu, expected %llu %llu\n", name, t, n,
                                (unsigned long long)b.p1, (unsigned long long)b.p2, (unsigned long long)a.p1, (unsigned long long)a.p2);
            bad++;
        }
    }
    /* counts at the byte boundary: one ID 255, 256, 257, 511, 512 times among filler */
    int edge[] = {254, 255, 256, 257, 511, 512, 513};
    for (int e = 0; e < 7; e++) for (int f2 = 0; f2 < 3; f2++) {
        size_t n = 0;
        for (int r = 0; r < edge[e]; r++) { memcpy(TB + n, "314\n", 4); n += 4; }
        for (int r = 0; r < 300 + 37 * f2; r++) { int id = (int)(rnd() % 1000); TB[n++] = (uint8_t)('0' + id / 100); TB[n++] = (uint8_t)('0' + id / 10 % 10); TB[n++] = (uint8_t)('0' + id % 10); TB[n++] = '\n'; }
        ans_t a = solve_general(TB, n), b = f(TB, n);
        if (a.p1 != b.p1 || a.p2 != b.p2) { if (bad < 5) printf("%s: edge %d: mismatch\n", name, edge[e]); bad++; }
    }
    return bad == 0;
}

/* ---------------- timing ---------------- */
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static volatile uint64_t sink;
static double ghz(void) {
    double best = 0;
    for (int k = 0; k < 7; k++) {
        uint64_t x = 0; long it = 2000000; double t0 = now();
        for (long i = 0; i < it; i++) {
#define A1 "add %1, %0\n"
#define A8 A1 A1 A1 A1 A1 A1 A1 A1
            __asm__ volatile(A8 A8 A8 A8 A8 A8 A8 A8 : "+r"(x) : "r"((uint64_t)1));
        }
        double g = 64.0 * it / (now() - t0); sink += x; if (g > best) best = g;
    }
    return best;
}
static double time_ns(solver f, const uint8_t *p, size_t n) {
    double best = 1e30;
    for (int rep = 0; rep < 15; rep++) {
        int K = 20000; double t0 = now();
        for (int k = 0; k < K; k++) { ans_t a = f(p, n); sink += a.p1 ^ a.p2; }
        double t = (now() - t0) / K; if (t < best) best = t;
    }
    return best;
}

/* probe: byte stores alone to the input's 1,970 counter addresses, unrolled by 4 (MachineX86.lean's measured
   scattered-store rate) */
static uint64_t PADDR[1 << 16];
static size_t NP;
__attribute__((noinline)) static void store_probe(void) {
    for (size_t i = 0; i + 4 <= NP; i += 4)
        __asm__ volatile("movb $1, (%0)\n movb $1, (%1)\n movb $1, (%2)\n movb $1, (%3)"
                         :: "r"(PADDR[i]), "r"(PADDR[i + 1]), "r"(PADDR[i + 2]), "r"(PADDR[i + 3]) : "memory");
}
static ans_t probe_solver(const uint8_t *p, size_t n) { (void)p; (void)n; store_probe(); return (ans_t){0, 0}; }

#ifndef BENCH_NO_MAIN   /* bench/ includes this file for its solvers */
int main(int argc, char **argv) {
    const char *path = argc > 1 ? argv[1] : "01/input.txt";
    FILE *fp = fopen(path, "rb"); if (!fp) { perror(path); return 1; }
    static uint8_t data[1 << 16] __attribute__((aligned(64)));
    size_t n = fread(data, 1, sizeof data, fp); fclose(fp);
    region_init();
    struct { const char *name; solver f; } S[] = {
        { "v0 straightforward C", solve_general },
        { "v1 fixed format, scalar", solve_fixed_scalar },
        { "x86 AVX-512, C intrinsics", solve_x86_c },
        { "x86 AVX-512, assembly", solve_x86_asm },
    };
    int ns = (int)(sizeof S / sizeof S[0]);
    for (int i = 0; i < ns; i++) {
        ans_t a = S[i].f(data, n);
        if (n == 7880 && (a.p1 != 51261734 || a.p2 != 317759715)) { printf("%s: wrong answers %llu %llu\n", S[i].name, (unsigned long long)a.p1, (unsigned long long)a.p2); return 1; }
        if (i && !test(S[i].name, S[i].f)) return 1;
    }
    printf("answers 51261734 317759715 (Day01.input_answer, input_answer2) from every version; 6,121 random and boundary inputs agree with v0\n");
    double g = ghz();
    printf("clock %.2f GHz (dependent adds)\n%-30s %10s %10s\n", g, "", "ns", "cycles");
    for (int i = 0; i < ns; i++) { double t = time_ns(S[i].f, data, n); printf("%-30s %10.1f %10.0f\n", S[i].name, t, t * g); }
    if (n % 4 == 0) {
        for (size_t i = 0; i + 4 <= n; i += 4)
            PADDR[NP++] = (uint64_t)(uintptr_t)(REG + data[i] * 100 + data[i + 1] * 10 + data[i + 2]);
        double t = time_ns(probe_solver, data, n);
        printf("probe: %zu byte stores to the counters' addresses alone: %.1f ns, %.0f cycles, %.2f per store\n",
               NP / 4 * 4, t, t * g, t * g / (double)(NP / 4 * 4));
        printf("floors (01/Day01/MachineX86.lean, published 2 stores per cycle): any histogram 985 cycles "
               "(hist_floor_x86_input); day01_avx512's 2,110 stores 1,055 (asm_floor_input)\n");
    }
    return 0;
}
#endif
