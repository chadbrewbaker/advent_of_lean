/* Day 9, v3 to v7: the bit-parallel rows, for rows of NW 64-bit words (NW = 4 unless defined: 1, 2 or 4).
   day09_fast.c includes this once at NW = 4 and, through day09_narrow.h, again at NW = 2 and NW = 1 with every
   name suffixed, for v9's choice of width by the board's. Not a stand-alone header: it uses day09_fast.c's
   d9_init, TEXT, p1_v2 and the rest. AI-assisted (Claude), human review required. */
/* ---------------------------------------------------------------- v3: bit-parallel rows */

#ifndef NW
#define NW 4
#endif
#ifndef MAXR
#define MAXR 254
#endif
typedef struct { u64 w[NW]; } row_t;
static row_t VK3[MAXR + 2], VO3[MAXR + 2];   /* VK3[r]: edges between rows r - 1 and r (row -1 and row H: border) */
static row_t HK3[MAXR], HO3[MAXR];           /* bit c: the edge between columns c and c + 1 */
static row_t DMG3[MAXR], SHP3[MAXR][6];      /* damaged tiles; intact traces of each shape */
static u8 DIRTY3[MAXR + 2];
static int W3, H3, N3;
static int sp3;
static int stk3[MAXR + 2];
static u64 COLBIT[8][NW];                    /* columns with bit k of their number set */

static inline row_t shl1(row_t a, u64 in)
{
    row_t o;
    o.w[0] = a.w[0] << 1 | in;
    for (int k = 1; k < NW; k++) o.w[k] = a.w[k] << 1 | a.w[k - 1] >> 63;
    return o;
}
static inline row_t shr1(row_t a)
{
    row_t o;
    for (int k = 0; k < NW - 1; k++) o.w[k] = a.w[k] >> 1 | a.w[k + 1] << 63;
    o.w[NW - 1] = a.w[NW - 1] >> 1;
    return o;
}

/* cost of each shape, and its connected sides: up, down, left, right */
static const int SHC[6] = { 2, 3, 5, 7, 11, 13 };
static const char SHCH[6] = { '|', '-', 'F', '7', 'L', 'J' };

static int parse3(void)
{
    const u8 *t = (const u8 *)TEXT;
    int W = 0;
    while ((size_t)W < TLEN && t[W] != '\n') W++;
    int P = W + 1, H = (int)((TLEN + 1) / (size_t)P);
    if (W < 1 || W > 64 * NW || H > MAXR) return 0;
    W3 = W; H3 = H;
    static row_t KN[MAXR], RO[MAXR], LO[MAXR], UO[MAXR], DO[MAXR];
    int N = 0;
    for (int r = 0; r < H; r++) {
        row_t kn = {{0}}, ro = {{0}}, lo = {{0}}, uo = {{0}}, dO = {{0}}, dm = {{0}};
        row_t sh[6]; memset(sh, 0, sizeof sh);
        const u8 *row = t + (size_t)r * P;
        for (int c = 0; c < W; c++) {
            u8 k = SIDES[row[c]];
            u64 b = 1ULL << (c & 63); int w = c >> 6;
            if (k == 0) { dm.w[w] |= b; N++; continue; }
            kn.w[w] |= b;
            if (k == 0x55) continue;
            N++;
            if ((k & 3) == 2) uo.w[w] |= b;
            if (((k >> 2) & 3) == 2) dO.w[w] |= b;
            if (((k >> 4) & 3) == 2) lo.w[w] |= b;
            if ((k >> 6) == 2) ro.w[w] |= b;
            for (int s = 0; s < 6; s++) if (SHCH[s] == row[c]) sh[s].w[w] |= b;
        }
        for (int c = W; c < 64 * NW; c++) kn.w[c >> 6] |= 1ULL << (c & 63);      /* past the row: obstructions */
        KN[r] = kn; RO[r] = ro; LO[r] = lo; UO[r] = uo; DO[r] = dO; DMG3[r] = dm;
        memcpy(SHP3[r], sh, sizeof sh);
    }
    for (int r = 0; r < H; r++) {
        row_t kn1 = shr1(KN[r]), lo1 = shr1(LO[r]);
        for (int k = 0; k < NW; k++) {
            HK3[r].w[k] = KN[r].w[k] | kn1.w[k];
            HO3[r].w[k] = RO[r].w[k] | lo1.w[k];
        }
        /* the last column's right edge, and every edge past it, is known */
        for (int c = W - 1; c < 64 * NW; c++) HK3[r].w[c >> 6] |= 1ULL << (c & 63);
    }
    for (int k = 0; k < NW; k++) { VK3[0].w[k] = ~0ULL; VO3[0].w[k] = 0; VK3[H].w[k] = ~0ULL; VO3[H].w[k] = 0; }
    for (int r = 1; r < H; r++)
        for (int k = 0; k < NW; k++) {
            VK3[r].w[k] = KN[r - 1].w[k] | KN[r].w[k];
            VO3[r].w[k] = DO[r - 1].w[k] | UO[r].w[k];
        }
    N3 = N;
    return 1;
}

static void pair3(int x, int y);
static int two3;

/* a new connection between tiles a and b (index r * 256 + c) */
static inline void new_on3(int a, int b) { if (two3) pair3(a, b); }

static inline void mark3(int r) { if (r >= 0 && r < H3 && !DIRTY3[r]) { DIRTY3[r] = 1; stk3[sp3++] = r; } }

static void each_bit(const u64 *m, int r, int dr, int dc)
{
    for (int k = 0; k < NW; k++) {
        u64 x = m[k];
        while (x) {
            int c = k * 64 + __builtin_ctzll(x);
            x &= x - 1;
            int a = r * 256 + c;
            new_on3(a, a + dr * 256 + dc);
        }
    }
}

/* the two rules over row r until its own edges stop changing */
static void update3(int r)
{
    for (;;) {
        row_t uK = VK3[r], uO = VO3[r], dK = VK3[r + 1], dO = VO3[r + 1], rK = HK3[r], rO = HO3[r];
        row_t lK = shl1(HK3[r], 1), lO = shl1(HO3[r], 0);
        row_t su_off, su_on, sd_off, sd_on, sl_off, sl_on, sr_off, sr_on;
        u64 any = 0;
        for (int k = 0; k < NW; k++) {
            u64 a = uO.w[k], b = dO.w[k], c = lO.w[k], d = rO.w[k];
            u64 on2 = (a & b) | (c & d) | ((a | b) & (c | d));
            u64 fa = uK.w[k] & ~a, fb = dK.w[k] & ~b, fc = lK.w[k] & ~c, fd = rK.w[k] & ~d;
            u64 off2 = (fa & fb) | (fc & fd) | ((fa | fb) & (fc | fd));
            u64 dm = DMG3[r].w[k];
            u64 toOff = on2 & dm, toOn = off2 & dm & ~on2;
            su_off.w[k] = toOff & ~uK.w[k]; su_on.w[k] = toOn & ~uK.w[k];
            sd_off.w[k] = toOff & ~dK.w[k]; sd_on.w[k] = toOn & ~dK.w[k];
            sl_off.w[k] = toOff & ~lK.w[k]; sl_on.w[k] = toOn & ~lK.w[k];
            sr_off.w[k] = toOff & ~rK.w[k]; sr_on.w[k] = toOn & ~rK.w[k];
            any |= su_off.w[k] | su_on.w[k] | sd_off.w[k] | sd_on.w[k] | sl_off.w[k] | sl_on.w[k] | sr_off.w[k] | sr_on.w[k];
        }
        if (!any) return;
        row_t l_off = shr1(sl_off), l_on = shr1(sl_on);
        u64 chu = 0, chd = 0, chh = 0;
        for (int k = 0; k < NW; k++) {
            u64 u = su_off.w[k] | su_on.w[k], d = sd_off.w[k] | sd_on.w[k], h = sr_off.w[k] | sr_on.w[k] | l_off.w[k] | l_on.w[k];
            VK3[r].w[k] |= u; VO3[r].w[k] |= su_on.w[k];
            VK3[r + 1].w[k] |= d; VO3[r + 1].w[k] |= sd_on.w[k];
            HK3[r].w[k] |= h; HO3[r].w[k] |= sr_on.w[k] | l_on.w[k];
            chu |= u; chd |= d; chh |= h;
        }
        if (two3) {
            each_bit(su_on.w, r, -1, 0);
            each_bit(sd_on.w, r, 1, 0);
            row_t h_on;                                  /* an edge set from both its tiles is one new connection */
            for (int k = 0; k < NW; k++) h_on.w[k] = sr_on.w[k] | l_on.w[k];
            each_bit(h_on.w, r, 0, 1);
        }
        if (chu) mark3(r - 1);
        if (chd) mark3(r + 1);
        if (!chh) return;
    }
}

static int oth3[256 * 256], plen3[256 * 256];

static void set_off3(int a, int b)                 /* a < b adjacent: the edge between them is not connected */
{
    int r = a >> 8, c = a & 255;
    if (b == a + 1) {
        if (HK3[r].w[c >> 6] >> (c & 63) & 1) return;
        HK3[r].w[c >> 6] |= 1ULL << (c & 63);
        mark3(r);
    } else {
        if (VK3[r + 1].w[c >> 6] >> (c & 63) & 1) return;
        VK3[r + 1].w[c >> 6] |= 1ULL << (c & 63);
        mark3(r); mark3(r + 1);
    }
}

static void pair3(int x, int y)
{
    int ox = oth3[x], oy = oth3[y];
    if (ox == y) return;
    int L = plen3[x] + plen3[y];
    oth3[ox] = oy; oth3[oy] = ox; plen3[ox] = plen3[oy] = L;
    if (L >= N3) return;
    int lo = ox < oy ? ox : oy, hi = ox < oy ? oy : ox;
    if (hi == lo + 1 || hi == lo + 256) set_off3(lo, hi);
}

static void run3(int two)
{
    two3 = two; sp3 = 0;
    memset(DIRTY3, 0, sizeof DIRTY3);
    if (two) {
        for (int r = 0; r < H3; r++) for (int c = 0; c < W3; c++) { oth3[r * 256 + c] = r * 256 + c; plen3[r * 256 + c] = 1; }
        for (int r = 0; r < H3; r++) { each_bit(HO3[r].w, r, 0, 1); if (r + 1 < H3) each_bit(VO3[r + 1].w, r, 1, 0); }
    }
    for (int r = H3 - 1; r >= 0; r--) mark3(r);
    while (sp3) {
        int r = stk3[--sp3];
        DIRTY3[r] = 0;
        update3(r);
    }
}

static u64 total3(void)
{
    u64 t = 0;
    for (int r = 0; r < H3; r++) {
        row_t uK = VK3[r], uO = VO3[r], dK = VK3[r + 1], dO = VO3[r + 1], rK = HK3[r], rO = HO3[r];
        row_t lK = shl1(HK3[r], 1), lO = shl1(HO3[r], 0);
        u64 cnt = 0, col = 0;
        for (int k = 0; k < NW; k++) {
            u64 all = uK.w[k] & dK.w[k] & lK.w[k] & rK.w[k] & DMG3[r].w[k];
            u64 m[6] = { uO.w[k] & dO.w[k], lO.w[k] & rO.w[k], dO.w[k] & rO.w[k], dO.w[k] & lO.w[k], uO.w[k] & rO.w[k], uO.w[k] & lO.w[k] };
            for (int s = 0; s < 6; s++) {
                u64 x = (m[s] & all) | SHP3[r][s].w[k];
                u64 n = (u64)__builtin_popcountll(x), cs = 0;
                for (int b = 0; b < 8; b++) cs += (u64)__builtin_popcountll(x & COLBIT[b][k]) << b;
                cnt += n * (u64)SHC[s]; col += cs * (u64)SHC[s];
            }
        }
        t += cnt * (u64)(1 + r) + 1000 * col;
    }
    return t;
}

static void init3(void)
{
    for (int b = 0; b < 8; b++) for (int k = 0; k < NW; k++) {
        u64 m = 0;
        for (int j = 0; j < 64; j++) if (((k * 64 + j) >> b) & 1) m |= 1ULL << j;
        COLBIT[b][k] = m;
    }
}
static u64 p1_v3(void) { d9_init(); init3(); if (!parse3()) return p1_v2(); run3(0); return total3(); }
static u64 p2_v3(void) { d9_init(); init3(); if (!parse3()) return p2_v2(); run3(1); return total3(); }

/* ---------------------------------------------------------------- v4: v3 with a branch-free parse */

/* a character's class: bit 0 connects up, 1 down, 2 left, 3 right, 4 damaged; obstructions, newlines and
   the zero bytes past the end are 0 (every side known, none connected). Indexed by (ch ^ ch >> 4) & 15,
   which is different for '#' . | - F 7 L J, newline and 0 (1 C B F 2 4 8 E A 0). */
static const u8 CLS16[16] = { 0, 0, 0xA, 0, 6, 0, 0, 0, 9, 0, 0, 3, 0x10, 0, 5, 0xC };

#if defined(__AVX2__)
#include <immintrin.h>
/* the five class planes of 32 characters */
static inline void planes32(const u8 *p, u32 *pl)
{
    __m256i v = _mm256_loadu_si256((const __m256i *)p);
    __m256i idx = _mm256_and_si256(_mm256_xor_si256(v, _mm256_srli_epi16(v, 4)), _mm256_set1_epi8(15));
    __m256i lut = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)CLS16));
    __m256i c = _mm256_shuffle_epi8(lut, idx);
    pl[0] = (u32)_mm256_movemask_epi8(_mm256_slli_epi16(c, 7));
    pl[1] = (u32)_mm256_movemask_epi8(_mm256_slli_epi16(c, 6));
    pl[2] = (u32)_mm256_movemask_epi8(_mm256_slli_epi16(c, 5));
    pl[3] = (u32)_mm256_movemask_epi8(_mm256_slli_epi16(c, 4));
    pl[4] = (u32)_mm256_movemask_epi8(_mm256_slli_epi16(c, 3));
}
#elif defined(__aarch64__)
#include <arm_neon.h>
static inline uint16_t mm16(uint8x16_t t)
{
    static const u8 Wt[16] = { 1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128 };
    uint8x16_t w = vandq_u8(t, vld1q_u8(Wt));
    return (uint16_t)(vaddv_u8(vget_low_u8(w)) | vaddv_u8(vget_high_u8(w)) << 8);
}
static inline void planes32(const u8 *p, u32 *pl)
{
    uint8x16_t lut = vld1q_u8(CLS16);
    for (int h = 0; h < 2; h++) {
        uint8x16_t v = vld1q_u8(p + 16 * h);
        uint8x16_t c = vqtbl1q_u8(lut, vandq_u8(veorq_u8(v, vshrq_n_u8(v, 4)), vdupq_n_u8(15)));
        for (int b = 0; b < 5; b++) {
            u32 m = mm16(vtstq_u8(c, vdupq_n_u8((u8)(1 << b))));
            if (h) pl[b] |= m << 16; else pl[b] = m;
        }
    }
}
#else
static inline void planes32(const u8 *p, u32 *pl)
{
    for (int b = 0; b < 5; b++) pl[b] = 0;
    for (int i = 0; i < 32; i++) {
        u8 c = CLS16[(p[i] ^ p[i] >> 4) & 15];
        for (int b = 0; b < 5; b++) pl[b] |= (u32)((c >> b) & 1) << i;
    }
}
#endif

static int parse4(void)
{
    const u8 *t = (const u8 *)TEXT;
    const u8 *nl = memchr(t, '\n', TLEN);
    int W = nl ? (int)(nl - t) : (int)TLEN;
    int P = W + 1, H = (int)((TLEN + 1) / (size_t)P);
    if (W < 1 || W > 64 * NW || H > MAXR) return 0;
    W3 = W; H3 = H;
    static row_t KN[MAXR + 1], RO[MAXR], LO[MAXR], UO[MAXR], DO[MAXR];
    row_t valid;
    for (int k = 0; k < NW; k++) {
        int lo = k * 64;
        valid.w[k] = W >= lo + 64 ? ~0ULL : W <= lo ? 0 : (1ULL << (W - lo)) - 1;
    }
    int N = 0;
    for (int r = 0; r < H; r++) {
        const u8 *row = t + (size_t)r * P;
        u32 pl[8][5];
        int chunks = (W + 31) / 32;
        for (int j = 0; j < chunks; j++) planes32(row + 32 * j, pl[j]);
        for (int j = chunks; j < 8; j++) for (int b = 0; b < 5; b++) pl[j][b] = 0;
        for (int k = 0; k < NW; k++) {
            u64 m[5];
            for (int b = 0; b < 5; b++) m[b] = ((u64)pl[2 * k][b] | (u64)pl[2 * k + 1][b] << 32) & valid.w[k];
            UO[r].w[k] = m[0]; DO[r].w[k] = m[1]; LO[r].w[k] = m[2]; RO[r].w[k] = m[3]; DMG3[r].w[k] = m[4];
            KN[r].w[k] = ~m[4];
            N += __builtin_popcountll(m[4] | m[0] | m[1] | m[2] | m[3]);
            SHP3[r][0].w[k] = m[0] & m[1]; SHP3[r][1].w[k] = m[2] & m[3]; SHP3[r][2].w[k] = m[1] & m[3];
            SHP3[r][3].w[k] = m[1] & m[2]; SHP3[r][4].w[k] = m[0] & m[3]; SHP3[r][5].w[k] = m[0] & m[2];
        }
    }
    row_t edge_known;                                  /* the last column's right edge and past it */
    for (int k = 0; k < NW; k++) { int lo = k * 64, e = W - 1; edge_known.w[k] = e <= lo ? ~0ULL : e >= lo + 64 ? 0 : ~((1ULL << (e - lo)) - 1); }
    for (int r = 0; r < H; r++) {
        row_t kn1 = shr1(KN[r]), lo1 = shr1(LO[r]);
        for (int k = 0; k < NW; k++) {
            HK3[r].w[k] = KN[r].w[k] | kn1.w[k] | edge_known.w[k];
            HO3[r].w[k] = RO[r].w[k] | lo1.w[k];
        }
    }
    for (int k = 0; k < NW; k++) { VK3[0].w[k] = ~0ULL; VO3[0].w[k] = 0; VK3[H].w[k] = ~0ULL; VO3[H].w[k] = 0; }
    for (int r = 1; r < H; r++)
        for (int k = 0; k < NW; k++) {
            VK3[r].w[k] = KN[r - 1].w[k] | KN[r].w[k];
            VO3[r].w[k] = DO[r - 1].w[k] | UO[r].w[k];
        }
    N3 = N;
    return 1;
}

static void pair4(int x, int y);
static int two4;

/* a new connection between tiles a and b (index r * 256 + c) */
static inline void new_on4(int a, int b) { if (two4) pair4(a, b); }

static inline void mark4(int r) { if (r >= 0 && r < H3 && !DIRTY3[r]) { DIRTY3[r] = 1; stk3[sp3++] = r; } }

static void each_bit4(const u64 *m, int r, int dr, int dc)
{
    for (int k = 0; k < NW; k++) {
        u64 x = m[k];
        while (x) {
            int c = k * 64 + __builtin_ctzll(x);
            x &= x - 1;
            int a = r * 256 + c;
            new_on4(a, a + dr * 256 + dc);
        }
    }
}

/* the two rules over row r until its own edges stop changing */
static void update4(int r)
{
    for (;;) {
        row_t uK = VK3[r], uO = VO3[r], dK = VK3[r + 1], dO = VO3[r + 1], rK = HK3[r], rO = HO3[r];
        row_t lK = shl1(HK3[r], 1), lO = shl1(HO3[r], 0);
        row_t su_off, su_on, sd_off, sd_on, sl_off, sl_on, sr_off, sr_on;
        u64 any = 0;
        for (int k = 0; k < NW; k++) {
            u64 a = uO.w[k], b = dO.w[k], c = lO.w[k], d = rO.w[k];
            u64 on2 = (a & b) | (c & d) | ((a | b) & (c | d));
            u64 fa = uK.w[k] & ~a, fb = dK.w[k] & ~b, fc = lK.w[k] & ~c, fd = rK.w[k] & ~d;
            u64 off2 = (fa & fb) | (fc & fd) | ((fa | fb) & (fc | fd));
            u64 dm = DMG3[r].w[k];
            u64 toOff = on2 & dm, toOn = off2 & dm & ~on2;
            su_off.w[k] = toOff & ~uK.w[k]; su_on.w[k] = toOn & ~uK.w[k];
            sd_off.w[k] = toOff & ~dK.w[k]; sd_on.w[k] = toOn & ~dK.w[k];
            sl_off.w[k] = toOff & ~lK.w[k]; sl_on.w[k] = toOn & ~lK.w[k];
            sr_off.w[k] = toOff & ~rK.w[k]; sr_on.w[k] = toOn & ~rK.w[k];
            any |= su_off.w[k] | su_on.w[k] | sd_off.w[k] | sd_on.w[k] | sl_off.w[k] | sl_on.w[k] | sr_off.w[k] | sr_on.w[k];
        }
        if (!any) return;
        row_t l_off = shr1(sl_off), l_on = shr1(sl_on);
        u64 chu = 0, chd = 0, chh = 0;
        for (int k = 0; k < NW; k++) {
            u64 u = su_off.w[k] | su_on.w[k], d = sd_off.w[k] | sd_on.w[k], h = sr_off.w[k] | sr_on.w[k] | l_off.w[k] | l_on.w[k];
            VK3[r].w[k] |= u; VO3[r].w[k] |= su_on.w[k];
            VK3[r + 1].w[k] |= d; VO3[r + 1].w[k] |= sd_on.w[k];
            HK3[r].w[k] |= h; HO3[r].w[k] |= sr_on.w[k] | l_on.w[k];
            chu |= u; chd |= d; chh |= h;
        }
        if (two4) {
            each_bit4(su_on.w, r, -1, 0);
            each_bit4(sd_on.w, r, 1, 0);
            row_t h_on;                                  /* an edge set from both its tiles is one new connection */
            for (int k = 0; k < NW; k++) h_on.w[k] = sr_on.w[k] | l_on.w[k];
            each_bit4(h_on.w, r, 0, 1);
        }
        if (chu) mark4(r - 1);
        if (chd) mark4(r + 1);
        if (!chh) return;
    }
}

static uint16_t oth4[256 * 256], plen4[256 * 256];

static void set_off4(int a, int b)                 /* a < b adjacent: the edge between them is not connected */
{
    int r = a >> 8, c = a & 255;
    if (b == a + 1) {
        if (HK3[r].w[c >> 6] >> (c & 63) & 1) return;
        HK3[r].w[c >> 6] |= 1ULL << (c & 63);
        mark4(r);
    } else {
        if (VK3[r + 1].w[c >> 6] >> (c & 63) & 1) return;
        VK3[r + 1].w[c >> 6] |= 1ULL << (c & 63);
        mark4(r); mark4(r + 1);
    }
}

static void pair4(int x, int y)
{
    int ox = oth4[x], oy = oth4[y];
    if (ox == y) return;
    int L = plen4[x] + plen4[y];
    oth4[ox] = (uint16_t)oy; oth4[oy] = (uint16_t)ox; plen4[ox] = plen4[oy] = (uint16_t)L;
    if (L >= N3) return;
    int lo = ox < oy ? ox : oy, hi = ox < oy ? oy : ox;
    if (hi == lo + 1 || hi == lo + 256) set_off4(lo, hi);
}

static void run4(int two)
{
    two4 = two; sp3 = 0;
    memset(DIRTY3, 0, sizeof DIRTY3);
    if (two) {
        for (int r = 0; r < H3; r++) for (int c = 0; c < W3; c++) { oth4[r * 256 + c] = (uint16_t)(r * 256 + c); plen4[r * 256 + c] = 1; }
        for (int r = 0; r < H3; r++) { each_bit4(HO3[r].w, r, 0, 1); if (r + 1 < H3) each_bit4(VO3[r + 1].w, r, 1, 0); }
    }
    for (int r = H3 - 1; r >= 0; r--) mark4(r);
    while (sp3) {
        int r = stk3[--sp3];
        DIRTY3[r] = 0;
        update4(r);
    }
}

static u64 total4(void)
{
    u64 t = 0;
    for (int r = 0; r < H3; r++) {
        row_t uK = VK3[r], uO = VO3[r], dK = VK3[r + 1], dO = VO3[r + 1], rK = HK3[r], rO = HO3[r];
        row_t lK = shl1(HK3[r], 1), lO = shl1(HO3[r], 0);
        u64 cnt = 0, col = 0;
        for (int k = 0; k < NW; k++) {
            u64 all = uK.w[k] & dK.w[k] & lK.w[k] & rK.w[k] & DMG3[r].w[k];
            u64 m[6] = { uO.w[k] & dO.w[k], lO.w[k] & rO.w[k], dO.w[k] & rO.w[k], dO.w[k] & lO.w[k], uO.w[k] & rO.w[k], uO.w[k] & lO.w[k] };
            for (int s = 0; s < 6; s++) {
                u64 x = (m[s] & all) | SHP3[r][s].w[k];
                u64 n = (u64)__builtin_popcountll(x), cs = 0;
                for (int b = 0; b < 8; b++) cs += (u64)__builtin_popcountll(x & COLBIT[b][k]) << b;
                cnt += n * (u64)SHC[s]; col += cs * (u64)SHC[s];
            }
        }
        t += cnt * (u64)(1 + r) + 1000 * col;
    }
    return t;
}


static u64 p1_v4(void) { d9_init(); init3(); if (!parse4()) return p1_v2(); run4(0); return total4(); }
static u64 p2_v4(void) { d9_init(); init3(); if (!parse4()) return p2_v2(); run4(1); return total4(); }

/* ---------------------------------------------------------------- v5: rows as vectors, one pairing array */

typedef u64 v4u __attribute__((vector_size(8 * NW)));   /* one row: NW words (1, 2 or 4) */
/* a lane shuffle of two vectors: clang and GCC 12+ have __builtin_shufflevector; older GCC __builtin_shuffle */
#ifndef SHUF
#if defined(__clang__) || (__GNUC__ >= 12 && !defined(D9_GCC_SHUFFLE))
#define SHUF(a, b, i0, i1, i2, i3) __builtin_shufflevector(a, b, i0, i1, i2, i3)
#else
#define SHUF(a, b, i0, i1, i2, i3) __builtin_shuffle(a, b, (v4u){ i0, i1, i2, i3 })
#endif
#endif
static inline v4u ld5(const row_t *p) { v4u x; memcpy(&x, p, sizeof x); return x; }
static inline void st5(row_t *p, v4u x) { memcpy(p, &x, sizeof x); }
#if NW == 1
static inline v4u vshl1(v4u a, u64 in) { return a << 1 | (v4u){ in }; }
static inline v4u vshr1(v4u a) { return a >> 1; }
static inline int vany(v4u a) { return a[0] != 0; }
#elif NW == 2
static inline v4u vshl1(v4u a, u64 in) { v4u o = a << 1; o[0] |= in; o[1] |= a[0] >> 63; return o; }
static inline v4u vshr1(v4u a) { v4u o = a >> 1; o[0] |= a[1] << 63; return o; }
static inline int vany(v4u a) { return (a[0] | a[1]) != 0; }
#else
static inline v4u vshl1(v4u a, u64 in)
{
    v4u carry = a >> 63, inv = { in, 0, 0, 0 };
    return a << 1 | SHUF(carry, inv, 4, 0, 1, 2);
}
static inline v4u vshr1(v4u a)
{
    v4u carry = a << 63, z = { 0, 0, 0, 0 };
    return a >> 1 | SHUF(carry, z, 1, 2, 3, 4);
}
static inline int vany(v4u a) { return (a[0] | a[1] | a[2] | a[3]) != 0; }
#endif

static uint16_t oth5[65536];
static int P5, E5, two5;

static void set_off5(int lo, int hi)           /* the edge between adjacent tiles lo < hi is not connected */
{
    int r = lo / P5, c = lo - r * P5;
    if (hi == lo + 1) {
        if (HK3[r].w[c >> 6] >> (c & 63) & 1) return;
        HK3[r].w[c >> 6] |= 1ULL << (c & 63);
        mark3(r);
    } else {
        if (VK3[r + 1].w[c >> 6] >> (c & 63) & 1) return;
        VK3[r + 1].w[c >> 6] |= 1ULL << (c & 63);
        mark3(r); mark3(r + 1);
    }
}

/* a new connection between tiles x and y joins two paths: their far ends become each other's ends. All
   N tiles form one path exactly when there are N - 1 connections (a consistent board has no cycle). */
static inline void pair5(int x, int y)
{
    int ox = oth5[x], oy = oth5[y];
    if (ox == y) return;
    oth5[ox] = (uint16_t)oy; oth5[oy] = (uint16_t)ox;
    if (++E5 >= N3 - 1) return;
    int d = ox - oy;
    if (d == 1 || d == -1 || d == P5 || d == -P5) set_off5(ox < oy ? ox : oy, ox < oy ? oy : ox);
}

static inline void each_bit5(v4u m, int r, int step)
{
    for (int k = 0; k < NW; k++) {
        u64 x = m[k];
        while (x) {
            int a = r * P5 + k * 64 + __builtin_ctzll(x);
            x &= x - 1;
            pair5(a, a + step);
        }
    }
}

static void update5(int r)
{
    const v4u dm = ld5(&DMG3[r]);
    for (;;) {
        v4u uK = ld5(&VK3[r]), uO = ld5(&VO3[r]), dK = ld5(&VK3[r + 1]), dO = ld5(&VO3[r + 1]);
        v4u rK = ld5(&HK3[r]), rO = ld5(&HO3[r]);
        v4u lK = vshl1(rK, 1), lO = vshl1(rO, 0);
        v4u on2 = (uO & dO) | (lO & rO) | ((uO | dO) & (lO | rO));
        v4u fa = uK & ~uO, fb = dK & ~dO, fc = lK & ~lO, fd = rK & ~rO;
        v4u off2 = (fa & fb) | (fc & fd) | ((fa | fb) & (fc | fd));
        v4u toOff = on2 & dm, toOn = off2 & dm & ~on2, to = toOff | toOn;
        v4u su = to & ~uK, sd = to & ~dK, sl = to & ~lK, sr = to & ~rK;
        if (!vany(su | sd | sl | sr)) return;
        v4u h = sr | vshr1(sl), hOn = (sr & toOn) | vshr1(sl & toOn);
        st5(&VK3[r], uK | su); st5(&VO3[r], uO | (su & toOn));
        st5(&VK3[r + 1], dK | sd); st5(&VO3[r + 1], dO | (sd & toOn));
        st5(&HK3[r], rK | h); st5(&HO3[r], rO | hOn);
        if (two5) { each_bit5(su & toOn, r, -P5); each_bit5(sd & toOn, r, P5); each_bit5(hOn, r, 1); }
        if (vany(su)) mark3(r - 1);
        if (vany(sd)) mark3(r + 1);
        if (!vany(h)) return;
    }
}

static void run5(int two)
{
    two5 = two; sp3 = 0; P5 = W3 + 1; E5 = 0;
    memset(DIRTY3, 0, sizeof DIRTY3);
    if (two) {
        for (int r = 0; r < H3; r++) for (int c = 0; c < W3; c++) oth5[r * P5 + c] = (uint16_t)(r * P5 + c);
        for (int r = 0; r < H3; r++) { each_bit5(ld5(&HO3[r]), r, 1); if (r + 1 < H3) each_bit5(ld5(&VO3[r + 1]), r, P5); }
    }
    for (int r = H3 - 1; r >= 0; r--) mark3(r);
    while (sp3) {
        int r = stk3[--sp3];
        DIRTY3[r] = 0;
        update5(r);
    }
}

static u64 p1_v5(void) { d9_init(); init3(); if (!parse4()) return p1_v2(); run5(0); return total4(); }
static u64 p2_v5(void) { d9_init(); init3(); if (!parse4() || (H3 + 1) * (W3 + 1) > 65535) return p2_v2(); run5(1); return total4(); }

/* ---------------------------------------------------------------- v6: part 2 in three phases */

/* part 2: (A) part 1's propagation with no pairing; (B) the pairing of that state in bulk: each row's runs
   of horizontal connections pair their two end tiles by stores alone, then each vertical connection joins
   two paths, then every path end checks the chain rule once; (C) v5's incremental pairing for the rest */
static void bulk_pair6(void)
{
    int P = P5, H = H3;
    for (int r = 0; r < H; r++) for (int c = 0; c < W3; c++) oth5[r * P + c] = (uint16_t)(r * P + c);
    int E = 0;
    for (int r = 0; r < H; r++) {
        int base = r * P;
        u64 carry_start = 0; int in_run = 0, start = 0;
        (void)carry_start;
        for (int k = 0; k < NW; k++) {
            u64 x = HO3[r].w[k];
            E += __builtin_popcountll(x);
            /* runs of set bits; a run may continue from the previous word */
            int pos = 0;
            while (pos < 64) {
                if (in_run) {
                    u64 rest = ~x >> pos;                     /* the run ends at the first zero */
                    if (!rest) break;                          /* still running past this word */
                    int len = __builtin_ctzll(rest);
                    int e = k * 64 + pos + len;                /* the edge after the run's last: the end tile */
                    oth5[base + start] = (uint16_t)(base + e); oth5[base + e] = (uint16_t)(base + start);
                    in_run = 0; pos += len;
                } else {
                    u64 rest = x >> pos;
                    if (!rest) break;
                    int z = __builtin_ctzll(rest);
                    start = k * 64 + pos + z; in_run = 1; pos += z;
                }
            }
        }
        if (in_run) { int e = NW * 64; oth5[base + start] = (uint16_t)(base + e); oth5[base + e] = (uint16_t)(base + start); }
    }
    for (int r = 0; r + 1 < H; r++) {
        for (int k = 0; k < NW; k++) {
            u64 x = VO3[r + 1].w[k];
            E += __builtin_popcountll(x);
            while (x) {
                int a = r * P + k * 64 + __builtin_ctzll(x), b2 = a + P;
                x &= x - 1;
                int oa = oth5[a], ob = oth5[b2];
                if (oa == b2) continue;
                oth5[oa] = (uint16_t)ob; oth5[ob] = (uint16_t)oa;
            }
        }
    }
    E5 = E;
    if (E >= N3 - 1) return;
    /* the chain rule at every path end (a tile with at most one connection) */
    for (int r = 0; r < H; r++) {
        v4u uO = ld5(&VO3[r]), dO = ld5(&VO3[r + 1]), rO = ld5(&HO3[r]), lO = vshl1(rO, 0), dm = ld5(&DMG3[r]);
        v4u on2 = (uO & dO) | (lO & rO) | ((uO | dO) & (lO | rO));
        v4u open = dm | uO | dO | lO | rO;
        v4u ends = open & ~on2;
        for (int k = 0; k < NW; k++) {
            u64 x = ends[k];
            while (x) {
                int a = r * P + k * 64 + __builtin_ctzll(x);
                x &= x - 1;
                int o = oth5[a];
                if (o <= a) continue;                          /* each pair once, from its lower end */
                int d = o - a;
                if (d == 1 || d == P) set_off5(a, o);
            }
        }
    }
}

static void run6(int two)
{
    run5(0);
    if (!two) return;
    bulk_pair6();
    two5 = 1;
    while (sp3) { int r = stk3[--sp3]; DIRTY3[r] = 0; update5(r); }
}

static u64 p2_v6(void) { d9_init(); init3(); if (!parse4() || (H3 + 1) * (W3 + 1) > 65535) return p2_v2(); run6(1); return total4(); }

/* ---------------------------------------------------------------- v7: sweeps */

/* rows in alternating sweeps, top to bottom then bottom to top, each updating the dirty rows it passes
   (a change below a row is seen in the same downward sweep): about two thirds of v5's row updates */
static void sweep7(void)
{
    for (int any = 1, down = 1; any; down ^= 1) {
        any = 0;
        for (int i = 0; i < H3; i++) {
            int r = down ? i : H3 - 1 - i;
            if (!DIRTY3[r]) continue;
            DIRTY3[r] = 0; any = 1;
            update5(r);
            sp3 = 0;                                        /* the stack v5 keeps is not used here */
        }
    }
}

static void run7(int two)
{
    two5 = 0; sp3 = 0; P5 = W3 + 1; E5 = 0;
    memset(DIRTY3, 0, sizeof DIRTY3);
    memset(DIRTY3, 1, (size_t)H3);
    sweep7();
    if (!two) return;
    bulk_pair6();
    two5 = 1;
    sweep7();
}

static u64 p1_v7(void) { d9_init(); init3(); if (!parse4()) return p1_v2(); run7(0); return total4(); }
static u64 p2_v7(void) { d9_init(); init3(); if (!parse4() || (H3 + 1) * (W3 + 1) > 65535) return p2_v2(); run7(1); return total4(); }
