/* AI-assisted (Claude), human review required.
   Day 9 ("Peaceful Parlor"), fast versions. Every edge between adjacent tiles is unknown, connected or
   not; obstructions and intact traces fix theirs. Part 1 runs two rules to a fixed point at every tile
   that is not an obstruction (Day09/Spec.lean): two connected sides, so the others are not; only two sides
   not known unconnected, so both are connected. Part 2 adds the chain rule (Day09/Spec2.lean): the edge
   joining the two ends of a path of connections that does not hold every open tile is not connected.
   The rules are monotone, so any order reaches the same fixed point. Each part's answer is the print time
   of the intact traces and of every damaged tile whose four sides are known (on the puzzle's input part 2
   knows them all: the repaired loop).

   versions:
     ref   day09.c: sweeps over the whole board until nothing changes; part 2 alternates them with walking
           every chain from its ends
     v1    a worklist: a tile is looked at again only when one of its edges changes; the two rules are one
           256-entry table indexed by the tile's four 2-bit edge states; part 2 keeps the paths of
           connections in a union-find with each path's two ends, and checks the chain rule when two paths
           join (the only time a path's ends change)
     v2    one byte per tile, its key (setting an edge ORs its state into both tiles' keys); part 2 pairs
           each path's two ends directly (other[end] = the other end, with the path's length): a new
           connection always joins two ends, so the joined path's ends are other[x] and other[y], O(1), no find
     v3    bit-parallel rows (at most 256 columns: four 64-bit words, one AVX2 register): per row, masks of
           the known and connected horizontal and vertical edges; the two rules are a few ANDs and ORs over
           a whole row ("at least two connected" = (a&b)|(c&d)|((a|b)&(c|d))); a row is updated again only
           when an edge on its border changes; part 2 walks the new connections of each update bit by bit
           into v2's pairing; the answer from popcounts per shape (the column sum as popcounts of the
           mask with each bit of the column number)
     v4    v3 with a branch-free parse: a 16-entry table (pshufb, tbl) maps each character to its class
           bits (connected up, down, left, right; damaged), and one movemask per bit gives the row masks;
           the pairing arrays in 16 bits
     v5    v4 with each row as one vector (GCC/clang vector_size(32): an AVX2 register, two NEON ones;
           the one-bit shifts across words by a lane shuffle); the pairing in one 16-bit array indexed by
           r * (W + 1) + c, without lengths: all N tiles are one path exactly when there are N - 1
           connections, so a count of connections replaces them
     v6    part 2 in three phases: part 1's propagation with no pairing; then the pairing of that state in
           bulk (each row's runs of horizontal connections pair their end tiles by stores alone, vertical
           connections join the runs, every path end checks the chain rule once); then v5's incremental
           pairing for the connections still to come. Part 1 is v5's.
     v7    v6 with the rows updated in alternating sweeps (down, then up) instead of v5's stack: 1386 row
           updates on the input instead of 2104
   The board is read as it is laid out in the text: the newline after each row is an obstruction column
   between rows, and a row of obstructions is added above and below. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;

static const char *TEXT;
static size_t TLEN;

#define MAXC 65536                                     /* cells, padding included */

/* ---------------------------------------------------------------- ref: day09.c */

#define RMAX 260
static char rg[RMAX][RMAX + 2];
static signed char rhz[RMAX][RMAX], rvt[RMAX][RMAX];
static int RH, RW;
static int rconn(char ch, int d)
{
    static const char ud[4][7] = {"|LJ", "|F7", "-7J", "-FL"};
    return ch && strchr(ud[d], ch) != NULL;
}
static int rcost(char ch)
{
    switch (ch) { case '|': return 2; case '-': return 3; case 'F': return 5;
                  case '7': return 7; case 'L': return 11; case 'J': return 13; }
    return 0;
}
static signed char *rside(int r, int c, int d)
{
    switch (d) {
    case 0: return r > 0 ? &rvt[r - 1][c] : NULL;
    case 1: return r + 1 < RH ? &rvt[r][c] : NULL;
    case 2: return c > 0 ? &rhz[r][c - 1] : NULL;
    default: return c + 1 < RW ? &rhz[r][c] : NULL;
    }
}
static void ref_load(void)
{
    RH = RW = 0;
    size_t i = 0;
    while (i < TLEN && RH < RMAX) {
        size_t j = i;
        while (j < TLEN && TEXT[j] != '\n') j++;
        int n = (int)(j - i);
        if (n > 0) { if (RW == 0) RW = n; memcpy(rg[RH], TEXT + i, (size_t)n); rg[RH][n] = 0; RH++; }
        i = j + 1;
    }
    memset(rhz, -1, sizeof rhz); memset(rvt, -1, sizeof rvt);
    for (int r = 0; r < RH; r++)
        for (int c = 0; c < RW; c++) {
            char ch = rg[r][c];
            if (ch != '#' && !rcost(ch)) continue;
            for (int d = 0; d < 4; d++) { signed char *e = rside(r, c, d); if (e) *e = (signed char)(ch == '#' ? 0 : rconn(ch, d)); }
        }
}
static void ref_propagate(void)
{
    for (int changed = 1; changed;) {
        changed = 0;
        for (int r = 0; r < RH; r++)
            for (int c = 0; c < RW; c++) {
                if (rg[r][c] == '#') continue;
                signed char *e[4]; int on = 0, open = 0;
                for (int d = 0; d < 4; d++) { e[d] = rside(r, c, d); int v = e[d] ? *e[d] : 0; on += v == 1; open += v != 0; }
                for (int d = 0; d < 4; d++) {
                    if (!e[d] || *e[d] != -1) continue;
                    if (on >= 2) { *e[d] = 0; changed = 1; }
                    else if (open <= 2) { *e[d] = 1; changed = 1; }
                }
            }
    }
}
static u64 ref_total(void)
{
    u64 t = 0;
    for (int r = 0; r < RH; r++)
        for (int c = 0; c < RW; c++) {
            char ch = rg[r][c];
            if (ch == '.') {
                int known = 1, bits[4];
                for (int d = 0; d < 4; d++) { signed char *e = rside(r, c, d); bits[d] = e ? *e : 0; known &= bits[d] != -1; }
                ch = 0;
                for (const char *s = "|-FLJ7"; known && *s; s++) {
                    int ok = 1;
                    for (int d = 0; d < 4; d++) ok &= rconn(*s, d) == bits[d];
                    if (ok) ch = *s;
                }
            }
            t += (u64)rcost(ch) * (u64)(1 + r + 1000 * c);
        }
    return t;
}
static const int RDR[4] = {-1, 1, 0, 0}, RDC[4] = {0, 0, -1, 1};
static int ref_next(int r, int c, int pr, int pc, int *nr, int *nc)
{
    for (int d = 0; d < 4; d++) {
        signed char *e = rside(r, c, d);
        if (e && *e == 1 && !(r + RDR[d] == pr && c + RDC[d] == pc)) { *nr = r + RDR[d]; *nc = c + RDC[d]; return 1; }
    }
    return 0;
}
static int ref_chain(void)
{
    int n = 0, N = 0;
    for (int r = 0; r < RH; r++) for (int c = 0; c < RW; c++) N += rg[r][c] != '#';
    for (int r = 0; r < RH; r++)
        for (int c = 0; c < RW; c++) {
            if (rg[r][c] == '#') continue;
            int deg = 0;
            for (int d = 0; d < 4; d++) { signed char *e = rside(r, c, d); deg += e && *e == 1; }
            if (deg != 1) continue;
            int pr = -1, pc = -1, cr = r, cc = c, len = 1, nr, nc;
            while (len <= N && ref_next(cr, cc, pr, pc, &nr, &nc)) { pr = cr; pc = cc; cr = nr; cc = nc; len++; }   /* bounded: see day09.c */
            if (len >= N || (cr == r && cc == c)) continue;
            for (int d = 0; d < 4; d++)
                if (r + RDR[d] == cr && c + RDC[d] == cc) { signed char *e = rside(r, c, d); if (e && *e == -1) { *e = 0; n++; } }
        }
    return n;
}
static u64 p1_ref(void) { ref_load(); ref_propagate(); return ref_total(); }
static u64 p2_ref(void) { ref_load(); ref_propagate(); while (ref_chain()) ref_propagate(); return ref_total(); }

/* ---------------------------------------------------------------- shared tables */

/* edge states: 0 unknown, 1 not connected, 2 connected. A tile's key: up | down << 2 | left << 4 | right << 6. */
static u8 RULE[256];          /* the key after the two rules (unchanged if they give nothing) */
static u8 COSTK[256];         /* the print time of the shape a fully known key gives, else 0 */
static u8 SIDES[256];         /* a character's key: obstruction (and newline, and the bytes past the end) all
                                 sides not connected, a shape its sides, '.' all unknown */
static int tables_done;

static void d9_init(void)
{
    if (tables_done) return;
    for (int k = 0; k < 256; k++) {
        int s[4], on = 0, unk = 0;
        for (int d = 0; d < 4; d++) { s[d] = (k >> (2 * d)) & 3; on += s[d] == 2; unk += s[d] == 0; }
        int out = k;
        if (unk && on == 2) { for (int d = 0; d < 4; d++) if (!s[d]) out |= 1 << (2 * d); }
        else if (unk && on + unk == 2) { for (int d = 0; d < 4; d++) if (!s[d]) out |= 2 << (2 * d); }
        RULE[k] = (u8)out;
        COSTK[k] = 0;
    }
    static const struct { char ch; int cost; int u, d, l, r; } SH[6] = {
        {'|', 2, 1, 1, 0, 0}, {'-', 3, 0, 0, 1, 1}, {'F', 5, 0, 1, 0, 1},
        {'7', 7, 0, 1, 1, 0}, {'L', 11, 1, 0, 0, 1}, {'J', 13, 1, 0, 1, 0}};
    for (int i = 0; i < 256; i++) SIDES[i] = 0x55;
    SIDES['.'] = 0;
    for (int s = 0; s < 6; s++) {
        int key = (SH[s].u ? 2 : 1) | (SH[s].d ? 2 : 1) << 2 | (SH[s].l ? 2 : 1) << 4 | (SH[s].r ? 2 : 1) << 6;
        COSTK[key] = (u8)SH[s].cost;
        SIDES[(u8)SH[s].ch] = (u8)key;
    }
    tables_done = 1;
}

/* ---------------------------------------------------------------- v1: worklist, union-find */

typedef struct {
    int W, P, H, N;            /* width, row stride (W + 1: the newline column), rows, open tiles */
    int base;                  /* index of row 0, column 0 (a padding row above) */
    u8 hz[MAXC], vt[MAXC];     /* edge (i, i + 1) and edge (i, i + P) */
    u8 dmg[MAXC];              /* damaged tile */
    u64 intact;                /* print time of the intact traces */
} board;
static board B1;

static int parse1(board *b)
{
    const char *t = TEXT;
    int W = 0;
    while ((size_t)W < TLEN && t[W] != '\n') W++;
    int P = W + 1, H = (int)((TLEN + 1) / (size_t)P);
    if ((size_t)(H + 2) * (size_t)P + 2 > MAXC) return 0;
    b->W = W; b->P = P; b->H = H; b->base = P;
    int cells = (H + 2) * P + 2;
    memset(b->hz, 0, (size_t)cells); memset(b->vt, 0, (size_t)cells); memset(b->dmg, 0, (size_t)cells);
    /* padding rows: all sides not connected (their edges with row 0 and row H-1 come from them) */
    for (int i = 0; i < P; i++) { b->vt[i] = 1; b->hz[i] = 1; }
    u64 intact = 0; int N = 0;
    for (int r = 0; r < H; r++)
        for (int c = 0; c < P; c++) {
            u8 ch = c < W ? (u8)t[r * P + c] : '\n';
            int i = b->base + r * P + c;
            u8 k = SIDES[ch];
            if (ch == '.') { b->dmg[i] = 1; N++; continue; }
            if (k != 0x55) { N++; intact += (u64)COSTK[k] * (u64)(1 + r + 1000 * c); }
            b->vt[i - P] |= k & 3; b->vt[i] |= (k >> 2) & 3; b->hz[i - 1] |= (k >> 4) & 3; b->hz[i] |= k >> 6;
        }
    for (int c = 0; c < P; c++) b->vt[b->base + (H - 1) * P + c] |= 1;    /* the row below */
    b->N = N; b->intact = intact;
    return 1;
}

static inline u8 key_of(const board *b, int i)
{
    return (u8)(b->vt[i - b->P] | b->vt[i] << 2 | b->hz[i - 1] << 4 | b->hz[i] << 6);
}

static int stk[MAXC];
static u8 inq[MAXC];
static int par[MAXC], sz[MAXC], endA[MAXC], endB[MAXC];

static int uf_find(int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; }

/* set the edge between i and j (j = i + 1 or i + P) to state v; push damaged ends */
static int sp;
static void chain_check(board *b, int x, int y, int two);
static inline void set_edge(board *b, int i, int j, u8 v, int two)
{
    if (j == i + 1) b->hz[i] = v; else b->vt[i] = v;
    if (b->dmg[i] && !inq[i]) { inq[i] = 1; stk[sp++] = i; }
    if (b->dmg[j] && !inq[j]) { inq[j] = 1; stk[sp++] = j; }
    if (two && v == 2) chain_check(b, i, j, 1);
}

/* join the paths of i and j along their new connection; if the joined path's ends are adjacent across an
   unknown edge and it does not hold every open tile, that edge is not connected */
static void chain_check(board *b, int i, int j, int two)
{
    int ri = uf_find(i), rj = uf_find(j);
    if (ri == rj) return;
    int oi = endA[ri] == i ? endB[ri] : endA[ri];
    int oj = endA[rj] == j ? endB[rj] : endA[rj];
    if (sz[ri] < sz[rj]) { int t = ri; ri = rj; rj = t; }
    par[rj] = ri; sz[ri] += sz[rj]; endA[ri] = oi; endB[ri] = oj;
    if (sz[ri] >= b->N) return;
    int lo = oi < oj ? oi : oj, hi = oi < oj ? oj : oi;
    if (hi == lo + 1 && b->hz[lo] == 0) set_edge(b, lo, hi, 1, two);
    else if (hi == lo + b->P && b->vt[lo] == 0) set_edge(b, lo, hi, 1, two);
}

static void run1(board *b, int two)
{
    int P = b->P, first = b->base, last = b->base + b->H * P;
    sp = 0;
    if (two) {
        for (int i = first; i < last; i++) { par[i] = i; sz[i] = 1; endA[i] = endB[i] = i; }
        for (int i = first; i < last; i++) {
            if (b->hz[i] == 2) chain_check(b, i, i + 1, 0);
            if (b->vt[i] == 2 && i + P < last) chain_check(b, i, i + P, 0);
        }
    }
    for (int i = first; i < last; i++) if (b->dmg[i]) { inq[i] = 1; stk[sp++] = i; }
    while (sp) {
        int i = stk[--sp];
        inq[i] = 0;
        u8 k = key_of(b, i), n = RULE[k];
        if (n == k) continue;
        u8 ch = n ^ k;
        if (ch & 3) set_edge(b, i - P, i, n & 3, two);
        if (ch & 12) set_edge(b, i, i + P, (n >> 2) & 3, two);
        if (ch & 48) set_edge(b, i - 1, i, (n >> 4) & 3, two);
        if (ch & 192) set_edge(b, i, i + 1, n >> 6, two);
    }
}

static u64 total1(const board *b)
{
    u64 t = b->intact;
    for (int r = 0; r < b->H; r++)
        for (int c = 0; c < b->W; c++) {
            int i = b->base + r * b->P + c;
            if (b->dmg[i]) t += (u64)COSTK[key_of(b, i)] * (u64)(1 + r + 1000 * c);
        }
    return t;
}

static u64 p1_v1(void) { d9_init(); if (!parse1(&B1)) return p1_ref(); run1(&B1, 0); return total1(&B1); }
static u64 p2_v1(void) { d9_init(); if (!parse1(&B1)) return p2_ref(); run1(&B1, 1); return total1(&B1); }

/* ---------------------------------------------------------------- v2: a key per tile, paired ends */

static u8 K2[MAXC];             /* each tile's key */
static int oth[MAXC], plen[MAXC];
static int W2, P2, H2, N2, BASE2;
static u64 INTACT2;
static const int OPP_SHIFT[4] = { 2, 0, 6, 4 };         /* the neighbour's side facing back: down, up, right, left */

static int parse2(void)
{
    const char *t = TEXT;
    int W = 0;
    while ((size_t)W < TLEN && t[W] != '\n') W++;
    int P = W + 1, H = (int)((TLEN + 1) / (size_t)P);
    if ((size_t)(H + 2) * (size_t)P + 2 > MAXC) return 0;
    W2 = W; P2 = P; H2 = H; BASE2 = P;
    static u8 S[MAXC];
    int end = (H + 2) * P + 1;
    memset(S, 0x55, (size_t)end + 1);
    u64 intact = 0; int N = 0;
    for (int r = 0; r < H; r++) {
        const u8 *row = (const u8 *)t + (size_t)r * P;
        u8 *s = S + BASE2 + r * P;
        for (int c = 0; c < W; c++) {
            u8 k = SIDES[row[c]];
            s[c] = k;
            N += k != 0x55;
            intact += (u64)COSTK[k] * (u64)(1 + r + 1000 * c);
        }
    }
    for (int i = BASE2; i < BASE2 + H * P; i++)
        K2[i] = S[i] ? S[i] : (u8)(((S[i - P] >> 2) & 3) | (S[i + P] & 3) << 2 | (S[i - 1] >> 6) << 4 | ((S[i + 1] >> 4) & 3) << 6);
    for (int i = 0; i < BASE2; i++) K2[i] = 0x55;
    for (int i = BASE2 + H * P; i <= end; i++) K2[i] = 0x55;
    N2 = N; INTACT2 = intact;
    return 1;
}

static inline int nbr2(int i, int d) { return d == 0 ? i - P2 : d == 1 ? i + P2 : d == 2 ? i - 1 : i + 1; }

static int sp2;

/* set side d of tile i (and the facing side of its neighbour) to v */
static void pair2(int x, int y);
static inline void set2(int i, int d, u8 v, int two)
{
    int j = nbr2(i, d);
    K2[i] |= (u8)(v << (2 * d));
    K2[j] |= (u8)(v << OPP_SHIFT[d]);
    if (!inq[j]) { inq[j] = 1; stk[sp2++] = j; }
    if (two && v == 2) pair2(i, j);
}

static void pair2(int x, int y)
{
    int ox = oth[x], oy = oth[y];
    if (ox == y) return;                                 /* closes the loop */
    int L = plen[x] + plen[y];
    oth[ox] = oy; oth[oy] = ox; plen[ox] = plen[oy] = L;
    if (L >= N2) return;
    int d;
    if (oy == ox - P2) d = 0; else if (oy == ox + P2) d = 1; else if (oy == ox - 1) d = 2; else if (oy == ox + 1) d = 3; else return;
    if (!((K2[ox] >> (2 * d)) & 3)) { set2(ox, d, 1, 1); if (!inq[ox]) { inq[ox] = 1; stk[sp2++] = ox; } }
}

static void run2(int two)
{
    int first = BASE2, last = BASE2 + H2 * P2;
    sp2 = 0;
    if (two) {
        for (int i = first; i < last; i++) { oth[i] = i; plen[i] = 1; }
        for (int i = first; i < last; i++) {
            if (K2[i] == 0x55) continue;
            if ((K2[i] >> 6) == 2) pair2(i, i + 1);
            if (((K2[i] >> 2) & 3) == 2) pair2(i, i + P2);
        }
    }
    const u8 *t = (const u8 *)TEXT;
    for (int r = 0; r < H2; r++)
        for (int c = 0; c < W2; c++)
            if (t[(size_t)r * P2 + c] == '.') { int i = BASE2 + r * P2 + c; if (!inq[i]) { inq[i] = 1; stk[sp2++] = i; } }
    while (sp2) {
        int i = stk[--sp2];
        inq[i] = 0;
        u8 k = K2[i];
        if (k == 0x55) continue;
        u8 n = RULE[k];
        if (n == k) continue;
        u8 ch = n ^ k;
        for (int d = 0; d < 4; d++) if (ch & (3 << (2 * d))) set2(i, d, (u8)((n >> (2 * d)) & 3), two);
    }
}

static u64 total2(void)
{
    u64 t = INTACT2;
    const u8 *tx = (const u8 *)TEXT;
    for (int r = 0; r < H2; r++)
        for (int c = 0; c < W2; c++)
            if (tx[(size_t)r * P2 + c] == '.') t += (u64)COSTK[K2[BASE2 + r * P2 + c]] * (u64)(1 + r + 1000 * c);
    return t;
}

static u64 p1_v2(void) { d9_init(); if (!parse2()) return p1_ref(); run2(0); return total2(); }
static u64 p2_v2(void) { d9_init(); if (!parse2()) return p2_ref(); run2(1); return total2(); }

#include "day09_rows.h"                         /* v3 to v7, rows of four words */
#include "day09_narrow.h"                       /* the same at two words and one: v9 */

/* ---------------------------------------------------------------- v9: v7 at the board's width */

/* v7 sized to the board: rows of one 64-bit word up to 64 columns, two up to 128, else four. A narrow board
   then does a quarter or half of v7's vector work per row (the M2: 0.57x part 1 on 64 x 64, santa job 4067). */
static int width9(void)
{
    const char *nl = memchr(TEXT, '\n', TLEN);
    return nl ? (int)(nl - TEXT) : (int)TLEN;
}
static u64 p1_v9(void) { int w = width9(); return w <= 64 ? p1_v7_n1() : w <= 128 ? p1_v7_n2() : p1_v7(); }
static u64 p2_v9(void) { int w = width9(); return w <= 64 ? p2_v7_n1() : w <= 128 ? p2_v7_n2() : p2_v7(); }

#ifndef DAY09_NO_MAIN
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

/* a random board: a loop around a random spanning tree of an a x b grid of 2 x 2 blocks with holes, every
   trace damaged with probability pd (per mille) */
static int gen_board(char *out, int a, int bcols, int holes, int pd)
{
    static int hole[130][130], seen[130][130], st[130 * 130][2];
    static unsigned char conn[260][260];        /* bits: up down left right */
    int H = 2 * a, W = 2 * bcols;
    for (int i = 0; i < a; i++) for (int j = 0; j < bcols; j++) { hole[i][j] = (int)(rnd() % 1000) < holes; seen[i][j] = 0; }
    int si = -1, sj = -1;
    for (int i = 0; i < a && si < 0; i++) for (int j = 0; j < bcols; j++) if (!hole[i][j]) { si = i; sj = j; break; }
    if (si < 0) return 0;
    memset(conn, 0, sizeof conn);
    for (int i = 0; i < a; i++) for (int j = 0; j < bcols; j++) {   /* each block a small loop */
        int r = 2 * i, c = 2 * j;
        conn[r][c] = 2 | 8; conn[r][c + 1] = 2 | 4; conn[r + 1][c] = 1 | 8; conn[r + 1][c + 1] = 1 | 4;
    }
    int top = 0; st[top][0] = si; st[top][1] = sj; top++; seen[si][sj] = 1;
    while (top) {                                    /* random DFS spanning tree */
        int i = st[top - 1][0], j = st[top - 1][1];
        int nb[4][2], k = 0;
        static const int D[4][2] = {{-1, 0}, {1, 0}, {0, -1}, {0, 1}};
        for (int d = 0; d < 4; d++) {
            int x = i + D[d][0], y = j + D[d][1];
            if (x >= 0 && y >= 0 && x < a && y < bcols && !hole[x][y] && !seen[x][y]) { nb[k][0] = x; nb[k][1] = y; k++; }
        }
        if (!k) { top--; continue; }
        int pick = (int)(rnd() % (u64)k), x = nb[pick][0], y = nb[pick][1];
        seen[x][y] = 1; st[top][0] = x; st[top][1] = y; top++;
        if (x == i) {                                /* horizontal tree edge between (i, min) and (i, min + 1) */
            int jj = y < j ? y : j, r = 2 * i, c = 2 * jj + 1;
            conn[r][c] &= (unsigned char)~2; conn[r + 1][c] &= (unsigned char)~1;
            conn[r][c + 1] &= (unsigned char)~2; conn[r + 1][c + 1] &= (unsigned char)~1;
            conn[r][c] |= 8; conn[r][c + 1] |= 4; conn[r + 1][c] |= 8; conn[r + 1][c + 1] |= 4;
        } else {
            int ii = x < i ? x : i, r = 2 * ii + 1, c = 2 * j;
            conn[r][c] &= (unsigned char)~8; conn[r][c + 1] &= (unsigned char)~4;
            conn[r + 1][c] &= (unsigned char)~8; conn[r + 1][c + 1] &= (unsigned char)~4;
            conn[r][c] |= 2; conn[r + 1][c] |= 1; conn[r][c + 1] |= 2; conn[r + 1][c + 1] |= 1;
        }
    }
    int pos = 0;
    for (int r = 0; r < H; r++) {
        for (int c = 0; c < W; c++) {
            char ch;
            if (!seen[r / 2][c / 2]) ch = '#';
            else {
                static const char SHP[16] = {0, 0, 0, '|', 0, 'J', '7', 0, 0, 'L', 'F', 0, '-', 0, 0, 0};
                ch = SHP[conn[r][c]];
                if (!ch) return 0;
                if ((int)(rnd() % 1000) < pd) ch = '.';
            }
            out[pos++] = ch;
        }
        out[pos++] = '\n';
    }
    out[pos] = 0;
    return pos;
}

typedef u64 (*pfn)(void);
static int test_random(int count)
{
    static char buf[300 * 300];
    int bad = 0, tested = 0;
    for (int t = 0; t < count; t++) {
        int a = 1 + (int)(rnd() % 70), b = 1 + (int)(rnd() % 70);
        if (t % 4 == 0) { a = 1 + (int)(rnd() % 6); b = 1 + (int)(rnd() % 6); }
        int n = gen_board(buf, a, b, (int)(rnd() % 300), 200 + (int)(rnd() % 750));
        if (!n) continue;
        if (rnd() % 5 == 0) n--;                   /* no final newline */
        TEXT = buf; TLEN = (size_t)n; tested++;
        u64 r1 = p1_ref(), r2 = p2_ref();
        pfn P1[] = { p1_v1, p1_v2, p1_v3, p1_v4, p1_v5, p1_v5, p1_v7, p1_v9, p1_v7_n2, p1_v7_n1 }, P2[] = { p2_v1, p2_v2, p2_v3, p2_v4, p2_v5, p2_v6, p2_v7, p2_v9, p2_v7_n2, p2_v7_n1 };
        for (int k = 0; k < (int)(sizeof P1 / sizeof *P1); k++) {
            u64 x = P1[k](), y = P2[k]();
            if ((x != r1 || y != r2) && !bad) { FILE *f = fopen("/tmp/d9fail.txt", "w"); fwrite(buf, 1, (size_t)n, f); fclose(f); }
            if (x != r1 && bad++ < 5) printf("part 1 v%d: %llu want %llu (%dx%d)\n", k + 1, (unsigned long long)x, (unsigned long long)r1, 2 * a, 2 * b);
            if (y != r2 && bad++ < 5) printf("part 2 v%d: %llu want %llu (%dx%d)\n", k + 1, (unsigned long long)y, (unsigned long long)r2, 2 * a, 2 * b);
        }
    }
    printf("random: %d boards, %d wrong\n", tested, bad);
    return bad;
}

typedef struct { double ns, cyc, ins; } timing;
static timing best(pfn f, int reps)
{
    timing b = { 1e30, 1e30, 1e30 };
    volatile u64 sink = 0;
    for (int r = 0; r < 7; r++) {
        u64 i0, c0, i1, c1;
        counters(&i0, &c0);
        double t0 = now_ns();
        for (int i = 0; i < reps; i++) {               /* an opaque input and a used output: no call is hoisted */
            const char *t = TEXT;
            __asm__ volatile("" : "+r"(t) :: "memory");
            TEXT = t;
            sink += f();
        }
        double t = (now_ns() - t0) / reps;
        counters(&i1, &c1);
        if (t < b.ns) b.ns = t;
        if ((double)(c1 - c0) / reps < b.cyc) b.cyc = (double)(c1 - c0) / reps;
        if ((double)(i1 - i0) / reps < b.ins) b.ins = (double)(i1 - i0) / reps;
    }
    (void)sink;
    return b;
}
static void row(const char *name, pfn f, int reps)
{
    timing t = best(f, reps);
    printf("  %-14s %12.1f ns %12.0f ctr cycles %12.0f instructions\n", name, t.ns, t.cyc, t.ins);
}

int main(int argc, char **argv)
{
    size_t n;
    TEXT = load(argc > 1 ? argv[1] : "09/input.txt", &n); TLEN = n;
    d9_init();
    u64 a = p1_ref(), b = p2_ref();
    printf("ref: part 1 %llu, part 2 %llu\n", (unsigned long long)a, (unsigned long long)b);
    struct { const char *name; pfn p1, p2; } V[] = { { "v1", p1_v1, p2_v1 }, { "v2", p1_v2, p2_v2 }, { "v3", p1_v3, p2_v3 }, { "v4", p1_v4, p2_v4 }, { "v5", p1_v5, p2_v5 }, { "v6", p1_v5, p2_v6 }, { "v7", p1_v7, p2_v7 }, { "v9", p1_v9, p2_v9 } };
    int nv = (int)(sizeof V / sizeof *V), bad = 0;
    for (int k = 0; k < nv; k++) {
        u64 x = V[k].p1(), y = V[k].p2();
        int ok = x == a && y == b;
        bad += !ok;
        printf("%s: part 1 %llu, part 2 %llu %s\n", V[k].name, (unsigned long long)x, (unsigned long long)y, ok ? "ok" : "WRONG");
    }
    const char *keep = TEXT; size_t klen = TLEN;
    bad += test_random(argc > 2 ? atoi(argv[2]) : 3000);
    TEXT = keep; TLEN = klen;
    int reps = argc > 3 ? atoi(argv[3]) : 200;
    printf("per call, best of 7 batches (counters: macOS only):\n");
    row("part 1 ref", p1_ref, reps / 10 + 1);
    row("part 2 ref", p2_ref, reps / 10 + 1);
    char name[32];
    for (int k = 0; k < nv; k++) { snprintf(name, sizeof name, "part 1 %s", V[k].name); row(name, V[k].p1, reps); }
    for (int k = 0; k < nv; k++) { snprintf(name, sizeof name, "part 2 %s", V[k].name); row(name, V[k].p2, reps); }
    return bad != 0;
}
#endif
