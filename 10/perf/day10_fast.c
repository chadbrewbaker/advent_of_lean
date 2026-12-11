/* Day 10 (Icy Expanse): the fast versions, tested against 10/day10.c's method and timed.
   AI-assisted (Claude), human review required.

   Part 1: the sum, over robots, of each robot's distance to its maze's nearest shelter (each robot has a maze of
   its own, so robots never meet; 10/Day10/Cert.lean). Part 2: the fewest broadcast words that put every robot on
   a shelter at the same time, a shortest path in the product of the robots' mazes (each maze a small machine
   reading the same words).

     ref   10/day10.c: BFS distances; part 2 by A* (estimate: the farthest robot's distance) over joint states
           packed per maze, in a 2^24-slot hash table cleared for every region
     v1    one parse; per robot a table of (next tile, its distance) for each tile and word; joint states packed
           in a u64, a hash table sized to the search (grown on demand, cleared only as far as it was used),
           a bucket queue, no collision test (robots in separate mazes cannot meet; checked, else ref)
     v2    v1 with pair pattern databases: for every pair of robots whose product of mazes is small (<= 2^15
           tiles), the exact broadcast distance of the pair from every joint tile, by one backward search; the
           estimate is the largest of them and of the single distances. Still a lower bound, still consistent,
           and far tighter: the puzzle's 12-robot region needs 123 expansions instead of 45,516
     v3    v2 with a dense table instead of the hash when the product of all mazes is small (<= 2^22): mixed-radix
           index, entries stamped with the call's number so nothing is cleared between calls
     v4    v3 with the pair databases only where they pay (pairs of mazes of at most 64 tiles, or k >= 4);
           the 3 x 127 region keeps the plain estimate and the dense table (slower: kept as a measured no)
     v5    v3 plus lazy subsequence bounds: in a tree maze every word that brings a robot home contains the
           words of its path home, so two robots need at least the shortest common supersequence of their two
           paths, |p| + |q| - LCS(p, q). The LCS table fills row by row and column by column, only over tiles
           the search reaches and their ancestors. The puzzle's 2 x 1151 region: 128,175 expansions -> 2,216.
           Part 1: one BFS wave from the shelters over a padded copy of each region
     v6    v5 with exact pair databases only for pairs with a product of at most 2^12 tiles
     v7    v6 with the pair databases built on 64-bit boards (robot j's maze in one word: the backward step for
           a whole row of j's tiles is a shift, a mask and an or per word)
     v8    v7 with pair databases only among the four robots farthest from home and the bounds only where no
           database was built; the bound table kept by rank (rows contiguous, cells branch-free); build() over
           a padded copy of the region
     v9    v8 with the previous cell of a row (or column) of the bound table carried in a register, since along
           a path the parent is the previous rank: no store-to-load forward per cell. Found on the M2: llvm-mca
           (santa mca) does not model that forward and saw nothing; santa accept on the M2, v9 against v8, part
           2: 0.86x (9/9 pairs). The Xeon: no measurable change
     v10   v9 with each queued state carrying its tiles beside its table index (no division per pop), the goal
           test f == g, and the four successors' table slots prefetched
     v11   v10 with build() fused: the step table filled as tiles leave the numbering queue, the bounding box
           only for mazes of at most 64 tiles, and the tree test, parents and words recorded by the distance BFS
     v12   v11 with the start paths' block of the bound table computed 64 columns at a time (bit-vector LCS,
           Allison-Dix / Hyyroe) and unpacked by a running count; the rest of the table stays lazy. Checked
           cell by cell against the scalar fill: 2,256,993 cells over the input and 408 random inputs, equal
     v13   v12 with the unpacking a byte at a time: a 256 x 8 table of running counts (no input in it) gives 8
           cells with one 8-lane add. The line counts showed v12's bit-at-a-time unpack as the hottest loop of
           part 2 on the M2 (7 instructions per cell, 940,740 per call of 11.2 million)
     v14   v13 with the 8 cells added as two 64-bit words (four 16-bit lanes each; a cell is below 4096, so no
           lane carries into the next): clang kept v13's 8 adds scalar, 3 instructions a cell; now under 1

   Usage:  day10_fast INPUT [RANDOM_TESTS] [CALLS]      (RANDOM_TESTS: random regions checked against ref)
   Build:  cc -O3 [-march=native] -std=c11 -D_GNU_SOURCE -o day10_fast 10/perf/day10_fast.c */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifndef D10_CARRY
#define D10_CARRY 0
#endif

typedef uint64_t u64;
typedef uint32_t u32;
typedef uint16_t u16;
typedef uint8_t u8;

static const char *TEXT;          /* the input, as given (bench.h: zero bytes follow it) */
static size_t TLEN;

/* ---------------------------------------------------------------- regions */

#define MAXREG 64
typedef struct { const char *row[256]; int len[256]; int H, W; } region_t;
static region_t REG[MAXREG];
static int NREG;

static int split_regions(void)
{
    NREG = 0;
    size_t i = 0;
    region_t *R = NULL;
    while (i < TLEN) {
        size_t j = i;
        while (j < TLEN && TEXT[j] != '\n') j++;
        int n = (int)(j - i);
        if (n > 0 && TEXT[j - 1] == '\r') n--;
        if (n == 0) R = NULL;
        else {
            if (!R) { if (NREG == MAXREG) return 0; R = &REG[NREG++]; R->H = R->W = 0; }
            if (R->H == 256) return 0;
            R->row[R->H] = TEXT + i; R->len[R->H] = n; R->H++;
            if (n > R->W) R->W = n;
        }
        i = j + 1;
    }
    return 1;
}

static inline char at(const region_t *R, int r, int c)
{
    return (r >= 0 && r < R->H && c >= 0 && c < R->len[r]) ? R->row[r][c] : '#';
}

/* ---------------------------------------------------------------- ref: 10/day10.c's method */

#define RMAXH 256
#define RMAXW 256
static char rg[RMAXH][RMAXW + 2];
static int rH, rW;
static const int DR[4] = { -1, 1, 0, 0 }, DC[4] = { 0, 0, -1, 1 };

static void ref_load(const region_t *R)
{
    memset(rg, 0, sizeof rg);
    rH = R->H; rW = R->W;
    for (int r = 0; r < R->H; r++) memcpy(rg[r], R->row[r], (size_t)R->len[r]);
}
static int r_free(int r, int c) { return r >= 0 && r < rH && c >= 0 && c < rW && rg[r][c] && rg[r][c] != '#'; }

static long long ref_region1(void)
{
    static int dist[RMAXH][RMAXW], qr[RMAXH * RMAXW], qc[RMAXH * RMAXW];
    int head = 0, tail = 0;
    for (int r = 0; r < rH; r++)
        for (int c = 0; c < rW; c++) {
            dist[r][c] = -1;
            if (r_free(r, c) && rg[r][c] == 'S') { dist[r][c] = 0; qr[tail] = r; qc[tail] = c; tail++; }
        }
    while (head < tail) {
        int r = qr[head], c = qc[head]; head++;
        for (int d = 0; d < 4; d++) {
            int r2 = r + DR[d], c2 = c + DC[d];
            if (r_free(r2, c2) && dist[r2][c2] < 0) { dist[r2][c2] = dist[r][c] + 1; qr[tail] = r2; qc[tail] = c2; tail++; }
        }
    }
    long long t = 0;
    for (int r = 0; r < rH; r++)
        for (int c = 0; c < rW; c++)
            if (rg[r][c] == '@') { if (dist[r][c] < 0) return -1; t += dist[r][c]; }
    return t;
}

#define RMAXR 16
static int rR, rncell, rcid[RMAXH][RMAXW], rcr[RMAXH * RMAXW], rcc[RMAXH * RMAXW], rnb[RMAXH * RMAXW][4];
static int rbdist[RMAXH * RMAXW], rstart[RMAXR], rbits, rcompof[RMAXH * RMAXW], rlidx[RMAXH * RMAXW];
static int *rcells_of[RMAXH * RMAXW], rrcomp[RMAXR];
static u64 *rhkey; static int *rhval; static size_t rhcap = (size_t)1 << 24, rhcount;
static size_t rhslot(u64 k) { u64 x = k * 0x9E3779B97F4A7C15ull; x ^= x >> 29; return x & (rhcap - 1); }
static int *rhfind(u64 k, int insert)
{
    size_t i = rhslot(k);
    while (rhval[i] >= 0) { if (rhkey[i] == k) return &rhval[i]; i = (i + 1) & (rhcap - 1); }
    if (!insert) return NULL;
    if (++rhcount * 10 > rhcap * 7) return NULL;
    rhkey[i] = k; return &rhval[i];
}
typedef struct { u64 *a; size_t n, cap; } vec;
static vec rbucket[4096];
static void rpush(int f, u64 s) { vec *v = &rbucket[f]; if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 1024; v->a = realloc(v->a, v->cap * 8); } v->a[v->n++] = s; }
static int rpos_of(u64 s, int i) { return rcells_of[rrcomp[i]][(int)((s >> (rbits * i)) & ((1ull << rbits) - 1))]; }

static long long ref_region2(void)
{
    rncell = 0; rR = 0;
    for (int r = 0; r < rH; r++) for (int c = 0; c < rW; c++) {
        rcid[r][c] = -1;
        if (rg[r][c] && rg[r][c] != '#') { rcid[r][c] = rncell; rcr[rncell] = r; rcc[rncell] = c; rncell++; }
    }
    for (int i = 0; i < rncell; i++) for (int d = 0; d < 4; d++) {
        int r = rcr[i] + DR[d], c = rcc[i] + DC[d];
        rnb[i][d] = (r >= 0 && r < rH && c >= 0 && c < rW) ? rcid[r][c] : -1;
    }
    static int q2[RMAXH * RMAXW]; int h = 0, t = 0;
    for (int i = 0; i < rncell; i++) { rbdist[i] = -1; if (rg[rcr[i]][rcc[i]] == 'S') { rbdist[i] = 0; q2[t++] = i; } }
    while (h < t) { int x = q2[h++]; for (int d = 0; d < 4; d++) { int y = rnb[x][d]; if (y >= 0 && rbdist[y] < 0) { rbdist[y] = rbdist[x] + 1; q2[t++] = y; } } }
    static int all[RMAXH * RMAXW]; int nall = 0, ncomp = 0, maxsize = 1;
    for (int i = 0; i < rncell; i++) rcompof[i] = -1;
    for (int i = 0; i < rncell; i++) {
        if (rcompof[i] >= 0) continue;
        int h2 = nall, t2 = nall; all[t2++] = i; rcompof[i] = ncomp;
        while (h2 < t2) { int x = all[h2++]; for (int d = 0; d < 4; d++) { int y = rnb[x][d]; if (y >= 0 && rcompof[y] < 0) { rcompof[y] = ncomp; all[t2++] = y; } } }
        rcells_of[ncomp] = &all[nall];
        for (int k = nall; k < t2; k++) rlidx[all[k]] = k - nall;
        nall = t2; ncomp++;
    }
    for (int i = 0; i < rncell; i++) if (rg[rcr[i]][rcc[i]] == '@') { if (rR == RMAXR) return -2; rstart[rR] = i; rrcomp[rR] = rcompof[i]; rR++; }
    for (int i = 0; i < rR; i++) { int sz = 0; for (int k = 0; k < rncell; k++) sz += rcompof[k] == rrcomp[i]; if (sz > maxsize) maxsize = sz; }
    rbits = 1; while ((1 << rbits) < maxsize) rbits++;
    if (rbits * rR > 64) return -2;
    for (int i = 0; i < rR; i++) if (rbdist[rstart[i]] < 0) return -1;
    u64 s0 = 0; for (int i = 0; i < rR; i++) s0 |= (u64)rlidx[rstart[i]] << (rbits * i);
    rhcount = 0; for (size_t i = 0; i < rhcap; i++) rhval[i] = -1;
    for (int f = 0; f < 4096; f++) rbucket[f].n = 0;
    int h0 = 0; for (int i = 0; i < rR; i++) if (rbdist[rstart[i]] > h0) h0 = rbdist[rstart[i]];
    *rhfind(s0, 1) = 0; rpush(h0, s0);
    for (int f = h0; f < 4096; f++) {
        while (rbucket[f].n) {
            u64 s = rbucket[f].a[--rbucket[f].n];
            int gs = *rhfind(s, 0);
            int hs = 0, p[RMAXR];
            for (int i = 0; i < rR; i++) { p[i] = rpos_of(s, i); if (rbdist[p[i]] > hs) hs = rbdist[p[i]]; }
            if (gs + hs != f) continue;
            if (hs == 0) return gs;
            for (int d = 0; d < 4; d++) {
                u64 n = 0; int hn = 0;
                for (int i = 0; i < rR; i++) {
                    int y = rnb[p[i]][d], np = p[i];
                    if (y >= 0) { int held = 0; for (int j = 0; j < rR; j++) if (p[j] == y) held = 1; if (!held) np = y; }
                    if (rbdist[np] < 0) hn = 1 << 20;
                    n |= (u64)rlidx[np] << (rbits * i);
                    if (rbdist[np] > hn) hn = rbdist[np];
                }
                if (hn >= 1 << 20) continue;
                int *gv = rhfind(n, 1);
                if (!gv) return -3;
                if (*gv < 0 || gs + 1 < *gv) { *gv = gs + 1; if (gs + 1 + hn < 4096) rpush(gs + 1 + hn, n); }
            }
        }
    }
    return -1;
}

static long long p1_ref(void)
{
    if (!split_regions()) return -1;
    long long prod = 1;
    for (int k = 0; k < NREG; k++) { ref_load(&REG[k]); long long m = ref_region1(); if (m < 0) return -1; prod *= m; }
    return prod;
}
static long long p2_ref(void)
{
    if (!rhkey) { rhkey = malloc(rhcap * sizeof *rhkey); rhval = malloc(rhcap * sizeof *rhval); }
    if (!split_regions()) return -1;
    long long prod = 1;
    for (int k = 0; k < NREG; k++) { ref_load(&REG[k]); long long m = ref_region2(); if (m < 0) return -1; prod *= m; }
    return prod;
}

/* ---------------------------------------------------------------- the fast versions: robots and their mazes */

#define MAXR 16                      /* robots per region */
#define MAXT 4096                    /* tiles per maze */
#define NONE 0xFFFF
typedef struct {
    int n;                           /* tiles in this robot's maze, tile 0 = the robot's start */
    u32 step[MAXT][4];               /* for tile t and word d: next tile | (its distance << 16) */
    u16 dist[MAXT];                  /* distance to the nearest shelter, NONE if none */
    u16 pred[4][MAXT][2];            /* the tiles that word d takes to tile t (at most 2), NONE padded */
    int gw, gh, small;               /* the maze's bounding box; small: it fits one 64-bit word */
    u64 open[4], all;                /* bits (row * gw + col in the box): tiles word d moves; every tile */
    u16 bit[MAXT];                   /* tile -> bit */
    u16 tile_of[64];                 /* bit -> tile */
} maze_t;
static maze_t MZ[MAXR];
static int K;                        /* robots in the region */
static int STAMP = 1;                /* per region and call: marks the tile maps below as current */
static int TSTAMP[258 * 258], TID[258 * 258];

/* Builds MZ[0..K) for region R: each robot's maze, numbered from its start by BFS, its word table and
   distances. Returns 0 if a maze holds two robots (then robots can block each other: the caller uses ref),
   if a robot cannot reach a shelter, or if a maze is too big. */
static int build(const region_t *R)
{
    int W = R->W;
    K = 0;
    int stamp_maze = 0;
    static int qt[MAXT];
    for (int r = 0; r < R->H; r++) {
        const char *row = R->row[r];
        for (int c = 0; c < R->len[r]; c++) {
            if (row[c] != '@') continue;
            int key = r * W + c;
            if (TSTAMP[key] >= STAMP) return 0;          /* already in an earlier robot's maze */
            if (K == MAXR) return 0;
            maze_t *M = &MZ[K];
            stamp_maze = STAMP + 1 + K;
            int n = 0, head = 0;
            TSTAMP[key] = stamp_maze; TID[key] = n; qt[n++] = key;
            while (head < n) {                           /* number the maze from the robot: BFS */
                int t = qt[head++], tr = t / W, tc = t % W;
                for (int d = 0; d < 4; d++) {
                    int r2 = tr + DR[d], c2 = tc + DC[d];
                    char ch = at(R, r2, c2);
                    if (ch == '#') continue;
                    int k2 = r2 * W + c2;
                    if (TSTAMP[k2] != stamp_maze) {
                        if (TSTAMP[k2] >= STAMP) return 0;  /* another robot's maze: shared */
                        if (n == MAXT) return 0;
                        TSTAMP[k2] = stamp_maze; TID[k2] = n; qt[n++] = k2;
                    }
                }
            }
            M->n = n;
            {                                           /* the bounding box, and bit boards if it fits a word */
                int r0 = 1 << 30, r1 = -1, c0 = 1 << 30, c1 = -1;
                for (int i = 0; i < n; i++) {
                    int tr = qt[i] / W, tc = qt[i] % W;
                    if (tr < r0) r0 = tr; if (tr > r1) r1 = tr; if (tc < c0) c0 = tc; if (tc > c1) c1 = tc;
                }
                M->gw = c1 - c0 + 1; M->gh = r1 - r0 + 1;
                M->small = M->gw * M->gh <= 64;
                if (M->small) {
                    M->all = 0; for (int d = 0; d < 4; d++) M->open[d] = 0;
                    for (int i = 0; i < n; i++) {
                        int tr = qt[i] / W, tc = qt[i] % W, bt = (tr - r0) * M->gw + (tc - c0);
                        M->bit[i] = (u16)bt; M->tile_of[bt] = (u16)i; M->all |= 1ull << bt;
                        for (int d = 0; d < 4; d++)
                            if (at(R, tr + DR[d], tc + DC[d]) != '#') M->open[d] |= 1ull << bt;
                    }
                }
            }
            int dq[MAXT], dh = 0, dt = 0;
            for (int i = 0; i < n; i++) {
                int t = qt[i];
                M->dist[i] = NONE;
                for (int d = 0; d < 4; d++) {
                    int r2 = t / W + DR[d], c2 = t % W + DC[d];
                    int nx = at(R, r2, c2) == '#' ? i : TID[r2 * W + c2];
                    M->step[i][d] = (u32)nx;
                }
                if (R->row[t / W][t % W] == 'S') { M->dist[i] = 0; dq[dt++] = i; }
            }
            while (dh < dt) {
                int x = dq[dh++];
                for (int d = 0; d < 4; d++) {
                    int y = (int)(M->step[x][d] & 0xFFFF);
                    if (M->dist[y] == NONE) { M->dist[y] = (u16)(M->dist[x] + 1); dq[dt++] = y; }
                }
            }
            if (M->dist[0] == NONE) return 0;
            for (int i = 0; i < n; i++)
                for (int d = 0; d < 4; d++) M->step[i][d] |= (u32)M->dist[M->step[i][d] & 0xFFFF] << 16;
            K++;
            /* mark this maze's tiles as taken for the region (stamps >= STAMP mean "some maze of this region") */
        }
    }
    STAMP += K + 2;
    if (STAMP > 0x3FFFFFFF) { memset(TSTAMP, 0, sizeof TSTAMP); STAMP = 1; }
    return K > 0;
}

/* v8: build() over a padded copy of the region (walls all round): neighbours by offsets, no bounds tests */
static int build2(const region_t *R)
{
    static char G[258 * 258];
    int W = R->W + 2;                                   /* padded: a wall all round, so no bounds tests */
    if (R->W > 256 || R->H > 256) return 0;
    memset(G, '#', (size_t)(R->H + 2) * (size_t)W);
    for (int r = 0; r < R->H; r++) memcpy(G + (r + 1) * W + 1, R->row[r], (size_t)R->len[r]);
    const int off[4] = { -W, W, -1, 1 };
    K = 0;
    int stamp_maze = 0;
    static int qt[MAXT];
    for (int r = 1; r <= R->H; r++) {
        const char *row = G + r * W;
        for (int c = 1; c <= R->len[r - 1]; c++) {
            if (row[c] != '@') continue;
            int key = r * W + c;
            if (TSTAMP[key] >= STAMP) return 0;          /* already in an earlier robot's maze */
            if (K == MAXR) return 0;
            maze_t *M = &MZ[K];
            stamp_maze = STAMP + 1 + K;
            int n = 0, head = 0;
            TSTAMP[key] = stamp_maze; TID[key] = n; qt[n++] = key;
            while (head < n) {                           /* number the maze from the robot: BFS */
                int t = qt[head++];
                for (int d = 0; d < 4; d++) {
                    int k2 = t + off[d];
                    if (G[k2] == '#') continue;
                    if (TSTAMP[k2] != stamp_maze) {
                        if (TSTAMP[k2] >= STAMP) return 0;  /* another robot's maze: shared */
                        if (n == MAXT) return 0;
                        TSTAMP[k2] = stamp_maze; TID[k2] = n; qt[n++] = k2;
                    }
                }
            }
            M->n = n;
            {                                           /* the bounding box, and bit boards if it fits a word */
                int r0 = 1 << 30, r1 = -1, c0 = 1 << 30, c1 = -1;
                for (int i = 0; i < n; i++) {
                    int tr = qt[i] / W, tc = qt[i] % W;
                    if (tr < r0) r0 = tr; if (tr > r1) r1 = tr; if (tc < c0) c0 = tc; if (tc > c1) c1 = tc;
                }
                M->gw = c1 - c0 + 1; M->gh = r1 - r0 + 1;
                M->small = M->gw * M->gh <= 64;
                if (M->small) {
                    M->all = 0; for (int d = 0; d < 4; d++) M->open[d] = 0;
                    for (int i = 0; i < n; i++) {
                        int tr = qt[i] / W, tc = qt[i] % W, bt = (tr - r0) * M->gw + (tc - c0);
                        M->bit[i] = (u16)bt; M->tile_of[bt] = (u16)i; M->all |= 1ull << bt;
                        for (int d = 0; d < 4; d++)
                            if (G[qt[i] + off[d]] != '#') M->open[d] |= 1ull << bt;
                    }
                }
            }
            int dq[MAXT], dh = 0, dt = 0;
            for (int i = 0; i < n; i++) {
                int t = qt[i];
                M->dist[i] = NONE;
                for (int d = 0; d < 4; d++) {
                    int k2 = t + off[d];
                    M->step[i][d] = (u32)(G[k2] == '#' ? i : TID[k2]);
                }
                if (G[t] == 'S') { M->dist[i] = 0; dq[dt++] = i; }
            }
            while (dh < dt) {
                int x = dq[dh++];
                for (int d = 0; d < 4; d++) {
                    int y = (int)(M->step[x][d] & 0xFFFF);
                    if (M->dist[y] == NONE) { M->dist[y] = (u16)(M->dist[x] + 1); dq[dt++] = y; }
                }
            }
            if (M->dist[0] == NONE) return 0;
            for (int i = 0; i < n; i++)
                for (int d = 0; d < 4; d++) M->step[i][d] |= (u32)M->dist[M->step[i][d] & 0xFFFF] << 16;
            K++;
            /* mark this maze's tiles as taken for the region (stamps >= STAMP mean "some maze of this region") */
        }
    }
    STAMP += K + 2;
    if (STAMP > 0x3FFFFFFF) { memset(TSTAMP, 0, sizeof TSTAMP); STAMP = 1; }
    return K > 0;
}

/* v11: build2 with its passes fused. The step table is filled as each tile leaves the numbering queue (its
   neighbours are numbered by then); the bounding box and bit boards only for mazes of at most 64 tiles; the
   distance BFS from the shelter also records each tile's parent and the word toward it, and whether the maze is
   a tree with one shelter, so the bounds need no pass of their own. */
static int TREE3[MAXR], HAVE_TREE3;
static int PAR[MAXR][MAXT], WRD[MAXR][MAXT];          /* parent toward the shelter and the word that goes there */
static int build3(const region_t *R)
{
    static char G[258 * 258];
    int W = R->W + 2;
    if (R->W > 256 || R->H > 256) return 0;
    memset(G, '#', (size_t)(R->H + 2) * (size_t)W);
    for (int r = 0; r < R->H; r++) memcpy(G + (r + 1) * W + 1, R->row[r], (size_t)R->len[r]);
    const int off[4] = { -W, W, -1, 1 };
    K = 0;
    static int qt[MAXT];
    for (int r = 1; r <= R->H; r++) {
        const char *row = G + r * W;
        const char *at_ = memchr(row + 1, '@', (size_t)R->len[r - 1]);
        while (at_) {
            int c = (int)(at_ - row);
            int key = r * W + c;
            if (TSTAMP[key] >= STAMP) return 0;
            if (K == MAXR) return 0;
            maze_t *M = &MZ[K];
            int stamp_maze = STAMP + 1 + K;
            int n = 0, head = 0, edges = 0, dt = 0;
            static int dq[MAXT];
            TSTAMP[key] = stamp_maze; TID[key] = n; qt[n++] = key;
            while (head < n) {
                int i = head, t = qt[head++];
                u32 st[4];
                for (int d = 0; d < 4; d++) {
                    int k2 = t + off[d];
                    if (G[k2] == '#') { st[d] = (u32)i; continue; }
                    if (TSTAMP[k2] != stamp_maze) {
                        if (TSTAMP[k2] >= STAMP) return 0;
                        if (n == MAXT) return 0;
                        TSTAMP[k2] = stamp_maze; TID[k2] = n; qt[n++] = k2;
                    }
                    st[d] = (u32)TID[k2]; edges++;
                }
                for (int d = 0; d < 4; d++) M->step[i][d] = st[d];
                M->dist[i] = NONE;
                if (G[t] == 'S') { M->dist[i] = 0; dq[dt++] = i; PAR[K][i] = i; WRD[K][i] = -1; }
            }
            M->n = n;
            M->small = 0;
            if (n <= 64) {
                int r0 = 1 << 30, r1 = -1, c0 = 1 << 30, c1 = -1;
                for (int i = 0; i < n; i++) {
                    int tr = qt[i] / W, tc = qt[i] % W;
                    if (tr < r0) r0 = tr;
                    if (tr > r1) r1 = tr;
                    if (tc < c0) c0 = tc;
                    if (tc > c1) c1 = tc;
                }
                M->gw = c1 - c0 + 1; M->gh = r1 - r0 + 1;
                M->small = M->gw * M->gh <= 64;
                if (M->small) {
                    M->all = 0; for (int d = 0; d < 4; d++) M->open[d] = 0;
                    for (int i = 0; i < n; i++) {
                        int tr = qt[i] / W, tc = qt[i] % W, bt = (tr - r0) * M->gw + (tc - c0);
                        M->bit[i] = (u16)bt; M->tile_of[bt] = (u16)i; M->all |= 1ull << bt;
                        for (int d = 0; d < 4; d++)
                            if (G[qt[i] + off[d]] != '#') M->open[d] |= 1ull << bt;
                    }
                }
            }
            int shelters = dt, dh = 0;
            while (dh < dt) {                           /* distances, parents and words toward the shelter */
                int x = dq[dh++];
                u16 nd = (u16)(M->dist[x] + 1);
                for (int d = 0; d < 4; d++) {
                    int y = (int)M->step[x][d];
                    if (M->dist[y] == NONE) { M->dist[y] = nd; PAR[K][y] = x; WRD[K][y] = d ^ 1; dq[dt++] = y; }
                }
            }
            if (M->dist[0] == NONE) return 0;
            for (int i = 0; i < n; i++)
                for (int d = 0; d < 4; d++) M->step[i][d] |= (u32)M->dist[M->step[i][d]] << 16;
            TREE3[K] = shelters == 1 && edges == 2 * (n - 1);
            K++;
            at_ = memchr(at_ + 1, '@', (size_t)(row + R->len[r - 1] + 1 - (at_ + 1)));
        }
    }
    STAMP += K + 2;
    if (STAMP > 0x3FFFFFFF) { memset(TSTAMP, 0, sizeof TSTAMP); STAMP = 1; }
    HAVE_TREE3 = 1;
    return K > 0;
}

/* ---------------------------------------------------------------- part 1 */

static long long p1_fast(void)
{
    if (!split_regions()) return -1;
    long long prod = 1;
    for (int k = 0; k < NREG; k++) {
        if (REG[k].W > 256 || REG[k].H > 256 || !build(&REG[k])) { ref_load(&REG[k]); long long m = ref_region1(); if (m < 0) return -1; prod *= m; continue; }
        long long s = 0;
        for (int i = 0; i < K; i++) s += MZ[i].dist[0];
        prod *= s;
    }
    return prod;
}

/* ---------------------------------------------------------------- part 2 search, shared */

static int BITS[MAXR], OFF[MAXR];
static u64 MASK[MAXR];

/* the hash: keys (EMPTY: unused), values g | CLOSED. Sized to the search, cleared only where used. */
#define EMPTY (~0ull)
#define CLOSED 0x80000000u
static u64 *HK; static u32 *HV; static size_t HCAP, HUSED, HMASK;
static u32 *HSLOTS; static size_t NSLOTS;          /* slots written this search, to clear only those */

static void hash_reset(size_t want)
{
    size_t cap = 1 << 12;
    while (cap < 2 * want) cap <<= 1;
    if (cap > HCAP) {
        free(HK); free(HV); free(HSLOTS);
        HK = malloc(cap * sizeof *HK); HV = malloc(cap * sizeof *HV); HSLOTS = malloc(cap / 2 * sizeof *HSLOTS);
        for (size_t i = 0; i < cap; i++) HK[i] = EMPTY;
        HCAP = cap;
    } else {
        for (size_t i = 0; i < NSLOTS; i++) HK[HSLOTS[i]] = EMPTY;
    }
    HMASK = HCAP - 1; HUSED = 0; NSLOTS = 0;
}
static inline size_t hidx(u64 k) { k *= 0x9E3779B97F4A7C15ull; return (size_t)(k ^ (k >> 31)) & HMASK; }
static void hash_grow(void);
/* the slot of k, inserting it with value v if absent (returns a pointer to its value) */
static inline u32 *hget(u64 k, u32 v, int *fresh)
{
    size_t i = hidx(k);
    while (HK[i] != EMPTY) { if (HK[i] == k) { *fresh = 0; return &HV[i]; } i = (i + 1) & HMASK; }
    if (2 * (HUSED + 1) > HCAP) { hash_grow(); return hget(k, v, fresh); }
    HK[i] = k; HV[i] = v; HUSED++; HSLOTS[NSLOTS++] = (u32)i; *fresh = 1;
    return &HV[i];
}
static void hash_grow(void)
{
    size_t oc = HCAP, nc = 2 * oc;
    u64 *ok = HK; u32 *ov = HV;
    HK = malloc(nc * sizeof *HK); HV = malloc(nc * sizeof *HV);
    free(HSLOTS); HSLOTS = malloc(nc / 2 * sizeof *HSLOTS);
    for (size_t i = 0; i < nc; i++) HK[i] = EMPTY;
    HCAP = nc; HMASK = nc - 1; HUSED = 0; NSLOTS = 0;
    for (size_t i = 0; i < oc; i++) if (ok[i] != EMPTY) { int f; hget(ok[i], ov[i], &f); }
    free(ok); free(ov);
}

/* the bucket queue: one stack per f; states pushed with their g */
typedef struct { u64 s; u32 g; } qent;
typedef struct { qent *a; u32 n, cap; } qvec;
#define MAXF 8192
static qvec Q[MAXF];
static inline void qpush(int f, u64 s, u32 g)
{
    qvec *v = &Q[f];
    if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 256; v->a = realloc(v->a, v->cap * sizeof *v->a); }
    v->a[v->n].s = s; v->a[v->n].g = g; v->n++;
}

/* pair pattern databases */
#define PDB_MAX (1 << 15)
typedef struct { int i, j, nj; u16 *d; } pdb_t;
static pdb_t PDB[MAXR * (MAXR - 1) / 2];
static int NPDB;
static u16 PDBMEM[MAXR * (MAXR - 1) / 2][PDB_MAX];

static void build_preds(void)
{
    for (int r = 0; r < K; r++) {
        maze_t *M = &MZ[r];
        for (int d = 0; d < 4; d++)
            for (int t = 0; t < M->n; t++) M->pred[d][t][0] = M->pred[d][t][1] = NONE;
        for (int t = 0; t < M->n; t++)
            for (int d = 0; d < 4; d++) {
                int y = (int)(M->step[t][d] & 0xFFFF);
                u16 *p = M->pred[d][y];
                if (p[0] == NONE) p[0] = (u16)t; else p[1] = (u16)t;
            }
    }
}

/* the exact broadcast distance of robots i and j alone, from every pair of tiles: backward BFS from the pairs
   where both are on shelters */
static void build_pdb(pdb_t *P)
{
    maze_t *A = &MZ[P->i], *B = &MZ[P->j];
    int na = A->n, nb = B->n;
    u16 *d = P->d;
    static u16 qa[PDB_MAX], qb[PDB_MAX];            /* the queue, as tile pairs: no division to split them */
    u32 h = 0, t = 0;
    memset(d, 0xFF, (size_t)na * (size_t)nb * sizeof *d);
    for (int a = 0; a < na; a++)
        if (A->dist[a] == 0)
            for (int b = 0; b < nb; b++)
                if (B->dist[b] == 0) { d[a * nb + b] = 0; qa[t] = (u16)a; qb[t] = (u16)b; t++; }
    while (h < t) {
        int a = qa[h], b = qb[h]; h++;
        u16 nd = (u16)(d[a * nb + b] + 1);
        for (int w = 0; w < 4; w++) {
            const u16 *pa = A->pred[w][a], *pb = B->pred[w][b];
            for (int u = 0; u < 2 && pa[u] != NONE; u++) {
                u16 *row = d + pa[u] * nb;
                for (int v = 0; v < 2 && pb[v] != NONE; v++)
                    if (row[pb[v]] == NONE) { row[pb[v]] = nd; qa[t] = pa[u]; qb[t] = pb[v]; t++; }
            }
        }
    }
}

/* v7: the same backward search with robot j's tiles as one 64-bit board (its maze's bounding box fits a word):
   the tiles y that word w takes into a set T are (T shifted back by w's step, where w moves) | (T where w is
   blocked), a handful of instructions for every tile of j at once. The frontier is one board per tile of i. */
static void build_pdb_bits(pdb_t *P)
{
    maze_t *A = &MZ[P->i], *B = &MZ[P->j];
    int na = A->n, nb = B->n, gw = B->gw;
    u16 *d = P->d;
    static u64 F[MAXT], N[MAXT], V[MAXT];
    static int rows[MAXT], nrows, nrows2, rows2[MAXT];
    u64 goalB = 0;
    for (int b = 0; b < nb; b++) if (B->dist[b] == 0) goalB |= 1ull << B->bit[b];
    nrows = 0;
    for (int a = 0; a < na; a++) {
        F[a] = A->dist[a] == 0 ? goalB : 0; V[a] = F[a]; N[a] = 0;
        if (F[a]) rows[nrows++] = a;
    }
    memset(d, 0xFF, (size_t)na * (size_t)nb * sizeof *d);
    u16 layer = 0;
    while (nrows) {
        for (int k = 0; k < nrows; k++) {               /* write this layer's distances */
            int a = rows[k];
            for (u64 m = F[a]; m; m &= m - 1) d[a * nb + B->tile_of[__builtin_ctzll(m)]] = layer;
        }
        layer++;
        nrows2 = 0;
        for (int k = 0; k < nrows; k++) {
            int a = rows[k];
            u64 T = F[a];
            u64 pre[4] = {                               /* the tiles of j that each word takes into T */
                ((T << gw) & B->open[0]) | (T & ~B->open[0]),   /* up: y moves to y - gw */
                ((T >> gw) & B->open[1]) | (T & ~B->open[1]),   /* down */
                ((T << 1) & B->open[2]) | (T & ~B->open[2]),    /* left */
                ((T >> 1) & B->open[3]) | (T & ~B->open[3]),    /* right */
            };
            for (int w = 0; w < 4; w++) {
                const u16 *pa = A->pred[w][a];
                for (int u = 0; u < 2 && pa[u] != NONE; u++) {
                    int x = pa[u];
                    u64 add = pre[w] & B->all & ~V[x] & ~N[x];
                    if (add) { if (!N[x]) rows2[nrows2++] = x; N[x] |= add; }
                }
            }
        }
        for (int k = 0; k < nrows; k++) F[rows[k]] = 0;
        for (int k = 0; k < nrows2; k++) { int x = rows2[k]; F[x] = N[x]; V[x] |= N[x]; N[x] = 0; rows[k] = x; }
        nrows = nrows2;
    }
}
static int PDB_BITS;

static int PDB_LIMIT = PDB_MAX, PDB_TOP = MAXR;
static void make_pdbs(int pdb_mode)
{
    NPDB = 0;
    if (pdb_mode == 0 || K < 3) return;
    int any = 0, top[MAXR] = { 0 };
    for (int m = 0; m < PDB_TOP && m < K; m++) {      /* the PDB_TOP robots farthest from home */
        int best = -1;
        for (int i = 0; i < K; i++) if (!top[i] && (best < 0 || MZ[i].dist[0] > MZ[best].dist[0])) best = i;
        top[best] = 1;
    }
    for (int i = 0; i < K; i++)
        for (int j = i + 1; j < K; j++) {
            if (!top[i] || !top[j]) continue;
            if (MZ[i].n * MZ[j].n > PDB_LIMIT) continue;
            if (pdb_mode == 2 && K < 4 && (MZ[i].n > 64 || MZ[j].n > 64)) continue;
            if (!any) { build_preds(); any = 1; }
            pdb_t *P = &PDB[NPDB];
            P->i = i; P->j = j; P->nj = MZ[j].n; P->d = PDBMEM[NPDB];
            if (PDB_BITS && MZ[j].small) build_pdb_bits(P); else build_pdb(P);
            NPDB++;
        }
}

/* Lazy subsequence bounds (v5), for pairs of tree mazes with one shelter each. In a tree the walk from tile a to
   the shelter crosses every edge of the path between them, the last crossings in order, so every word that
   brings robot i home contains the path's words (as a subsequence). A word that brings robots i and j home
   contains both paths, so it is at least as long as their shortest common supersequence:
       |path(a)| + |path(b)| - LCS(path(a), path(b)).
   path(a) is word(a) followed by path(parent(a)), so the LCS table fills by
       L(a, b) = word(a) == word(b) ? 1 + L(pa, pb) : max(L(pa, b), L(a, pb)),     L = 0 at a shelter,
   but only over the tiles the search reaches and their ancestors: rows and columns are added on demand. */
typedef struct {
    int i, j, nb;
    u16 *L;                              /* L[a * nb + b], valid for a in SA, b in SB */
    int *SA, *SB, nsa, nsb;              /* rows and columns computed, ancestors first */
    u32 *ina, *inb;                      /* == stamp: a is in SA (b in SB) */
    u32 stamp;
} scs_t;
static scs_t SCS[MAXR * (MAXR - 1) / 2];
static int NSCS;
static u32 SCS_STAMP = 1;

static inline void scs_cell(scs_t *S, int a, int b)
{
    int i = S->i, j = S->j, nb = S->nb;
    u16 v;
    if (MZ[i].dist[a] == 0 || MZ[j].dist[b] == 0) v = 0;
    else {
        int pa = PAR[i][a], pb = PAR[j][b];
        if (WRD[i][a] == WRD[j][b]) v = (u16)(1 + S->L[pa * nb + pb]);
        else { u16 x = S->L[pa * nb + b], y = S->L[a * nb + pb]; v = x > y ? x : y; }
    }
    S->L[a * nb + b] = v;
}
static void scs_row(scs_t *S, int a)            /* add row a; its parent's row is there */
{
    int chain[MAXT], n = 0;
    while (S->ina[a] != S->stamp) { chain[n++] = a; if (MZ[S->i].dist[a] == 0) break; a = PAR[S->i][a]; }
    while (n > 0) {
        int x = chain[--n];
        for (int k = 0; k < S->nsb; k++) scs_cell(S, x, S->SB[k]);
        S->ina[x] = S->stamp; S->SA[S->nsa++] = x;
    }
}
static void scs_col(scs_t *S, int b)
{
    int chain[MAXT], n = 0;
    while (S->inb[b] != S->stamp) { chain[n++] = b; if (MZ[S->j].dist[b] == 0) break; b = PAR[S->j][b]; }
    while (n > 0) {
        int y = chain[--n];
        S->inb[y] = S->stamp; S->SB[S->nsb++] = y;
        for (int k = 0; k < S->nsa; k++) scs_cell(S, S->SA[k], y);
    }
}
static inline int scs_bound(scs_t *S, int a, int b)
{
    if (S->ina[a] != S->stamp) scs_row(S, a);
    if (S->inb[b] != S->stamp) scs_col(S, b);
    return (int)MZ[S->i].dist[a] + (int)MZ[S->j].dist[b] - S->L[a * S->nb + b];
}

/* a tree with one shelter: n - 1 edges; parents and words toward the shelter */
static int tree_one_shelter(int r)
{
    if (HAVE_TREE3) return TREE3[r];                  /* build3 found it already */
    maze_t *M = &MZ[r];
    int edges = 0, shelters = 0;
    for (int t = 0; t < M->n; t++) {
        shelters += M->dist[t] == 0;
        for (int d = 0; d < 4; d++) edges += (int)(M->step[t][d] & 0xFFFF) != t;
    }
    if (shelters != 1 || edges != 2 * (M->n - 1)) return 0;
    for (int t = 0; t < M->n; t++) {
        PAR[r][t] = t; WRD[r][t] = -1;
        for (int d = 0; d < 4; d++) {
            int y = (int)(M->step[t][d] & 0xFFFF);
            if (y != t && M->dist[y] + 1 == M->dist[t]) { PAR[r][t] = y; WRD[r][t] = d; break; }
        }
    }
    return 1;
}

static void make_scs(int on)
{
    NSCS = 0;
    if (!on || K < 2) return;
    static int tree[MAXR];
    for (int i = 0; i < K; i++) tree[i] = tree_one_shelter(i);
    for (int i = 0; i < K; i++)
        for (int j = i + 1; j < K; j++) {
            if (!tree[i] || !tree[j]) continue;
            int done = 0;                                /* an exact pair database already covers it */
            for (int k = 0; k < NPDB; k++) done |= PDB[k].i == i && PDB[k].j == j;
            if (done) continue;
            size_t cells = (size_t)MZ[i].n * (size_t)MZ[j].n;
            if (cells > ((size_t)1 << 24)) continue;
            scs_t *S = &SCS[NSCS];
            static size_t cap[MAXR * (MAXR - 1) / 2];
            if (cap[NSCS] < cells) {
                free(S->L); S->L = malloc(cells * sizeof *S->L); cap[NSCS] = cells;
            }
            if (!S->SA) {
                S->SA = malloc(MAXT * sizeof(int)); S->SB = malloc(MAXT * sizeof(int));
                S->ina = calloc(MAXT, sizeof(u32)); S->inb = calloc(MAXT, sizeof(u32));
            }
            S->i = i; S->j = j; S->nb = MZ[j].n; S->nsa = S->nsb = 0; S->stamp = ++SCS_STAMP;
            NSCS++;
        }
}

/* v8's lazy bounds: the same table, kept in the order rows and columns were added (rank), so a parent's rank is
   always smaller, a row is one pass over contiguous memory, and a cell is a few branch-free instructions. */
typedef struct {
    int i, j, cb;                        /* cb: row length (robot j's tiles) */
    u16 *L;                              /* L[ra * cb + rb] */
    int nsa, nsb;
    u16 *rank_a, *rank_b;                /* tile -> rank, valid when stamp matches */
    u32 *sa, *sb, stamp;
    u16 *pra, *prb;                      /* rank -> parent's rank */
    u8 *wa, *wb;                         /* rank -> the word toward the shelter */
} scs2_t;
static scs2_t S2[MAXR * (MAXR - 1) / 2];
static int NS2, S2_ON, S2_CARRY;

static void s2_add_row(scs2_t *S, int x)    /* x's parent is in */
{
    int ra = S->nsa++;
    S->rank_a[x] = (u16)ra; S->sa[x] = S->stamp;
    int p = MZ[S->i].dist[x] == 0 ? ra : S->rank_a[PAR[S->i][x]];
    S->pra[ra] = (u16)p; S->wa[ra] = (u8)WRD[S->i][x];
    u16 *rowC = S->L + (size_t)ra * S->cb;
    if (ra == 0) { for (int rb = 0; rb < S->nsb; rb++) rowC[rb] = 0; return; }
    const u16 *rowP = S->L + (size_t)p * S->cb;
    u8 w = S->wa[ra];
    rowC[0] = 0;
    if (S2_CARRY || D10_CARRY) {   /* v9: the previous cell stays in a register (no store-to-load forward along a chain) */
    u16 prev = 0;
    for (int rb = 1; rb < S->nsb; rb++) {
        int q = S->prb[rb];
        u16 v1 = (u16)(rowP[q] + 1), x1 = rowP[rb], x2 = q == rb - 1 ? prev : rowC[q];
        u16 v2 = x1 > x2 ? x1 : x2;
        prev = S->wb[rb] == w ? v1 : v2;
        rowC[rb] = prev;
    }
    } else {
    for (int rb = 1; rb < S->nsb; rb++) {
        int q = S->prb[rb];
        u16 v1 = (u16)(rowP[q] + 1), x1 = rowP[rb], x2 = rowC[q];
        u16 v2 = x1 > x2 ? x1 : x2;
        rowC[rb] = S->wb[rb] == w ? v1 : v2;
    }
    }
}
static void s2_add_col(scs2_t *S, int y)
{
    int rb = S->nsb++;
    S->rank_b[y] = (u16)rb; S->sb[y] = S->stamp;
    int q = MZ[S->j].dist[y] == 0 ? rb : S->rank_b[PAR[S->j][y]];
    S->prb[rb] = (u16)q; S->wb[rb] = (u8)WRD[S->j][y];
    u16 *L = S->L; int cb = S->cb;
    if (rb == 0) { for (int ra = 0; ra < S->nsa; ra++) L[(size_t)ra * cb] = 0; return; }
    u8 w = S->wb[rb];
    if (S->nsa) L[rb] = 0;
    if (S2_CARRY || D10_CARRY) {
    u16 prev = 0;
    for (int ra = 1; ra < S->nsa; ra++) {
        int p = S->pra[ra];
        u16 v1 = (u16)(L[(size_t)p * cb + q] + 1), x1 = p == ra - 1 ? prev : L[(size_t)p * cb + rb], x2 = L[(size_t)ra * cb + q];
        u16 v2 = x1 > x2 ? x1 : x2;
        prev = S->wa[ra] == w ? v1 : v2;
        L[(size_t)ra * cb + rb] = prev;
    }
    } else {
    for (int ra = 1; ra < S->nsa; ra++) {
        int p = S->pra[ra];
        u16 v1 = (u16)(L[(size_t)p * cb + q] + 1), x1 = L[(size_t)p * cb + rb], x2 = L[(size_t)ra * cb + q];
        u16 v2 = x1 > x2 ? x1 : x2;
        L[(size_t)ra * cb + rb] = S->wa[ra] == w ? v1 : v2;
    }
    }
}
static void s2_need_a(scs2_t *S, int a)
{
    int chain[MAXT], n = 0;
    while (S->sa[a] != S->stamp) { chain[n++] = a; if (MZ[S->i].dist[a] == 0) break; a = PAR[S->i][a]; }
    while (n > 0) s2_add_row(S, chain[--n]);
}
static void s2_need_b(scs2_t *S, int b)
{
    int chain[MAXT], n = 0;
    while (S->sb[b] != S->stamp) { chain[n++] = b; if (MZ[S->j].dist[b] == 0) break; b = PAR[S->j][b]; }
    while (n > 0) s2_add_col(S, chain[--n]);
}
static inline int s2_bound(scs2_t *S, int a, int b)
{
    if (S->sa[a] != S->stamp) s2_need_a(S, a);
    if (S->sb[b] != S->stamp) s2_need_b(S, b);
    return (int)MZ[S->i].dist[a] + (int)MZ[S->j].dist[b] - S->L[(size_t)S->rank_a[a] * S->cb + S->rank_b[b]];
}
/* v12: the start paths' block of the table, 64 columns at a time. Both robots' paths home from their starts
   are plain strings, ranks 0 (the shelter) .. n and 0 .. m, so L over that block is LCS of their reversed
   prefixes, which the bit-vector LCS (Allison and Dix 1986; Hyyroe 2004) gives a row at a time: with V all ones
   and M[c] the columns whose word is c, each row's word x does U = V & M[x]; V = (V + U) | (V & ~U), and
   L(row, j) is the number of zero bits of V below bit j. The row is unpacked into the table by a running count,
   so every later lookup and lazy row or column works as before. */
static int S2_BITPAR, S2_PFX, S2_SWAR;
/* v13: PFX[b][k] = the number of set bits of byte b at positions 0..k (a table that depends on no input) */
static u16 PFX[256][8];
static void pfx_init(void)
{
    if (PFX[255][7]) return;
    for (int b = 0; b < 256; b++) { int c = 0; for (int k = 0; k < 8; k++) { c += (b >> k) & 1; PFX[b][k] = (u16)c; } }
}
static void s2_bitpar(scs2_t *S)
{
    if (S2_PFX) pfx_init();
    s2_need_a(S, 0);                                  /* A's path: ranks 0 .. n, no cells yet (no columns) */
    int na = S->nsa; S->nsa = 0;
    s2_need_b(S, 0);                                  /* B's path: ranks 0 .. m, no cells (no rows) */
    S->nsa = na;
    int m = S->nsb - 1, nw = (m + 63) / 64, cb = S->cb;
    u64 Mk[4][MAXT / 64 + 1], V[MAXT / 64 + 1];
    for (int c = 0; c < 4; c++) for (int w = 0; w < nw; w++) Mk[c][w] = 0;
    for (int j = 1; j <= m; j++) Mk[S->wb[j]][(j - 1) >> 6] |= 1ull << ((j - 1) & 63);
    for (int w = 0; w < nw; w++) V[w] = ~0ull;
    u16 *L = S->L;
    for (int j = 0; j <= m; j++) L[j] = 0;            /* the shelter's row */
    for (int i = 1; i < na; i++) {
        const u64 *Mx = Mk[S->wa[i]];
        u64 carry = 0;
        for (int w = 0; w < nw; w++) {
            u64 v = V[w], u = v & Mx[w];
            u64 sum = v + u, s2 = sum + carry;
            carry = (sum < v) | (s2 < sum);
            V[w] = s2 | (v & ~u);
        }
        u16 *row = L + (size_t)i * cb;
        u16 acc = 0;
        row[0] = 0;
        if (S2_PFX) {                               /* v13: a byte of zero bits at a time, from a table */
            u16 *o = row + 1;
            int left = m;
            for (int w = 0; w < nw && left > 0; w++) {
                u64 z = ~V[w];
                for (int t = 0; t < 8 && left > 0; t++, z >>= 8, o += 8, left -= 8) {
                    const u16 *pf = PFX[z & 0xFF];
                    if (left >= 8 && S2_SWAR) {   /* v14: 8 lanes as two u64 adds (a cell is < 4096: no lane carries) */
                        u64 lo, hi, a4 = (u64)acc * 0x0001000100010001ull;
                        memcpy(&lo, pf, 8); memcpy(&hi, pf + 4, 8);
                        lo += a4; hi += a4;
                        memcpy(o, &lo, 8); memcpy(o + 4, &hi, 8);
                    }
                    else if (left >= 8) { for (int k = 0; k < 8; k++) o[k] = (u16)(acc + pf[k]); }
                    else { for (int k = 0; k < left; k++) o[k] = (u16)(acc + pf[k]); }
                    acc = (u16)(acc + pf[7]);
                }
            }
            continue;
        }
        for (int w = 0; w < nw; w++) {
            u64 z = ~V[w];
            int lim = m - 64 * w < 64 ? m - 64 * w : 64;
            for (int k = 0; k < lim; k++) { acc = (u16)(acc + ((z >> k) & 1)); row[64 * w + k + 1] = acc; }
        }
    }
}

static void make_s2(void)
{
    NS2 = 0;
    if (!S2_ON || K < 2 || NPDB > 0) return;            /* only where no exact pair database was built */
    static int tree[MAXR];
    for (int i = 0; i < K; i++) tree[i] = tree_one_shelter(i);
    for (int i = 0; i < K; i++)
        for (int j = i + 1; j < K; j++) {
            if (!tree[i] || !tree[j]) continue;
            size_t cells = (size_t)MZ[i].n * (size_t)MZ[j].n;
            if (cells > ((size_t)1 << 24)) continue;
            scs2_t *S = &S2[NS2];
            static size_t cap[MAXR * (MAXR - 1) / 2];
            if (cap[NS2] < cells) { free(S->L); S->L = malloc(cells * sizeof *S->L); cap[NS2] = cells; }
            if (!S->sa) {
                S->rank_a = malloc(MAXT * 2); S->rank_b = malloc(MAXT * 2);
                S->sa = calloc(MAXT, 4); S->sb = calloc(MAXT, 4);
                S->pra = malloc(MAXT * 2); S->prb = malloc(MAXT * 2); S->wa = malloc(MAXT); S->wb = malloc(MAXT);
            }
            S->i = i; S->j = j; S->cb = MZ[j].n; S->nsa = S->nsb = 0; S->stamp = ++SCS_STAMP;
            if (S2_BITPAR) s2_bitpar(S);
            NS2++;
        }
}

/* the estimate for tiles p[0..K), given the robots' own largest distance hs */
static inline int estimate(const int *p, int hs)
{
    int h = hs;
    for (int k = 0; k < NPDB; k++) {
        int v = PDB[k].d[p[PDB[k].i] * PDB[k].nj + p[PDB[k].j]];
        if (v > h) h = v;
    }
    for (int k = 0; k < NSCS; k++) {
        int v = scs_bound(&SCS[k], p[SCS[k].i], p[SCS[k].j]);
        if (v > h) h = v;
    }
    for (int k = 0; k < NS2; k++) {
        int v = s2_bound(&S2[k], p[S2[k].i], p[S2[k].j]);
        if (v > h) h = v;
    }
    return h;
}

/* A* over packed joint states (hash), or over a dense mixed-radix table (dense = 1) */
static u32 *DENSE; static size_t DENSE_CAP; static u32 DSTAMP = 1;     /* entries: stamp << 16 | g, CLOSED */
static int SCS_ON;
static long long search(int pdb_mode, int dense_ok)
{
    make_pdbs(pdb_mode);
    make_scs(SCS_ON);
    make_s2();
    int tot = 0;
    for (int i = 0; i < K; i++) {
        int b = 1; while ((1 << b) < MZ[i].n) b++;
        BITS[i] = b; OFF[i] = tot; MASK[i] = (1ull << b) - 1; tot += b;
    }
    if (tot > 63) return -2;
    /* dense: the product of the mazes, if small */
    double prod = 1; for (int i = 0; i < K; i++) prod *= MZ[i].n;
    int dense = dense_ok && prod <= (double)(1 << 22);
    u64 stride[MAXR];
    if (dense) {
        u64 s = 1;
        for (int i = K - 1; i >= 0; i--) { stride[i] = s; s *= (u64)MZ[i].n; }
        if (DENSE_CAP < s) { free(DENSE); DENSE = calloc(s, sizeof *DENSE); DENSE_CAP = s; DSTAMP = 1; }
        if (++DSTAMP >= 0x7FFF) { memset(DENSE, 0, DENSE_CAP * sizeof *DENSE); DSTAMP = 1; }
    } else hash_reset(1 << 10);
    int fmax = 0;
    for (int f = 0; f < MAXF; f++) Q[f].n = 0;
    int p[MAXR], h0 = 0;
    for (int i = 0; i < K; i++) { p[i] = 0; if (MZ[i].dist[0] > h0) h0 = MZ[i].dist[0]; }
    h0 = estimate(p, h0);
    if (h0 >= MAXF) return -1;
    const u32 st = DSTAMP << 16;
    u64 s0 = 0;                                       /* state: packed tiles (hash) or the dense index */
    if (dense) DENSE[0] = st | 0; else { int fr; hget(0, 0, &fr); }
    qpush(h0, s0, 0);
    fmax = h0;
    for (int f = h0; f <= fmax && f < MAXF; f++) {
        while (Q[f].n) {
            qent e = Q[f].a[--Q[f].n];
            u64 s = e.s; u32 g = e.g;
            u32 *slot;
            if (dense) slot = &DENSE[s];
            else { int fr; slot = hget(s, 0, &fr); }
            if ((*slot & CLOSED) || (*slot & 0xFFFF) != g) continue;
            *slot |= CLOSED;
            int hs = 0;
            if (dense) { u64 x = s; for (int i = 0; i < K; i++) { p[i] = (int)(x / stride[i]); x %= stride[i]; } }
            else for (int i = 0; i < K; i++) p[i] = (int)((s >> OFF[i]) & MASK[i]);
            for (int i = 0; i < K; i++) if (MZ[i].dist[p[i]] > hs) hs = MZ[i].dist[p[i]];
            if (hs == 0) return g;
            for (int d = 0; d < 4; d++) {
                u64 n = 0; int hn = 0, q[MAXR];
                for (int i = 0; i < K; i++) {
                    u32 e2 = MZ[i].step[p[i]][d];
                    q[i] = (int)(e2 & 0xFFFF);
                    int dd = (int)(e2 >> 16);
                    if (dd > hn) hn = dd;
                    if (dense) n += (u64)q[i] * stride[i]; else n |= (u64)q[i] << OFF[i];
                }
                if (n == s) continue;                       /* nobody moved */
                u32 g2 = g + 1;
                if (dense) {                                /* seen as cheaply before: skip (and skip the estimate) */
                    u32 *v = &DENSE[n];
                    if (((*v >> 16) & 0x7FFF) == DSTAMP && ((*v & CLOSED) || (*v & 0xFFFF) <= g2)) continue;
                    *v = st | g2;
                } else {
                    int fr; u32 *v = hget(n, g2, &fr);
                    if (!fr) { if ((*v & CLOSED) || (*v & 0xFFFF) <= g2) continue; *v = g2; }
                }
                hn = estimate(q, hn);
                int f2 = (int)g2 + hn;
                if (f2 >= MAXF) continue;
                qpush(f2, n, g2);
                if (f2 > fmax) fmax = f2;
            }
        }
    }
    return -1;
}

/* v10: search() with each queued state carrying its tiles (packed, OFF/MASK) beside its table index, so a pop
   needs no division; the goal test is f == g (the estimate is 0 only at the goal); the four successors' table
   slots are prefetched before any is tested. */
typedef struct { u64 s, t; u32 g; } qent2;
typedef struct { qent2 *a; u32 n, cap; } qvec2;
static qvec2 Q2[MAXF];
static inline void qpush2(int f, u64 s, u64 t, u32 g)
{
    qvec2 *v = &Q2[f];
    if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 256; v->a = realloc(v->a, v->cap * sizeof *v->a); }
    v->a[v->n].s = s; v->a[v->n].t = t; v->a[v->n].g = g; v->n++;
}
static long long search_fast(int pdb_mode, int dense_ok)
{
    make_pdbs(pdb_mode);
    make_scs(SCS_ON);
    make_s2();
    int tot = 0;
    for (int i = 0; i < K; i++) {
        int b = 1; while ((1 << b) < MZ[i].n) b++;
        BITS[i] = b; OFF[i] = tot; MASK[i] = (1ull << b) - 1; tot += b;
    }
    if (tot > 63) return -2;
    double prod = 1; for (int i = 0; i < K; i++) prod *= MZ[i].n;
    int dense = dense_ok && prod <= (double)(1 << 22);
    u64 stride[MAXR];
    if (dense) {
        u64 sz = 1;
        for (int i = K - 1; i >= 0; i--) { stride[i] = sz; sz *= (u64)MZ[i].n; }
        if (DENSE_CAP < sz) { free(DENSE); DENSE = calloc(sz, sizeof *DENSE); DENSE_CAP = sz; DSTAMP = 1; }
        if (++DSTAMP >= 0x7FFF) { memset(DENSE, 0, DENSE_CAP * sizeof *DENSE); DSTAMP = 1; }
    } else hash_reset(1 << 10);
    for (int f = 0; f < MAXF; f++) Q2[f].n = 0;
    int p[MAXR], h0 = 0;
    for (int i = 0; i < K; i++) { p[i] = 0; if (MZ[i].dist[0] > h0) h0 = MZ[i].dist[0]; }
    h0 = estimate(p, h0);
    if (h0 >= MAXF) return -1;
    const u32 st = DSTAMP << 16;
    if (dense) DENSE[0] = st | 0; else { int fr; hget(0, 0, &fr); }
    qpush2(h0, 0, 0, 0);
    int fmax = h0;
    for (int f = h0; f <= fmax && f < MAXF; f++) {
        while (Q2[f].n) {
            qent2 e = Q2[f].a[--Q2[f].n];
            u64 s = e.s, t = e.t; u32 g = e.g;
            u32 *slot;
            if (dense) slot = &DENSE[s];
            else { int fr; slot = hget(s, 0, &fr); }
            if ((*slot & CLOSED) || (*slot & 0xFFFF) != g) continue;
            *slot |= CLOSED;
            if ((u32)f == g) return g;                 /* estimate 0: every robot home */
            for (int i = 0; i < K; i++) p[i] = (int)((t >> OFF[i]) & MASK[i]);
            u64 ns[4], nt[4]; int hn[4];
            for (int d = 0; d < 4; d++) {
                u64 n = 0, tt = 0; int h = 0;
                for (int i = 0; i < K; i++) {
                    u32 e2 = MZ[i].step[p[i]][d];
                    u64 q = e2 & 0xFFFF;
                    int dd = (int)(e2 >> 16);
                    if (dd > h) h = dd;
                    tt |= q << OFF[i];
                    if (dense) n += q * stride[i];
                }
                ns[d] = dense ? n : tt; nt[d] = tt; hn[d] = h;
                if (dense) __builtin_prefetch(&DENSE[n]);
            }
            u32 g2 = g + 1;
            for (int d = 0; d < 4; d++) {
                u64 n = ns[d];
                if (nt[d] == t) continue;                  /* nobody moved */
                if (dense) {
                    u32 *v = &DENSE[n];
                    if (((*v >> 16) & 0x7FFF) == DSTAMP && ((*v & CLOSED) || (*v & 0xFFFF) <= g2)) continue;
                    *v = st | g2;
                } else {
                    int fr; u32 *v = hget(n, g2, &fr);
                    if (!fr) { if ((*v & CLOSED) || (*v & 0xFFFF) <= g2) continue; *v = g2; }
                }
                int q[MAXR];
                for (int i = 0; i < K; i++) q[i] = (int)((nt[d] >> OFF[i]) & MASK[i]);
                int f2 = (int)g2 + estimate(q, hn[d]);
                if (f2 >= MAXF) continue;
                qpush2(f2, n, nt[d], g2);
                if (f2 > fmax) fmax = f2;
            }
        }
    }
    return -1;
}

static int BUILD2, BUILD3, FASTQ;
static long long p2_fast(int pdb_mode, int dense_ok)
{
    if (!split_regions()) return -1;
    long long prod = 1;
    for (int k = 0; k < NREG; k++) {
        long long m = -2;
        HAVE_TREE3 = 0;
        if (REG[k].W <= 256 && REG[k].H <= 256 && (BUILD3 ? build3(&REG[k]) : BUILD2 ? build2(&REG[k]) : build(&REG[k])))
            m = FASTQ ? search_fast(pdb_mode, dense_ok) : search(pdb_mode, dense_ok);
        HAVE_TREE3 = 0;
        if (m == -2) {                                  /* shared mazes or too many bits: the reference */
            if (!rhkey) { rhkey = malloc(rhcap * sizeof *rhkey); rhval = malloc(rhcap * sizeof *rhval); }
            ref_load(&REG[k]); m = ref_region2();
        }
        if (m < 0) return -1;
        prod *= m;
    }
    return prod;
}

/* v2's part 1: one breadth-first wave from every shelter over a padded copy of the region; the robots read
   their distances off it. */
static long long p1_v2(void)
{
    if (!split_regions()) return -1;
    static char grid[258 * 258];
    static u16 dist[258 * 258];
    static int q[258 * 258];
    long long prod = 1;
    for (int k = 0; k < NREG; k++) {
        const region_t *R = &REG[k];
        if (R->W > 256 || R->H > 256) return p1_ref();
        int P = R->W + 2, N = (R->H + 2) * P, h = 0, t = 0;
        memset(grid, '#', (size_t)N);
        for (int r = 0; r < R->H; r++) memcpy(grid + (r + 1) * P + 1, R->row[r], (size_t)R->len[r]);
        for (int i = 0; i < N; i++) { dist[i] = NONE; if (grid[i] == 'S') { dist[i] = 0; q[t++] = i; } }
        const int off[4] = { -P, P, -1, 1 };
        while (h < t) {
            int x = q[h++];
            u16 nd = (u16)(dist[x] + 1);
            for (int d = 0; d < 4; d++) {
                int y = x + off[d];
                if (grid[y] != '#' && dist[y] == NONE) { dist[y] = nd; q[t++] = y; }
            }
        }
        long long sum = 0;
        for (int i = 0; i < N; i++) if (grid[i] == '@') { if (dist[i] == NONE) return -1; sum += dist[i]; }
        prod *= sum;
    }
    return prod;
}

static long long p1_v1(void) { return p1_fast(); }
static long long p2_v1(void) { return p2_fast(0, 0); }
static long long p2_v2(void) { return p2_fast(1, 0); }
static long long p2_v3(void) { return p2_fast(1, 1); }
static long long p2_v4(void) { return p2_fast(2, 1); }
static long long p2_v5(void) { SCS_ON = 1; long long r = p2_fast(1, 1); SCS_ON = 0; return r; }
static long long p2_v7(void) { SCS_ON = 1; PDB_LIMIT = 1 << 12; PDB_BITS = 1; long long r = p2_fast(1, 1); SCS_ON = 0; PDB_LIMIT = PDB_MAX; PDB_BITS = 0; return r; }
static long long p2_v8(void) { BUILD2 = 1; S2_ON = 1; PDB_LIMIT = 1 << 12; PDB_BITS = 1; PDB_TOP = 4; long long r = p2_fast(1, 1); BUILD2 = 0; S2_ON = 0; PDB_LIMIT = PDB_MAX; PDB_BITS = 0; PDB_TOP = MAXR; return r; }
static long long p2_v9(void) { S2_CARRY = 1; long long r = p2_v8(); S2_CARRY = 0; return r; }
static long long p2_v10(void) { FASTQ = 1; long long r = p2_v9(); FASTQ = 0; return r; }
static long long p2_v11(void) { BUILD3 = 1; long long r = p2_v10(); BUILD3 = 0; return r; }
static long long p2_v12(void) { S2_BITPAR = 1; long long r = p2_v11(); S2_BITPAR = 0; return r; }
static long long p2_v13(void) { S2_PFX = 1; long long r = p2_v12(); S2_PFX = 0; return r; }
static long long p2_v14(void) { S2_SWAR = 1; long long r = p2_v13(); S2_SWAR = 0; return r; }
static long long p2_v6(void) { SCS_ON = 1; PDB_LIMIT = 1 << 12; long long r = p2_fast(1, 1); SCS_ON = 0; PDB_LIMIT = PDB_MAX; return r; }

#ifndef DAY10_NO_MAIN
/* ---------------------------------------------------------------- tests and timing */

static char *load(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    char *b = calloc((size_t)n + 1088, 1);
    if (fread(b + 64, 1, (size_t)n, f) != (size_t)n) exit(2);
    fclose(f);
    *len = (size_t)n;
    return b + 64;
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

typedef long long (*fn)(void);
static struct { const char *name; fn p1, p2; } V[] = {
    { "ref", p1_ref, p2_ref }, { "v1", p1_v1, p2_v1 }, { "v2", p1_v1, p2_v2 }, { "v3", p1_v1, p2_v3 }, { "v4", p1_v1, p2_v4 }, { "v5", p1_v2, p2_v5 }, { "v6", p1_v2, p2_v6 }, { "v7", p1_v2, p2_v7 }, { "v8", p1_v2, p2_v8 }, { "v9", p1_v2, p2_v9 }, { "v10", p1_v2, p2_v10 }, { "v11", p1_v2, p2_v11 }, { "v12", p1_v2, p2_v12 }, { "v13", p1_v2, p2_v13 }, { "v14", p1_v2, p2_v14 },
};
#define NV (int)(sizeof V / sizeof V[0])

int main(int argc, char **argv)
{
    size_t n;
    const char *t = load(argc > 1 ? argv[1] : "10/input.txt", &n);
    int tests = argc > 2 ? atoi(argv[2]) : 0, calls = argc > 3 ? atoi(argv[3]) : 20;
    TEXT = t; TLEN = n;
    long long a1 = p1_ref(), a2 = p2_ref();
    printf("ref: %lld %lld\n", a1, a2);
    int bad = 0;
    for (int v = 1; v < NV; v++) {
        TEXT = t; TLEN = n;
        long long b1 = V[v].p1(), b2 = V[v].p2();
        if (b1 != a1 || b2 != a2) { printf("MISMATCH %s: %lld %lld\n", V[v].name, b1, b2); bad = 1; }
    }
    for (int k = 2; k < argc - 2 && 0; k++) {}
    /* extra input files: argv[4...] checked the same way */
    for (int k = 4; k < argc; k++) {
        size_t m; const char *u = load(argv[k], &m);
        TEXT = u; TLEN = m;
        long long r1 = p1_ref(), r2 = p2_ref();
        for (int v = 1; v < NV; v++) {
            TEXT = u; TLEN = m;
            long long b1 = V[v].p1(), b2 = V[v].p2();
            if (b1 != r1 || b2 != r2) { printf("MISMATCH %s on %s: %lld %lld, want %lld %lld\n", V[v].name, argv[k], b1, b2, r1, r2); bad = 1; }
        }
    }
    printf("%s on the input%s\n", bad ? "FAILED" : "all versions agree", argc > 4 ? " and the extra files" : "");
    (void)tests;
    if (calls <= 0) return bad;
    TEXT = t; TLEN = n;
    const char *only = getenv("D10_ONLY");             /* time one version: "part 1  <us>" lines (santa bench) */
#ifdef D10_ONLY_BUILD
    if (!only) only = D10_ONLY_BUILD;                  /* or fixed at build time: -DD10_ONLY_BUILD='"v8"' */
#endif
    for (int v = 0; v < NV; v++) {
        if (only && strcmp(only, V[v].name)) continue;
        double best1 = 1e9, best2 = 1e9;
        for (int rep = 0; rep < 7; rep++) {
            int c = v == 0 ? (calls + 9) / 10 : calls;
            double t0 = now(); for (int i = 0; i < c; i++) V[v].p1(); double t1 = now();
            for (int i = 0; i < c; i++) V[v].p2();
            double t2 = now();
            if ((t1 - t0) / c < best1) best1 = (t1 - t0) / c;
            if ((t2 - t1) / c < best2) best2 = (t2 - t1) / c;
        }
        if (only) printf("part 1 us  %.2f\npart 2 us  %.2f\n", best1 * 1e6, best2 * 1e6);
        else printf("%-4s part 1 %10.1f us   part 2 %10.1f us\n", V[v].name, best1 * 1e6, best2 * 1e6);
    }
    return bad;
}
#endif
