/* Day 12, fast versions. AI-assisted (Claude), human review required.

   The schematic lists rooms: a one-character name, an N x N recursive diagram (room names) and an N x N
   mundane diagram ('#' wall, '.' floor, one opening in the middle of each outer wall). The workshop is room
   T deployed recursively, expanded 8 more times, then mundanely: a level-9 block. Part 1: the fewest steps
   from its left column's floor to its right column's. (Part 2 asks nothing of the input.)

   Every version uses the block method of 12/day12.c: a level-k block is a box with four doors (left, right,
   top, bottom), and its 4 x 4 door-to-door distances come from its N x N children's by a shortest-path
   search over the children's doors (4 N^2 nodes: through a child from door x to door y costs the child's
   distance, a step to the touching door of the next child costs 1). That needs, in every recursive diagram,
   the off-middle edge children to have dead-end outward doors; every version checks it and returns -1 if not.

   Versions:
     ref   12/day12.c's method: fgets/sscanf-style parsing, and for every room at every level four searches
           (one per door) by Dijkstra with a linear scan for the nearest node, O(V^2) per search
     v1    a hand parser over the text in memory, and Dijkstra with a binary heap (lazy deletion: a node may
           be pushed again with a smaller distance, stale entries are skipped when popped)
     v2    v1 with three searches per room instead of four (distances are symmetric: the bottom door's row
           is the other rows' last column), each stopping as soon as its target doors are settled
     v3    v2 computing only what the workshop uses: the top level needs room T alone, and only its
           left-to-right distance (one search, one target); the level below only the rooms in T's diagram,
           and so on down
     v4    v3 with each child's distances as a short list of open ways (door, length): a closed door costs
           nothing, and a step into a child's door that leads nowhere else is not pushed at all (it could
           only be a dead end), unless that door is one of the block's own
     v5    v4 with a 4-ary heap (shallower: fewer levels per pop, the four children in one cache line)
     v6    v5 with the search's arrays sized by the room's own grid, cleared only as far as they were used,
           and keys and nodes kept side by side in the heap

   Build:  cc -O3 -march=native -o day12_fast day12_fast.c && ./day12_fast INPUT [calls] [more inputs...]
*/
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t u64;
typedef int64_t i64;

static const char *TEXT;
static size_t TLEN;

#define MAXN 32
#define MAXR 96
#define MAXV (MAXN * MAXN * 4)
#define INF UINT64_MAX
/* the setup steps stay separate functions: inlined into one, the M2's counted build (bench/profile.sh) has
   branches too far apart for tbz, and the listings and profiles read better by function */
#ifdef D12_INLINE
#define NOINLINE
#else
#define NOINLINE __attribute__((noinline))
#endif
#define LEVELS 9                                  /* the workshop: recursive, then 8 more expansions */
enum { L, R, T, B };
static const int OPP[4] = { R, L, B, T };

static int N, NR, START;
static char NAME[MAXR];
static unsigned char MUN[MAXR][MAXN][MAXN];       /* 1 = floor */
static unsigned char REC_I[MAXR][MAXN][MAXN];     /* recursive diagrams as room indices */
static u64 D[2][MAXR][4][4];                       /* [level parity][room][from][to] */

/* ------------------------------------------------------------------------------------------- parsing */

/* ref: line by line, the way 12/day12.c reads its file (sscanf on each line) */
static int parse_ref(void) {
    const char *p = TEXT, *end = TEXT + TLEN;
    int idx[256];
    memset(idx, -1, sizeof idx);
    char rec[MAXR][MAXN][MAXN + 1];
    NR = 0; N = 0;
    char line[256];
    int r = -1, part = 0, rows = 0;
    while (p < end) {
        const char *e = memchr(p, '\n', (size_t)(end - p));
        if (!e) e = end;
        size_t len = (size_t)(e - p);
        if (len > 250) return -1;
        memcpy(line, p, len); line[len] = 0;
        if (len && line[len - 1] == '\r') line[--len] = 0;
        p = e + 1;
        char nm;
        if (sscanf(line, "Room \"%c\":", &nm) == 1) {
            if (NR == MAXR || idx[(unsigned char)nm] >= 0) return -1;
            r = NR++; NAME[r] = nm; idx[(unsigned char)nm] = r; part = 0; rows = 0;
            continue;
        }
        if (r < 0) continue;
        if (len == 0) { if (rows) { part++; rows = 0; } continue; }
        if (part > 1) continue;
        if (!N) N = (int)len;
        if ((int)len != N || N > MAXN || rows >= N) return -1;
        for (int j = 0; j < N; j++) {
            if (part == 0) rec[r][rows][j] = line[j];
            else MUN[r][rows][j] = line[j] == '.';
        }
        rows++;
    }
    for (int k = 0; k < NR; k++)
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                int c = idx[(unsigned char)rec[k][i][j]];
                if (c < 0) return -1;
                REC_I[k][i][j] = (unsigned char)c;
            }
    START = idx['T'];
    return START < 0 || !(N & 1) ? -1 : 0;
}

/* v1 on: one pass over the text in memory. A room is  Room "X":\n\n  then N rows, a blank line, N rows. */
NOINLINE static int parse_fast(void) {
    const char *p = TEXT, *end = TEXT + TLEN;
    signed char idx[256];
    memset(idx, -1, sizeof idx);
    static unsigned char recc[MAXR][MAXN][MAXN];
    NR = 0; N = 0;
    while (p < end) {
        while (p < end && *p != 'R') p++;               /* the next "Room" */
        if (p + 8 > end) break;
        char nm = p[6];
        if (NR == MAXR || idx[(unsigned char)nm] >= 0) return -1;
        int r = NR++;
        NAME[r] = nm; idx[(unsigned char)nm] = (signed char)r;
        p += 9;                                          /* past  Room "X":  */
        for (int part = 0; part < 2; part++) {
            while (p < end && (*p == '\n' || *p == '\r')) p++;
            if (!N) { const char *q = p; while (q < end && *q != '\n' && *q != '\r') q++; N = (int)(q - p); if (N > MAXN) return -1; }
            for (int i = 0; i < N; i++) {
                if (p + N > end) return -1;
                if (part == 0) memcpy(recc[r][i], p, (size_t)N);
                else for (int j = 0; j < N; j++) MUN[r][i][j] = p[j] == '.';
                p += N;
                if (p < end && *p == '\r') p++;
                if (p < end && *p != '\n') return -1;
                p++;
            }
        }
    }
    for (int k = 0; k < NR; k++)
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                int c = idx[recc[k][i][j]];
                if (c < 0) return -1;
                REC_I[k][i][j] = (unsigned char)c;
            }
    START = idx['T'];
    return START < 0 || !(N & 1) ? -1 : 0;
}

/* ------------------------------------------------------------------------------------------- level 0 */

static void door_cell(int p, int *r, int *c) {
    int m = N / 2;
    *r = p == L || p == R ? m : p == T ? 0 : N - 1;
    *c = p == T || p == B ? m : p == L ? 0 : N - 1;
}

static void level0_room(int k, u64 d[4][4]) {
    static int dist[MAXN][MAXN], q[MAXN * MAXN];
    for (int p = 0; p < 4; p++) {
        int sr, sc;
        door_cell(p, &sr, &sc);
        for (int x = 0; x < 4; x++) d[p][x] = INF;
        if (!MUN[k][sr][sc]) continue;
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) dist[i][j] = -1;
        int h = 0, t = 0;
        dist[sr][sc] = 0; q[t++] = sr * MAXN + sc;
        while (h < t) {
            int r = q[h] / MAXN, c = q[h] % MAXN; h++;
            static const int dr[4] = { 1, -1, 0, 0 }, dc[4] = { 0, 0, 1, -1 };
            for (int z = 0; z < 4; z++) {
                int a = r + dr[z], b = c + dc[z];
                if (a < 0 || a >= N || b < 0 || b >= N || !MUN[k][a][b] || dist[a][b] >= 0) continue;
                dist[a][b] = dist[r][c] + 1; q[t++] = a * MAXN + b;
            }
        }
        for (int x = 0; x < 4; x++) {
            int tr, tc;
            door_cell(x, &tr, &tc);
            if (MUN[k][tr][tc] && dist[tr][tc] >= 0) d[p][x] = (u64)dist[tr][tc];
        }
    }
}

/* the condition: the off-middle edge children of room k have dead-end outward doors (at the level below) */
static int connected(const u64 d[4][4], int p) {
    for (int q = 0; q < 4; q++) if (q != p && d[p][q] != INF) return 1;
    return 0;
}
NOINLINE static int cond_ok(int from, int k) {
    int m = N / 2;
    for (int j = 0; j < N; j++) {
        if (j == m) continue;
        if (connected(D[from][REC_I[k][0][j]], T) || connected(D[from][REC_I[k][N - 1][j]], B) ||
            connected(D[from][REC_I[k][j][0]], L) || connected(D[from][REC_I[k][j][N - 1]], R)) return 0;
    }
    return 1;
}

/* the node of door p of the block: door p of its middle edge child */
static int block_node(int p) {
    int r, c;
    door_cell(p, &r, &c);
    return (r * N + c) * 4 + p;
}

/* ------------------------------------------------------------------------------------------- ref */

static void search_ref(int from, int k, int p, u64 out[4]) {
    static u64 dist[MAXV];
    static char done[MAXV];
    int nn = N * N * 4;
    for (int i = 0; i < nn; i++) { dist[i] = INF; done[i] = 0; }
    dist[block_node(p)] = 0;
    for (;;) {
        int u = -1;
        for (int i = 0; i < nn; i++) if (!done[i] && dist[i] != INF && (u < 0 || dist[i] < dist[u])) u = i;
        if (u < 0) break;
        done[u] = 1;
        int x = u & 3, cell = u >> 2, r = cell / N, c = cell % N, ty = REC_I[k][r][c];
        for (int y = 0; y < 4; y++) {
            u64 w = D[from][ty][x][y];
            if (y == x || w == INF) continue;
            int v = cell * 4 + y;
            if (dist[u] + w < dist[v]) dist[v] = dist[u] + w;
        }
        int a = r, b = c;
        if (x == L) b--; else if (x == R) b++; else if (x == T) a--; else a++;
        if (a >= 0 && a < N && b >= 0 && b < N) {
            int v = (a * N + b) * 4 + OPP[x];
            if (dist[u] + 1 < dist[v]) dist[v] = dist[u] + 1;
        }
    }
    for (int q = 0; q < 4; q++) out[q] = q == p ? 0 : dist[block_node(q)];
}

static i64 solve_ref(void) {
    if (parse_ref() < 0) return -1;
    for (int k = 0; k < NR; k++) level0_room(k, D[0][k]);
    int lv = 0;
    for (int level = 1; level <= LEVELS; level++) {
        for (int k = 0; k < NR; k++) {
            if (!cond_ok(lv, k)) return -1;
            for (int p = 0; p < 4; p++) search_ref(lv, k, p, D[lv ^ 1][k][p]);
        }
        lv ^= 1;
    }
    u64 a = D[lv][START][L][R];
    return a == INF ? -1 : (i64)a;
}

/* ------------------------------------------------------------------------------------------- binary heap */

static u64 HK[MAXV * 4 + 16];
static int HV[MAXV * 4 + 16], HN;

static void hpush(u64 k, int v) {
    int i = HN++;
    while (i > 0) {
        int pa = (i - 1) >> 1;
        if (HK[pa] <= k) break;
        HK[i] = HK[pa]; HV[i] = HV[pa]; i = pa;
    }
    HK[i] = k; HV[i] = v;
}
static void hpop(void) {
    u64 k = HK[--HN]; int v = HV[HN];
    int i = 0;
    for (;;) {
        int c = 2 * i + 1;
        if (c >= HN) break;
        if (c + 1 < HN && HK[c + 1] < HK[c]) c++;
        if (HK[c] >= k) break;
        HK[i] = HK[c]; HV[i] = HV[c]; i = c;
    }
    HK[i] = k; HV[i] = v;
}

/* one search from door p of room k's block; stops when the doors in `want` (a bit mask) are settled */
static u64 DIST[MAXV];
static unsigned char DONE[MAXV];

static void search_heap(int from, int k, int p, int want, u64 out[4]) {
    int nn = N * N * 4;
    for (int i = 0; i < nn; i++) { DIST[i] = INF; DONE[i] = 0; }
    int tnode[4];
    for (int q = 0; q < 4; q++) tnode[q] = block_node(q);
    HN = 0;
    int s = tnode[p];
    DIST[s] = 0; hpush(0, s);
    int left = __builtin_popcount(want);
    while (HN && left) {
        u64 du = HK[0]; int u = HV[0];
        hpop();
        if (DONE[u] || du > DIST[u]) continue;
        DONE[u] = 1;
        for (int q = 0; q < 4; q++) if ((want >> q & 1) && tnode[q] == u) left--;
        int x = u & 3, cell = u >> 2, r = cell / N, c = cell % N, ty = REC_I[k][r][c];
        for (int y = 0; y < 4; y++) {
            u64 w = D[from][ty][x][y];
            if (y == x || w == INF) continue;
            int v = cell * 4 + y;
            if (du + w < DIST[v]) { DIST[v] = du + w; hpush(DIST[v], v); }
        }
        int a = r, b = c;
        if (x == L) b--; else if (x == R) b++; else if (x == T) a--; else a++;
        if (a >= 0 && a < N && b >= 0 && b < N) {
            int v = (a * N + b) * 4 + OPP[x];
            if (du + 1 < DIST[v]) { DIST[v] = du + 1; hpush(du + 1, v); }
        }
    }
    for (int q = 0; q < 4; q++) out[q] = q == p ? 0 : DIST[tnode[q]];
}

static i64 solve_v1(void) {
    if (parse_fast() < 0) return -1;
    for (int k = 0; k < NR; k++) level0_room(k, D[0][k]);
    int lv = 0;
    for (int level = 1; level <= LEVELS; level++) {
        for (int k = 0; k < NR; k++) {
            if (!cond_ok(lv, k)) return -1;
            for (int p = 0; p < 4; p++) search_heap(lv, k, p, 15 & ~(1 << p), D[lv ^ 1][k][p]);
        }
        lv ^= 1;
    }
    u64 a = D[lv][START][L][R];
    return a == INF ? -1 : (i64)a;
}

/* three searches, symmetric fill */
typedef void (*searchf)(int from, int k, int p, int want, u64 out[4]);
static void room3(searchf sf, int from, int k, u64 d[4][4]) {
    sf(from, k, L, (1 << R) | (1 << T) | (1 << B), d[L]);
    sf(from, k, R, (1 << T) | (1 << B), d[R]);
    sf(from, k, T, 1 << B, d[T]);
    d[R][L] = d[L][R];
    d[T][L] = d[L][T]; d[T][R] = d[R][T];
    d[B][L] = d[L][B]; d[B][R] = d[R][B]; d[B][T] = d[T][B]; d[B][B] = 0;
}

static i64 solve_v2(void) {
    if (parse_fast() < 0) return -1;
    for (int k = 0; k < NR; k++) level0_room(k, D[0][k]);
    int lv = 0;
    for (int level = 1; level <= LEVELS; level++) {
        for (int k = 0; k < NR; k++) {
            if (!cond_ok(lv, k)) return -1;
            room3(search_heap, lv, k, D[lv ^ 1][k]);
        }
        lv ^= 1;
    }
    u64 a = D[lv][START][L][R];
    return a == INF ? -1 : (i64)a;
}

/* the rooms each level needs, top down: NEED[LEVELS] = {T}, NEED[l-1] = every room in NEED[l]'s diagrams */
static unsigned char NEED[LEVELS + 1][MAXR];
static int NEEDL[LEVELS + 1][MAXR], NNEED[LEVELS + 1];
static void needs(void) {
    memset(NEED, 0, sizeof NEED);
    NEED[LEVELS][START] = 1;
    for (int l = LEVELS; l >= 0; l--) {
        NNEED[l] = 0;
        for (int k = 0; k < NR; k++) if (NEED[l][k]) {
            NEEDL[l][NNEED[l]++] = k;
            if (l > 0)
                for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) NEED[l - 1][REC_I[k][i][j]] = 1;
        }
    }
}

static i64 solve_needed(searchf sf) {
    needs();
    for (int z = 0; z < NNEED[0]; z++) level0_room(NEEDL[0][z], D[0][NEEDL[0][z]]);
    int lv = 0;
    for (int level = 1; level < LEVELS; level++) {
        for (int z = 0; z < NNEED[level]; z++) {
            int k = NEEDL[level][z];
            if (!cond_ok(lv, k)) return -1;
            room3(sf, lv, k, D[lv ^ 1][k]);
        }
        lv ^= 1;
    }
    if (!cond_ok(lv, START)) return -1;
    u64 out[4];
    sf(lv, START, L, 1 << R, out);                  /* the top: left to right only */
    return out[R] == INF ? -1 : (i64)out[R];
}

static i64 solve_v3(void) { if (parse_fast() < 0) return -1; return solve_needed(search_heap); }

/* ------------------------------------------------------------------------------------------- v4: open ways */

/* per room at the level below: for each door x, its open ways (y, w) */
typedef struct { unsigned char n, y[3]; u64 w[3]; } Ways;
static Ways WAYS[MAXR][4];
static unsigned char ALIVE[MAXR];                  /* bit x: door x leads to some other door */
NOINLINE static void make_ways(int from) {
    for (int k = 0; k < NR; k++) {
        ALIVE[k] = 0;
        for (int x = 0; x < 4; x++) {
            Ways *wy = &WAYS[k][x]; wy->n = 0;
            for (int y = 0; y < 4; y++)
                if (y != x && D[from][k][x][y] != INF) { wy->y[wy->n] = (unsigned char)y; wy->w[wy->n++] = D[from][k][x][y]; }
            if (wy->n) ALIVE[k] |= (unsigned char)(1 << x);
        }
    }
}

static void search_ways(int from, int k, int p, int want, u64 out[4]) {
    (void)from;
    int nn = N * N * 4;
    for (int i = 0; i < nn; i++) { DIST[i] = INF; DONE[i] = 0; }
    int tnode[4], tmask = 0;
    for (int q = 0; q < 4; q++) tnode[q] = block_node(q);
    HN = 0;
    int s = tnode[p];
    DIST[s] = 0; hpush(0, s);
    int left = __builtin_popcount(want);
    while (HN && left) {
        u64 du = HK[0]; int u = HV[0];
        hpop();
        if (DONE[u]) continue;
        DONE[u] = 1;
        for (int q = 0; q < 4; q++) if ((want >> q & 1) && tnode[q] == u) left--;
        int x = u & 3, cell = u >> 2, r = cell / N, c = cell % N, ty = REC_I[k][r][c];
        const Ways *wy = &WAYS[ty][x];
        for (int z = 0; z < wy->n; z++) {
            int v = cell * 4 + wy->y[z];
            u64 nd = du + wy->w[z];
            if (nd < DIST[v]) { DIST[v] = nd; hpush(nd, v); }
        }
        int a = r, b = c, y = OPP[x];
        if (x == L) b--; else if (x == R) b++; else if (x == T) a--; else a++;
        if (a >= 0 && a < N && b >= 0 && b < N) {
            int v = (a * N + b) * 4 + y;
            int cv = a * N + b;
            if ((ALIVE[REC_I[k][a][b]] >> y & 1) || v == tnode[L] || v == tnode[R] || v == tnode[T] || v == tnode[B])
                if (du + 1 < DIST[v]) { DIST[v] = du + 1; hpush(du + 1, v); }
            (void)cv;
        }
    }
    (void)tmask;
    for (int q = 0; q < 4; q++) out[q] = q == p ? 0 : DIST[tnode[q]];
}

static i64 solve_ways(searchf sf) {
    needs();
    for (int z = 0; z < NNEED[0]; z++) level0_room(NEEDL[0][z], D[0][NEEDL[0][z]]);
    int lv = 0;
    for (int level = 1; level < LEVELS; level++) {
        make_ways(lv);
        for (int z = 0; z < NNEED[level]; z++) {
            int k = NEEDL[level][z];
            if (!cond_ok(lv, k)) return -1;
            room3(sf, lv, k, D[lv ^ 1][k]);
        }
        lv ^= 1;
    }
    if (!cond_ok(lv, START)) return -1;
    make_ways(lv);
    u64 out[4];
    sf(lv, START, L, 1 << R, out);
    return out[R] == INF ? -1 : (i64)out[R];
}

static i64 solve_v4(void) { if (parse_fast() < 0) return -1; return solve_ways(search_ways); }

/* ------------------------------------------------------------------------------------------- v5: 4-ary heap */

typedef struct { u64 k; int v; int pad; } HE;
static HE H4[MAXV * 4 + 16];
static int H4N;

static inline void h4push(u64 k, int v) {
    int i = H4N++;
    while (i > 0) {
        int pa = (i - 1) >> 2;
        if (H4[pa].k <= k) break;
        H4[i] = H4[pa]; i = pa;
    }
    H4[i].k = k; H4[i].v = v;
}
static inline void h4pop(void) {
    HE last = H4[--H4N];
    int i = 0;
    for (;;) {
        int c = 4 * i + 1;
        if (c >= H4N) break;
        int m = c;
        u64 mk = H4[c].k;
        int e = c + 4 < H4N ? c + 4 : H4N;
        for (int j = c + 1; j < e; j++) if (H4[j].k < mk) { mk = H4[j].k; m = j; }
        if (mk >= last.k) break;
        H4[i] = H4[m]; i = m;
    }
    H4[i] = last;
}

static void search_v5(int from, int k, int p, int want, u64 out[4]) {
    (void)from;
    int nn = N * N * 4;
    for (int i = 0; i < nn; i++) { DIST[i] = INF; DONE[i] = 0; }
    int tnode[4];
    for (int q = 0; q < 4; q++) tnode[q] = block_node(q);
    H4N = 0;
    int s = tnode[p];
    DIST[s] = 0; h4push(0, s);
    int left = __builtin_popcount(want);
    while (H4N && left) {
        u64 du = H4[0].k; int u = H4[0].v;
        h4pop();
        if (DONE[u]) continue;
        DONE[u] = 1;
        for (int q = 0; q < 4; q++) if ((want >> q & 1) && tnode[q] == u) left--;
        int x = u & 3, cell = u >> 2, r = cell / N, c = cell % N, ty = REC_I[k][r][c];
        const Ways *wy = &WAYS[ty][x];
        for (int z = 0; z < wy->n; z++) {
            int v = cell * 4 + wy->y[z];
            u64 nd = du + wy->w[z];
            if (nd < DIST[v]) { DIST[v] = nd; h4push(nd, v); }
        }
        int a = r, b = c, y = OPP[x];
        if (x == L) b--; else if (x == R) b++; else if (x == T) a--; else a++;
        if (a >= 0 && a < N && b >= 0 && b < N) {
            int v = (a * N + b) * 4 + y;
            if ((ALIVE[REC_I[k][a][b]] >> y & 1) || v == tnode[L] || v == tnode[R] || v == tnode[T] || v == tnode[B])
                if (du + 1 < DIST[v]) { DIST[v] = du + 1; h4push(du + 1, v); }
        }
    }
    for (int q = 0; q < 4; q++) out[q] = q == p ? 0 : DIST[tnode[q]];
}

static i64 solve_v5(void) { if (parse_fast() < 0) return -1; return solve_ways(search_v5); }

/* ------------------------------------------------------------------------------------------- v6 */

/* neighbours precomputed per cell: the cell index across each side, or -1 */
static int NB[MAXN * MAXN][4];
static int NB_N = -1;
static void make_nb(void) {          /* every call: it depends on the input's N */
    for (int r = 0; r < N; r++)
        for (int c = 0; c < N; c++) {
            int cell = r * N + c;
            NB[cell][L] = c > 0 ? cell - 1 : -1;
            NB[cell][R] = c < N - 1 ? cell + 1 : -1;
            NB[cell][T] = r > 0 ? cell - N : -1;
            NB[cell][B] = r < N - 1 ? cell + N : -1;
        }
    NB_N = N;
}

static void search_v6(int from, int k, int p, int want, u64 out[4]) {
    (void)from;
    int nn = N * N * 4;
    memset(DIST, 0xff, (size_t)nn * sizeof DIST[0]);
    int tnode[4];
    for (int q = 0; q < 4; q++) tnode[q] = block_node(q);
    const unsigned char *rec = &REC_I[k][0][0];
    H4N = 0;
    int s = tnode[p];
    DIST[s] = 0; h4push(0, s);
    int left = __builtin_popcount(want);
    unsigned wantnodes = 0;
    (void)wantnodes;
    while (H4N) {
        u64 du = H4[0].k; int u = H4[0].v;
        h4pop();
        if (du > DIST[u]) continue;                  /* stale: settled already with less */
        if (u == tnode[L] || u == tnode[R] || u == tnode[T] || u == tnode[B]) {
            for (int q = 0; q < 4; q++) if ((want >> q & 1) && tnode[q] == u) { want &= ~(1 << q); left--; }
            if (!left) break;
        }
        int x = u & 3, cell = u >> 2;
        int ty = rec[(cell / N) * MAXN + cell % N];
        const Ways *wy = &WAYS[ty][x];
        for (int z = 0; z < wy->n; z++) {
            int v = cell * 4 + wy->y[z];
            u64 nd = du + wy->w[z];
            if (nd < DIST[v]) { DIST[v] = nd; h4push(nd, v); }
        }
        int nc = NB[cell][x];
        if (nc >= 0) {
            int y = OPP[x], v = nc * 4 + y;
            if ((ALIVE[rec[(nc / N) * MAXN + nc % N]] >> y & 1) || v == tnode[L] || v == tnode[R] || v == tnode[T] || v == tnode[B])
                if (du + 1 < DIST[v]) { DIST[v] = du + 1; h4push(du + 1, v); }
        }
    }
    for (int q = 0; q < 4; q++) out[q] = q == p ? 0 : DIST[tnode[q]];
}

static i64 solve_v6(void) { if (parse_fast() < 0) return -1; make_nb(); return solve_ways(search_v6); }


/* ------------------------------------------------------------------------------------------- v7: contracted graphs */

/* For each room, its block's graph with the dead doors left out and every chain of doors that has only two
   ways (in one, out the other) folded into one edge. An edge's length is a constant (its steps) plus a sum
   of child distances at the level below; the shape depends only on which child distances are finite, which
   on the puzzle's inputs is the same at every level, so the graphs are built once and only their lengths
   are summed again per level (rebuilt if the pattern ever changes). */
#define MAXE (MAXV * 2)
typedef struct { int a, b; int left, right; int term; int cnst; int alive; } CE;   /* rope: leaf if term >= 0 */
static CE CEP[MAXE * 4];
static int CEN;

typedef struct {
    int nn, ne;                 /* nodes, edges (undirected) */
    int door[4];                /* the block's doors as node ids */
    int off[MAXV + 1];          /* CSR over 2 ne half-edges */
    int *adj, *slot;            /* neighbour, edge id */
    int toff[MAXV + 1];         /* per edge: its terms */
    int cst[MAXV];
} CG;
static CG *CGS[MAXR];
static int CG_ADJ[MAXR][MAXV * 2], CG_SLOT[MAXR][MAXV * 2];
static int TERMS[MAXR][MAXV * 4];        /* indices into a level's D: child * 16 + x * 4 + y */
static int SIG[MAXR], SIG_BUILT[MAXR];
static CG CG_STORE[MAXR];

static int sig_of(int lv, int k) {
    int s = 0;
    for (int x = 0; x < 4; x++) for (int y = 0; y < 4; y++) if (x != y && D[lv][k][x][y] != INF) s |= 1 << (x * 4 + y);
    return s;
}

static int flatten(int e, int *out, int n, int *cst) {
    static int st[MAXE * 4];
    int sp = 0;
    st[sp++] = e;
    while (sp) {
        CE *c = &CEP[st[--sp]];
        if (c->term >= 0) out[n++] = c->term;
        else if (c->term == -2) *cst += c->cnst;
        else { st[sp++] = c->right; st[sp++] = c->left; }
    }
    return n;
}

static void build_cg(int k) {
    CG *g = &CG_STORE[k];
    CGS[k] = g;
    static int id[MAXV];
    int nn0 = N * N * 4;
    for (int i = 0; i < nn0; i++) id[i] = -1;
    static int orig[MAXV];
    int nn = 0;
    int dn[4];
    for (int q = 0; q < 4; q++) dn[q] = block_node(q);
    for (int cell = 0; cell < N * N; cell++) {
        int ty = REC_I[k][cell / N][cell % N];
        for (int x = 0; x < 4; x++) {
            int u = cell * 4 + x;
            if ((ALIVE[ty] >> x & 1) || u == dn[0] || u == dn[1] || u == dn[2] || u == dn[3]) { id[u] = nn; orig[nn++] = u; }
        }
    }
    /* edges, as ropes; per node a list of incident edges (at most 4 ways, plus merges replace in place) */
    CEN = 0;
    static int inc[MAXV][4], deg[MAXV];
    for (int i = 0; i < nn; i++) deg[i] = 0;
    for (int i = 0; i < nn; i++) {
        int u = orig[i], cell = u >> 2, x = u & 3, ty = REC_I[k][cell / N][cell % N];
        const Ways *wy = &WAYS[ty][x];
        for (int z = 0; z < wy->n; z++) {
            int y = wy->y[z];
            if (y < x) continue;
            int j = id[cell * 4 + y];
            CE *c = &CEP[CEN]; c->a = i; c->b = j; c->term = ty * 16 + x * 4 + y; c->alive = 1;
            inc[i][deg[i]++] = CEN; inc[j][deg[j]++] = CEN; CEN++;
        }
        if (x == R || x == B) {
            int nc = x == R ? ((cell % N) < N - 1 ? cell + 1 : -1) : (cell / N < N - 1 ? cell + N : -1);
            if (nc >= 0 && id[nc * 4 + OPP[x]] >= 0) {
                int j = id[nc * 4 + OPP[x]];
                CE *c = &CEP[CEN]; c->a = i; c->b = j; c->term = -2; c->cnst = 1; c->alive = 1;
                inc[i][deg[i]++] = CEN; inc[j][deg[j]++] = CEN; CEN++;
            }
        }
    }
    /* contract: nodes of degree <= 2 that are not block doors */
    static int isdoor[MAXV], q[MAXV * 8], gone[MAXV];
    for (int i = 0; i < nn; i++) { isdoor[i] = 0; gone[i] = 0; }
    for (int p = 0; p < 4; p++) isdoor[id[dn[p]]] = 1;
    int qh = 0, qt = 0;
    for (int i = 0; i < nn; i++) if (!isdoor[i] && deg[i] <= 2) q[qt++] = i;
    while (qh < qt) {
        int u = q[qh++];
        if (gone[u] || isdoor[u] || deg[u] > 2) continue;
        if (deg[u] == 0) { gone[u] = 1; continue; }
        if (deg[u] == 1) {
            int e = inc[u][0], v = CEP[e].a == u ? CEP[e].b : CEP[e].a;
            CEP[e].alive = 0; gone[u] = 1; deg[u] = 0;
            for (int z = 0; z < deg[v]; z++) if (inc[v][z] == e) { inc[v][z] = inc[v][--deg[v]]; break; }
            if (!isdoor[v] && deg[v] <= 2) q[qt++] = v;
            continue;
        }
        int e1 = inc[u][0], e2 = inc[u][1];
        int a = CEP[e1].a == u ? CEP[e1].b : CEP[e1].a, b = CEP[e2].a == u ? CEP[e2].b : CEP[e2].a;
        CEP[e1].alive = CEP[e2].alive = 0; gone[u] = 1; deg[u] = 0;
        if (a == u || b == u) {                       /* a loop on u: impossible for these graphs; drop */
            continue;
        }
        if (a == b) {                                 /* a loop at a: it never shortens anything */
            for (int t = 0; t < 2; t++) { int e = t ? e2 : e1; for (int z = 0; z < deg[a]; z++) if (inc[a][z] == e) { inc[a][z] = inc[a][--deg[a]]; break; } }
            if (!isdoor[a] && deg[a] <= 2) q[qt++] = a;
            continue;
        }
        CE *c = &CEP[CEN]; c->a = a; c->b = b; c->term = -1; c->left = e1; c->right = e2; c->alive = 1;
        for (int z = 0; z < deg[a]; z++) if (inc[a][z] == e1) inc[a][z] = CEN;
        for (int z = 0; z < deg[b]; z++) if (inc[b][z] == e2) inc[b][z] = CEN;
        CEN++;
    }
    /* renumber the survivors, edges into CSR */
    static int nid[MAXV];
    int m = 0;
    for (int i = 0; i < nn; i++) nid[i] = gone[i] ? -1 : m++;
    g->nn = m;
    for (int p = 0; p < 4; p++) g->door[p] = nid[id[dn[p]]];
    g->adj = CG_ADJ[k]; g->slot = CG_SLOT[k];
    for (int i = 0; i <= m; i++) g->off[i] = 0;
    int ne = 0;
    static int ea[MAXE], eb[MAXE];
    for (int e = 0; e < CEN; e++) if (CEP[e].alive) {
        int a = nid[CEP[e].a], b = nid[CEP[e].b];
        g->cst[ne] = 0;
        g->toff[ne + 1] = flatten(e, TERMS[k], g->toff[ne] = (ne ? g->toff[ne] : 0), &g->cst[ne]);
        ea[ne] = a; eb[ne] = b; g->off[a + 1]++; g->off[b + 1]++; ne++;
    }
    g->toff[0] = 0;
    g->ne = ne;
    for (int i = 0; i < m; i++) g->off[i + 1] += g->off[i];
    static int fill[MAXV];
    for (int i = 0; i < m; i++) fill[i] = g->off[i];
    for (int e = 0; e < ne; e++) {
        g->adj[fill[ea[e]]] = eb[e]; g->slot[fill[ea[e]]++] = e;
        g->adj[fill[eb[e]]] = ea[e]; g->slot[fill[eb[e]]++] = e;
    }
}

NOINLINE static void build_cg11(int k) {
    static unsigned char cty[MAXN * MAXN];
    for (int r = 0, cell = 0; r < N; r++) for (int c = 0; c < N; c++, cell++) cty[cell] = REC_I[k][r][c];
    CG *g = &CG_STORE[k];
    CGS[k] = g;
    static int id[MAXV];
    int nn0 = N * N * 4;
    (void)nn0;
    static int orig[MAXV];
    int nn = 0;
    int dn[4];
    for (int q = 0; q < 4; q++) dn[q] = block_node(q);
    for (int cell = 0; cell < N * N; cell++) {
        int ty = cty[cell];
        for (int x = 0; x < 4; x++) {
            int u = cell * 4 + x;
            if ((ALIVE[ty] >> x & 1) || u == dn[0] || u == dn[1] || u == dn[2] || u == dn[3]) { id[u] = nn; orig[nn++] = u; } else id[u] = -1;
        }
    }
    /* edges, as ropes; per node a list of incident edges (at most 4 ways, plus merges replace in place) */
    CEN = 0;
    static int inc[MAXV][4], deg[MAXV];
    for (int i = 0; i < nn; i++) deg[i] = 0;
    for (int i = 0; i < nn; i++) {
        int u = orig[i], cell = u >> 2, x = u & 3, ty = cty[cell];
        const Ways *wy = &WAYS[ty][x];
        for (int z = 0; z < wy->n; z++) {
            int y = wy->y[z];
            if (y < x) continue;
            int j = id[cell * 4 + y];
            CE *c = &CEP[CEN]; c->a = i; c->b = j; c->term = ty * 16 + x * 4 + y; c->alive = 1;
            inc[i][deg[i]++] = CEN; inc[j][deg[j]++] = CEN; CEN++;
        }
        if (x == R || x == B) {
            int nc = NB[cell][x];
            if (nc >= 0 && id[nc * 4 + OPP[x]] >= 0) {
                int j = id[nc * 4 + OPP[x]];
                CE *c = &CEP[CEN]; c->a = i; c->b = j; c->term = -2; c->cnst = 1; c->alive = 1;
                inc[i][deg[i]++] = CEN; inc[j][deg[j]++] = CEN; CEN++;
            }
        }
    }
    /* contract: nodes of degree <= 2 that are not block doors */
    static int isdoor[MAXV], q[MAXV * 8], gone[MAXV];
    for (int i = 0; i < nn; i++) { isdoor[i] = 0; gone[i] = 0; }
    for (int p = 0; p < 4; p++) isdoor[id[dn[p]]] = 1;
    int qh = 0, qt = 0;
    for (int i = 0; i < nn; i++) if (!isdoor[i] && deg[i] <= 2) q[qt++] = i;
    while (qh < qt) {
        int u = q[qh++];
        if (gone[u] || isdoor[u] || deg[u] > 2) continue;
        if (deg[u] == 0) { gone[u] = 1; continue; }
        if (deg[u] == 1) {
            int e = inc[u][0], v = CEP[e].a == u ? CEP[e].b : CEP[e].a;
            CEP[e].alive = 0; gone[u] = 1; deg[u] = 0;
            for (int z = 0; z < deg[v]; z++) if (inc[v][z] == e) { inc[v][z] = inc[v][--deg[v]]; break; }
            if (!isdoor[v] && deg[v] <= 2) q[qt++] = v;
            continue;
        }
        int e1 = inc[u][0], e2 = inc[u][1];
        int a = CEP[e1].a == u ? CEP[e1].b : CEP[e1].a, b = CEP[e2].a == u ? CEP[e2].b : CEP[e2].a;
        CEP[e1].alive = CEP[e2].alive = 0; gone[u] = 1; deg[u] = 0;
        if (a == u || b == u) {                       /* a loop on u: impossible for these graphs; drop */
            continue;
        }
        if (a == b) {                                 /* a loop at a: it never shortens anything */
            for (int t = 0; t < 2; t++) { int e = t ? e2 : e1; for (int z = 0; z < deg[a]; z++) if (inc[a][z] == e) { inc[a][z] = inc[a][--deg[a]]; break; } }
            if (!isdoor[a] && deg[a] <= 2) q[qt++] = a;
            continue;
        }
        CE *c = &CEP[CEN]; c->a = a; c->b = b; c->term = -1; c->left = e1; c->right = e2; c->alive = 1;
        for (int z = 0; z < deg[a]; z++) if (inc[a][z] == e1) inc[a][z] = CEN;
        for (int z = 0; z < deg[b]; z++) if (inc[b][z] == e2) inc[b][z] = CEN;
        CEN++;
    }
    /* renumber the survivors, edges into CSR */
    static int nid[MAXV];
    int m = 0;
    for (int i = 0; i < nn; i++) nid[i] = gone[i] ? -1 : m++;
    g->nn = m;
    for (int p = 0; p < 4; p++) g->door[p] = nid[id[dn[p]]];
    g->adj = CG_ADJ[k]; g->slot = CG_SLOT[k];
    for (int i = 0; i <= m; i++) g->off[i] = 0;
    int ne = 0;
    static int ea[MAXE], eb[MAXE];
    for (int e = 0; e < CEN; e++) if (CEP[e].alive) {
        int a = nid[CEP[e].a], b = nid[CEP[e].b];
        g->cst[ne] = 0;
        g->toff[ne + 1] = flatten(e, TERMS[k], g->toff[ne] = (ne ? g->toff[ne] : 0), &g->cst[ne]);
        ea[ne] = a; eb[ne] = b; g->off[a + 1]++; g->off[b + 1]++; ne++;
    }
    g->toff[0] = 0;
    g->ne = ne;
    for (int i = 0; i < m; i++) g->off[i + 1] += g->off[i];
    static int fill[MAXV];
    for (int i = 0; i < m; i++) fill[i] = g->off[i];
    for (int e = 0; e < ne; e++) {
        g->adj[fill[ea[e]]] = eb[e]; g->slot[fill[ea[e]]++] = e;
        g->adj[fill[eb[e]]] = ea[e]; g->slot[fill[eb[e]]++] = e;
    }
}


static u64 EW[MAXV];
static u64 CDIST[MAXV];

static void cg_weights(int lv, int k) {
    const CG *g = CGS[k];
    const u64 *d = &D[lv][0][0][0];
    const int *tm = TERMS[k];
    for (int e = 0; e < g->ne; e++) {
        u64 w = (u64)g->cst[e];
        for (int t = g->toff[e]; t < g->toff[e + 1]; t++) w += d[tm[t]];
        EW[e] = w;
    }
}

static void cg_search(int k, int p, int want, u64 out[4]) {
    const CG *g = CGS[k];
    for (int i = 0; i < g->nn; i++) CDIST[i] = INF;
    H4N = 0;
    int s = g->door[p];
    CDIST[s] = 0; h4push(0, s);
    int left = __builtin_popcount(want);
    while (H4N) {
        u64 du = H4[0].k; int u = H4[0].v;
        h4pop();
        if (du > CDIST[u]) continue;
        for (int q = 0; q < 4; q++) if ((want >> q & 1) && g->door[q] == u) { want &= ~(1 << q); left--; }
        if (!left) break;
        for (int h = g->off[u]; h < g->off[u + 1]; h++) {
            int v = g->adj[h];
            u64 nd = du + EW[g->slot[h]];
            if (nd < CDIST[v]) { CDIST[v] = nd; h4push(nd, v); }
        }
    }
    for (int q = 0; q < 4; q++) out[q] = q == p ? 0 : CDIST[g->door[q]];
}

static void cg_room3(int lv, int k, u64 d[4][4]) {
    cg_weights(lv, k);
    cg_search(k, L, (1 << R) | (1 << T) | (1 << B), d[L]);
    cg_search(k, R, (1 << T) | (1 << B), d[R]);
    cg_search(k, T, 1 << B, d[T]);
    d[R][L] = d[L][R];
    d[T][L] = d[L][T]; d[T][R] = d[R][T];
    d[B][L] = d[L][B]; d[B][R] = d[R][B]; d[B][T] = d[T][B]; d[B][B] = 0;
}

static i64 solve_v7(void) {
    if (parse_fast() < 0) return -1;
    needs();
    static unsigned char use[MAXR];
    memset(use, 0, sizeof use);
    for (int l = 1; l <= LEVELS; l++) for (int z = 0; z < NNEED[l]; z++) use[NEEDL[l][z]] = 1;
    for (int z = 0; z < NNEED[0]; z++) level0_room(NEEDL[0][z], D[0][NEEDL[0][z]]);
    int lv = 0, built = 0;
    for (int level = 1; level <= LEVELS; level++) {
        int same = built;
        for (int z = 0; z < NNEED[level - 1]; z++) {
            int k = NEEDL[level - 1][z], sg = sig_of(lv, k);
            if (SIG_BUILT[k] != sg) same = 0;
            SIG[k] = sg;
        }
        if (!same) {                                  /* (re)build every graph the remaining levels use */
            make_ways(lv);
            for (int z = 0; z < NNEED[level - 1]; z++) SIG_BUILT[NEEDL[level - 1][z]] = SIG[NEEDL[level - 1][z]];
            for (int k = 0; k < NR; k++) if (use[k]) build_cg(k);
            built = 1;
        }
        if (level < LEVELS) {
            for (int z = 0; z < NNEED[level]; z++) {
                int k = NEEDL[level][z];
                if (!cond_ok(lv, k)) return -1;
                cg_room3(lv, k, D[lv ^ 1][k]);
            }
            lv ^= 1;
        } else {
            if (!cond_ok(lv, START)) return -1;
            cg_weights(lv, START);
            u64 out[4];
            cg_search(START, L, 1 << R, out);
            return out[R] == INF ? -1 : (i64)out[R];
        }
    }
    return -1;
}


/* ------------------------------------------------------------------------------------------- v8: elimination programs */

/* Each contracted graph is compiled, once, into a straight-line program over lengths: eliminate the inner
   nodes one at a time (fewest neighbours first), and for each pair of a node's neighbours a, b record
   w(a,b) = min(w(a,b), w(a,u) + w(u,b)) (a new slot if a and b were not joined). What is left joins the four
   doors; a 4 x 4 Floyd-Warshall finishes it. Per level a room is then its edge sums, the program, and the
   4 x 4 closure: no heap, no search, no branches but the mins. */
typedef struct { int dst, x, y, set; } Op;          /* W[dst] = (set ? W[x] + W[y] : min(W[dst], W[x] + W[y])) */
#define MAXOPS (1 << 21)
static Op OPS[MAXOPS];
static int NOPS;
typedef struct { int op0, op1, nslot, dslot[4][4]; } Prog;
static Prog PROG[MAXR];
static u64 WS[MAXV * 64];

#define MAXDG 64
static int ENB[MAXV][MAXDG], ESL[MAXV][MAXDG], EDG[MAXV];

static int find_slot(int a, int b) {
    for (int z = 0; z < EDG[a]; z++) if (ENB[a][z] == b) return ESL[a][z];
    return -1;
}
static int add_nb(int a, int b, int sl) {
    if (EDG[a] == MAXDG || EDG[b] == MAXDG) return -1;
    ENB[a][EDG[a]] = b; ESL[a][EDG[a]++] = sl;
    ENB[b][EDG[b]] = a; ESL[b][EDG[b]++] = sl;
    return 0;
}
static void del_nb(int a, int b) {
    for (int z = 0; z < EDG[a]; z++) if (ENB[a][z] == b) { ENB[a][z] = ENB[a][EDG[a] - 1]; ESL[a][z] = ESL[a][--EDG[a]]; return; }
}

static int build_prog(int k) {
    const CG *g = CGS[k];
    Prog *pr = &PROG[k];
    int n = g->nn;
    for (int i = 0; i < n; i++) EDG[i] = 0;
    int ns = g->ne;                                  /* slots 0..ne-1: the edges' lengths */
    pr->op0 = NOPS;
    for (int u = 0; u < n; u++)
        for (int h = g->off[u]; h < g->off[u + 1]; h++) {
            int v = g->adj[h], e = g->slot[h];
            if (v < u) continue;
            int sl = find_slot(u, v);
            if (sl < 0) { if (add_nb(u, v, e) < 0) return -1; }
            else {                                   /* a parallel edge: keep the shorter */
                if (NOPS + 1 >= MAXOPS) return -1;
                OPS[NOPS++] = (Op){ sl, e, -1, 2 };
            }
        }
    static unsigned char door[MAXV], gone[MAXV];
    for (int i = 0; i < n; i++) { door[i] = 0; gone[i] = 0; }
    for (int p = 0; p < 4; p++) door[g->door[p]] = 1;
    for (;;) {
        int u = -1;
        for (int i = 0; i < n; i++) if (!gone[i] && !door[i] && (u < 0 || EDG[i] < EDG[u])) u = i;
        if (u < 0) break;
        gone[u] = 1;
        int d = EDG[u];
        for (int i = 0; i < d; i++)
            for (int j = i + 1; j < d; j++) {
                int a = ENB[u][i], b = ENB[u][j];
                int sl = find_slot(a, b);
                if (NOPS + 1 >= MAXOPS) return -1;
                if (sl < 0) {
                    sl = ns++;
                    if (ns >= MAXV * 64 || add_nb(a, b, sl) < 0) return -1;
                    OPS[NOPS++] = (Op){ sl, ESL[u][i], ESL[u][j], 1 };
                } else OPS[NOPS++] = (Op){ sl, ESL[u][i], ESL[u][j], 0 };
            }
        for (int i = 0; i < d; i++) del_nb(ENB[u][i], u);
        EDG[u] = 0;
    }
    pr->op1 = NOPS;
    pr->nslot = ns;
    for (int p = 0; p < 4; p++)
        for (int q = 0; q < 4; q++)
            pr->dslot[p][q] = p == q ? -1 : find_slot(g->door[p], g->door[q]);
    return 0;
}

#define BIG (UINT64_MAX / 4)
NOINLINE static void prog_room(int lv, int k, u64 d[4][4]) {
    const CG *g = CGS[k];
    const Prog *pr = &PROG[k];
    const u64 *dd = &D[lv][0][0][0];
    const int *tm = TERMS[k];
    u64 *w = WS;
    for (int e = 0; e < g->ne; e++) {
        u64 s = (u64)g->cst[e];
        for (int t = g->toff[e]; t < g->toff[e + 1]; t++) s += dd[tm[t]];
        w[e] = s;
    }
    for (int i = pr->op0; i < pr->op1; i++) {
        const Op *o = &OPS[i];
        if (o->set == 2) { u64 v = w[o->x]; if (v < w[o->dst]) w[o->dst] = v; }
        else {
            u64 v = w[o->x] + w[o->y];
            if (o->set || v < w[o->dst]) w[o->dst] = v;
        }
    }
    u64 m[4][4];
    for (int p = 0; p < 4; p++)
        for (int q = 0; q < 4; q++) m[p][q] = p == q ? 0 : pr->dslot[p][q] < 0 ? BIG : w[pr->dslot[p][q]];
    for (int z = 0; z < 4; z++)
        for (int p = 0; p < 4; p++)
            for (int q = 0; q < 4; q++) { u64 v = m[p][z] + m[z][q]; if (v < m[p][q]) m[p][q] = v; }
    for (int p = 0; p < 4; p++)
        for (int q = 0; q < 4; q++) d[p][q] = m[p][q] >= BIG ? INF : m[p][q];
}

static i64 solve_v8(void) {
    if (parse_fast() < 0) return -1;
    needs();
    static unsigned char use[MAXR];
    memset(use, 0, sizeof use);
    for (int l = 1; l <= LEVELS; l++) for (int z = 0; z < NNEED[l]; z++) use[NEEDL[l][z]] = 1;
    for (int z = 0; z < NNEED[0]; z++) level0_room(NEEDL[0][z], D[0][NEEDL[0][z]]);
    int lv = 0, built = 0;
    for (int level = 1; level <= LEVELS; level++) {
        int same = built;
        for (int z = 0; z < NNEED[level - 1]; z++) {
            int k = NEEDL[level - 1][z], sg = sig_of(lv, k);
            if (SIG_BUILT[k] != sg) same = 0;
            SIG[k] = sg;
        }
        if (!same) {
            make_ways(lv);
            for (int z = 0; z < NNEED[level - 1]; z++) SIG_BUILT[NEEDL[level - 1][z]] = SIG[NEEDL[level - 1][z]];
            NOPS = 0;
            for (int k = 0; k < NR; k++) if (use[k]) { build_cg(k); if (build_prog(k) < 0) return -1; }
            built = 1;
        }
        int lo = level < LEVELS ? 0 : -1;
        if (lo == 0) {
            for (int z = 0; z < NNEED[level]; z++) {
                int k = NEEDL[level][z];
                if (!cond_ok(lv, k)) return -1;
                prog_room(lv, k, D[lv ^ 1][k]);
            }
            lv ^= 1;
        } else {
            if (!cond_ok(lv, START)) return -1;
            u64 out[4][4];
            prog_room(lv, START, out);
            return out[L][R] == INF ? -1 : (i64)out[L][R];
        }
    }
    return -1;
}


/* ------------------------------------------------------------------------------------------- v9: cheaper setup */

/* v8 spends most of its time before the first level: the mundane rooms' searches and compiling the
   programs. v9: level 0 searches a walled copy of each room (no bounds tests) from three doors only,
   stopping when the remaining doors are reached, with a stamp instead of clearing the distances; the
   rooms each level needs come from each room's set of children as bit masks; the elimination picks the
   node with fewest neighbours from buckets instead of a scan. */
static unsigned short STAMP[(MAXN + 2) * (MAXN + 2)], STNOW;
static unsigned short BD[(MAXN + 2) * (MAXN + 2)];
static unsigned char PADM[(MAXN + 2) * (MAXN + 2)];

NOINLINE static void level0_v9(int k, u64 d[4][4]) {
    int W = N + 2, m = N / 2;
    for (int i = 0; i < W * W; i++) PADM[i] = 0;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) PADM[(i + 1) * W + j + 1] = MUN[k][i][j];
    int dc[4];
    dc[L] = (m + 1) * W + 1; dc[R] = (m + 1) * W + N; dc[T] = 1 * W + m + 1; dc[B] = N * W + m + 1;
    for (int p = 0; p < 4; p++) for (int q = 0; q < 4; q++) d[p][q] = p == q ? 0 : INF;
    static int qq[(MAXN + 2) * (MAXN + 2)];
    const int st[4] = { 1, -1, W, -W };
    for (int p = 0; p < 3; p++) {
        if (!PADM[dc[p]]) continue;
        int want = 0;
        for (int q = p + 1; q < 4; q++) if (PADM[dc[q]]) want |= 1 << q;
        if (!want) continue;
        if (++STNOW == 0) { memset(STAMP, 0, sizeof STAMP); STNOW = 1; }
        int h = 0, t = 0;
        qq[t++] = dc[p]; STAMP[dc[p]] = STNOW; BD[dc[p]] = 0;
        while (h < t && want) {
            int u = qq[h++];
            unsigned short du = BD[u];
            for (int z = 0; z < 4; z++) {
                int v = u + st[z];
                if (!PADM[v] || STAMP[v] == STNOW) continue;
                STAMP[v] = STNOW; BD[v] = (unsigned short)(du + 1); qq[t++] = v;
            }
            for (int q = p + 1; q < 4; q++) if ((want >> q & 1) && u == dc[q]) { d[p][q] = d[q][p] = du; want &= ~(1 << q); }
        }
    }
}

static u64 KIDS[MAXR][2];
NOINLINE static void needs_v9(void) {
    for (int k = 0; k < NR; k++) {
        KIDS[k][0] = KIDS[k][1] = 0;
        for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) { int c = REC_I[k][i][j]; KIDS[k][c >> 6] |= 1ull << (c & 63); }
    }
    u64 cur[2] = { 0, 0 };
    cur[START >> 6] |= 1ull << (START & 63);
    for (int l = LEVELS; l >= 0; l--) {
        u64 nx[2] = { 0, 0 };
        NNEED[l] = 0;
        for (int w = 0; w < 2; w++)
            for (u64 b = cur[w]; b; b &= b - 1) {
                int k = w * 64 + __builtin_ctzll(b);
                NEEDL[l][NNEED[l]++] = k;
                nx[0] |= KIDS[k][0]; nx[1] |= KIDS[k][1];
            }
        cur[0] = nx[0]; cur[1] = nx[1];
    }
}

static int BKH[MAXDG + 1], BKN[MAXV * 8], BKV[MAXV * 8], BKC;
NOINLINE static int build_prog9(int k) {
    const CG *g = CGS[k];
    Prog *pr = &PROG[k];
    int n = g->nn;
    for (int i = 0; i < n; i++) EDG[i] = 0;
    int ns = g->ne;
    pr->op0 = NOPS;
    for (int u = 0; u < n; u++)
        for (int h = g->off[u]; h < g->off[u + 1]; h++) {
            int v = g->adj[h], e = g->slot[h];
            if (v < u) continue;
            int sl = find_slot(u, v);
            if (sl < 0) { if (add_nb(u, v, e) < 0) return -1; }
            else { if (NOPS + 1 >= MAXOPS) return -1; OPS[NOPS++] = (Op){ sl, e, -1, 2 }; }
        }
    static unsigned char door[MAXV], gone[MAXV];
    for (int i = 0; i < n; i++) { door[i] = 0; gone[i] = 0; }
    for (int p = 0; p < 4; p++) door[g->door[p]] = 1;
    for (int b = 0; b <= MAXDG; b++) BKH[b] = -1;
    BKC = 0;
#define BKPUSH(u) do { int d_ = EDG[u]; if (BKC >= MAXV * 8) return -1; BKV[BKC] = (u); BKN[BKC] = BKH[d_]; BKH[d_] = BKC++; } while (0)
    for (int i = 0; i < n; i++) if (!door[i]) BKPUSH(i);
    int left = 0;
    for (int i = 0; i < n; i++) left += !door[i];
    while (left) {
        int u = -1;
        for (int b = 0; b <= MAXDG && u < 0; b++)
            while (BKH[b] >= 0) {
                int e = BKH[b]; BKH[b] = BKN[e];
                int c = BKV[e];
                if (!gone[c] && EDG[c] == b) { u = c; break; }
            }
        if (u < 0) return -1;
        gone[u] = 1; left--;
        int d = EDG[u];
        for (int i = 0; i < d; i++)
            for (int j = i + 1; j < d; j++) {
                int a = ENB[u][i], b = ENB[u][j];
                int sl = find_slot(a, b);
                if (NOPS + 1 >= MAXOPS) return -1;
                if (sl < 0) {
                    sl = ns++;
                    if (ns >= MAXV * 64 || add_nb(a, b, sl) < 0) return -1;
                    OPS[NOPS++] = (Op){ sl, ESL[u][i], ESL[u][j], 1 };
                } else OPS[NOPS++] = (Op){ sl, ESL[u][i], ESL[u][j], 0 };
            }
        for (int i = 0; i < d; i++) { int a = ENB[u][i]; del_nb(a, u); }
        for (int i = 0; i < d; i++) { int a = ENB[u][i]; if (!door[a] && !gone[a]) BKPUSH(a); }
        EDG[u] = 0;
    }
#undef BKPUSH
    pr->op1 = NOPS;
    pr->nslot = ns;
    for (int p = 0; p < 4; p++)
        for (int q = 0; q < 4; q++)
            pr->dslot[p][q] = p == q ? -1 : find_slot(g->door[p], g->door[q]);
    return 0;
}

static i64 solve_v9(void) {
    if (parse_fast() < 0) return -1;
    needs_v9();
    static unsigned char use[MAXR];
    memset(use, 0, sizeof use);
    for (int l = 1; l <= LEVELS; l++) for (int z = 0; z < NNEED[l]; z++) use[NEEDL[l][z]] = 1;
    for (int z = 0; z < NNEED[0]; z++) level0_v9(NEEDL[0][z], D[0][NEEDL[0][z]]);
    int lv = 0, built = 0;
    for (int level = 1; level <= LEVELS; level++) {
        int same = built;
        for (int z = 0; z < NNEED[level - 1]; z++) {
            int k = NEEDL[level - 1][z], sg = sig_of(lv, k);
            if (SIG_BUILT[k] != sg) same = 0;
            SIG[k] = sg;
        }
        if (!same) {
            make_ways(lv);
            for (int z = 0; z < NNEED[level - 1]; z++) SIG_BUILT[NEEDL[level - 1][z]] = SIG[NEEDL[level - 1][z]];
            NOPS = 0;
            for (int k = 0; k < NR; k++) if (use[k]) { build_cg(k); if (build_prog9(k) < 0) return -1; }
            built = 1;
        }
        if (level < LEVELS) {
            for (int z = 0; z < NNEED[level]; z++) {
                int k = NEEDL[level][z];
                if (!cond_ok(lv, k)) return -1;
                prog_room(lv, k, D[lv ^ 1][k]);
            }
            lv ^= 1;
        } else {
            if (!cond_ok(lv, START)) return -1;
            u64 out[4][4];
            prog_room(lv, START, out);
            return out[L][R] == INF ? -1 : (i64)out[L][R];
        }
    }
    return -1;
}


/* ------------------------------------------------------------------------------------------- v10: chains followed */

/* v9 builds each contracted graph by listing every door, every edge, and merging edges pairwise as nodes
   go. v10 walks the chains instead: a door is kept if it is one of the block's or has three or more ways;
   from each kept door, follow each way through doors with exactly two ways, adding up the lengths, to the
   kept door at the other end (a chain that ends in a dead end is dropped). Each chain is written once,
   from its lower end. */
static int deg10(int k, int u, const int dn[4], int *nbr) {
    int cell = u >> 2, x = u & 3, r = cell / N, c = cell % N;
    int d = WAYS[REC_I[k][r][c]][x].n;
    int a = r, b = c;
    if (x == L) b--; else if (x == R) b++; else if (x == T) a--; else a++;
    *nbr = -1;
    if (a >= 0 && a < N && b >= 0 && b < N) {
        int y = OPP[x], v = (a * N + b) * 4 + y;
        if ((ALIVE[REC_I[k][a][b]] >> y & 1) || v == dn[0] || v == dn[1] || v == dn[2] || v == dn[3]) { *nbr = v; d++; }
    }
    return d;
}

static void build_cg10(int k) {
    CG *g = &CG_STORE[k];
    CGS[k] = g;
    static int keep[MAXV], nbr[MAXV], dg[MAXV];
    static unsigned short kst[MAXV], know;
    if (++know == 0) { memset(kst, 0, sizeof kst); know = 1; }
    int dn[4];
    for (int q = 0; q < 4; q++) dn[q] = block_node(q);
    int nn0 = N * N * 4, m = 0;
    static int korig[MAXV];
    for (int u = 0; u < nn0; u++) {
        int cell = u >> 2, x = u & 3;
        int ty = REC_I[k][cell / N][cell % N];
        int isd = u == dn[0] || u == dn[1] || u == dn[2] || u == dn[3];
        if (!(ALIVE[ty] >> x & 1) && !isd) continue;
        int d = deg10(k, u, dn, &nbr[u]);
        dg[u] = d;
        if (isd || d >= 3) { kst[u] = know; keep[u] = m; korig[m++] = u; }
    }
    g->nn = m;
    for (int q = 0; q < 4; q++) g->door[q] = keep[dn[q]];
    int *tm = TERMS[k];
    int ne = 0, nt = 0;
    static int ea[MAXE], eb[MAXE];
    g->toff[0] = 0;
    for (int i = 0; i < m; i++) {
        int u = korig[i];
        /* the ways out of u: its throughs, then its step */
        int cell = u >> 2, x = u & 3, ty = REC_I[k][cell / N][cell % N];
        const Ways *wy = &WAYS[ty][x];
        for (int z = 0; z <= wy->n; z++) {
            int cur, came, cst = 0, t0 = nt;
            if (z < wy->n) { cur = cell * 4 + wy->y[z]; tm[nt++] = ty * 16 + x * 4 + wy->y[z]; came = -1 - x; }
            else { if (nbr[u] < 0) break; cur = nbr[u]; cst = 1; came = 4; }
            /* came: 4 = by a step, -1-x = by a through from door x of the same cell */
            int ok = 1;
            while (kst[cur] != know) {
                if (dg[cur] != 2) { ok = 0; break; }      /* a dead end (or a door with no way at all) */
                int cc = cur >> 2, cx = cur & 3, cty = REC_I[k][cc / N][cc % N];
                const Ways *cw = &WAYS[cty][cx];
                if (came == 4) {                           /* leave by its one through */
                    int y = cw->n ? cw->y[0] : -1;
                    if (y < 0) { ok = 0; break; }
                    tm[nt++] = cty * 16 + cx * 4 + y;
                    came = -1 - cx; cur = cc * 4 + y;
                } else {
                    int from = -1 - came, y = -1;
                    for (int w = 0; w < cw->n; w++) if (cw->y[w] != from) { y = cw->y[w]; break; }
                    if (y >= 0 && (cw->n == 2)) {          /* two throughs, no step */
                        tm[nt++] = cty * 16 + cx * 4 + y; came = -1 - cx; cur = cc * 4 + y;
                    } else {                               /* one through (we came by it), so the step */
                        if (nbr[cur] < 0) { ok = 0; break; }
                        cst++; cur = nbr[cur]; came = 4;
                    }
                }
            }
            if (!ok || kst[cur] != know) { nt = t0; continue; }
            int v = keep[cur];
            if (v < i || (v == i && came != 4 && 0)) { nt = t0; continue; }
            if (v == i) { nt = t0; continue; }             /* a loop never helps */
            g->cst[ne] = cst; g->toff[ne + 1] = nt;
            ea[ne] = i; eb[ne] = v; ne++;
        }
    }
    g->ne = ne;
    g->adj = CG_ADJ[k]; g->slot = CG_SLOT[k];
    for (int i = 0; i <= m; i++) g->off[i] = 0;
    for (int e = 0; e < ne; e++) { g->off[ea[e] + 1]++; g->off[eb[e] + 1]++; }
    for (int i = 0; i < m; i++) g->off[i + 1] += g->off[i];
    static int fill[MAXV];
    for (int i = 0; i < m; i++) fill[i] = g->off[i];
    for (int e = 0; e < ne; e++) {
        g->adj[fill[ea[e]]] = eb[e]; g->slot[fill[ea[e]]++] = e;
        g->adj[fill[eb[e]]] = ea[e]; g->slot[fill[eb[e]]++] = e;
    }
}

static i64 solve_v10(void) {
    if (parse_fast() < 0) return -1;
    needs_v9();
    static unsigned char use[MAXR];
    memset(use, 0, sizeof use);
    for (int l = 1; l <= LEVELS; l++) for (int z = 0; z < NNEED[l]; z++) use[NEEDL[l][z]] = 1;
    for (int z = 0; z < NNEED[0]; z++) level0_v9(NEEDL[0][z], D[0][NEEDL[0][z]]);
    int lv = 0, built = 0;
    for (int level = 1; level <= LEVELS; level++) {
        int same = built;
        for (int z = 0; z < NNEED[level - 1]; z++) {
            int k = NEEDL[level - 1][z], sg = sig_of(lv, k);
            if (SIG_BUILT[k] != sg) same = 0;
            SIG[k] = sg;
        }
        if (!same) {
            make_ways(lv);
            for (int z = 0; z < NNEED[level - 1]; z++) SIG_BUILT[NEEDL[level - 1][z]] = SIG[NEEDL[level - 1][z]];
            NOPS = 0;
            for (int k = 0; k < NR; k++) if (use[k]) { build_cg10(k); if (build_prog9(k) < 0) return -1; }
            built = 1;
        }
        if (level < LEVELS) {
            for (int z = 0; z < NNEED[level]; z++) {
                int k = NEEDL[level][z];
                if (!cond_ok(lv, k)) return -1;
                prog_room(lv, k, D[lv ^ 1][k]);
            }
            lv ^= 1;
        } else {
            if (!cond_ok(lv, START)) return -1;
            u64 out[4][4];
            prog_room(lv, START, out);
            return out[L][R] == INF ? -1 : (i64)out[L][R];
        }
    }
    return -1;
}



/* ------------------------------------------------------------------------------------------- v12 */

/* v11 with v10's chain walk, now after pruning: first every dead-end chain is cut back (a door with one
   way that is not one of the block's goes, and its neighbour loses a way), then the chains between the
   remaining doors with three or more ways are walked once each. Same graphs as v11, built in one pass
   with no edge merging. */
static int NBR12[MAXV], DG12[MAXV], KEEP12[MAXV];
static unsigned char LIVE12[MAXV];

static void build_cg12(int k) {
    CG *g = &CG_STORE[k];
    CGS[k] = g;
    static unsigned char cty[MAXN * MAXN];
    for (int r = 0, cell = 0; r < N; r++) for (int c = 0; c < N; c++, cell++) cty[cell] = REC_I[k][r][c];
    int dn[4];
    for (int q = 0; q < 4; q++) dn[q] = block_node(q);
    int nn0 = N * N * 4;
    static int qu[MAXV];
    int qt = 0;
    for (int u = 0; u < nn0; u++) {
        int cell = u >> 2, x = u & 3;
        int isd = u == dn[0] || u == dn[1] || u == dn[2] || u == dn[3];
        LIVE12[u] = (unsigned char)(((ALIVE[cty[cell]] >> x) & 1) | isd ? 1 + isd : 0);   /* 2: a block door */
    }
    for (int u = 0; u < nn0; u++) {
        if (!LIVE12[u]) continue;
        int cell = u >> 2, x = u & 3, nc = NB[cell][x], v = -1;
        if (nc >= 0 && LIVE12[nc * 4 + OPP[x]]) v = nc * 4 + OPP[x];
        NBR12[u] = v;
        DG12[u] = WAYS[cty[cell]][x].n + (v >= 0);
        if (LIVE12[u] == 1 && DG12[u] <= 1) qu[qt++] = u;
    }
    /* cut back the dead ends */
    for (int h = 0; h < qt; h++) {
        int u = qu[h];
        if (!LIVE12[u]) continue;
        LIVE12[u] = 0;
        int cell = u >> 2, x = u & 3;
        const Ways *wy = &WAYS[cty[cell]][x];
        int w = -1;
        for (int z = 0; z < wy->n; z++) if (LIVE12[cell * 4 + wy->y[z]]) { w = cell * 4 + wy->y[z]; break; }
        if (w < 0 && NBR12[u] >= 0 && LIVE12[NBR12[u]]) w = NBR12[u];
        if (w >= 0 && --DG12[w] <= 1 && LIVE12[w] == 1) qu[qt++] = w;
    }
    int m = 0;
    static int korig[MAXV];
    for (int u = 0; u < nn0; u++)
        if (LIVE12[u] == 2 || (LIVE12[u] && DG12[u] >= 3)) { KEEP12[u] = m; korig[m++] = u; }
        else KEEP12[u] = -1;
    g->nn = m;
    for (int q = 0; q < 4; q++) g->door[q] = KEEP12[dn[q]];
    int *tm = TERMS[k];
    int ne = 0, nt = 0;
    static int ea[MAXE], eb[MAXE];
    g->toff[0] = 0;
    for (int i = 0; i < m; i++) {
        int u = korig[i], cell = u >> 2, x = u & 3, ty = cty[cell];
        const Ways *wy = &WAYS[ty][x];
        for (int z = 0; z <= wy->n; z++) {
            int cur, came, cst = 0, t0 = nt;
            if (z < wy->n) {
                cur = cell * 4 + wy->y[z];
                if (!LIVE12[cur]) continue;
                tm[nt++] = ty * 16 + x * 4 + wy->y[z]; came = x;
            } else {
                if (NBR12[u] < 0 || !LIVE12[NBR12[u]]) break;
                cur = NBR12[u]; cst = 1; came = 4;
            }
            /* came: 4 = by a step; else by a through from door `came` of the same cell */
            while (KEEP12[cur] < 0) {
                int cc = cur >> 2, cx = cur & 3, ct = cty[cc];
                const Ways *cw = &WAYS[ct][cx];
                int y = -1;
                for (int w = 0; w < cw->n; w++) { int yy = cw->y[w]; if (yy != came && LIVE12[cc * 4 + yy]) { y = yy; break; } }
                if (came != 4 && y < 0) {                 /* no other through: the step */
                    cst++; cur = NBR12[cur]; came = 4;
                } else {
                    tm[nt++] = ct * 16 + cx * 4 + y; cur = cc * 4 + y; came = cx;
                }
            }
            int v = KEEP12[cur];
            if (v <= i) { nt = t0; continue; }           /* written from the other end, or a loop */
            g->cst[ne] = cst; g->toff[ne + 1] = nt;
            ea[ne] = i; eb[ne] = v; ne++;
        }
    }
    g->ne = ne;
    g->adj = CG_ADJ[k]; g->slot = CG_SLOT[k];
    for (int i = 0; i <= m; i++) g->off[i] = 0;
    for (int e = 0; e < ne; e++) { g->off[ea[e] + 1]++; g->off[eb[e] + 1]++; }
    for (int i = 0; i < m; i++) g->off[i + 1] += g->off[i];
    static int fill[MAXV];
    for (int i = 0; i < m; i++) fill[i] = g->off[i];
    for (int e = 0; e < ne; e++) {
        g->adj[fill[ea[e]]] = eb[e]; g->slot[fill[ea[e]]++] = e;
        g->adj[fill[eb[e]]] = ea[e]; g->slot[fill[eb[e]]++] = e;
    }
}

/* ------------------------------------------------------------------------------------------- v11 */

/* v9 with no divisions while building: each room's children as a flat array, neighbours from a table
   (the builder's  cell / N  and  cell % N  were most of its time) */
static i64 solve_v11(void) {
    if (parse_fast() < 0) return -1;
    make_nb();
    needs_v9();
    static unsigned char use[MAXR];
    memset(use, 0, sizeof use);
    for (int l = 1; l <= LEVELS; l++) for (int z = 0; z < NNEED[l]; z++) use[NEEDL[l][z]] = 1;
    for (int z = 0; z < NNEED[0]; z++) level0_v9(NEEDL[0][z], D[0][NEEDL[0][z]]);
    int lv = 0, built = 0;
    for (int level = 1; level <= LEVELS; level++) {
        int same = built;
        for (int z = 0; z < NNEED[level - 1]; z++) {
            int k = NEEDL[level - 1][z], sg = sig_of(lv, k);
            if (SIG_BUILT[k] != sg) same = 0;
            SIG[k] = sg;
        }
        if (!same) {
            make_ways(lv);
            for (int z = 0; z < NNEED[level - 1]; z++) SIG_BUILT[NEEDL[level - 1][z]] = SIG[NEEDL[level - 1][z]];
            NOPS = 0;
            for (int k = 0; k < NR; k++) if (use[k]) { build_cg11(k); if (build_prog9(k) < 0) return -1; }
            built = 1;
        }
        if (level < LEVELS) {
            for (int z = 0; z < NNEED[level]; z++) {
                int k = NEEDL[level][z];
                if (!cond_ok(lv, k)) return -1;
                prog_room(lv, k, D[lv ^ 1][k]);
            }
            lv ^= 1;
        } else {
            if (!cond_ok(lv, START)) return -1;
            u64 out[4][4];
            prog_room(lv, START, out);
            return out[L][R] == INF ? -1 : (i64)out[L][R];
        }
    }
    return -1;
}

static i64 solve_v12(void) {
    if (parse_fast() < 0) return -1;
    make_nb();
    needs_v9();
    static unsigned char use[MAXR];
    memset(use, 0, sizeof use);
    for (int l = 1; l <= LEVELS; l++) for (int z = 0; z < NNEED[l]; z++) use[NEEDL[l][z]] = 1;
    for (int z = 0; z < NNEED[0]; z++) level0_v9(NEEDL[0][z], D[0][NEEDL[0][z]]);
    int lv = 0, built = 0;
    for (int level = 1; level <= LEVELS; level++) {
        int same = built;
        for (int z = 0; z < NNEED[level - 1]; z++) {
            int k = NEEDL[level - 1][z], sg = sig_of(lv, k);
            if (SIG_BUILT[k] != sg) same = 0;
            SIG[k] = sg;
        }
        if (!same) {
            make_ways(lv);
            for (int z = 0; z < NNEED[level - 1]; z++) SIG_BUILT[NEEDL[level - 1][z]] = SIG[NEEDL[level - 1][z]];
            NOPS = 0;
            for (int k = 0; k < NR; k++) if (use[k]) { build_cg12(k); if (build_prog9(k) < 0) return -1; }
            built = 1;
        }
        if (level < LEVELS) {
            for (int z = 0; z < NNEED[level]; z++) {
                int k = NEEDL[level][z];
                if (!cond_ok(lv, k)) return -1;
                prog_room(lv, k, D[lv ^ 1][k]);
            }
            lv ^= 1;
        } else {
            if (!cond_ok(lv, START)) return -1;
            u64 out[4][4];
            prog_room(lv, START, out);
            return out[L][R] == INF ? -1 : (i64)out[L][R];
        }
    }
    return -1;
}

/* ------------------------------------------------------------------------------------------- driver */

#ifndef DAY12_NO_MAIN
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

typedef struct { const char *name; i64 (*p1)(void); } Ver;
static const Ver VERS[] = { { "ref", solve_ref }, { "v1", solve_v1 }, { "v2", solve_v2 }, { "v3", solve_v3 },
                            { "v4", solve_v4 }, { "v5", solve_v5 }, { "v6", solve_v6 }, { "v7", solve_v7 }, { "v8", solve_v8 }, { "v9", solve_v9 }, { "v10", solve_v10 }, { "v11", solve_v11 }, { "v12", solve_v12 } };
#define NV ((int)(sizeof VERS / sizeof VERS[0]))

static char *load(const char *path, size_t *n) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    fseek(f, 0, SEEK_END); long len = ftell(f); fseek(f, 0, SEEK_SET);
    size_t cap = ((size_t)len + 64 + 1024 + 63) / 64 * 64 + 64;
    char *buf = aligned_alloc(64, cap);
    memset(buf, 0, cap);
    if (fread(buf + 64, 1, (size_t)len, f) != (size_t)len) { perror(path); exit(1); }
    fclose(f);
    *n = (size_t)len;
    return buf + 64;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s INPUT [calls] [more inputs...]\n", argv[0]); return 2; }
    int calls = argc > 2 ? atoi(argv[2]) : 20;
    const char *only = getenv("D12_ONLY");
#ifdef D12_ONLY_BUILD
    if (!only) only = D12_ONLY_BUILD;
#endif
    int ok = 1;
    const char *skipref = getenv("D12_SKIPREF");
    for (int f = 1; f < argc; f++) {
        if (f == 2) continue;
        size_t n; const char *t = load(argv[f], &n);
        TEXT = t; TLEN = n;
        i64 r1 = skipref ? (TEXT = t, TLEN = n, solve_v1()) : solve_ref();
        for (int v = 1; v < NV; v++) {
            TEXT = t; TLEN = n;
            i64 a = VERS[v].p1();
            if (a != r1) { printf("MISMATCH %s on %s: %lld vs %lld\n", VERS[v].name, argv[f], (long long)a, (long long)r1); ok = 0; }
        }
        if (f == 1) printf("%s: part 1 %lld\n", argv[f], (long long)r1);
    }
    if (ok) printf("all versions agree on the input and the extra files\n");
    size_t n; const char *t = load(argv[1], &n);
    for (int v = 0; v < NV && calls > 0; v++) {
        if (only && strcmp(only, VERS[v].name)) continue;
        int c = v == 0 ? 1 : v <= 2 ? (calls + 9) / 10 : calls;
        double best1 = 1e9;
        for (int rep = 0; rep < 5; rep++) {
            double s = now(); volatile i64 sink = 0;
            for (int k = 0; k < c; k++) { TEXT = t; TLEN = n; sink += VERS[v].p1(); }
            double e = (now() - s) / c; if (e < best1) best1 = e;
            (void)sink;
        }
        if (only) printf("part 1 us  %.3f\n", best1 * 1e6);
        else printf("%-4s part 1 %12.2f us\n", VERS[v].name, best1 * 1e6);
    }
    return !ok;
}
#endif
