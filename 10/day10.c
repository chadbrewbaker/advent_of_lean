/* Advent of Code 2026, Day 10, parts 1 and 2. AI-assisted (Claude), human review required.
 *
 * Each region: the fewest single-step instructions that put every robot on its own shelter. A breadth-first
 * search from all the shelters at once gives every tile its distance to the nearest shelter; a flood fill
 * gives every tile its maze (component). When no two robots share a maze, the robots never meet, so each
 * robot simply walks a shortest path to its maze's nearest shelter, and the minimum is the sum of those
 * distances (Day10/Cert.lean proves this for any such region). If two robots share a maze the program says
 * so and stops: that case needs a search over joint positions, which part 1's input does not need.
 *
 * Part 2 (broadcast): every instruction goes to all robots, and each moves if the tile ahead is not a
 * crystal and holds no robot. The fewest instructions is a shortest path in the graph of the robots' joint
 * positions. A plain breadth-first search over that graph runs out of memory on a region of 12 robots, so
 * this is A*: the estimate is the largest distance from any robot to its nearest shelter. One instruction
 * changes each robot's distance by at most one, so the estimate never overshoots and never drops by more
 * than one per instruction (it is consistent), and the first goal state taken from the queue is optimal.
 * A joint state packs each robot's tile number within its own maze into one 64-bit word.
 *
 *   cc -O2 -o day10 day10.c && ./day10 input.txt
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXH 256
#define MAXW 256

static char g[MAXH][MAXW + 2];
static int H, W;
static int dist[MAXH][MAXW], comp[MAXH][MAXW];
static int qr[MAXH * MAXW], qc[MAXH * MAXW];

static int is_free(int r, int c) { return r >= 0 && r < H && c >= 0 && c < W && g[r][c] && g[r][c] != '#'; }

static const int DR[4] = { -1, 1, 0, 0 }, DC[4] = { 0, 0, -1, 1 };

/* ---------------------------------------------------------------- part 2: broadcast, by A* */

#define MAXR 16
typedef uint64_t u64;

static int R;                         /* robots */
static int ncell;                     /* free cells, numbered */
static int cid[MAXH][MAXW], cr[MAXH * MAXW], cc[MAXH * MAXW];
static int nb[MAXH * MAXW][4];        /* neighbour cell or -1 */
static int bdist[MAXH * MAXW];        /* distance to nearest shelter, -1 none */
static int start[MAXR], bits;
static int compof[MAXH * MAXW], lidx[MAXH * MAXW];   /* component and index within it */
static int *cells_of[MAXH * MAXW];                    /* component -> its cells by local index */
static int rcomp[MAXR];

/* hash set of states -> best g */
static u64 *hkey; static int *hval; static size_t hcap, hcount;
static size_t hslot(u64 k) { u64 x = k * 0x9E3779B97F4A7C15ull; x ^= x >> 29; return x & (hcap - 1); }
static int *hfind(u64 k, int insert)
{
    size_t i = hslot(k);
    while (hval[i] >= 0) { if (hkey[i] == k) return &hval[i]; i = (i + 1) & (hcap - 1); }
    if (!insert) return NULL;
    if (++hcount * 10 > hcap * 7) { fprintf(stderr, "hash table full (%zu states)\n", hcount); exit(2); }
    hkey[i] = k; return &hval[i];
}

/* bucket queue by f */
typedef struct { u64 *a; size_t n, cap; } vec;
static vec bucket[4096];
static void push(int f, u64 s) { vec *v = &bucket[f]; if (v->n == v->cap) { v->cap = v->cap ? 2 * v->cap : 1024; v->a = realloc(v->a, v->cap * 8); } v->a[v->n++] = s; }

static int pos_of(u64 s, int i) { return cells_of[rcomp[i]][(int)((s >> (bits * i)) & ((1ull << bits) - 1))]; }

static long long solve_broadcast(size_t *expanded)
{
    ncell = 0; R = 0;
    for (int r = 0; r < H; r++) for (int c = 0; c < W; c++) {
        cid[r][c] = -1;
        if (g[r][c] && g[r][c] != '#') { cid[r][c] = ncell; cr[ncell] = r; cc[ncell] = c; ncell++; }
    }
    for (int i = 0; i < ncell; i++) for (int d = 0; d < 4; d++) {
        int r = cr[i] + DR[d], c = cc[i] + DC[d];
        nb[i][d] = (r >= 0 && r < H && c >= 0 && c < W) ? cid[r][c] : -1;
    }
    /* BFS distances from shelters */
    static int q2[MAXH * MAXW]; int h = 0, t = 0;
    for (int i = 0; i < ncell; i++) { bdist[i] = -1; if (g[cr[i]][cc[i]] == 'S') { bdist[i] = 0; q2[t++] = i; } }
    while (h < t) { int x = q2[h++]; for (int d = 0; d < 4; d++) { int y = nb[x][d]; if (y >= 0 && bdist[y] < 0) { bdist[y] = bdist[x] + 1; q2[t++] = y; } } }
    /* components, each cell's index within its own */
    static int all[MAXH * MAXW]; int nall = 0, ncomp = 0, maxsize = 1;
    for (int i = 0; i < ncell; i++) compof[i] = -1;
    for (int i = 0; i < ncell; i++) {
        if (compof[i] >= 0) continue;
        int h2 = nall, t2 = nall; all[t2++] = i; compof[i] = ncomp;
        while (h2 < t2) { int x = all[h2++]; for (int d = 0; d < 4; d++) { int y = nb[x][d]; if (y >= 0 && compof[y] < 0) { compof[y] = ncomp; all[t2++] = y; } } }
        cells_of[ncomp] = &all[nall];
        for (int k = nall; k < t2; k++) lidx[all[k]] = k - nall;
        nall = t2; ncomp++;
    }
    for (int i = 0; i < ncell; i++) if (g[cr[i]][cc[i]] == '@') { if (R == MAXR) return -2; start[R] = i; rcomp[R] = compof[i]; R++; }
    for (int i = 0; i < R; i++) {
        int sz = 0; for (int k = 0; k < ncell; k++) sz += compof[k] == rcomp[i];
        if (sz > maxsize) maxsize = sz;
    }
    bits = 1; while ((1 << bits) < maxsize) bits++;
    if (bits * R > 64) return -2;
    for (int i = 0; i < R; i++) if (bdist[start[i]] < 0) return -1;
    u64 s0 = 0; for (int i = 0; i < R; i++) s0 |= (u64)lidx[start[i]] << (bits * i);
    hcount = 0; for (size_t i = 0; i < hcap; i++) hval[i] = -1;
    for (int f = 0; f < 4096; f++) bucket[f].n = 0;
    int h0 = 0; for (int i = 0; i < R; i++) if (bdist[start[i]] > h0) h0 = bdist[start[i]];
    *hfind(s0, 1) = 0; push(h0, s0);
    *expanded = 0;
    for (int f = h0; f < 4096; f++) {
        while (bucket[f].n) {
            u64 s = bucket[f].a[--bucket[f].n];
            int gs = *hfind(s, 0);
            int hs = 0, p[MAXR];
            for (int i = 0; i < R; i++) { p[i] = pos_of(s, i); if (bdist[p[i]] > hs) hs = bdist[p[i]]; }
            if (gs + hs != f) continue;               /* stale */
            if (hs == 0) return gs;                    /* every robot on a shelter */
            (*expanded)++;
            for (int d = 0; d < 4; d++) {
                u64 n = 0; int hn = 0;
                for (int i = 0; i < R; i++) {
                    int y = nb[p[i]][d], np = p[i];
                    if (y >= 0) {                          /* free; held by a robot (before the move)? */
                        int held = 0;
                        for (int j = 0; j < R; j++) if (p[j] == y) held = 1;
                        if (!held) np = y;
                    }
                    n |= (u64)lidx[np] << (bits * i);
                    if (bdist[np] > hn) hn = bdist[np];
                }
                int *gv = hfind(n, 1);
                if (*gv < 0 || gs + 1 < *gv) { *gv = gs + 1; push(gs + 1 + hn, n); }
            }
        }
    }
    return -1;
}

/* ---------------------------------------------------------------- part 1 */

/* the region's minimum, or -1 if two robots share a maze or a robot cannot reach a shelter */
static long long solve_region(void)
{
    int head = 0, tail = 0;
    for (int r = 0; r < H; r++)
        for (int c = 0; c < W; c++) {
            dist[r][c] = -1;
            comp[r][c] = -1;
            if (is_free(r, c) && g[r][c] == 'S') {
                dist[r][c] = 0;
                qr[tail] = r; qc[tail] = c; tail++;
            }
        }
    while (head < tail) {                              /* distances to the nearest shelter */
        int r = qr[head], c = qc[head]; head++;
        for (int d = 0; d < 4; d++) {
            int r2 = r + DR[d], c2 = c + DC[d];
            if (is_free(r2, c2) && dist[r2][c2] < 0) {
                dist[r2][c2] = dist[r][c] + 1;
                qr[tail] = r2; qc[tail] = c2; tail++;
            }
        }
    }
    int ncomp = 0;
    long long total = 0;
    for (int r = 0; r < H; r++)
        for (int c = 0; c < W; c++) {
            if (!is_free(r, c) || comp[r][c] >= 0) continue;
            int robots = 0;                             /* flood fill one maze, counting its robots */
            head = tail = 0;
            qr[tail] = r; qc[tail] = c; tail++; comp[r][c] = ncomp;
            while (head < tail) {
                int a = qr[head], b = qc[head]; head++;
                if (g[a][b] == '@') {
                    robots++;
                    if (dist[a][b] < 0) { fprintf(stderr, "a robot at (%d, %d) cannot reach a shelter\n", a, b); return -1; }
                    total += dist[a][b];
                }
                for (int d = 0; d < 4; d++) {
                    int a2 = a + DR[d], b2 = b + DC[d];
                    if (is_free(a2, b2) && comp[a2][b2] < 0) { comp[a2][b2] = ncomp; qr[tail] = a2; qc[tail] = b2; tail++; }
                }
            }
            if (robots > 1) { fprintf(stderr, "%d robots share a maze: not handled\n", robots); return -1; }
            ncomp++;
        }
    return total;
}

int main(int argc, char **argv)
{
    FILE *f = fopen(argc > 1 ? argv[1] : "input.txt", "r");
    if (!f) { perror("input"); return 1; }
    char line[MAXW + 4];
    unsigned long long product = 1, product2 = 1;
    hcap = 1ull << 24;
    hkey = malloc(hcap * sizeof *hkey);
    hval = malloc(hcap * sizeof *hval);
    if (!hkey || !hval) { fprintf(stderr, "out of memory\n"); return 1; }
    int regions = 0, done = 0;
    H = W = 0;
    while (!done) {
        int got = fgets(line, sizeof line, f) != NULL;
        int n = got ? (int)strcspn(line, "\r\n") : 0;
        if (n > 0) {
            if (H >= MAXH || n > MAXW) { fprintf(stderr, "region too large\n"); return 1; }
            memcpy(g[H], line, n); g[H][n] = 0;
            if (n > W) W = n;
            H++;
        }
        if ((n == 0 || !got) && H > 0) {               /* a blank line or the end closes a region */
            long long m = solve_region();
            if (m < 0) return 1;
            size_t expanded;
            long long m2 = solve_broadcast(&expanded);
            if (m2 < 0) { fprintf(stderr, m2 == -2 ? "region too large for a 64-bit joint state\n" : "no broadcast sequence works\n"); return 1; }
            printf("region %d: %lld (part 1), %lld (part 2; A* expanded %zu joint states)\n", ++regions, m, m2, expanded);
            product *= (unsigned long long)m;
            product2 *= (unsigned long long)m2;
            H = W = 0;
            memset(g, 0, sizeof g);
        }
        if (!got) done = 1;
    }
    fclose(f);
    printf("part 1: %llu\n", product);
    printf("part 2: %llu\n", product2);
    return 0;
}
