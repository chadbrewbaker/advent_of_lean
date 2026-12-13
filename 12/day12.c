/* Advent of Code 2026, Day 12, part 1. AI-assisted (Claude), human review required.
 *
 * The schematic lists rooms. Each has a name (one character), an N x N recursive diagram (room names) and an
 * N x N mundane diagram ('#' wall, '.' floor) with one opening in the middle of each outer wall. The workshop
 * is room T deployed recursively, expanded 8 more times, then every room deployed mundanely: a square of side
 * N^10. Wanted: the fewest steps from a floor cell in the leftmost column to one in the rightmost.
 *
 * Call a room deployed recursively k levels deep a level-k block (level 0: the mundane room itself, side N;
 * level k: an N x N grid of level-(k-1) blocks, side N^(k+1)). Every level-0 room is a box with four doors,
 * at the middle of each side. If, in every recursive diagram, the blocks along an edge other than the middle
 * one have no way from their outward door to any other door (so that door is a dead end), then every
 * level-k block is again a box with four doors at the middles of its sides: the doors of its middle edge
 * blocks. Its door-to-door distances follow from its N x N children's by a shortest-path search over the
 * children's doors (4 N^2 nodes), adding 1 for each step from a door to the touching door of the next block.
 * Ten levels of that answer the question: the workshop is a level-9 block of T, the only floor cell of its
 * left column that leads anywhere is its left door, and likewise on the right.
 *
 * The program checks that condition at every level and stops if it fails. With --flat K it also searches
 * the expanded map of a level-K block of the start room cell by cell (breadth-first, for small K), which is
 * how the hierarchical answer is cross-checked at levels 1 and 2, and how a schematic that breaks the
 * condition (the puzzle's example) can still be solved at small sizes.
 *
 *   cc -O2 -o day12 day12.c && ./day12 input.txt [start room] [expansions] [--flat K]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 32
#define MAXR 128
#define INF UINT64_MAX
enum { L, R, T, B };

static int N, NR;
static char NAME[MAXR];
static char REC[MAXR][MAXN][MAXN + 1], MUN[MAXR][MAXN][MAXN + 1];
static int IDX[256];
static int REC_I[MAXR][MAXN][MAXN];            /* recursive diagrams as room indices */

static void die(const char *m) { fprintf(stderr, "%s\n", m); exit(1); }

static void parse(const char *path)
{
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(1); }
    char line[256];
    memset(IDX, -1, sizeof IDX);
    while (fgets(line, sizeof line, f)) {
        char nm;
        if (sscanf(line, "Room \"%c\":", &nm) != 1) continue;
        if (NR == MAXR) die("too many rooms");
        int r = NR++;
        NAME[r] = nm;
        if (IDX[(unsigned char)nm] >= 0) die("a room name appears twice");
        IDX[(unsigned char)nm] = r;
        for (int part = 0; part < 2; part++) {
            int rows = 0;
            while (fgets(line, sizeof line, f)) {
                size_t len = strcspn(line, "\r\n");
                line[len] = 0;
                if (len == 0) { if (rows) break; continue; }
                if (rows == 0 && r == 0 && part == 0) N = (int)len;
                if ((int)len != N || N > MAXN || rows >= N) die("diagrams must all be N x N");
                memcpy(part ? MUN[r][rows] : REC[r][rows], line, len + 1);
                rows++;
            }
            if (rows != N) die("a diagram is cut short");
        }
    }
    fclose(f);
    if (!NR) die("no rooms");
    for (int r = 0; r < NR; r++)
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                int k = IDX[(unsigned char)REC[r][i][j]];
                if (k < 0) die("a recursive diagram names a room that is not listed");
                REC_I[r][i][j] = k;
                char c = MUN[r][i][j];
                if (c != '#' && c != '.') die("mundane diagrams hold only '#' and '.'");
            }
    int m = N / 2;
    if (N % 2 == 0) die("N must be odd, so each wall has a middle");
    for (int r = 0; r < NR; r++)                 /* openings only in the middle of each outer wall */
        for (int k = 0; k < N; k++)
            if (k != m && (MUN[r][0][k] == '.' || MUN[r][N - 1][k] == '.' || MUN[r][k][0] == '.' || MUN[r][k][N - 1] == '.'))
                die("an outer wall has an opening off its middle");
}

/* ---- level 0: door-to-door distances inside each mundane room, by breadth-first search ---- */
static uint64_t D[2][MAXR][4][4];               /* [level parity][room][from door][to door]; INF: no way */

static void door_cell(int p, int *r, int *c)
{
    int m = N / 2;
    *r = p == L || p == R ? m : p == T ? 0 : N - 1;
    *c = p == T || p == B ? m : p == L ? 0 : N - 1;
}

static void level0(void)
{
    static int dist[MAXN][MAXN], qr[MAXN * MAXN], qc[MAXN * MAXN];
    for (int k = 0; k < NR; k++)
        for (int p = 0; p < 4; p++) {
            int sr, sc;
            door_cell(p, &sr, &sc);
            for (int q = 0; q < 4; q++) D[0][k][p][q] = INF;
            if (MUN[k][sr][sc] != '.') continue;           /* a closed door */
            for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) dist[i][j] = -1;
            int h = 0, t = 0;
            dist[sr][sc] = 0; qr[t] = sr; qc[t++] = sc;
            while (h < t) {
                int r = qr[h], c = qc[h++];
                static const int dr[4] = {1, -1, 0, 0}, dc[4] = {0, 0, 1, -1};
                for (int d = 0; d < 4; d++) {
                    int a = r + dr[d], b = c + dc[d];
                    if (a < 0 || a >= N || b < 0 || b >= N || MUN[k][a][b] != '.' || dist[a][b] >= 0) continue;
                    dist[a][b] = dist[r][c] + 1; qr[t] = a; qc[t++] = b;
                }
            }
            for (int q = 0; q < 4; q++) {
                int tr, tc;
                door_cell(q, &tr, &tc);
                if (MUN[k][tr][tc] == '.' && dist[tr][tc] >= 0) D[0][k][p][q] = (uint64_t)dist[tr][tc];
            }
        }
}

/* ---- level k from level k-1 ---- */
static int connected(const uint64_t d[4][4], int p)
{
    for (int q = 0; q < 4; q++) if (q != p && d[p][q] != INF) return 1;
    return 0;
}

static int level_up(int from)                    /* 0 on success, -1 if a block has an extra door */
{
    int to = from ^ 1, m = N / 2, nn = N * N * 4;
    static uint64_t dist[MAXN * MAXN * 4];
    static char done[MAXN * MAXN * 4];
    for (int k = 0; k < NR; k++) {
        for (int j = 0; j < N; j++) {               /* the condition: edge blocks off the middle are dead ends */
            if (j == m) continue;
            if (connected(D[from][REC_I[k][0][j]], T) || connected(D[from][REC_I[k][N - 1][j]], B) ||
                connected(D[from][REC_I[k][j][0]], L) || connected(D[from][REC_I[k][j][N - 1]], R)) {
                fprintf(stderr, "room %c: a block on its edge, off the middle, has a door that leads inside\n", NAME[k]);
                return -1;
            }
        }
        for (int p = 0; p < 4; p++) {
            for (int i = 0; i < nn; i++) { dist[i] = INF; done[i] = 0; }
            int sr, sc;
            door_cell(p, &sr, &sc);                   /* the block's door p is its edge child's door p */
            int s = (sr * N + sc) * 4 + p;
            dist[s] = 0;
            for (;;) {                                /* Dijkstra, O(V^2): V = 4 N^2 is small */
                int u = -1;
                for (int i = 0; i < nn; i++) if (!done[i] && dist[i] != INF && (u < 0 || dist[i] < dist[u])) u = i;
                if (u < 0) break;
                done[u] = 1;
                int x = u & 3, cell = u >> 2, r = cell / N, c = cell % N, ty = REC_I[k][r][c];
                for (int y = 0; y < 4; y++) {          /* through the child, door x to door y */
                    uint64_t w = D[from][ty][x][y];
                    if (y == x || w == INF) continue;
                    int v = cell * 4 + y;
                    if (dist[u] + w < dist[v]) dist[v] = dist[u] + w;
                }
                int a = r, b = c, y;                  /* one step to the touching door of the next child */
                if (x == L) { b--; y = R; } else if (x == R) { b++; y = L; } else if (x == T) { a--; y = B; } else { a++; y = T; }
                if (a >= 0 && a < N && b >= 0 && b < N) {
                    int v = (a * N + b) * 4 + y;
                    if (dist[u] + 1 < dist[v]) dist[v] = dist[u] + 1;
                }
            }
            for (int q = 0; q < 4; q++) {
                int tr, tc;
                door_cell(q, &tr, &tc);
                D[to][k][p][q] = q == p ? 0 : dist[(tr * N + tc) * 4 + q];
            }
        }
    }
    return 0;
}

/* ---- the expanded map, cell by cell (for small levels) ---- */
static uint64_t POW[24];

static int floor_at(int room, int level, uint64_t i, uint64_t j)   /* cell (i, j) of a level-`level` block */
{
    while (level > 0) {
        uint64_t s = POW[level];
        room = REC_I[room][i / s][j / s];
        i %= s; j %= s;
        level--;
    }
    return MUN[room][i][j] == '.';
}

static long long flat_bfs(int room, int level)
{
    uint64_t side = POW[level + 1];
    if (side > 20000) die("--flat: the map is too large to search cell by cell");
    size_t cells = (size_t)(side * side);
    unsigned char *fl = malloc(cells), *seen = calloc(cells, 1);
    uint32_t *q = malloc(cells * sizeof *q), *dist = malloc(cells * sizeof *dist);
    if (!fl || !seen || !q || !dist) die("out of memory");
    for (uint64_t i = 0; i < side; i++)
        for (uint64_t j = 0; j < side; j++) fl[i * side + j] = (unsigned char)floor_at(room, level, i, j);
    size_t h = 0, t = 0;
    for (uint64_t i = 0; i < side; i++)
        if (fl[i * side]) { seen[i * side] = 1; dist[i * side] = 0; q[t++] = (uint32_t)(i * side); }
    long long ans = -1;
    while (h < t) {
        uint32_t u = q[h++];
        uint64_t r = u / side, c = u % side;
        if (c == side - 1) { ans = dist[u]; break; }      /* breadth-first: the first right-column cell is nearest */
        const long long dr[4] = {1, -1, 0, 0}, dc[4] = {0, 0, 1, -1};
        for (int d = 0; d < 4; d++) {
            long long a = (long long)r + dr[d], b = (long long)c + dc[d];
            if (a < 0 || b < 0 || a >= (long long)side || b >= (long long)side) continue;
            size_t v = (size_t)a * side + (size_t)b;
            if (!fl[v] || seen[v]) continue;
            seen[v] = 1; dist[v] = dist[u] + 1; q[t++] = (uint32_t)v;
        }
    }
    free(fl); free(seen); free(q); free(dist);
    return ans;
}

int main(int argc, char **argv)
{
    if (argc < 2) { fprintf(stderr, "usage: %s input.txt [start room] [expansions] [--flat K]\n", argv[0]); return 2; }
    char start = 'T';
    int expansions = 8, flat = -1, pos = 0;
    for (int a = 2; a < argc; a++) {
        if (!strcmp(argv[a], "--flat") && a + 1 < argc) flat = atoi(argv[++a]);
        else if (pos++ == 0) start = argv[a][0];
        else expansions = atoi(argv[a]);
    }
    parse(argv[1]);
    if (IDX[(unsigned char)start] < 0) die("the start room is not listed");
    int s = IDX[(unsigned char)start];
    POW[0] = 1;
    for (int i = 1; i < 24; i++) POW[i] = POW[i - 1] * (uint64_t)N;
    if (flat >= 0) printf("level %d, cell by cell: %lld\n", flat, flat_bfs(s, flat));
    level0();
    int lv = 0, ok = 1;
    for (int k = 1; k <= expansions + 1; k++) {
        if (level_up(lv) < 0) { ok = 0; break; }
        lv ^= 1;
        if (k <= 3) printf("level %d, by blocks: %llu\n", k, (unsigned long long)D[lv][s][L][R]);
    }
    if (!ok) {
        if (expansions + 1 <= 2 && POW[expansions + 2] <= 20000) {   /* small enough to search cell by cell */
            printf("part 1: %lld (cell by cell)\n", flat_bfs(s, expansions + 1));
            return 0;
        }
        printf("part 1: not solved (a block has more than one door on a side, and the map is too big to search)\n");
        return 1;
    }
    uint64_t ans = D[lv][s][L][R];
    if (ans == INF) printf("part 1: no way through\n");
    else printf("part 1: %llu\n", (unsigned long long)ans);
    return 0;
}
