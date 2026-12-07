/* Advent of Code 2026, Day 6 ("Obscured Airfield"): the light in the middle of the grid (part 1), and where
   a light lands once the grid is set down with three lights at given points (part 2).
   AI-assisted (Claude), human review required.

   The manual lists wires `a-b,c,...`. The lights form an n x n grid wired to their orthogonal neighbours. The
   middle light is the one closest to everything: in a grid, the cell (i, j) is max(i, n-1-i) + max(j, n-1-j)
   steps from the farthest light, which is n - 1 only for the centre (n odd). So: a breadth-first search from
   every light, and the light whose farthest light is nearest. 06/Day06 proves this pins the middle.

   Part 2: lay the grid out from the distances to two corners A and B that are n - 1 apart: a light at
   distance a from A and b from B sits in row (a + b - (n - 1)) / 2, column a - row. Light x then goes to
   o + i u + j v, with v = u turned a quarter turn one way or the other. For each way, the first two anchors
   give u (a 2 x 2 system) and o; the third anchor must agree. Every way that fits must agree on the answer.

       cc -O2 -o day06 06/day06.c && ./day06 06/input.txt
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXID 65536
#define MAXDEG 8

static int deg[MAXID], adj[MAXID][MAXDEG], seen[MAXID];
static int ids[MAXID], nids;

static void wire(int a, int b)
{
    for (int k = 0; k < deg[a]; k++)
        if (adj[a][k] == b) return;
    if (deg[a] == MAXDEG) { fprintf(stderr, "light %d has too many wires\n", a); exit(1); }
    adj[a][deg[a]++] = b;
}

static void light(int x)
{
    if (x < 0 || x >= MAXID) { fprintf(stderr, "light %d out of range\n", x); exit(1); }
    if (!seen[x]) { seen[x] = 1; ids[nids++] = x; }
}

/* Parse the manual (lines "a-b,c,..." or just "a"); returns the number of lights. */
static int parse(const char *s)
{
    memset(deg, 0, sizeof deg); memset(seen, 0, sizeof seen); nids = 0;
    while (*s) {
        char *e;
        long a = strtol(s, &e, 10);
        if (e == s) { fprintf(stderr, "bad line\n"); exit(1); }
        light((int)a);
        s = e;
        if (*s == '-') {
            do {
                s++;
                long b = strtol(s, &e, 10);
                if (e == s) { fprintf(stderr, "bad list\n"); exit(1); }
                light((int)b);
                wire((int)a, (int)b); wire((int)b, (int)a);
                s = e;
            } while (*s == ',');
        }
        while (*s == '\n' || *s == '\r') s++;
    }
    return nids;
}

static int dist[MAXID], queue[MAXID];

/* The distance from x to the farthest light (-1 if some light is unreachable). */
static int farthest(int x)
{
    for (int k = 0; k < nids; k++) dist[ids[k]] = -1;
    int h = 0, t = 0, far = 0;
    dist[x] = 0; queue[t++] = x;
    while (h < t) {
        int u = queue[h++];
        if (dist[u] > far) far = dist[u];
        for (int k = 0; k < deg[u]; k++)
            if (dist[adj[u][k]] < 0) { dist[adj[u][k]] = dist[u] + 1; queue[t++] = adj[u][k]; }
    }
    return t == nids ? far : -1;
}

/* The middle light, or -1 if the manual is not an odd square grid with a single centre. */
static int solve(const char *text)
{
    int n = 0, cnt = parse(text);
    while ((n + 1) * (n + 1) <= cnt) n++;
    if (n * n != cnt || n % 2 == 0) return -1;
    int best = -1, bestfar = 1 << 30, ties = 0;
    for (int k = 0; k < nids; k++) {
        int f = farthest(ids[k]);
        if (f < 0) return -1;
        if (f < bestfar) { bestfar = f; best = ids[k]; ties = 1; }
        else if (f == bestfar) ties++;
    }
    return (ties == 1 && bestfar == n - 1) ? best : -1;
}

static int row[MAXID], col[MAXID];

/* Lay out the grid of the manual just parsed (side n): row and column of each light. */
static void layout(int n)
{
    int A = -1, B = -1;
    for (int k = 0; k < nids && A < 0; k++)
        if (deg[ids[k]] == 2) A = ids[k];
    farthest(A);
    for (int k = 0; k < nids; k++) row[ids[k]] = dist[ids[k]];          /* distance from A, for now */
    for (int k = 0; k < nids && B < 0; k++)
        if (deg[ids[k]] == 2 && row[ids[k]] == n - 1) B = ids[k];
    farthest(B);
    for (int k = 0; k < nids; k++) {
        int x = ids[k], a = row[x], b = dist[x];
        row[x] = (a + b - (n - 1)) / 2;
        col[x] = a - row[x];
    }
}

/* Part 2: where `target` lands with anchor lights al[k] at (ax[k], ay[k]), k < 3. Returns 0 if no placement
   fits or two placements disagree. */
static int solve2(const char *text, const int al[3], const long ax[3], const long ay[3], int target,
                  long *tx, long *ty)
{
    int cnt = parse(text), n = 0, found = 0;
    while ((n + 1) * (n + 1) <= cnt) n++;
    if (n * n != cnt || !seen[target]) return 0;
    for (int k = 0; k < 3; k++) if (!seen[al[k]]) return 0;
    layout(n);
    for (int s = -1; s <= 1; s += 2) {                    /* v = s * (-u.y, u.x) */
        long di = row[al[1]] - row[al[0]], dj = col[al[1]] - col[al[0]];
        long dx = ax[1] - ax[0], dy = ay[1] - ay[0], det = di * di + dj * dj;
        /* dx = di u.x - s dj u.y,  dy = s dj u.x + di u.y */
        long nx = di * dx + s * dj * dy, ny = di * dy - s * dj * dx;
        if (det == 0 || nx % det || ny % det) continue;
        long ux = nx / det, uy = ny / det, vx = -s * uy, vy = s * ux;
        if (ux == 0 && uy == 0) continue;
        long ox = ax[0] - row[al[0]] * ux - col[al[0]] * vx, oy = ay[0] - row[al[0]] * uy - col[al[0]] * vy;
        int ok = 1;
        for (int k = 0; k < 3; k++)
            ok &= ox + row[al[k]] * ux + col[al[k]] * vx == ax[k] && oy + row[al[k]] * uy + col[al[k]] * vy == ay[k];
        if (!ok) continue;
        long px = ox + row[target] * ux + col[target] * vx, py = oy + row[target] * uy + col[target] * vy;
        if (found && (px != *tx || py != *ty)) return 0;
        *tx = px; *ty = py; found = 1;
    }
    return found;
}

int main(int argc, char **argv)
{
    const char *ex = "7-8\n6-9,8\n1-4,6\n5-7,6,2\n9-2,4\n3-1\n8-3";
    if (solve(ex) != 6) { fprintf(stderr, "example: got %d, expected 6\n", solve(ex)); return 1; }
    const int al[3] = {1, 2, 3};
    const long exx[3] = {11, 10, 12}, exy[3] = {20, 22, 20}, inx[3] = {47, 29, 56}, iny[3] = {30, 59, 35};
    long tx, ty;
    if (!solve2(ex, al, exx, exy, 7, &tx, &ty) || tx != 12 || ty != 22) {
        fprintf(stderr, "example part 2: expected 12,22\n"); return 1;
    }
    FILE *f = fopen(argc > 1 ? argv[1] : "06/input.txt", "rb");
    if (!f) { perror("input"); return 1; }
    static char text[1 << 22];
    size_t len = fread(text, 1, sizeof text - 1, f);
    fclose(f);
    text[len] = 0;
    int mid = solve(text);
    if (mid < 0) { fprintf(stderr, "no single middle light\n"); return 1; }
    printf("part 1: %d (%d lights)\n", mid, nids);
    if (!solve2(text, al, inx, iny, 2026, &tx, &ty)) { fprintf(stderr, "no single placement\n"); return 1; }
    printf("part 2: %ld,%ld\n", tx, ty);
    return 0;
}
