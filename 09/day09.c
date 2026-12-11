/* AI-assisted (Claude), human review required.
   Advent of Code 2026, Day 9 ("Peaceful Parlor").
   Part 1: every edge between two adjacent tiles is connected, not connected, or unknown. Obstructions and
   intact traces fix their edges; nothing crosses the border. Then, until nothing changes, at every tile that
   is not an obstruction: if two of its sides are connected, the others are not; if only two of its sides
   are not known unconnected, both are connected (Day09/Spec.lean's three rules). A damaged tile whose four
   sides are all known is the shape they make. Sum cost x (1 + row + 1000 column) over intact and deduced
   traces.
   Part 2: repair every damaged tile so that all traces form one closed loop. Add one rule and run all
   three to a fixed point: an unknown edge joining the two ends of a chain of connections that does not
   yet hold every open tile is not connected, since it would close a loop too early (Day09/Spec2.lean's
   chain rule). On the input this decides every edge; the program checks that the result is one loop
   through all open tiles before printing its print time.
   Usage: day09 [input.txt]   prints "part 1: N" and "part 2: N" */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 512
static char g[MAXN][MAXN + 2];
static signed char hz[MAXN][MAXN];   /* edge between (r, c) and (r, c + 1): -1 unknown, 0, 1 */
static signed char vt[MAXN][MAXN];   /* edge between (r, c) and (r + 1, c) */
static int H, W;

static const char *SHAPES = "|-FLJ7";
/* sides of each shape: up, down, left, right */
static int conn(char ch, int d)
{
    static const char ud[4][7] = {"|LJ", "|F7", "-7J", "-FL"};
    return ch && strchr(ud[d], ch) != NULL;
}
static int cost(char ch)
{
    switch (ch) { case '|': return 2; case '-': return 3; case 'F': return 5;
                  case '7': return 7; case 'L': return 11; case 'J': return 13; }
    return 0;
}

/* pointer to the edge on side d of (r, c), or NULL at the border */
static signed char *side(int r, int c, int d)
{
    switch (d) {
    case 0: return r > 0 ? &vt[r - 1][c] : NULL;
    case 1: return r + 1 < H ? &vt[r][c] : NULL;
    case 2: return c > 0 ? &hz[r][c - 1] : NULL;
    default: return c + 1 < W ? &hz[r][c] : NULL;
    }
}

static void propagate(void);
static unsigned long long total(void);
static int chain_rule(void);
static int one_loop(void);

static int set(signed char *e, int b)
{
    if (*e == b) return 0;
    if (*e != -1) { fprintf(stderr, "contradiction\n"); exit(1); }
    *e = (signed char)b;
    return 1;
}

int main(int argc, char **argv)
{
    FILE *f = fopen(argc > 1 ? argv[1] : "09/input.txt", "r");
    if (!f) { perror("input"); return 1; }
    while (H < MAXN && fgets(g[H], sizeof g[H], f)) {
        int n = (int)strcspn(g[H], "\r\n");
        g[H][n] = 0;
        if (n == 0) continue;
        if (W == 0) W = n;
        if (n != W || n >= MAXN) { fprintf(stderr, "ragged or too wide row %d\n", H + 1); return 1; }
        H++;
    }
    fclose(f);
    memset(hz, -1, sizeof hz);
    memset(vt, -1, sizeof vt);

    for (int r = 0; r < H; r++)                          /* given */
        for (int c = 0; c < W; c++) {
            char ch = g[r][c];
            if (ch != '#' && !strchr(SHAPES, ch)) continue;
            for (int d = 0; d < 4; d++) {
                signed char *e = side(r, c, d);
                if (e) set(e, ch == '#' ? 0 : conn(ch, d));
            }
        }

    propagate();
    printf("part 1: %llu\n", total());
    for (;;) {                                           /* part 2: the chain rule, then the others again */
        if (!chain_rule()) break;
        propagate();
    }
    if (!one_loop()) { fprintf(stderr, "part 2: the deduction does not give one loop\n"); return 1; }
    printf("part 2: %llu\n", total());
    return 0;
}

static void propagate(void)
{
    for (int changed = 1; changed;) {                    /* two_on, two_open to a fixed point */
        changed = 0;
        for (int r = 0; r < H; r++)
            for (int c = 0; c < W; c++) {
                if (g[r][c] == '#') continue;
                signed char *e[4];
                int on = 0, open = 0;                    /* open: not known unconnected */
                for (int d = 0; d < 4; d++) {
                    e[d] = side(r, c, d);
                    int v = e[d] ? *e[d] : 0;
                    on += v == 1;
                    open += v != 0;
                }
                for (int d = 0; d < 4; d++) {
                    if (!e[d] || *e[d] != -1) continue;
                    if (on >= 2) changed |= set(e[d], 0);
                    else if (open <= 2) changed |= set(e[d], 1);
                }
            }
    }

}

/* print time of the intact traces and the damaged ones whose four sides are known */
static unsigned long long total(void)
{
    unsigned long long total = 0;
    for (int r = 0; r < H; r++)
        for (int c = 0; c < W; c++) {
            char ch = g[r][c];
            if (ch == '.') {                             /* deduced only if all four sides are known */
                int known = 1, bits[4];
                for (int d = 0; d < 4; d++) {
                    signed char *e = side(r, c, d);
                    bits[d] = e ? *e : 0;
                    known &= bits[d] != -1;
                }
                ch = 0;
                for (const char *s = SHAPES; known && *s; s++) {
                    int ok = 1;
                    for (int d = 0; d < 4; d++) ok &= conn(*s, d) == bits[d];
                    if (ok) ch = *s;
                }
            }
            if (ch && strchr(SHAPES, ch))
                total += (unsigned long long)cost(ch) * (unsigned long long)(1 + r + 1000 * c);
        }
    return total;
}

static const int DR[4] = {-1, 1, 0, 0}, DC[4] = {0, 0, -1, 1};

/* the other connected neighbour of (r, c), coming from (pr, pc); 0 if none */
static int next_on(int r, int c, int pr, int pc, int *nr, int *nc)
{
    for (int d = 0; d < 4; d++) {
        signed char *e = side(r, c, d);
        if (e && *e == 1 && !(r + DR[d] == pr && c + DC[d] == pc)) { *nr = r + DR[d]; *nc = c + DC[d]; return 1; }
    }
    return 0;
}

static int degree(int r, int c)
{
    int n = 0;
    for (int d = 0; d < 4; d++) { signed char *e = side(r, c, d); n += e && *e == 1; }
    return n;
}

static int open_tiles(void)
{
    int n = 0;
    for (int r = 0; r < H; r++)
        for (int c = 0; c < W; c++) n += g[r][c] != '#';
    return n;
}

/* from every chain end, walk to the other end; if they are adjacent across an unknown edge and the chain
   does not hold every open tile, that edge is not connected. Returns how many edges it set. */
static int chain_rule(void)
{
    int set_count = 0, N = open_tiles();
    for (int r = 0; r < H; r++)
        for (int c = 0; c < W; c++) {
            if (g[r][c] == '#' || degree(r, c) != 1) continue;
            int pr = -1, pc = -1, cr = r, cc = c, len = 1, nr, nc;
            /* at most N steps: on an inconsistent board a tile can have three connections, and a walk could go
               round a cycle forever (found by santa sanitize on the input cut in half) */
            while (len <= N && next_on(cr, cc, pr, pc, &nr, &nc)) { pr = cr; pc = cc; cr = nr; cc = nc; len++; }
            if (len >= N || (cr == r && cc == c)) continue;
            for (int d = 0; d < 4; d++)
                if (r + DR[d] == cr && c + DC[d] == cc) {
                    signed char *e = side(r, c, d);
                    if (e && *e == -1) { *e = 0; set_count++; }
                }
        }
    return set_count;
}

/* every edge known, every open tile a trace, and one walk from the first open tile visits them all */
static int one_loop(void)
{
    int N = open_tiles(), sr = -1, sc = -1;
    for (int r = 0; r < H; r++)
        for (int c = 0; c < W; c++) {
            if (g[r][c] == '#') continue;
            for (int d = 0; d < 4; d++) { signed char *e = side(r, c, d); if (e && *e == -1) return 0; }
            if (degree(r, c) != 2) return 0;
            if (sr < 0) { sr = r; sc = c; }
        }
    if (sr < 0) return 0;
    int pr = -1, pc = -1, cr = sr, cc = sc, len = 0, nr, nc;
    do {
        if (!next_on(cr, cc, pr, pc, &nr, &nc)) return 0;
        pr = cr; pc = cc; cr = nr; cc = nc; len++;
    } while (!(cr == sr && cc == sc) && len <= N);
    return len == N;
}
