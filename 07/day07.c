/* Advent of Code 2026, Day 7 ("Lava Flows"): where is the SHOVEL (part 1), and where is the X (part 2)?
   AI-assisted (Claude), human review required.

   Each line places one named location: `X is at x,y`, `Y is dx,dy from X`, or `Z is between X and Y`
   (exactly halfway). Names repeat: some locations are described by two or three lines. Locations follow
   only forwards from what is already known (07/Day07/Spec.lean, `Loc`), so: apply every line whose inputs
   are known until nothing changes. A location set twice must get the same place both times, and a halfway
   point must land on whole coordinates; the program stops with a message if either fails. 07/Day07 proves
   that a run with neither failure pins the SHOVEL (`check_answer`).

   Part 2: X appears only as an input (`JQ is between X and TKVK`), and following lines forwards or
   backwards never reaches it. But each line is a linear equation (n = (x, y); n - m = d; 2 n - a - b = 0), so
   Gauss-Jordan elimination over the rationals finds what the lines force. A name is forced when its
   reduced row has no other name in it; X is. 07/Day07/Part2 proves it from a weighted sum of 621 lines.
   Some forced names land on half-integer points, so no whole-number placement satisfies every line.

       cc -O2 -o day07 07/day07.c && ./day07 07/input.txt
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 2048                   /* names */
#define MAXL 2048                   /* lines */

enum { AT, REL, MID };
typedef struct { int name, kind, a, b; long x, y; } line;   /* AT: x,y; REL: a + (x,y); MID: halfway a, b */

static char names[MAXN][16];
static int nnames, known[MAXN];
static long px[MAXN], py[MAXN];
static line L[MAXL];
static int nl;

/* exact rationals, denominator > 0, in lowest terms; stop on overflow */
typedef struct { long long n, d; } rat;
static rat mk(__int128 n, __int128 d)
{
    if (d < 0) { n = -n; d = -d; }
    __int128 a = n < 0 ? -n : n, b = d;
    while (b) { __int128 t = a % b; a = b; b = t; }
    if (a > 1) { n /= a; d /= a; }
    if (n > (__int128)1 << 62 || n < -((__int128)1 << 62) || d > (__int128)1 << 62) { fprintf(stderr, "overflow\n"); exit(1); }
    return (rat){ (long long)n, (long long)d };
}
static rat sub(rat a, rat b) { return mk((__int128)a.n * b.d - (__int128)b.n * a.d, (__int128)a.d * b.d); }
static rat mul(rat a, rat b) { return mk((__int128)a.n * b.n, (__int128)a.d * b.d); }
static rat dvd(rat a, rat b) { return mk((__int128)a.n * b.d, (__int128)a.d * b.n); }

static rat M[MAXL][MAXN + 2];      /* row per line: coefficients per name, then x and y right sides */
static int pivcol[MAXL];

static int lookup(const char *s)
{
    for (int i = 0; i < nnames; i++)
        if (strcmp(names[i], s) == 0) return i;
    return -1;
}

static int id(const char *s)
{
    for (int i = 0; i < nnames; i++)
        if (strcmp(names[i], s) == 0) return i;
    if (nnames == MAXN || strlen(s) >= sizeof names[0]) { fprintf(stderr, "too many or too long names\n"); exit(1); }
    strcpy(names[nnames], s);
    return nnames++;
}

/* The place line l gives, if its inputs are known: 1 and (*x, *y); 0 if not yet. */
static int place(const line *l, long *x, long *y)
{
    switch (l->kind) {
    case AT:  *x = l->x; *y = l->y; return 1;
    case REL: if (!known[l->a]) return 0;
              *x = px[l->a] + l->x; *y = py[l->a] + l->y; return 1;
    default:  if (!known[l->a] || !known[l->b]) return 0;
              long sx = px[l->a] + px[l->b], sy = py[l->a] + py[l->b];
              if (sx % 2 || sy % 2) {
                  fprintf(stderr, "%s: halfway between %s and %s is not on whole coordinates\n",
                          names[l->name], names[l->a], names[l->b]);
                  exit(1);
              }
              *x = sx / 2; *y = sy / 2; return 1;
    }
}

/* The answers: part 1 placed (p1 = 1) or not; part 2: X forced on whole coordinates (p2 = 1), forced off
   them (2), or not forced (0). */
typedef struct { int p1; long p1x, p1y; int p2; long long p2x, p2y; } answers;

/* Solve the instructions read from f. 0 on success, 1 if they cannot be read or contradict themselves. */
static int solve(FILE *f, answers *A, int verbose)
{
    nnames = nl = 0;
    memset(known, 0, sizeof known);
    memset(A, 0, sizeof *A);
    char buf[256], n[32], a[32], b[32];
    long x, y;
    while (fgets(buf, sizeof buf, f)) {
        if (buf[0] == '\n' || buf[0] == 0) continue;
        if (nl == MAXL) { fprintf(stderr, "too many lines\n"); return 1; }
        line *l = &L[nl];
        if (sscanf(buf, "%31s is at %ld,%ld", n, &x, &y) == 3)
            *l = (line){ id(n), AT, 0, 0, x, y };
        else if (sscanf(buf, "%31s is between %31s and %31s", n, a, b) == 3)
            *l = (line){ id(n), MID, id(a), id(b), 0, 0 };
        else if (sscanf(buf, "%31s is %ld,%ld from %31s", n, &x, &y, a) == 4)
            *l = (line){ id(n), REL, id(a), 0, x, y };
        else { fprintf(stderr, "cannot read: %s", buf); return 1; }
        nl++;
    }

    /* forwards to a fixed point */
    for (int changed = 1; changed; ) {
        changed = 0;
        for (int i = 0; i < nl; i++)
            if (!known[L[i].name] && place(&L[i], &x, &y)) {
                known[L[i].name] = 1; px[L[i].name] = x; py[L[i].name] = y; changed = 1;
            }
    }
    /* every line whose inputs are known must agree with the place found */
    int nknown = 0;
    for (int i = 0; i < nnames; i++) nknown += known[i];
    for (int i = 0; i < nl; i++)
        if (place(&L[i], &x, &y) && (x != px[L[i].name] || y != py[L[i].name])) {
            fprintf(stderr, "%s is placed at %ld,%ld and at %ld,%ld\n", names[L[i].name],
                    px[L[i].name], py[L[i].name], x, y);
            return 1;
        }
    int s = lookup("SHOVEL");
    if (verbose) printf("%d lines, %d names, %d placed, no conflicts\n", nl, nnames, nknown);
    if (s >= 0 && known[s]) { A->p1 = 1; A->p1x = px[s]; A->p1y = py[s]; }

    /* part 2: Gauss-Jordan on the lines as equations */
    int W = nnames + 2;
    for (int i = 0; i < nl; i++) {
        for (int j = 0; j < W; j++) M[i][j] = (rat){ 0, 1 };
        const line *l = &L[i];
        switch (l->kind) {
        case AT:  M[i][l->name] = (rat){ 1, 1 }; M[i][nnames] = (rat){ l->x, 1 }; M[i][nnames + 1] = (rat){ l->y, 1 }; break;
        case REL: M[i][l->name] = (rat){ 1, 1 }; M[i][l->a].n -= 1; M[i][nnames] = (rat){ l->x, 1 }; M[i][nnames + 1] = (rat){ l->y, 1 }; break;
        default:  M[i][l->name] = (rat){ 2, 1 }; M[i][l->a].n -= 1; M[i][l->b].n -= 1; break;
        }
    }
    int rank = 0;
    for (int i = 0; i < nl; i++) {
        int c = 0;
        while (c < nnames && M[i][c].n == 0) c++;
        pivcol[i] = c < nnames ? c : -1;
        if (c == nnames) {
            if (M[i][nnames].n || M[i][nnames + 1].n) { fprintf(stderr, "line %d contradicts the others\n", i + 1); return 1; }
            continue;
        }
        rank++;
        rat p = M[i][c];
        for (int j = 0; j < W; j++) if (M[i][j].n) M[i][j] = dvd(M[i][j], p);
        for (int k = 0; k < nl; k++)
            if (k != i && M[k][c].n) {
                rat f = M[k][c];
                for (int j = 0; j < W; j++) if (M[i][j].n) M[k][j] = sub(M[k][j], mul(f, M[i][j]));
            }
    }
    int forced = 0, half = 0, xr = -1, X = lookup("X");
    for (int i = 0; i < nl; i++) {
        if (pivcol[i] < 0) continue;
        int others = 0;
        for (int j = 0; j < nnames; j++) others += j != pivcol[i] && M[i][j].n != 0;
        if (others) continue;
        forced++;
        if (M[i][nnames].d != 1 || M[i][nnames + 1].d != 1) half++;
        if (pivcol[i] == X) xr = i;
    }
    if (verbose) printf("rank %d of %d names; %d forced, %d of them off the whole-number grid\n", rank, nnames, forced, half);
    if (xr >= 0) {
        A->p2 = M[xr][nnames].d == 1 && M[xr][nnames + 1].d == 1 ? 1 : 2;
        A->p2x = M[xr][nnames].n; A->p2y = M[xr][nnames + 1].n;
    }
    return 0;
}

int main(int argc, char **argv)
{
    FILE *f = fopen(argc > 1 ? argv[1] : "07/input.txt", "r");
    if (!f) { perror("input"); return 1; }
    answers A;
    int r = solve(f, &A, 1);
    fclose(f);
    if (r) return r;
    if (A.p1) printf("part 1: %ld,%ld\n", A.p1x, A.p1y);
    else printf("part 1: the SHOVEL cannot be placed\n");
    if (A.p2 == 1) printf("part 2: %lld,%lld\n", A.p2x, A.p2y);
    else if (A.p2 == 2) printf("part 2: X is not on whole coordinates\n");
    else printf("part 2: X is not forced\n");
    return A.p1 && A.p2 == 1 ? 0 : 1;
}
