/* Day 11, fast versions. AI-assisted (Claude), human review required.

   The input is a straight-line program for a one-register machine: each line is  acc = acc + X  or
   acc = X - acc,  optionally guarded by  if acc < Y  or  if acc > Y.  Part 1 runs it from 2026; part 2
   counts the integers that it sends to 2026.

   Versions (part 1 / part 2):
     ref   strtoll parse into an array; part 1 runs it; part 2 runs it backwards on sorted interval lists,
           both pieces of every line qsorted and joined (11/day11.c's method)
     v1    a hand parser (fixed line shapes, digits by a loop); part 1 fused with the parse; part 2 the same
           backward pass without sorting: the guard's threshold separates the two pieces (the skipped part
           lies on one side, the undone part on the other), so the new list is one piece then the other,
           each copied in order (the undone part reversed for acc = X - acc), joined only where they meet
     v2    part 2 without lists: the set of accumulators is a tree of pieces of earlier sets, each piece
           seen through a map v -> +-v + t. An unguarded line only changes the root's map; a guarded line
           cuts the tree twice at the threshold (one path down each time, sharing every untouched subtree)
           and makes one new node. Lengths are kept in the nodes, so the count is the root's. A few
           thousand nodes instead of a million interval copies
     v3    v2 with the numbers parsed 8 digits at a time (SWAR: one 64-bit load, a mask for the digits and
           three multiply-adds), and part 1 likewise. Rejected: 7% slower on the M2 (most numbers are short)
     v4    the tree's nodes keep their children's hulls, and a cut walks down one path in a loop
     v5    v4 with each node's own hull stored too, child maps side by side; 0.65x v2 on the M2
     v6    v5 with a line's two cuts walked down together while they share a path. Rejected: the two
           thresholds' paths part early on this input, and the bookkeeping costs more than it saves
     v7    v5 with numbers parsed two digits per step (the multiply-add chain is half as long): part 1
           0.78x, part 2 0.98x v5 on the M2
     v8    four digits per step. Rejected: 1.10x v7 on part 1 (the extra tests cost more than the shorter
           chain saves)

   Build:  cc -O3 -march=native -o day11_fast day11_fast.c && ./day11_fast INPUT [calls]
*/
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t i64;
typedef uint64_t u64;
typedef int32_t i32;

static const char *TEXT;
static size_t TLEN;

#define MAXL 4096
typedef struct { i64 x, y; int sub; int cmp; } Ins;   /* cmp: 0 none, 1 '<', 2 '>' */
static Ins P[MAXL];
static int NL;

/* ------------------------------------------------------------------------------------------- parsing */

static void parse_ref(void) {
    const char *p = TEXT, *end = TEXT + TLEN;
    NL = 0;
    while (p < end) {
        const char *e = memchr(p, '\n', (size_t)(end - p));
        if (!e) e = end;
        if (e > p) {
            Ins *in = &P[NL++];
            char *q;
            const char *s = p + 6;
            if (*s == 'a') { in->sub = 0; in->x = strtoll(s + 6, &q, 10); }
            else { in->sub = 1; in->x = strtoll(s, &q, 10); q += 6; }
            in->cmp = 0; in->y = 0;
            if (q < e && *q == ' ') { in->cmp = q[8] == '<' ? 1 : 2; in->y = strtoll(q + 10, NULL, 10); }
        }
        p = e + 1;
    }
}

static inline const char *num(const char *p, i64 *out) {
    int neg = *p == '-';
    p += neg;
    i64 v = 0;
    while ((unsigned)(*p - '0') < 10) v = v * 10 + (*p++ - '0');
    *out = neg ? -v : v;
    return p;
}

/* two digits per step: halves the multiply-add chain */
static inline const char *num2(const char *p, i64 *out) {
    int neg = *p == '-';
    p += neg;
    i64 v = 0;
    for (;;) {
        unsigned d0 = (unsigned)(p[0] - '0'), d1 = (unsigned)(p[1] - '0');
        if (d0 >= 10) break;
        if (d1 >= 10) { v = v * 10 + d0; p++; break; }
        v = v * 100 + (d0 * 10 + d1);
        p += 2;
    }
    *out = neg ? -v : v;
    return p;
}

/* four digits per step while there are four, then two, then one */
static inline const char *num4(const char *p, i64 *out) {
    int neg = *p == '-';
    p += neg;
    i64 v = 0;
    for (;;) {
        unsigned d0 = (unsigned)(p[0] - '0'), d1 = (unsigned)(p[1] - '0'), d2 = (unsigned)(p[2] - '0'), d3 = (unsigned)(p[3] - '0');
        if (d0 < 10 && d1 < 10 && d2 < 10 && d3 < 10) {
            v = v * 10000 + (d0 * 1000 + d1 * 100 + d2 * 10 + d3);
            p += 4;
            continue;
        }
        if (d0 >= 10) break;
        if (d1 >= 10) { v = v * 10 + d0; p += 1; break; }
        if (d2 >= 10) { v = v * 100 + (d0 * 10 + d1); p += 2; break; }
        v = v * 1000 + (d0 * 100 + d1 * 10 + d2); p += 3;
        break;
    }
    *out = neg ? -v : v;
    return p;
}

/* up to 8 digits at once: the digits of w (little-endian) before the first non-digit */
static inline const char *num8(const char *p, i64 *out) {
    int neg = *p == '-';
    p += neg;
    u64 v = 0;
    for (;;) {
        u64 w;
        memcpy(&w, p, 8);
        u64 d = w - 0x3030303030303030ull;
        /* a byte is a digit iff (byte - '0') < 10: test the high nibble of (d + 0x76) and of d */
        u64 nd = (d | (d + 0x7676767676767676ull)) & 0x8080808080808080ull;
        if (nd == 0) {
            /* eight digits */
            d = (d * 10 + (d >> 8)) & 0x00ff00ff00ff00ffull;
            d = (d * 100 + (d >> 16)) & 0x0000ffff0000ffffull;
            d = (d * 10000 + (d >> 32)) & 0xffffffffull;
            v = v * 100000000ull + d;
            p += 8;
            continue;
        }
        int k = __builtin_ctzll(nd) >> 3;         /* digits before the first non-digit */
        if (k) {
            d <<= 8 * (8 - k);                    /* the k digits, left in the high bytes */
            d = (d * 10 + (d >> 8)) & 0x00ff00ff00ff00ffull;
            d = (d * 100 + (d >> 16)) & 0x0000ffff0000ffffull;
            d = (d * 10000 + (d >> 32)) & 0xffffffffull;
            static const u64 pw[9] = { 1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000 };
            v = v * pw[k] + d;
            p += k;
        }
        break;
    }
    *out = neg ? -(i64)v : (i64)v;
    return p;
}

#define PARSE_LOOP(NUM, BODY)                                                       \
    const char *p = TEXT, *end = TEXT + TLEN;                                       \
    while (p < end) {                                                               \
        if (*p == '\n') { p++; continue; }                                          \
        i64 x, y = 0; int sub, cmp = 0;                                             \
        p += 6;                                                                     \
        if (*p == 'a') { sub = 0; p = NUM(p + 6, &x); }                             \
        else { sub = 1; p = NUM(p, &x); p += 6; }                                   \
        if (*p == ' ') { cmp = p[8] == '<' ? 1 : 2; p = NUM(p + 10, &y); }          \
        p++;                                                                        \
        BODY                                                                        \
    }

static void parse_v1(void) { NL = 0; PARSE_LOOP(num, { Ins *in = &P[NL++]; in->x = x; in->y = y; in->sub = sub; in->cmp = cmp; }) }
static void parse_v7(void) { NL = 0; PARSE_LOOP(num2, { Ins *in = &P[NL++]; in->x = x; in->y = y; in->sub = sub; in->cmp = cmp; }) }
static void parse_v8(void) { NL = 0; PARSE_LOOP(num4, { Ins *in = &P[NL++]; in->x = x; in->y = y; in->sub = sub; in->cmp = cmp; }) }
static void parse_v3(void) { NL = 0; PARSE_LOOP(num8, { Ins *in = &P[NL++]; in->x = x; in->y = y; in->sub = sub; in->cmp = cmp; }) }

/* ------------------------------------------------------------------------------------------- part 1 */

static inline i64 step(i64 a, i64 x, i64 y, int sub, int cmp) {
    int run = cmp == 0 || (cmp == 1 ? a < y : a > y);
    i64 r = sub ? x - a : a + x;
    return run ? r : a;
}

static i64 p1_ref(void) {
    parse_ref();
    i64 a = 2026;
    for (int i = 0; i < NL; i++) a = step(a, P[i].x, P[i].y, P[i].sub, P[i].cmp);
    return a;
}

static i64 p1_v1(void) { i64 a = 2026; PARSE_LOOP(num, { a = step(a, x, y, sub, cmp); }) return a; }
static i64 p1_v7(void) { i64 a = 2026; PARSE_LOOP(num2, { a = step(a, x, y, sub, cmp); }) return a; }
static i64 p1_v8(void) { i64 a = 2026; PARSE_LOOP(num4, { a = step(a, x, y, sub, cmp); }) return a; }
static i64 p1_v3(void) { i64 a = 2026; PARSE_LOOP(num8, { a = step(a, x, y, sub, cmp); }) return a; }

/* ------------------------------------------------------------------------------------------- part 2, lists */

typedef struct { i64 lo, hi; } Iv;
static Iv *A, *B;
static size_t CAP;

static void ensure(size_t n) {
    if (n <= CAP) return;
    while (CAP < n) CAP = CAP ? 2 * CAP : (1u << 16);
    A = realloc(A, CAP * sizeof *A);
    B = realloc(B, CAP * sizeof *B);
    if (!A || !B) { fprintf(stderr, "out of memory\n"); exit(1); }
}

static int bylo(const void *a, const void *b) {
    i64 x = ((const Iv *)a)->lo, y = ((const Iv *)b)->lo;
    return (x > y) - (x < y);
}

static i64 p2_ref(void) {
    parse_ref();
    size_t n = 1;
    ensure(2);
    A[0] = (Iv){ 2026, 2026 };
    for (int i = NL - 1; i >= 0; i--) {
        const Ins *in = &P[i];
        ensure(2 * n + 2);
        size_t m = 0;
        for (size_t k = 0; k < n; k++) {
            i64 lo = A[k].lo, hi = A[k].hi;
            i64 blo = in->sub ? in->x - hi : lo - in->x, bhi = in->sub ? in->x - lo : hi - in->x;
            if (in->cmp == 1) {
                if (bhi > in->y - 1) bhi = in->y - 1;
                if (blo <= bhi) B[m++] = (Iv){ blo, bhi };
                if (lo < in->y) lo = in->y;
                if (lo <= hi) B[m++] = (Iv){ lo, hi };
            } else if (in->cmp == 2) {
                if (blo < in->y + 1) blo = in->y + 1;
                if (blo <= bhi) B[m++] = (Iv){ blo, bhi };
                if (hi > in->y) hi = in->y;
                if (lo <= hi) B[m++] = (Iv){ lo, hi };
            } else B[m++] = (Iv){ blo, bhi };
        }
        qsort(B, m, sizeof *B, bylo);
        size_t w = 0;
        for (size_t k = 0; k < m; k++) {
            if (w && B[k].lo <= B[w - 1].hi + 1) { if (B[k].hi > B[w - 1].hi) B[w - 1].hi = B[k].hi; }
            else B[w++] = B[k];
        }
        Iv *t = A; A = B; B = t; n = w;
    }
    i64 c = 0;
    for (size_t k = 0; k < n; k++) c += A[k].hi - A[k].lo + 1;
    return c;
}

/* append an interval to B, joining it with the last one if they touch */
static inline void put(size_t *m, i64 lo, i64 hi) {
    if (lo > hi) return;
    if (*m && lo <= B[*m - 1].hi + 1) { if (hi > B[*m - 1].hi) B[*m - 1].hi = hi; return; }
    B[(*m)++] = (Iv){ lo, hi };
}

static i64 p2_v1(void) {
    parse_v1();
    size_t n = 1;
    ensure(2);
    A[0] = (Iv){ 2026, 2026 };
    for (int i = NL - 1; i >= 0; i--) {
        const Ins *in = &P[i];
        i64 x = in->x, y = in->y;
        ensure(2 * n + 2);
        size_t m = 0;
        if (in->cmp == 0) {                       /* every number moves: shift, or flip and reverse */
            if (in->sub) for (size_t k = 0; k < n; k++) B[k] = (Iv){ x - A[n - 1 - k].hi, x - A[n - 1 - k].lo };
            else for (size_t k = 0; k < n; k++) B[k] = (Iv){ A[k].lo - x, A[k].hi - x };
            m = n;
        } else if (in->cmp == 1) {                /* runs below y: undone part below y, skipped part from y up */
            if (in->sub) for (size_t k = n; k-- > 0;) put(&m, x - A[k].hi, x - A[k].lo < y - 1 ? x - A[k].lo : y - 1);
            else for (size_t k = 0; k < n; k++) put(&m, A[k].lo - x, A[k].hi - x < y - 1 ? A[k].hi - x : y - 1);
            for (size_t k = 0; k < n; k++) if (A[k].hi >= y) put(&m, A[k].lo > y ? A[k].lo : y, A[k].hi);
        } else {                                  /* runs above y: skipped part up to y, undone part above y */
            for (size_t k = 0; k < n && A[k].lo <= y; k++) put(&m, A[k].lo, A[k].hi < y ? A[k].hi : y);
            if (in->sub) for (size_t k = n; k-- > 0;) put(&m, x - A[k].hi > y + 1 ? x - A[k].hi : y + 1, x - A[k].lo);
            else for (size_t k = 0; k < n; k++) put(&m, A[k].lo - x > y + 1 ? A[k].lo - x : y + 1, A[k].hi - x);
        }
        Iv *t = A; A = B; B = t; n = m;
    }
    i64 c = 0;
    for (size_t k = 0; k < n; k++) c += A[k].hi - A[k].lo + 1;
    return c;
}

/* ------------------------------------------------------------------------------------------- part 2, tree */

typedef struct { i64 s, t; } Map;                 /* v -> s*v + t, s = +1 or -1 */
static inline Map after(Map f, Map g) { return (Map){ f.s * g.s, f.s * g.t + f.t }; }   /* f(g(v)) */
static const Map ID = { 1, 0 };

typedef struct { i64 lo, hi, cnt; int a, b; Map fa, fb; } Node;   /* a < 0: a leaf [lo, hi] */
#define MAXN (1 << 20)
static Node *T;
static int NN;

static int leaf(i64 lo, i64 hi) {
    if (NN == MAXN) { fprintf(stderr, "out of nodes\n"); exit(1); }
    T[NN] = (Node){ lo, hi, hi - lo + 1, -1, -1, ID, ID };
    return NN++;
}

/* the hull of node n seen through f */
static inline void hull(int n, Map f, i64 *lo, i64 *hi) {
    if (f.s > 0) { *lo = T[n].lo + f.t; *hi = T[n].hi + f.t; }
    else { *lo = f.t - T[n].hi; *hi = f.t - T[n].lo; }
}

static int join(int a, Map fa, int b, Map fb) {
    if (NN == MAXN) { fprintf(stderr, "out of nodes\n"); exit(1); }
    i64 l1, h1, l2, h2;
    hull(a, fa, &l1, &h1);
    hull(b, fb, &l2, &h2);
    T[NN] = (Node){ l1 < l2 ? l1 : l2, h1 > h2 ? h1 : h2, T[a].cnt + T[b].cnt, a, b, fa, fb };
    return NN++;
}

/* keep the values v <= c (le) or v >= c (!le) of node n; the result is node *r seen through *f (r < 0: empty) */
static void cut(int n, i64 c, int le, int *r, Map *f) {
    const Node *d = &T[n];
    if (le ? d->hi <= c : d->lo >= c) { *r = n; *f = ID; return; }
    if (le ? d->lo > c : d->hi < c) { *r = -1; return; }
    if (d->a < 0) { *r = le ? leaf(d->lo, c) : leaf(c, d->hi); *f = ID; return; }
    int a = d->a, b = d->b;
    Map fa = d->fa, fb = d->fb;
    int ra, rb;
    Map ga, gb;
    /* s*u + t <= c  <=>  u <= c - t (s = 1)  or  u >= t - c (s = -1) */
    cut(a, fa.s * (c - fa.t), fa.s > 0 ? le : !le, &ra, &ga);
    cut(b, fb.s * (c - fb.t), fb.s > 0 ? le : !le, &rb, &gb);
    if (ra < 0) { *r = rb; if (rb >= 0) *f = after(fb, gb); return; }
    if (rb < 0) { *r = ra; *f = after(fa, ga); return; }
    if (ra == a && rb == b) { *r = n; *f = ID; return; }
    *r = join(ra, after(fa, ga), rb, after(fb, gb));
    *f = ID;
}

static i64 back_tree(void) {
    if (!T) T = malloc(MAXN * sizeof *T);
    NN = 0;
    int root = leaf(2026, 2026);
    Map F = ID;                                   /* actual value = F(root's value) */
    for (int i = NL - 1; i >= 0; i--) {
        const Ins *in = &P[i];
        Map G = in->sub ? (Map){ -1, in->x } : (Map){ 1, -in->x };   /* the operation undone */
        if (in->cmp == 0) { F = after(G, F); continue; }
        /* guard holds on H: v <= y-1 (<) or v >= y+1 (>); fails on the rest */
        i64 ch = in->cmp == 1 ? in->y - 1 : in->y + 1, cn = in->y;
        int leh = in->cmp == 1;
        Map Pm = after(G, F);
        int r1, r2;
        Map g1, g2;
        cut(root, Pm.s * (ch - Pm.t), Pm.s > 0 ? leh : !leh, &r1, &g1);   /* undone part, in H */
        cut(root, F.s * (cn - F.t), F.s > 0 ? !leh : leh, &r2, &g2);      /* skipped part, outside H */
        if (r1 < 0 && r2 < 0) return 0;
        if (r1 < 0) { root = r2; F = after(F, g2); }
        else if (r2 < 0) { root = r1; F = after(Pm, g1); }
        else { root = join(r1, after(Pm, g1), r2, after(F, g2)); F = ID; }
    }
    return T[root].cnt;
}

static i64 p2_v2(void) { parse_v1(); return back_tree(); }
static i64 p2_v3(void) { parse_v3(); return back_tree(); }


/* ------------------------------------------------------------------------------------------- part 2, tree v4 */
/* v4: the same tree, but each node keeps its two children's hulls in its own coordinates, so a cut decides
   at every level which child the threshold falls in without loading the children, and walks down one path
   with a loop (a small stack) instead of recursing into both children. */

typedef struct { i64 la, ha, lb, hb; i64 ta, tb; i64 cnt; int a, b; int sa, sb; } N4;   /* a < 0: leaf [la, ha] */
#define MAXN4 (1 << 16)
static N4 U[MAXN4];
static int NU;

static inline int leaf4(i64 lo, i64 hi) {
    U[NU] = (N4){ lo, hi, lo, hi, 0, 0, hi - lo + 1, -1, -1, 1, 1 };
    return NU++;
}
static inline i64 lo4(int n) { return U[n].a < 0 ? U[n].la : (U[n].la < U[n].lb ? U[n].la : U[n].lb); }
static inline i64 hi4(int n) { return U[n].a < 0 ? U[n].ha : (U[n].ha > U[n].hb ? U[n].ha : U[n].hb); }

static inline int join4(int a, Map fa, int b, Map fb) {
    i64 l, h;
    N4 *d = &U[NU];
    l = lo4(a); h = hi4(a);
    if (fa.s > 0) { d->la = l + fa.t; d->ha = h + fa.t; } else { d->la = fa.t - h; d->ha = fa.t - l; }
    l = lo4(b); h = hi4(b);
    if (fb.s > 0) { d->lb = l + fb.t; d->hb = h + fb.t; } else { d->lb = fb.t - h; d->hb = fb.t - l; }
    d->ta = fa.t; d->tb = fb.t; d->sa = (int)fa.s; d->sb = (int)fb.s;
    d->cnt = U[a].cnt + U[b].cnt; d->a = a; d->b = b;
    return NU++;
}

/* keep v <= c (le) or v >= c (!le) of node n: result node *r seen through *f (r < 0: empty) */
static void cut4(int n, i64 c, int le, int *r, Map *f) {
    int stk[MAXL + 8], keep[MAXL + 8], sp = 0;
    int res; Map fr = ID;
    for (;;) {
        const N4 *d = &U[n];
        if (d->a < 0) {                                       /* a leaf: clip it (or keep / drop it) */
            if (le ? d->ha <= c : d->la >= c) res = n;
            else if (le ? d->la > c : d->ha < c) res = -1;
            else res = le ? leaf4(d->la, c) : leaf4(c, d->ha);
            break;
        }
        /* each child: 1 kept whole, 0 dropped, 2 the threshold falls inside */
        int ka = le ? (d->ha <= c ? 1 : d->la > c ? 0 : 2) : (d->la >= c ? 1 : d->ha < c ? 0 : 2);
        int kb = le ? (d->hb <= c ? 1 : d->lb > c ? 0 : 2) : (d->lb >= c ? 1 : d->hb < c ? 0 : 2);
        if (ka != 2 && kb != 2) {
            if (ka && kb) { res = n; break; }
            if (!ka && !kb) { res = -1; break; }
            if (ka) { res = d->a; fr = (Map){ d->sa, d->ta }; } else { res = d->b; fr = (Map){ d->sb, d->tb }; }
            break;
        }
        stk[sp] = n;
        if (ka == 2) { keep[sp++] = kb; c = d->sa * (c - d->ta); le = d->sa > 0 ? le : !le; n = d->a; }
        else { keep[sp++] = ka + 2; c = d->sb * (c - d->tb); le = d->sb > 0 ? le : !le; n = d->b; }
    }
    while (sp-- > 0) {                                        /* back up the path */
        const N4 *d = &U[stk[sp]];
        int down_b = keep[sp] >= 2, other = keep[sp] & 1;
        Map fk = down_b ? (Map){ d->sb, d->tb } : (Map){ d->sa, d->ta };
        if (res >= 0) fr = after(fk, fr);
        if (other) {
            Map fo = down_b ? (Map){ d->sa, d->ta } : (Map){ d->sb, d->tb };
            int o = down_b ? d->a : d->b;
            if (res < 0) { res = o; fr = fo; }
            else { res = join4(res, fr, o, fo); fr = ID; }
        }
    }
    *r = res; *f = fr;
}

static i64 back_tree4(void) {
    NU = 0;
    int root = leaf4(2026, 2026);
    Map F = ID;
    for (int i = NL - 1; i >= 0; i--) {
        const Ins *in = &P[i];
        Map G = in->sub ? (Map){ -1, in->x } : (Map){ 1, -in->x };
        if (in->cmp == 0) { F = after(G, F); continue; }
        if (NU > MAXN4 - 2 * (MAXL + 8)) { fprintf(stderr, "out of nodes\n"); exit(1); }
        i64 ch = in->cmp == 1 ? in->y - 1 : in->y + 1, cn = in->y;
        int leh = in->cmp == 1;
        Map Pm = after(G, F);
        int r1, r2; Map g1, g2;
        cut4(root, Pm.s * (ch - Pm.t), Pm.s > 0 ? leh : !leh, &r1, &g1);
        cut4(root, F.s * (cn - F.t), F.s > 0 ? !leh : leh, &r2, &g2);
        if (r1 < 0 && r2 < 0) return 0;
        if (r1 < 0) { root = r2; F = after(F, g2); }
        else if (r2 < 0) { root = r1; F = after(Pm, g1); }
        else { root = join4(r1, after(Pm, g1), r2, after(F, g2)); F = ID; }
    }
    return U[root].cnt;
}

static i64 p2_v4(void) { parse_v1(); return back_tree4(); }


/* ------------------------------------------------------------------------------------------- part 2, tree v5 */
/* v5: v4 with each node's own hull stored too (a join reads two numbers per child, no branches), the
   child maps kept as (sign, offset) pairs side by side, and the per-level child test done on the threshold
   alone: the children's hulls are disjoint, so the threshold lies in at most one of them. */

typedef struct { i64 lo, hi, la, ha, lb, hb, ta, tb, cnt; int a, b; i32 sa, sb; } N5;
static N5 V5[MAXN4];
static int N5n;

static inline int leaf5(i64 lo, i64 hi) {
    N5 *d = &V5[N5n];
    d->lo = d->la = d->lb = lo; d->hi = d->ha = d->hb = hi; d->cnt = hi - lo + 1; d->a = -1;
    return N5n++;
}

static inline int join5(int a, i64 sa, i64 ta, int b, i64 sb, i64 tb) {
    N5 *d = &V5[N5n];
    const N5 *x = &V5[a], *y = &V5[b];
    i64 al = sa > 0 ? x->lo + ta : ta - x->hi, ah = sa > 0 ? x->hi + ta : ta - x->lo;
    i64 bl = sb > 0 ? y->lo + tb : tb - y->hi, bh = sb > 0 ? y->hi + tb : tb - y->lo;
    d->la = al; d->ha = ah; d->lb = bl; d->hb = bh;
    d->lo = al < bl ? al : bl; d->hi = ah > bh ? ah : bh;
    d->ta = ta; d->tb = tb; d->sa = (i32)sa; d->sb = (i32)sb;
    d->cnt = x->cnt + y->cnt; d->a = a; d->b = b;
    return N5n++;
}

/* keep v <= c (le) or v >= c of node n; result: node *r seen through (*rs, *rt); r < 0: empty */
static void cut5(int n, i64 c, int le, int *r, i64 *rs, i64 *rt) {
    int stk[MAXL + 8], sp = 0;
    unsigned char how[MAXL + 8];
    int res; i64 fs = 1, ft = 0;
    for (;;) {
        const N5 *d = &V5[n];
        if (le ? d->hi <= c : d->lo >= c) { res = n; break; }
        if (le ? d->lo > c : d->hi < c) { res = -1; break; }
        if (d->a < 0) { res = le ? leaf5(d->lo, c) : leaf5(c, d->hi); break; }
        /* the threshold is inside this node's hull: inside child a, inside child b, or between them */
        int ina = d->la <= c && c <= d->ha, inb = d->lb <= c && c <= d->hb;
        if (!ina && !inb) {                               /* between: keep the child on the kept side */
            int keep_a = le ? d->ha <= c : d->la >= c;
            if (keep_a) { res = d->a; fs = d->sa; ft = d->ta; } else { res = d->b; fs = d->sb; ft = d->tb; }
            break;
        }
        stk[sp] = n;
        if (ina) {                                         /* b is kept whole iff it lies on the kept side */
            how[sp++] = (unsigned char)(le ? d->hb <= c : d->lb >= c);
            c = d->sa * (c - d->ta); le = d->sa > 0 ? le : !le; n = d->a;
        } else {
            how[sp++] = (unsigned char)(2 | (le ? d->ha <= c : d->la >= c));
            c = d->sb * (c - d->tb); le = d->sb > 0 ? le : !le; n = d->b;
        }
    }
    while (sp-- > 0) {
        const N5 *d = &V5[stk[sp]];
        int down_b = how[sp] >> 1, other = how[sp] & 1;
        i64 ks = down_b ? d->sb : d->sa, kt = down_b ? d->tb : d->ta;
        if (res >= 0) { ft = ks * ft + kt; fs = ks * fs; }
        if (other) {
            int o = down_b ? d->a : d->b;
            i64 os = down_b ? d->sa : d->sb, ot = down_b ? d->ta : d->tb;
            if (res < 0) { res = o; fs = os; ft = ot; }
            else { res = join5(res, fs, ft, o, os, ot); fs = 1; ft = 0; }
        }
    }
    *r = res; *rs = fs; *rt = ft;
}

static i64 back_tree5(void) {
    N5n = 0;
    int root = leaf5(2026, 2026);
    i64 Fs = 1, Ft = 0;                                    /* actual = Fs * v + Ft */
    for (int i = NL - 1; i >= 0; i--) {
        const Ins *in = &P[i];
        i64 gs = in->sub ? -1 : 1, gt = in->sub ? in->x : -in->x;   /* undo: v -> gs*v + gt */
        i64 Ps = gs * Fs, Pt = gs * Ft + gt;
        if (in->cmp == 0) { Fs = Ps; Ft = Pt; continue; }
        if (N5n > MAXN4 - 2 * (MAXL + 8)) { fprintf(stderr, "out of nodes\n"); exit(1); }
        i64 ch = in->cmp == 1 ? in->y - 1 : in->y + 1, cn = in->y;
        int leh = in->cmp == 1;
        int r1, r2; i64 s1, t1, s2, t2;
        cut5(root, Ps * (ch - Pt), Ps > 0 ? leh : !leh, &r1, &s1, &t1);
        cut5(root, Fs * (cn - Ft), Fs > 0 ? !leh : leh, &r2, &s2, &t2);
        if (r1 < 0 && r2 < 0) return 0;
        if (r1 < 0) { root = r2; Ft = Fs * t2 + Ft; Fs *= s2; }
        else if (r2 < 0) { root = r1; Ft = Ps * t1 + Pt; Fs = Ps * s1; }
        else { root = join5(r1, Ps * s1, Ps * t1 + Pt, r2, Fs * s2, Fs * t2 + Ft); Fs = 1; Ft = 0; }
    }
    return V5[root].cnt;
}

static i64 p2_v5(void) { parse_v1(); return back_tree5(); }


/* ------------------------------------------------------------------------------------------- part 2, tree v6 */
/* v6: v5 with a guarded line's two cuts walked down together. In the root's coordinates the two thresholds
   are the guard's threshold seen through the current map, before and after the line's operation is undone;
   for the input's folds (acc = 2c - acc if acc > c) and small shifts they are a few units apart, so the two
   paths share most of their levels. The shared levels are loaded and tested once; each result is then built
   back up along its own path. */

static inline void desc5(int n, i64 c, int le, int *stk, unsigned char *how, int *sp, int *res, i64 *fs, i64 *ft) {
    for (;;) {
        const N5 *d = &V5[n];
        if (le ? d->hi <= c : d->lo >= c) { *res = n; *fs = 1; *ft = 0; return; }
        if (le ? d->lo > c : d->hi < c) { *res = -1; return; }
        if (d->a < 0) { *res = le ? leaf5(d->lo, c) : leaf5(c, d->hi); *fs = 1; *ft = 0; return; }
        int ina = d->la <= c && c <= d->ha, inb = d->lb <= c && c <= d->hb;
        if (!ina && !inb) {
            int keep_a = le ? d->ha <= c : d->la >= c;
            if (keep_a) { *res = d->a; *fs = d->sa; *ft = d->ta; } else { *res = d->b; *fs = d->sb; *ft = d->tb; }
            return;
        }
        stk[*sp] = n;
        if (ina) {
            how[(*sp)++] = (unsigned char)(le ? d->hb <= c : d->lb >= c);
            c = d->sa * (c - d->ta); le = d->sa > 0 ? le : !le; n = d->a;
        } else {
            how[(*sp)++] = (unsigned char)(2 | (le ? d->ha <= c : d->la >= c));
            c = d->sb * (c - d->tb); le = d->sb > 0 ? le : !le; n = d->b;
        }
    }
}

static inline void unw5(const int *stk, const unsigned char *how, int sp, int *pres, i64 *pfs, i64 *pft) {
    int res = *pres; i64 fs = *pfs, ft = *pft;
    while (sp-- > 0) {
        const N5 *d = &V5[stk[sp]];
        int down_b = how[sp] >> 1, other = how[sp] & 1;
        i64 ks = down_b ? d->sb : d->sa, kt = down_b ? d->tb : d->ta;
        if (res >= 0) { ft = ks * ft + kt; fs = ks * fs; }
        if (other) {
            int o = down_b ? d->a : d->b;
            i64 os = down_b ? d->sa : d->sb, ot = down_b ? d->ta : d->tb;
            if (res < 0) { res = o; fs = os; ft = ot; }
            else { res = join5(res, fs, ft, o, os, ot); fs = 1; ft = 0; }
        }
    }
    *pres = res; *pfs = fs; *pft = ft;
}

static void cut6(int n, i64 c1, int le1, i64 c2, int le2, int *r1, i64 *s1, i64 *t1, int *r2, i64 *s2, i64 *t2) {
    int stk[MAXL + 8], sp = 0, tk[MAXL + 8], tp;
    unsigned char h1[MAXL + 8], h2[MAXL + 8], th[MAXL + 8];
    for (;;) {                                         /* shared levels: both thresholds inside the same child */
        const N5 *d = &V5[n];
        if (d->a < 0) break;
        int a1 = d->la <= c1 && c1 <= d->ha, b1 = d->lb <= c1 && c1 <= d->hb;
        int a2 = d->la <= c2 && c2 <= d->ha, b2 = d->lb <= c2 && c2 <= d->hb;
        if (le1 ? d->hi <= c1 : d->lo >= c1) break;    /* a whole node for either: stop sharing */
        if (le2 ? d->hi <= c2 : d->lo >= c2) break;
        if (a1 && a2) {
            stk[sp] = n;
            h1[sp] = (unsigned char)(le1 ? d->hb <= c1 : d->lb >= c1);
            h2[sp++] = (unsigned char)(le2 ? d->hb <= c2 : d->lb >= c2);
            c1 = d->sa * (c1 - d->ta); le1 = d->sa > 0 ? le1 : !le1;
            c2 = d->sa * (c2 - d->ta); le2 = d->sa > 0 ? le2 : !le2;
            n = d->a;
        } else if (b1 && b2) {
            stk[sp] = n;
            h1[sp] = (unsigned char)(2 | (le1 ? d->ha <= c1 : d->la >= c1));
            h2[sp++] = (unsigned char)(2 | (le2 ? d->ha <= c2 : d->la >= c2));
            c1 = d->sb * (c1 - d->tb); le1 = d->sb > 0 ? le1 : !le1;
            c2 = d->sb * (c2 - d->tb); le2 = d->sb > 0 ? le2 : !le2;
            n = d->b;
        } else break;
    }
    tp = 0; desc5(n, c1, le1, tk, th, &tp, r1, s1, t1); unw5(tk, th, tp, r1, s1, t1); unw5(stk, h1, sp, r1, s1, t1);
    tp = 0; desc5(n, c2, le2, tk, th, &tp, r2, s2, t2); unw5(tk, th, tp, r2, s2, t2); unw5(stk, h2, sp, r2, s2, t2);
}

static i64 back_tree6(void) {
    N5n = 0;
    int root = leaf5(2026, 2026);
    i64 Fs = 1, Ft = 0;
    for (int i = NL - 1; i >= 0; i--) {
        const Ins *in = &P[i];
        i64 gs = in->sub ? -1 : 1, gt = in->sub ? in->x : -in->x;
        i64 Ps = gs * Fs, Pt = gs * Ft + gt;
        if (in->cmp == 0) { Fs = Ps; Ft = Pt; continue; }
        if (N5n > MAXN4 - 4 * (MAXL + 8)) { fprintf(stderr, "out of nodes\n"); exit(1); }
        i64 ch = in->cmp == 1 ? in->y - 1 : in->y + 1, cn = in->y;
        int leh = in->cmp == 1;
        int r1, r2; i64 s1 = 1, t1 = 0, s2 = 1, t2 = 0;
        cut6(root, Ps * (ch - Pt), Ps > 0 ? leh : !leh, Fs * (cn - Ft), Fs > 0 ? !leh : leh, &r1, &s1, &t1, &r2, &s2, &t2);
        if (r1 < 0 && r2 < 0) return 0;
        if (r1 < 0) { root = r2; Ft = Fs * t2 + Ft; Fs *= s2; }
        else if (r2 < 0) { root = r1; Ft = Ps * t1 + Pt; Fs = Ps * s1; }
        else { root = join5(r1, Ps * s1, Ps * t1 + Pt, r2, Fs * s2, Fs * t2 + Ft); Fs = 1; Ft = 0; }
    }
    return V5[root].cnt;
}

static i64 p2_v6(void) { parse_v1(); return back_tree6(); }
static i64 p2_v7(void) { parse_v7(); return back_tree5(); }
static i64 p2_v8(void) { parse_v8(); return back_tree5(); }

/* ------------------------------------------------------------------------------------------- driver */

#ifndef DAY11_NO_MAIN
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

typedef struct { const char *name; i64 (*p1)(void); i64 (*p2)(void); } Ver;
static const Ver VERS[] = { { "ref", p1_ref, p2_ref }, { "v1", p1_v1, p2_v1 }, { "v2", p1_v1, p2_v2 }, { "v3", p1_v3, p2_v3 }, { "v4", p1_v1, p2_v4 }, { "v5", p1_v1, p2_v5 }, { "v6", p1_v1, p2_v6 }, { "v7", p1_v7, p2_v7 }, { "v8", p1_v8, p2_v8 } };
#define NV ((int)(sizeof VERS / sizeof VERS[0]))

static char *load(const char *path, size_t *n) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(1); }
    fseek(f, 0, SEEK_END); long len = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = aligned_alloc(64, ((size_t)len + 64 + 1024 + 63) / 64 * 64 + 64);
    memset(buf, 0, ((size_t)len + 64 + 1024 + 63) / 64 * 64 + 64);
    if (fread(buf + 64, 1, (size_t)len, f) != (size_t)len) { perror(path); exit(1); }
    fclose(f);
    *n = (size_t)len;
    return buf + 64;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s INPUT [calls] [more inputs...]\n", argv[0]); return 2; }
    int calls = argc > 2 ? atoi(argv[2]) : 200;
    const char *only = getenv("D11_ONLY");
#ifdef D11_ONLY_BUILD
    if (!only) only = D11_ONLY_BUILD;
#endif
    int ok = 1;
    for (int f = 1; f < argc; f++) {
        if (f == 2) continue;
        size_t n; const char *t = load(argv[f], &n);
        TEXT = t; TLEN = n;
        i64 r1 = p1_ref(), r2 = p2_ref();
        for (int v = 1; v < NV; v++) {
            TEXT = t; TLEN = n;
            if (VERS[v].p1() != r1 || VERS[v].p2() != r2) {
                printf("MISMATCH %s on %s\n", VERS[v].name, argv[f]); ok = 0;
            }
        }
        if (f == 1) printf("%s: part 1 %lld, part 2 %lld\n", argv[f], (long long)r1, (long long)r2);
    }
    if (ok) printf("all versions agree on the input and the extra files\n");
    size_t n; const char *t = load(argv[1], &n);
    for (int v = 0; v < NV && calls > 0; v++) {
        if (only && strcmp(only, VERS[v].name)) continue;
        int c = v == 0 ? (calls + 199) / 200 : v == 1 ? (calls + 9) / 10 : calls;
        double best1 = 1e9, best2 = 1e9;
        for (int rep = 0; rep < 5; rep++) {
            double s = now(); volatile i64 sink = 0;
            for (int k = 0; k < c; k++) { TEXT = t; TLEN = n; sink += VERS[v].p1(); }
            double e = (now() - s) / c; if (e < best1) best1 = e;
            s = now();
            for (int k = 0; k < c; k++) { TEXT = t; TLEN = n; sink += VERS[v].p2(); }
            e = (now() - s) / c; if (e < best2) best2 = e;
            (void)sink;
        }
        if (only) printf("part 1 us  %.3f\npart 2 us  %.3f\n", best1 * 1e6, best2 * 1e6);
        else printf("%-4s part 1 %10.2f us   part 2 %10.2f us\n", VERS[v].name, best1 * 1e6, best2 * 1e6);
    }
    return !ok;
}
#endif
