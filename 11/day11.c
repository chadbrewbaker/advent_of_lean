/* Advent of Code 2026, Day 11, parts 1 and 2. AI-assisted (Claude), human review required.
 *
 * The program has one register, the accumulator, and two instructions, each with an optional guard:
 *     acc = acc + X     [if acc < Y | if acc > Y]
 *     acc = X - acc     [if acc < Y | if acc > Y]
 * A guarded line runs only when its guard holds; every line runs once, top to bottom.
 *
 * Part 1: run the program forwards from item 2026 (or the number given after the file name).
 *
 * Part 2: count every integer x (location IDs may be negative) that the program sends to 2026. Run the
 * program backwards on sets of integers kept as sorted lists of disjoint intervals. Where its guard holds a
 * line maps x to x + X or X - x, one to one; where the guard fails it leaves x alone. So the accumulators
 * a line sends into [lo, hi] are the operation undone ([lo-X, hi-X] or [X-hi, X-lo]) clipped to where the
 * guard holds, plus [lo, hi] clipped to where it fails. Starting from [2026, 2026] at the last line and
 * walking up, the list at the top is every ID; the answer is the sum of the interval lengths. (Day11/Pre.lean
 * proves this method right and the kernel runs it on the input.) The ID count is enormous, but the list of
 * intervals stays small enough: 127,154 at the top for the puzzle input.
 *
 * Arithmetic is 64-bit and checked: the program says so and stops rather than wrap.
 *
 *   cc -O2 -o day11 day11.c && ./day11 input.txt
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct { int sub; int64_t x; char cmp; int64_t y; } Instr;   /* cmp: 0, '<' or '>' */
typedef struct { int64_t lo, hi; } Ivl;

static Instr prog[100000];
static int n;

static void die(const char *msg, int line) { fprintf(stderr, "line %d: %s\n", line, msg); exit(1); }

static int64_t add(int64_t a, int64_t b, int line) {
    int64_t r;
    if (__builtin_add_overflow(a, b, &r)) die("a value leaves the 64-bit range", line);
    return r;
}
static int64_t sub(int64_t a, int64_t b, int line) {
    int64_t r;
    if (__builtin_sub_overflow(a, b, &r)) die("a value leaves the 64-bit range", line);
    return r;
}

static int parse(const char *s, int64_t *out, const char **end) {
    char *e;
    long long v = strtoll(s, &e, 10);
    if (e == s) return 0;
    *out = v; *end = e;
    return 1;
}

static void read_program(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(1); }
    char line[256];
    while (fgets(line, sizeof line, f)) {
        size_t len = strcspn(line, "\r\n");
        line[len] = 0;
        if (len == 0) continue;
        if (n == (int)(sizeof prog / sizeof prog[0])) die("too many lines", n + 1);
        Instr *in = &prog[n++];
        const char *p = line, *e;
        memset(in, 0, sizeof *in);
        if (strncmp(p, "acc = ", 6) != 0) goto bad;
        p += 6;
        if (strncmp(p, "acc + ", 6) == 0) {
            if (!parse(p + 6, &in->x, &e)) goto bad;
            p = e;
        } else {
            in->sub = 1;
            if (!parse(p, &in->x, &e) || strncmp(e, " - acc", 6) != 0) goto bad;
            p = e + 6;
        }
        if (*p) {
            if (strncmp(p, " if acc ", 8) != 0 || (p[8] != '<' && p[8] != '>') || p[9] != ' ') goto bad;
            in->cmp = p[8];
            if (!parse(p + 10, &in->y, &e) || *e) goto bad;
        }
        continue;
    bad:
        fprintf(stderr, "line %d: cannot read \"%s\"\n", n, line);
        exit(1);
    }
    fclose(f);
}

static int holds(const Instr *in, int64_t a) {
    return in->cmp == '<' ? a < in->y : in->cmp == '>' ? a > in->y : 1;
}

static int64_t run(int64_t acc) {
    for (int i = 0; i < n; i++)
        if (holds(&prog[i], acc))
            acc = prog[i].sub ? sub(prog[i].x, acc, i + 1) : add(acc, prog[i].x, i + 1);
    return acc;
}

static int by_lo(const void *a, const void *b) {
    int64_t x = ((const Ivl *)a)->lo, y = ((const Ivl *)b)->lo;
    return (x > y) - (x < y);
}

static Ivl *cur, *nxt;
static size_t ncur, cap;

static void push(Ivl v, size_t *m) {
    if (v.lo > v.hi) return;                                   /* empty */
    if (*m == cap) {
        cap = cap ? 2 * cap : 1024;
        nxt = realloc(nxt, cap * sizeof *nxt);
        cur = realloc(cur, cap * sizeof *cur);
        if (!nxt || !cur) { fprintf(stderr, "out of memory\n"); exit(1); }
    }
    nxt[(*m)++] = v;
}

/* The IDs the program sends to target, as sorted disjoint intervals in cur[0 .. ncur). */
static void preimage(int64_t target) {
    size_t m = 0;
    push((Ivl){ target, target }, &m);
    Ivl *t = cur; cur = nxt; nxt = t; ncur = m;
    for (int i = n - 1; i >= 0; i--) {
        const Instr *in = &prog[i];
        m = 0;
        for (size_t k = 0; k < ncur; k++) {
            Ivl I = cur[k], u;
            /* the operation undone ... */
            if (in->sub) u = (Ivl){ sub(in->x, I.hi, i + 1), sub(in->x, I.lo, i + 1) };
            else u = (Ivl){ sub(I.lo, in->x, i + 1), sub(I.hi, in->x, i + 1) };
            /* ... where the guard holds, and I itself where it fails */
            if (in->cmp == '<') {
                if (u.hi > in->y - 1) u.hi = in->y - 1;
                push(u, &m);
                push((Ivl){ I.lo > in->y ? I.lo : in->y, I.hi }, &m);
            } else if (in->cmp == '>') {
                if (u.lo < in->y + 1) u.lo = in->y + 1;
                push(u, &m);
                push((Ivl){ I.lo, I.hi < in->y ? I.hi : in->y }, &m);
            } else {
                push(u, &m);
            }
        }
        qsort(nxt, m, sizeof *nxt, by_lo);
        /* join intervals that overlap or touch */
        size_t w = 0;
        for (size_t k = 0; k < m; k++) {
            if (w > 0 && nxt[k].lo <= nxt[w - 1].hi + 1) {
                if (nxt[k].hi > nxt[w - 1].hi) nxt[w - 1].hi = nxt[k].hi;
            } else nxt[w++] = nxt[k];
        }
        t = cur; cur = nxt; nxt = t; ncur = w;
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s input.txt [item]\n", argv[0]); return 2; }
    read_program(argv[1]);
    int64_t item = argc > 2 ? strtoll(argv[2], NULL, 10) : 2026;
    printf("part 1: %lld   (%d lines)\n", (long long)run(item), n);

    preimage(item);
    unsigned __int128 count = 0;
    for (size_t k = 0; k < ncur; k++) count += (unsigned __int128)(cur[k].hi - cur[k].lo) + 1;
    /* spot check: both ends of every interval go to the item, and the gaps between intervals do not */
    for (size_t k = 0; k < ncur; k++) {
        if (run(cur[k].lo) != item || run(cur[k].hi) != item) { fprintf(stderr, "check failed\n"); return 1; }
        if (k + 1 < ncur && run(cur[k].hi + 1) == item) { fprintf(stderr, "check failed\n"); return 1; }
    }
    if (count > UINT64_MAX) { fprintf(stderr, "count does not fit in 64 bits\n"); return 1; }
    printf("part 2: %llu   (%zu intervals)\n", (unsigned long long)count, ncur);
    return 0;
}
