/* AI-assisted (Claude), human review required.
   Advent of Code 2026, Day 8 ("Word Pass").
   Part 1: grow the seed step by step until it holds the password. Step n copies the n letters that start at
   the nth letter (1-based), reversed, onto the end; when fewer than n letters are left from there, it copies
   the ones there are (as Day08/Spec.lean's List.take does).
   Part 2: the password starts 100000000000000 letters further on, too far to build the string. For a seed of
   2 letters or more every step copies all n letters, so after k steps the string has L0 + k (k + 1) / 2
   letters. A letter at position p (0-based) past the seed was written by the step n with
   L0 + tri(n - 1) <= p < L0 + tri(n), as the copy of the letter at (n - 1) + (n - 1 - j), j = p - L0 - tri(n - 1);
   jump there and repeat until p is in the seed (Day08/Spec2.lean's walk).
   Usage: day08 [input.txt]   prints "part 1: PASSWORD" and "part 2: PASSWORD" */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned long long u64;

static u64 tri(u64 k) { return k * (k + 1) / 2; }

/* the seed position whose letter is at position p (0-based) of the extension */
static u64 origin(u64 L0, u64 p)
{
    while (p >= L0) {
        u64 lo = 0, hi = 1;                           /* smallest n with L0 + tri(n) > p */
        while (L0 + tri(hi) <= p) hi *= 2;
        while (hi - lo > 1) { u64 mid = (lo + hi) / 2; if (L0 + tri(mid) > p) hi = mid; else lo = mid; }
        u64 n = hi, j = p - L0 - tri(n - 1);
        p = (n - 1) + (n - 1 - j);
    }
    return p;
}

int main(int argc, char **argv)
{
    FILE *f = fopen(argc > 1 ? argv[1] : "08/input.txt", "r");
    if (!f) { perror("input"); return 1; }
    char seed[256];
    long start, len;
    if (fscanf(f, " Seed: %255s Password start: %ld Password length: %ld", seed, &start, &len) != 3 ||
        start < 1 || len < 0) {
        fprintf(stderr, "bad input\n");
        return 1;
    }
    fclose(f);

    size_t need = (size_t)(start - 1 + len), n = strlen(seed), cap = need + 2 * n + 64;
    char *s = malloc(cap);
    if (!s) return 1;
    memcpy(s, seed, n);
    for (size_t step = 1; n < need; step++) {
        size_t from = step - 1, cnt = step;
        if (from >= n) cnt = 0;                       /* nothing from there: the step adds nothing */
        else if (from + cnt > n) cnt = n - from;
        if (cnt == 0) { fprintf(stderr, "the string stops growing at %zu letters\n", n); return 1; }
        if (n + cnt > cap) { cap = 2 * (n + cnt); s = realloc(s, cap); if (!s) return 1; }
        for (size_t i = 0; i < cnt; i++) s[n + i] = s[from + cnt - 1 - i];
        n += cnt;
    }
    printf("part 1: %.*s\n", (int)len, s + start - 1);
    free(s);

    size_t L0 = strlen(seed);
    if (L0 < 2) { fprintf(stderr, "part 2 needs a seed of 2 letters or more\n"); return 1; }
    u64 start2 = (u64)start + 100000000000000ULL;
    printf("part 2: ");
    for (long i = 0; i < len; i++) putchar(seed[origin(L0, start2 - 1 + (u64)i)]);
    putchar('\n');
    return 0;
}
