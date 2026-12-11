/* Advent of Code 2026, Day 5 ("Rhythmic Factory"), parts 1 and 2, in plain C.
   AI-assisted (Claude), human review required.

   Start from 0, press buttons at most three times, and sum the distinct numbers on the screen
   (05/Day05/Spec.lean: `answer`, determined by `answer_spec`). Each level presses every button on every
   number of the level before; a sorted, deduplicated array keeps the numbers seen.
   Numbers are unsigned 64-bit; the input's stay below 1,000.
   Part 2: any number of presses on a four-digit screen, where a press that would go past 9999 does nothing
   (05/Day05/Part2Spec.lean: `press2`). A search from 0 over the 10,000 possible screens marks each one it
   reaches; the answer is the sum of the marked ones.

     cc -O2 -o day05 05/day05.c && ./day05 05/input.txt          # part 1: 23672, part 2: 40676585 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

enum { APP, MUL, DIV, REP, OCT, BKSP };
typedef struct { int kind; uint64_t a; char s[64], t[64]; } button;     /* a token is at most 63 characters */

static int parse(const char *text, button *b, int max)
{
    int n = 0;
    for (const char *p = text; (p = strchr(p, '[')) && n < max; p++) {
        char tok[64];
        const char *q = strchr(p, ']');
        if (!q || q - p - 1 >= (long)sizeof tok) break;
        memcpy(tok, p + 1, (size_t)(q - p - 1));
        tok[q - p - 1] = 0;
        button *x = &b[n++];
        memset(x, 0, sizeof *x);
        char *arrow = strstr(tok, "->");
        if (!strcmp(tok, "oct")) x->kind = OCT;
        else if (!strcmp(tok, "bksp")) x->kind = BKSP;
        else if (tok[0] == '*') { x->kind = MUL; x->a = strtoull(tok + 1, 0, 10); }
        else if (tok[0] == '/') { x->kind = DIV; x->a = strtoull(tok + 1, 0, 10); }
        else if (arrow) { x->kind = REP; *arrow = 0; strcpy(x->s, tok); strcpy(x->t, arrow + 2); }
        else { x->kind = APP; strcpy(x->s, tok); }
    }
    return n;
}

static uint64_t press(uint64_t v, const button *b)
{
    char d[96], r[22 * 63 + 1];     /* d: 20 digits and a 63-character token; r: 22 octal digits, each replaced by up to 63 */
    switch (b->kind) {
    case APP:
        if (v == 0) return strtoull(b->s, 0, 10);
        snprintf(d, sizeof d, "%llu%s", (unsigned long long)v, b->s);
        return strtoull(d, 0, 10);
    case MUL: return v * b->a;
    case DIV: return b->a ? v / b->a : 0;
    case REP: {                                     /* every occurrence, left to right */
        snprintf(d, sizeof d, "%llu", (unsigned long long)v);
        size_t m = strlen(b->s), k = 0;
        for (const char *p = d; *p;) {
            if (m && !strncmp(p, b->s, m)) { strcpy(r + k, b->t); k += strlen(b->t); p += m; }
            else r[k++] = *p++;
        }
        r[k] = 0;
        return strtoull(r, 0, 10);
    }
    case OCT:
        snprintf(d, sizeof d, "%llo", (unsigned long long)v);
        return strtoull(d, 0, 10);
    default: return v / 10;
    }
}

static int cmp(const void *x, const void *y)
{
    uint64_t a = *(const uint64_t *)x, b = *(const uint64_t *)y;
    return a < b ? -1 : a > b;
}

static size_t dedup(uint64_t *v, size_t n)
{
    qsort(v, n, sizeof *v, cmp);
    size_t k = 0;
    for (size_t i = 0; i < n; i++)
        if (k == 0 || v[i] != v[k - 1]) v[k++] = v[i];
    return k;
}

/* the sum of the distinct numbers reachable with at most `presses` presses; *count = how many */
static uint64_t solve(const button *b, int nb, int presses, size_t *count)
{
    size_t cap = 1;
    for (int i = 0; i < presses; i++) cap = cap * (size_t)nb + 1;
    uint64_t *seen = malloc(cap * 2 * sizeof *seen), *front = malloc(cap * sizeof *front), *next = malloc(cap * sizeof *next);
    size_t ns = 0, nf = 1;
    seen[ns++] = 0;
    front[0] = 0;
    for (int level = 0; level < presses; level++) {
        size_t nn = 0;
        for (size_t i = 0; i < nf; i++)
            for (int j = 0; j < nb; j++) next[nn++] = press(front[i], &b[j]);
        nn = dedup(next, nn);
        memcpy(seen + ns, next, nn * sizeof *next);
        ns = dedup(seen, ns + nn);
        uint64_t *t = front; front = next; next = t;
        nf = nn;
    }
    uint64_t sum = 0;
    for (size_t i = 0; i < ns; i++) sum += seen[i];
    *count = ns;
    free(seen); free(front); free(next);
    return sum;
}

/* part 2: the sum of the screens reachable with any number of presses; *count = how many */
static uint64_t solve2(const button *b, int nb, size_t *count)
{
    static unsigned char seen[10000];
    static uint16_t stack[10000];
    memset(seen, 0, sizeof seen);
    size_t top = 0, n = 1;
    uint64_t sum = 0;
    seen[0] = 1;
    stack[top++] = 0;
    while (top) {
        uint64_t v = stack[--top];
        for (int j = 0; j < nb; j++) {
            uint64_t w = press(v, &b[j]);
            if (w > 9999) w = v;                     /* past four digits: the press does nothing */
            if (!seen[w]) { seen[w] = 1; stack[top++] = (uint16_t)w; sum += w; n++; }
        }
    }
    *count = n;
    return sum;
}

int main(int argc, char **argv)
{
    button b[64];
    size_t count;
    int nb = parse("[9] [*9] [/2] [1->9] [oct] [bksp]", b, 64);
    if (solve(b, nb, 3, &count) != 4268 || count != 22) { printf("example: wrong\n"); return 1; }
    if (solve2(b, nb, &count) != 35332647) { printf("part 2 example: wrong\n"); return 1; }

    FILE *f = fopen(argc > 1 ? argv[1] : "05/input.txt", "r");
    if (!f) { perror("input"); return 1; }
    static char text[1 << 16];
    size_t n = fread(text, 1, sizeof text - 1, f);
    fclose(f);
    text[n] = 0;
    nb = parse(text, b, 64);
    uint64_t sum = solve(b, nb, 3, &count);
    printf("examples ok (4268, 35332647); %d buttons, %zu distinct numbers in 3 presses\n", nb, count);
    printf("part 1: %llu\n", (unsigned long long)sum);
    uint64_t sum2 = solve2(b, nb, &count);
    printf("part 2: %llu (%zu distinct numbers)\n", (unsigned long long)sum2, count);
    return 0;
}
