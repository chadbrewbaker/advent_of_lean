/* Advent of Code 2026, Day 4 ("Perilous Pier"), parts 1 and 2, in plain C.
   AI-assisted (Claude), human review required.

   For each barcode, the fewest instructions is the least period p >= 1 such that, in every residue class
   mod p, all readable colors agree (04/Day04/Spec.lean: `cost`, proved minimal by `cost_spec`). The answer
   is the sum over all barcodes. Part 2 joins every line into one barcode and asks for its cost
   (Day04/Part2.lean: `part2`).

     cc -O2 -o day04 04/day04.c && ./day04 04/input.txt        # part 1: 8001, part 2: 1597 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* does period p reproduce s[0..n)? */
static int fits(const char *s, int n, int p)
{
    for (int r = 0; r < p; r++) {
        char seen = 0;
        for (int i = r; i < n; i += p)
            if (s[i] != '?') {
                if (seen && s[i] != seen) return 0;
                seen = s[i];
            }
    }
    return 1;
}

static int cost(const char *s, int n)
{
    for (int p = 1; p < n; p++)
        if (fits(s, n, p)) return p;
    return n > 0 ? n : 1;            /* the whole barcode always works; an empty one costs 1 */
}

int main(int argc, char **argv)
{
    /* the puzzle's examples first (Day04/Examples.lean: ex_costs) */
    const char *ex[] = {"rgbrgbrgbr", "?rv", "o??v???y", "??bg?v??", "??b?????", "???"};
    const int want[] = {3, 2, 5, 4, 1, 1};
    for (int k = 0; k < 6; k++)
        if (cost(ex[k], (int)strlen(ex[k])) != want[k]) { printf("example %s: wrong\n", ex[k]); return 1; }

    const char *ex2 = "rro???g?g?????r???????g???yy?v?o???vb?g???y??v?or????r?o????????r??v?r";
    if (cost(ex2, (int)strlen(ex2)) != 16) { printf("part 2 example: wrong\n"); return 1; }

    /* read the whole file once */
    FILE *f = fopen(argc > 1 ? argv[1] : "04/input.txt", "rb");
    if (!f) { perror("input"); return 1; }
    fseek(f, 0, SEEK_END);
    long size = ftell(f);
    rewind(f);
    char *buf = malloc((size_t)size + 1), *all = malloc((size_t)size + 1);
    if (!buf || !all || fread(buf, 1, (size_t)size, f) != (size_t)size) { perror("read"); return 1; }
    fclose(f);
    buf[size] = '\n';

    /* part 1: each line on its own; part 2: all lines joined (newlines removed) */
    long total = 0, lines = 0;
    int joined = 0;
    for (long i = 0, start = 0; i <= size; i++) {
        if (buf[i] == '\n' || buf[i] == '\r') {
            int n = (int)(i - start);
            if (n > 0) { total += cost(buf + start, n); lines++; }
            start = i + 1;
        } else {
            all[joined++] = buf[i];
        }
    }
    printf("examples ok (16, 16); %ld barcodes, %d cells\n", lines, joined);
    printf("part 1: %ld\n", total);
    printf("part 2: %d\n", cost(all, joined));
    free(buf);
    free(all);
    return 0;
}
