/* Day 12, part 2: the last star. AI-assisted (Claude), human review required.
 *
 * Part 2 asks no new question: the receiving department has plenty of Christmas magic, and you only have
 * to deliver everything else, that is, every other star of the calendar. So this program reads a list of
 * stars ("day part answer" per line; '#' starts a comment), checks that each of the 23 others (days 1-11,
 * both parts, and day 12 part 1) is there exactly once with an answer, and says whether the last one is
 * earned.
 *
 *     cc -O2 -o day12_part2 day12_part2.c && ./day12_part2 stars.txt
 */
#include <stdio.h>
#include <string.h>

int main(int argc, char **argv) {
    const char *path = argc > 1 ? argv[1] : "stars.txt";
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); return 2; }
    int seen[13][3] = {{0}};
    char line[512];
    int bad = 0, lineno = 0;
    while (fgets(line, sizeof line, f)) {
        lineno++;
        char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '#' || *p == '\n' || *p == '\0') continue;
        int day, part, n = 0;
        char ans[400];
        if (sscanf(p, "%d %d %n", &day, &part, &n) != 2 || sscanf(p + n, "%399s", ans) != 1) {
            fprintf(stderr, "%s:%d: expected \"day part answer\"\n", path, lineno);
            bad = 1;
            continue;
        }
        if (day < 1 || day > 12 || part < 1 || part > 2 || (day == 12 && part == 2)) {
            fprintf(stderr, "%s:%d: no such star to deliver: day %d part %d\n", path, lineno, day, part);
            bad = 1;
            continue;
        }
        if (seen[day][part]++) {
            fprintf(stderr, "%s:%d: day %d part %d listed twice\n", path, lineno, day, part);
            bad = 1;
        }
    }
    fclose(f);
    int have = 0;
    for (int d = 1; d <= 12; d++)
        for (int q = 1; q <= 2; q++) {
            if (d == 12 && q == 2) continue;
            if (seen[d][q]) have++;
            else printf("missing: day %d part %d\n", d, q);
        }
    printf("stars delivered: %d of 23\n", have);
    if (have == 23 && !bad) {
        printf("part 2: the last star is yours (all 24)\n");
        return 0;
    }
    printf("part 2: not yet\n");
    return 1;
}
