/* Advent of Code 2026, Day 3 ("Foggy Forest"), parts 1 and 2: a straightforward C solution.
   AI-assisted (Claude), human review required.

   The map is a grid of trees (#) and ground (.).
   Part 1: count the grid-aligned squares with a tree on each of their four corners: top-left
   (r, c), side d >= 1, corners (r, c), (r, c+d), (r+d, c), (r+d, c+d).
   Part 2: count the squares at any rotation. A square is a corner p = (r, c) and an edge
   v = (a, b) != 0 (rows, columns); its corners are p, p + v, p + v + (-b, a), p + (-b, a). Each
   square has four such descriptions (one per starting corner); exactly one has a > 0 and b >= 0
   (03/Day03/Part2.lean, canonical_exists and canonical_unique), and that is the one counted.

   Build and run:   cc -O2 -o day03 03/day03.c && ./day03 03/input.txt
   Prints part 1 and part 2 on two lines.
   With no argument it reads input.txt; "-" reads standard input. Rows end with '\n' (a final
   newline is optional, '\r' and blank lines are ignored); any character other than # and . is an
   error, and so are rows of different lengths.

   Part 1 checks every (d, r, c) once, in the order of the Lean specification's list
   (03/Day03/Spec.lean, `squares`): 2.8 million corner tests for the 141 x 141 input. Part 2 tries
   every canonical edge (a, b) from every tree: about 1,466 trees x 10,000 edges. Before reading
   the input it checks the puzzle's examples for both parts. */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 1024

static char grid[MAXN][MAXN];   /* 1 = tree */
static int H, W;

/* Read a map from text. Returns 0 on success, -1 (with a message) on bad input. */
static int parse(const char *text)
{
    int r = 0, c = 0;
    H = W = 0;
    for (const char *p = text; ; p++) {
        if (*p == '\r')
            continue;
        if (*p == '\n' || *p == '\0') {
            if (c > 0) {
                if (W == 0)
                    W = c;
                else if (c != W) {
                    fprintf(stderr, "row %d has %d columns, expected %d\n", r + 1, c, W);
                    return -1;
                }
                r++;
                c = 0;
            }
            if (*p == '\0')
                break;
            continue;
        }
        if (*p != '#' && *p != '.') {
            fprintf(stderr, "unexpected character '%c' in row %d\n", *p, r + 1);
            return -1;
        }
        if (r >= MAXN || c >= MAXN) {
            fprintf(stderr, "map larger than %d x %d\n", MAXN, MAXN);
            return -1;
        }
        grid[r][c++] = (*p == '#');
    }
    H = r;
    return 0;
}

/* Number of squares with a tree on all four corners. */
static long long count_squares(void)
{
    long long n = 0;
    for (int d = 1; d < W; d++)
        for (int r = 0; r + d < H; r++)
            for (int c = 0; c + d < W; c++)
                if (grid[r][c] && grid[r][c + d] && grid[r + d][c] && grid[r + d][c + d])
                    n++;
    return n;
}

/* Is there a tree at (r, c)? None off the map. */
static int tree(int r, int c)
{
    return r >= 0 && r < H && c >= 0 && c < W && grid[r][c];
}

/* Number of squares at any rotation: corner (r, c), edge (a, b) with a > 0 and b >= 0. */
static long long count_rotated(void)
{
    long long n = 0;
    for (int r = 0; r < H; r++)
        for (int c = 0; c < W; c++) {
            if (!grid[r][c])
                continue;
            for (int a = 1; a < H; a++)
                for (int b = 0; a + b < H && a + b < W; b++)
                    if (tree(r + a, c + b) && tree(r + a - b, c + b + a) && tree(r - b, c + a))
                        n++;
        }
    return n;
}

/* The puzzle's examples (rows separated by '\n') and their counts; -1: not given for that part. */
static const struct { const char *map; long long squares, rotated; } EXAMPLES[] = {
    /* part 1 */
    { "#...#\n.....\n.....\n.....\n#...#", 1, 1 },
    { ".#..#\n.....\n.....\n.#..#\n.....", 1, -1 },
    { ".....\n.....\n.##..\n.##..\n.....", 1, -1 },
    { "#.###\n.##.#\n##.##\n.#.#.\n.##.#", 1, 5 },
    { "#..#\n.##.\n.##.\n#..#", 2, -1 },
    { "#...#\n.....\n..#.#\n.....\n#.#.#", 2, -1 },
    { "#...#..\n.......\n..#...#\n.......\n#...#..\n.......\n..#...#", 2, -1 },
    { ".##..\n.##.#\n.....\n#.##.\n..##.", 2, -1 },
    { "#.#.#\n.....\n#.#.#\n.....\n#.#.#", 5, -1 },
    { "#####\n#####\n#####\n#####\n#####", 30, -1 },
    /* part 2 */
    { ".#...\n....#\n.....\n#....\n...#.", -1, 1 },
    { "..#..\n.....\n#...#\n.....\n..#..", -1, 1 },
    { "....#..\n.......\n#......\n.......\n......#\n.......\n..#....", -1, 1 },
    { "#..#..#\n.......\n.......\n#..#..#\n.......\n.......\n#..#..#", -1, 6 },
    { "..#....\n....#..\n.#....#\n...#...\n#....#.\n..#....\n....#..", -1, 6 },
    { "#######\n#######\n#######\n#######\n#######\n#######\n#######", -1, 196 },
};

static int check_examples(void)
{
    int bad = 0;
    for (size_t i = 0; i < sizeof EXAMPLES / sizeof EXAMPLES[0]; i++) {
        if (parse(EXAMPLES[i].map) != 0
            || (EXAMPLES[i].squares >= 0 && count_squares() != EXAMPLES[i].squares)
            || (EXAMPLES[i].rotated >= 0 && count_rotated() != EXAMPLES[i].rotated)) {
            fprintf(stderr, "example %zu: expected %lld squares, %lld at any rotation\n", i + 1,
                    EXAMPLES[i].squares, EXAMPLES[i].rotated);
            bad = 1;
        }
    }
    return bad;
}

/* Read a whole file (or stdin for "-") into a NUL-terminated buffer. */
static char *read_all(const char *path)
{
    FILE *f = strcmp(path, "-") == 0 ? stdin : fopen(path, "rb");
    if (!f) {
        perror(path);
        return NULL;
    }
    size_t cap = 1 << 16, len = 0;
    char *buf = malloc(cap);
    size_t got;
    while (buf && (got = fread(buf + len, 1, cap - len - 1, f)) > 0) {
        len += got;
        if (len + 1 == cap) {
            char *nb = realloc(buf, cap *= 2);
            if (!nb) { free(buf); buf = NULL; }
            buf = nb;
        }
    }
    if (f != stdin)
        fclose(f);
    if (!buf) {
        fprintf(stderr, "out of memory\n");
        return NULL;
    }
    buf[len] = '\0';
    return buf;
}

int main(int argc, char **argv)
{
    if (check_examples() != 0)
        return 1;
    char *text = read_all(argc > 1 ? argv[1] : "input.txt");
    if (!text)
        return 1;
    if (parse(text) != 0) {
        free(text);
        return 1;
    }
    free(text);
    printf("%lld\n%lld\n", count_squares(), count_rotated());
    return 0;
}
