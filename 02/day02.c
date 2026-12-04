/* Advent of Code 2026, Day 2 ("Fulminating Farmland"), parts 1 and 2: a straightforward C solution.
   AI-assisted (Claude), human review required.

   Waypoints repeat red, orange, yellow, green, blue, violet (roygbv). The robot starts on a red
   waypoint; each letter of the program sends it to the very next waypoint of that color.
   Part 1: the total distance of the program as given.
   Part 2: the Elves rearrange the program so that every move uses the unused instruction that moves
   the robot furthest; the total distance of the rearranged program.

   Build and run:   cc -O2 -o day02 02/day02.c && ./day02 02/input.txt
   Prints part 1 and part 2 on two lines. With no argument it reads input.txt; "-" reads standard
   input. Whitespace (the final newline) is ignored; any other character that is not one of
   r o y g b v is an error.

   Both parts move the robot literally, one waypoint at a time (steps_to). Each answer is also
   checked against a closed form proved in the Lean model:
     part 1  6 * laps + final color, laps = moves to the same or an earlier color
             (02/Day02/Algo.lean, answer_closed); and the per-letter formula of its loop;
     part 2  6 * n - maxKey, maxKey = how far back from red the furthest-back color in the program
             is (red 0, violet 1, blue 2, green 3, yellow 4, orange 5)
             (02/Day02/Part2Closed.lean, answer2_closed). */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char LETTERS[] = "roygbv";

/* Color index in the pattern roygbv, or -1 for any other character. */
static int color_index(int ch)
{
    switch (ch) {
    case 'r': return 0;
    case 'o': return 1;
    case 'y': return 2;
    case 'g': return 3;
    case 'b': return 4;
    case 'v': return 5;
    default:  return -1;
    }
}

/* Walk from a waypoint of color `from` to the very next waypoint of color `to`; return the
   number of waypoints traveled (1 to 6). */
static int steps_to(int from, int to)
{
    int pos = from, steps = 0;
    do {
        pos = (pos + 1) % 6;
        steps++;
    } while (pos != to);
    return steps;
}

/* ---- Part 1: run the program as given. ---- */

struct robot {
    int color;                  /* color index of the waypoint the robot is on */
    unsigned long long walked;  /* distance, stepping one waypoint at a time */
    unsigned long long formula; /* distance, (c + 5 - prev) % 6 + 1 per instruction */
    unsigned long long laps;    /* moves to the same or an earlier color */
    unsigned long long moves;
    unsigned long long count[6];/* instructions of each color (for part 2) */
};

static void robot_init(struct robot *r)
{
    memset(r, 0, sizeof *r);    /* on waypoint 0, which is red */
}

static void robot_move(struct robot *r, int c)
{
    r->walked += (unsigned)steps_to(r->color, c);
    r->formula += (unsigned)((c + 5 - r->color) % 6 + 1);
    if (c <= r->color)
        r->laps++;
    r->color = c;
    r->moves++;
    r->count[c]++;
}

static unsigned long long part1_closed(const struct robot *r)
{
    return 6 * r->laps + (unsigned long long)r->color;
}

/* ---- Part 2: the Elves' trick. ---- */

/* Rearrange the instructions counted in count[] by the trick and return the distance. If `out`
   is not NULL it receives the rearranged program as a string. */
static unsigned long long part2(const unsigned long long count[6], char *out)
{
    unsigned long long left[6];
    memcpy(left, count, sizeof left);
    int color = 0;              /* start on red */
    unsigned long long total = 0;
    size_t len = 0;
    for (;;) {
        int pick = -1, far = 0;
        for (int c = 0; c < 6; c++) {           /* the unused instruction that moves furthest */
            if (left[c] > 0 && steps_to(color, c) > far) {
                far = steps_to(color, c);
                pick = c;
            }
        }
        if (pick < 0)
            break;                              /* all instructions used */
        total += (unsigned)far;
        left[pick]--;
        color = pick;
        if (out)
            out[len++] = LETTERS[pick];
    }
    if (out)
        out[len] = '\0';
    return total;
}

static unsigned long long part2_closed(const unsigned long long count[6])
{
    unsigned long long n = 0;
    int max_key = 0;
    for (int c = 0; c < 6; c++) {
        n += count[c];
        if (count[c] > 0 && (6 - c) % 6 > max_key)
            max_key = (6 - c) % 6;
    }
    return 6 * n - (unsigned long long)max_key;
}

/* ---- The examples from the statement. ---- */

static void run_string(const char *prog, struct robot *r)
{
    robot_init(r);
    for (const char *p = prog; *p; p++)
        robot_move(r, color_index((unsigned char)*p));
}

static int check_examples(void)
{
    static const struct { const char *prog; unsigned long long want; } ex1[] = {
        { "obbvb", 16 }, { "roygbv", 11 }, { "vbgyor", 30 }, { "vvvvvv", 35 },
    };
    static const struct { const char *prog, *order; unsigned long long want; } ex2[] = {
        { "rybryb", "rrbbyy", 32 }, { "vrvbvg", "rvvvbg", 33 },
        { "groovyyoyo", NULL, 55 }, { "roygbvroygbvroygbv", NULL, 103 },
    };
    int ok = 1;
    struct robot r;
    char order[32];
    for (size_t i = 0; i < sizeof ex1 / sizeof ex1[0]; i++) {
        run_string(ex1[i].prog, &r);
        if (r.walked != ex1[i].want) {
            fprintf(stderr, "part 1 example %s: got %llu, expected %llu\n",
                    ex1[i].prog, r.walked, ex1[i].want);
            ok = 0;
        }
    }
    for (size_t i = 0; i < sizeof ex2 / sizeof ex2[0]; i++) {
        run_string(ex2[i].prog, &r);
        unsigned long long got = part2(r.count, order);
        if (got != ex2[i].want || (ex2[i].order && strcmp(order, ex2[i].order) != 0)) {
            fprintf(stderr, "part 2 example %s: got %s, %llu\n", ex2[i].prog, order, got);
            ok = 0;
        }
    }
    return ok;
}

/* ---- Reading the input. ---- */

/* Read the program from f one character at a time, running part 1 and counting colors.
   Returns 0, or 1 after reporting an unexpected character. */
static int read_program(FILE *f, const char *name, struct robot *r)
{
    robot_init(r);
    long offset = 0;
    int ch;
    while ((ch = fgetc(f)) != EOF) {
        int c = color_index(ch);
        if (c >= 0)
            robot_move(r, c);
        else if (ch != ' ' && ch != '\t' && ch != '\n' && ch != '\r') {
            fprintf(stderr, "%s: unexpected character 0x%02x at offset %ld\n", name, ch, offset);
            return 1;
        }
        offset++;
    }
    return 0;
}

#ifndef DAY02_NO_MAIN   /* 02/perf/bench_v0.c includes this file without main */
int main(int argc, char **argv)
{
    const char *path = argc > 1 ? argv[1] : "input.txt";

    if (!check_examples())
        return 2;

    FILE *f = strcmp(path, "-") == 0 ? stdin : fopen(path, "r");
    if (!f) {
        perror(path);
        return 1;
    }

    struct robot r;
    if (read_program(f, path, &r) != 0)
        return 1;
    if (f != stdin)
        fclose(f);

    unsigned long long p2 = part2(r.count, NULL);

    if (r.walked != r.formula || r.walked != part1_closed(&r) || p2 != part2_closed(r.count)) {
        fprintf(stderr, "internal mismatch: part 1 walked %llu, formula %llu, closed form %llu; "
                "part 2 %llu, closed form %llu\n", r.walked, r.formula, part1_closed(&r),
                p2, part2_closed(r.count));
        return 3;
    }

    printf("%llu\n%llu\n", r.walked, p2);
    fprintf(stderr, "%llu instructions (r %llu, o %llu, y %llu, g %llu, b %llu, v %llu); "
            "part 1: %llu laps, ends on %c\n", r.moves, r.count[0], r.count[1], r.count[2],
            r.count[3], r.count[4], r.count[5], r.laps, LETTERS[r.color]);
    return 0;
}
#endif
