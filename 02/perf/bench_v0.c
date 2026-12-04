/* Day 2: benchmarks of the v0 C solution (02/day02.c).
   AI-assisted (Claude), human review required.

   Build (from the repository root):
       cc -O2 -o .lake/tmp/bench_v0 02/perf/bench_v0.c
       cc -O2 -o .lake/tmp/day02 02/day02.c
   Run:
       .lake/tmp/bench_v0 02/input.txt .lake/tmp/day02
   (02/perf/run_bench.command does both, with -O2 and -O3.)

   It includes day02.c unchanged (without its main) and times, each as the minimum over 15 repeats
   of the mean over a batch that takes about 20 ms:
     solve      what main does after opening the file: read the program with fgetc (from an
                in-memory FILE made with fmemopen), part 1 and the color counts, part 2, and the
                closed-form checks
     part 1     the part 1 loop (robot_move) over the letters, from memory, no stdio
     part 2     part 2 from the color counts
     examples   the self-check of the eight examples that main runs first
     process    the whole program as a process (posix_spawn + wait), output to /dev/null; this
                includes process start-up, so it is mostly the operating system */
#define _POSIX_C_SOURCE 200809L
#define DAY02_NO_MAIN
#include "../day02.c"

#include <fcntl.h>
#include <spawn.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;

static char *buf;
static size_t len;
static unsigned long long counts[6];
static volatile unsigned long long sink;

static double now_ns(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

static void b_solve(void)
{
    FILE *f = fmemopen(buf, len, "r");
    struct robot r;
    if (!f || read_program(f, "input", &r) != 0)
        abort();
    fclose(f);
    unsigned long long p2 = part2(r.count, NULL);
    if (r.walked != r.formula || r.walked != part1_closed(&r) || p2 != part2_closed(r.count))
        abort();
    sink += r.walked + p2;
}

static void b_part1(void)
{
    struct robot r;
    robot_init(&r);
    for (size_t i = 0; i < len; i++) {
        int c = color_index((unsigned char)buf[i]);
        if (c >= 0)
            robot_move(&r, c);
    }
    sink += r.walked;
}

static void b_part2(void) { sink += part2(counts, NULL); }
static void b_examples(void) { sink += (unsigned)check_examples(); }
static void b_empty(void) { sink++; }

static double measure(void (*fn)(void))
{
    long iters = 1;
    for (;;) {                                  /* batch size: about 20 ms */
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) fn();
        if (now_ns() - t0 > 2e7 || iters > (1L << 30)) break;
        iters *= 2;
    }
    double best = 1e300;
    for (int k = 0; k < 15; k++) {
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) fn();
        double t = (now_ns() - t0) / (double)iters;
        if (t < best) best = t;
    }
    return best;
}

static int cmp_double(const void *a, const void *b)
{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

/* Whole-process time of `exe input`, stdout and stderr to /dev/null: minimum and median of n runs. */
static void measure_process(const char *exe, const char *input, int n, double *mn, double *med)
{
    double *t = malloc(sizeof *t * (size_t)n);
    char *args[] = { (char *)exe, (char *)input, NULL };
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_addopen(&fa, 1, "/dev/null", O_WRONLY, 0);
    posix_spawn_file_actions_addopen(&fa, 2, "/dev/null", O_WRONLY, 0);
    for (int i = 0; i < n; i++) {
        pid_t pid;
        int st;
        double t0 = now_ns();
        if (posix_spawn(&pid, exe, &fa, NULL, args, environ) != 0) { perror(exe); exit(1); }
        waitpid(pid, &st, 0);
        t[i] = now_ns() - t0;
        if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) { fprintf(stderr, "%s failed\n", exe); exit(1); }
    }
    posix_spawn_file_actions_destroy(&fa);
    qsort(t, (size_t)n, sizeof *t, cmp_double);
    *mn = t[0];
    *med = t[n / 2];
    free(t);
}

int main(int argc, char **argv)
{
    const char *path = argc > 1 ? argv[1] : "02/input.txt";
    const char *exe = argc > 2 ? argv[2] : NULL;

    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); return 1; }
    buf = malloc(1 << 20);
    len = fread(buf, 1, 1 << 20, f);
    fclose(f);

    if (!check_examples()) return 2;
    struct robot r;
    FILE *m = fmemopen(buf, len, "r");
    if (read_program(m, path, &r) != 0) return 1;
    fclose(m);
    memcpy(counts, r.count, sizeof counts);
    unsigned long long n = r.moves;
    printf("input %s: %llu instructions; part 1 %llu, part 2 %llu\n", path, n, r.walked,
           part2(counts, NULL));

    struct { const char *name; void (*fn)(void); int per_instr; } b[] = {
        { "solve (fgetc, both parts, checks)", b_solve, 1 },
        { "part 1 loop (from memory)", b_part1, 1 },
        { "part 2 (from the counts)", b_part2, 1 },
        { "examples self-check", b_examples, 0 },
        { "empty call (harness overhead)", b_empty, 0 },
    };
    printf("%-36s %12s %16s\n", "", "ns per run", "ns per instr");
    for (size_t i = 0; i < sizeof b / sizeof b[0]; i++) {
        double t = measure(b[i].fn);
        if (b[i].per_instr)
            printf("%-36s %12.1f %16.2f\n", b[i].name, t, t / (double)n);
        else
            printf("%-36s %12.1f %16s\n", b[i].name, t, "");
    }
    if (exe) {
        double mn, med;
        measure_process(exe, path, 300, &mn, &med);
        printf("%-36s %12.0f %16s   (median %.0f, 300 runs)\n", "process (spawn + run + exit)", mn, "", med);
    }
    return 0;
}
