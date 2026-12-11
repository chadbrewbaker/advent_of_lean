/* bench/harness.c: checks one solution on every input of its day, then times it. AI-assisted (Claude), human
   review required. Built and run by bench/run.sh, together with one solution file:

       harness ANSWERS.tsv [--check] [--results FILE] [--label TEXT] [--pad N]
       harness --solve FILE...       print the solution's answers (to extend answers.tsv)
       harness ANSWERS.tsv --profile PART CALLS   PART on the first input CALLS times, checked (bench/profile.sh)
       harness ANSWERS.tsv --timeline RUNS        whole runs as fresh processes, each step timed (bench/timeline.sh)

   ANSWERS.tsv: one input per line, "path<TAB>part 1<TAB>part 2" (paths from the repository root; an answer
   is a number, "x,y" or a word). --pad N: exactly N readable bytes after each text instead of 1024; under
   AddressSanitizer it shows how far past the end a solution reads (Day 8's repo_best: 8 bytes). The first line is the puzzle input: "same input" times it again and again (the
   usual benchmark, where the branch predictor learns the text). With two or more inputs, "fresh" times the
   inputs in turn, so the predictor cannot. --check: answers only, no timing. */
#if !defined(__APPLE__)
#define _POSIX_C_SOURCE 200809L
#else
#define _DARWIN_C_SOURCE 1
#endif
#include "bench.h"
#include "bench_text.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <fcntl.h>
#include <spawn.h>
#include <sys/wait.h>
#include <sys/resource.h>
#include <unistd.h>
extern char **environ;
#ifdef __APPLE__
#include <libproc.h>
#include <pthread.h>
#include <sys/qos.h>
#include <unistd.h>
#endif

#define MAXIN 64
typedef struct { char path[512]; char *text; size_t len; bench_answer want[2]; } input;
static input IN[MAXIN];
static int nin;

static int parse_answer(const char *s, bench_answer *a)
{
    long long x, y;
    size_t k = 0;
    while (k < 17 && ((s[k] >= 'a' && s[k] <= 'z') || (s[k] >= 'A' && s[k] <= 'Z'))) k++;
    if (k >= 1 && k <= 16 && (s[k] == 0 || s[k] == '\t' || s[k] == '\n' || s[k] == '\r')) { *a = bench_text(s, k); return 1; }
    if (sscanf(s, "%lld,%lld", &x, &y) == 2) { *a = (bench_answer)BENCH_ANS2(x, y); return 1; }
    if (sscanf(s, "%lld", &x) == 1) { *a = (bench_answer)BENCH_ANS1(x); return 1; }
    return 0;
}
static void show(const bench_answer *a, char *out, size_t n)
{
    if (a->n == 3) {
        size_t k = 0;
        for (; k < 16 && k + 1 < n; k++) {
            char c = (char)((uint64_t)a->v[k / 8] >> (8 * (k % 8)));
            if (!c) break;
            out[k] = c;
        }
        out[k] = 0;
    } else if (a->n == 2) snprintf(out, n, "%lld,%lld", (long long)a->v[0], (long long)a->v[1]);
    else snprintf(out, n, "%lld", (long long)a->v[0]);
}
static int same(const bench_answer *a, const bench_answer *b)
{
    return a->n == b->n && a->v[0] == b->v[0] && (a->n == 1 || a->v[1] == b->v[1]);
}

/* readable zero bytes after the text: bench.h promises 1024. `--pad N` gives exactly N (and no rounding), so
   a run under AddressSanitizer (santa sanitize) shows how far past the end a solution really reads. */
static long PAD_AFTER = 1024;

static char *load(const char *path, size_t *len)
{
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t cap = 64 + (size_t)n + (size_t)PAD_AFTER;
    char *buf = NULL;
    if (PAD_AFTER == 1024) { cap = (cap + 63) / 64 * 64; buf = aligned_alloc(64, cap); }
    else if (posix_memalign((void **)&buf, 64, cap)) buf = NULL;     /* exactly cap bytes */
    if (!buf) { perror("alloc"); exit(2); }
    memset(buf, 0, cap);
    if (fread(buf + 64, 1, (size_t)n, f) != (size_t)n) { perror(path); exit(2); }
    fclose(f);
    *len = (size_t)n;
    return buf + 64;
}

static double now_ns(void)
{
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}
static void counters(double *ins, double *cyc)
{
#ifdef __APPLE__
    struct rusage_info_v4 ri;
    proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ri);
    *ins = (double)ri.ri_instructions; *cyc = (double)ri.ri_cycles;
#else
    *ins = *cyc = 0;
#endif
}
static double measure_ghz(void)
{
    double best = 0;
    for (int k = 0; k < 5; k++) {
        unsigned long long x = 0, iters = 2000000;
        double t0 = now_ns();
        for (unsigned long long i = 0; i < iters; i++) {
#if defined(__aarch64__)
#define A1 "add %0, %0, #1\n"
#else
#define A1 "add %1, %0\n"
#endif
#define A8 A1 A1 A1 A1 A1 A1 A1 A1
            __asm__ volatile(A8 A8 A8 A8 A8 A8 A8 A8 : "+r"(x) : "r"(1UL));
#undef A8
#undef A1
        }
        double ghz = 64.0 * (double)iters / (now_ns() - t0);
        if (ghz > best) best = ghz;
    }
    return best;
}

static volatile int64_t sink;
typedef struct { double ns, ins, cyc; } timing;
/* time f on inputs first..first+count-1, in turn: per call, the best of 7 batches */
static timing time_part(bench_part f, int first, int count)
{
    long iters = 1;
    for (;;) {
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) { const input *x = &IN[first + (int)(i % count)]; sink += f(x->text, x->len).v[0]; }
        if (now_ns() - t0 > 2e7 || iters >= (1L << 28)) break;
        iters *= 2;
    }
    timing best = { 1e300, 1e300, 1e300 };
    for (int k = 0; k < 7; k++) {
        double i0, c0, i1, c1;
        counters(&i0, &c0);
        double t0 = now_ns();
        for (long i = 0; i < iters; i++) {
            const input *x = &IN[first + (int)(i % count)];
            const char *t = x->text;
            __asm__ volatile("" : "+r"(t) :: "memory");     /* an opaque input: no call can be hoisted (santa_bench.h) */
            sink += f(t, x->len).v[0];
            __asm__ volatile("" ::: "memory");
        }
        double t = (now_ns() - t0) / (double)iters;
        counters(&i1, &c1);
        if (t < best.ns) best.ns = t;
        if ((c1 - c0) / (double)iters < best.cyc) best.cyc = (c1 - c0) / (double)iters;
        if ((i1 - i0) / (double)iters < best.ins) best.ins = (i1 - i0) / (double)iters;
    }
    return best;
}

/* ---------------------------------------------------------------- the timeline of one whole run

   --timeline N: run this program N times as a fresh process, each solving the puzzle input end to end the
   way a command-line solution does: start (exec, dynamic loader), open and read the file, init, part 1,
   part 2, write the answers, exit. The child stamps each step with CLOCK_MONOTONIC (one clock for every
   process; CLOCK_UPTIME_RAW on macOS), the parent stamps the spawn and the end of the wait. Prints, per step, the median and the
   10th and 90th percentiles in ns and the median page faults (minor + major: first touches of memory), tab-separated, after a line "timeline", and then the same parts warm (the
   benchmark's best batch), so a cold first call can be put next to the steady state. */
#ifdef __APPLE__   /* macOS's CLOCK_MONOTONIC ticks in microseconds; this one in nanoseconds, the same for every process */
static double mono_ns(void) { return (double)clock_gettime_nsec_np(CLOCK_UPTIME_RAW); }
#else
static double mono_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
#endif

static long minflt(void) { struct rusage u; getrusage(RUSAGE_SELF, &u); return u.ru_minflt + u.ru_majflt; }

static int timeline_child(const char *path, const char *stamps)
{
    double t[8];
    long pf[8];
#define STAMP(i) (t[i] = mono_ns(), pf[i] = minflt())
    STAMP(0);                                            /* main */
    int fd = open(path, O_RDONLY);
    if (fd < 0) return 2;
    STAMP(1);                                            /* opened */
    off_t n = lseek(fd, 0, SEEK_END);
    lseek(fd, 0, SEEK_SET);
    size_t cap = ((size_t)n + 64 + 1024 + 63) / 64 * 64;
    char *buf = aligned_alloc(64, cap);
    if (!buf) return 2;
    memset(buf, 0, 64); memset(buf + 64 + n, 0, cap - 64 - (size_t)n);
    for (off_t got = 0; got < n; ) { ssize_t r = read(fd, buf + 64 + got, (size_t)(n - got)); if (r <= 0) return 2; got += r; }
    close(fd);
    STAMP(2);                                            /* read */
    if (bench_entry.init) bench_entry.init();
    STAMP(3);                                            /* init */
    bench_answer a1 = bench_entry.part1(buf + 64, (size_t)n);
    STAMP(4);                                            /* part 1 */
    bench_answer a2 = bench_entry.part2(buf + 64, (size_t)n);
    STAMP(5);                                            /* part 2 */
    char o1[64], o2[64], line[160];
    show(&a1, o1, sizeof o1); show(&a2, o2, sizeof o2);
    int len = snprintf(line, sizeof line, "%s\n%s\n", o1, o2);
    if (write(1, line, (size_t)len) != len) return 2;
    STAMP(6);                                            /* written */
    FILE *f = fopen(stamps, "w");
    if (!f) return 2;
    for (int i = 0; i < 7; i++) fprintf(f, "%.0f %ld\n", t[i], pf[i]);
    fclose(f);
    return 0;
}

static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }

static int timeline_parent(const char *self, const char *answers, int runs)
{
    FILE *a = fopen(answers, "r");
    if (!a) { perror(answers); return 2; }
    char line[2048], path[512] = "", s1[128], s2[128];
    while (fgets(line, sizeof line, a))
        if (line[0] != '#' && sscanf(line, "%511s %127s %127s", path, s1, s2) == 3) break;
    fclose(a);
    enum { NS = 8 };
    static const char *names[NS] = { "start (exec, loader)", "open", "read", "init", "part 1", "part 2", "write", "exit" };
    static const char *kinds[NS] = { "io", "io", "io", "pure", "pure", "pure", "io", "io" };
    double *d[NS], *pg[NS];
    for (int k = 0; k < NS; k++) { d[k] = calloc((size_t)runs, sizeof(double)); pg[k] = calloc((size_t)runs, sizeof(double)); }
    char stamps[] = "/tmp/bench_tl_XXXXXX";
    int sfd = mkstemp(stamps);
    if (sfd < 0) { perror("mkstemp"); return 2; }
    close(sfd);
    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_addopen(&fa, 1, "/dev/null", O_WRONLY, 0);
    char *args[] = { (char *)self, (char *)"--timeline-child", path, stamps, NULL };
    for (int r = 0; r < runs; r++) {
        pid_t pid;
        double t0 = mono_ns();
        if (posix_spawn(&pid, self, &fa, NULL, args, environ)) { perror("posix_spawn"); return 2; }
        int st;
        waitpid(pid, &st, 0);
        double tend = mono_ns();
        if (!WIFEXITED(st) || WEXITSTATUS(st)) { fprintf(stderr, "timeline child failed\n"); return 1; }
        FILE *f = fopen(stamps, "r");
        double t[7], q[7];
        for (int i = 0; i < 7; i++) if (!f || fscanf(f, "%lf %lf", &t[i], &q[i]) != 2) { fprintf(stderr, "no stamps\n"); return 1; }
        fclose(f);
        d[0][r] = t[0] - t0; pg[0][r] = q[0];
        for (int k = 1; k < 7; k++) { d[k][r] = t[k] - t[k - 1]; pg[k][r] = q[k] - q[k - 1]; }
        d[7][r] = tend - t[6];
    }
    unlink(stamps);
    printf("timeline\t%s\t%d runs\t(step, io or pure, median ns, 10%%, 90%%, page faults)\n", path, runs);
    for (int k = 0; k < NS; k++) {
        qsort(d[k], (size_t)runs, sizeof(double), cmpd);
        qsort(pg[k], (size_t)runs, sizeof(double), cmpd);
        printf("%s\t%s\t%.0f\t%.0f\t%.0f\t%.0f\n", names[k], kinds[k], d[k][runs / 2], d[k][runs / 10], d[k][(runs * 9) / 10], pg[k][runs / 2]);
    }
    /* the parts warm: the benchmark's measure, on the same input */
    size_t n;
    IN[0].text = load(path, &n); IN[0].len = n; nin = 1;
    if (bench_entry.init) bench_entry.init();
    timing w1 = time_part(bench_entry.part1, 0, 1), w2 = time_part(bench_entry.part2, 0, 1);
    printf("warm part 1\tpure\t%.0f\t%.0f\t%.0f\t0\n", w1.ns, w1.ns, w1.ns);
    printf("warm part 2\tpure\t%.0f\t%.0f\t%.0f\t0\n", w2.ns, w2.ns, w2.ns);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc < 2) { fprintf(stderr, "usage: harness ANSWERS.tsv [--check] [--results FILE] [--label TEXT] [--pad N]\n"
                                    "       harness --solve FILE...   (print this solution's answers, tab-separated)\n"); return 2; }
    if (argc >= 4 && !strcmp(argv[1], "--timeline-child")) return timeline_child(argv[2], argv[3]);
    if (argc >= 4 && !strcmp(argv[2], "--timeline")) return timeline_parent(argv[0], argv[1], atoi(argv[3]));
    if (argc >= 5 && !strcmp(argv[2], "--profile")) {    /* ANSWERS --profile PART CALLS: for bench/profile.sh */
        int part = atoi(argv[3]);
        long calls = atol(argv[4]);
        FILE *a = fopen(argv[1], "r");
        if (!a) { perror(argv[1]); return 2; }
        char line[2048], p[512], s1[128], s2[128];
        while (fgets(line, sizeof line, a))
            if (line[0] != '#' && sscanf(line, "%511s %127s %127s", p, s1, s2) == 3) break;
        fclose(a);
        bench_answer want;
        parse_answer(part == 1 ? s1 : s2, &want);
        size_t n;
        char *t = load(p, &n);
        if (bench_entry.init) bench_entry.init();
        bench_part f = part == 1 ? bench_entry.part1 : bench_entry.part2;
        for (long i = 0; i < calls; i++) {
            bench_answer got = f(t, n);
            if (!same(&got, &want)) { fprintf(stderr, "WRONG answer in call %ld (instrumented build)\n", i); return 1; }
        }
        printf("%s: part %d, %ld calls, answers right\n", p, part, calls);
        return 0;
    }
    if (!strcmp(argv[1], "--solve")) {                   /* for writing answers.tsv from a trusted solution */
        if (bench_entry.init) bench_entry.init();
        for (int i = 2; i < argc; i++) {
            size_t n;
            char *t = load(argv[i], &n), a1[64], a2[64];
            bench_answer x = bench_entry.part1(t, n), y = bench_entry.part2(t, n);
            show(&x, a1, sizeof a1); show(&y, a2, sizeof a2);
            printf("%s\t%s\t%s\n", argv[i], a1, a2);
        }
        return 0;
    }
    int check_only = 0;
    const char *results = NULL, *label = "";
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "--check")) check_only = 1;
        else if (!strcmp(argv[i], "--results") && i + 1 < argc) results = argv[++i];
        else if (!strcmp(argv[i], "--label") && i + 1 < argc) label = argv[++i];
        else if (!strcmp(argv[i], "--pad") && i + 1 < argc) PAD_AFTER = atol(argv[++i]);
    }
    FILE *a = fopen(argv[1], "r");
    if (!a) { perror(argv[1]); return 2; }
    char line[2048];
    while (fgets(line, sizeof line, a) && nin < MAXIN) {
        if (line[0] == '#' || line[0] == '\n') continue;
        char p[512], s1[128], s2[128];
        if (sscanf(line, "%511s %127s %127s", p, s1, s2) != 3) continue;
        input *x = &IN[nin];
        snprintf(x->path, sizeof x->path, "%s", p);
        if (!parse_answer(s1, &x->want[0]) || !parse_answer(s2, &x->want[1])) { fprintf(stderr, "bad answers: %s", line); return 2; }
        x->text = load(p, &x->len);
        nin++;
    }
    fclose(a);
    if (!nin) { fprintf(stderr, "%s: no inputs\n", argv[1]); return 2; }

    const bench_solution *S = &bench_entry;
    if (S->init) S->init();
    bench_part parts[2] = { S->part1, S->part2 };
    int bad = 0;
    for (int i = 0; i < nin; i++)
        for (int p = 0; p < 2; p++) {
            bench_answer got = parts[p](IN[i].text, IN[i].len);
            if (!same(&got, &IN[i].want[p])) {
                char g[64], w[64];
                show(&got, g, sizeof g); show(&IN[i].want[p], w, sizeof w);
                fprintf(stderr, "WRONG: day %d %s, part %d on %s: %s, want %s\n", S->day, S->name, p + 1, IN[i].path, g, w);
                bad++;
            }
        }
    printf("day %d, %s (%s): %s on %d input%s\n", S->day, S->name, S->author, bad ? "FAILED" : "correct", nin, nin > 1 ? "s" : "");
    if (bad) return 1;
    if (check_only) return 0;

#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
    double ghz = measure_ghz();
    for (int p = 0; p < 2; p++) {
        timing s = time_part(parts[p], 0, 1);
        timing f = nin > 1 ? time_part(parts[p], 0, nin) : (timing){ 0, 0, 0 };
        double cyc = s.cyc > 0 && s.cyc < 1e299 ? s.cyc : s.ns * ghz;
        double fcyc = nin > 1 ? (f.cyc > 0 && f.cyc < 1e299 ? f.cyc : f.ns * ghz) : 0;
        int counted = s.cyc > 0 && s.cyc < 1e299;
        printf("  part %d: %10.0f ns %12.0f cycles%s", p + 1, s.ns, cyc, counted ? " (counter)" : "");
        if (counted) printf(" %12.0f instructions", s.ins);
        if (nin > 1) printf("   fresh: %12.0f cycles", fcyc);
        printf("\n");
        if (results) {
            FILE *r = fopen(results, "a");
            if (r) {
                fprintf(r, "%d\t%s\t%s\t%d\t%.0f\t%.0f\t%.0f\t%.0f\t%.2f\t%s\n", S->day, S->name, S->author, p + 1, s.ns, cyc,
                        nin > 1 ? fcyc : 0.0, counted ? s.ins : 0.0, ghz, label);
                fclose(r);
            }
        }
    }
    return 0;
}
