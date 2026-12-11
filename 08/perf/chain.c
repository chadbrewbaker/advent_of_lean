/* AI-assisted (Claude), human review required.
   Day 8: the latency of one level of v7's walk (08/perf/day08_fast.c): q -> n -> the jump, fed back so that
   each level waits for the one before. "square root": q kept near 2^46 (the path of part 2's first levels);
   "table": q kept below 2^14. Counter cycles on macOS (best of 7 runs of a million levels), ns elsewhere.
   v8's level keeps q in double precision. Build: cc -O3 -std=c11 -fno-math-errno 08/perf/chain.c -lm
   (with -D_GNU_SOURCE on Linux). */
#define DAY08_NO_MAIN
#include "day08_fast.c"
#include <time.h>
#ifdef __APPLE__
#include <libproc.h>
#include <unistd.h>
static u64 cycles(void) { struct rusage_info_v4 ri; proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ri); return ri.ri_cycles; }
#else
static u64 cycles(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (u64)t.tv_sec * 1000000000u + (u64)t.tv_nsec; }
#endif

static double chain(int big, int reps)
{
    i64 q = big ? (1LL << 46) : 5000, L0 = 8, acc = 0;
    double best = 1e30;
    for (int r = 0; r < 7; r++) {
        u64 c0 = cycles();
        for (int i = 0; i < reps; i++) {
            u64 n = step_v7((u64)q);
            i64 a = (i64)n - 1, t = (a * (i64)n) >> 1;
            i64 qj = t + 2 * a - (q + L0);
            q = big ? qj + (1LL << 46) : (qj & 0x1fff) + 4000;
            acc += qj;
        }
        double c = (double)(cycles() - c0) / reps;
        if (c < best) best = c;
    }
    if (acc == 42) printf(" ");
    return best;
}

/* v8's level: the same, with q and the chain in double precision */
static double chain_fp(int reps)
{
    double q = (double)(1LL << 46), L = 8.0, acc = 0, best = 1e30, B = (double)(1LL << 46);
    double w = __builtin_fma(q, 8.0, 1.0);
    for (int r = 0; r < 7; r++) {
        u64 c0 = cycles();
        for (int i = 0; i < reps; i++) {               /* q + 2^46 fed back: 8(q + 2^46) + 1 = w + 8 2^46 */
            double s = __builtin_sqrt(w);
            double n = __builtin_floor(__builtin_fma(s, 0.5, 0.5));
            double c = q + L, u = __builtin_fma(n, 0.5, 2.0);
            w = __builtin_fma(__builtin_fma(n, 8.0, -8.0), u, __builtin_fma(c, -8.0, 1.0 + 8.0 * B));
            q = __builtin_fma(n - 1.0, u, -c) + B;
            acc += q;
        }
        double c = (double)(cycles() - c0) / reps;
        if (c < best) best = c;
    }
    if (acc == 42) printf(" ");
    return best;
}

int main(void)
{
    d8_init();
    printf("one level of the walk, fed back: v7 square root %.1f, v7 table %.1f, v8 square root %.1f (%s per level)\n",
           chain(1, 1000000), chain(0, 1000000), chain_fp(1000000),
#ifdef __APPLE__
           "counter cycles"
#else
           "ns"
#endif
    );
    return 0;
}
