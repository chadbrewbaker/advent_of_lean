/* Day 1 baseline in plain C -- NOT verified; for timing comparison only.
   AI-assisted (Claude), human review required.
   cc -O3 -mcpu=apple-m2 bench/ref.c -o ref && ./ref 01/input.txt 100000 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>

/* part 1 (most common) when rare == 0, part 2 (least common among present IDs) when rare == 1 */
static uint64_t solve(const unsigned char *p, size_t n, int rare) {
    uint32_t cnt[1000] = {0};
    uint32_t cur = 0; int in = 0;
    for (size_t i = 0; i < n; i++) {
        unsigned d = (unsigned)p[i] - '0';
        if (d < 10) { if (cur < 1000) cur = cur * 10 + d; in = 1; }     /* 4+ digits: an ID no longer, and no wraparound */
        else if (in) { if (cur < 1000) cnt[cur]++; cur = 0; in = 0; }
    }
    if (in && cur < 1000) cnt[cur]++;
    uint32_t a = 0, b = 0, c = 0, ka = 0, kb = 0, kc = 0;     /* keys = count + 1, 0 = empty */
    for (uint32_t v = 0; v < 1000; v++) {
        uint32_t k = rare ? (cnt[v] ? (uint32_t)n + 2 - cnt[v] : 1) : cnt[v] + 1;
        if (k > ka)      { c = b; kc = kb; b = a; kb = ka; a = v; ka = k; }
        else if (k > kb) { c = b; kc = kb; b = v; kb = k; }
        else if (k > kc) { c = v; kc = k; }
    }
    return (uint64_t)a * b * c;
}

int main(int argc, char **argv) {
    const char *path = argc > 1 ? argv[1] : "input.txt";
    long iters = argc > 2 ? atol(argv[2]) : 100000;
    FILE *f = fopen(path, "rb"); if (!f) { perror(path); return 1; }
    static unsigned char buf[1 << 20]; size_t n = fread(buf, 1, sizeof buf, f);
    if (n == sizeof buf && fgetc(f) != EOF) { fprintf(stderr, "%s: larger than 1 MB\n", path); return 1; }
    fclose(f);
    for (int rare = 0; rare < 2; rare++) {
        uint64_t ans = solve(buf, n, rare), acc = 0;
        struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
        for (long i = 0; i < iters; i++) { __asm__ volatile("" : : "r"(buf) : "memory"); acc += solve(buf, n, rare); }
        clock_gettime(CLOCK_MONOTONIC, &t1);
        double ns = ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / iters;
        printf("part %d answer (C baseline, unverified): %llu; ns per run %.0f  (checksum %llu)\n",
               rare + 1, (unsigned long long)ans, ns, (unsigned long long)(acc % 7));
    }
    return 0;
}
