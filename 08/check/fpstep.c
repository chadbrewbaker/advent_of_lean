/* AI-assisted (Claude), human review required.
   Day 8: the closed form n(q) = floor((sqrt(8q + 1) + 1) / 2) in IEEE double precision is the smallest n with
   n(n + 1)/2 > q, for every q < 2^51.

   Why checking the boundaries is enough. The exact n(q) is a step function: it is n on [tri(n - 1), tri(n)).
   The double-precision formula is non-decreasing in q: (double)(8q + 1) is exact below 2^53, and sqrt, + 1,
   * 0.5 (exact) and the conversion back to an integer (truncation) are each non-decreasing, since IEEE
   rounding is monotone. So if the formula gives n at both ends of [tri(n - 1), tri(n)) it gives n everywhere
   in between. This program checks both ends of every interval up to 2^51: q = tri(n - 1) gives n and
   q = tri(n) - 1 gives n, for n = 1, ..., while tri(n) <= 2^51.

   With -DFUSED it checks the fused form fma(sqrt(8q + 1), 0.5, 0.5) instead (fmadd: also non-decreasing).

   Usage: fpstep [log2 bound, default 51]. Prints the number of intervals checked and the first failure, if
   any; exit status 1 on a failure. Built without -ffast-math (sqrt must be IEEE). */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#ifdef FUSED                    /* the form v7 uses where there is a fused multiply-add: one rounding, 0.5 s + 0.5 */
static uint64_t f(uint64_t q) { return (uint64_t)__builtin_fma(sqrt((double)(8 * q + 1)), 0.5, 0.5); }
#else
static uint64_t f(uint64_t q) { return (uint64_t)((sqrt((double)(8 * q + 1)) + 1.0) * 0.5); }
#endif

int main(int argc, char **argv)
{
    int bits = argc > 1 ? atoi(argv[1]) : 51;
    uint64_t bound = 1ULL << bits, n, bad = 0;
    for (n = 1; n * (n + 1) / 2 <= bound; n++) {
        uint64_t lo = (n - 1) * n / 2, hi = n * (n + 1) / 2 - 1;
        if (f(lo) != n || f(hi) != n) {
            if (!bad++) printf("FAIL at n = %llu: f(%llu) = %llu, f(%llu) = %llu\n", (unsigned long long)n,
                               (unsigned long long)lo, (unsigned long long)f(lo), (unsigned long long)hi, (unsigned long long)f(hi));
        }
    }
    printf("%llu intervals checked, q < 2^%d (up to q = %llu): %llu failures\n", (unsigned long long)(n - 1), bits,
           (unsigned long long)((n - 1) * n / 2 - 1), (unsigned long long)bad);
    /* where it stops: the first n whose interval the formula gets wrong, past the bound */
    for (uint64_t m = n; m < n + (1ULL << 30); m++) {
        uint64_t lo = (m - 1) * m / 2, hi = m * (m + 1) / 2 - 1;
        if (f(lo) != m || f(hi) != m) { printf("first failure above: n = %llu (q about 2^%.1f)\n", (unsigned long long)m, log2((double)lo)); break; }
    }
    return bad != 0;
}
