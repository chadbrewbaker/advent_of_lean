/* bench/bench.h: the interface every solution implements. AI-assisted (Claude), human review required.

   A solution is one C file in bench/dayNN/solutions/. It defines one `bench_solution` named `bench_entry`:

       #include "../../bench.h"
       static bench_answer part1(const char *text, size_t len) { ...; return BENCH_ANS1(answer); }
       static bench_answer part2(const char *text, size_t len) { ...; return BENCH_ANS2(x, y); }
       BENCH_SOLUTION(7, "my-idea", "your-github-name", "one line on the method", NULL, part1, part2);

   The text: the input file's bytes, exactly. `text` is 64-byte aligned; at least 64 readable zero bytes
   follow text[len - 1] (at least 1024) and 64 readable zero bytes precede text[0], so SIMD code may read past either end.
   Do not write to it.

   Each call must solve from the text alone: keep no answers or parsed state from one call to the next (the
   harness times calls on several different inputs in turn). `init` (or NULL) runs once before anything,
   untimed: for tables that do not depend on the input. The answer: one number (BENCH_ANS1) or a pair
   printed "x,y" (BENCH_ANS2), as the puzzle asks.

   Build directives, in comments anywhere in the file (paths relative to the solution file; ${ISA} is
   x86_64 or aarch64):
       // bench-cflags: -DSOMETHING
       // bench-cflags-x86_64: -mavx512f            (only on that ISA; also -aarch64)
       // bench-sources: ../../../07/asm/day07_${ISA}.S
*/
#ifndef BENCH_H
#define BENCH_H
#include <stddef.h>
#include <stdint.h>

typedef struct { int n; int64_t v[2]; } bench_answer;
#define BENCH_ANS1(a) ((bench_answer){ 1, { (int64_t)(a), 0 } })
#define BENCH_ANS2(a, b) ((bench_answer){ 2, { (int64_t)(a), (int64_t)(b) } })

typedef bench_answer (*bench_part)(const char *text, size_t len);
typedef struct {
    int day;
    const char *name, *author, *notes;
    void (*init)(void);
    bench_part part1, part2;
} bench_solution;

#ifndef BENCH_NAME_SUFFIX            /* bench/freeze.sh sets "_frozen" */
#define BENCH_NAME_SUFFIX ""
#endif
#define BENCH_SOLUTION(day, name, author, notes, init, p1, p2) \
    const bench_solution bench_entry = { day, name BENCH_NAME_SUFFIX, author, notes, init, p1, p2 }

extern const bench_solution bench_entry;
#endif
