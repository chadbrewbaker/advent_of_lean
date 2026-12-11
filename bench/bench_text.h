/* bench/bench_text.h: answers that are words. AI-assisted (Claude), human review required.

   Some puzzles answer with a word (Day 8: a 16-letter password). A solution returns it as
       return bench_text(letters, count);          (1 to 16 letters)
   and answers.tsv lists it as the word itself. The word travels in a bench_answer with n = 3: its letters
   packed into v[0] (the first 8) and v[1] (the next 8), zero bytes after the last. It lives apart from
   bench.h so that adding it changed no frozen file's source hash. */
#ifndef BENCH_TEXT_H
#define BENCH_TEXT_H
#include "bench.h"
static inline bench_answer bench_text(const char *s, size_t len)
{
    bench_answer a = { 3, { 0, 0 } };
    for (size_t i = 0; i < len && i < 16; i++)
        a.v[i / 8] |= (int64_t)((uint64_t)(unsigned char)s[i] << (8 * (i % 8)));
    return a;
}
#endif
