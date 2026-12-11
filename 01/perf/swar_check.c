/* Exhaustive / bulk check of the SWAR parser and format check used in day01_tricks.c (v23, v24).
   AI-assisted (Claude), human review required. Portable C (any 64-bit little-endian machine):
     cc -O2 swar_check.c -o swar_check && ./swar_check
   1. every valid pair of records "abc\ndef\n" (10^6 words): both IDs exact, format check passes
   2. 10^8 random words and every one-byte corruption of 4000 valid words (4000 x 8 x 256):
      the format check agrees with a direct per-byte test */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#define SWAR_BAD(X) (((X) + 0x7546464675464646ull) | ((X) - 0x0A3030300A303030ull))   /* swar_valid_short: no | X */
static void ids(uint64_t X, uint32_t *a, uint32_t *b) {
    uint64_t Z = (((X - 0x0A3030300A303030ull) * 0x0A01ull) & 0x00FF00FF00FF00FFull) * 0x640001ull;
    *a = (uint32_t)(Z >> 16) & 1023; *b = (uint32_t)(Z >> 48) & 1023;
}
static int direct_ok(uint64_t X) {
    for (int i = 0; i < 8; i++) {
        unsigned c = (unsigned)(X >> (8 * i)) & 0xFF;
        if (i % 4 == 3 ? c != '\n' : (c < '0' || c > '9')) return 0;
    }
    return 1;
}
static uint64_t word(int u, int v) {
    uint8_t s[8] = {(uint8_t)('0' + u / 100), (uint8_t)('0' + u / 10 % 10), (uint8_t)('0' + u % 10), '\n',
                    (uint8_t)('0' + v / 100), (uint8_t)('0' + v / 10 % 10), (uint8_t)('0' + v % 10), '\n'};
    uint64_t X; memcpy(&X, s, 8); return X;
}
int main(void) {
    long bad_ids = 0, bad_fmt = 0, n = 0;
    for (int u = 0; u < 1000; u++)
        for (int v = 0; v < 1000; v++) {
            uint64_t X = word(u, v); uint32_t a, b; ids(X, &a, &b);
            if (a != (uint32_t)u || b != (uint32_t)v) bad_ids++;
            if (SWAR_BAD(X) & 0x8080808080808080ull) bad_fmt++;
        }
    printf("valid pairs: 1000000 words, %ld wrong IDs, %ld rejected by the format check\n", bad_ids, bad_fmt);
    uint64_t s = 0x9E3779B97F4A7C15ull, disagree = 0;
    for (long k = 0; k < 100000000; k++) {
        s ^= s << 13; s ^= s >> 7; s ^= s << 17;
        uint64_t X = s;
        if (k & 1) {                                   /* half near-valid: digits with sparse noise */
            X = word((int)(s % 1000), (int)((s >> 20) % 1000));
            int pos = (int)((s >> 40) & 7); X ^= ((s >> 44) & 0xFF) << (8 * pos);
        }
        int ok = !(SWAR_BAD(X) & 0x8080808080808080ull);
        if (ok != direct_ok(X)) disagree++;
        n++;
    }
    for (int t = 0; t < 4000; t++) {
        uint64_t base = word((t * 37) % 1000, (t * 91 + 7) % 1000);
        for (int pos = 0; pos < 8; pos++)
            for (int c = 0; c < 256; c++) {
                uint64_t X = (base & ~(0xFFull << (8 * pos))) | ((uint64_t)c << (8 * pos));
                int ok = !(SWAR_BAD(X) & 0x8080808080808080ull);
                if (ok != direct_ok(X)) disagree++;
                n++;
            }
    }
    printf("format check: %ld words (random, near-valid, every one-byte corruption), %llu disagreements\n",
           n, (unsigned long long)disagree);
    return (bad_ids || bad_fmt || disagree) ? 1 : 0;
}
