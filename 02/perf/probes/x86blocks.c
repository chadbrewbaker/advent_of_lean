/* Day 2 probe: the x86 kernels' inner blocks in isolation, over 8 KB (L1), in cycles per 64 letters.
   AI-assisted (Claude), human review required.
   cc -O3 -march=native -o x86blocks 02/perf/probes/x86blocks.c && ./x86blocks
   Needs AVX-512 BW/VBMI/VBMI2 and GFNI. "aligned twin" is x5's block with its second load moved to an
   aligned address (wrong answer, same instructions): the gap to x5 is the cost of the split load. */
#define _POSIX_C_SOURCE 200809L
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

typedef unsigned long long u64;
static uint8_t buf[8192 + 1024 + 64] __attribute__((aligned(64)));
static __m512i tab, up1, rot1;
#define NB 128
#define GF_A 0x043E210000000000ULL
#define POP(m) _mm_popcnt_u64(_cvtmask64_u64(m))

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static inline __m512i gf(__m512i x) { return _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64(GF_A), 0); }
static inline __m512i vb(__m512i x) { return _mm512_permutexvar_epi8(x, tab); }

/* load one byte back: always a cache-line split */
__attribute__((noinline)) static u64 split_load(const uint8_t *p)
{ __m512i a = _mm512_setzero_si512(), b = a;
  for (int i = 64; i < NB * 64; i += 128) { a = _mm512_add_epi8(a, _mm512_loadu_si512(p + i - 1)); b = _mm512_add_epi8(b, _mm512_loadu_si512(p + i + 63)); }
  return (u64)_mm512_reduce_add_epi64(_mm512_add_epi8(a, b)); }
__attribute__((noinline)) static u64 aligned_load(const uint8_t *p)
{ __m512i a = _mm512_setzero_si512(), b = a;
  for (int i = 64; i < NB * 64; i += 128) { a = _mm512_add_epi8(a, _mm512_load_si512(p + i)); b = _mm512_add_epi8(b, _mm512_load_si512(p + i + 64)); }
  return (u64)_mm512_reduce_add_epi64(_mm512_add_epi8(a, b)); }
/* x5: gf(current) vs vpermb(load one back), kmovq + popcnt */
__attribute__((noinline)) static u64 x5_block(const uint8_t *p)
{ u64 s0 = 0, s1 = 0;
  for (int i = 64; i < NB * 64; i += 128) {
    s0 += POP(_mm512_cmple_epu8_mask(gf(_mm512_load_si512(p + i)), vb(_mm512_loadu_si512(p + i - 1))));
    s1 += POP(_mm512_cmple_epu8_mask(gf(_mm512_load_si512(p + i + 64)), vb(_mm512_loadu_si512(p + i + 63)))); }
  return s0 + s1; }
__attribute__((noinline)) static u64 x5_twin(const uint8_t *p)
{ u64 s0 = 0, s1 = 0;
  for (int i = 64; i < NB * 64; i += 128) {
    s0 += POP(_mm512_cmple_epu8_mask(gf(_mm512_load_si512(p + i)), vb(_mm512_load_si512(p + i - 64))));
    s1 += POP(_mm512_cmple_epu8_mask(gf(_mm512_load_si512(p + i + 64)), vb(_mm512_load_si512(p + i)))); }
  return s0 + s1; }
/* x6: one aligned load, gf, valignq + vpshldq, vpcmpub, masked add */
__attribute__((noinline)) static u64 x6_block(const uint8_t *p)
{ __m512i c0 = _mm512_setzero_si512(), c1 = c0, one = _mm512_set1_epi8(1), last = _mm512_set1_epi8(6);
  for (int i = 0; i < NB * 64; i += 128) {
    __m512i h0 = gf(_mm512_load_si512(p + i)), h1 = gf(_mm512_load_si512(p + i + 64));
    __m512i t0 = _mm512_shldi_epi64(h0, _mm512_alignr_epi64(h0, last, 7), 8);
    __m512i t1 = _mm512_shldi_epi64(h1, _mm512_alignr_epi64(h1, h0, 7), 8);
    c0 = _mm512_mask_add_epi8(c0, _mm512_cmple_epu8_mask(h0, t0), c0, one);
    c1 = _mm512_mask_add_epi8(c1, _mm512_cmple_epu8_mask(h1, t1), c1, one);
    last = h1; }
  return (u64)_mm512_reduce_add_epi64(_mm512_sad_epu8(_mm512_add_epi8(c0, c1), _mm512_setzero_si512())); }
/* x7: one aligned load, gf, vpermb rotation + vpblendmb for the previous letters, vpcmpub, kmovq + popcnt */
__attribute__((noinline)) static u64 x7_block(const uint8_t *p)
{ u64 s0 = 0, s1 = 0; __m512i sp = _mm512_set1_epi8(6);
  for (int i = 0; i < NB * 64; i += 128) {
    __m512i h0 = gf(_mm512_load_si512(p + i)), h1 = gf(_mm512_load_si512(p + i + 64));
    __m512i r0 = _mm512_permutexvar_epi8(rot1, h0), r1 = _mm512_permutexvar_epi8(rot1, h1);
    s0 += POP(_mm512_cmple_epu8_mask(h0, _mm512_mask_blend_epi8(1ULL, r0, sp)));
    s1 += POP(_mm512_cmple_epu8_mask(h1, _mm512_mask_blend_epi8(1ULL, r1, r0)));
    sp = r1; }
  return s0 + s1; }
/* x5 counting in vector lanes (masked byte add) instead of kmovq + popcnt */
__attribute__((noinline)) static u64 x5_lanes(const uint8_t *p)
{ __m512i c0 = _mm512_setzero_si512(), c1 = c0, one = _mm512_set1_epi8(1);
  for (int i = 64; i < NB * 64; i += 128) {
    c0 = _mm512_mask_add_epi8(c0, _mm512_cmple_epu8_mask(gf(_mm512_load_si512(p + i)), vb(_mm512_loadu_si512(p + i - 1))), c0, one);
    c1 = _mm512_mask_add_epi8(c1, _mm512_cmple_epu8_mask(gf(_mm512_load_si512(p + i + 64)), vb(_mm512_loadu_si512(p + i + 63))), c1, one); }
  return (u64)_mm512_reduce_add_epi64(_mm512_sad_epu8(_mm512_add_epi8(c0, c1), _mm512_setzero_si512())); }
/* x6's shift with the count through memory: kmovq to the stack (store ports), popcnt from memory */
static inline u64 mcount(__mmask64 m, u64 *slot)
{ u64 c; __asm__ volatile("kmovq %1, %0" : "=m"(*slot) : "k"(m)); __asm__ volatile("popcnt %1, %0" : "=r"(c) : "m"(*slot)); return c; }
__attribute__((noinline)) static u64 x6_memcount(const uint8_t *p)
{ u64 s0 = 0, s1 = 0, sl[2]; __m512i last = _mm512_set1_epi8(6);
  for (int i = 0; i < NB * 64; i += 128) {
    __m512i h0 = gf(_mm512_load_si512(p + i)), h1 = gf(_mm512_load_si512(p + i + 64));
    s0 += mcount(_mm512_cmple_epu8_mask(h0, _mm512_shldi_epi64(h0, _mm512_alignr_epi64(h0, last, 7), 8)), &sl[0]);
    s1 += mcount(_mm512_cmple_epu8_mask(h1, _mm512_shldi_epi64(h1, _mm512_alignr_epi64(h1, h0, 7), 8)), &sl[1]);
    last = h1; }
  return s0 + s1; }
/* a load one byte back with byte 0 masked off: the bytes read lie in one cache line */
__attribute__((noinline)) static u64 masked_load(const uint8_t *p)
{ __m512i a = _mm512_setzero_si512(), b = a;
  for (int i = 64; i < NB * 64; i += 128) { a = _mm512_add_epi8(a, _mm512_maskz_loadu_epi8(~1ULL, p + i - 1)); b = _mm512_add_epi8(b, _mm512_maskz_loadu_epi8(~1ULL, p + i + 63)); }
  return (u64)_mm512_reduce_add_epi64(_mm512_add_epi8(a, b)); }
/* the cross-line pairs afterwards: 16 aligned dwords per vpgatherdd (one gather timed per block here) */
__attribute__((noinline)) static u64 gather16(const uint8_t *p)
{ __m512i idx = _mm512_mullo_epi32(_mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15), _mm512_set1_epi32(64));
  __m512i a = _mm512_setzero_si512();
  for (int i = 0; i < NB * 64; i += 64) a = _mm512_xor_si512(a, _mm512_i32gather_epi32(idx, p + (i & 7167), 1));
  return (u64)_mm512_reduce_add_epi64(a); }
/* the shift as one vpermt2b (the previous block as the overwritten table, so no copies) */
__attribute__((noinline)) static u64 pt2_block(const uint8_t *p)
{ u64 s0 = 0, s1 = 0; __m512i last = _mm512_set1_epi8(6);
  for (int i = 0; i < NB * 64; i += 128) {
    __m512i h0 = gf(_mm512_load_si512(p + i)), h1 = gf(_mm512_load_si512(p + i + 64));
    s0 += POP(_mm512_cmple_epu8_mask(h0, _mm512_permutex2var_epi8(last, up1, h0)));
    s1 += POP(_mm512_cmple_epu8_mask(h1, _mm512_permutex2var_epi8(h0, up1, h1)));
    last = h1; }
  return s0 + s1; }

static double ghz(void)
{ double best = 1e9; u64 x = 0;
  for (int r = 0; r < 20; r++) { double t = now();
    for (int k = 0; k < 100000; k++) __asm__ volatile(
#define A1 "add %1, %0\n"
#define A8 A1 A1 A1 A1 A1 A1 A1 A1
      A8 A8 A8 A8 A8 A8 A8 A8 : "+r"(x) : "r"(1UL));
    double d = now() - t; if (d < best) best = d; }
  return 6400000 / best / 1e9; }

static void run(const char *name, u64 (*f)(const uint8_t *), int blocks)
{ double best = 1e9; volatile u64 s = 0;
  for (int r = 0; r < 200; r++) { double t = now(); for (int k = 0; k < 2000; k++) s += f(buf + 64); double d = now() - t; if (d < best) best = d; }
  double g = ghz();
  printf("%-44s %5.2f cycles per 64 letters\n", name, best / 2000 / blocks * g * 1e9); }

int main(void)
{ for (int i = 0; i < 8192 + 64; i++) buf[i] = "roygbv"[(i * 7 + i / 3) % 6];
  uint8_t t[64] = {0}; t[34] = 4; t[39] = 3; t[47] = 1; t[50] = 6; t[54] = 5; t[57] = 2; tab = _mm512_loadu_si512(t);
  uint8_t u[64]; u[0] = 63; for (int j = 1; j < 64; j++) u[j] = 63 + j; up1 = _mm512_loadu_si512(u);
  for (int j = 1; j < 64; j++) u[j] = j - 1;
  rot1 = _mm512_loadu_si512(u);
  printf("clock %.2f GHz\n", ghz());
  run("one 64-byte load, aligned (add chain)", aligned_load, NB - 1);
  run("one 64-byte load, one byte back (split)", split_load, NB - 1);
  run("x5 block (aligned + split load)", x5_block, NB - 1);
  run("x5 block, aligned twin (wrong answer)", x5_twin, NB - 1);
  run("x5 block, count in vector lanes", x5_lanes, NB - 1);
  run("x6 block (aligned, valignq + vpshldq)", x6_block, NB);
  run("x6 block, count through memory", x6_memcount, NB);
  run("x7 block (aligned, vpermb + vpblendmb, popcnt)", x7_block, NB);
  run("block with vpermt2b shift", pt2_block, NB);
  run("one 64-byte load one byte back, byte 0 masked off", masked_load, NB - 1);
  run("one vpgatherdd of 16 aligned dwords (per gather)", gather16, NB);
  return 0; }
