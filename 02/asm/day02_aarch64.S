/* Day 2 (Fulminating Farmland), both parts, AArch64 with NEON (Apple M2 and any ARMv8 core).
   AI-assisted (Claude), human review required.  Written as assembly; no C anywhere.

   CONTRACT (the notation of clang's -fbounds-safety; read by check/memsafe.sh)
   contract: uint64_t d2_part1(const uint8_t *__counted_by(n) p, uint64_t n) __requires(n <= 4294967295);
   contract: uint64_t d2_part2(const uint8_t *__counted_by(n) p, uint64_t n);

   Meaning, for a program of n letters p[0..n) drawn from r o y g b v (Day02.parse):
     d2_part1(p, n) = Day02.answer  prog     (part 1; 0 when n = 0)
     d2_part2(p, n) = Day02.answer2 prog     (part 2; 0 when n = 0)
   Memory: reads only p[0..n) and this file's constants; writes nothing but registers.

   Lean entry points (AAPCS64, a borrowed ByteArray in x0): aoc_d2_part1(b) = d2_part1(b.data,
   b.size), aoc_d2_part2 likewise.  Lean 4.30 ByteArray: m_size at +8, m_data at +24.

   Per-letter model (02/Day02/AsmModel.lean) in the frame that starts at yellow:
     key = y 1, g 2, b 3, v 4, r 5, o 6 (the order of pmul(letter, 25): 33 47 82 166 194 231)
     part 1 = 6 * #{i : key(p[i]) <= key(p[i-1])} + key(p[n-1]) - 5, with p[-1] = red
     part 2 = 6n - 5 if some letter is orange, else 6n - 6 + min rot(p[i])  (rot: r 6, o 1, ...) */

#ifdef __APPLE__
#define SYM(x) _##x
#define PAGE(s) s@PAGE
#define PAGEOFF(s) s@PAGEOFF
#define END(f)
#define OBJ(f, n)
#else
#define SYM(x) x
#define PAGE(s) s
#define PAGEOFF(s) :lo12:s
#define END(f) .size f, .-f
#define OBJ(f, n) .type f, %object; .size f, n
#endif
/* END and OBJ give ELF sizes: where each function ends and how big each table is (asmsafe reads them) */

        .text
        .globl  SYM(d2_part1), SYM(d2_part2), SYM(aoc_d2_part1), SYM(aoc_d2_part2)
        .p2align 2

/* ---------------------------------------------------------------- Lean glue */
SYM(aoc_d2_part1):
        ldr     x1, [x0, #8]                  // n = b.size
        add     x0, x0, #24                   // p = b.data
        b       SYM(d2_part1)
SYM(aoc_d2_part2):
        ldr     x1, [x0, #8]
        add     x0, x0, #24
        b       SYM(d2_part2)

/* ---------------------------------------------------------------- part 1
   x0 = p, x1 = n.  x8 = i (bytes done).  v1 = 25 in every lane.  v2 = the previous block's
   keys (lane 15 is the previous letter).  v3..v6 = byte counters of four blocks in flight,
   v0 = 32-bit totals.  x10 = group trips left before the byte counters must be widened.    */
SYM(d2_part1):
        cbz     x1, .Lp1_zero
        cmp     x1, #16
        b.lo    .Lp1_scalar                   // fewer than 16 letters: one at a time
        movi    v1.16b, #25
        movi    v2.16b, #194                  // pmul('r', 25): red stands before letter 0
        movi    v0.2d, #0
        mov     x8, #0
.Lp1_chunk:
        movi    v3.2d, #0
        movi    v4.2d, #0
        movi    v5.2d, #0
        movi    v6.2d, #0
        mov     x10, #63                      // 63 trips x 4 blocks: each counter <= 63
.Lp1_group:                                   // 64 letters per trip
        add     x9, x8, #64
        cmp     x9, x1
        b.hi    .Lp1_flush
        add     x11, x0, x8
        ldp     q16, q17, [x11]
        ldp     q18, q19, [x11, #32]
        pmul    v16.16b, v16.16b, v1.16b      // keys, in color order from yellow
        pmul    v17.16b, v17.16b, v1.16b
        pmul    v18.16b, v18.16b, v1.16b
        pmul    v19.16b, v19.16b, v1.16b
        ext     v7.16b, v2.16b, v16.16b, #15  // each lane: the key of the letter before
        cmhs    v7.16b, v7.16b, v16.16b       // previous >= current: a wrap-around
        sub     v3.16b, v3.16b, v7.16b        // all ones is -1: count it
        ext     v7.16b, v16.16b, v17.16b, #15
        cmhs    v7.16b, v7.16b, v17.16b
        sub     v4.16b, v4.16b, v7.16b
        ext     v7.16b, v17.16b, v18.16b, #15
        cmhs    v7.16b, v7.16b, v18.16b
        sub     v5.16b, v5.16b, v7.16b
        ext     v7.16b, v18.16b, v19.16b, #15
        cmhs    v7.16b, v7.16b, v19.16b
        sub     v6.16b, v6.16b, v7.16b
        mov     v2.16b, v19.16b
        mov     x8, x9
        subs    x10, x10, #1
        b.ne    .Lp1_group
.Lp1_flush:                                   // widen: four counters add to at most 252
        add     v3.16b, v3.16b, v4.16b
        add     v5.16b, v5.16b, v6.16b
        add     v3.16b, v3.16b, v5.16b
        uaddlp  v3.8h, v3.16b
        uadalp  v0.4s, v3.8h
        cbz     x10, .Lp1_chunk               // stopped for the limit, not the end: go on
        movi    v3.2d, #0
.Lp1_block:                                   // the last 0..3 whole blocks of 16
        add     x9, x8, #16
        cmp     x9, x1
        b.hi    .Lp1_tail
        ldr     q16, [x0, x8]
        pmul    v16.16b, v16.16b, v1.16b
        ext     v7.16b, v2.16b, v16.16b, #15
        cmhs    v7.16b, v7.16b, v16.16b
        sub     v3.16b, v3.16b, v7.16b
        mov     v2.16b, v16.16b
        mov     x8, x9
        b       .Lp1_block
.Lp1_tail:                                    // r = n - i letters left, 0 <= r < 16, n >= 16
        subs    x9, x1, x8
        b.eq    .Lp1_sum
        sub     x11, x1, #16
        ldr     q16, [x0, x11]                // the last 16 letters, overlapping the done ones
        pmul    v16.16b, v16.16b, v1.16b
        ext     v7.16b, v16.16b, v16.16b, #15
        cmhs    v7.16b, v7.16b, v16.16b       // lane j >= 1 compares with letter j - 1
        adrp    x12, PAGE(d2_lane)
        add     x12, x12, PAGEOFF(d2_lane)
        ldr     q17, [x12]
        mov     w13, #16
        sub     w13, w13, w9                  // the fresh lanes are j >= 16 - r (all j >= 1)
        dup     v18.16b, w13
        cmhs    v17.16b, v17.16b, v18.16b
        and     v7.16b, v7.16b, v17.16b
        sub     v3.16b, v3.16b, v7.16b
.Lp1_sum:
        uaddlp  v3.8h, v3.16b
        uadalp  v0.4s, v3.8h
        addv    s0, v0.4s
        fmov    w9, s0                        // laps (n < 2^32)
        sub     x11, x1, #1
        ldrb    w12, [x0, x11]
        and     w12, w12, #31
        adrp    x13, PAGE(d2_key)
        add     x13, x13, PAGEOFF(d2_key)
        ldrb    w12, [x13, x12]               // key of the last letter
        mov     x13, #6
        madd    x9, x9, x13, x12              // 6 * laps + key(last)
        sub     x0, x9, #5
        ret
.Lp1_scalar:                                  // 1 <= n < 16
        adrp    x13, PAGE(d2_key)
        add     x13, x13, PAGEOFF(d2_key)
        mov     w10, #5                       // key of red
        mov     x9, #0                        // laps
        mov     x8, #0
.Lp1_sloop:
        ldrb    w12, [x0, x8]
        and     w12, w12, #31
        ldrb    w12, [x13, x12]
        cmp     w12, w10
        cinc    x9, x9, ls                    // key <= previous key: a wrap-around
        mov     w10, w12
        add     x8, x8, #1
        cmp     x8, x1
        b.lo    .Lp1_sloop
        mov     x13, #6
        madd    x9, x9, x13, x10
        sub     x0, x9, #5
        ret
.Lp1_zero:
        mov     x0, #0
        ret
        END(SYM(d2_part1))

/* ---------------------------------------------------------------- part 2 */
SYM(d2_part2):
        cbz     x1, .Lp2_zero
        mov     x8, #0
        movi    v1.16b, #111                  // 'o'
.Lp2_block:
        add     x9, x8, #16
        cmp     x9, x1
        b.hi    .Lp2_rest
        ldr     q16, [x0, x8]
        cmeq    v16.16b, v16.16b, v1.16b
        umaxv   b16, v16.16b
        fmov    w10, s16
        cbnz    w10, .Lp2_orange
        mov     x8, x9
        b       .Lp2_block
.Lp2_rest:                                    // the last n - i < 16 letters, one at a time
        cmp     x8, x1
        b.hs    .Lp2_min
        ldrb    w10, [x0, x8]
        cmp     w10, #111
        b.eq    .Lp2_orange
        add     x8, x8, #1
        b       .Lp2_rest
.Lp2_min:                                     // no orange: 6n - 6 + min rot
        adrp    x13, PAGE(d2_rot)
        add     x13, x13, PAGEOFF(d2_rot)
        mov     w11, #6
        mov     x8, #0
.Lp2_mloop:
        ldrb    w10, [x0, x8]
        and     w10, w10, #31
        ldrb    w10, [x13, x10]
        cmp     w10, w11
        csel    w11, w10, w11, lo
        add     x8, x8, #1
        cmp     x8, x1
        b.lo    .Lp2_mloop
        add     x9, x1, x1, lsl #1            // 3n
        lsl     x9, x9, #1                    // 6n
        add     x0, x9, x11
        sub     x0, x0, #6
        ret
.Lp2_orange:
        add     x9, x1, x1, lsl #1
        lsl     x9, x9, #1
        sub     x0, x9, #5                    // 6n - 5
        ret
.Lp2_zero:
        mov     x0, #0
        ret
        END(SYM(d2_part2))

/* ---------------------------------------------------------------- constants */
        .p2align 4
d2_lane:                                      // 0, 1, ..., 15
        .byte 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        OBJ(d2_lane, 16)
d2_key:                                       // key by (letter & 31): y 1, g 2, b 3, v 4, r 5, o 6
        .byte 0,0,3,0,0,0,0,2, 0,0,0,0,0,0,0,6, 0,0,5,0,0,0,4,0, 0,1,0,0,0,0,0,0
        OBJ(d2_key, 32)
d2_rot:                                       // rot by (letter & 31): o 1, y 2, g 3, b 4, v 5, r 6
        .byte 0,0,4,0,0,0,0,3, 0,0,0,0,0,0,0,1, 0,0,6,0,0,0,5,0, 0,2,0,0,0,0,0,0
        OBJ(d2_rot, 32)
#ifndef __APPLE__
        .section .note.GNU-stack,"",@progbits
#endif
