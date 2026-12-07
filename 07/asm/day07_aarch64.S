/* Day 7 (Lava Flows): the line passes, AArch64.
   AI-assisted (Claude), human review required.  Written as assembly; 07/perf/day07_fast.c finds the
   newlines, calls d7_parse, turns the keys into ids, tests it against its C twin (parse_v2) and times it.

   CONTRACT (the notation of clang's -fbounds-safety)
   contract: void d7_parse(d7_io *io) __requires(io->n >= 1 && io->n <= 2048);
     with io->T __counted_by(io->nl[io->n - 1] + 8), io->nl __counted_by(n), K1, KA, KB, R, Q __counted_by(n),
     KL __counted_by(3 * 2048), KC __counted_by(3).

   The same contract and method as 07/asm/day07_x86_64.S. d7_io: T, nl, n, K1, KA, KB, R, KL, KC, Q.
   Lines [L, nl[i]) of the three kinds
       NAME is at X,Y          NAME is +DX,-DY from M          NAME is between A and B
   (names of 1..7 capital letters, numbers of 1..7 digits, at numbers maybe with '-', lines of at least 8
   bytes, T readable 8 bytes past every line). R[i] (24 bytes: n, a, b, kind, x, y) gets kind (0 at,
   1 relative, 2 between), x and y (0 for between). K1 = the first name, KA = M or A, KB = B; KL[2048 k + j]
   = the j-th line of kind k, KC[k] = how many; Q[i] = the offset after the first name.
   Pass 1 sorts the lines by kind with csel and cinc (no branch on the kind); one pass per kind follows.          */

#ifdef __APPLE__
#define SYM(x) _##x
#define END(f)
#else
#define SYM(x) x
#define END(f) .size f, .-f
        .section .note.GNU-stack,"",%progbits
#endif

        .text
        .globl  SYM(d7_parse)

/* x5 = the first digit of a number. w7 = its value; x5 moves past the digits. Uses x8, x15. */
.macro DIGITS
        ldr     x7, [x5]
        eor     x7, x7, x10                     // digits 0..9, the terminator not
        and     x8, x7, x11
        rbit    x8, x8
        clz     x8, x8
        and     x8, x8, #0xfffffffffffffff8     // 8 len
        mov     x15, #64
        sub     x15, x15, x8
        lsl     x7, x7, x15                     // the digits at the top, zeros (leading '0's) below
        add     x5, x5, x8, lsr #3
        add     x8, x7, x7, lsl #2              // SWAR: 10 v + (v >> 8), then quads, then the eight
        lsr     x15, x7, #8
        add     x7, x15, x8, lsl #1
        lsr     x8, x7, #16
        and     x7, x7, x12
        and     x8, x8, x12
        mul     x8, x8, x14
        madd    x7, x7, x13, x8
        lsr     x7, x7, #32
.endm
/* the number at x5 with an optional '-' (at lines); w6 = value. Uses x7, x8, x15, x16. */
.macro NUMOPT
        ldrb    w16, [x5]
        cmp     w16, #'-'
        cset    w16, eq
        add     x5, x5, x16
        DIGITS
        cmp     w16, #0
        cneg    w6, w7, ne
.endm
/* the number at x5 after its sign (relative lines) */
.macro NUMSIGN
        ldrb    w16, [x5]
        cmp     w16, #'-'
        cset    w16, eq
        add     x5, x5, #1
        DIGITS
        cmp     w16, #0
        cneg    w6, w7, ne
.endm
/* x6 = the name that ends at offset x7 of T. Uses x15, x16. */
.macro LASTNAME
        add     x15, x19, x7
        ldur    x6, [x15, #-8]
        bic     x16, x9, x6
        orr     x16, x16, #1
        clz     x16, x16                        // 8 letters + 1
        mov     x15, #65
        sub     x15, x15, x16
        lsr     x6, x6, x15
.endm

        .p2align 4
/* x19 T, x20 nl, x21 n, x22 K1, x23 KA, x24 KB, x25 R, x26 KL, x27 Q.
   x9 0x40.., x10 0x30.., x11 0xF0.., x12 0x000000FF000000FF, x13 100 + 10^6 << 32, x14 1 + 10^4 << 32. */
SYM(d7_parse):
        stp     x19, x20, [sp, #-96]!
        stp     x21, x22, [sp, #16]
        stp     x23, x24, [sp, #32]
        stp     x25, x26, [sp, #48]
        stp     x27, x28, [sp, #64]
        ldr     x1, [x0, #64]
        str     x1, [sp, #80]                   // KC
        ldp     x19, x20, [x0]
        ldp     x21, x22, [x0, #16]
        ldp     x23, x24, [x0, #32]
        ldp     x25, x26, [x0, #48]
        ldr     x27, [x0, #72]
        mov     x9, #0x4040404040404040
        mov     x10, #0x3030303030303030
        mov     x11, #0xF0F0F0F0F0F0F0F0
        mov     x12, #0x000000FF000000FF
        movz    x13, #0x0064
        movk    x13, #0x4240, lsl #32
        movk    x13, #0x000F, lsl #48
        movz    x14, #0x0001
        movk    x14, #0x2710, lsl #32
/* pass 1: x0 i, x1 L, x2 ca, x3 cr, x4 cb, x17 = -1, x18 unused (Apple reserves it) */
        mov     x0, #0
        mov     x1, #0
        mov     x2, #0
        mov     x3, #0
        mov     x4, #0
        mov     x17, #-1
        add     x5, x25, #12                    // &R[0].kind, stepping by 24
1:      ldr     x6, [x19, x1]                   // the first name
        bic     x7, x9, x6
        rbit    x7, x7
        clz     x7, x7                          // 8 n1 + 6
        and     x8, x7, #0x78                   // 8 n1
        lsl     x8, x17, x8
        bic     x6, x6, x8                      // key1
        str     x6, [x22, x0, lsl #3]           // K1
        add     w7, w1, w7, lsr #3              // q = L + n1
        str     w7, [x27, x0, lsl #2]           // Q
        add     w8, w7, #4
        ldrb    w15, [x19, w8, uxtw]            // the kind letter
        ldr     w8, [x20, x0, lsl #2]           // the newline
        add     w1, w8, #1                      // next L
        cmp     w15, #'b'
        cset    w16, eq                         // isB
        csel    x6, x4, x3, eq                  // the slot: cb or cr ...
        cinc    x4, x4, eq                      // cb += isB
        sub     x3, x3, x16
        cmp     w15, #'a'
        cinc    w16, w16, ne                    // kind = isB + (letter != 'a')
        cinc    x3, x3, ne                      // cr += 1 - isA - isB
        csel    x6, x2, x6, eq                  // ... or ca
        cinc    x2, x2, eq                      // ca += isA
        str     w16, [x5], #24                  // R[i].kind
        add     x6, x6, x16, lsl #11
        str     w0, [x26, x6, lsl #2]           // KL[kind][slot] = i
        add     x0, x0, #1
        cmp     x0, x21
        b.lo    1b
        ldr     x5, [sp, #80]
        stp     w2, w3, [x5]                    // KC
        str     w4, [x5, #8]
/* pass 2, at: x0 t, x1 i */
        mov     x0, #0
        cbz     x2, 3f
2:      ldr     w1, [x26, x0, lsl #2]
        ldr     w5, [x27, x1, lsl #2]
        add     x5, x19, x5
        add     x5, x5, #7                      // " is at "
        NUMOPT
        mov     w17, w6
        add     x5, x5, #1                      // the comma
        NUMOPT
        mov     x8, #24
        madd    x8, x1, x8, x25
        stp     w17, w6, [x8, #16]
        add     x0, x0, #1
        cmp     x0, x2
        b.lo    2b
/* pass 3, relative */
3:      add     x2, x26, #2048 * 4
        mov     x0, #0
        cbz     x3, 5f
4:      ldr     w1, [x2, x0, lsl #2]
        ldr     w5, [x27, x1, lsl #2]
        add     x5, x19, x5
        add     x5, x5, #4                      // " is "
        NUMSIGN
        mov     w17, w6
        add     x5, x5, #1
        NUMSIGN
        mov     x8, #24
        madd    x8, x1, x8, x25
        stp     w17, w6, [x8, #16]
        ldr     w7, [x20, x1, lsl #2]           // the newline
        LASTNAME
        str     x6, [x23, x1, lsl #3]           // KA = M
        add     x0, x0, #1
        cmp     x0, x3
        b.lo    4b
/* pass 4, between */
5:      add     x2, x2, #2048 * 4
        mov     x0, #0
        cbz     x4, 7f
6:      ldr     w1, [x2, x0, lsl #2]
        ldr     w5, [x27, x1, lsl #2]
        add     x5, x19, x5
        ldur    x6, [x5, #12]                   // the name after " is between "
        bic     x7, x9, x6
        rbit    x7, x7
        clz     x7, x7
        and     x7, x7, #0xfffffffffffffff8
        mov     x8, #64
        sub     x8, x8, x7
        lsl     x6, x6, x8
        lsr     x6, x6, x8
        str     x6, [x23, x1, lsl #3]           // KA = A
        ldr     w7, [x20, x1, lsl #2]           // the newline
        LASTNAME
        str     x6, [x24, x1, lsl #3]           // KB = B
        mov     x8, #24
        madd    x8, x1, x8, x25
        str     xzr, [x8, #16]                  // x = y = 0
        add     x0, x0, #1
        cmp     x0, x4
        b.lo    6b
7:      ldp     x27, x28, [sp, #64]
        ldp     x25, x26, [sp, #48]
        ldp     x23, x24, [sp, #32]
        ldp     x21, x22, [sp, #16]
        ldp     x19, x20, [sp], #96
        ret
END(SYM(d7_parse))
