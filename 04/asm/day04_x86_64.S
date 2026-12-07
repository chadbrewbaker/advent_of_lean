/* Day 4 (Perilous Pier), both parts, x86-64 with AVX-512 (F, BW, VBMI, VBMI2) and BMI2/POPCNT.
   AI-assisted (Claude), human review required.  Written as assembly; the C in 04/perf/day04_fast.c only
   calls it, tests it against 04/day04.c's loops and times it.

   CONTRACT (the notation of clang's -fbounds-safety; read by check/memsafe.sh)
   contract: int64_t d4_split_pos(const uint8_t *__counted_by(n + 64) s, uint64_t n, uint16_t *__counted_by(n + 64) pos) __requires(n >= 1 && n <= 60000);
   contract: int64_t d4_p1(const uint8_t *__counted_by(n + 256) s, const uint16_t *__counted_by(nl + 72) pos, uint64_t nl, uint64_t n) __requires(nl >= 1 && nl % 64 == 0);
   contract: uint64_t d4_join(const uint8_t *__counted_by(n + 64) s, uint64_t n, uint8_t *__counted_by(n + 64) J);
   contract: uint64_t d4_probe(const uint8_t *__counted_by(m + 128) J, uint64_t m, uint64_t p);
   contract: uint64_t d4_exact(const uint8_t *__counted_by(m + p + 128) J, uint64_t m, uint64_t p) __requires(p >= 1);

   Meaning (text s[0..n) of lines of r o y g b v ? separated by '\n'; Day04/Spec.lean, Day04/Part2.lean):
     d4_split_pos(s, n, pos) = number of lines nl, with pos[k] = the index of line k's newline (n for a last
       line without one); -1 if some 64 bytes hold more than 32 newlines (the caller then uses 04/day04.c).
     d4_p1(s, pos, nl, n): pos[-1] = 0xffff and pos[nl..nl+72) continue pos[nl-1] + 1, + 2, ... (empty lines,
       which are subtracted); nl a multiple of 64. Returns Day04.answer of the lines, or -1 if a line has
       more than 8 cells.
     d4_join(s, n, J): writes the cells without newlines, each doubled (2c: a color 0xc4..0xf2, '?' 0x7e),
       to J[0..m) and returns m.
     d4_probe(J, m, p): the least q in [p, m) such that no lane l < 64 has J[l], J[q + l] both colors and
       different (no conflict in class l mod q); m if none. J[m..m+128) must be 0x7e.
     d4_exact(J, m, p): 1 if every class mod p holds at most one color, else 0. J[m..m+p+128) must be 0x7e.

   Codes (Day04/Roofline2.lean, `code_conflict`): for cells a, b in {r,o,y,g,b,v,?}, the signed byte
   (2a ^ 2b) is > 0 exactly when a and b are both colors and differ.                                     */

#ifdef __APPLE__
#define SYM(x) _##x
#define END(f)
#define OBJ(f, n)
#else
#define SYM(x) x
#define END(f) .size f, .-f
#define OBJ(f, n) .type f, %object; .size f, n
#endif

        .text
        .globl  SYM(d4_split_pos), SYM(d4_p1), SYM(d4_join), SYM(d4_probe), SYM(d4_exact)

/* ---------------------------------------------------------------- line ends
   rdi = s, rsi = n, rdx = pos.  rcx = count, r8 = o (bytes done), r9 = more-than-32 flag.
   Per 64 bytes: the newline mask, vpcompressb of the byte numbers 0..63 under it, widened to 16 bits,
   plus o, stored at pos + count.                                                                       */
SYM(d4_split_pos):
        movq    $-1, %rax
        testq   %rsi, %rsi
        jz      .Lsp_ret
        cmpq    $60000, %rsi
        ja      .Lsp_ret
        vmovdqu64 d4_iota(%rip), %zmm1
        movl    $10, %eax
        vpbroadcastb %eax, %zmm2              # '\n'
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
.Lsp_loop:
        vpcmpeqb (%rdi,%r8), %zmm2, %k1
        movq    %rsi, %r10
        subq    %r8, %r10                     # bytes left
        movl    $64, %r11d
        cmpq    %r11, %r10
        cmovaq  %r11, %r10                    # min(left, 64)
        movq    $-1, %r11
        bzhiq   %r10, %r11, %r11              # the bytes before n
        kmovq   %k1, %rax
        andq    %r11, %rax
        kmovq   %rax, %k1
        vpcompressb %zmm1, %zmm3{%k1}{z}      # the newlines' byte numbers, packed
        vpmovzxbw %ymm3, %zmm4
        vpbroadcastw %r8d, %zmm5
        vpaddw  %zmm5, %zmm4, %zmm4
        vmovdqu16 %zmm4, (%rdx,%rcx,2)
        popcntq %rax, %rax
        cmpq    $32, %rax
        seta    %r10b
        orb     %r10b, %r9b
        addq    %rax, %rcx
        addq    $64, %r8
        cmpq    %rsi, %r8
        jb      .Lsp_loop
        movq    $-1, %rax
        testb   %r9b, %r9b
        jnz     .Lsp_ret
        cmpb    $10, -1(%rdi,%rsi)
        je      1f
        movw    %si, (%rdx,%rcx,2)            # the last line has no newline
        incq    %rcx
1:      movq    %rcx, %rax
.Lsp_ret:
        vzeroupper
        ret
END(SYM(d4_split_pos))

/* ---------------------------------------------------------------- part 1
   rdi = s, rsi = pos, rdx = nl, rcx = n.  r8 = k (first line of the group), rax = total.
   r12 = empty lines (L = 0), r13 = lines longer than 8 (callee-saved, pushed).
   Per group of 64 lines:
   1. eight times, 8 lines: from 128 bytes of text at the first line's start, vpermi2b picks cell j of
      line i into byte 8j + i (index = line i's start - base + j); cells past a line's end become '?'.
   2. an 8 x 8 qword transpose (unpack, then two rounds of vpermt2q) of those 8 registers gives
      R[j] = cell j of all 64 lines; R += R.
   3. for d = 1..7: M = signed max over j of R[j] ^ R[j+d]; D_d = (M > 0), a 64-bit mask in k_d.
   4. in general registers: bad_p = OR of D_d over the multiples d of p; total += popcount(bad_1 & ...
      & bad_q) for q = 1..7.
   Returns nl - empty + total (Day04/Roofline2.lean, `cost_eq_one_add_count`), or -1.                  */
SYM(d4_p1):
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        pushq   %rbx
        pushq   %rbp
        pushq   %rdx                                  # nl (rdx is a popcount temporary below)
        vmovdqu64 d4_ia(%rip), %zmm30         # qword permutes of the transpose
        vmovdqu64 d4_ib(%rip), %zmm29
        vmovdqu64 d4_il(%rip), %zmm28
        vmovdqu64 d4_ih(%rip), %zmm27
        movl    $0x3f3f3f3f, %eax
        vpbroadcastd %eax, %zmm26             # '?'
        vmovdqu64 d4_jv(%rip), %zmm25         # byte 8j + i = j
        vmovdqu64 d4_tb(%rip), %zmm24         # byte 8j + i = 2i (vpermb: the low byte of word i)
        movl    $1, %eax
        vpbroadcastw %eax, %zmm23             # 1 in every word
        movl    $8, %eax
        vpbroadcastw %eax, %zmm22             # 8 in every word
        vpxord  %zmm20, %zmm20, %zmm20        # 0
        xorl    %eax, %eax
        xorl    %r8d, %r8d
        xorl    %r12d, %r12d
        xorl    %r13d, %r13d

/* checks for the 32 lines from r8 + off: empty lines (L = 0) counted in r12, L > 8 flagged in r13 */
.macro CHECK32 off
        vmovdqu16 \off*2(%rsi,%r8,2), %zmm8           # ends
        vmovdqu16 \off*2-2(%rsi,%r8,2), %zmm9         # ends of the lines before
        vpaddw  %zmm23, %zmm9, %zmm9                  # starts
        vpsubw  %zmm9, %zmm8, %zmm8                   # L
        vptestnmw %zmm8, %zmm8, %k1
        kmovd   %k1, %r9d
        popcntl %r9d, %r9d
        addq    %r9, %r12
        vpcmpuw $6, %zmm22, %zmm8, %k2
        kmovd   %k2, %r9d
        orl     %r9d, %r13d
.endm

/* eight lines r8 + off .. + 7: cell j of line i into byte 8j + i of dst ('?' past the line's end) */
.macro SLOT8 dst, off
        vmovdqu \off*2(%rsi,%r8,2), %xmm8             # ends
        vmovdqu \off*2-2(%rsi,%r8,2), %xmm9           # ends of the lines before
        vpaddw  %xmm23, %xmm9, %xmm9                  # starts S (0xffff + 1 = 0)
        vpsubw  %xmm9, %xmm8, %xmm8                   # L = E - S
        vmovd   %xmm9, %r9d
        movzwl  %r9w, %r9d                            # base = the first line's start
        cmpq    %rcx, %r9
        cmovaq  %rcx, %r9                             # never past n
        vpbroadcastw %xmm9, %xmm10
        vpsubw  %xmm10, %xmm9, %xmm9                  # S - base (0..72)
        vpermb  %zmm9, %zmm24, \dst                   # byte 8j + i = line i's S - base
        vpaddb  %zmm25, \dst, \dst                    # + j: where cell j of line i is
        vpermb  %zmm8, %zmm24, %zmm8                  # byte 8j + i = line i's L
        vpcmpub $1, %zmm8, %zmm25, %k3                # j < L
        vmovdqu8 (%rdi,%r9), %zmm14
        vmovdqu8 64(%rdi,%r9), %zmm15
        vpermi2b %zmm15, %zmm14, \dst                 # the cells
        vpblendmb \dst, %zmm26, \dst{%k3}             # '?' past each line's end
.endm

/* M = max over the pairs (R[j], R[j+d]); k = (M > 0) */
.macro PAIR a, b
        vpxorq  \b, \a, %zmm9
        vpmaxsb %zmm9, %zmm8, %zmm8
.endm

.Lp1_group:
        CHECK32 0
        CHECK32 32
        SLOT8   %zmm0, 0
        SLOT8   %zmm1, 8
        SLOT8   %zmm2, 16
        SLOT8   %zmm3, 24
        SLOT8   %zmm4, 32
        SLOT8   %zmm5, 40
        SLOT8   %zmm6, 48
        SLOT8   %zmm7, 56
        vpunpcklqdq %zmm1, %zmm0, %zmm8               # 8 x 8 qword transpose
        vpunpckhqdq %zmm1, %zmm0, %zmm9
        vpunpcklqdq %zmm3, %zmm2, %zmm10
        vpunpckhqdq %zmm3, %zmm2, %zmm11
        vpunpcklqdq %zmm5, %zmm4, %zmm12
        vpunpckhqdq %zmm5, %zmm4, %zmm13
        vpunpcklqdq %zmm7, %zmm6, %zmm14
        vpunpckhqdq %zmm7, %zmm6, %zmm15
        vmovdqa64 %zmm8, %zmm16
        vpermt2q %zmm10, %zmm30, %zmm16               # q0, q4 of lines 0..31
        vpermt2q %zmm10, %zmm29, %zmm8                # q2, q6
        vmovdqa64 %zmm9, %zmm17
        vpermt2q %zmm11, %zmm30, %zmm17               # q1, q5
        vpermt2q %zmm11, %zmm29, %zmm9                # q3, q7
        vmovdqa64 %zmm12, %zmm18
        vpermt2q %zmm14, %zmm30, %zmm18               # the same for lines 32..63
        vpermt2q %zmm14, %zmm29, %zmm12
        vmovdqa64 %zmm13, %zmm19
        vpermt2q %zmm15, %zmm30, %zmm19
        vpermt2q %zmm15, %zmm29, %zmm13
        vmovdqa64 %zmm16, %zmm0
        vpermt2q %zmm18, %zmm28, %zmm0                # R0
        vpermt2q %zmm18, %zmm27, %zmm16               # R4
        vmovdqa64 %zmm8, %zmm2
        vpermt2q %zmm12, %zmm28, %zmm2                # R2
        vpermt2q %zmm12, %zmm27, %zmm8                # R6
        vmovdqa64 %zmm17, %zmm1
        vpermt2q %zmm19, %zmm28, %zmm1                # R1
        vpermt2q %zmm19, %zmm27, %zmm17               # R5
        vmovdqa64 %zmm9, %zmm3
        vpermt2q %zmm13, %zmm28, %zmm3                # R3
        vpermt2q %zmm13, %zmm27, %zmm9                # R7
        vpaddb  %zmm0, %zmm0, %zmm0                   # codes 2c
        vpaddb  %zmm1, %zmm1, %zmm1
        vpaddb  %zmm2, %zmm2, %zmm2
        vpaddb  %zmm3, %zmm3, %zmm3
        vpaddb  %zmm16, %zmm16, %zmm4
        vpaddb  %zmm17, %zmm17, %zmm5
        vpaddb  %zmm8, %zmm8, %zmm6
        vpaddb  %zmm9, %zmm9, %zmm7
        vpxorq  %zmm1, %zmm0, %zmm8                   # d = 1
        PAIR    %zmm1, %zmm2
        PAIR    %zmm2, %zmm3
        PAIR    %zmm3, %zmm4
        PAIR    %zmm4, %zmm5
        PAIR    %zmm5, %zmm6
        PAIR    %zmm6, %zmm7
        vpcmpgtb %zmm20, %zmm8, %k1
        vpxorq  %zmm2, %zmm0, %zmm8                   # d = 2
        PAIR    %zmm1, %zmm3
        PAIR    %zmm2, %zmm4
        PAIR    %zmm3, %zmm5
        PAIR    %zmm4, %zmm6
        PAIR    %zmm5, %zmm7
        vpcmpgtb %zmm20, %zmm8, %k2
        vpxorq  %zmm3, %zmm0, %zmm8                   # d = 3
        PAIR    %zmm1, %zmm4
        PAIR    %zmm2, %zmm5
        PAIR    %zmm3, %zmm6
        PAIR    %zmm4, %zmm7
        vpcmpgtb %zmm20, %zmm8, %k3
        vpxorq  %zmm4, %zmm0, %zmm8                   # d = 4
        PAIR    %zmm1, %zmm5
        PAIR    %zmm2, %zmm6
        PAIR    %zmm3, %zmm7
        vpcmpgtb %zmm20, %zmm8, %k4
        vpxorq  %zmm5, %zmm0, %zmm8                   # d = 5
        PAIR    %zmm1, %zmm6
        PAIR    %zmm2, %zmm7
        vpcmpgtb %zmm20, %zmm8, %k5
        vpxorq  %zmm6, %zmm0, %zmm8                   # d = 6
        PAIR    %zmm1, %zmm7
        vpcmpgtb %zmm20, %zmm8, %k6
        vpxorq  %zmm7, %zmm0, %zmm8                   # d = 7
        vpcmpgtb %zmm20, %zmm8, %k7
        kmovq   %k1, %r9                              # D1 .. D7
        kmovq   %k2, %r10
        kmovq   %k3, %r11
        kmovq   %k4, %r14
        kmovq   %k5, %r15
        kmovq   %k6, %rbx
        kmovq   %k7, %rbp
        orq     %rbx, %r11                            # bad_3 = D3 | D6
        orq     %r14, %r10
        orq     %rbx, %r10                            # bad_2 = D2 | D4 | D6
        orq     %r15, %r9
        orq     %rbp, %r9
        orq     %r10, %r9
        orq     %r11, %r9                             # bad_1 = every D
        popcntq %r9, %rdx
        addq    %rdx, %rax
        andq    %r10, %r9
        popcntq %r9, %rdx
        addq    %rdx, %rax
        andq    %r11, %r9
        popcntq %r9, %rdx
        addq    %rdx, %rax
        andq    %r14, %r9
        popcntq %r9, %rdx
        addq    %rdx, %rax
        andq    %r15, %r9
        popcntq %r9, %rdx
        addq    %rdx, %rax
        andq    %rbx, %r9
        popcntq %r9, %rdx
        addq    %rdx, %rax
        andq    %rbp, %r9
        popcntq %r9, %rdx
        addq    %rdx, %rax
        movq    (%rsp), %rdx                          # nl
        addq    $64, %r8
        cmpq    %rdx, %r8
        jb      .Lp1_group
        addq    %rdx, %rax                            # + nl
        subq    %r12, %rax                            # - empty lines
        movq    $-1, %r9
        testl   %r13d, %r13d
        cmovnzq %r9, %rax                             # a line of more than 8 cells: -1
        popq    %rdx
        popq    %rbp
        popq    %rbx
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        vzeroupper
        ret
END(SYM(d4_p1))

/* ---------------------------------------------------------------- part 2: join
   rdi = s, rsi = n, rdx = J.  rcx = m, r8 = o.  Per 64 bytes: vpcompressb of the non-newline bytes
   (and only those before n), doubled, stored at J + m.                                               */
SYM(d4_join):
        movl    $10, %eax
        vpbroadcastb %eax, %zmm2
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        testq   %rsi, %rsi
        jz      .Ljn_done
.Ljn_loop:
        vmovdqu8 (%rdi,%r8), %zmm0
        vpcmpneqb %zmm2, %zmm0, %k1
        movq    %rsi, %r10
        subq    %r8, %r10
        movl    $64, %r11d
        cmpq    %r11, %r10
        cmovaq  %r11, %r10
        movq    $-1, %r11
        bzhiq   %r10, %r11, %r11
        kmovq   %k1, %rax
        andq    %r11, %rax
        kmovq   %rax, %k1
        vpcompressb %zmm0, %zmm1{%k1}{z}
        vpaddb  %zmm1, %zmm1, %zmm1                   # codes 2c
        vmovdqu8 %zmm1, (%rdx,%rcx)
        popcntq %rax, %rax
        addq    %rax, %rcx
        addq    $64, %r8
        cmpq    %rsi, %r8
        jb      .Ljn_loop
.Ljn_done:
        movq    %rcx, %rax
        vzeroupper
        ret
END(SYM(d4_join))

/* ---------------------------------------------------------------- part 2: probe
   rdi = J, rsi = m, rdx = p.  zmm0 = J[0..64).  For q = p, p+1, ...: conflict = some lane of
   (J[0..64) ^ J[q..q+64)) > 0 as a signed byte (lane l compares cells l and l + q: one class mod q).  */
SYM(d4_probe):
        vmovdqu8 (%rdi), %zmm0
        vpxord  %zmm1, %zmm1, %zmm1
        movq    %rdx, %rax
        cmpq    %rsi, %rax
        jae     .Lpr_done
.Lpr_loop:
        vpxorq  (%rdi,%rax), %zmm0, %zmm2
        vpcmpgtb %zmm1, %zmm2, %k1
        kortestq %k1, %k1
        jz      .Lpr_done                             # no conflict seen: q needs the exact check
        incq    %rax
        cmpq    %rsi, %rax
        jb      .Lpr_loop
.Lpr_done:
        vzeroupper
        ret
END(SYM(d4_probe))

/* ---------------------------------------------------------------- part 2: exact
   rdi = J, rsi = m, rdx = p.  For each column chunk c (64 lanes) and every row k (k p < m):
   mx = unsigned max of J[k p + c + l], mn = unsigned min of J[k p + c + l] ^ 0x80. A column is
   consistent exactly when mx ^ 0x80 = mn (Day04/Roofline2.lean, `exact_column`). Lanes with c + l >= p
   hold later rows of class c + l - p, so nothing is masked; J is padded with 0x7e ('?').
   Stops at the first chunk with an inconsistent column.                                              */
SYM(d4_exact):
        movl    $0x80808080, %eax
        vpbroadcastd %eax, %zmm3
        movl    $0x7e7e7e7e, %eax
        vpbroadcastd %eax, %zmm4
        movl    $0xfefefefe, %eax
        vpbroadcastd %eax, %zmm5
        xorl    %ecx, %ecx                            # c
.Lex_chunk:
        vmovdqa64 %zmm4, %zmm0                        # mx
        vmovdqa64 %zmm5, %zmm1                        # mn
        leaq    (%rdi,%rcx), %r8                      # J + c + k p
        xorl    %r9d, %r9d                            # k p
.Lex_row:
        vmovdqu8 (%r8), %zmm2
        vpmaxub %zmm2, %zmm0, %zmm0
        vpxorq  %zmm3, %zmm2, %zmm2
        vpminub %zmm2, %zmm1, %zmm1
        addq    %rdx, %r8
        addq    %rdx, %r9
        cmpq    %rsi, %r9
        jb      .Lex_row
        vpternlogq $0x96, %zmm3, %zmm1, %zmm0         # mx ^ mn ^ 0x80
        vptestmb %zmm0, %zmm0, %k1
        xorl    %eax, %eax
        kortestq %k1, %k1
        jnz     .Lex_ret                              # an inconsistent column: p fails
        addq    $64, %rcx
        cmpq    %rdx, %rcx
        jb      .Lex_chunk
        movl    $1, %eax
.Lex_ret:
        vzeroupper
        ret
END(SYM(d4_exact))

/* ---------------------------------------------------------------- constants */
        .section .rodata
        .p2align 6
d4_iota:                                      /* 0, 1, ..., 63 */
        .irp i, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
        .byte \i
        .endr
        .irp i, 32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63
        .byte \i
        .endr
OBJ(d4_iota, 64)
d4_ia:  .quad 0, 1, 8, 9, 4, 5, 12, 13
OBJ(d4_ia, 64)
d4_ib:  .quad 2, 3, 10, 11, 6, 7, 14, 15
OBJ(d4_ib, 64)
d4_il:  .quad 0, 1, 2, 3, 8, 9, 10, 11
OBJ(d4_il, 64)
d4_ih:  .quad 4, 5, 6, 7, 12, 13, 14, 15
OBJ(d4_ih, 64)
d4_jv:                                        /* byte 8j + i = j */
        .irp j, 0,1,2,3,4,5,6,7
        .byte \j, \j, \j, \j, \j, \j, \j, \j
        .endr
OBJ(d4_jv, 64)
d4_tb:                                        /* byte 8j + i = 2i (the low byte of word i) */
        .rept 8
        .byte 0, 2, 4, 6, 8, 10, 12, 14
        .endr
OBJ(d4_tb, 64)
#ifndef __APPLE__
        .section .note.GNU-stack,"",@progbits
#endif
