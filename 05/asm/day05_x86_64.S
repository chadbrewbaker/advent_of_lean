/* Day 5 (Rhythmic Factory), part 2, x86-64 with AVX-512 (F, BW, VBMI2) and POPCNT.
   AI-assisted (Claude), human review required.  Written as assembly; 05/perf/day05_fast.c only compiles the
   buttons into lane ops, calls these functions level by level, tests them against 05/day05.c and times them.

   CONTRACT (the notation of clang's -fbounds-safety)
   contract: uint64_t d5_presses(const uint16_t *__counted_by(32 * nblk) F, uint64_t nblk, const d5_op *__counted_by(nb) ops, uint64_t nb, uint16_t *__counted_by(32 * nblk * nb + 32) cand) __requires(nb <= 16);
   contract: void d5_mark(const uint16_t *__counted_by(n) cand, uint64_t n, uint8_t *__counted_by(10000) next);
   contract: uint64_t d5_pass(uint8_t *__counted_by(10048) next, uint8_t *__counted_by(10048) reach, uint16_t *__counted_by(10112) out);
   contract: uint64_t d5_sum(const uint8_t *__counted_by(10048) reach);

   d5_op (16 bytes): kind, k, a, mult, c, s, d1, delta (each 16 bits). For a screen 0 <= v <= 9999, a button's
   result w (a press past 9999 does nothing, so w = v then):
     0 app    v <= k ? v mult + a : v                  4 zero   0
     1 mul    v <= k ? v a : v                         5 id     v
     2 div    ((v c) >> 16) >> s  (vpmulhuw)           6 oct    v < 4096 ? v + 2 d1 + 36 d2 + 488 d3 : v
     3 shr    v >> s                                   7 rep    v + delta 10^k for each decimal digit k of v
                                                                equal to d1 (for d1 = 0: below the leading one)
   For app and mul, c holds lo: the result differs from v exactly when lo <= v <= k (the C side makes a button
   that never changes v id instead).
   d5_presses(F, nblk, ops, nb, cand): for every button and every v in F[0 .. 32 nblk), the results w != v,
     packed into cand (vpcompressw); returns how many.
   d5_mark(cand, n, next): next[w] = 1 for each w in cand[0 .. n).
   d5_pass(next, reach, out): the new frontier: every v < 10048 with next[v] and not reach[v], in order, into
     out; reach |= next; next = 0; returns how many.
   d5_sum(reach): the sum of v over reach[v] = 1, v < 10016.            */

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
        .globl  SYM(d5_presses), SYM(d5_mark), SYM(d5_pass), SYM(d5_sum)

/* ---------------------------------------------------------------- presses
   rdi = F, rsi = nblk, rdx = ops, rcx = nb, r8 = cand.  rax = candidates so far, r9 = button left,
   r10 = block, r11 = F + 64 * block.  zmm31 = 6554 (v / 10 = (v 6554) >> 16 for v <= 9999), zmm30 = 10.  */
.macro EMIT                                   /* zmm1 = results of block r10; keep those != v */
        vpcmpneqw %zmm0, %zmm1, %k1
        EMITK
.endm
.macro EMITK                                  /* k1 = the lanes whose result zmm1 differs from v */
        vpcompressw %zmm1, %zmm1{%k1}{z}
        vmovdqu16 %zmm1, (%r8,%rax,2)
        kmovd   %k1, %r11d
        popcntl %r11d, %r11d
        addq    %r11, %rax
.endm
.macro LOADV                                  /* zmm0 = block r10 of F */
        movq    %r10, %r11
        shlq    $6, %r11
        vmovdqu16 (%rdi,%r11), %zmm0
.endm
.macro NEXTBLK label
        incq    %r10
        cmpq    %rsi, %r10
        jb      \label
.endm
SYM(d5_presses):
        xorl    %eax, %eax
        testq   %rsi, %rsi
        jz      .Lp_ret
        testq   %rcx, %rcx
        jz      .Lp_ret
        movl    $6554, %r11d
        vpbroadcastw %r11d, %zmm31
        movl    $10, %r11d
        vpbroadcastw %r11d, %zmm30
        movq    %rcx, %r9
.Lp_button:
        movzwl  2(%rdx), %r11d
        vpbroadcastw %r11d, %zmm2             # k
        movzwl  4(%rdx), %r11d
        vpbroadcastw %r11d, %zmm3             # a
        movzwl  6(%rdx), %r11d
        vpbroadcastw %r11d, %zmm4             # mult
        movzwl  8(%rdx), %r11d
        vpbroadcastw %r11d, %zmm5             # c
        movzwl  10(%rdx), %r11d
        vpbroadcastw %r11d, %zmm6             # s
        movzwl  12(%rdx), %r11d
        vpbroadcastw %r11d, %zmm7             # d1
        movzwl  14(%rdx), %r11d
        vpbroadcastw %r11d, %zmm8             # delta
        vpmullw %zmm30, %zmm8, %zmm9          # delta 10
        vpmullw %zmm30, %zmm9, %zmm10         # delta 100
        vpmullw %zmm30, %zmm10, %zmm11        # delta 1000
        xorl    %r10d, %r10d
        movzwl  (%rdx), %r11d
        cmpl    $7, %r11d
        ja      .Lp_id
        leaq    .Lp_table(%rip), %rcx
        movslq  (%rcx,%r11,4), %r11
        addq    %rcx, %r11
        jmp     *%r11

.Lp_app:                                      # changed exactly when lo <= v <= k (c holds lo)
        vpsubw  %zmm5, %zmm2, %zmm12          # k - lo
1:      LOADV
        vpsubw  %zmm5, %zmm0, %zmm1
        vpcmpuw $2, %zmm12, %zmm1, %k1        # v - lo <= k - lo, unsigned
        vpmullw %zmm4, %zmm0, %zmm1
        vpaddw  %zmm3, %zmm1, %zmm1
        EMITK
        NEXTBLK 1b
        jmp     .Lp_done
.Lp_mul:
        vpsubw  %zmm5, %zmm2, %zmm12
1:      LOADV
        vpsubw  %zmm5, %zmm0, %zmm1
        vpcmpuw $2, %zmm12, %zmm1, %k1
        vpmullw %zmm3, %zmm0, %zmm1
        EMITK
        NEXTBLK 1b
        jmp     .Lp_done
.Lp_div:
        LOADV
        vpmulhuw %zmm5, %zmm0, %zmm1
        vpsrlvw %zmm6, %zmm1, %zmm1
        EMIT
        NEXTBLK .Lp_div
        jmp     .Lp_done
.Lp_shr:
        LOADV
        vpsrlvw %zmm6, %zmm0, %zmm1
        EMIT
        NEXTBLK .Lp_shr
        jmp     .Lp_done
.Lp_zero:
        LOADV
        vpxord  %zmm1, %zmm1, %zmm1
        EMIT
        NEXTBLK .Lp_zero
        jmp     .Lp_done
.Lp_oct:
        movl    $7, %r11d
        vpbroadcastw %r11d, %zmm13
        movl    $20, %r11d
        vpbroadcastw %r11d, %zmm14
        movl    $200, %r11d
        vpbroadcastw %r11d, %zmm15
        movl    $4088, %r11d                  # changed exactly when 8 <= v < 4096
        vpbroadcastw %r11d, %zmm16
        movl    $8, %r11d
        vpbroadcastw %r11d, %zmm12
        movl    $14, %r11d
        vpbroadcastw %r11d, %zmm21
1:      LOADV
        vpsrlw  $3, %zmm0, %zmm17             # u1 = v >> 3   (no masks: for v < 4096,
        vpsrlw  $6, %zmm0, %zmm18             # u2 = v >> 6    v + 2 u1 + 20 u2 + 200 u3 = v + 2 d1 + 36 d2 + 488 d3;
        vpsrlw  $9, %zmm0, %zmm19             # u3 = v >> 9    santa swar day5-oct-short)
        vpmullw %zmm14, %zmm18, %zmm18        # 20 u2
        vpmullw %zmm15, %zmm19, %zmm19        # 200 u3
        vpaddw  %zmm17, %zmm0, %zmm1
        vpaddw  %zmm17, %zmm1, %zmm1          # v + 2 u1
        vpaddw  %zmm19, %zmm18, %zmm18
        vpaddw  %zmm18, %zmm1, %zmm1
        vpsubw  %zmm12, %zmm0, %zmm20
        vpcmpuw $1, %zmm16, %zmm20, %k1       # v - 8 < 4088, unsigned
        EMITK
        NEXTBLK 1b
        jmp     .Lp_done
.Lp_rep:
        vptestmw %zmm7, %zmm7, %k6            # d1 != 0: no leading-zero test needed
1:      LOADV
        vpmulhuw %zmm31, %zmm0, %zmm17        # q1
        vpmulhuw %zmm31, %zmm17, %zmm18       # q2
        vpmulhuw %zmm31, %zmm18, %zmm19       # q3 (= digit 3)
        vpmullw %zmm30, %zmm17, %zmm20
        vpsubw  %zmm20, %zmm0, %zmm20         # digit 0
        vpmullw %zmm30, %zmm18, %zmm21
        vpsubw  %zmm21, %zmm17, %zmm21        # digit 1
        vpmullw %zmm30, %zmm19, %zmm22
        vpsubw  %zmm22, %zmm18, %zmm22        # digit 2
        vmovdqa64 %zmm0, %zmm1
        vpcmpeqw %zmm7, %zmm20, %k1
        vpaddw  %zmm8, %zmm1, %zmm1{%k1}
        vptestmw %zmm17, %zmm17, %k3          # digit 1 exists
        vptestmw %zmm18, %zmm18, %k4
        vptestmw %zmm19, %zmm19, %k5
        kord    %k6, %k3, %k3                 # with d1 != 0 an equal digit always exists
        kord    %k6, %k4, %k4
        kord    %k6, %k5, %k5
        vpcmpeqw %zmm7, %zmm21, %k1{%k3}
        vpaddw  %zmm9, %zmm1, %zmm1{%k1}
        vpcmpeqw %zmm7, %zmm22, %k1{%k4}
        vpaddw  %zmm10, %zmm1, %zmm1{%k1}
        vpcmpeqw %zmm7, %zmm19, %k1{%k5}
        vpaddw  %zmm11, %zmm1, %zmm1{%k1}
        EMIT
        NEXTBLK 1b
        jmp     .Lp_done
.Lp_id:                                       # nothing changes: no candidates
.Lp_done:
        addq    $16, %rdx
        decq    %r9
        jnz     .Lp_button
.Lp_ret:
        vzeroupper
        ret
END(SYM(d5_presses))

/* ---------------------------------------------------------------- marks: next[w] = 1 (8 per step) */
SYM(d5_mark):
        xorl    %ecx, %ecx
        movq    %rsi, %r8
        andq    $-8, %r8
        jz      2f
1:      movzwl  (%rdi,%rcx,2), %eax
        movzwl  2(%rdi,%rcx,2), %r9d
        movzwl  4(%rdi,%rcx,2), %r10d
        movzwl  6(%rdi,%rcx,2), %r11d
        movb    $1, (%rdx,%rax)
        movb    $1, (%rdx,%r9)
        movb    $1, (%rdx,%r10)
        movb    $1, (%rdx,%r11)
        movzwl  8(%rdi,%rcx,2), %eax
        movzwl  10(%rdi,%rcx,2), %r9d
        movzwl  12(%rdi,%rcx,2), %r10d
        movzwl  14(%rdi,%rcx,2), %r11d
        movb    $1, (%rdx,%rax)
        movb    $1, (%rdx,%r9)
        movb    $1, (%rdx,%r10)
        movb    $1, (%rdx,%r11)
        addq    $8, %rcx
        cmpq    %r8, %rcx
        jb      1b
2:      cmpq    %rsi, %rcx
        jae     4f
3:      movzwl  (%rdi,%rcx,2), %eax
        movb    $1, (%rdx,%rax)
        incq    %rcx
        cmpq    %rsi, %rcx
        jb      3b
4:      ret
END(SYM(d5_mark))

/* ---------------------------------------------------------------- the level pass
   rdi = next, rsi = reach, rdx = out.  64 bytes per step: new = next & ~reach; reach |= next; next = 0; the
   new positions (vpcompressw of v .. v+31 and v+32 .. v+63) go to out. Returns how many.                */
SYM(d5_pass):
        vmovdqu16 d5_iota(%rip), %zmm1        # 0 .. 31 as words
        movl    $32, %eax
        vpbroadcastw %eax, %zmm3
        vpaddw  %zmm3, %zmm1, %zmm2           # 32 .. 63
        vpaddw  %zmm3, %zmm3, %zmm3           # 64
        vpxord  %zmm4, %zmm4, %zmm4
        xorl    %eax, %eax                    # count
        xorl    %r8d, %r8d                    # v
.Lps_loop:
        vmovdqu8 (%rdi,%r8), %zmm5
        vptestmb %zmm5, %zmm5, %k2
        kortestq %k2, %k2
        jz      1f                            # nothing marked here
        vmovdqu8 (%rsi,%r8), %zmm6
        vmovdqu8 %zmm4, (%rdi,%r8)
        vptestnmb %zmm6, %zmm6, %k1
        kandq   %k2, %k1, %k1                 # new: marked and not reached
        vpord   %zmm5, %zmm6, %zmm6
        vmovdqu8 %zmm6, (%rsi,%r8)
        vpcompressw %zmm1, %zmm8{%k1}{z}
        vmovdqu16 %zmm8, (%rdx,%rax,2)
        kmovd   %k1, %r9d
        popcntl %r9d, %r9d
        addq    %r9, %rax
        kshiftrq $32, %k1, %k1
        vpcompressw %zmm2, %zmm8{%k1}{z}
        vmovdqu16 %zmm8, (%rdx,%rax,2)
        kmovd   %k1, %r9d
        popcntl %r9d, %r9d
        addq    %r9, %rax
1:      vpaddw  %zmm3, %zmm1, %zmm1           # positions of the next 64
        vpaddw  %zmm3, %zmm2, %zmm2
        addq    $64, %r8
        cmpq    $10048, %r8
        jb      .Lps_loop
        vzeroupper
        ret
END(SYM(d5_pass))

/* ---------------------------------------------------------------- the sum: v over every reach[v] (once, at the end) */
SYM(d5_sum):
        vmovdqu16 d5_iota(%rip), %zmm1
        movl    $32, %eax
        vpbroadcastw %eax, %zmm3
        vpxord  %zmm2, %zmm2, %zmm2
        xorl    %r8d, %r8d
1:      vpmovzxbw (%rdi,%r8), %zmm5           # reach as words
        vpmaddwd %zmm1, %zmm5, %zmm5          # v reach[v], pairs added: 32-bit
        vpaddd  %zmm5, %zmm2, %zmm2
        vpaddw  %zmm3, %zmm1, %zmm1
        addq    $32, %r8
        cmpq    $10016, %r8
        jb      1b
        vextracti64x4 $1, %zmm2, %ymm3
        vpaddd  %ymm3, %ymm2, %ymm2
        vextracti128 $1, %ymm2, %xmm3
        vpaddd  %xmm3, %xmm2, %xmm2
        vpshufd $0x4e, %xmm2, %xmm3
        vpaddd  %xmm3, %xmm2, %xmm2
        vpshufd $0xb1, %xmm2, %xmm3
        vpaddd  %xmm3, %xmm2, %xmm2
        vmovd   %xmm2, %eax
        vzeroupper
        ret
END(SYM(d5_sum))

        .section .rodata
        .p2align 6
.Lp_table:
        .long   .Lp_app - .Lp_table, .Lp_mul - .Lp_table, .Lp_div - .Lp_table, .Lp_shr - .Lp_table
        .long   .Lp_zero - .Lp_table, .Lp_id - .Lp_table, .Lp_oct - .Lp_table, .Lp_rep - .Lp_table
        .p2align 6
d5_iota:
        .irp i, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31
        .short \i
        .endr
OBJ(d5_iota, 64)
#ifndef __APPLE__
        .section .note.GNU-stack,"",@progbits
#endif
