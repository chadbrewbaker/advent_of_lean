/* Day 2 (Fulminating Farmland), both parts, x86-64 with AVX-512 BW/VBMI, GFNI and BMI2 (shlx).
   AI-assisted (Claude), human review required.  Written as assembly; no C anywhere.

   CONTRACT (the notation of clang's -fbounds-safety; read by check/memsafe.sh)
   contract: uint64_t d2_part1(const uint8_t *__counted_by(n) p, uint64_t n);
   contract: uint64_t d2_part2(const uint8_t *__counted_by(n) p, uint64_t n);

   Meaning, for a program of n letters p[0..n) drawn from r o y g b v (Day02.parse):
     d2_part1(p, n) = Day02.answer  prog     (part 1; 0 when n = 0)
     d2_part2(p, n) = Day02.answer2 prog     (part 2; 0 when n = 0)
   Memory: reads only p[0..n) and this file's constants; writes nothing but registers.
   On bytes that are not letters the results are unspecified, but the memory claim still holds.

   Lean entry points (System V ABI, a borrowed ByteArray in rdi):
     aoc_d2_part1(b) = d2_part1(b.data, b.size),  aoc_d2_part2(b) likewise.
   Lean 4.30's ByteArray object (lean.h, lean_sarray_object): m_size at +8, m_data at +24.

   Per-letter model (02/Day02/AsmModel.lean): rot = r 6, o 1, y 2, g 3, b 4, v 5.
     part 1 = 6 * #{i : rot(p[i]) <= rot(p[i-1])} + rot(p[n-1]) - 6, with p[-1] = red
     part 2 = 6n - 5 if some letter is orange, else 6n - 6 + min rot(p[i])            */

#ifdef __APPLE__
#define SYM(x) _##x
#define END(f)
#define OBJ(f, n)
#else
#define SYM(x) x
#define END(f) .size f, .-f
#define OBJ(f, n) .type f, %object; .size f, n
#endif
/* END and OBJ give ELF sizes: where each function ends and how big each table is (asmsafe reads them) */

        .text
        .globl  SYM(d2_part1), SYM(d2_part2), SYM(aoc_d2_part1), SYM(aoc_d2_part2)

/* ---------------------------------------------------------------- Lean glue */
SYM(aoc_d2_part1):
        movq    8(%rdi), %rsi                 # n = b.size
        leaq    24(%rdi), %rdi                # p = b.data
        jmp     SYM(d2_part1)
SYM(aoc_d2_part2):
        movq    8(%rdi), %rsi
        leaq    24(%rdi), %rdi
        jmp     SYM(d2_part2)

/* ---------------------------------------------------------------- part 1
   rdi = p, rsi = n.  r11 = i (bytes done).  rcx, r8, r9, r10 = wrap counts of the four
   blocks in flight.  zmm3 = the GF(2) matrix, zmm2 = the rotate-by-one index vector,
   zmm0 = the previous block's rotation (its byte 0 is the previous letter's rot).        */
SYM(d2_part1):
        xorl    %eax, %eax
        testq   %rsi, %rsi
        jz      .Lp1_ret                      # empty program: distance 0
        vpbroadcastq d2_gf(%rip), %zmm3       # letter -> rot, one bit-matrix per byte
        vmovdqu64 d2_rot1(%rip), %zmm2        # byte j <- byte j-1, byte 0 <- byte 63
        movl    $6, %eax
        vpbroadcastb %eax, %zmm0              # red (rot 6) stands before letter 0
        movl    $1, %eax
        kmovq   %rax, %k1                     # blend mask: byte 0 only
        xorl    %ecx, %ecx
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d
        xorl    %r11d, %r11d

.Lp1_256:                                     # four blocks of 64 letters per trip
        leaq    256(%r11), %rdx
        cmpq    %rsi, %rdx
        ja      .Lp1_64
        vmovdqu8 (%rdi,%r11), %zmm4
        vmovdqu8 64(%rdi,%r11), %zmm5
        vmovdqu8 128(%rdi,%r11), %zmm6
        vmovdqu8 192(%rdi,%r11), %zmm7
        vgf2p8affineqb $0, %zmm3, %zmm4, %zmm4    # h0..h3: rot of every letter
        vgf2p8affineqb $0, %zmm3, %zmm5, %zmm5
        vgf2p8affineqb $0, %zmm3, %zmm6, %zmm6
        vgf2p8affineqb $0, %zmm3, %zmm7, %zmm7
        vpermb  %zmm4, %zmm2, %zmm8           # s0..s3: each block rotated up one byte
        vpermb  %zmm5, %zmm2, %zmm9
        vpermb  %zmm6, %zmm2, %zmm10
        vpermb  %zmm7, %zmm2, %zmm11
        vpblendmb %zmm0, %zmm8, %zmm12{%k1}   # t0: s0 with byte 0 from the previous block
        vpblendmb %zmm8, %zmm9, %zmm13{%k1}   # t1: byte 0 = s0[0] = h0[63]
        vpblendmb %zmm9, %zmm10, %zmm14{%k1}
        vpblendmb %zmm10, %zmm11, %zmm15{%k1}
        vpcmpub $2, %zmm12, %zmm4, %k2        # bit j: h[j] <= t[j], a wrap-around
        vpcmpub $2, %zmm13, %zmm5, %k3
        vpcmpub $2, %zmm14, %zmm6, %k4
        vpcmpub $2, %zmm15, %zmm7, %k5
        kmovq   %k2, %rax
        popcntq %rax, %rax
        addq    %rax, %rcx
        kmovq   %k3, %rax
        popcntq %rax, %rax
        addq    %rax, %r8
        kmovq   %k4, %rax
        popcntq %rax, %rax
        addq    %rax, %r9
        kmovq   %k5, %rax
        popcntq %rax, %rax
        addq    %rax, %r10
        vmovdqa64 %zmm11, %zmm0               # the last rotation carries the last letter
        movq    %rdx, %r11
        jmp     .Lp1_256

.Lp1_64:                                      # one block of 64 at a time
        leaq    64(%r11), %rdx
        cmpq    %rsi, %rdx
        ja      .Lp1_tail
        vmovdqu8 (%rdi,%r11), %zmm4
        vgf2p8affineqb $0, %zmm3, %zmm4, %zmm4
        vpermb  %zmm4, %zmm2, %zmm8
        vpblendmb %zmm0, %zmm8, %zmm12{%k1}
        vpcmpub $2, %zmm12, %zmm4, %k2
        kmovq   %k2, %rax
        popcntq %rax, %rax
        addq    %rax, %rcx
        vmovdqa64 %zmm8, %zmm0
        movq    %rdx, %r11
        jmp     .Lp1_64

.Lp1_tail:                                    # the last 1..63 letters, masked
        movq    %rsi, %rdx
        subq    %r11, %rdx                    # m = n - i
        jz      .Lp1_sum
        movl    $1, %eax
        shlxq   %rdx, %rax, %rax
        decq    %rax                          # (1 << m) - 1: the low m bits
        kmovq   %rax, %k3
        vmovdqu8 (%rdi,%r11), %zmm4{%k3}{z}   # bytes past the end are not read
        vgf2p8affineqb $0, %zmm3, %zmm4, %zmm4
        vpermb  %zmm4, %zmm2, %zmm8
        vpblendmb %zmm0, %zmm8, %zmm12{%k1}
        vpcmpub $2, %zmm12, %zmm4, %k2{%k3}   # only the m real letters count
        kmovq   %k2, %rax
        popcntq %rax, %rax
        addq    %rax, %rcx

.Lp1_sum:                                     # 6 * laps + rot(last) - 6
        addq    %r8, %rcx
        addq    %r9, %rcx
        addq    %r10, %rcx
        movzbl  -1(%rdi,%rsi), %eax
        andl    $31, %eax
        leaq    d2_rot(%rip), %rdx
        movzbl  (%rdx,%rax), %eax
        leaq    (%rcx,%rcx,2), %rcx
        leaq    -6(%rax,%rcx,2), %rax
        vzeroupper
.Lp1_ret:
        ret
        END(SYM(d2_part1))

/* ---------------------------------------------------------------- part 2
   An orange anywhere gives 6n - 5 (Day02.answer2_closed: maxKey = 5).  Otherwise the
   scalar pass finds min rot and returns 6n - 6 + min (orange-free programs are rare).    */
SYM(d2_part2):
        xorl    %eax, %eax
        testq   %rsi, %rsi
        jz      .Lp2_ret
        movl    $111, %eax                    # 'o'
        vpbroadcastb %eax, %zmm1
        xorl    %r11d, %r11d
.Lp2_64:
        leaq    64(%r11), %rdx
        cmpq    %rsi, %rdx
        ja      .Lp2_tail
        vpcmpeqb (%rdi,%r11), %zmm1, %k1
        kortestq %k1, %k1
        jnz     .Lp2_orange
        movq    %rdx, %r11
        jmp     .Lp2_64
.Lp2_tail:
        movq    %rsi, %rdx
        subq    %r11, %rdx
        jz      .Lp2_min
        movl    $1, %eax
        shlxq   %rdx, %rax, %rax
        decq    %rax
        kmovq   %rax, %k2
        vmovdqu8 (%rdi,%r11), %zmm0{%k2}{z}
        vpcmpeqb %zmm0, %zmm1, %k1{%k2}
        kortestq %k1, %k1
        jnz     .Lp2_orange
.Lp2_min:
        movl    $6, %ecx                      # min rot so far
        leaq    d2_rot(%rip), %rdx
        xorl    %r11d, %r11d
.Lp2_loop:
        movzbl  (%rdi,%r11), %eax
        andl    $31, %eax
        movzbl  (%rdx,%rax), %eax
        cmpl    %ecx, %eax
        cmovbl  %eax, %ecx
        incq    %r11
        cmpq    %rsi, %r11
        jb      .Lp2_loop
        leaq    (%rsi,%rsi,2), %rax
        leaq    -6(%rcx,%rax,2), %rax         # 6n - 6 + min
        vzeroupper
        ret
.Lp2_orange:
        leaq    (%rsi,%rsi,2), %rax
        leaq    -5(%rax,%rax), %rax           # 6n - 5
        vzeroupper
.Lp2_ret:
        ret
        END(SYM(d2_part2))

/* ---------------------------------------------------------------- constants */
        .p2align 6
d2_rot1:                                      # vpermb indices: byte j <- byte (j - 1) mod 64
        .byte 63
        .irp j, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62
        .byte \j
        .endr
        OBJ(d2_rot1, 64)
d2_gf:                                        # rows of the 8x8 bit matrix: r o y g b v -> 6 1 2 3 4 5
        .quad 0x043E210000000000
        OBJ(d2_gf, 8)
d2_rot:                                       # rot by (letter & 31): o 15, y 25, g 7, b 2, v 22, r 18
        .byte 0,0,4,0,0,0,0,3, 0,0,0,0,0,0,0,1, 0,0,6,0,0,0,5,0, 0,2,0,0,0,0,0,0
        OBJ(d2_rot, 32)
#ifndef __APPLE__
        .section .note.GNU-stack,"",@progbits
#endif
