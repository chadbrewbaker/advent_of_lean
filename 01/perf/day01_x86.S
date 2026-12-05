/* day01_x86.S: Advent of Lean Day 1, both parts, in x86-64 assembly (AVX-512F/BW/VL + VNNI, System V ABI).
   AI-assisted (Claude), human review required. NOT verified by Lean: checked by day01_x86.c against the
   Lean-proved answers and against the straightforward C on 6,121 inputs.

   int day01_avx512(const uint8_t *p, size_t n, uint8_t *region, uint64_t out[2])
     p, n     the input: records of three digits and '\n'
     region   28,416 writable bytes in the low 4 GB with (region + 5328) % 64 == 0; the counters of IDs
              0 .. 1023 are bytes region + 5328 .. region + 6351
     returns  0, with out[0] = part 1 and out[1] = part 2;
              1 if the input is not records of "ddd\n" (n % 4 != 0, n == 0, or a bad byte);
              2 if some ID occurs more than 255 times (a byte counter wrapped).
     The caller's slow path handles 1 and 2 (day01_x86.c).

   The algorithm is the one described in day01_x86.c. Per 16 records, the counting loop issues one 64-byte
   load, VPDPBUSD (16 counter addresses), VPSUBB + VPMAXUB (format check) and a 64-byte store of the addresses to
   a stack buffer; a second pass over each chunk of 1,024 records reads them back, MOV r32 + ADD byte [r64], 1
   per record (see .Lchunk for why two passes). */

        .intel_syntax noprefix
        .section .rodata
        .p2align 2
WT:     .long   0x00010A64              /* bytes 100, 10, 1, 0 */
PAT:    .long   0x0A303030              /* "000\n" */
LIM:    .long   0x00090909              /* largest byte - pattern: 9, 9, 9, 0 */
ONES:   .long   0x01010101

        .text
        .globl  day01_avx512
        .type   day01_avx512, @function
        .p2align 6

/* number of counters c (in zmm8 .. zmm23) with c PRED zmm25 -> rax (PRED: vpcmpub immediate) */
        .macro  COUNT pred
        vpxord  zmm2, zmm2, zmm2
        .irp    r, 8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23
        vpcmpub k1, zmm\r, zmm25, \pred
        vpaddb  zmm2{k1}, zmm2, zmm26
        .endr
        vpsadbw zmm2, zmm2, zmm0
        vextracti64x4 ymm3, zmm2, 1
        vpaddq  ymm2, ymm2, ymm3
        vextracti128 xmm3, ymm2, 1
        vpaddq  xmm2, xmm2, xmm3
        vpshufd xmm3, xmm2, 0x4e
        vpaddq  xmm2, xmm2, xmm3
        vmovq   rax, xmm2
        .endm

/* multiply r12 by the IDs of the counters with c PRED zmm25, smallest ID first, until r13 = 3 */
        .macro  PICK pred, done
        .irp    r, 8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23
        vpcmpub k1, zmm\r, zmm25, \pred
        kmovq   rax, k1
        test    rax, rax
        jz      2f
1:      tzcnt   rbx, rax
        add     rbx, 64 * (\r - 8)
        imul    r12, rbx
        inc     r13
        cmp     r13, 3
        je      \done
        blsr    rax, rax
        jnz     1b
2:
        .endr
        .endm

/* the four counter addresses in an xmm register, two per 64-bit move: ADD byte [r32] with the 32-bit address
   (the region is below 4 GB), SHR for the upper address. (Reading the addresses back from a 64-byte store
   instead, as a first version did, stalls on store forwarding: 133 cycles per 16 records.) */
#ifdef EXTRACT_ONLY
        .macro  LANE x, ra, rb, ea, eb, ta, tb
        vmovq   \ra, \x
        vpextrq \rb, \x, 1
        shr     \ra, 32
        shr     \rb, 32
        .endm
#elif !defined(NO67)
        .macro  LANE x, ra, rb, ea, eb, ta, tb
        vmovq   \ra, \x
        vpextrq \rb, \x, 1
        add     byte ptr [\ea], 1
        shr     \ra, 32
        add     byte ptr [\eb], 1
        shr     \rb, 32
        add     byte ptr [\ra], 1
        add     byte ptr [\rb], 1
        .endm
#else
        .macro  LANE x, ra, rb, ea, eb, ta, tb
        vmovq   \ra, \x
        vpextrq \rb, \x, 1
        mov     \ta\()d, \ea
        mov     \tb\()d, \eb
        shr     \ra, 32
        shr     \rb, 32
        add     byte ptr [\ta], 1
        add     byte ptr [\tb], 1
        add     byte ptr [\ra], 1
        add     byte ptr [\rb], 1
        .endm
#endif

/* byte maximum (VPMAXUB) or minimum (VPMINUB) of zmm1 -> eax */
        .macro  HREDUCE op
        vextracti64x4 ymm2, zmm1, 1
        \op     ymm1, ymm1, ymm2
        vextracti128 xmm2, ymm1, 1
        \op     xmm1, xmm1, xmm2
        vpsrldq xmm2, xmm1, 8
        \op     xmm1, xmm1, xmm2
        vpsrldq xmm2, xmm1, 4
        \op     xmm1, xmm1, xmm2
        vpsrldq xmm2, xmm1, 2
        \op     xmm1, xmm1, xmm2
        vpsrldq xmm2, xmm1, 1
        \op     xmm1, xmm1, xmm2
        vmovd   eax, xmm1
        movzx   eax, al
        .endm

day01_avx512:
        push    rbp
        mov     rbp, rsp
        push    rbx
        push    r12
        push    r13
        push    r14
        push    r15
        sub     rsp, 4096 + 64 + 40
        and     rsp, -64                /* [rsp]: the addresses of up to 1,024 records (64 blocks) */
        mov     r14, rcx                /* out */
        mov     eax, 1
        test    rsi, rsi
        jz      .Lret
        test    sil, 3
        jnz     .Lret

        lea     r8, [rdx + 5328]        /* the counters of IDs 0 .. 1023 */
        vpxord  zmm0, zmm0, zmm0
        .irp    k, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        vmovdqa64 [r8 + 64 * \k], zmm0
        .endr
        vpbroadcastd zmm31, dword ptr [rip + WT]
        vpbroadcastd zmm30, edx         /* dot-product accumulator: the region's address */
        vpbroadcastd zmm29, dword ptr [rip + PAT]
        vpxord  zmm28, zmm28, zmm28     /* format check: running byte maximum of p - "000\n" */
        vpbroadcastd zmm27, dword ptr [rip + LIM]
        vpbroadcastd zmm26, dword ptr [rip + ONES]

        mov     r9, rsi
        and     r9, -64                 /* bytes in whole 64-byte blocks */
        xor     ecx, ecx
        test    r9, r9
        jz      .Ltail

#ifdef EXTRACT_REGS
        .p2align 5
.Lcount:                                /* the one-pass version: addresses moved to GPRs (p0 / p5 bound) */
        vmovdqu8 zmm1, [rdi + rcx]
        vmovdqa64 zmm2, zmm30
        vpdpbusd zmm2, zmm1, zmm31      /* 16 counter addresses */
        vpsubb  zmm3, zmm1, zmm29
        vextracti32x4 xmm4, zmm2, 1
        vextracti32x4 xmm5, zmm2, 2
        vextracti32x4 xmm6, zmm2, 3
        vpmaxub zmm28, zmm28, zmm3
        LANE    xmm2, rax, rbx, eax, ebx, rsi, rdi
        LANE    xmm4, r10, r11, r10d, r11d, r8, r9
        LANE    xmm5, r12, r13, r12d, r13d, rsi, rdi
        LANE    xmm6, r15, rdx, r15d, edx, r8, r9
        add     rcx, 64
        cmp     rcx, r9
        jb      .Lcount
#else
        /* Two passes per chunk of up to 64 blocks: (1) the addresses of every record to the stack buffer, and
           the format check; (2) one load and one ADD byte per record. The stores of pass 1 have left the store
           buffer before pass 2 reads them, so the loads are plain L1 hits. Per record the core then needs two
           loads and one store, and stores (about 1.1 per cycle to scattered bytes on this core) set the pace. */
.Lchunk:
        lea     r10, [rcx + 4096]
        cmp     r10, r9
        cmova   r10, r9                 /* chunk end */
        mov     r11, rsp
        .p2align 5
.Lpass1:
        vmovdqu8 zmm1, [rdi + rcx]
        vmovdqa64 zmm2, zmm30
        vpdpbusd zmm2, zmm1, zmm31      /* 16 counter addresses */
        vpsubb  zmm3, zmm1, zmm29
        vmovdqa64 [r11], zmm2
        vpmaxub zmm28, zmm28, zmm3
        add     rcx, 64
        add     r11, 64
        cmp     rcx, r10
        jb      .Lpass1
        mov     rax, rsp
        .p2align 5
.Lpass2:
        .irp    k, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15
        mov     edx, dword ptr [rax + 4 * \k]
        add     byte ptr [rdx], 1
        .endr
        add     rax, 64
        cmp     rax, r11
        jb      .Lpass2
        cmp     rcx, r9
        jb      .Lchunk
#endif

.Ltail:
        mov     rax, rsi
        sub     rax, rcx                /* 0 .. 60 bytes left, a multiple of 4 */
        jz      .Lcheck
        mov     r11, -1
        bzhi    r11, r11, rax
        kmovq   k1, r11
        vmovdqa64 zmm1, zmm29           /* missing bytes read as "000\n" */
        vmovdqu8 zmm1{k1}, [rdi + rcx]
        vmovdqa64 zmm2, zmm30
        vpdpbusd zmm2, zmm1, zmm31
        vpsubb  zmm3, zmm1, zmm29
        vmovdqa64 [rsp], zmm2
        vpmaxub zmm28, zmm28, zmm3
        shr     rax, 2
        xor     edx, edx
1:      mov     r10d, dword ptr [rsp + 4 * rdx]
        add     byte ptr [r10], 1
        inc     rdx
        cmp     rdx, rax
        jb      1b

.Lcheck:
        vpcmpub k1, zmm28, zmm27, 6     /* any byte above its limit? */
        mov     eax, 1
        kortestq k1, k1
        jnz     .Lret

        /* the counters, and their sum against the number of records */
        .irp    r, 8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23
        vmovdqa64 zmm\r, [r8 + 64 * (\r - 8)]
        .endr
        vpsadbw zmm1, zmm8, zmm0
        .irp    r, 9,10,11,12,13,14,15,16,17,18,19,20,21,22,23
        vpsadbw zmm2, zmm\r, zmm0
        vpaddq  zmm1, zmm1, zmm2
        .endr
        vextracti64x4 ymm2, zmm1, 1
        vpaddq  ymm1, ymm1, ymm2
        vextracti128 xmm2, ymm1, 1
        vpaddq  xmm1, xmm1, xmm2
        vpshufd xmm2, xmm1, 0x4e
        vpaddq  xmm1, xmm1, xmm2
        vmovq   rax, xmm1
        mov     rdx, rsi
        shr     rdx, 2
        cmp     rax, rdx
        mov     eax, 2
        jne     .Lret

#ifdef STAGE_COUNT
        xor     eax, eax
        jmp     .Lret
#endif
        /* part 1: the level L = the largest count with at least three counters >= L */
        vpmaxub zmm1, zmm8, zmm9
        .irp    r, 10,11,12,13,14,15,16,17,18,19,20,21,22,23
        vpmaxub zmm1, zmm1, zmm\r
        .endr
        HREDUCE vpmaxub
        mov     r15d, eax
.Ltoplevel:
        vpbroadcastb zmm25, r15d
        test    r15d, r15d
        jz      .Ltoppick               /* level 0: every counter qualifies */
        COUNT   5                       /* >= */
        cmp     rax, 3
        jae     .Ltoppick
        dec     r15d
        jmp     .Ltoplevel
.Ltoppick:
        mov     r12d, 1
        xor     r13d, r13d
        PICK    6, .Ltopdone            /* above the level */
        PICK    0, .Ltopdone            /* at the level, smallest IDs first */
.Ltopdone:
        mov     [r14], r12

#ifdef STAGE_TOP
        xor     eax, eax
        jmp     .Lret
#endif
        /* part 2: on count - 1 (absent IDs wrap to 255), the level of the third smallest present */
        .irp    r, 8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23
        vpsubb  zmm\r, zmm\r, zmm26
        .endr
        mov     r15d, 254
        vpbroadcastb zmm25, r15d
        COUNT   2                       /* present: count - 1 <= 254 */
        xor     r12d, r12d
        cmp     rax, 3
        jb      .Lbotdone               /* fewer than three present IDs: part 2 is 0, as in v0 */
        vpminub zmm1, zmm8, zmm9
        .irp    r, 10,11,12,13,14,15,16,17,18,19,20,21,22,23
        vpminub zmm1, zmm1, zmm\r
        .endr
        HREDUCE vpminub
        mov     r15d, eax
.Lbotlevel:
        vpbroadcastb zmm25, r15d
        COUNT   2                       /* <= */
        cmp     rax, 3
        jae     .Lbotpick
        inc     r15d
        jmp     .Lbotlevel
.Lbotpick:
        mov     r12d, 1
        xor     r13d, r13d
        PICK    1, .Lbotdone            /* below the level */
        PICK    0, .Lbotdone            /* at the level, smallest IDs first */
.Lbotdone:
        mov     [r14 + 8], r12
        xor     eax, eax

.Lret:
        vzeroupper
        lea     rsp, [rbp - 40]
        pop     r15
        pop     r14
        pop     r13
        pop     r12
        pop     rbx
        pop     rbp
        ret
        .size   day01_avx512, .-day01_avx512
        .section .note.GNU-stack, "", @progbits
