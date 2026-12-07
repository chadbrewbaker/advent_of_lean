/* Day 7 (Lava Flows): the line passes, x86-64 with BMI1/BMI2 and LZCNT.
   AI-assisted (Claude), human review required.  Written as assembly; 07/perf/day07_fast.c finds the
   newlines, calls d7_parse, turns the keys into ids, tests it against its C twin (parse_v2) and times it.

   CONTRACT (the notation of clang's -fbounds-safety)
   contract: void d7_parse(d7_io *io) __requires(io->n >= 1 && io->n <= 2048);
     with io->T __counted_by(io->nl[io->n - 1] + 8), io->nl __counted_by(n), K1, KA, KB, R, Q __counted_by(n),
     KL __counted_by(3 * 2048), KC __counted_by(3).

   d7_io: T, nl, n, K1, KA, KB, R, KL, KC, Q (8-byte fields, in that order). Line i of T is [L, nl[i])
   with L = 0 for i = 0 and nl[i - 1] + 1 after; every line is one of
       NAME is at X,Y          NAME is +DX,-DY from M          NAME is between A and B
   with names of 1..7 capital letters and numbers of 1..7 digits (at numbers may carry a '-'), at least 8
   bytes long, and T readable 8 bytes past every line. Keys are the letters of a name, first letter in the
   low byte. R[i] (24 bytes: n, a, b, kind, x, y as int32) gets kind (0 at, 1 relative, 2 between) and,
   for at and relative lines x and y, for between lines x = y = 0. K1[i] = the first name; KA[i] = M or A; KB[i] = B.
   KL[2048 k + j] = the j-th line of kind k, KC[k] = how many. Q[i] = the offset after the first name.

   Four passes. The first sorts the lines by kind without a branch on the kind (the three counters stay in
   registers, a cmov picks the slot, setcc and adds count). Then one pass per kind does only that kind's work: two numbers
   (at), two signed numbers and the last name (relative), two names (between).                        */

#ifdef __APPLE__
#define SYM(x) _##x
#define END(f)
#else
#define SYM(x) x
#define END(f) .size f, .-f
        .section .note.GNU-stack,"",@progbits
#endif

        .section .rodata
        .p2align 3
C40:    .quad 0x4040404040404040        /* bit 6 of every byte: letters have it, ' ' '\n' 0 do not */
C30:    .quad 0x3030303030303030        /* '0' in every byte */
CF0:    .quad 0xF0F0F0F0F0F0F0F0        /* a digit xor '0' has no high nibble; ',' ' ' '\n' do */
M1:     .quad 0x000000FF000000FF
K1C:    .quad 0x000F424000000064        /* 100 + 1000000 << 32 */
K2C:    .quad 0x0000271000000001        /* 1 + 10000 << 32 */

        .text
        .globl  SYM(d7_parse)

/* r11 = the first digit of a number. eax = its value; r11 moves past the digits. Uses r12, r13, r14. */
.macro DIGITS
        movq    (%r11), %r14
        xorq    C30(%rip), %r14                 /* digits 0..9, the terminator not */
        movq    %r14, %r13
        andq    CF0(%rip), %r13
        tzcntq  %r13, %r13
        andl    $-8, %r13d                      /* 8 len */
        movl    $64, %r12d
        subl    %r13d, %r12d
        shlxq   %r12, %r14, %r14                /* the digits at the top, zeros (leading '0's) below */
        shrl    $3, %r13d
        addq    %r13, %r11
        leaq    (%r14,%r14,4), %r12             /* SWAR: 10 v + (v >> 8), then quads, then the eight */
        shrq    $8, %r14
        leaq    (%r14,%r12,2), %r14
        movq    %r14, %r12
        shrq    $16, %r12
        andq    M1(%rip), %r14
        andq    M1(%rip), %r12
        imulq   K1C(%rip), %r14
        imulq   K2C(%rip), %r12
        leaq    (%r14,%r12), %rax
        shrq    $32, %rax
.endm
/* the number at r11 with an optional '-' (at lines) */
.macro NUMOPT
        xorl    %r15d, %r15d
        cmpb    $'-', (%r11)
        sete    %r15b
        addq    %r15, %r11
        DIGITS
        negl    %r15d                           /* neg ? -v : v */
        xorl    %r15d, %eax
        subl    %r15d, %eax
.endm
/* the number at r11 after its sign '+' or '-' (relative lines) */
.macro NUMSIGN
        xorl    %r15d, %r15d
        cmpb    $'-', (%r11)
        sete    %r15b
        incq    %r11
        DIGITS
        negl    %r15d
        xorl    %r15d, %eax
        subl    %r15d, %eax
.endm
/* rd = the name that ends at offset r10 of T (rdi); uses r12, r13 */
.macro LASTNAME rd
        movq    -8(%rdi,%r10), \rd
        andnq   C40(%rip), \rd, %r13
        orq     $1, %r13
        lzcntq  %r13, %r13                      /* 8 letters + 1 */
        movl    $65, %r12d
        subl    %r13d, %r12d
        shrxq   %r12, \rd, \rd
.endm

        .p2align 4
SYM(d7_parse):
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        movq    %rdi, %rbx                      /* rbx = io */
        movq    0(%rbx), %rdi                   /* T */
        movq    8(%rbx), %rsi                   /* nl */
/* pass 1. rcx = i, edx = L, r8 = ca, r9 = cr, r10 = cb (counters), r13 = K1, r14 = Q, r15 = KL,
   rbp = &R[i].kind (steps by 24), rax/r11/r12 scratch */
        xorl    %ecx, %ecx
        xorl    %edx, %edx
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d
        movq    24(%rbx), %r13
        movq    72(%rbx), %r14
        movq    56(%rbx), %r15
        movq    48(%rbx), %rbp
        addq    $12, %rbp
        .p2align 4
1:      movq    (%rdi,%rdx), %r11               /* the first name */
        andnq   C40(%rip), %r11, %r12
        tzcntq  %r12, %r12                      /* 8 n1 + 6 */
        andl    $-8, %r12d
        bzhiq   %r12, %r11, %r11
        movq    %r11, (%r13,%rcx,8)             /* K1 */
        shrl    $3, %r12d
        addl    %edx, %r12d                     /* q */
        movl    %r12d, (%r14,%rcx,4)            /* Q */
        movzbl  4(%rdi,%r12), %r12d             /* the kind letter */
        movl    (%rsi,%rcx,4), %edx
        incl    %edx                            /* next L */
        xorl    %r11d, %r11d
        movq    %r9, %rax                       /* the slot: cr ... */
        cmpb    $'b', %r12b
        sete    %r11b                           /* isB */
        cmoveq  %r10, %rax                      /* ... or cb */
        addq    %r11, %r10                      /* cb += isB */
        subq    %r11, %r9
        cmpb    $'a', %r12b
        cmoveq  %r8, %rax                       /* ... or ca */
        setne   %r12b
        movzbl  %r12b, %r12d                    /* letter != 'a' */
        addq    %r12, %r9                       /* cr += 1 - isA - isB */
        addq    %r12, %r11                      /* kind = isB + (letter != 'a') */
        leaq    1(%r8), %r8
        subq    %r12, %r8                       /* ca += isA */
        movl    %r11d, (%rbp)                   /* R[i].kind */
        addq    $24, %rbp
        shlq    $11, %r11
        addq    %r11, %rax
        movl    %ecx, (%r15,%rax,4)             /* KL[kind][slot] = i */
        incq    %rcx
        cmpq    16(%rbx), %rcx
        jb      1b
        movq    64(%rbx), %rax
        movl    %r8d, 0(%rax)                   /* KC */
        movl    %r9d, 4(%rax)
        movl    %r10d, 8(%rax)
        movq    %r9, -8(%rsp)                   /* (red zone: cr, cb) */
        movq    %r10, -16(%rsp)
        movq    48(%rbx), %rbp                  /* R */
/* pass 2, at: rcx = t < ca (r8), rsi = KL, rdx = Q, rbp = R */
        movq    56(%rbx), %rsi
        movq    72(%rbx), %rdx
        xorl    %ecx, %ecx
        testq   %r8, %r8
        jz      3f
        .p2align 4
2:      movl    (%rsi,%rcx,4), %r9d             /* i */
        movl    (%rdx,%r9,4), %r11d
        leaq    7(%rdi,%r11), %r11              /* " is at " */
        NUMOPT
        leaq    (%r9,%r9,2), %r10
        movl    %eax, 16(%rbp,%r10,8)           /* x */
        incq    %r11                            /* the comma */
        NUMOPT
        movl    %eax, 20(%rbp,%r10,8)           /* y */
        incq    %rcx
        cmpq    %r8, %rcx
        jb      2b
/* pass 3, relative: rcx = t < cr, rsi = KL + 2048, r8 = nl, r9 = i, rax/r10-r15 scratch */
3:      addq    $8192, %rsi
        movq    8(%rbx), %r8
        xorl    %ecx, %ecx
        cmpq    $0, -8(%rsp)
        je      5f
        .p2align 4
4:      movl    (%rsi,%rcx,4), %r9d
        movl    (%rdx,%r9,4), %r11d
        leaq    4(%rdi,%r11), %r11              /* " is " */
        NUMSIGN
        leaq    (%r9,%r9,2), %r10
        movl    %eax, 16(%rbp,%r10,8)
        incq    %r11
        NUMSIGN
        movl    %eax, 20(%rbp,%r10,8)
        movl    (%r8,%r9,4), %r10d              /* the newline */
        LASTNAME %r14
        movq    32(%rbx), %rax
        movq    %r14, (%rax,%r9,8)              /* KA = M */
        incq    %rcx
        cmpq    -8(%rsp), %rcx
        jb      4b
/* pass 4, between: two names */
5:      addq    $8192, %rsi
        xorl    %ecx, %ecx
        cmpq    $0, -16(%rsp)
        je      7f
        movq    32(%rbx), %r15                  /* KA */
        .p2align 4
6:      movl    (%rsi,%rcx,4), %r9d
        movl    (%rdx,%r9,4), %r11d
        movq    12(%rdi,%r11), %r14             /* the name after " is between " */
        andnq   C40(%rip), %r14, %r12
        tzcntq  %r12, %r12
        andl    $-8, %r12d
        bzhiq   %r12, %r14, %r14
        movq    %r14, (%r15,%r9,8)              /* KA = A */
        leaq    (%r9,%r9,2), %r10
        movq    $0, 16(%rbp,%r10,8)             /* x = y = 0 */
        movl    (%r8,%r9,4), %r10d
        LASTNAME %r14
        movq    40(%rbx), %rax
        movq    %r14, (%rax,%r9,8)              /* KB = B */
        incq    %rcx
        cmpq    -16(%rsp), %rcx
        jb      6b
7:      popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
END(SYM(d7_parse))
