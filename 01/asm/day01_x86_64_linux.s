# Day 1 (Dusty Shed), the whole program: x86-64 Linux, no libc, no C.
# AI-assisted (Claude), human review required.
#
#   as day01_x86_64_linux.s -o build/day01.o && ld build/day01.o -o build/day01   (01/asm/build.sh)
#   build/day01 [input.txt]
#
# Prints   part 1: <product of the three most common IDs>
#          part 2: <product of the three least common IDs, among those that occur>
# or "not determined" for a part whose answer is not unique (a tie at third place; Day01.StrictTop3,
# Day01.StrictBot3). Exit status 0 on success, 1 if the file can't be read, 2 for a bad input.
#
# The input: IDs below 1000 written in decimal, separated by any non-digit bytes (Day01's fastHist
# reading: digits accumulate, any other byte ends a number). Up to 1 MiB.
#
# CONTRACT (the notation of clang's -fbounds-safety; for asmsafe)
# contract: uint64_t d1_count(const uint8_t *__counted_by(n) p, uint64_t n, uint32_t *__counted_by(1000) counts);
# contract: void d1_select(const uint32_t *__counted_by(1000) counts, uint64_t *__counted_by(8) keys);
# contract: uint64_t d1_answers(const uint64_t *__counted_by(8) keys, uint64_t *__counted_by(2) out);

        .set    BUFSZ, 1048576
        .set    SYS_read, 0
        .set    SYS_write, 1
        .set    SYS_close, 3
        .set    SYS_openat, 257
        .set    SYS_exit_group, 231
        .set    AT_FDCWD, -100

        .text
        .globl  _start

# ------------------------------------------------------------------ the program
_start:
        movq    (%rsp), %rax                  # argc
        leaq    default_path(%rip), %rsi
        cmpq    $2, %rax
        jb      1f
        movq    16(%rsp), %rsi                # argv[1]
1:      movl    $SYS_openat, %eax             # fd = openat(AT_FDCWD, path, O_RDONLY)
        movq    $AT_FDCWD, %rdi
        xorl    %edx, %edx
        xorl    %r10d, %r10d
        syscall
        testq   %rax, %rax
        js      .Lcant_read
        movq    %rax, %r12                    # fd
        xorl    %r13d, %r13d                  # bytes read so far
.Lread:
        movl    $BUFSZ, %edx
        subq    %r13, %rdx                    # room left
        jz      .Ltoo_big
        movl    $SYS_read, %eax               # read(fd, buf + n, room)
        movq    %r12, %rdi
        leaq    buf(%rip), %rsi
        addq    %r13, %rsi
        syscall
        testq   %rax, %rax
        js      .Lcant_read
        jz      .Lread_done
        addq    %rax, %r13
        jmp     .Lread
.Lread_done:
        movl    $SYS_close, %eax              # close(fd)
        movq    %r12, %rdi
        syscall

        leaq    buf(%rip), %rdi               # count every ID
        movq    %r13, %rsi
        leaq    counts(%rip), %rdx
        call    d1_count
        testq   %rax, %rax
        jnz     .Lbad_input

        leaq    counts(%rip), %rdi            # pick the winners
        leaq    keys(%rip), %rsi
        call    d1_select
        leaq    keys(%rip), %rdi
        leaq    answers(%rip), %rsi
        call    d1_answers
        movq    %rax, %r14                    # bit 0: part 1 determined, bit 1: part 2

        leaq    out(%rip), %rdi               # "part 1: ...\npart 2: ...\n"
        leaq    msg_part1(%rip), %rsi
        call    append_str
        movq    answers(%rip), %rsi
        movq    %r14, %rax
        andq    $1, %rax
        call    append_answer
        leaq    msg_part2(%rip), %rsi
        call    append_str
        movq    answers+8(%rip), %rsi
        movq    %r14, %rax
        shrq    $1, %rax
        call    append_answer
        leaq    out(%rip), %rsi
        movq    %rdi, %rdx
        subq    %rsi, %rdx                    # length
        movl    $SYS_write, %eax              # write(1, out, length)
        movl    $1, %edi
        syscall
        xorl    %edi, %edi
        jmp     .Lexit

.Lcant_read:
        leaq    msg_cant_read(%rip), %rsi
        movl    $msg_cant_read_len, %edx
        movl    $1, %r12d
        jmp     .Lfail
.Ltoo_big:
        leaq    msg_too_big(%rip), %rsi
        movl    $msg_too_big_len, %edx
        movl    $2, %r12d
        jmp     .Lfail
.Lbad_input:
        leaq    msg_bad_id(%rip), %rsi
        movl    $msg_bad_id_len, %edx
        movl    $2, %r12d
.Lfail:
        movl    $SYS_write, %eax              # write(2, message, length)
        movl    $2, %edi
        syscall
        movl    %r12d, %edi
.Lexit:
        movl    $SYS_exit_group, %eax         # exit_group(status)
        syscall

# append_str(rdi = dst, rsi = NUL-terminated src) -> rdi = dst + length
append_str:
        movzbl  (%rsi), %eax
        testb   %al, %al
        jz      2f
        movb    %al, (%rdi)
        incq    %rdi
        incq    %rsi
        jmp     append_str
2:      ret

# append_answer(rdi = dst, rsi = value, rax = determined?) -> rdi past "value\n" or "not determined\n"
append_answer:
        testq   %rax, %rax
        jnz     3f
        leaq    msg_undetermined(%rip), %rsi
        jmp     append_str
3:      leaq    digits+20(%rip), %r8          # write the digits backwards into a scratch area
        movq    %rsi, %rax
        movl    $10, %ecx
4:      xorl    %edx, %edx
        divq    %rcx
        addb    $48, %dl
        decq    %r8
        movb    %dl, (%r8)
        testq   %rax, %rax
        jnz     4b
        leaq    digits+20(%rip), %r9
5:      movzbl  (%r8), %eax                   # copy them forwards
        movb    %al, (%rdi)
        incq    %rdi
        incq    %r8
        cmpq    %r9, %r8
        jb      5b
        movb    $10, (%rdi)
        incq    %rdi
        ret

# ------------------------------------------------------------------ the kernels
# d1_count(rdi = p, rsi = n, rdx = counts[1000]) -> rax = 0, or 1 if some ID is 1000 or more.
# Digits accumulate; any other byte ends a number (if digits were seen) and bumps its counter.
        .globl  d1_count
d1_count:
        xorl    %r8d, %r8d                    # the number being read
        xorl    %r9d, %r9d                    # 1 once it has a digit
        xorl    %ecx, %ecx                    # i
.Lc_loop:
        cmpq    %rsi, %rcx
        jae     .Lc_end
        movzbl  (%rdi,%rcx), %r10d
        subl    $48, %r10d
        cmpl    $9, %r10d
        ja      .Lc_other                     # not a digit (unsigned: below '0' wraps high)
        imull   $10, %r8d, %r8d
        addl    %r10d, %r8d
        cmpl    $999, %r8d
        ja      .Lc_bad                       # an ID of 1000 or more
        movl    $1, %r9d
        incq    %rcx
        jmp     .Lc_loop
.Lc_other:
        testl   %r9d, %r9d
        jz      .Lc_next
        incl    (%rdx,%r8,4)                  # counts[id] += 1
        xorl    %r8d, %r8d
        xorl    %r9d, %r9d
.Lc_next:
        incq    %rcx
        jmp     .Lc_loop
.Lc_end:
        testl   %r9d, %r9d                    # a number running into the end of the file
        jz      .Lc_ok
        incl    (%rdx,%r8,4)
.Lc_ok:
        xorl    %eax, %eax
        ret
.Lc_bad:
        movl    $1, %eax
        ret
        .size   d1_count, .-d1_count

# d1_select(rdi = counts[1000], rsi = keys[8]): the four largest and four smallest nonzero keys.
# One pass over the 1000 counters keeps the four largest and the four smallest nonzero counts, each
# as a key count << 32 | id (so keys order by count first). Each counter goes through a chain of
# compare-exchanges (cmov, no branches): the key is inserted and the one that falls off is dropped.
# A zero count enters the top chain as 0 and the bottom chain as all ones, so it changes neither.
        .globl  d1_select
d1_select:
        pushq   %rbx
        pushq   %rbp
        pushq   %r12
        pushq   %r13
        pushq   %r14
        pushq   %r15
        xorl    %r8d, %r8d                    # t1 >= t2 >= t3 >= t4: the four largest keys
        xorl    %r9d, %r9d
        xorl    %r10d, %r10d
        xorl    %r11d, %r11d
        movq    $-1, %r12                     # b1 <= b2 <= b3 <= b4: the four smallest keys
        movq    $-1, %r13
        movq    $-1, %r14
        movq    $-1, %r15
        xorl    %ecx, %ecx                    # id
.Ls_loop:
        movl    (%rdi,%rcx,4), %ebx           # count
        movq    %rbx, %rax
        shlq    $32, %rax
        orq     %rcx, %rax                    # key = count << 32 | id
        movq    %rax, %rbp                    # the same key for the bottom chain
        movq    $-1, %rdx
        testl   %ebx, %ebx
        cmovzq  %rbx, %rax                    # count 0: the top chain sees 0
        cmovzq  %rdx, %rbp                    # count 0: the bottom chain sees all ones
        cmpq    %rax, %r8                     # top chain: t_i, x = max, min
        movq    %r8, %rdx
        cmovbq  %rax, %r8
        cmovbq  %rdx, %rax
        cmpq    %rax, %r9
        movq    %r9, %rdx
        cmovbq  %rax, %r9
        cmovbq  %rdx, %rax
        cmpq    %rax, %r10
        movq    %r10, %rdx
        cmovbq  %rax, %r10
        cmovbq  %rdx, %rax
        cmpq    %rax, %r11
        cmovbq  %rax, %r11
        cmpq    %rbp, %r12                    # bottom chain: b_i, x = min, max
        movq    %r12, %rdx
        cmovaq  %rbp, %r12
        cmovaq  %rdx, %rbp
        cmpq    %rbp, %r13
        movq    %r13, %rdx
        cmovaq  %rbp, %r13
        cmovaq  %rdx, %rbp
        cmpq    %rbp, %r14
        movq    %r14, %rdx
        cmovaq  %rbp, %r14
        cmovaq  %rdx, %rbp
        cmpq    %rbp, %r15
        cmovaq  %rbp, %r15
        addq    $1, %rcx                      # (add and <= 999: the forms asmsafe's lifter keeps the
        cmpq    $999, %rcx                    #  bound through; inc with < 1000 loses it)
        jbe     .Ls_loop

        movq    %r8, (%rsi)                   # keys[0..3]: the four largest, keys[4..7]: the four smallest
        movq    %r9, 8(%rsi)
        movq    %r10, 16(%rsi)
        movq    %r11, 24(%rsi)
        movq    %r12, 32(%rsi)
        movq    %r13, 40(%rsi)
        movq    %r14, 48(%rsi)
        movq    %r15, 56(%rsi)
        popq    %r15
        popq    %r14
        popq    %r13
        popq    %r12
        popq    %rbp
        popq    %rbx
        ret
        .size   d1_select, .-d1_select

# d1_answers(rdi = keys[8], rsi = out[2]) -> rax = bit 0: part 1 determined, bit 1: part 2.
# out = the two products of IDs. Part 1 is determined when the third largest count is above the
# fourth (so it is positive); part 2 when the third smallest count is below the fourth. The empty
# keys are 0 at the top and all ones at the bottom, so the same two comparisons cover "fewer than
# three IDs occur" and "there is no fourth".
        .globl  d1_answers
d1_answers:
        movl    (%rdi), %eax                  # out[0] = id1 * id2 * id3
        movl    8(%rdi), %edx
        imulq   %rdx, %rax
        movl    16(%rdi), %edx
        imulq   %rdx, %rax
        movq    %rax, (%rsi)
        movl    32(%rdi), %eax                # out[1] = the three rarest IDs' product
        movl    40(%rdi), %edx
        imulq   %rdx, %rax
        movl    48(%rdi), %edx
        imulq   %rdx, %rax
        movq    %rax, 8(%rsi)
        xorl    %eax, %eax
        xorl    %ecx, %ecx
        movl    20(%rdi), %r8d                # third largest count (high half of key 2)
        movl    28(%rdi), %r9d                # fourth largest
        cmpl    %r9d, %r8d
        seta    %al                           # part 1: third > fourth
        movl    52(%rdi), %r8d                # third smallest count
        movl    60(%rdi), %r9d                # fourth smallest
        cmpl    %r9d, %r8d
        setb    %cl                           # part 2: third < fourth
        leaq    (%rax,%rcx,2), %rax
        ret
        .size   d1_answers, .-d1_answers

# ------------------------------------------------------------------ data
        .section .rodata
default_path:     .asciz "input.txt"
msg_part1:        .asciz "part 1: "
msg_part2:        .asciz "part 2: "
msg_undetermined: .asciz "not determined (a tie at third place)\n"
msg_cant_read:    .ascii "day01: cannot read the input file\n"
        .set    msg_cant_read_len, . - msg_cant_read
msg_too_big:      .ascii "day01: the input is larger than 1 MiB\n"
        .set    msg_too_big_len, . - msg_too_big
msg_bad_id:       .ascii "day01: an ID is 1000 or more\n"
        .set    msg_bad_id_len, . - msg_bad_id

        .bss
        .p2align 6
buf:     .zero BUFSZ
counts:  .zero 4000
keys:    .zero 64
answers: .zero 16
digits:  .zero 24
out:     .zero 128
        .section .note.GNU-stack,"",@progbits
