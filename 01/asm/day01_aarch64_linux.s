// Day 1 (Dusty Shed), the whole program: AArch64 Linux, no libc, no C.
// AI-assisted (Claude), human review required.
//
//   as day01_aarch64_linux.s -o build/day01.o && ld build/day01.o -o build/day01   (01/asm/build.sh)
//   build/day01 [input.txt]
//
// Same behavior as day01_x86_64_linux.s: prints "part 1: ..." and "part 2: ..." (or "not
// determined" for a tie at third place); exit status 0, 1 if the file can't be read, 2 for a bad input.
//
// CONTRACT (the notation of clang's -fbounds-safety; for asmsafe)
// contract: uint64_t d1_count(const uint8_t *__counted_by(n) p, uint64_t n, uint32_t *__counted_by(1000) counts);
// contract: void d1_select(const uint32_t *__counted_by(1000) counts, uint64_t *__counted_by(8) keys);
// contract: uint64_t d1_answers(const uint64_t *__counted_by(8) keys, uint64_t *__counted_by(2) out);

        .set    BUFSZ, 1048576
        .set    SYS_openat, 56
        .set    SYS_close, 57
        .set    SYS_read, 63
        .set    SYS_write, 64
        .set    SYS_exit_group, 94
        .set    AT_FDCWD, -100

        .text
        .globl  _start
        .p2align 2

// ------------------------------------------------------------------ the program
_start:
        ldr     x9, [sp]                      // argc
        adrp    x1, default_path
        add     x1, x1, :lo12:default_path
        cmp     x9, #2
        b.lo    1f
        ldr     x1, [sp, #16]                 // argv[1]
1:      mov     x0, #AT_FDCWD                 // fd = openat(AT_FDCWD, path, O_RDONLY)
        mov     x2, #0
        mov     x3, #0
        mov     x8, #SYS_openat
        svc     #0
        tbnz    x0, #63, .Lcant_read
        mov     x19, x0                       // fd
        mov     x20, #0                       // bytes read so far
        adrp    x21, buf
        add     x21, x21, :lo12:buf
.Lread:
        mov     x2, #BUFSZ
        sub     x2, x2, x20                   // room left
        cbz     x2, .Ltoo_big
        mov     x0, x19                       // read(fd, buf + n, room)
        add     x1, x21, x20
        mov     x8, #SYS_read
        svc     #0
        tbnz    x0, #63, .Lcant_read
        cbz     x0, .Lread_done
        add     x20, x20, x0
        b       .Lread
.Lread_done:
        mov     x0, x19                       // close(fd)
        mov     x8, #SYS_close
        svc     #0

        mov     x0, x21                       // count every ID
        mov     x1, x20
        adrp    x2, counts
        add     x2, x2, :lo12:counts
        bl      d1_count
        cbnz    x0, .Lbad_input

        adrp    x0, counts                    // pick the winners
        add     x0, x0, :lo12:counts
        adrp    x1, keys
        add     x1, x1, :lo12:keys
        bl      d1_select
        adrp    x0, keys
        add     x0, x0, :lo12:keys
        adrp    x22, answers
        add     x22, x22, :lo12:answers
        mov     x1, x22
        bl      d1_answers
        mov     x23, x0                       // bit 0: part 1 determined, bit 1: part 2

        adrp    x24, out                      // "part 1: ...\npart 2: ...\n"
        add     x24, x24, :lo12:out
        mov     x0, x24
        adrp    x1, msg_part1
        add     x1, x1, :lo12:msg_part1
        bl      append_str
        ldr     x1, [x22]
        and     x2, x23, #1
        bl      append_answer
        adrp    x1, msg_part2
        add     x1, x1, :lo12:msg_part2
        bl      append_str
        ldr     x1, [x22, #8]
        ubfx    x2, x23, #1, #1
        bl      append_answer
        sub     x2, x0, x24                   // length
        mov     x1, x24
        mov     x0, #1                        // write(1, out, length)
        mov     x8, #SYS_write
        svc     #0
        mov     x0, #0
        b       .Lexit

.Lcant_read:
        adrp    x1, msg_cant_read
        add     x1, x1, :lo12:msg_cant_read
        mov     x2, #msg_cant_read_len
        mov     x19, #1
        b       .Lfail
.Ltoo_big:
        adrp    x1, msg_too_big
        add     x1, x1, :lo12:msg_too_big
        mov     x2, #msg_too_big_len
        mov     x19, #2
        b       .Lfail
.Lbad_input:
        adrp    x1, msg_bad_id
        add     x1, x1, :lo12:msg_bad_id
        mov     x2, #msg_bad_id_len
        mov     x19, #2
.Lfail:
        mov     x0, #2                        // write(2, message, length)
        mov     x8, #SYS_write
        svc     #0
        mov     x0, x19
.Lexit:
        mov     x8, #SYS_exit_group           // exit_group(status)
        svc     #0

// append_str(x0 = dst, x1 = NUL-terminated src) -> x0 = dst + length
append_str:
        ldrb    w9, [x1], #1
        cbz     w9, 2f
        strb    w9, [x0], #1
        b       append_str
2:      ret

// append_answer(x0 = dst, x1 = value, x2 = determined?) -> x0 past "value\n" or "not determined\n"
append_answer:
        cbnz    x2, 3f
        adrp    x1, msg_undetermined
        add     x1, x1, :lo12:msg_undetermined
        b       append_str
3:      adrp    x10, digits                   // the digits backwards into a scratch area
        add     x10, x10, :lo12:digits
        add     x11, x10, #20                 // end
        mov     x9, x11
        mov     x12, #10
4:      udiv    x13, x1, x12
        msub    x14, x13, x12, x1             // x1 mod 10
        add     w14, w14, #48
        strb    w14, [x9, #-1]!
        mov     x1, x13
        cbnz    x1, 4b
5:      ldrb    w14, [x9], #1                 // then forwards
        strb    w14, [x0], #1
        cmp     x9, x11
        b.lo    5b
        mov     w14, #10
        strb    w14, [x0], #1
        ret

// ------------------------------------------------------------------ the kernels
// d1_count(x0 = p, x1 = n, x2 = counts[1000]) -> x0 = 0, or 1 if some ID is 1000 or more.
        .globl  d1_count
d1_count:
        mov     w9, #0                        // the number being read
        mov     w10, #0                       // 1 once it has a digit
        mov     x11, #0                       // i
        mov     w15, #10
.Lc_loop:
        cmp     x11, x1
        b.hs    .Lc_end
        ldrb    w12, [x0, x11]
        sub     w12, w12, #48
        cmp     w12, #9
        b.hi    .Lc_other                     // not a digit
        madd    w9, w9, w15, w12              // number = 10 * number + digit
        cmp     w9, #999
        b.hi    .Lc_bad                       // an ID of 1000 or more
        mov     w10, #1
        add     x11, x11, #1
        b       .Lc_loop
.Lc_other:
        cbz     w10, .Lc_next
        ldr     w13, [x2, w9, uxtw #2]        // counts[id] += 1
        add     w13, w13, #1
        str     w13, [x2, w9, uxtw #2]
        mov     w9, #0
        mov     w10, #0
.Lc_next:
        add     x11, x11, #1
        b       .Lc_loop
.Lc_end:
        cbz     w10, .Lc_ok                   // a number running into the end of the file
        ldr     w13, [x2, w9, uxtw #2]
        add     w13, w13, #1
        str     w13, [x2, w9, uxtw #2]
.Lc_ok:
        mov     x0, #0
        ret
.Lc_bad:
        mov     x0, #1
        ret
        .size   d1_count, .-d1_count

// d1_select(x0 = counts[1000], x1 = keys[8]): the four largest and four smallest nonzero keys.
// Keys count << 32 | id; the four largest (x3 >= x4 >= x5 >= x6) and the four smallest nonzero
// (x7 <= x9 <= x10 <= x11), each counter through a chain of compare-exchanges (csel, no branches).
// A zero count enters the top chain as 0 and the bottom chain as all ones. As in the x86 file.
        .globl  d1_select
d1_select:
        mov     x3, #0
        mov     x4, #0
        mov     x5, #0
        mov     x6, #0
        mov     x7, #-1
        mov     x9, #-1
        mov     x10, #-1
        mov     x11, #-1
        mov     x16, #-1
        mov     x12, #0                       // id
.Ls_loop:
        ldr     w13, [x0, x12, lsl #2]        // count
        cmp     w13, #0
        orr     x13, x12, x13, lsl #32        // key = count << 32 | id
        csel    x15, x13, x16, ne             // the bottom chain sees all ones for count 0
        csel    x13, x13, xzr, ne             // the top chain sees 0
        cmp     x13, x3                      // top: x3, x = max, min
        csel    x14, x13, x3, hi
        csel    x13, x3, x13, hi
        mov     x3, x14
        cmp     x13, x4                      // top: x4, x = max, min
        csel    x14, x13, x4, hi
        csel    x13, x4, x13, hi
        mov     x4, x14
        cmp     x13, x5                      // top: x5, x = max, min
        csel    x14, x13, x5, hi
        csel    x13, x5, x13, hi
        mov     x5, x14
        cmp     x13, x6
        csel    x6, x13, x6, hi
        cmp     x15, x7                      // bottom: x7, x = min, max
        csel    x14, x15, x7, lo
        csel    x15, x7, x15, lo
        mov     x7, x14
        cmp     x15, x9                      // bottom: x9, x = min, max
        csel    x14, x15, x9, lo
        csel    x15, x9, x15, lo
        mov     x9, x14
        cmp     x15, x10                      // bottom: x10, x = min, max
        csel    x14, x15, x10, lo
        csel    x15, x10, x15, lo
        mov     x10, x14
        cmp     x15, x11
        csel    x11, x15, x11, lo
        add     x12, x12, #1
        cmp     x12, #999                     // (<= 999 rather than < 1000: the form asmsafe's
        b.ls    .Ls_loop                      //  lifter keeps the loop bound through)

        stp     x3, x4, [x1]                  // keys[0..3]: the four largest, keys[4..7]: the four smallest
        stp     x5, x6, [x1, #16]
        stp     x7, x9, [x1, #32]
        stp     x10, x11, [x1, #48]
        ret
        .size   d1_select, .-d1_select

// d1_answers(x0 = keys[8], x1 = out[2]) -> x0 = bit 0: part 1 determined, bit 1: part 2. As in the x86 file.
        .globl  d1_answers
d1_answers:
        ldr     w9, [x0]                      // out[0] = id1 * id2 * id3
        ldr     w10, [x0, #8]
        mul     x9, x9, x10
        ldr     w10, [x0, #16]
        mul     x9, x9, x10
        str     x9, [x1]
        ldr     w9, [x0, #32]                 // out[1] = the three rarest IDs' product
        ldr     w10, [x0, #40]
        mul     x9, x9, x10
        ldr     w10, [x0, #48]
        mul     x9, x9, x10
        str     x9, [x1, #8]
        ldr     w9, [x0, #20]                 // third largest count (high half of key 2)
        ldr     w10, [x0, #28]                // fourth largest
        cmp     w9, w10
        cset    x11, hi                       // part 1: third > fourth
        ldr     w9, [x0, #52]                 // third smallest count
        ldr     w10, [x0, #60]                // fourth smallest
        cmp     w9, w10
        cset    x12, lo                       // part 2: third < fourth
        orr     x0, x11, x12, lsl #1
        ret
        .size   d1_answers, .-d1_answers

// ------------------------------------------------------------------ data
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
