/* Day 1, trick 10: the whole program, trimmed for end-to-end time.  AI-assisted (Claude), human
   review required.  NOT verified by Lean (the kernels are checked against the Lean-proved answers
   and a randomized self-test in day01_tricks.c).

   No stdio on the hot path: open + read (or mmap with -DUSE_MMAP) + one write of the two answers.
   Build with dead-code stripping so the unused versions and harness drop out of the binary:
     cc -O3 -mcpu=apple-m2 -Wl,-dead_strip day01_fast.c -o day01_fast            (read)
     cc -O3 -mcpu=apple-m2 -Wl,-dead_strip -DUSE_MMAP day01_fast.c -o day01_fast_mmap
   -DKERNEL=solve_v12 (etc.) picks another kernel; the default is v55 (v50 in run 8, v33 before). */
#define TRICKS_NO_MAIN
#include "day01_tricks.c"
#include <fcntl.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/stat.h>

#ifndef KERNEL
#define KERNEL solve_v55
#endif

static char *utoa(uint64_t v, char *end) {
    do { *--end = (char)('0' + v % 10); v /= 10; } while (v);
    return end;
}

int main(int argc, char **argv) {
    const char *path = argc > 1 ? argv[1] : "input.txt";
    int fd = open(path, O_RDONLY);
    if (fd < 0) { write(2, "cannot open input\n", 18); return 1; }
#ifdef USE_MMAP
    struct stat st;
    if (fstat(fd, &st) || st.st_size == 0) return 1;
    size_t n = (size_t)st.st_size;
    const uint8_t *p = mmap(0, n, PROT_READ, MAP_PRIVATE, fd, 0);
    if (p == MAP_FAILED) return 1;
#else
    static uint8_t buf[1 << 20];               /* only the pages read into are touched */
    size_t n = 0;
    for (ssize_t r; n < sizeof buf && (r = read(fd, buf + n, sizeof buf - n)) > 0; ) n += (size_t)r;
    const uint8_t *p = buf;
#endif
    ans_t a = KERNEL(p, n);
    char out[48], *e = out + sizeof out;
    *--e = '\n'; e = utoa(a.p2, e); *--e = ' '; e = utoa(a.p1, e);
    write(1, e, (size_t)(out + sizeof out - e));
    return 0;
}
