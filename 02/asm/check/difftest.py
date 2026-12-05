#!/usr/bin/env python3
"""Run the assembled kernels (build/day02.so) on random programs and compare with model.py.
No C: Python's ctypes calls the assembly directly.  AI-assisted, human review required.

    python3 check/difftest.py [count]"""
import ctypes, os, random, sys
from model import answer, answer2

HERE = os.path.dirname(os.path.abspath(__file__))
lib = ctypes.CDLL(os.path.join(HERE, "..", "build", "day02.so"))
for f in (lib.d2_part1, lib.d2_part2):
    f.argtypes = [ctypes.c_char_p, ctypes.c_uint64]
    f.restype = ctypes.c_uint64

rng = random.Random(2026)
count = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
lengths = [0, 1, 2, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 191, 192, 255, 256, 257,
           319, 320, 321, 511, 512, 513, 1020, 1023, 1024, 1025,
           4031, 4032, 4033, 4047, 4048, 4049, 8063, 8064, 8065, 16127, 16128, 16129, 65537]
# 4032 = 63 trips of 64 letters: where the AArch64 kernel widens its byte counters
bad = 0
for t in range(count):
    n = lengths[t % len(lengths)] if t < 4 * len(lengths) else rng.randrange(0, 1100)
    alphabet = rng.choice(["roygbv", "rygbv", "r", "ro", "gbv", "yr", "roygbv" * 3 + "o"])
    prog = "".join(rng.choice(alphabet) for _ in range(n))
    buf = ctypes.create_string_buffer(prog.encode(), n)   # exactly n bytes, nothing after
    got = (lib.d2_part1(buf, n), lib.d2_part2(buf, n))
    want = (answer(prog), answer2(prog)) if n <= 300 else (answer(prog), None)
    if want[1] is None:                                   # part 2 by its proved closed form
        key = {c: (6 - COLORS) % 6 for c, COLORS in zip("roygbv", range(6))}
        want = (want[0], 6 * n - max(key[c] for c in prog))
    if got != want:
        bad += 1
        if bad <= 5:
            print("MISMATCH n=%d prog=%r got=%s want=%s" % (n, prog[:80], got, want))
print("%d programs, %d mismatches" % (count, bad))
sys.exit(1 if bad else 0)
