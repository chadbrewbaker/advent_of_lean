#!/usr/bin/env python3
# AI-assisted (Claude), human review required.
"""Day 4 part 2 in O(sigma n log n): width p works iff no two known stripes of different colors are a
multiple of p apart. Clash distances by FFT correlation, then a sieve over the widths.

    python3 -I 04/asm/check/fast_width.py [04/input.txt]

Checks the method against trying every width on 3000 random barcodes (with question marks) and the puzzle's
examples; with the input, prints the joined barcode's least width (1597). Needs numpy. Described in the book's
Door 4 advanced answers ("A faster way to find the width")."""
import random, sys
import numpy as np

COLORS = 'roygbv'

def corr(a, b):
    """c[d] = sum_i a[i] * b[i + d] for d = 0..n-1 (integer, by FFT)."""
    n = len(a); m = 1 << (2 * n).bit_length()
    fa = np.fft.rfft(a[::-1], m); fb = np.fft.rfft(b, m)
    return np.rint(np.fft.irfft(fa * fb, m)[n - 1:2 * n - 1]).astype(np.int64)

def clash_distances(s):
    n = len(s)
    known = np.array([ch != '?' for ch in s], float)
    total = corr(known, known)                        # pairs of known stripes at distance d
    same = sum(corr(*(2 * [np.array([ch == c for ch in s], float)])) for c in COLORS)
    return total - same                               # pairs of different colors at distance d

def least_width(s):
    n = len(s); clash = clash_distances(s) > 0        # clash[d], d = 0..n-1 (d = 0 never clashes)
    for p in range(1, n + 1):
        if not clash[p::p].any():                     # no clash at p, 2p, 3p, ...: sum n/p = O(n log n)
            return p

def brute(s):
    n = len(s)
    for p in range(1, n + 1):
        if all(len({s[i] for i in range(r, n, p) if s[i] != '?'}) <= 1 for r in range(p)):
            return p

rng = random.Random(6)
for t in range(3000):
    n = rng.randint(1, 60); alpha = COLORS[:rng.randint(1, 6)] + '?' * rng.randint(0, 3)
    s = ''.join(rng.choice(alpha) for _ in range(n))
    assert least_width(s) == brute(s), s
for s, want in [('rgr?', 2), ('o??v???y', 5)]:
    assert least_width(s) == brute(s) == want, s
print('random and example barcodes: agree with brute force (3000 random, n <= 60)')
if len(sys.argv) > 1:
    import time
    joined = ''.join(open(sys.argv[1]).read().split())
    t = time.time(); p = least_width(joined)
    print(f'input: {len(joined)} stripes, least width {p}, {time.time() - t:.2f} s')
