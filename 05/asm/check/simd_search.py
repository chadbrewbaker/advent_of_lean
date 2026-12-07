#!/usr/bin/env python3
"""Exhaustive checks and constant searches for the Day 5 lane formulas (AI-assisted (Claude), human review required).

The kernels (05/perf/day05_fast.c, 05/asm/day05_*.S) press a button on 16-bit lanes holding 0 <= v <= 9999.
Every formula is checked here against the puzzle's own semantics on every v, so a "PASS" is a proof for that
range; the searches give the full set of constants that work, so a "none" is a proof for that grammar.

  1. v / 10 in one multiply-high: every c with sqdmulh(v, c) = v / 10 (NEON: (2 v c) >> 16, saturating, c signed)
     and every c with vpmulhuw(v, c) = v / 10 (x86: (v c) >> 16), for all v <= 9999.
  2. v / A in one multiply-high, for every A <= 9999: the interval of c with (v c) >> K = v / A for all v <= 9999
     (K = 15 on NEON with c < 2^15, K = 16 on x86 with c < 2^16); that every constant the C side's test
     c = ceil(2^K / A), 9999 (c A - 2^K) < 2^K picks is exact; and which divisors it misses.
  3. The fallback (Granlund-Montgomery): c = ceil(2^(14+l) / A), l = ceil(log2 A), (v c) >> (14 + l) = v / A for
     every A that is not a power of two, every v <= 9999, with c in range for both machines.
  4. [oct], [a->b] (one digit each), [A] (every digit string of 1 to 4 digits) and [*A] against the spec
     (05/Day05/Spec.lean's press, with a press past 9999 doing nothing), on every v.

    python3 05/asm/check/simd_search.py
"""
import numpy as np

V = np.arange(10000, dtype=np.int64)
ok_all = True


def report(name, good):
    global ok_all
    ok_all &= bool(good)
    print(f"{'PASS' if good else 'FAIL'}  {name}")


# 1. v / 10 ---------------------------------------------------------------------------------------------------
want = V // 10
neon = [c for c in range(1, 32768) if np.array_equal(np.minimum((2 * V * c) >> 16, 32767), want)]
x86 = [c for c in range(1, 65536) if np.array_equal((V * c) >> 16, want)]
print(f"v/10, sqdmulh constants: {neon[0]}..{neon[-1]} ({len(neon)}); vpmulhuw: {x86[0]}..{x86[-1]} ({len(x86)})")
report("v/10: sqdmulh by 3277 (and on its own output, q1 <= 999, q2 <= 99)", 3277 in neon)
report("v/10: vpmulhuw by 6554", 6554 in x86)

# 2. one multiply-high per divisor ---------------------------------------------------------------------------
def interval(A, K):
    """c with floor(v c / 2^K) = floor(v / A) for all 1 <= v <= 9999: lo <= c <= hi (empty if lo > hi)."""
    v = V[1:]
    q = v // A
    lo = int(np.max(-((-(q << K)) // v)))
    hi = int(np.min((((q + 1) << K) - 1) // v))
    return lo, hi


for name, K, cmax in (("NEON (K = 15, c < 2^15)", 15, 1 << 15), ("x86 (K = 16, c < 2^16)", 16, 1 << 16)):
    exists = picked = wrong = 0
    missed = []
    for A in range(2, 10000):
        if A & (A - 1) == 0:
            continue                                    # powers of two: a shift
        lo, hi = interval(A, K)
        has = lo <= hi and lo < cmax
        c1 = -(-(1 << K) // A)
        crit = c1 < cmax and 9999 * (c1 * A - (1 << K)) < (1 << K)
        if crit:
            picked += 1
            if not np.array_equal((V * c1) >> K, V // A):
                wrong += 1
        exists += has
        if has and not crit:
            missed.append((A, lo))
    print(f"one multiply-high, {name}: {exists} divisors (not powers of two) have a constant; the test picks "
          f"{picked}, misses {missed} (A, least c): those take the two-step fallback")
    report(f"one multiply-high, {name}: every constant the test picks is exact on every v", wrong == 0)

# 3. Granlund-Montgomery fallback ----------------------------------------------------------------------------
bad = []
for A in range(3, 10000):
    if A & (A - 1) == 0:
        continue
    l = (A - 1).bit_length()
    c = -(-(1 << (14 + l)) // A)
    if not (c < 1 << 15 and np.array_equal((V * c) >> (14 + l), V // A)):
        bad.append(A)
report(f"Granlund-Montgomery: every non-power-of-two A <= 9999 (c < 2^15, shift 14 + l){'' if not bad else ' ' + str(bad[:5])}",
       not bad)

# 4. the other buttons against the spec ----------------------------------------------------------------------
def cap(v, w):
    return np.where(w > 9999, v, w)


d1, d2, d3 = (V >> 3) & 7, (V >> 6) & 7, (V >> 9) & 7
spec = np.array([int(oct(v)[2:]) for v in range(10000)])
report("[oct]: v < 4096 ? v + 2 d1 + 36 d2 + 488 d3 : v",
       np.array_equal(np.where(V < 4096, V + 2 * d1 + 36 * d2 + 488 * d3, V), cap(V, spec)))

digits = [(V // 10 ** k) % 10 for k in range(4)]
qs = [V // 10 ** k for k in range(4)]
good = True
for a in range(10):
    for b in range(10):
        spec = np.array([int(str(v).replace(str(a), str(b))) for v in range(10000)])
        hit = sum(np.where((digits[k] == a) & ((qs[k] != 0) | (k == 0) if a == 0 else True), 10 ** k, 0) for k in range(4))
        good &= np.array_equal(V + (b - a) * hit, cap(V, spec))
report("[a->b], one digit each: v + (b - a) * sum of 10^k over digits k equal to a (a = 0: the units digit, or k\n"
       "      below the leading digit: v / 10^k != 0)", good)

good = True
for L in range(1, 5):
    for a in range(10 ** L):
        s = str(a).zfill(L)                             # every digit string of length L, leading zeros too
        spec = np.where(V == 0, int(s), V * 10 ** L + a)
        k = (9999 - a) // 10 ** L
        good &= np.array_equal(np.where(V <= k, V * 10 ** L + a, V), cap(V, spec))
report("[A], every digit string of 1 to 4 digits: v <= (9999 - A) / 10^L ? 10^L v + A : v", good)

good = all(np.array_equal(np.where(V <= 9999 // A, V * A, V), cap(V, V * A)) for A in range(1, 10000))
report("[*A], every 1 <= A <= 9999: v <= 9999 / A ? v A : v", good)

print("all checks pass" if ok_all else "SOME CHECKS FAIL")
raise SystemExit(0 if ok_all else 1)
