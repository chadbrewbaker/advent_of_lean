#!/usr/bin/env python3
"""Exhaustive search for the per-pair conflict test the Day 4 kernels use (AI-assisted, human review required).

The kernels compare cells a, b of the alphabet r o y g b v ? (cells past a line's end are made '?'). For every
distance d they fold the pairs (a_j, a_{j+d}) into one byte with an accumulating max or min, then test that
byte once. That needs an encoding f (applied once per cell) and a pair combination g such that, in some order
(signed or unsigned), every conflicting pair's g(f a, f b) lies strictly above (for max) or below (for min)
every non-conflicting pair's value: then one compare against a threshold tests the whole fold.

Grammar (NEON and AVX-512 byte operations with one constant):
  f in {identity} + {x+c, x-c, x^c, x|c, x&c, x*c (mod 256), x<<k, x>>k (logical), x>>k (arithmetic)}
  g in {a^b, a-b, b-a, a+b}
  fold in {signed max, signed min, unsigned max, unsigned min}
Every combination is checked on all 49 ordered pairs, so a "none" is a proof for this grammar.
    python3 04/asm/check/encode_search.py
"""
CELLS = "royg" "bv?"

def conflict(a, b):
    return a != '?' and b != '?' and a != b

def s8(x):
    return x - 256 if x >= 128 else x

FS = [("identity", lambda x: x)]
for c in range(256):
    FS += [(f"x+{c}", lambda x, c=c: (x + c) & 255), (f"x-{c}", lambda x, c=c: (x - c) & 255),
           (f"x^{c}", lambda x, c=c: x ^ c), (f"x|{c}", lambda x, c=c: x | c), (f"x&{c}", lambda x, c=c: x & c),
           (f"x*{c}", lambda x, c=c: (x * c) & 255)]
for k in range(1, 8):
    FS += [(f"x<<{k}", lambda x, k=k: (x << k) & 255), (f"x>>{k}", lambda x, k=k: x >> k),
           (f"x>>>{k} (arith)", lambda x, k=k: (s8(x) >> k) & 255)]
GS = [("a^b", lambda a, b: a ^ b), ("a-b", lambda a, b: (a - b) & 255), ("b-a", lambda a, b: (b - a) & 255),
      ("a+b", lambda a, b: (a + b) & 255)]
FOLDS = [("signed max", s8, +1), ("signed min", s8, -1), ("unsigned max", lambda x: x, +1),
         ("unsigned min", lambda x: x, -1)]

def works(f, g, key, sign):
    C = [key(g(f(ord(a)), f(ord(b)))) * sign for a in CELLS for b in CELLS if conflict(a, b)]
    N = [key(g(f(ord(a)), f(ord(b)))) * sign for a in CELLS for b in CELLS if not conflict(a, b)]
    return min(C) > max(N)

sols = [(fn, gn, kn) for fn, f in FS for gn, g in GS for kn, key, sign in FOLDS if works(f, g, key, sign)]
zero = [s for s in sols if s[0] == "identity"]
print(f"{len(FS)} encodings x {len(GS)} combinations x {len(FOLDS)} folds checked on all 49 pairs")
print(f"with no encoding (raw bytes): {len(zero)} solutions")
print(f"with one operation per cell: {len(sols) - len(zero)} solutions, for example:")
for s in sorted(sols, key=lambda s: (s[1], s[2], s[0]))[:12]:
    print("   f =", s[0], " g =", s[1], " fold:", s[2])
print("the kernels use f = x<<1 (x + x), g = a^b, signed max:", ("x<<1", "a^b", "signed max") in sols)
