#!/usr/bin/env python3
"""Exhaustive check and a small superoptimizer for Day 6's token conversion (AI-assisted (Claude), human review required).

The fast versions (06/perf/day06_fast.c) read each token as a 4-byte window that ends at its last digit:
the bytes before the digits are separators ('-', ',', newline) or, for a short token, whatever came before.
Lanes hold one window each; the value is

    v = (w ^ 0x30303030) & keep,  keep = the bytes above the last non-digit byte
    value = maddubs(v, [10, 1]) then madd([100, 1])   (or the two multiplies of the SWAR version)

1. Every window that can occur is checked: bytes 0..2 any of the 13 characters, byte 3 a digit (21,970
   windows), for keep as the C code computes it (smear and y * 255) and for the clz form.
2. A bottom-up search over 32-bit operations (and, or, xor, andnot, add, sub, not, shifts by 4, 8, 16 and
   24, a multiply by 0xff; constants 0x10101010, 0x30303030, 0xffffffff, 0x01010101, 0x0f0f0f0f) for the
   shortest program that gives keep (or its complement, clear) on all windows. The C code takes 7 of these
   operations (andnot, two shift-or pairs, a shift, the multiply).

    python3 06/perf/check/window_search.py [max_ops]
"""
import sys, itertools
import numpy as np

CH = [ord(c) for c in "0123456789-,\n"]
DIG = list(range(ord('0'), ord('9') + 1))
W = np.array([b0 | b1 << 8 | b2 << 16 | b3 << 24 for b0 in CH for b1 in CH for b2 in CH for b3 in DIG], dtype=np.uint64)
M32 = np.uint64(0xffffffff)

def ref_keep(w):
    out = np.zeros_like(w)
    for i, x in enumerate(w.tolist()):
        k = 0
        for j in (3, 2, 1, 0):                      # from the last digit down while digits
            if 0x30 <= (x >> (8 * j)) & 0xff <= 0x39: k |= 0xff << (8 * j)
            else: break
        out[i] = k
    return out

KEEP = ref_keep(W)
CLEAR = (~KEEP) & M32

def value(w, keep):
    v = (w ^ np.uint64(0x30303030)) & keep
    b = [(v >> np.uint64(8 * j)) & np.uint64(0xff) for j in range(4)]
    return b[0] * 1000 + b[1] * 100 + b[2] * 10 + b[3]

want = np.array([int(bytes([(x >> (8 * j)) & 0xff for j in range(4)]).decode().replace('-', ' ').replace(',', ' ')
                     .replace('\n', ' ').split()[-1]) for x in W.tolist()], dtype=np.uint64)
ok = True
def report(name, good):
    global ok; ok &= bool(good); print(f"{'PASS' if good else 'FAIL'}  {name}")

report("the reference keep gives every window's value", np.array_equal(value(W, KEEP), want))
# the C code: x = ~w & 0x10101010; x |= x >> 8; x |= x >> 16; y = x >> 4; clear = (y << 8) - y
x = (~W & M32) & np.uint64(0x10101010); x |= x >> np.uint64(8); x |= x >> np.uint64(16)
y = x >> np.uint64(4); clear = ((y << np.uint64(8)) - y) & M32
report("smear and y * 255 (window_value, the vector versions)", np.array_equal(clear, CLEAR))
# token_value: keep = 0xffffffff << (((31 - lz) | 7) + 1), lz = clz of the non-digit marks (32 if none)
nd = (~W & M32) & np.uint64(0x10101010)
lz = np.array([32 - int(v).bit_length() for v in nd.tolist()])
sh = ((31 - lz) | 7) + 1
k2 = np.array([(0xffffffff << int(s)) & 0xffffffff if s < 32 else 0 for s in sh], dtype=np.uint64)
report("clz form (token_value)", np.array_equal(k2, KEEP))
# the pairs then 100 * pair + pair, as maddubs/madd and as the two SWAR multiplies
v = (W ^ np.uint64(0x30303030)) & KEEP
pairs = ((v * np.uint64(10) + (v >> np.uint64(8))) & np.uint64(0x00ff00ff))
swar = ((pairs * np.uint64(0x640001)) & M32) >> np.uint64(16) & np.uint64(0xffff)
b = [(v >> np.uint64(8 * j)) & np.uint64(0xff) for j in range(4)]
madd = (b[0] * 10 + b[1]) * 100 + (b[2] * 10 + b[3])
report("SWAR multiplies and maddubs/madd give the value", np.array_equal(swar, want) and np.array_equal(madd, want))

# ---------------------------------------------------------------- the search
# Programs are compared on a sample of windows (8 of each of the 8 digit patterns of bytes 0..2, with varied
# characters) as rows of 32-bit values; programs that agree on the sample are merged. A program that gives the
# target on the sample is re-run on all 21,970 windows. If none gives it even on the sample, none gives it on
# all windows (merging cannot hide one: it keeps a program equal on the sample), so "none" is a proof for
# this grammar and this length.
maxops = int(sys.argv[1]) if len(sys.argv) > 1 else 5
rng = np.random.default_rng(6)
pat = np.array([sum((0x30 <= (int(x) >> (8 * j)) & 0xff <= 0x39) << j for j in range(3)) for x in W])
idx = np.concatenate([rng.choice(np.flatnonzero(pat == p), 8, replace=False) for p in range(8)])
FULL_W = W
S = W[idx].astype(np.uint32)
T_KEEP = KEEP[idx].astype(np.uint32); T_CLEAR = CLEAR[idx].astype(np.uint32)
consts = {'0x10101010': 0x10101010, '0x30303030': 0x30303030, '0xffffffff': 0xffffffff, '0x01010101': 0x01010101,
          '0x0f0f0f0f': 0x0f0f0f0f}
U = np.uint32
UN = [('>>4', lambda a: a >> U(4)), ('>>8', lambda a: a >> U(8)), ('>>16', lambda a: a >> U(16)),
      ('>>24', lambda a: a >> U(24)), ('<<4', lambda a: a << U(4)), ('<<8', lambda a: a << U(8)),
      ('<<16', lambda a: a << U(16)), ('*0xff', lambda a: a * U(0xff)), ('~', lambda a: ~a)]
BI = [('&', lambda a, b: a & b), ('|', lambda a, b: a | b), ('^', lambda a, b: a ^ b), ('&~', lambda a, b: a & ~b),
      ('+', lambda a, b: a + b), ('-', lambda a, b: a - b)]
SYM = {'&', '|', '^', '+'}

# a program is kept as a tree: ('w',), ('c', value), ('u', name, sub), ('b', name, left, right)
def show(t):
    if t[0] == 'w': return 'w'
    if t[0] == 'c': return hex(t[1])
    if t[0] == 'u': return f"~({show(t[2])})" if t[1] == '~' else f"({show(t[2])}){t[1]}"
    return f"({show(t[2])} {t[1]} {show(t[3])})"
def run(t, w):
    if t[0] == 'w': return w
    if t[0] == 'c': return np.full_like(w, t[1])
    if t[0] == 'u': return dict(UN)[t[1]](run(t[2], w))
    return dict(BI)[t[1]](run(t[2], w), run(t[3], w))

levels = []           # levels[k] = (list of trees, 2-D array: one row per program)
seen = set()
def keep_new(trees, rows):
    out_t, out_r = [], []
    for t, r in zip(trees, rows):
        key = r.tobytes()
        if key in seen: continue
        seen.add(key); out_t.append(t); out_r.append(r)
    return out_t, (np.array(out_r, dtype=np.uint32) if out_r else np.zeros((0, len(S)), np.uint32))

lv0 = [('w',)] + [('c', c) for c in consts.values()]
levels.append(keep_new(lv0, [run(t, S) for t in lv0]))
FULL_U = FULL_W.astype(np.uint32)
F_KEEP = KEEP.astype(np.uint32) if len(KEEP) == len(FULL_U) else None
hits, sample_hits = [], []

def test_rows(rows, make_tree):
    """rows: 2-D results; make_tree(i) gives the program of row i. Records hits on the sample, checks them in full."""
    for tgt, name in ((T_KEEP, 'keep'), (T_CLEAR, 'clear')):
        for i in np.flatnonzero((rows == tgt).all(axis=1)):
            t = make_tree(int(i)); sample_hits.append(show(t))
            got = run(t, FULL_U)
            want = (FULL_KEEP if name == 'keep' else FULL_CLEAR).astype(np.uint32)
            if np.array_equal(got, want): hits.append((name, show(t)))

FULL_KEEP, FULL_CLEAR = KEEP, CLEAR
for ops in range(1, maxops + 1):
    last = ops == maxops
    new_t, new_r = [], []
    tl, rl = levels[ops - 1]
    for name, f in UN:                                   # a unary operation on a program of ops - 1
        R = f(rl)
        test_rows(R, lambda i, name=name: ('u', name, tl[i]))
        if not last: new_t += [('u', name, t) for t in tl]; new_r += list(R)
    for l1 in range(ops):                                # a binary operation on programs of l1 and l2
        l2 = ops - 1 - l1
        t1, r1 = levels[l1]; t2, r2 = levels[l2]
        for name, f in BI:
            if name in SYM and l1 > l2: continue          # the other order is the same program
            chunk = max(1, 8_000_000 // max(1, len(r2) * len(S)))
            for s0 in range(0, len(r1), chunk):
                A = r1[s0:s0 + chunk]
                R = f(A[:, None, :], r2[None, :, :])      # every pair in this chunk
                test_rows(R.reshape(-1, len(S)),
                          lambda i, s0=s0, name=name: ('b', name, t1[s0 + i // len(r2)], t2[i % len(r2)]))
                if not last:
                    Rf = R.reshape(-1, len(S))
                    new_t += [('b', name, t1[s0 + i // len(r2)], t2[i % len(r2)]) for i in range(len(Rf))]
                    new_r += list(Rf)
    if not last:
        levels.append(keep_new(new_t, new_r))
        print(f"{ops} operations: {len(levels[ops][0])} new values")
    else:
        print(f"{ops} operations: all tested")
    if hits: break
if hits:
    print(f"shortest found ({ops} operations): {hits[:4]}")
elif sample_hits:
    print(f"no program of at most {maxops} operations gives keep or clear on all windows "
          f"({len(sample_hits)} gave it on the sample only)")
else:
    print(f"no program of at most {maxops} operations in this grammar gives keep or clear")
print("all checks pass" if ok else "SOME CHECKS FAIL")
sys.exit(0 if ok else 1)
