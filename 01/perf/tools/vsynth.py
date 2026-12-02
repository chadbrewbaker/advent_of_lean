#!/usr/bin/env -S python3 -I
"""vsynth: a small Minotaur-style synthesizer for one SIMD lane. AI-assisted (Claude), human review required.

Minotaur (Liu, Mada, Regehr, OOPSLA 2024) enumerates instruction sequences concretely and lets the
solver pick literal constants, verifying each candidate with Alive2. It models x86 SIMD only; this
is the same idea for NEON lane arithmetic, with Z3 as verifier and the instruction count as cost
(the real judge is the M2's counters).

Target: the Day 1 parse block. A lane of `udot(init, bytes, {100,10,1,0})` holds
d = 100*b0 + 10*b1 + b2 - 5328 (mod 2^32). The original code then computes (d & 1023) + off, where
off is the lane's table offset. Specification of any replacement f, for every 32-bit d:
  * valid records (d <= 999):  f(d) = d + off           (the right counter)
  * any input:                 f(d) <  N               (never outside the table arena of N entries)
Candidates may also fold a constant K into the udot accumulator (free: it is the `init` vector),
so they compute f(d + K). Constants K and C are found by the solver, for all lanes at once when
`--shared` (one constant register for every lane).
"""
import argparse, itertools, sys, time
import z3

OPS1 = {
    "and":  lambda x, c: x & c,
    "orr":  lambda x, c: x | c,
    "eor":  lambda x, c: x ^ c,
    "bic":  lambda x, c: x & ~c,
    "add":  lambda x, c: x + c,
    "sub":  lambda x, c: x - c,
    "umin": lambda x, c: z3.If(z3.ULT(x, c), x, c),
    "umax": lambda x, c: z3.If(z3.UGT(x, c), x, c),
    "smin": lambda x, c: z3.If(x < c, x, c),
    "mul":  lambda x, c: x * c,
    "ushr": lambda x, c: z3.LShR(x, c & 31),
    "shl":  lambda x, c: x << (c & 31),
}


def synth(offs, N, length, shared, timeout_ms):
    found = []
    names = list(OPS1)
    for seq in itertools.product(names, repeat=length):
        s = z3.Solver(); s.set("timeout", timeout_ms)
        d = z3.BitVec("d", 32)
        Ks = [z3.BitVec(f"K{l}", 32) for l in range(len(offs))]
        if shared:
            Cs = [[z3.BitVec(f"C{j}", 32)] * len(offs) for j in range(length)]
        else:
            Cs = [[z3.BitVec(f"C{j}_{l}", 32) for l in range(len(offs))] for j in range(length)]
        conds = []
        for l, off in enumerate(offs):
            x = d + Ks[l]
            for j, op in enumerate(seq):
                x = OPS1[op](x, Cs[j][l])
            conds.append(z3.And(z3.Implies(z3.ULE(d, 999), x == d + off), z3.ULT(x, N)))
        s.add(z3.ForAll([d], z3.And(*conds)))
        r = s.check()
        if r == z3.sat:
            m = s.model()
            consts = sorted({str(v) for v in Cs for v in v})
            found.append((seq, {str(k): m.eval(k).as_long() for k in Ks},
                          {c: m.eval(z3.BitVec(c, 32)).as_long() for c in consts}))
    return found


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--offs", default="0,1024,2048,3072", help="lane table offsets")
    ap.add_argument("--N", type=int, default=8192, help="table arena entries")
    ap.add_argument("--max-len", type=int, default=2)
    ap.add_argument("--shared", action="store_true", help="one constant register for all lanes")
    ap.add_argument("--timeout", type=int, default=20000)
    a = ap.parse_args()
    offs = [int(x) for x in a.offs.split(",")]
    print(f"vsynth: lanes with offsets {offs}, arena {a.N}, constants {'shared' if a.shared else 'per lane'}")
    for L in range(1, a.max_len + 1):
        t0 = time.time()
        res = synth(offs, a.N, L, a.shared, a.timeout)
        print(f"  length {L}: {len(res)} sequences verified ({time.time() - t0:.1f} s)")
        for seq, K, C in res[:12]:
            print(f"    {' ; '.join(seq):12s}  K = {K}  C = {C}")
        if res and L == 1:
            print("  (shortest found; longer sequences listed only for comparison)")


if __name__ == "__main__":
    main()
