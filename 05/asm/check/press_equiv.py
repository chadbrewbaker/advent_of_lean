#!/usr/bin/env python3
# AI-assisted (Claude), human review required.
"""Day 5: the x86 assembly's press blocks compute the lane formulas for EVERY button parameter, proved with z3.

    python3 05/asm/check/press_equiv.py

perf/day05_fast.c tests the assembly's presses on every v for the input's buttons and 299 random button sets;
simd_search.py checks the formulas against the spec. This closes the gap between them for all parameters at
once: for [A] (every a < 10^L, L = 1..4), [*A] (every A = 2..9999) and [/A] (every A = 2..9999 that is not a
power of two, with the constants compile_asm computes), the block of .Lp_app / .Lp_mul / .Lp_div, read from the
assembly text and run on a symbolic 16-bit lane v <= 9999, gives the formula's result and its "changed" mask:
  [A]   changed = (lo <= v <= k), new = mult * v + a, with k = (9999 - a) / 10^L, mult = 10^L, lo = (a == 0)
  [*A]  changed = (1 <= v <= 9999 / A), new = A * v
  [/A]  new = v / A (one vpmulhuw by c, then vpsrlvw by s)
Needs the z3 Python module (pip package z3-solver).
"""
import os, re, sys
import z3

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'day05_x86_64.S')
MHK = 16


def block(s, label):
    m = re.search(rf'^{re.escape(label)}:.*?\n(.*?)\n\s*jmp\s+\.Lp_done', s, re.M | re.S)
    return [re.sub(r'#.*$', '', l).strip() for l in m.group(1).splitlines() if l.strip() and not l.strip().startswith('#')]


def lanes(lines, regs, v):
    """Run the vector lines on 16-bit lanes; regs: zmm number -> value. Returns (result zmm1, mask k1 or None)."""
    r = dict(regs); r[0] = v; k1 = None
    for ln in lines:
        if ln in ('LOADV', 'EMIT', 'EMITK') or ln.startswith(('NEXTBLK', '1:')):
            if ln.startswith('1:'):
                ln = ln[2:].strip()
                if ln == 'LOADV':
                    continue
            else:
                continue
        m = re.match(r'(\w+)\s+(.*)', ln)
        op, args = m.group(1), [a.strip() for a in m.group(2).split(',')]
        z = lambda a: int(a.lstrip('%zmm'))
        if op == 'vpsubw':
            r[z(args[2])] = r[z(args[1])] - r[z(args[0])]
        elif op == 'vpaddw':
            r[z(args[2])] = r[z(args[1])] + r[z(args[0])]
        elif op == 'vpmullw':
            r[z(args[2])] = r[z(args[1])] * r[z(args[0])]
        elif op == 'vpmulhuw':
            a, b = r[z(args[1])], r[z(args[0])]
            r[z(args[2])] = z3.Extract(31, 16, z3.ZeroExt(16, a) * z3.ZeroExt(16, b))
        elif op == 'vpsrlvw':
            a, b = r[z(args[1])], r[z(args[0])]
            r[z(args[2])] = z3.If(z3.UGE(b, 16), z3.BitVecVal(0, 16), z3.LShR(a, b))
        elif op == 'vpcmpuw':
            pred = int(args[0].lstrip('$'))
            a, b = r[z(args[2])], r[z(args[1])]      # AT&T: vpcmpuw $p, src2, src1, k  ->  src1 p src2
            assert pred == 2, 'LE'
            k1 = z3.ULE(a, b)
        else:
            raise ValueError(ln)
    return r[1], k1


def main():
    s = open(SRC).read()
    app, mul, div = block(s, '.Lp_app'), block(s, '.Lp_mul'), block(s, '.Lp_div')
    v = z3.BitVec('v', 16)
    ok = True
    # [A]: zmm2 = k, zmm3 = a, zmm4 = mult, zmm5 = c (lo)
    for L in range(1, 5):
        a = z3.BitVec('a', 16)
        mult = 10 ** L
        k = z3.UDiv(9999 - a, mult)
        lo = z3.If(a == 0, z3.BitVecVal(1, 16), z3.BitVecVal(0, 16))
        res, chg = lanes(app, {2: k, 3: a, 4: z3.BitVecVal(mult, 16), 5: lo}, v)
        pre = z3.And(z3.ULE(v, 9999), z3.ULT(a, mult), z3.ULE(a, 9999), z3.UGE(k, lo))
        goal = z3.And(chg == z3.And(z3.ULE(lo, v), z3.ULE(v, k)), z3.Implies(chg, res == v * mult + a))
        sv = z3.Solver(); sv.add(pre, z3.Not(goal)); g = sv.check() == z3.unsat; ok &= g
        print(f'[A], L = {L}: changed = (lo <= v <= k), new = 10^L v + a, every a' + (' (z3: unsat)' if g else f' DIFFERS {sv.model()}'))
    A = z3.BitVec('A', 16)
    res, chg = lanes(mul, {2: z3.UDiv(9999, A), 3: A, 5: z3.BitVecVal(1, 16)}, v)
    pre = z3.And(z3.ULE(v, 9999), z3.UGE(A, 2), z3.ULE(A, 9999))
    goal = z3.And(chg == z3.And(z3.UGE(v, 1), z3.ULE(v, z3.UDiv(9999, A))), z3.Implies(chg, res == A * v),
                  z3.Implies(chg, z3.ULE(z3.ZeroExt(16, A) * z3.ZeroExt(16, v), 9999)))
    sv = z3.Solver(); sv.add(pre, z3.Not(goal)); g = sv.check() == z3.unsat; ok &= g
    print('[*A]: changed = (1 <= v <= 9999 / A), new = A v, every A' + (' (z3: unsat)' if g else f' DIFFERS {sv.model()}'))
    # [/A], A not a power of two: compile_asm's constants (one multiply-high when exact, else c = ceil(2^(14+l)/A), s)
    A32 = z3.BitVec('A32', 32)
    c1 = z3.UDiv((1 << MHK) + A32 - 1, A32)
    one = z3.And(z3.ULT(c1, 1 << 15), z3.ULT(9999 * (c1 * A32 - (1 << MHK)), 1 << MHK))
    l = z3.BitVec('l', 32)                                           # 64 - clz(A - 1) = bit length of A - 1
    c2 = z3.UDiv((z3.BitVecVal(1, 32) << (14 + l)) + A32 - 1, A32)
    c = z3.If(one, c1, c2)
    sh = z3.If(one, z3.BitVecVal(0, 32), 14 + l - MHK)
    res, _ = lanes(div, {5: z3.Extract(15, 0, c), 6: z3.Extract(15, 0, sh)}, v)
    pre = z3.And(z3.ULE(v, 9999), z3.UGE(A32, 3), z3.ULE(A32, 9999), (A32 & (A32 - 1)) != 0,
                 z3.ULT(z3.BitVecVal(1, 32) << (l - 1), A32), z3.ULE(A32, z3.BitVecVal(1, 32) << l), z3.UGE(l, 2), z3.ULE(l, 14))
    goal = res == z3.Extract(15, 0, z3.UDiv(z3.ZeroExt(16, v), A32))
    sv = z3.Solver(); sv.set('timeout', 600000); sv.add(pre, z3.Not(goal)); rr = sv.check(); g = rr == z3.unsat; ok &= g
    print('[/A]: new = v / A for every A = 3..9999 not a power of two' + (' (z3: unsat)' if g else f' {rr} {sv.model() if rr == z3.sat else ""}'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
