#!/usr/bin/env python3
# AI-assisted (Claude), human review required.
"""Day 1: the x86 assembly's per-record lane arithmetic (01/perf/day01_x86.S) is right, proved with z3.

    python3 01/asm/check/lane_equiv_x86.py

Reads the constants WT, PAT, LIM and the instructions of .Lpass1 (vpdpbusd, vpsubb, vpmaxub) and .Lcheck
(vpcmpub predicate) out of the assembly text, runs them on symbolic dword lanes, and proves, for any 3
records in one lane (the running maximum covers any number, since max is associative and the check is
on the final value):
  * the check at .Lcheck passes exactly when every record is three digits and a newline;
  * then each record's dot product is 111 * 48 + its ID, so its counter is region + 5328 + ID, ID < 1000.
Needs the z3 Python module (pip package z3-solver).
"""
import os, re, sys
import z3

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'perf', 'day01_x86.S')


def consts(s):
    out = {}
    for name in ('WT', 'PAT', 'LIM'):
        m = re.search(rf'^{name}:\s*\.long\s+(0x[0-9A-Fa-f]+)', s, re.M)
        out[name] = int(m.group(1), 16)
    return out


def block(s, label):
    m = re.search(rf'^{re.escape(label)}:.*?\n(.*?)\n\s*(?:jb|jnz)\s', s, re.M | re.S)
    lines = []
    for ln in m.group(1).splitlines():
        ln = re.sub(r'/\*.*?\*/', '', ln).strip()
        if ln and not ln.startswith('.'):
            lines.append(ln)
    return lines


def bytes_of(x):
    return [z3.Extract(8 * i + 7, 8 * i, x) for i in range(4)]


def main():
    s = open(SRC).read()
    C = consts(s)
    p1 = block(s, '.Lpass1')
    ck = block(s, '.Lcheck')
    ops = [l.split(None, 1)[0] for l in p1]
    assert {'vpdpbusd', 'vpsubb', 'vpmaxub'} <= set(ops), ops
    pred = int(re.search(r'vpcmpub\s+k1,\s*zmm28,\s*zmm27,\s*(\d+)', '\n'.join(ck)).group(1))
    assert pred == 6, 'expected NLE (greater, unsigned)'
    wt = [(C['WT'] >> (8 * i)) & 255 for i in range(4)]
    wt = [w - 256 if w > 127 else w for w in wt]                      # signed bytes
    pat = bytes_of(z3.BitVecVal(C['PAT'], 32))
    lim = bytes_of(z3.BitVecVal(C['LIM'], 32))
    R = 3
    recs = [z3.BitVec(f'r{k}', 32) for k in range(R)]
    mx = [z3.BitVecVal(0, 8)] * 4                                     # vpxord zmm28
    dots = []
    for r in recs:
        b = bytes_of(r)
        # vpdpbusd zmm2 (= base 0 here), zmm1, zmm31: sum of u8 * s8 into the dword
        dots.append(sum(z3.ZeroExt(24, b[i]) * wt[i] for i in range(4)))
        d = [b[i] - pat[i] for i in range(4)]                          # vpsubb zmm3, zmm1, zmm29
        mx = [z3.If(z3.UGE(mx[i], d[i]), mx[i], d[i]) for i in range(4)]   # vpmaxub zmm28, zmm28, zmm3
    passed = z3.And([z3.ULE(mx[i], lim[i]) for i in range(4)])      # not (any byte > its limit)
    dig = lambda x: z3.And(z3.UGE(x, 0x30), z3.ULE(x, 0x39))
    rec_ok = [z3.And(dig(bytes_of(r)[0]), dig(bytes_of(r)[1]), dig(bytes_of(r)[2]), bytes_of(r)[3] == 0x0a) for r in recs]
    idv = [sum(z3.ZeroExt(24, bytes_of(r)[i] - 0x30) * m for i, m in ((0, 100), (1, 10), (2, 1))) for r in recs]
    goal = z3.And(passed == z3.And(rec_ok),
                  z3.Implies(passed, z3.And([z3.And(dots[k] == 5328 + idv[k], z3.ULT(idv[k], 1000)) for k in range(R)])))
    sv = z3.Solver(); sv.add(z3.Not(goal))
    r = sv.check()
    print(f'.Lpass1 {ops}, .Lcheck vpcmpub {pred}; WT {C["WT"]:#x} PAT {C["PAT"]:#x} LIM {C["LIM"]:#x}')
    print(f'{R} records per lane: ' + ('the check passes exactly on "ddd\\n" records, and each counter address is '
                                       'region + 5328 + ID (z3: unsat)' if r == z3.unsat else f'DIFFERS: {sv.model()}'))
    return 0 if r == z3.unsat else 1


if __name__ == '__main__':
    sys.exit(main())
