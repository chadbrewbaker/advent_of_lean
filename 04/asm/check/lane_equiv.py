#!/usr/bin/env python3
# AI-assisted (Claude), human review required.
"""Day 4: the x86 assembly's byte lanes (04/asm/day04_x86_64.S) decide conflicts correctly, proved with z3.

    python3 04/asm/check/lane_equiv.py

Reads d4_join, d4_probe and d4_exact out of the assembly text and runs their per-byte instructions on
symbolic cells (r o y g b v ?):
  * join + probe: `vpaddb x, x` makes the code 2c, and `vpxorq` then `vpcmpgtb` against zero sets a lane's mask
    bit exactly when its two cells are both colors and different;
  * part 1 (d4_p1): for every shift d, the signed maximum of the pairs' xors (PAIR macro) compared with zero sets
    a lane's bit exactly when two cells d apart in that column are different colors (8 cells per column);
  * join + exact: from the starting values (broadcast constants) through `vpmaxub` / `vpxorq` / `vpminub` per
    row and the final `vpternlogq` / `vptestmb`, a lane's bit is set exactly when its column holds two
    different colors (checked for columns of 1 to 5 cells, '?' allowed anywhere).
Needs the z3 Python module (pip package z3-solver).
"""
import os, re, sys
import z3

SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'day04_x86_64.S')
CELLS = b'roygbv?'


def func(s, name):
    m = re.search(rf'^SYM\({name}\):\n(.*?)^END\(SYM\({name}\)\)', s, re.M | re.S)
    out = []
    for ln in m.group(1).splitlines():
        ln = re.sub(r'#.*$', '', ln).strip()
        if ln and not ln.endswith(':'):
            out.append(ln)
    return out


def cell(name):
    c = z3.BitVec(name, 8)
    return c, z3.Or([c == x for x in CELLS])


def main():
    s = open(SRC).read()
    join, probe, exact = func(s, 'd4_join'), func(s, 'd4_probe'), func(s, 'd4_exact')
    assert any(re.match(r'vpaddb\s+%zmm1,\s*%zmm1,\s*%zmm1', l) for l in join), 'join: codes 2c'
    code = lambda c: c + c                                          # vpaddb x, x
    # probe: vpxorq (J+q+l), zmm0 -> zmm2 ; vpcmpgtb zmm1(=0), zmm2 -> k1 : k1 = zmm2 > 0 signed
    assert any(l.startswith('vpxorq') for l in probe) and any(re.match(r'vpcmpgtb\s+%zmm1,\s*%zmm2,\s*%k1', l) for l in probe)
    assert any(re.match(r'vpxord\s+%zmm1,\s*%zmm1,\s*%zmm1', l) for l in probe)
    a, ra = cell('a'); b, rb = cell('b')
    conflict = z3.And(a != ord('?'), b != ord('?'), a != b)
    bit = (code(a) ^ code(b)) > 0                                   # signed compare
    sv = z3.Solver(); sv.add(ra, rb, bit != conflict)
    r1 = sv.check() == z3.unsat
    print('probe: lane bit = both colors and different (z3: unsat)' if r1 else f'probe: DIFFERS {sv.model()}')
    # exact: constants by the order of the vpbroadcastd after each movl
    consts = re.findall(r'movl\s+\$(0x[0-9a-f]+),\s*%eax\s*\n\s*vpbroadcastd\s+%eax,\s*%zmm(\d)', '\n'.join(exact))
    zc = {int(z): int(v, 16) & 255 for v, z in consts}
    body = '\n'.join(exact)
    init_mx = int(re.search(r'vmovdqa64\s+%zmm(\d),\s*%zmm0', body).group(1))
    init_mn = int(re.search(r'vmovdqa64\s+%zmm(\d),\s*%zmm1', body).group(1))
    xk = int(re.search(r'vpxorq\s+%zmm(\d),\s*%zmm2,\s*%zmm2', body).group(1))
    tl = re.search(r'vpternlogq\s+\$(0x[0-9a-f]+),\s*%zmm(\d),\s*%zmm1,\s*%zmm0', body)
    imm, tk = int(tl.group(1), 16), int(tl.group(2))
    assert 'vpmaxub %zmm2, %zmm0, %zmm0' in body and 'vpminub %zmm2, %zmm1, %zmm1' in body and 'vptestmb %zmm0, %zmm0, %k1' in body

    def tern(A, B, C):          # AT&T vpternlogq $imm, C, B, A(dest): bit = imm[(A<<2)|(B<<1)|C]
        r = z3.BitVecVal(0, 8)
        for bitpos in range(8):
            ab, bb, cb = (z3.Extract(bitpos, bitpos, x) for x in (A, B, C))
            idx = z3.Concat(ab, bb, cb)
            val = z3.BitVecVal(0, 1)
            for i in range(8):
                if (imm >> i) & 1:
                    val = z3.If(idx == i, z3.BitVecVal(1, 1), val)
            r = r | (z3.ZeroExt(7, val) << bitpos)
        return r
    ok = True
    for R in range(1, 6):
        cs = [cell(f'c{i}') for i in range(R)]
        mx, mn = z3.BitVecVal(zc[init_mx], 8), z3.BitVecVal(zc[init_mn], 8)
        for c, _ in cs:
            x = code(c)
            mx = z3.If(z3.UGE(mx, x), mx, x)
            x2 = x ^ zc[xk]
            mn = z3.If(z3.ULE(mn, x2), mn, x2)
        res = tern(mx, mn, z3.BitVecVal(zc[tk], 8))
        bad = res != 0
        spec = z3.Or([z3.And(ci != ord('?'), cj != ord('?'), ci != cj) for (ci, _), (cj, _) in
                      ((cs[i], cs[j]) for i in range(R) for j in range(i + 1, R))]) if R > 1 else z3.BoolVal(False)
        sv = z3.Solver(); sv.add(*[r for _, r in cs], bad != spec)
        good = sv.check() == z3.unsat
        ok &= good
        print(f'exact, column of {R}: lane bit = two different colors' + (' (z3: unsat)' if good else f' DIFFERS {sv.model()}'))
    # part 1: for each shift d, M = signed max over the pairs (R[j] ^ R[j+d]) (first pair by vpxorq, the rest by the
    # PAIR macro: vpxorq + vpmaxsb), then vpcmpgtb against zmm20 (zeroed): the lane's bit for d is set exactly
    # when some pair d apart in that column conflicts. Checked for every d the assembly uses, on 8 cells.
    p1 = func(s, 'd4_p1')
    assert re.search(r'\.macro PAIR a, b\s*\n\s*vpxorq\s+\\b, \\a, %zmm9\s*\n\s*vpmaxsb\s+%zmm9, %zmm8, %zmm8', s)
    assert re.search(r'vpxord\s+%zmm20, %zmm20, %zmm20', s)
    txt = '\n'.join(p1)
    blocks = re.findall(r'vpxorq\s+%zmm(\d), %zmm(\d), %zmm8\s*\n((?:\s*PAIR\s+%zmm\d, %zmm\d\s*\n)*)\s*vpcmpgtb\s+%zmm20, %zmm8, %k\d', txt)
    rows = [cell(f'r{i}') for i in range(8)]
    ok1 = bool(blocks)
    for b0, a0, pairs in blocks:
        pl = [(int(a0), int(b0))] + [(int(x), int(y)) for x, y in re.findall(r'PAIR\s+%zmm(\d), %zmm(\d)', pairs)]
        d = pl[0][1] - pl[0][0]
        assert all(y - x == d for x, y in pl), pl
        M = None
        for x, y in pl:
            v = code(rows[x][0]) ^ code(rows[y][0])
            M = v if M is None else z3.If(M >= v, M, v)                 # vpmaxsb: signed
        bitk = M > 0
        spec = z3.Or([z3.And(rows[j][0] != ord('?'), rows[j + d][0] != ord('?'), rows[j][0] != rows[j + d][0]) for j in range(8 - d)])
        sv = z3.Solver(); sv.add(*[r for _, r in rows], bitk != spec)
        g = sv.check() == z3.unsat
        ok1 &= g and len(pl) == 8 - d
        print(f'part 1, d = {d}: {len(pl)} pairs; lane bit = a conflict d apart' + (' (z3: unsat)' if g else f' DIFFERS {sv.model()}'))
    return 0 if (r1 and ok and ok1) else 1


if __name__ == '__main__':
    sys.exit(main())
