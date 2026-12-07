# AI-assisted (Claude), human review required.
"""Write 07/Day07/Input2.lean: certificates for part 2 (see 07/Day07/Lin.lean).

Gauss-Jordan elimination over the rationals on the lines as linear equations (x and y share the matrix),
tracking which weighted sum of lines gives each reduced row. For a name whose reduced row is just itself,
that weighted sum (scaled to whole weights) is the certificate that the name is forced.

* xComb: the weights for X, listed in breadth-first order from X so that collecting terms stays short.
* tkComb: the weights for TK, which is forced onto a half-integer x (so no whole placement exists).
* inputPlace: one placement at scale 4 (every name not forced set to 0), satisfying every line.

    python3 07/check/gen_part2.py 07/input.txt > 07/Day07/Input2.lean
"""
import os, sys
from collections import defaultdict, deque
from fractions import Fraction as F
from math import lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_input import parse, name, i as lit


def form(n, r):
    if r[0] == 'pt':
        return {n: F(1)}, (F(r[1]), F(r[2]))
    if r[0] == 'rel':
        d = {n: F(1)}
        d[r[1]] = d.get(r[1], F(0)) - 1
        return {k: v for k, v in d.items() if v}, (F(r[2]), F(r[3]))
    d = {n: F(2)}
    for a in (r[1], r[2]):
        d[a] = d.get(a, F(0)) - 1
    return {k: v for k, v in d.items() if v}, (F(0), F(0))


def axpy(dst, c, src):
    for k, v in src.items():
        nv = dst.get(k, F(0)) + c * v
        if nv:
            dst[k] = nv
        else:
            dst.pop(k, None)


def eliminate(ins):
    piv = {}
    for idx, (n, r) in enumerate(ins):
        d, (rx, ry) = form(n, r)
        comb = {idx: F(1)}
        for k in [k for k in d if k in piv]:
            if k in d:
                c = d[k]; pr, (px, py), pc = piv[k]
                axpy(d, -c, pr); axpy(comb, -c, pc); rx -= c * px; ry -= c * py
        if not d:
            if rx or ry:
                sys.exit(f'line {idx} contradicts the others')
            continue
        k = min(d); c = d[k]
        d = {a: v / c for a, v in d.items()}; comb = {a: v / c for a, v in comb.items()}; rx /= c; ry /= c
        for k2, (pr, (px, py), pc) in piv.items():
            if k in pr:
                cc = pr[k]; axpy(pr, -cc, d); axpy(pc, -cc, comb); piv[k2] = (pr, (px - cc * rx, py - cc * ry), pc)
        piv[k] = (d, (rx, ry), comb)
    return piv


def cert(ins, piv, nm):
    pr, (px, py), comb = piv[nm]
    assert list(pr) == [nm], f'{nm} is not forced'
    D = lcm(*[v.denominator for v in comb.values()])
    lam = {i: int(v * D) for i, v in comb.items()}
    # breadth-first order from nm
    by = defaultdict(list)
    for i in lam:
        for a in form(*ins[i])[0]:
            by[a].append(i)
    seen, order, q, sn = set(), [], deque([nm]), {nm}
    while q:
        a = q.popleft()
        for i in by[a]:
            if i not in seen:
                seen.add(i); order.append(i)
                for b in form(*ins[i])[0]:
                    if b not in sn:
                        sn.add(b); q.append(b)
    assert len(order) == len(lam)
    sx, sy = D * px, D * py
    assert sx.denominator == 1 and sy.denominator == 1
    return D, int(sx), int(sy), [(lam[i], i) for i in order], (px, py)


def main():
    ins = parse(sys.argv[1])
    piv = eliminate(ins)
    names = {n for n, _ in ins} | {r[1] for _, r in ins if r[0] == 'rel'} | {a for _, r in ins if r[0] == 'mid' for a in r[1:]}
    forced = [k for k, (pr, _, _) in piv.items() if list(pr) == [k]]
    frac = sorted((len(piv[k][2]), k) for k in forced if any(v.denominator != 1 for v in piv[k][1]))
    Dx, sxx, syx, cx, px = cert(ins, piv, 'X')
    tk = frac[0][1]
    Dt, sxt, syt, ct, pt = cert(ins, piv, tk)
    # placement at scale 4, free names 0
    P = {n: (0, 0) for n in names}
    for k, (pr, (rx, ry), _) in piv.items():
        P[k] = (4 * rx, 4 * ry)
    assert all(v[0].denominator == 1 and v[1].denominator == 1 for v in P.values() if isinstance(v[0], F))
    P = {k: (int(v[0]), int(v[1])) for k, v in P.items()}
    use = defaultdict(int)
    for n, r in ins:
        for a in form(n, r)[0]:
            use[a] += 1
    order = sorted(P, key=lambda k: -use[k])
    print(f'{len(names)} names, rank {len(piv)}, forced {len(forced)}, half-integer {len(frac)}; '
          f'X = {px} by {len(cx)} lines (D {Dx}); {tk} = {pt} by {len(ct)} lines (D {Dt})', file=sys.stderr)
    w = sys.stdout.write
    w('/-\nAdvent of Code 2026, Day 7, part 2: certificates for the puzzle input, written by 07/check/gen_part2.py.\n'
      'Do not edit. AI-assisted (Claude), human review required.\n-/\nimport Day07.Input\nimport Day07.Lin\n\nset_option maxRecDepth 20000\n\nnamespace Day07\n\n')
    w(f'/-- {len(cx)} weighted lines (weight, line index) that sum to {Dx} X. -/\ndef xComb : List (Int × Nat) := [\n')
    w(',\n'.join(f'  ({lit(c)}, {i})' for c, i in cx) + ']\n\n')
    w(f'/-- {len(ct)} weighted lines that sum to {Dt} {tk} (x = {pt[0]}). -/\ndef tkComb : List (Int × Nat) := [\n')
    w(',\n'.join(f'  ({lit(c)}, {i})' for c, i in ct) + ']\n\n')
    w(f'/-- {tk}, forced onto a half-integer point. -/\ndef tkName : Nat := {name(tk)}\n\n')
    w(f'/-- Right sides of tkComb: {Dt} {tk} = ({sxt}, {syt}). -/\ndef tkSum : Int × Int := ({lit(sxt)}, {lit(syt)})\n\n')
    w(f'/-- A placement at scale 4 of all {len(P)} names. -/\ndef inputPlace : Cert := [\n')
    w(',\n'.join(f'  ({name(k)}, ({lit(P[k][0])}, {lit(P[k][1])}))' for k in order) + ']\n\nend Day07\n')


if __name__ == '__main__':
    main()
