#!/usr/bin/env python3
"""Day 9 part 2: deduce every edge (part 1's rules plus the chain rule) in rounds and write the Lean
certificate. AI-assisted (Claude), human review required.

    python3 check/gen_cert2.py input.txt input            # prints the defs of Day09/Data2.lean
    python3 check/gen_cert2.py input.txt input --part2    # writes Day09/Rows2/*.lean, prints Part2's theorems

Round t applies the degree rules (given, two_on, two_open) to the facts of earlier rounds; when they find
nothing, it applies the chain rule instead: an unknown edge joining the two ends of a chain of known
connections, shorter than the whole loop (and than LMAX tiles), is unconnected. Day09/Cert2.lean re-walks each chain itself.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_cert import SH, COST, INV, lean_rows

DIRS = [(-1, 0), (1, 0), (0, -1), (0, 1)]
LMAX = 500    # the chain rule only for chains under 500 tiles: enough for the input (the kernel re-walks each
              # chain, and the input's longest, 18952 tiles, would need about 7 GB)


def solve2(g):
    H, W = len(g), len(g[0])

    def side(r, c, d):
        if d == 0: return (1, r - 1, c) if r > 0 else None
        if d == 1: return (1, r, c) if r + 1 < H else None
        if d == 2: return (0, r, c - 1) if c > 0 else None
        return (0, r, c) if c + 1 < W else None

    K, R = {}, {}
    for r in range(H):
        for c in range(W):
            ch = g[r][c]
            if ch == '#' or ch in SH:
                for d in range(4):
                    e = side(r, c, d)
                    if e:
                        b = 0 if ch == '#' else SH[ch][d]
                        if K.get(e, b) != b: raise SystemExit(f'contradiction at {e}')
                        K[e], R[e] = b, 0
    cells = [(r, c) for r in range(H) for c in range(W) if g[r][c] != '#']
    N = len(cells)
    rnd = 0
    while True:
        rnd += 1
        new = {}
        for r, c in cells:
            es = [side(r, c, d) for d in range(4)]
            vs = [0 if e is None else K.get(e) for e in es]
            for d in range(4):
                e = es[d]
                if e is None or e in K: continue
                o = [vs[x] for x in range(4) if x != d]
                if o.count(1) >= 2: b = 0
                elif sum(v != 0 for v in o) <= 1: b = 1
                else: continue
                if new.get(e, b) != b: raise SystemExit(f'contradiction at {e}')
                new[e] = b
        if not new:                                    # the chain rule
            def on(r, c):
                return [(r + dr, c + dc) for d, (dr, dc) in enumerate(DIRS) if side(r, c, d) and K.get(side(r, c, d)) == 1]
            for s in cells:
                if len(on(*s)) != 1: continue
                prev, cur, length = None, s, 1
                while True:
                    nx = [x for x in on(*cur) if x != prev]
                    if not nx: break
                    prev, cur, length = cur, nx[0], length + 1
                if cur != s and length < min(N, LMAX) and abs(s[0] - cur[0]) + abs(s[1] - cur[1]) == 1:
                    a, b = min(s, cur), max(s, cur)
                    e = (1, a[0], a[1]) if a[1] == b[1] else (0, a[0], a[1])
                    if e not in K: new[e] = 0
        if not new: break
        K.update(new); R.update({e: rnd for e in new})
    missing = [(r, c) for r, c in cells for d in range(4) if side(r, c, d) and side(r, c, d) not in K]
    if missing: raise SystemExit(f'{len(missing)} edges not deduced')
    board = []
    for r in range(H):
        row = ''
        for c in range(W):
            ch = g[r][c]
            if ch != '#':
                ch = INV[tuple(0 if side(r, c, d) is None else K[side(r, c, d)] for d in range(4))]
            row += ch
        board.append(row)
    # the loop, numbered from the first open tile
    pos, order = {}, []
    prev, cur = None, cells[0]
    while cur not in pos:
        pos[cur] = len(order); order.append(cur)
        r, c = cur
        nx = [(r + dr, c + dc) for d, (dr, dc) in enumerate(DIRS) if SH[board[r][c]][d] and (r + dr, c + dc) != prev]
        prev, cur = cur, nx[0]
    if len(order) != N: raise SystemExit('not one loop')
    return K, R, board, pos, order, N


def digits(xs, base):
    return sum(x * base ** i for i, x in enumerate(xs))


def defs(name, g):
    H, W = len(g), len(g[0])
    K, R, board, pos, order, N = solve2(g)
    kh = [digits([K.get((0, r, c), -1) + 1 for c in range(W - 1)], 4) for r in range(H)]
    kv = [digits([K.get((1, r, c), -1) + 1 for c in range(W)], 4) for r in range(H - 1)]
    rh = [digits([R.get((0, r, c), 0) for c in range(W - 1)], 1024) for r in range(H)]
    rv = [digits([R.get((1, r, c), 0) for c in range(W)], 1024) for r in range(H - 1)]
    pr = [digits([pos.get((r, c), 0) for c in range(W)], 32768) for r in range(H)]
    od = digits([r * W + c for r, c in order], 32768)
    assert max(R.values()) < 1024 and N < 32768 and H * W < 32768
    out = [f'def {name}2Cert : Cert2 where',
           f'  k := {{ tiles := {name}Cert.tiles,']
    for f, rows in (('kh', kh), ('kv', kv), ('rh', rh), ('rv', rv)):
        out.append(f'          {f} := {lean_rows(rows, "            ")}' + (',' if f != 'rv' else ' }'))
    out.append(f'  n := {N}')
    out.append(f'  posRows := {lean_rows(pr, "    ")}')
    out.append(f'  order := 0x{od:x}')
    return '\n'.join(out) + '\n', max(R.values()), board


def part2(name, g, chunk=5, per_file=2):
    H, W = len(g), len(g[0])
    _, _, board, _, _, N = solve2(g)
    costs = [sum(COST.get(ch, 0) * (1 + r + 1000 * c) for c, ch in enumerate(row)) for r, row in enumerate(board)]
    counts = [sum(ch != '#' for ch in row) for row in g]
    los = list(range(0, H, chunk))
    sizes = [min(chunk, H - lo) for lo in los]
    vals = [sum(costs[lo:lo + n]) for lo, n in zip(los, sizes)]
    cnts = [sum(counts[lo:lo + n]) for lo, n in zip(los, sizes)]
    G, Q = f'{name}Grid', f'{name}2Cert'
    F = f'(fun r c => if isTrace (boardK {G} {Q}.k r c) then some (boardK {G} {Q}.k r c) else none)'
    CNT = f'(fun r => sumBelow (fun c => if tileK {Q}.k r c == \'#\' then 0 else 1) {G}.w)'
    files = {}
    for f0 in range(0, len(los), per_file):
        mod = f'Rows{f0 // per_file:02d}'
        body = []
        for i in range(f0, min(f0 + per_file, len(los))):
            lo, n = los[i], sizes[i]
            body += [f'theorem ranked2_{i} : allIn (rowRanked2 {G} {Q}.k {Q}.n) {lo} {n} = true := by decide +kernel',
                     f'theorem complete_{i} : allIn (fun r => allIn (fun c => Dir.all.all fun d =>\n'
                     f'    match side {G} r c d with\n    | none => true\n    | some e => ({Q}.k.fact e).isSome) 0 {G}.w) {lo} {n} = true := by\n  decide +kernel',
                     f'theorem shaped_{i} : allIn (fun r => allIn (cellOk2 {G} {Q}.k r) 0 {G}.w) {lo} {n} = true := by\n  decide +kernel',
                     f'theorem looped_{i} : allIn (fun r => allIn (loopCell {G} {Q} r) 0 {G}.w) {lo} {n} = true := by\n  decide +kernel',
                     f'theorem count_{i} : sumFrom {CNT} {lo} {n} = {cnts[i]} := by decide +kernel',
                     f'theorem cost2_{i} : sumFrom (rowCost {G}.w {F}) {lo} {n} = {vals[i]} := by\n  decide +kernel']
        last = min(f0 + per_file, len(los)) - 1
        files[mod] = (f'/-\nAdvent of Code 2026, Day 9, part 2: the certificate checks, tile count and print time for rows '
                      f'{los[f0]} to {los[last] + sizes[last] - 1}.\nAI-assisted (Claude), human review required. '
                      f'Generated by check/gen_cert2.py.\n-/\nimport Day09.Data2\n\nnamespace Day09\n\n'
                      + '\n\n'.join(body) + '\n\nend Day09\n')

    def chain(kind, i, f):
        if i == len(los) - 1: return f'{kind}_{i}'
        return f'{f} (a := {sizes[i]}) (b := {sum(sizes[i + 1:])}) {kind}_{i}\n      ({chain(kind, i + 1, f)})'
    total = sum(vals)
    out = []
    for kind, fn in (('ranked2', f'rowRanked2 {G} {Q}.k {Q}.n'),
                     ('complete', None), ('shaped', None), ('looped', None)):
        stmt = {'ranked2': f'ranked2 {G} {Q}.k {Q}.n', 'complete': f'complete {G} {Q}.k',
                'shaped': f'shaped {G} {Q}.k', 'looped': f'looped {G} {Q}'}[kind]
        out.append(f'theorem {name}_{kind} : {stmt} = true := by\n'
                   f'  unfold {stmt.split()[0]}; rw [{name}_h]\n  exact {chain(kind, 0, "allIn_split")}')
    out.append(f'theorem {name}_count : countK {Q}.k {G}.h {G}.w = {Q}.n := by\n'
               f'  have h : sumFrom {CNT} 0 {H} = {N} :=\n    {chain("count", 0, "sumFrom_chain")}\n'
               f'  unfold countK; rw [{name}_h, ← sumFrom_zero, h]; rfl')
    out.append(f'theorem {name}_total2 : sumBelow (rowCost {G}.w {F}) {G}.h = {total} := by\n'
               f'  have h : sumFrom (rowCost {G}.w {F}) 0 {H} = {total} :=\n    {chain("cost2", 0, "sumFrom_chain")}\n'
               f'  rw [{name}_h, ← sumFrom_zero, h]')
    imports = ''.join(f'import Day09.Rows2.{m}\n' for m in files)
    return files, imports, '\n\n'.join(out) + '\n', total


if __name__ == '__main__':
    g = open(sys.argv[1]).read().split()
    if len(sys.argv) > 3 and sys.argv[3] == '--part2':
        files, imports, text, total = part2(sys.argv[2], g)
        os.makedirs('Day09/Rows2', exist_ok=True)
        for mod, body in files.items():
            open(f'Day09/Rows2/{mod}.lean', 'w').write(body)
        print(imports + '\n' + text)
        print(f'-- total {total}, {len(files)} modules', file=sys.stderr)
    else:
        text, rounds, board = defs(sys.argv[2], g)
        print(text)
        print(f'-- {rounds} rounds', file=sys.stderr)
