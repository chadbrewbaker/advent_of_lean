#!/usr/bin/env python3
"""Day 9: run the deduction rules in rounds and write the Lean certificate.
AI-assisted (Claude), human review required.

    python3 check/gen_cert.py input.txt input            # prints the defs of Day09/Data.lean
    python3 check/gen_cert.py input.txt input --part1    # writes Day09/Rows/*.lean, prints Part1's theorems

Each round applies the three rules (given, two_on, two_open) to the facts of the rounds before it. The
certificate lists every fact with its round; Day09/Cert.lean checks it is closed and well-founded.
"""
import sys

SH = {'|': (1, 1, 0, 0), '-': (0, 0, 1, 1), 'F': (0, 1, 0, 1), '7': (0, 1, 1, 0), 'L': (1, 0, 0, 1), 'J': (1, 0, 1, 0)}


def solve(g):
    H, W = len(g), len(g[0])

    def side(r, c, d):            # up down left right -> (vertical?, r, c)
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
    rnd = 0
    while True:
        rnd += 1
        new = {}
        for r in range(H):
            for c in range(W):
                if g[r][c] == '#': continue
                es = [side(r, c, d) for d in range(4)]
                vs = [0 if e is None else K.get(e) for e in es]
                for d in range(4):
                    e = es[d]
                    if e is None or e in K: continue
                    others = [vs[x] for x in range(4) if x != d]
                    if others.count(1) >= 2: b = 0
                    elif sum(v != 0 for v in others) <= 1: b = 1
                    else: continue
                    if new.get(e, b) != b: raise SystemExit(f'contradiction at {e}')
                    new[e] = b
        if not new: break
        K.update(new); R.update({e: rnd for e in new})
    return K, R


def grids(g, K, R):
    H, W = len(g), len(g[0])
    if max(R.values(), default=0) >= 1024: raise SystemExit('1024 rounds or more: widen the rank digits')
    digits = lambda xs, base: sum(x * base ** i for i, x in enumerate(xs))
    kh = [digits([K.get((0, r, c), -1) + 1 for c in range(W - 1)], 4) for r in range(H)]
    kv = [digits([K.get((1, r, c), -1) + 1 for c in range(W)], 4) for r in range(H - 1)]
    rh = [digits([R.get((0, r, c), 0) for c in range(W - 1)], 1024) for r in range(H)]
    rv = [digits([R.get((1, r, c), 0) for c in range(W)], 1024) for r in range(H - 1)]
    code = {ch: i for i, ch in enumerate('#.|-F7LJ')}
    tiles = [digits([code[ch] for ch in row], 8) for row in g]
    return tiles, kh, kv, rh, rv


def lean_rows(rows, indent='    '):
    """The board as lists of characters, the certificate as one number per row, written as `a :: b :: []`.
    (A long `[a, b, ...]` literal elaborates into nested `have`s that the kernel substitutes on every lookup,
    and string literals would make it decode UTF-8.)"""
    def row(r):
        if isinstance(r, str): return '(' + ' :: '.join(repr(ch) for ch in r) + ' :: [])'
        return str(r)
    return (' ::\n' + indent).join(row(r) for r in rows) + ' :: []'


def defs(name, g):
    K, R = solve(g)
    tiles, kh, kv, rh, rv = grids(g, K, R)
    out = [f'def {name}Grid : Grid :=\n  {lean_rows(g, "   ")}\n',
           f'def {name}Cert : Cert where']
    for f, rows in (('tiles', tiles), ('kh', kh), ('kv', kv), ('rh', rh), ('rv', rv)):
        out.append(f'  {f} := {lean_rows(rows)}')
    return '\n'.join(out) + '\n', max(R.values(), default=0)


COST = {'|': 2, '-': 3, 'F': 5, '7': 7, 'L': 11, 'J': 13}
INV = {v: k for k, v in SH.items()}


def row_costs(g):
    """Print time of each row: intact traces and damaged tiles whose four sides are all known."""
    H, W = len(g), len(g[0])
    K, _ = solve(g)
    def sidev(r, c, d):
        e = [(1, r - 1, c) if r > 0 else None, (1, r, c) if r + 1 < H else None,
             (0, r, c - 1) if c > 0 else None, (0, r, c) if c + 1 < W else None][d]
        return 0 if e is None else K.get(e)
    out = []
    for r in range(H):
        t = 0
        for c in range(W):
            ch = g[r][c]
            if ch == '.':
                ch = INV.get(tuple(sidev(r, c, d) for d in range(4)), '.')
            t += COST.get(ch, 0) * (1 + r + 1000 * c)
        out.append(t)
    return out


def part1(name, g, chunk=5, per_file=2):
    """The checks and the sum in chunks of `chunk` rows, one theorem each, `per_file` chunks to a module
    (Day09/Rows/RowsNN.lean): the kernel's cache lasts one theorem and a process's memory one module, so
    this bounds memory, and lake checks the modules in parallel. Returns {module: text} and Part1's chain."""
    H = len(g)
    costs = row_costs(g)
    los = list(range(0, H, chunk))
    sizes = [min(chunk, H - lo) for lo in los]
    vals = [sum(costs[lo:lo + n]) for lo, n in zip(los, sizes)]
    G, C = f'{name}Grid', f'{name}Cert'
    files = {}
    for f0 in range(0, len(los), per_file):
        mod = f'Rows{f0 // per_file:02d}'
        body = []
        for i in range(f0, min(f0 + per_file, len(los))):
            lo, n = los[i], sizes[i]
            body.append(f'theorem closed_{i} : allIn (rowClosed {G} {C}) {lo} {n} = true := by decide +kernel')
            body.append(f'theorem ranked_{i} : allIn (rowRanked {G} {C}) {lo} {n} = true := by decide +kernel')
            body.append(f'theorem cost_{i} : sumFrom (rowCost {G}.w (shapeK {G} {C})) {lo} {n} = {vals[i]} := by\n'
                        f'  decide +kernel')
        rows = f'{los[f0]} to {los[min(f0 + per_file, len(los)) - 1] + sizes[min(f0 + per_file, len(los)) - 1] - 1}'
        files[mod] = (f'/-\nAdvent of Code 2026, Day 9, part 1: the certificate checks and the print time for rows {rows}.\n'
                      f'AI-assisted (Claude), human review required. Generated by check/gen_cert.py.\n-/\n'
                      f'import Day09.Data\n\nnamespace Day09\n\n' + '\n\n'.join(body) + '\n\nend Day09\n')
    def chain(kind, i):
        if i == len(los) - 1: return f'{kind}_{i}'
        rest = sum(sizes[i + 1:])
        f = 'allIn_split' if kind != 'cost' else 'sumFrom_chain'
        return f'{f} (a := {sizes[i]}) (b := {rest}) {kind}_{i}\n      ({chain(kind, i + 1)})'
    total = sum(vals)
    out = [f'theorem {name}_h : {G}.h = {H} := by decide +kernel']
    for kind, fn in (('closed', 'rowClosed'), ('ranked', 'rowRanked')):
        out.append(f'theorem {name}_{kind} : {kind} {G} {C} = true := by\n'
                   f'  have h : allIn ({fn} {G} {C}) 0 {H} = true :=\n    {chain(kind, 0)}\n'
                   f'  unfold {kind}; rw [{name}_h]; exact h')
    out.append(f'theorem {name}_total : sumBelow (rowCost {G}.w (shapeK {G} {C})) {G}.h = {total} := by\n'
               f'  have h : sumFrom (rowCost {G}.w (shapeK {G} {C})) 0 {H} = {total} :=\n'
               f'    {chain("cost", 0)}\n'
               f'  rw [{name}_h, ← sumFrom_zero, h]')
    imports = ''.join(f'import Day09.Rows.{m}\n' for m in files)
    return files, imports, '\n\n'.join(out) + '\n', total


if __name__ == '__main__':
    g = open(sys.argv[1]).read().split()
    if len(sys.argv) > 3 and sys.argv[3] == '--part1':        # writes Day09/Rows/*.lean, prints Part1's chain
        import os
        files, imports, text, total = part1(sys.argv[2], g)
        os.makedirs('Day09/Rows', exist_ok=True)
        for mod, body in files.items():
            open(f'Day09/Rows/{mod}.lean', 'w').write(body)
        print(imports + '\n' + text)
        print(f'-- total {total}, {len(files)} modules', file=sys.stderr)
    else:
        text, rounds = defs(sys.argv[2], g)
        print(text)
        print(f'-- {rounds} rounds', file=sys.stderr)
