#!/usr/bin/env python3
"""Day 9's random inputs for the bench. AI-assisted (Claude), human review required.

Each board is one loop around a random spanning tree of an a x b grid of 2 x 2 blocks, some blocks left out
as obstructions; then each trace is damaged with some probability. A board is kept only if the part 2 rules
(two connections, two open sides, the chain rule) repair it completely, so its part 2 answer is the unique
repaired loop. The sizes cross the 64-, 128- and 192-column word boundaries; one has no final newline.

    python3 bench/day09/make_inputs.py      # writes bench/day09/inputs/random_*.txt
"""
import os, random, sys

SH = {'|': (1, 1, 0, 0), '-': (0, 0, 1, 1), 'F': (0, 1, 0, 1), '7': (0, 1, 1, 0), 'L': (1, 0, 0, 1), 'J': (1, 0, 1, 0)}
INV = {v: k for k, v in SH.items()}


def loop_board(rng, a, b, holes):
    hole = [[rng.random() < holes for _ in range(b)] for _ in range(a)]
    free = [(i, j) for i in range(a) for j in range(b) if not hole[i][j]]
    if not free: return None
    # start in the largest region of blocks, so that the loop covers most of the board
    region, best = {}, None
    for p in free:
        if p in region: continue
        comp, todo = [p], [p]; region[p] = p
        while todo:
            i, j = todo.pop()
            for q in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if 0 <= q[0] < a and 0 <= q[1] < b and not hole[q[0]][q[1]] and q not in region:
                    region[q] = p; comp.append(q); todo.append(q)
        if best is None or len(comp) > len(best): best = comp
    if len(best) < 0.8 * len(free): return None
    start = best[0]
    H, W = 2 * a, 2 * b
    con = [[set() for _ in range(W)] for _ in range(H)]
    def link(p, q):
        con[p[0]][p[1]].add(q); con[q[0]][q[1]].add(p)
    def unlink(p, q):
        con[p[0]][p[1]].discard(q); con[q[0]][q[1]].discard(p)
    for i in range(a):
        for j in range(b):
            r, c = 2 * i, 2 * j
            link((r, c), (r, c + 1)); link((r, c + 1), (r + 1, c + 1)); link((r + 1, c + 1), (r + 1, c)); link((r + 1, c), (r, c))
    seen = {start}; stack = [start]
    while stack:
        i, j = stack[-1]
        nb = [(i + di, j + dj) for di, dj in ((-1, 0), (1, 0), (0, -1), (0, 1))
              if 0 <= i + di < a and 0 <= j + dj < b and not hole[i + di][j + dj] and (i + di, j + dj) not in seen]
        if not nb: stack.pop(); continue
        x, y = rng.choice(nb); seen.add((x, y)); stack.append((x, y))
        if x == i:
            jj = min(j, y); r, c = 2 * i, 2 * jj + 1
            unlink((r, c), (r + 1, c)); unlink((r, c + 1), (r + 1, c + 1)); link((r, c), (r, c + 1)); link((r + 1, c), (r + 1, c + 1))
        else:
            ii = min(i, x); r, c = 2 * ii + 1, 2 * j
            unlink((r, c), (r, c + 1)); unlink((r + 1, c), (r + 1, c + 1)); link((r, c), (r + 1, c)); link((r, c + 1), (r + 1, c + 1))
    rows = []
    for r in range(H):
        row = ''
        for c in range(W):
            if (r // 2, c // 2) not in seen: row += '#'; continue
            s = con[r][c]
            row += INV[((r - 1, c) in s, (r + 1, c) in s, (r, c - 1) in s, (r, c + 1) in s)]
        rows.append(row)
    return rows


def repaired(g):
    """True if the part 2 rules decide every edge."""
    H, W = len(g), len(g[0])
    def side(r, c, d):
        return [(1, r - 1, c) if r > 0 else None, (1, r, c) if r + 1 < H else None,
                (0, r, c - 1) if c > 0 else None, (0, r, c) if c + 1 < W else None][d]
    K = {}
    for r in range(H):
        for c in range(W):
            ch = g[r][c]
            if ch == '#' or ch in SH:
                for d in range(4):
                    e = side(r, c, d)
                    if e: K[e] = 0 if ch == '#' else SH[ch][d]
    cells = [(r, c) for r in range(H) for c in range(W) if g[r][c] != '#']
    N = len(cells)
    D = [(-1, 0), (1, 0), (0, -1), (0, 1)]
    while True:
        ch = False
        for r, c in cells:
            es = [side(r, c, d) for d in range(4)]
            vs = [0 if e is None else K.get(e) for e in es]
            for d in range(4):
                e = es[d]
                if e is None or e in K: continue
                o = [vs[x] for x in range(4) if x != d]
                if o.count(1) >= 2: K[e] = 0; ch = True
                elif sum(v != 0 for v in o) <= 1: K[e] = 1; ch = True
        if ch: continue
        def on(r, c): return [(r + dr, c + dc) for d, (dr, dc) in enumerate(D) if side(r, c, d) and K.get(side(r, c, d)) == 1]
        found = False
        for s in cells:
            if len(on(*s)) != 1: continue
            prev, cur, n = None, s, 1
            while True:
                nx = [x for x in on(*cur) if x != prev]
                if not nx: break
                prev, cur, n = cur, nx[0], n + 1
            if cur != s and n < N and abs(s[0] - cur[0]) + abs(s[1] - cur[1]) == 1:
                a_, b_ = min(s, cur), max(s, cur)
                e = (1, a_[0], a_[1]) if a_[1] == b_[1] else (0, a_[0], a_[1])
                if e not in K: K[e] = 0; found = True
        if not found: break
    return all(side(r, c, d) is None or side(r, c, d) in K for r, c in cells for d in range(4))


def main():
    rng = random.Random(9)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'inputs')
    os.makedirs(out, exist_ok=True)
    # (blocks down, blocks across, hole probability, damage probability, final newline)
    plan = [(3, 3, 0.0, 0.6, True), (5, 10, 0.1, 0.6, True), (20, 65, 0.15, 0.55, True), (32, 32, 0.2, 0.6, True),
            (33, 100, 0.1, 0.5, True), (70, 70, 0.15, 0.6, True), (1, 20, 0.0, 0.5, True), (70, 70, 0.1, 0.65, False)]
    for k, (a, b, holes, pd, nl) in enumerate(plan, 1):
        for tries in range(200):
            g = loop_board(rng, a, b, holes)
            if g is None: continue
            dmg = [''.join('.' if ch != '#' and rng.random() < pd else ch for ch in row) for row in g]
            if repaired(dmg): break
            pd *= 0.97
        else:
            sys.exit(f'random_{k}: no board the rules repair')
        text = '\n'.join(dmg) + ('\n' if nl else '')
        open(os.path.join(out, f'random_{k}.txt'), 'w').write(text)
        print(f'random_{k}.txt: {len(dmg)} x {len(dmg[0])}, damage {pd:.2f}, tries {tries + 1}')


if __name__ == '__main__':
    main()
