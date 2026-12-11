#!/usr/bin/env python3
"""Random test inputs for Day 10 (bench/day10/inputs/random_N.txt). AI-assisted (Claude), human review required.

Each input is a few regions separated by blank lines. A region is a row of k mazes side by side, each a random
maze on an m x m grid of cells (walls '#' between cells), with one robot '@' and one or more shelters 'S'. Every
robot has a maze of its own, as in the puzzle. The mazes vary: perfect (a tree, like the puzzle's), or with
extra openings (loops); robot and shelters in the corners (like the puzzle) or anywhere. The answers come from
ref.c (bash bench/run.sh --answers 10).

    python3 -I bench/day10/make_inputs.py [N] [SEED]
"""
import os, random, sys

def maze(m, rng, loops):
    """an m x m cell maze as a list of strings of size (2m+1) x (2m+1)"""
    W = 2 * m + 1
    g = [['#'] * W for _ in range(W)]
    seen = [[False] * m for _ in range(m)]
    stack = [(0, 0)]
    seen[0][0] = True
    g[1][1] = '.'
    while stack:
        r, c = stack[-1]
        nb = [(r + dr, c + dc, dr, dc) for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1))
              if 0 <= r + dr < m and 0 <= c + dc < m and not seen[r + dr][c + dc]]
        if not nb:
            stack.pop()
            continue
        nr, nc, dr, dc = rng.choice(nb)
        seen[nr][nc] = True
        g[2 * r + 1 + dr][2 * c + 1 + dc] = '.'
        g[2 * nr + 1][2 * nc + 1] = '.'
        stack.append((nr, nc))
    for _ in range(loops):                       # knock out walls between cells: loops
        r, c = rng.randrange(1, W - 1), rng.randrange(1, W - 1)
        if (r % 2) != (c % 2):
            g[r][c] = '.'
    return g

def solvable(text, limit=300000):
    """broadcast mode can be impossible (the robots never line up); keep a region only if a search finds a word"""
    import heapq
    from collections import deque
    g = text.split('\n'); H = len(g); D = ((-1, 0), (1, 0), (0, -1), (0, 1))
    ok = lambda r, c: 0 <= r < H and 0 <= c < len(g[r]) and g[r][c] != '#'
    robots = []
    for r in range(H):
        for c in range(len(g[r])):
            if g[r][c] != '@':
                continue
            idx = {(r, c): 0}; cells = [(r, c)]; q = deque(cells)
            while q:
                x = q.popleft()
                for d in D:
                    y = (x[0] + d[0], x[1] + d[1])
                    if ok(*y) and y not in idx:
                        idx[y] = len(cells); cells.append(y); q.append(y)
            nxt = [[idx.get((x[0] + d[0], x[1] + d[1]), i) for d in D] for i, x in enumerate(cells)]
            dist = [None] * len(cells); q = deque()
            for i, x in enumerate(cells):
                if g[x[0]][x[1]] == 'S':
                    dist[i] = 0; q.append(i)
            while q:
                x = q.popleft()
                for y in nxt[x]:
                    if dist[y] is None:
                        dist[y] = dist[x] + 1; q.append(y)
            if dist[0] is None:
                return False
            robots.append((nxt, dist))
    h = lambda s: max(robots[i][1][s[i]] for i in range(len(s)))
    s0 = tuple(0 for _ in robots); best = {s0: 0}; pq = [(h(s0), 0, s0)]
    while pq and len(best) < limit:
        f, gg, st = heapq.heappop(pq)
        if best[st] != gg:
            continue
        if h(st) == 0:
            return True
        for k in range(4):
            n = tuple(robots[i][0][st[i]][k] for i in range(len(st)))
            if None in (robots[i][1][n[i]] for i in range(len(n))):
                continue
            if n not in best or gg + 1 < best[n]:
                best[n] = gg + 1; heapq.heappush(pq, (gg + 1 + h(n), gg + 1, n))
    return False

def region(rng):
    while True:
        t = region1(rng)
        if solvable(t):
            return t

def region1(rng):
    k = rng.choice([1, 2, 2, 3, 4, 5, 6, 8, 12])
    m = {1: rng.randint(2, 30), 2: rng.randint(2, 24), 3: rng.randint(2, 10), 4: rng.randint(2, 6)}.get(k, rng.randint(2, 4))
    corners = rng.random() < 0.6
    out = []
    for _ in range(k):
        g = maze(m, rng, 0 if rng.random() < 0.5 else rng.randint(1, m * m // 2 + 1))
        cells = [(r, c) for r in range(len(g)) for c in range(len(g)) if g[r][c] == '.']
        if corners:
            rob, shel = (1, 1), [(2 * m - 1, 2 * m - 1)]
        else:
            rob = rng.choice(cells)
            rest = [p for p in cells if p != rob] or [rob]
            shel = rng.sample(rest, min(len(rest), rng.choice([1, 1, 2, 3])))
        for r, c in shel:
            g[r][c] = 'S'
        g[rob[0]][rob[1]] = '@'                  # a robot may start on a shelter only if nothing else fits
        out.append(g)
    rows = []
    for r in range(2 * m + 1):
        rows.append('#'.join(''.join(g[r]) for g in out))
    return '\n'.join(rows)

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 10)
    d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "inputs")
    os.makedirs(d, exist_ok=True)
    for i in range(1, n + 1):
        regs = [region(rng) for _ in range(rng.randint(1, 5))]
        text = '\n\n'.join(regs) + ('\n' if i != 3 else '')     # random_3 has no final newline
        open(os.path.join(d, f"random_{i}.txt"), "w").write(text)

if __name__ == "__main__":
    main()
