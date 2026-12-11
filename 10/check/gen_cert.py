"""Write Day10/Examples.lean or Day10/Data.lean: the regions as Lean grids, each with its certificate
(Day10/Cert.lean): tile codes, distance labels (BFS from the shelters), and component labels (the robot's
number plus one in a robot's maze, 0 elsewhere). AI-assisted (Claude), human review required.

    python3 -I 10/check/gen_cert.py 10/input.txt data   > 10/Day10/Data.lean
    python3 -I 10/check/gen_cert.py EXAMPLE.txt example > 10/Day10/Examples.lean
    python3 -I 10/check/gen_cert.py 10/input.txt check   (does Data.lean hold this input? exit 0 if so)
"""
import os
import sys
from collections import deque

CODE = {'#': 0, '.': 1, '@': 2, 'S': 3}


def regions(text):
    return [b.split('\n') for b in text.strip('\n').replace('\r', '').split('\n\n') if b.strip()]


def cert(g):
    H, W = len(g), max(len(r) for r in g)
    free = lambda r, c: 0 <= r < H and 0 <= c < len(g[r]) and g[r][c] != '#'
    dist = {}
    q = deque()
    for r in range(H):
        for c in range(len(g[r])):
            if g[r][c] == 'S':
                dist[(r, c)] = 0
                q.append((r, c))
    while q:
        r, c = q.popleft()
        for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            p = (r + dr, c + dc)
            if free(*p) and p not in dist:
                dist[p] = dist[(r, c)] + 1
                q.append(p)
    comp = {}
    robot_no = 0
    robots = [(r, c) for r in range(H) for c in range(len(g[r])) if g[r][c] == '@']
    for (r, c) in [(r, c) for r in range(H) for c in range(len(g[r])) if free(r, c)]:
        if (r, c) in comp:
            continue
        cells, q = [(r, c)], deque([(r, c)])
        comp[(r, c)] = None
        while q:
            x = q.popleft()
            for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                p = (x[0] + dr, x[1] + dc)
                if free(*p) and p not in comp:
                    comp[p] = None
                    cells.append(p)
                    q.append(p)
        rs = [p for p in cells if g[p[0]][p[1]] == '@']
        if len(rs) > 1:
            raise SystemExit('two robots share a maze: this certificate does not apply')
        label = (robots.index(rs[0]) + 1) if rs else 0
        if label >= 64:
            raise SystemExit('more than 63 robots')
        for p in cells:
            comp[p] = label
    tiles, lab, cmp = [], [], []
    for r in range(H):
        t = l = k = 0
        for c in reversed(range(len(g[r]))):
            t = t * 4 + CODE[g[r][c]]
            d = dist.get((r, c), 0) if g[r][c] != '#' else 0
            if comp.get((r, c), 0) == 0 and g[r][c] != 'S':
                d = 0
            assert d < 4096
            l = l * 4096 + d
            k = k * 64 + comp.get((r, c), 0)
        tiles.append(t); lab.append(l); cmp.append(k)
    answer = sum(dist[p] for p in robots)
    return tiles, lab, cmp, answer


def chain(xs, ind='  '):
    return '(' + (' ::\n' + ind).join(xs) + ' :: [])'


def grid_lean(g):
    rows = ['(' + ' :: '.join("'" + ch + "'" for ch in row) + ' :: [])' for row in g]
    return chain(rows, '   ')


def emit(rs, kind, src):
    out = [f'/-\nAdvent of Code 2026, Day 10: {"the puzzle input (10/input.txt)" if kind == "data" else "the three example regions of the puzzle text"}'
           f' and a certificate for each region, written by\ncheck/gen_cert.py. AI-assisted (Claude), human review required.\n-/',
           'import Day10.Cert', '', 'namespace Day10', '', 'set_option maxRecDepth 100000', '']
    name = 'input' if kind == 'data' else 'ex'
    answers = []
    for i, g in enumerate(rs, 1):
        t, l, k, a = cert(g)
        answers.append(a)
        out.append(f'def {name}{i} : Grid :=\n  {grid_lean(g)}\n')
        out.append(f'def {name}{i}Cert : Cert where\n  tiles := {chain([str(x) for x in t], "    ")}\n'
                   f'  lab := {chain([str(x) for x in l], "    ")}\n  comp := {chain([str(x) for x in k], "    ")}\n')
    out.append(f'/-- The regions, in order. -/\ndef {name}Regions : List Grid := ' + ' :: '.join(f'{name}{i}' for i in range(1, len(rs) + 1)) + ' :: []\n')
    out.append('end Day10\n')
    return '\n'.join(out), answers


def main():
    path, kind = sys.argv[1], sys.argv[2]
    rs = regions(open(path).read())
    if kind == 'check':
        here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'Day10', 'Data.lean')
        text, _ = emit(rs, 'data', path)
        same = open(here).read() == text
        print('Data.lean holds this input' if same else 'Data.lean does NOT hold this input')
        return 0 if same else 1
    text, answers = emit(rs, kind, path)
    sys.stdout.write(text)
    p = 1
    for a in answers:
        p *= a
    print(f'answers per region {answers}, product {p}', file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main())
