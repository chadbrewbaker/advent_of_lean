#!/usr/bin/env python3
"""Write Day12/ExampleData.lean, Day12/Examples.lean (the 25 x 25 example's certificate) and Day12/Data.lean
(the input). AI-assisted (Claude), human review required.   python3 12/check/gen_lean.py"""
import os, re, sys
from collections import deque
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def parse(text):
    return [(nm, rec.split(), mun.split()) for nm, rec, mun in
            re.findall(r'Room "(.)":\n\n((?:[^\n]+\n)+)\n((?:[^\n]+\n?)+)', text)]

def chars(row):
    return '[' + ', '.join("'%s'" % c for c in row) + ']'

def rooms_lean(name, rooms):
    out = [f'def {name} : Schematic := [']
    items = []
    for nm, rec, mun in rooms:
        items.append(f"  {{ name := '{nm}',\n    recur := [" + ',\n      '.join(chars(r) for r in rec) +
                     "],\n    mun := [" + ',\n      '.join(chars(r) for r in mun) + "] }")
    return '\n'.join(out) + '\n' + ',\n'.join(items) + ']\n'

def cell(rooms, k, x, i, j):
    R = {nm: (rec, mun) for nm, rec, mun in rooms}
    N = len(rooms[0][1])
    while k > 0:
        b = N ** k
        x = R[x][0][i // b][j // b]; i %= b; j %= b; k -= 1
    return R[x][1][i][j]

def main():
    probs = open(os.path.join(HERE, 'problem1.txt')).read()
    ex = parse(probs[probs.index('Room "T":'):probs.index('In both this example')] + '\n')
    inp = parse(open(os.path.join(HERE, 'input.txt')).read())
    hdr = '-- Advent of Code 2026, Day 12. Written by check/gen_lean.py. AI-assisted (Claude), human review required.\n'
    open(os.path.join(HERE, 'Day12/ExampleData.lean'), 'w').write(
        hdr + 'import Day12.Spec\n\nnamespace Day12\n\n/-- The example schematic from the puzzle text. -/\n' +
        rooms_lean('example1', ex) + '\nend Day12\n')
    open(os.path.join(HERE, 'Day12/Data.lean'), 'w').write(
        hdr + 'import Day12.Spec\n\nnamespace Day12\n\nset_option maxRecDepth 100000\n\n/-- The puzzle input (12/input.txt). -/\n' +
        rooms_lean('input', inp) + '\nend Day12\n')
    # the example's level-1 block: BFS from the left column
    S = 25
    fl = [[cell(ex, 1, 'T', i, j) == '.' for j in range(S)] for i in range(S)]
    dist = [[None] * S for _ in range(S)]; par = {}
    q = deque()
    for i in range(S):
        if fl[i][0]: dist[i][0] = 0; q.append((i, 0))
    while q:
        r, c = q.popleft()
        for a, b in ((r + 1, c), (r - 1, c), (r, c + 1), (r, c - 1)):
            if 0 <= a < S and 0 <= b < S and fl[a][b] and dist[a][b] is None:
                dist[a][b] = dist[r][c] + 1; par[(a, b)] = (r, c); q.append((a, b))
    n, end = min((dist[i][S - 1], i) for i in range(S) if fl[i][S - 1] and dist[i][S - 1] is not None)
    walk = [(end, S - 1)]
    while walk[-1] in par: walk.append(par[walk[-1]])
    walk.reverse()
    BIG = 10 ** 6
    phi = [[dist[i][j] if dist[i][j] is not None else BIG for j in range(S)] for i in range(S)]
    phi_l = '[' + ',\n    '.join('[' + ', '.join(map(str, r)) + ']' for r in phi) + ']'
    walk_l = '[' + ', '.join(f'({a}, {b})' for a, b in walk) + ']'
    open(os.path.join(HERE, 'Day12/Examples.lean'), 'w').write(f'''/-
Advent of Code 2026, Day 12: the example of the puzzle text, checked by the kernel.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.
Written by check/gen_lean.py.

With no expansion, the example's room T is its level-1 block: 25 x 25. The fewest steps across is {n}
(`ex_answer0`): a walk of {n} steps, and the breadth-first distances from the left column as the
certificate that none is shorter.
-/
import Day12.Cert
import Day12.ExampleData

namespace Day12

/-- Breadth-first distances from the left column's floor ({BIG} where unreachable). -/
def ex0Labels : List (List Nat) := {phi_l}

/-- A walk across, {n} steps. -/
def ex0Walk : List (Nat × Nat) := {walk_l}

theorem ex0_cert : certOk example1 1 'T' ex0Labels {n} = true := by decide +kernel

theorem ex0_across : Across example1 1 'T' ex0Walk :=
  ⟨walk_of_walkB _ (by decide +kernel), by decide, by decide +kernel⟩

/-- The example with no expansion: {n} steps. -/
theorem ex_answer0 : MinSteps example1 1 'T' {n} :=
  minSteps_of_cert ex0_cert ex0Walk ex0_across (by decide)

end Day12
''')
    print('example: level 1 answer', n, 'walk', len(walk))

if __name__ == '__main__':
    main()
