#!/usr/bin/env python3
"""Random Day 12 schematics for the bench (no puzzle text or input). AI-assisted (Claude), human review required.

    python3 bench/day12/make_inputs.py [count=8] [seed=12]

Each schematic has N x N rooms (N = 11, 15, 19 or 23), 20 to 48 of them, named by letters and digits, one of
them T. Rooms with no dead side (T among them) have a middle row of such rooms, so they can be crossed
at every level. A room's mundane diagram is a maze (a random spanning tree of the cells at odd coordinates, with a
few extra openings), its four doors in the middles of its walls; some doors are dead ends (a one-cell stub
walled off from the maze). Each room has a set of dead sides, and its recursive diagram puts, on every edge
position off the middle, a room that is dead on that side (corners: dead on both), and in the middle of a
dead side a room dead on that side too (in the middle of an open side, one open on it); so every block at every level has dead-end doors where the block
method needs them. A schematic is kept if 12/day12.c solves it (the condition holds at every level and the
workshop can be crossed)."""
import os, random, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
NAMES = "ABCDEFGHIJKLMNOPQRSUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"   # T is added on its own
L, R, T, B = 0, 1, 2, 3


def maze(rng, n, dead):
    """an n x n mundane room: '#' walls, '.' floor; a door in each wall's middle; doors in `dead` lead nowhere"""
    g = [["#"] * n for _ in range(n)]
    m = n // 2
    inner = {L: (m, 1), R: (m, n - 2), T: (1, m), B: (n - 2, m)}
    out = {inner[s] for s in dead}                          # a dead door's inner cell stays a wall
    cells = [(r, c) for r in range(1, n - 1, 2) for c in range(1, n - 1, 2) if (r, c) not in out]
    valid = set(cells)
    start = rng.choice(cells)
    seen = {start}
    g[start[0]][start[1]] = "."
    stack = [start]
    while stack:
        r, c = stack[-1]
        nb = [(r + dr, c + dc, dr, dc) for dr, dc in ((2, 0), (-2, 0), (0, 2), (0, -2))
              if (r + dr, c + dc) in valid and (r + dr, c + dc) not in seen]
        if not nb:
            stack.pop()
            continue
        a, b, dr, dc = rng.choice(nb)
        g[r + dr // 2][c + dc // 2] = "."
        g[a][b] = "."
        seen.add((a, b))
        stack.append((a, b))
    for _ in range(rng.randint(0, n)):                          # a few loops
        r, c = rng.randrange(1, n - 1), rng.randrange(1, n - 1)
        if (r % 2) != (c % 2) and all((r + dr, c + dc) not in out for dr, dc in ((0, 1), (0, -1), (1, 0), (-1, 0))):
            g[r][c] = "."
    door = {L: (m, 0), R: (m, n - 1), T: (0, m), B: (n - 1, m)}
    for s in (L, R, T, B):
        g[door[s][0]][door[s][1]] = "."                         # a dead door: a one-cell stub in the wall
    return ["".join(row) for row in g]


def schematic(rng):
    n = rng.choice((11, 15, 19, 23))
    nr = rng.randint(20, 48)
    names = ["T"] + rng.sample(NAMES, nr - 1)
    masks = {}
    # every needed kind of dead set exists: each side, each corner pair; T is open on the left and the right
    need = [{L}, {R}, {T}, {B}, {L, T}, {L, B}, {R, T}, {R, B}]
    for i, nm in enumerate(names):
        if nm == "T":
            masks[nm] = set()
        elif i - 1 < len(need):
            masks[nm] = set(need[i - 1])
        else:
            k = rng.choices((0, 1, 2), (5, 3, 1))[0]
            masks[nm] = set(rng.sample([L, R, T, B], k))
    m = n // 2

    def pick(must, open_):
        opts = [nm for nm in names if must <= masks[nm] and not (open_ & masks[nm])]
        return rng.choice(opts)

    rooms = []
    for nm in names:
        rec = []
        for i in range(n):
            row = ""
            for j in range(n):
                must, open_ = set(), set()
                for s, on in ((T, i == 0), (B, i == n - 1), (L, j == 0), (R, j == n - 1)):
                    mid = (j if s in (T, B) else i) == m
                    if on and (not mid or s in masks[nm]): must.add(s)
                    elif on: open_.add(s)            # the middle of an open side: its door must stay open
                if not masks[nm] and i == m:          # open rooms: a middle row of open rooms, so they can be crossed
                    row += rng.choice([x for x in names if not masks[x]])
                else:
                    row += pick(must, open_)
            rec.append(row)
        rooms.append((nm, rec, maze(rng, n, masks[nm])))
    rng.shuffle(rooms)
    return "\n\n\n".join(f'Room "{nm}":\n\n' + "\n".join(rec) + "\n\n" + "\n".join(mun) for nm, rec, mun in rooms) + "\n"


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    rng = random.Random(seed)
    exe = os.path.join(tempfile.mkdtemp(), "day12")
    subprocess.run(["cc", "-O2", "-o", exe, os.path.join(ROOT, "12", "day12.c")], check=True)
    out = os.path.join(HERE, "inputs")
    os.makedirs(out, exist_ok=True)
    made = tries = 0
    while made < count and tries < 200:
        tries += 1
        text = schematic(rng)
        path = os.path.join(out, f"random_{made + 1}.txt")
        open(path, "w").write(text)
        r = subprocess.run([exe, path], capture_output=True, text=True)
        if r.returncode == 0 and "part 1:" in r.stdout and "no way" not in r.stdout:
            made += 1
            print(path, r.stdout.strip().splitlines()[-1])
    if made < count:
        sys.exit("could not make enough schematics")


if __name__ == "__main__":
    main()
