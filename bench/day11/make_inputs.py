#!/usr/bin/env python3
"""Random Day 11 programs for the bench (no puzzle text or input). AI-assisted (Claude), human review required.

    python3 bench/day11/make_inputs.py [count=8] [seed=11]

Each program has 120 to 200 lines of the puzzle's two instructions, with constants that shrink from about
2^47 at the top to a few hundred at the bottom, mixing shifts, flips, folds (acc = 2c - acc if acc > c) and
wraps (acc = acc - 2^k if acc > t). A program is kept if the item 2026 has between one and 2^60 starting
numbers and the backward interval list stays under 300,000 intervals (so the reference finishes quickly)."""
import random
import sys

sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))


def gen(rng):
    L = rng.randint(120, 200)
    lines = []
    top = rng.uniform(40, 47)
    for i in range(L):
        sc = int(2 ** (top * (1 - i / L) ** 1.3 + 5))
        k = rng.random()
        c = rng.randint(-sc, sc)
        if k < 0.25:
            lines.append(f"acc = acc + {rng.randint(-999, 999)}")
        elif k < 0.40:
            lines.append(f"acc = {c} - acc")
        elif k < 0.65:
            h = c // 2
            lines.append(f"acc = {2 * h + rng.choice((0, 1))} - acc if acc {'>' if rng.random() < 0.5 else '<'} {h}")
        elif k < 0.85:
            p = 1 << max(1, sc.bit_length() - rng.randint(1, 3))
            if rng.random() < 0.5:
                lines.append(f"acc = acc + {-p} if acc > {rng.randint(-sc, sc)}")
            else:
                lines.append(f"acc = acc + {p} if acc < {rng.randint(-sc, sc)}")
        else:
            lines.append(f"acc = acc + {rng.randint(-sc, sc)} if acc {'>' if rng.random() < 0.5 else '<'} {rng.randint(-sc, sc)}")
    return lines


def parse(lines):
    import re
    out = []
    for s in lines:
        x, sx, c, y = re.fullmatch(r"acc = (?:acc \+ (-?\d+)|(-?\d+) - acc)(?: if acc ([<>]) (-?\d+))?", s).groups()
        out.append((x is None, int(x if x is not None else sx), c, int(y) if y else 0))
    return out


def count(prog, limit=300000):
    S = [(2026, 2026)]
    for sub, x, c, y in reversed(prog):
        ys = [(x - b, x - a) if sub else (a - x, b - x) for a, b in S]
        if c == "<":
            ys = [(a, min(b, y - 1)) for a, b in ys]; ns = [(max(a, y), b) for a, b in S]
        elif c == ">":
            ys = [(max(a, y + 1), b) for a, b in ys]; ns = [(a, min(b, y)) for a, b in S]
        else:
            ns = []
        out = []
        for a, b in sorted(i for i in ys + ns if i[0] <= i[1]):
            if out and a <= out[-1][1] + 1:
                out[-1] = (out[-1][0], max(out[-1][1], b))
            else:
                out.append((a, b))
        S = out
        if len(S) > limit:
            return None
    return sum(b - a + 1 for a, b in S)


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 11)
    out = __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "inputs")
    k = 0
    while k < n:
        lines = gen(rng)
        c = count(parse(lines))
        if c is None or not (1 <= c < 2 ** 60):
            continue
        k += 1
        open(f"{out}/random_{k}.txt", "w").write("\n".join(lines) + "\n")
        print(f"random_{k}: {len(lines)} lines, {c} starts")


if __name__ == "__main__":
    main()
