#!/usr/bin/env python3
"""Day 11, part 2: find where to cut the kernel's work (Day11/Pieces.lean). AI-assisted (Claude), human review
required. The kernel checks every number this prints; nothing here is trusted.

    python3 11/check/cuts.py 11/input.txt [top_lines=40] [work_per_piece=12000]

Runs the bottom lines of the program backwards from [2026, 2026] on intervals, as Day11/Pre.lean does, then
cuts that list so that running each piece back through the top lines takes about work_per_piece interval-lines.
Prints the cuts, the count of IDs in each piece and their sum (the answer)."""
import re
import sys

LINE = re.compile(r"acc = (?:acc \+ (-?\d+)|(-?\d+) - acc)(?: if acc ([<>]) (-?\d+))?")


def parse(text):
    prog = []
    for s in text.split("\n"):
        if not s.strip():
            continue
        m = LINE.fullmatch(s.strip())
        if not m:
            sys.exit(f"cannot read: {s!r}")
        x, sx, c, y = m.groups()
        prog.append((x is None, int(x if x is not None else sx), c, int(y) if y else 0))
    return prog


def back(prog, S):
    """the accumulators that prog sends into S (sorted disjoint intervals), and the interval-lines used"""
    work = 0
    for sub, x, c, y in reversed(prog):
        ys = [(x - b, x - a) if sub else (a - x, b - x) for a, b in S]
        if c == "<":
            ys = [(a, min(b, y - 1)) for a, b in ys]
            ns = [(max(a, y), b) for a, b in S]
        elif c == ">":
            ys = [(max(a, y + 1), b) for a, b in ys]
            ns = [(a, min(b, y)) for a, b in S]
        else:
            ns = []
        out = []
        for a, b in sorted(i for i in ys + ns if i[0] <= i[1]):
            if out and a <= out[-1][1] + 1:
                out[-1] = (out[-1][0], max(out[-1][1], b))
            else:
                out.append((a, b))
        S = out
        work += len(S)
    return S, work


def main():
    prog = parse(open(sys.argv[1]).read())
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    lim = int(sys.argv[3]) if len(sys.argv) > 3 else 12000
    mid, _ = back(prog[k:], [(2026, 2026)])
    cuts, acc = [], 0
    for I in mid:
        w = back(prog[:k], [I])[1]
        if acc + w > lim and acc > 0:
            cuts.append(I[0])
            acc = 0
        acc += w
    bounds = [None] + cuts + [None]
    counts = []
    for lo, hi in zip(bounds, bounds[1:]):
        T = [(a if lo is None else max(a, lo), b if hi is None else min(b, hi - 1)) for a, b in mid]
        R, _ = back(prog[:k], [t for t in T if t[0] <= t[1]])
        counts.append(sum(b - a + 1 for a, b in R))
    print(f"top lines: {k}; intervals after the bottom lines: {len(mid)}; pieces: {len(counts)}")
    print("cuts:", cuts)
    print("counts:", counts)
    print("total:", sum(counts))


if __name__ == "__main__":
    main()
