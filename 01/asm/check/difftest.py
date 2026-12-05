#!/usr/bin/env python3
"""Run the Day 1 executable on random inputs and compare its output with a Python model of the puzzle.
AI-assisted (Claude), human review required.   python3 check/difftest.py [build/day01] [count]"""
import collections, os, random, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
EXE = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "build", "day01")
COUNT = int(sys.argv[2]) if len(sys.argv) > 2 else 600


def ids_of(data: bytes):
    """digits accumulate; any other byte ends a number (Day01.fastHist)"""
    out, cur, have = [], 0, False
    for b in data:
        if 48 <= b <= 57:
            cur, have = cur * 10 + b - 48, True
        elif have:
            out.append(cur); cur, have = 0, False
    if have:
        out.append(cur)
    return out


def model(data: bytes):
    ids = ids_of(data)
    if any(i >= 1000 for i in ids):
        return 2, ""
    c = collections.Counter(ids)
    top = sorted(c.items(), key=lambda kv: -kv[1])
    bot = sorted(c.items(), key=lambda kv: kv[1])
    p1 = (top[0][0] * top[1][0] * top[2][0]) if len(top) >= 3 and (len(top) == 3 or top[2][1] > top[3][1]) else None
    p2 = (bot[0][0] * bot[1][0] * bot[2][0]) if len(bot) >= 3 and (len(bot) == 3 or bot[2][1] < bot[3][1]) else None
    show = lambda p: "not determined (a tie at third place)" if p is None else str(p)
    return 0, f"part 1: {show(p1)}\npart 2: {show(p2)}\n"


def run(data: bytes):
    with tempfile.NamedTemporaryFile(delete=False) as f:
        f.write(data)
    r = subprocess.run([EXE, f.name], capture_output=True)
    os.unlink(f.name)
    return r.returncode, r.stdout.decode()


rng = random.Random(1)
bad = 0
cases = [b"", b"\n", b"7\n", b"1\n2\n3\n", b"1 2 3 3", b"999\n999\n0\n5", b"1000\n", b"0001\n02\n3\n",
         open(os.path.join(HERE, "..", "..", "input.txt"), "rb").read()]
for t in range(COUNT):
    if t < len(cases):
        data = cases[t]
    else:
        n = rng.choice([3, 4, 10, 50, 300, 1970, 5000])
        hot = [rng.randrange(1000) for _ in range(rng.choice([3, 4, 6, 20, 1000]))]
        ids = [rng.choice(hot) for _ in range(n)]
        sep = rng.choice(["\n", " ", ",", "\r\n", " x "])
        fmt = rng.choice(["%03d", "%d"])
        data = sep.join(fmt % i for i in ids).encode() + (b"\n" if rng.random() < 0.5 else b"")
    got, want = run(data), model(data)
    if got != want:
        bad += 1
        if bad <= 5:
            print("MISMATCH", data[:60], "got", got, "want", want)
r = subprocess.run([EXE, "/nonexistent/input"], capture_output=True)
if r.returncode != 1:
    bad += 1; print("MISMATCH missing file: exit", r.returncode)
print(f"{COUNT} inputs + a missing file: {bad} mismatches")
sys.exit(1 if bad else 0)
