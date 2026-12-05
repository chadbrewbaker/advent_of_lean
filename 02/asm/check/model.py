"""Day 2 reference models in plain Python (AI-assisted, human review required).

`answer` and `answer2` follow the puzzle statement step by step (as Day02.Spec does): no closed form.
They are the oracle for the differential tests of the assembly kernels."""
COLORS = "roygbv"


def answer(prog: str) -> int:
    """part 1: walk the waypoints, always to the next waypoint of the named color"""
    pos = 0
    for c in prog:
        step = (COLORS.index(c) - pos % 6) % 6 or 6
        pos += step
    return pos


def answer2(prog: str) -> int:
    """part 2: the elves' trick, simulated: always use the letter that moves the robot furthest"""
    rem = list(prog)
    pos = 0
    while rem:
        best = max(rem, key=lambda c: (COLORS.index(c) - pos % 6) % 6 or 6)
        pos += (COLORS.index(best) - pos % 6) % 6 or 6
        rem.remove(best)
    return pos
