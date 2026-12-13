#!/usr/bin/env python3
"""Random Day 3 tree maps for the bench (no puzzle text or input). AI-assisted (Claude), human review required.

    python3 bench/day03/make_inputs.py [seed=3]

Eight maps of '#' (tree) and '.', chosen to cover what the kernels distinguish: narrow and wide rows
(the 128-bit boundary), tall and flat shapes, sparse and dense, and the 192 x 192 limit of the fast
versions."""
import os
import random
import sys

SHAPES = [  # (rows, columns, tree density)
    (141, 141, 0.08), (192, 192, 0.05), (60, 190, 0.12), (190, 40, 0.10),
    (128, 128, 0.25), (129, 130, 0.03), (17, 23, 0.4), (100, 160, 0.06),
]


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'inputs')
    os.makedirs(out, exist_ok=True)
    for k, (h, w, p) in enumerate(SHAPES, 1):
        rows = [''.join('#' if rng.random() < p else '.' for _ in range(w)) for _ in range(h)]
        open(os.path.join(out, f'random_{k}.txt'), 'w').write('\n'.join(rows) + '\n')
        print(f'random_{k}: {h} x {w}, density {p}')


if __name__ == '__main__':
    main()
