# AI-assisted (Claude), human review required.
"""Write 07/Day07/Input.lean from 07/input.txt: the instructions as `Instrs`, and a certificate (places
found by applying the lines forwards to a fixed point, in the order found; see 07/Day07/Cert.lean).

    python3 07/check/gen_input.py 07/input.txt > 07/Day07/Input.lean
"""
import sys


def name(s):
    v = 0
    for ch in s:
        assert 'A' <= ch <= 'Z', s
        v = v * 27 + ord(ch) - 64
    return v


def parse(path):
    ins = []
    for line in open(path):
        w = line.split()
        if not w:
            continue
        if w[2] == 'at':
            x, y = map(int, w[3].split(','))
            ins.append((w[0], ('pt', x, y)))
        elif w[2] == 'between':
            ins.append((w[0], ('mid', w[3], w[5])))
        else:
            dx, dy = map(int, w[2].split(','))
            ins.append((w[0], ('rel', w[4], dx, dy)))
    return ins


def place(r, C):
    if r[0] == 'pt':
        return (r[1], r[2])
    if r[0] == 'rel':
        return None if r[1] not in C else (C[r[1]][0] + r[2], C[r[1]][1] + r[3])
    if r[1] not in C or r[2] not in C:
        return None
    sx, sy = C[r[1]][0] + C[r[2]][0], C[r[1]][1] + C[r[2]][1]
    if sx % 2 or sy % 2:
        sys.exit(f'halfway point off the grid: {r}')
    return (sx // 2, sy // 2)


def certificate(ins):
    C, order, changed = {}, [], True
    while changed:
        changed = False
        for n, r in ins:
            if n not in C:
                p = place(r, C)
                if p is not None:
                    C[n] = p; order.append(n); changed = True
    for n, r in ins:
        p = place(r, C)
        if p is not None and C[n] != p:
            sys.exit(f'{n} placed at {C[n]} and at {p}')
    return C, order


def i(v):
    return f'({v})' if v < 0 else str(v)


def rule(r):
    if r[0] == 'pt':
        return f'.pt {i(r[1])} {i(r[2])}'
    if r[0] == 'rel':
        return f'.rel {name(r[1])} {i(r[2])} {i(r[3])}'
    return f'.mid {name(r[1])} {name(r[2])}'


def main():
    ins = parse(sys.argv[1])
    C, order = certificate(ins)
    out = ['/-', 'Advent of Code 2026, Day 7: the puzzle input, written by 07/check/gen_input.py. Do not edit.',
           'AI-assisted (Claude), human review required.', '-/', 'import Day07.Cert', '', 'namespace Day07', '',
           f'/-- The {len(ins)} lines of 07/input.txt. -/', 'def input : Instrs := [']
    out += [f'  ({name(n)}, {rule(r)}){"," if k + 1 < len(ins) else ""}' for k, (n, r) in enumerate(ins)]
    out += [']', '', f'/-- {len(order)} places, each following from the ones before it. -/', 'def inputCert : Cert := [']
    out += [f'  ({name(n)}, ({i(C[n][0])}, {i(C[n][1])})){"," if k + 1 < len(order) else ""}' for k, n in enumerate(order)]
    out += [']', '', 'end Day07', '']
    sys.stdout.write('\n'.join(out))
    print(f'{len(ins)} lines, {len(order)} places, SHOVEL at {C.get("SHOVEL")}', file=sys.stderr)


if __name__ == '__main__':
    main()
