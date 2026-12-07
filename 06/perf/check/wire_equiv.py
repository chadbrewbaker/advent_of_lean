#!/usr/bin/env python3
# AI-assisted (Claude), human review required.
"""Day 6: the M2 asm wire loop (WIRE 4 in 06/perf/day06_fast.c) does what the C wire step does, for every
state and every token, proved with z3.

    python3 06/perf/check/wire_equiv.py

It reads the asm text of the loop body (the WASM macro) out of day06_fast.c, runs it symbolically with a small
AArch64 interpreter (only the instructions used: ldrh/ldrb post-index, ldr/str with a scaled register, lsl,
lsl by register, extr, cmp, csel, ands, and, orr), and compares one step, and two steps (a whole trip), with the
C step of the x86 / generic path:

    item = before != '\\n', isnew = after == '-'
    W[owner] = ow; wv = W[val]
    ow = isnew ? wv : ow; owner = isnew ? val : owner
    ow = item ? ow << 16 | val : ow
    W[val] = item ? wv << 16 | owner : wv
    before = after

The asm keeps m = MSK[before] (0 after a newline, all ones otherwise) in place of `before`, and the C step's
order of the two choices differs from the asm's when a token is both listed and followed by '-'; a manual
never has that (a '-' only follows the first token of a line), so the check assumes it: after == '-' implies
before == '\\n'. Memory is an array of 64-bit words indexed by light id; ids are below 2^16.
Needs the z3 Python module (pip package z3-solver). Exit 0 when both proofs go through.
"""
import os, re, sys
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, '..', 'day06_fast.c')


def wasm_lines():
    s = open(SRC).read()
    m = re.search(r'#define WASM \\\n(.*?)\n\s*__asm__ volatile', s, re.S)
    assert m, 'WASM macro not found'
    out = []
    for ln in m.group(1).splitlines():
        q = re.search(r'"(.*)\\n\\t"', ln)
        if q:
            out.append(q.group(1).strip())
    return out


def run(lines, st, mem, inputs, MSK):
    """st: register name -> 64-bit z3 value. inputs: queue of (val16, after8) for the post-index loads."""
    r = dict(st)
    flags = {}
    pv_i = [0]; pa_i = [0]

    def reg(t):
        t = t.strip()
        name = re.sub(r'^%w?\[(\w+)\]$', r'\1', t)
        return name

    def get(t):
        return r[reg(t)]

    def setw(t, v):
        r[reg(t)] = v

    for ln in lines:
        op, rest = ln.split(None, 1)
        a, depth, cur = [], 0, ''
        for ch in rest:                       # split on commas outside [ ] (operands nest %[name] inside [ ])
            depth += (ch == '[') - (ch == ']')
            if ch == ',' and depth == 0:
                a.append(cur.strip()); cur = ''
            else:
                cur += ch
        a.append(cur.strip())
        if op == 'ldrh':
            setw(a[0], z3.ZeroExt(48, inputs[pv_i[0]][0])); pv_i[0] += 1
        elif op == 'ldrb':
            setw(a[0], z3.ZeroExt(56, inputs[pa_i[0]][1])); pa_i[0] += 1
        elif op in ('ldr', 'str'):
            m = re.match(r'\[%\[(\w+)\], %\[(\w+)\], lsl #3\]', a[1])
            base, idx = m.group(1), m.group(2)
            if op == 'str':
                assert base == 'W'
                mem = z3.Store(mem, r[idx], get(a[0]))
            elif base == 'W':
                setw(a[0], z3.Select(mem, r[idx]))
            else:
                assert base == 'MSK'
                setw(a[0], MSK(r[idx]))
        elif op == 'lsl':
            if a[2].startswith('#'):
                setw(a[0], get(a[1]) << int(a[2][1:]))
            else:
                setw(a[0], get(a[1]) << (get(a[2]) & 63))
        elif op == 'extr':
            assert a[3] == '#48'
            setw(a[0], z3.Extract(63, 0, z3.Concat(get(a[1]), get(a[2])) >> 48))
        elif op == 'cmp':
            x = z3.Extract(31, 0, get(a[0])) if a[0].startswith('%w') else get(a[0])
            imm = int(a[1][1:], 0)
            flags = {'eq': x == imm, 'ne': x != imm}
        elif op == 'ands':
            v = get(a[1]) & int(a[2][1:], 0)
            setw(a[0], v)
            flags = {'eq': v == 0, 'ne': v != 0}
        elif op == 'csel':
            setw(a[0], z3.If(flags[a[3]], get(a[1]), get(a[2])))
        elif op == 'and':
            setw(a[0], get(a[1]) & get(a[2]))
        elif op == 'orr':
            setw(a[0], get(a[1]) | get(a[2]))
        else:
            raise ValueError(ln)
    return r, mem


def c_step(ow, owner, before, mem, val, after):
    item = before != 10
    isnew = after == ord('-')
    v64 = z3.ZeroExt(48, val)
    mem = z3.Store(mem, owner, ow)
    wv = z3.Select(mem, v64)
    ow = z3.If(isnew, wv, ow)
    owner = z3.If(isnew, v64, owner)
    ow = z3.If(item, (ow << 16) | v64, ow)
    mem = z3.Store(mem, v64, z3.If(item, (wv << 16) | owner, wv))
    return ow, owner, after, mem


def prove(steps, lines):
    ow, owner = z3.BitVec('ow', 64), z3.BitVec('owner', 64)
    before = z3.BitVec('before', 8)
    mem = z3.Array('W', z3.BitVecSort(64), z3.BitVecSort(64))
    ins = [(z3.BitVec(f'val{i}', 16), z3.BitVec(f'after{i}', 8)) for i in range(steps)]
    MSK = lambda idx: z3.If(z3.Extract(7, 0, idx) == 10, z3.BitVecVal(0, 64), z3.BitVecVal(-1, 64))
    m0 = z3.If(before == 10, z3.BitVecVal(0, 64), z3.BitVecVal(-1, 64))
    st = {'ow': ow, 'own': owner, 'm': m0}
    r, amem = run(lines * steps, st, mem, ins, MSK)
    co, cown, cb, cmem = ow, owner, before, mem
    pre = [z3.ULT(owner, 1 << 16)]
    for val, after in ins:
        pre.append(z3.Implies(after == ord('-'), cb == 10))
        co, cown, cb, cmem = c_step(co, cown, cb, cmem, val, after)
    goal = z3.And(r['ow'] == co, r['own'] == cown,
                  r['m'] == z3.If(cb == 10, z3.BitVecVal(0, 64), z3.BitVecVal(-1, 64)), amem == cmem)
    s = z3.Solver()
    s.add(*pre, z3.Not(goal))
    res = s.check()
    if res == z3.sat:
        print('  counterexample:', s.model())
    return res == z3.unsat


def main():
    lines = wasm_lines()
    print(f'asm step: {len(lines)} instructions from WASM in {os.path.relpath(SRC)}')
    ok = True
    for steps in (1, 2):
        good = prove(steps, lines)
        print(f'{steps} step{"s" if steps > 1 else ""}: ' + ('asm = C for every state and token (z3: unsat)' if good else 'DIFFERS'))
        ok &= good
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
