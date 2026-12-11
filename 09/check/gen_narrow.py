"""Write 09/perf/day09_narrow.h: day09_rows.h included again at NW = 2 and NW = 1, with every top-level name
(functions, statics, typedefs) suffixed _n2 / _n1 so the copies live beside the NW = 4 one in day09_fast.c.
A name this misses shows up as a redefinition error when day09_fast.c is compiled.
    python3 -I 09/check/gen_narrow.py
AI-assisted (Claude), human review required."""
import os
import re

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'perf')


def names(text):
    t = re.sub(r'/\*.*?\*/', '', text, flags=re.S)
    t = re.sub(r'//[^\n]*', '', t)
    t = '\n'.join(l for l in t.split('\n') if not l.strip().startswith('#'))
    depth, buf, stmts = 0, '', []
    for ch in t:                                  # top-level statements, bodies dropped
        if depth == 0 and ch != '}':
            buf += ch
        if ch == '{':
            if depth == 0:
                stmts.append(buf); buf = ''
            depth += 1
        elif ch == '}':
            depth -= 1
        elif ch == ';' and depth == 0:
            stmts.append(buf); buf = ''
    out = []
    for s in stmts:
        s = ' '.join(s.split()).strip()
        if not s or s == ';' or (s.endswith('{') and s.startswith('typedef')):
            continue
        if s.endswith('{') and '(' not in s:
            s = s[:-1]
        if s.startswith('typedef'):
            s = s.split('__attribute__')[0] if '__attribute__' in s else s
            out.append(re.search(r'(\w+)\s*;?\s*$', s.rstrip(';').strip()).group(1)); continue
        m = re.match(r'^(\w+)\s*;$', s)            # the name after typedef struct { ... }
        if m:
            out.append(m.group(1)); continue
        if not s.startswith('static'):
            raise SystemExit(f'unexpected top-level statement: {s[:60]}')
        head = s.split('=')[0]
        if '(' in head:
            out.append(re.search(r'(\w+)\s*\(', head).group(1)); continue
        d = re.sub(r'\[[^\]]*\]', '', s.rstrip(';{= ').strip())
        d = re.sub(r'=.*?(,|$)', r'\1', d)
        parts = d.split(',')
        out.append(parts[0].split()[-1].lstrip('*'))
        out += [p.split()[-1].lstrip('*') for p in parts[1:]]
    seen = []
    for n in out:
        if n not in seen:
            seen.append(n)
    return seen


def header(ns):
    ren = '\n'.join(f'#define {n} D9W({n})' for n in ns)
    und = '\n'.join(f'#undef {n}' for n in ns)
    copy = lambda nw: (f'#undef NW\n#define NW {nw}\n#define D9SUF _n{nw}\n{ren}\n#include "day09_rows.h"\n'
                       f'{und}\n#undef D9SUF\n')
    return ('/* Day 9: v3 to v7 again at rows of two 64-bit words and of one, every name suffixed _n2 / _n1, for '
            'v9.\n   Generated from day09_rows.h\'s top-level names by check/gen_narrow.py; regenerate when a name '
            'is added there.\n   AI-assisted (Claude), human review required. */\n'
            '#pragma GCC diagnostic push\n'
            '#pragma GCC diagnostic ignored "-Wunused-function"   /* v3 to v6 are not used at these widths */\n'
            '#define D9CAT_(a, b) a##b\n#define D9CAT(a, b) D9CAT_(a, b)\n#define D9W(x) D9CAT(x, D9SUF)\n'
            f'{copy(2)}\n{copy(1)}\n#undef NW\n#define NW 4\n#pragma GCC diagnostic pop\n')


if __name__ == '__main__':
    ns = names(open(os.path.join(HERE, 'day09_rows.h')).read())
    open(os.path.join(HERE, 'day09_narrow.h'), 'w').write(header(ns))
    print(f'{len(ns)} names')
