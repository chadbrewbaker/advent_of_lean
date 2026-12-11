# AI-assisted (Claude), human review required.
"""bench/timeline.py: bench/timeline.sh's table -> an SVG timeline, one panel per solution.

Each panel has two bars. The thin one is the whole run, from the spawn to the end of the wait: start (exec,
dynamic loader), main, exit. The wide one zooms into main: open, read, init, part 1, part 2, write. IO steps
are blue and pure code orange. Lines go up from the IO steps and down from the pure ones to a plain-English
note on what each does. The notes for init and the parts come from the solution's `// bench-step-init:`,
`// bench-step-part1:` and `// bench-step-part2:` lines (a frozen solution's, from the file it was frozen
from). Under each part a dark bar shows the same part warm (the benchmark's best batch), so the rest of the
part's bar is what one cold run adds: page faults on first touch of memory, cold caches, an untrained
branch predictor. With --lines (bench/timeline.sh's timeline_lines.tsv), each pure note ends with the
assembly that block ran: its main functions (5% of its instructions or more, at most four), each with its
file, the span of lines that ran (first-last) and its share; hover one for every range of lines that ran.

    python3 bench/timeline.py timeline.tsv timeline.svg [--lines timeline_lines.tsv] --title "..."
                                                                        (run from the repository root)
"""
import csv, html, os, re, sys

src, dst = sys.argv[1], sys.argv[2]
title = sys.argv[sys.argv.index('--title') + 1] if '--title' in sys.argv else 'Timeline'
rows = {}
for r in csv.DictReader(open(src), delimiter='\t'):
    rows.setdefault((r['day'], r['solution']), []).append(r)
keys = sorted(rows, key=lambda k: (int(k[0]), k[1]))
asm = {}
if '--lines' in sys.argv and os.path.exists(sys.argv[sys.argv.index('--lines') + 1]):
    for r in csv.DictReader(open(sys.argv[sys.argv.index('--lines') + 1]), delimiter='\t'):
        asm.setdefault((r['day'], r['solution'], r['step']), []).append(r)


def asm_lines(day, sol, step):
    """[(text, hover)]: the block's main functions, each with its file and the span of lines it ran"""
    rs = sorted(asm.get((day, sol, step), []), key=lambda r: -float(r['share']))
    if not rs:
        return []
    out = []
    shown = [r for r in rs if float(r['share']) >= 0.05][:4] or rs[:1]
    for r in shown:
        f = os.path.basename(r['file'])
        span = r['first'] if r['first'] == r['last'] else f"{r['first']}–{r['last']}"
        fn = r['function'][1:] if 'Darwin' in f and r['function'].startswith('_') else r['function']   # Mach-O's _
        txt = f"{f}:{span}  {fn}  {100 * float(r['share']):.0f}%"
        hover = f"{r['function']} ({r['file']}): {float(r['instructions_per_call']):,.0f} instructions per call; lines run: {r['ranges']}"
        out.append((txt, hover))
    rest = len(rs) - len(shown)
    if rest > 0:
        share = sum(float(r['share']) for r in rs[len(shown):])
        out.append((f"+ {rest} more function{'s' if rest > 1 else ''}, {100 * share:.0f}%" if share >= 0.005 else
                    f"+ {rest} more function{'s' if rest > 1 else ''}, under 1%",
                    '; '.join(f"{r['function']} {os.path.basename(r['file'])}:{r['ranges']}" for r in rs[len(shown):])))
    return out

IO, PURE = ('open', 'read', 'write'), ('init', 'part 1', 'part 2')
MAIN = ('open', 'read', 'init', 'part 1', 'part 2', 'write')
COL = {'start (exec, loader)': '#3f6fa8', 'main': '#c9c9c9', 'exit': '#9dbbe0', 'open': '#79a3d1',
       'read': '#4f86c6', 'write': '#9dbbe0', 'init': '#f2c27a', 'part 1': '#e8893a', 'part 2': '#c4561f'}
INK, INK2, RULE = '#1f1f1f', '#5c5c5c', '#9a9a9a'


def t(ns):
    return f'{ns:.0f} ns' if ns < 1000 else f'{ns / 1000:,.1f} µs' if ns < 1e6 else f'{ns / 1e6:,.2f} ms'


def directive(path, name):
    try:
        s = open(path).read()
    except OSError:
        return None
    m = re.search(r'^ *// *' + name + r': *(.*)$', s, re.M)
    return m.group(1).strip() if m else None


def notes(day, sol):
    path = f'bench/day{day}/solutions/{sol}.c'
    frozen = directive(path, 'bench-frozen')
    if frozen:
        path = os.path.join(os.path.dirname(path), frozen)
    return {s: directive(path, 'bench-step-' + s.replace(' ', '')) for s in PURE}


def input_size(day):
    try:
        for line in open(f'bench/day{day}/answers.tsv'):
            if line.strip() and not line.startswith('#'):
                n = os.path.getsize(line.split('\t')[0])
                return f'{n / 1024:,.1f} KB' if n >= 1024 else f'{n}-byte'
    except OSError:
        pass
    return 'whole'


def wrap(s, width):
    out, cur = [], ''
    for w in s.split():
        if cur and len(cur) + 1 + len(w) > width:
            out.append(cur)
            cur = w
        else:
            cur = f'{cur} {w}' if cur else w
    if cur:
        out.append(cur)
    return out


W = 1240
X0, X1 = 40, 1200                       # the bars' left and right edges
BW = X1 - X0
CH = 5.4                                # approximate width of a 10.5 px character
LH = 13                                 # line height of the notes


def place(items, lo, hi, gap=30):
    """items: (centre, width), left to right; returns left edges pushed apart and kept inside [lo, hi]."""
    xs = []
    for i, (c, w) in enumerate(items):
        x = max(c - w / 2, lo)
        if xs:
            x = max(x, xs[-1] + items[i - 1][1] + gap)
        xs.append(x)
    for i in range(len(xs) - 1, -1, -1):
        right = hi if i == len(xs) - 1 else xs[i + 1] - gap
        xs[i] = max(lo, min(xs[i], right - items[i][1]))
    return xs


def anchor(cx, lx, ty, head, from_above):
    """where a leader from x = cx meets a note whose heading starts at (lx, ty): above or below the heading
    when cx is over it, else level with it, at its nearer end."""
    hw = len(head) * CH * 1.05
    if lx <= cx <= lx + hw:
        return cx, (ty - 12 if from_above else ty + 4 + LH * 0)
    return (lx + hw + 4 if cx > lx + hw else lx - 4), ty - 4


MONO = 'Menlo, Consolas, monospace'
CM = 6.0                                # approximate width of a 10 px monospace character


def note(o, lx, ty, head, lines, code=()):
    o.append(f'<text x="{lx:.1f}" y="{ty:.1f}" font-size="10.5" font-weight="bold" fill="{INK}">{html.escape(head)}</text>')
    for i, l in enumerate(lines):
        o.append(f'<text x="{lx:.1f}" y="{ty + LH * (i + 1):.1f}" font-size="10.5" fill="{INK2}">{html.escape(l)}</text>')
    y = ty + LH * len(lines) + 4
    if code:
        y += 13
        o.append(f'<text x="{lx:.1f}" y="{y:.1f}" font-size="9.5" font-weight="bold" fill="#6b3b12">assembly run (file:first–last line, function, share)</text>')
    for txt, hover in code:
        y += 13
        o.append(f'<text x="{lx:.1f}" y="{y:.1f}" font-size="10" font-family="{MONO}" fill="#6b3b12"><title>{html.escape(hover)}</title>{html.escape(txt)}</text>')


o = []
y = 72
for day, sol in keys:
    d = {r['step']: (float(r['median_ns']), float(r['page_faults'])) for r in rows[(day, sol)]}
    ns = lambda s: d.get(s, (0, 0))[0]
    pf = lambda s: d.get(s, (0, 0))[1]
    nt = notes(day, sol)
    start, exit_, main = ns('start (exec, loader)'), ns('exit'), sum(ns(s) for s in MAIN)
    whole = start + main + exit_
    pure = sum(ns(s) for s in PURE)
    says = {
        'open': 'Looks the input file up by name and gets a handle to it.',
        'read': f'Copies the {input_size(day)} input from the file cache into memory.',
        'write': 'Prints the two answers.',
        'init': nt['init'] or 'Nothing to set up.',
        'part 1': nt['part 1'] or 'Solves part 1.',
        'part 2': nt['part 2'] or 'Solves part 2.',
    }

    # heading
    o.append(f'<text x="{X0}" y="{y}" font-size="14" font-weight="bold" fill="{INK}">Day {int(day)}'
             f'<tspan font-weight="normal" fill="{INK2}" font-size="11" dx="10">{html.escape(sol)} · whole run {t(whole)} · '
             f'pure code {100 * pure / whole:.1f}% of it</tspan></text>')
    y += 22

    # the whole run: start | main | exit, with its notes on the line above
    o.append(f'<text x="{X0}" y="{y}" font-size="10.5" fill="{INK2}"><tspan font-weight="bold" fill="{INK}">start {t(start)}:</tspan>'
             f' the system creates the process, maps the program and the C library, and runs the loader up to main</text>')
    o.append(f'<text x="{X1}" y="{y}" font-size="10.5" fill="{INK2}" text-anchor="end"><tspan font-weight="bold" fill="{INK}">exit {t(exit_)}:</tspan>'
             f' tears the process down until its parent sees it end</text>')
    y += 6
    x = X0
    segs = {}
    for s, v in (('start (exec, loader)', start), ('main', main), ('exit', exit_)):
        w = v / whole * BW
        segs[s] = (x, w)
        tip = f'{s}: {t(v)} median' + (f', {pf(s):.0f} page faults' if pf(s) else '')
        o.append(f'<rect x="{x:.2f}" y="{y}" width="{max(w, 0.5):.2f}" height="10" fill="{COL[s]}" stroke="#fff" stroke-width="1"><title>{html.escape(tip)}</title></rect>')
        x += w
    mx, mw = segs['main']
    ythin = y + 10
    o.append(f'<text x="{mx + mw / 2:.1f}" y="{ythin + 12}" font-size="9.5" fill="{INK2}" text-anchor="middle">main {t(main)}</text>')

    # main's segments
    seg, x = {}, X0
    for s in MAIN:
        w = ns(s) / main * BW
        seg[s] = (x, w)
        x += w

    # the notes above main's bar: the IO steps
    above = []
    for s in IO:
        head = f'{s} {t(ns(s))}' + (f', {pf(s):.0f} page faults' if pf(s) else '')
        lines = wrap(says[s], 44)
        above.append((s, head, lines, max(len(head), *(len(l) for l in lines)) * CH))
    nla = max(len(a[2]) for a in above)
    ytop = ythin + 26                                   # the first note line's baseline
    yrule = ytop + nla * LH + 5                         # under the notes
    ybar = yrule + 24
    o.append(f'<path d="M{mx:.2f},{ythin} L{X0},{ybar} L{X1},{ybar} L{mx + mw:.2f},{ythin} Z" fill="#000" fill-opacity="0.04"/>')
    xs = place([(seg[s][0] + seg[s][1] / 2, wd) for s, _, _, wd in above], X0, X1)
    for (s, head, lines, wd), lx in zip(above, xs):
        cx = seg[s][0] + seg[s][1] / 2
        ty = ytop + LH * (nla - len(lines))
        note(o, lx, ty, head, lines)
        if lx <= cx <= lx + wd:
            ax, ay = cx, yrule
        else:
            ax, ay = anchor(cx, lx, ty, head, False)
        o.append(f'<line x1="{cx:.1f}" y1="{ybar}" x2="{ax:.1f}" y2="{ay:.1f}" stroke="{RULE}" stroke-width="1"/><circle cx="{cx:.1f}" cy="{ybar}" r="2" fill="{RULE}"/>')

    # main's bar, and each part's warm time under it
    for s in MAIN:
        x, w = seg[s]
        tip = f'{s}: {t(ns(s))} median' + (f', {pf(s):.0f} page faults' if pf(s) else '')
        o.append(f'<rect x="{x:.2f}" y="{ybar}" width="{max(w, 0.5):.2f}" height="24" fill="{COL[s]}" stroke="#fff" stroke-width="1"><title>{html.escape(tip)}</title></rect>')
        lab = s
        if s in PURE:                      # the block's assembly, as many functions as fit: name first-last
            for r in sorted(asm.get((day, sol, s), []), key=lambda r: -float(r['share'])):
                if float(r['share']) < 0.05:
                    break
                fn = r['function'][1:] if 'Darwin' in r['file'] and r['function'].startswith('_') else r['function']
                more = f"{lab}  ·  {fn} {r['first']}–{r['last']}" if lab == s else f"{lab}, {fn} {r['first']}–{r['last']}"
                if len(more) * CH + 12 > w:
                    break
                lab = more
        if w > CH * (len(lab) + 2):
            o.append(f'<text x="{x + w / 2:.1f}" y="{ybar + 16}" font-size="10.5" fill="#fff" text-anchor="middle">{html.escape(lab)}</text>')
    yw = ybar + 27
    for s in ('part 1', 'part 2'):
        x, w = seg[s]
        warm = ns('warm ' + s)
        o.append(f'<rect x="{x:.2f}" y="{yw}" width="{max(min(warm, ns(s)) / main * BW, 0.5):.2f}" height="5" fill="#6b2a0c"><title>{s} warm: {t(warm)}</title></rect>')

    # the notes below: the pure steps
    below = []
    for s in PURE:
        if s == 'init':
            head = f'init {t(ns(s))}'
        else:
            head = f'{s}: {t(ns(s))} cold, {t(ns("warm " + s))} warm' + (f', {pf(s):.0f} page faults' if pf(s) else '')
        lines = wrap(says[s], 36 if s == 'init' else 56)
        code = asm_lines(day, sol, s)
        below.append((s, head, lines, max(max(len(head), *(len(l) for l in lines)) * CH, max([len(c[0]) * CM for c in code], default=0)), code))
    nlb = max(len(b[2]) for b in below)
    ncode = max(len(b[4]) for b in below)
    ynote = yw + 40
    xs = place([(seg[s][0] + seg[s][1] / 2, wd) for s, _, _, wd, _ in below], X0, X1)
    for (s, head, lines, wd, code), lx in zip(below, xs):
        cx = seg[s][0] + seg[s][1] / 2
        ax, ay = anchor(cx, lx, ynote, head, True)
        top = ybar + 24 if s == 'init' else yw + 5
        o.append(f'<line x1="{cx:.1f}" y1="{top}" x2="{ax:.1f}" y2="{ay:.1f}" stroke="{RULE}" stroke-width="1"/><circle cx="{cx:.1f}" cy="{top}" r="2" fill="{RULE}"/>')
        note(o, lx, ynote, head, lines, code)
    y = ynote + nlb * LH + ((ncode + 1) * 13 + 4 if ncode else 0) + 22
    o.append(f'<line x1="{X0}" y1="{y}" x2="{X1}" y2="{y}" stroke="#e4e4e4"/>')
    y += 34

# legend
y -= 14
lx = X0
for s, lab in (('start (exec, loader)', 'start'), ('open', 'open'), ('read', 'read'), ('write', 'write, exit'),
               ('init', 'init'), ('part 1', 'part 1'), ('part 2', 'part 2')):
    o.append(f'<rect x="{lx}" y="{y - 10}" width="12" height="12" fill="{COL[s]}"/><text x="{lx + 16}" y="{y}" font-size="10.5" fill="{INK}">{lab}</text>')
    lx += 34 + CH * len(lab)
o.append(f'<rect x="{lx}" y="{y - 6}" width="20" height="5" fill="#6b2a0c"/><text x="{lx + 24}" y="{y}" font-size="10.5" fill="{INK}">the part warm (benchmark)</text>')
y += 20
o.append(f'<text x="{X0}" y="{y}" font-size="10" fill="{INK2}">Medians of fresh-process runs. Blue: IO and the operating system; orange: pure code. '
         f'The thin bar is the whole run; the wide bar zooms into main. Brown: the assembly lines a block ran (file:first-last line, function, share). Hover for details.</text>')
H = y + 20
head = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" font-family="Helvetica, Arial, sans-serif">',
        f'<rect width="{W}" height="{H}" fill="#fff"/>',
        f'<text x="{X0}" y="34" font-size="17" font-weight="bold" fill="{INK}">{html.escape(title)}</text>']
open(dst, 'w').write('\n'.join(head + o + ['</svg>']) + '\n')
print(f'timeline: {dst}')
