# AI-assisted (Claude), human review required.
"""bench/asmcount.py: execution counts for every line of an assembly file, as gcov or gprof -l give them for C.

    python3 bench/asmcount.py instrument IN.s OUT.s ID MAP.json --isa x86_64|aarch64 --os Linux|Darwin
    python3 bench/asmcount.py runtime OUT.c MAP.json...           the C that dumps the counters at exit
    python3 bench/asmcount.py report COUNTS.txt CALLS MAP.json... [--top N] [--annotate DIR]
    python3 bench/asmcount.py flame COUNTS.txt CALLS OUT.folded MAP.json...   folded stacks for bench/flamegraph.py
    python3 bench/asmcount.py ranges COUNTS.txt CALLS OUT.tsv MAP.json... [--minus BASE.txt]
                                                                  the lines each function ran, as ranges

`instrument` splits the code into basic blocks (a block starts at a label and after a jump, branch or
return) and puts a counter increment at the start of each, in a form that changes no register and no flag:
  x86-64:  lea -128(%rsp),%rsp; pushfq; incq ctr(%rip); popfq; lea 128(%rsp),%rsp   (past the red zone)
  AArch64: sub sp, #144; stp x16, x17; adrp/add; ldr; add; str; ldp; add sp      (add, not adds: NZCV kept)
Every instruction line then counts as often as its block runs. .macro bodies get counters of their own (a
line in a macro counts every expansion). Data in a code section (a label followed by .long, .byte, ...)
is left alone. The counters are one array per file (.bss); `runtime` writes a C file whose destructor
writes them to $ASMCOUNT_OUT. `report` divides by the number of calls and prints the hottest lines, the
instructions executed per call by function, and (--annotate) every file as `count | line`.
"""
import json, os, re, sys

CODE_SECTIONS = re.compile(r'^\s*(\.text\b|\.section\s+(\.text[\w.]*|__TEXT\s*,\s*__text)\b)')
OTHER_SECTIONS = re.compile(r'^\s*(\.data\b|\.bss\b|\.rodata\b|\.cstring\b|\.const\b|\.literal\d*\b|\.section\b|\.zerofill\b)')
DATA_DIRECTIVE = re.compile(r'^\s*\.(byte|short|hword|word|long|int|quad|octa|2byte|4byte|8byte|value|string|ascii|asciz|zero|space|skip|fill|float|double|single)\b')
LABEL = re.compile(r'^\s*(?:SYM\((\w+)\)|([A-Za-z_.$][\w.$]*|\d+))\s*:(?!:)')   # SYM(name): in our .S files


def strip_comment(line, isa, osname, in_block):
    """(code, still_in_block_comment): the line without comments. A C preprocessor line is kept whole."""
    if not in_block and is_preprocessor(line):
        return line, False
    out, i = '', 0
    while i < len(line):
        if in_block:
            j = line.find('*/', i)
            if j < 0:
                return out, True
            i, in_block = j + 2, False
            continue
        if line.startswith('/*', i):
            in_block = True
            i += 2
            continue
        c = line[i]
        if c in '"\'':                           # strings: keep as they are
            j = i + 1
            while j < len(line) and line[j] != c:
                j += 2 if line[j] == '\\' else 1
            out += line[i:j + 1]
            i = j + 1
            continue
        if line.startswith('//', i) or (isa == 'x86_64' and c == '#') or (osname == 'Darwin' and c == ';'):
            return out, False
        out += c
        i += 1
    return out, in_block


def is_preprocessor(code):
    return re.match(r'^\s*#\s*(if|ifdef|ifndef|else|elif|endif|define|undef|include|error|line|pragma)\b', code) is not None


def mnemonic(code):
    t = code.strip().split()
    while t and t[0] in ('notrack', 'rep', 'repz', 'repnz', 'repe', 'repne', 'lock', 'bnd', 'data16', 'addr32'):
        t = t[1:]
    return t[0].lower() if t else ''


def ends_block(m, isa):
    if isa == 'x86_64':
        return m.startswith('j') or m in ('ret', 'retq', 'loop', 'loope', 'loopne', 'ud2', 'hlt')
    return (m in ('b', 'br', 'ret', 'cbz', 'cbnz', 'tbz', 'tbnz', 'brk', 'retaa', 'retab', 'braa', 'brab')
            or m.startswith('b.'))


def counter_code(isa, osname, sym, k, intel=False):
    off = 8 * k
    if isa == 'x86_64' and intel:
        return ['\tlea rsp, [rsp - 128]', '\tpushfq', f'\tinc qword ptr [rip + {sym}+{off}]', '\tpopfq', '\tlea rsp, [rsp + 128]']
    if isa == 'x86_64':
        return ['\tleaq -128(%rsp), %rsp', '\tpushfq', f'\tincq {sym}+{off}(%rip)', '\tpopfq', '\tleaq 128(%rsp), %rsp']
    if osname == 'Darwin':
        page, lo = f'{sym}@PAGE', f'{sym}@PAGEOFF'
    else:
        page, lo = sym, f':lo12:{sym}'
    code = ['\tsub sp, sp, #144', '\tstp x16, x17, [sp]', f'\tadrp x16, {page}', f'\tadd x16, x16, {lo}']
    if off >= 4096:
        code.append(f'\tadd x16, x16, #{off >> 12}, lsl #12')
        off &= 4095
    return code + [f'\tldr x17, [x16, #{off}]', '\tadd x17, x17, #1', f'\tstr x17, [x16, #{off}]',
                   '\tldp x16, x17, [sp]', '\tadd sp, sp, #144']


NOT_TARGETS = re.compile(r'^Lloh')   # Apple's linker-hint labels; every other label may be a branch target (even Ltmp: inline asm loops)


def instrument(src, dst, fid, mapfile, isa, osname):
    lines = open(src).read().split('\n')
    sym = ('_' if osname == 'Darwin' else '') + f'asmcount_{fid}'
    # pass 1: classify each line
    kinds, codes, in_block, in_code, in_macro = [], [], False, True, False
    sec_stack = []
    for line in lines:
        code, in_block = strip_comment(line, isa, osname, in_block)
        s = code.strip()
        kind = 'other'
        if is_preprocessor(code) or not s:
            kind = 'other'
        elif re.match(r'^\.macro\b', s):
            in_macro = True; kind = 'macro_start'
        elif re.match(r'^\.endm\b', s):
            in_macro = False; kind = 'macro_end'
        elif re.match(r'^\.(pushsection)\b', s):
            sec_stack.append(in_code); in_code = bool(CODE_SECTIONS.match('.section ' + s.split(None, 1)[1])); kind = 'other'
        elif re.match(r'^\.(popsection|previous)\b', s):
            in_code = sec_stack.pop() if sec_stack else True; kind = 'other'
        elif CODE_SECTIONS.match(code):
            in_code = True
        elif OTHER_SECTIONS.match(code):
            in_code = False
        else:
            body = s
            m = LABEL.match(body)
            lab = None
            if m:
                lab = m.group(1) or m.group(2)
                body = body[m.end():].strip()
            if body.startswith('.') or not body:
                kind = 'label' if lab else 'directive'
                if body and DATA_DIRECTIVE.match(body):
                    kind = 'data_label' if lab else 'data'
            else:
                kind = 'label_insn' if lab else 'insn'
            if not (in_code or in_macro):
                kind = 'other'
        kinds.append(kind)
        codes.append(code)
    # labels followed by data (before any instruction) are data
    for i, k in enumerate(kinds):
        if k == 'label':
            j = i + 1
            while j < len(kinds) and kinds[j] in ('other', 'directive', 'label'):
                j += 1
            if j < len(kinds) and kinds[j] in ('data', 'data_label'):
                kinds[i] = 'data_label'
    macros = {codes[i].strip().split()[1].rstrip(',') for i, k in enumerate(kinds)
              if k == 'macro_start' and len(codes[i].strip().split()) > 1}
    # pass 2: blocks and counters
    out, blocks = [], []          # blocks: list of source line numbers (1-based) of its instructions
    cur, need = None, True
    func = None
    funcs = {}                    # line -> function (nearest preceding global-ish label)
    entries, calls, pending = {}, {}, None   # function -> its first block; line -> called (or jumped-to) symbol
    mcalls = {}                   # line -> (block, 'macro NAME'): uses of a macro
    intel = False
    for i, line in enumerate(lines):
        k = kinds[i]
        st = codes[i].strip()
        if st.startswith('.intel_syntax'):
            intel = True
        elif st.startswith('.att_syntax'):
            intel = False
        if k == 'macro_start':
            func = 'macro ' + (st.split()[1].rstrip(',') if len(st.split()) > 1 else '?')
            pending = func
        if k in ('macro_start', 'macro_end'):
            out.append(line); need = True; cur = None; continue
        if osname == 'Darwin' and codes[i].strip().startswith('.loh'):
            out.append('');                # linker hints about instruction pairs: dropped (counters go between)
            continue
        if k in ('label', 'label_insn'):
            mm = LABEL.match(codes[i].strip())
            lab = mm.group(1) or mm.group(2)
            if not lab.startswith('.L') and not lab.startswith('L') and not lab.isdigit():
                func = lab
                pending = lab
            if not NOT_TARGETS.match(lab):
                need = True
        if k in ('insn', 'label_insn') and mnemonic(LABEL.sub('', codes[i].strip(), count=1)) in {m.lower() for m in macros}:
            # a macro use: not an instruction (its body is counted where it is defined); a call edge for flame
            if cur is not None:
                mcalls[i + 1] = (cur, 'macro ' + LABEL.sub('', codes[i].strip(), count=1).split()[0])
            out.append(line)
            continue
        if k in ('insn', 'label_insn'):
            if need:
                kidx = len(blocks)
                blocks.append([])
                cur = kidx
                if pending:
                    entries[pending] = kidx
                    pending = None
                if k == 'label_insn':      # split "label: insn" so the counter follows the label
                    m = LABEL.match(line)
                    out.append(line[:m.end()])
                    out.extend(counter_code(isa, osname, sym, kidx, intel))
                    out.append('\t' + line[m.end():].strip())
                else:
                    out.extend(counter_code(isa, osname, sym, kidx, intel))
                    out.append(line)
                need = False
            else:
                out.append(line)
            blocks[cur].append(i + 1)
            funcs[i + 1] = func or '?'
            body = codes[i].strip()
            m = LABEL.match(body)
            if m:
                body = body[m.end():]
            mn = mnemonic(body)
            if mn in ('call', 'callq', 'bl', 'jmp', 'b'):
                t = body.replace(',', ' ').split()
                while t and t[0].lower() != mn:
                    t = t[1:]
                tgt = t[1].split('@')[0] if len(t) > 1 else ''
                if re.match(r'^[A-Za-z_][\w.$]*$', tgt):
                    calls[i + 1] = tgt
            if ends_block(mn, isa):
                need = True
            continue
        out.append(line)
    n = max(1, len(blocks))
    if osname == 'Darwin':
        out += ['', f'.zerofill __DATA,__bss,{sym},{8 * n},3', f'.globl {sym}']
    else:
        out += ['', '\t.bss', '\t.p2align 3', f'\t.globl {sym}', f'{sym}:', f'\t.zero {8 * n}']
    open(dst, 'w').write('\n'.join(out) + '\n')
    json.dump({'id': fid, 'source': os.path.relpath(src), 'blocks': blocks,
               'funcs': {str(k): v for k, v in funcs.items()}, 'entries': entries,
               'calls': {str(k): v for k, v in calls.items()},
               'mcalls': {str(k): v for k, v in mcalls.items()}}, open(mapfile, 'w'))
    print(f'{src}: {len(blocks)} blocks, {sum(len(b) for b in blocks)} instruction lines')


def runtime(dst, maps):
    """C that writes every counter to $ASMCOUNT_OUT at exit"""
    files = [json.load(open(m)) for m in maps]
    decl = '\n'.join(f'extern unsigned long long asmcount_{M["id"]}[];' for M in files)
    tab = ', '.join(f'{{"{M["id"]}", asmcount_{M["id"]}, {len(M["blocks"])}}}' for M in files)
    open(dst, 'w').write(f'''/* generated by bench/asmcount.py: writes the block counters at exit. */
#include <stdio.h>
#include <stdlib.h>
{decl}
static const struct {{ const char *id; unsigned long long *c; int n; }} T[] = {{ {tab} }};
__attribute__((destructor)) static void asmcount_dump(void)
{{
    const char *path = getenv("ASMCOUNT_OUT");
    if (!path) return;
    FILE *f = fopen(path, "w");
    if (!f) return;
    for (unsigned t = 0; t < sizeof T / sizeof T[0]; t++)
        for (int k = 0; k < T[t].n; k++) fprintf(f, "%s %d %llu\\n", T[t].id, k, T[t].c[k]);
    fclose(f);
}}
''')


def report(counts_path, calls, maps, top, annotate):
    calls = float(calls)
    cnt = {}
    for line in open(counts_path):
        fid, k, c = line.split()
        cnt[(fid, int(k))] = int(c)
    total = 0.0
    hot, perfunc = [], {}
    for mp in maps:
        M = json.load(open(mp))
        src = M['source']
        text = open(src).read().split('\n')
        linecount = {}
        for k, bl in enumerate(M['blocks']):
            c = cnt.get((M['id'], k), 0) / calls
            for ln in bl:
                linecount[ln] = c
        for ln, c in linecount.items():
            total += c
            f = M['funcs'].get(str(ln), '?')
            perfunc[(src, f)] = perfunc.get((src, f), 0) + c
            if c > 0:
                hot.append((c, src, ln, text[ln - 1].strip()))
        if annotate:
            os.makedirs(annotate, exist_ok=True)
            out = os.path.join(annotate, os.path.basename(src) + '.counts')
            with open(out, 'w') as o:
                o.write(f'# {src}: executions per call ({calls:.0f} calls); "-" = not an instruction, 0 = never run\n')
                for ln, t in enumerate(text, 1):
                    c = linecount.get(ln)
                    o.write(f'{"-" if c is None else f"{c:,.1f}":>14} | {t}\n')
            print(f'annotated: {out}')
    print(f'\ninstructions executed per call: {total:,.0f}')
    print('\nby function (instructions per call):')
    for (src, f), c in sorted(perfunc.items(), key=lambda x: -x[1])[:15]:
        if c > 0:
            print(f'  {c:14,.0f}  {100 * c / total:5.1f}%  {f}  ({os.path.basename(src)})')
    print(f'\nhottest lines (executions per call):')
    for c, src, ln, t in sorted(hot, key=lambda x: -x[0])[:top]:
        print(f'  {c:12,.1f}  {os.path.basename(src)}:{ln}  {t[:80]}')


def flame(counts_path, calls, maps, out, min_share=0.01):
    """Folded stacks (FlameGraph format: "a;b;c count") weighted by instructions executed per call.
    Each function's own instructions are leaves by line (lines under min_share of the total merged); a
    function called from several sites is split between them by their call counts, as gprof does."""
    calls = float(calls)
    def norm(name):                # Mach-O's leading underscore: _d7_parse (a call) is d7_parse (SYM(d7_parse):)
        return name[1:] if name.startswith('_') and not name.startswith('__') else name
    cnt = {}
    for line in open(counts_path):
        fid, k, c = line.split()
        cnt[(fid, int(k))] = int(c)
    selfl = {}                     # function -> [(count, label)]
    edges = {}                     # caller -> {callee: count}
    entry = {}                     # function -> times entered
    texts = {}
    for mp in maps:
        M = json.load(open(mp))
        src = M['source']
        text = texts.setdefault(src, open(src).read().split('\n'))
        lc = {}
        for k, bl in enumerate(M['blocks']):
            c = cnt.get((M['id'], k), 0) / calls
            for ln in bl:
                lc[ln] = c
        for ln, c in lc.items():
            f = norm(M['funcs'].get(str(ln), '?'))
            if c > 0:
                selfl.setdefault(f, []).append((c, f'{os.path.basename(src)}:{ln} {text[ln - 1].strip()[:60]}'))
        for f, k in M['entries'].items():
            entry[norm(f)] = entry.get(norm(f), 0) + cnt.get((M['id'], k), 0) / calls
        for ln, g in M['calls'].items():
            f, g = norm(M['funcs'].get(ln, '?')), norm(g)
            c = lc.get(int(ln), 0)
            if c > 0:
                edges.setdefault(f, {})
                edges[f][g] = edges[f].get(g, 0) + c
        for ln, (b, g) in M.get('mcalls', {}).items():
            c = cnt.get((M['id'], b), 0) / calls
            f = None
            for l2 in M['blocks'][b]:
                f = norm(M['funcs'].get(str(l2), '?')); break
            if c > 0 and f:
                edges.setdefault(f, {})
                edges[f][g] = edges[f].get(g, 0) + c
    known = set(selfl) | set(entry)
    for f in list(edges):          # keep calls into functions we count (not libc), and tail jumps between them
        edges[f] = {g: c for g, c in edges[f].items() if g in known and g != f}
    total = sum(c for v in selfl.values() for c, _ in v)
    def nice(f):
        return f[1:] if f.startswith('_') and not f.startswith('__') else f
    lines = []
    def emit(f, stack, w, depth):
        if depth > 40 or w <= 0:
            return
        st = stack + [nice(f)]
        own = sorted(selfl.get(f, []), reverse=True)
        small = 0.0
        for c, lab in own:
            v = c * w
            if total and c / total < min_share:
                small += v
            else:
                lines.append((';'.join(st + [lab.replace(';', ',')]), v))
        if small:
            lines.append((';'.join(st + ['self (other lines)']), small))
        for g, c in edges.get(f, {}).items():
            e = entry.get(g, 0)
            if e > 0:
                emit(g, st, w * min(1.0, c / e), depth + 1)
    incoming = {}
    for f, es in edges.items():
        for g, c in es.items():
            incoming[g] = incoming.get(g, 0) + c
    roots = [f for f in known if entry.get(f, 0) - incoming.get(f, 0) > 1e-9 or (f not in entry and f in selfl)]
    for f in roots:
        e = entry.get(f, 0)
        w = (e - incoming.get(f, 0)) / e if e > 0 else 1.0
        emit(f, [], w, 0)
    with open(out, 'w') as o:
        for st, v in lines:
            if v >= 0.5:
                o.write(f'{st} {v:.0f}\n')
    print(f'folded stacks: {out} ({len(lines)} stacks, {total:,.0f} instructions per call)')



def ranges(counts_path, calls, out, maps, minus=None):
    """For each function that ran: its file, its instructions per call, and the lines that ran, as ranges
    (lines that are not instructions, such as labels and directives, don't break a range). --minus subtracts
    the counts of another run of the same binary (bench/timeline.sh: a part's counts minus init's)."""
    calls = max(float(calls), 1.0)
    cnt = {}
    for line in open(counts_path):
        fid, k, c = line.split()
        cnt[(fid, int(k))] = int(c)
    if minus:
        for line in open(minus):
            fid, k, c = line.split()
            cnt[(fid, int(k))] = cnt.get((fid, int(k)), 0) - int(c)
    rows = []
    for mp in maps:
        M = json.load(open(mp))
        src = M['source']
        lines = {}                                  # instruction line -> executions per call
        for k, bl in enumerate(M['blocks']):
            c = cnt.get((M['id'], k), 0) / calls
            for ln in bl:
                lines[ln] = c
        byf = {}
        for ln in sorted(lines):
            byf.setdefault(M['funcs'].get(str(ln), '?'), []).append(ln)
        for f, lns in byf.items():
            total = sum(lines[ln] for ln in lns)
            if total <= 0:
                continue
            rs = []                                 # runs of executed lines, skipping non-instruction lines
            for ln in lns:
                if lines[ln] > 0:
                    if rs and rs[-1][2]:
                        rs[-1][1] = ln
                    else:
                        rs.append([ln, ln, True])
                elif rs:
                    rs[-1][2] = False
            rows.append((total, src, f, rs))
    grand = sum(r[0] for r in rows) or 1
    with open(out, 'w') as o:
        o.write('file\tfunction\tinstructions_per_call\tshare\tfirst\tlast\tranges\n')
        for total, src, f, rs in sorted(rows, key=lambda r: -r[0]):
            txt = ','.join(f'{a}' if a == b else f'{a}-{b}' for a, b, _ in rs)
            o.write(f'{src}\t{f}\t{total:.1f}\t{total / grand:.4f}\t{rs[0][0]}\t{rs[-1][1]}\t{txt}\n')


if __name__ == '__main__':
    a = sys.argv[1:]
    if a and a[0] == 'instrument':
        isa = a[a.index('--isa') + 1]; osname = a[a.index('--os') + 1]
        instrument(a[1], a[2], a[3], a[4], isa, osname)
    elif a and a[0] == 'runtime':
        runtime(a[1], a[2:])
    elif a and a[0] == 'flame':
        flame(a[1], a[2], a[4:], a[3])
    elif a and a[0] == 'ranges':
        minus = a[a.index('--minus') + 1] if '--minus' in a else None
        rest = [x for i, x in enumerate(a[1:]) if x != '--minus' and a[i] != '--minus']
        ranges(rest[0], rest[1], rest[2], rest[3:], minus)
    elif a and a[0] == 'report':
        top = int(a[a.index('--top') + 1]) if '--top' in a else 25
        ann = a[a.index('--annotate') + 1] if '--annotate' in a else None
        rest = [x for i, x in enumerate(a[1:]) if x not in ('--top', '--annotate') and (i == 0 or a[i] not in ('--top', '--annotate'))]
        report(rest[0], rest[1], rest[2:], top, ann)
    else:
        print(__doc__)
        sys.exit(2)
