#!/usr/bin/env -S python3 -I
"""vtargets: list optimizer targets in LLVM IR: pure blocks for superoptimizers, IO sites for IO
optimizers, memory blocks in between. AI-assisted (Claude), human review required.

  python3 vtargets.py unit.ll [unit2.ll ...] [--json out.json] [--top 15]
  (IR from: clang -O2 -g -S -emit-llvm file.c -o file.ll; vcc keeps it with VCC_KEEP=1)
  python3 vtargets.py prog            Mach-O / ELF aarch64 object, executable, dylib or fat binary
  python3 vtargets.py file.s          aarch64 assembler (Apple or gas syntax)   [see vtargets_asm.py]

Every instruction is classified:
  pure    arithmetic, compares, selects, casts, address arithmetic, vector shuffles, side-effect-free
          intrinsics (llvm.udot, llvm.umax, ...), and calls to functions LLVM proved memory(none)
  memory  load / store / atomics / memset / memcpy and calls that only touch memory (malloc, free)
  io      calls classified IO by clang-superformat's table (sf_iotable.json: FileSystem, Console,
          Network, Process, Time, Entropy, Environment, Credentials)
  call    any other call (unknown effects: a region boundary)
Pure regions are maximal runs of pure instructions inside one basic block. Each is labelled with
the superoptimizer that can take it:
  s32     one input, one output, 32-bit integer: mpeep (harvest + Z3) or s32search (2^32-checked)
  ir-tree integer, several inputs or 64-bit: the IR-level e-graph search (Peephole / vpeep)
  vector  SIMD values: no superoptimizer here yet; the lane arithmetic can be proved instead
  float   floating point: out of scope
Loop depth comes from LLVM's loop analysis (opt -passes=print<loops>); targets are ranked by depth,
then size. IO sites report their class, loop depth and constant size arguments, and point to the
cost-zoo member that bounds them (iobuffer: PerfLean AC/IOCalls.calls_le_of_le).
"""
import argparse, collections, json, os, re, shutil, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))

PURE_OPS = {"add", "sub", "mul", "udiv", "sdiv", "urem", "srem", "shl", "lshr", "ashr", "and", "or", "xor",
            "icmp", "select", "zext", "sext", "trunc", "bitcast", "ptrtoint", "inttoptr", "getelementptr",
            "extractelement", "insertelement", "shufflevector", "extractvalue", "insertvalue", "freeze",
            "fadd", "fsub", "fmul", "fdiv", "frem", "fneg", "fcmp", "fptrunc", "fpext", "fptoui", "fptosi",
            "uitofp", "sitofp", "addrspacecast"}
FLOAT_OPS = {"fadd", "fsub", "fmul", "fdiv", "frem", "fneg", "fcmp", "fptrunc", "fpext", "fptoui", "fptosi",
             "uitofp", "sitofp"}
MEM_OPS = {"load", "store", "atomicrmw", "cmpxchg", "fence", "va_arg"}
SKIP_OPS = {"alloca", "phi", "br", "switch", "ret", "unreachable", "indirectbr", "landingpad", "resume"}
MEM_INTRINSICS = ("llvm.memset", "llvm.memcpy", "llvm.memmove", "llvm.masked.load", "llvm.masked.store",
                  "llvm.masked.gather", "llvm.masked.scatter", "llvm.prefetch", "llvm.stacksave", "llvm.stackrestore")
IGNORED_INTRINSICS = ("llvm.dbg.", "llvm.lifetime.", "llvm.assume", "llvm.experimental.noalias", "llvm.pseudoprobe")


def canon(name):
    n = name.lstrip("\x01").lstrip("@").strip('"')
    n = re.sub(r"\$.*$", "", n)
    if n.startswith("_") and not n.startswith("__"):
        n = n[1:]
    m = re.fullmatch(r"__(\w+)_chk", n)
    if m:
        n = m.group(1)
    n = re.sub(r"^__isoc\d+_", "", n)
    return n


def load_iotable():
    p = os.path.join(HERE, "sf_iotable.json")
    t = json.load(open(p)) if os.path.exists(p) else {"names": {}}
    return t["names"]


def loops_of(ll):
    """{function: {block: depth}} from LLVM's loop analysis."""
    opt = os.environ.get("OPT") or next((c for c in ("opt", "opt-18", "/opt/homebrew/opt/llvm/bin/opt",
                                                     "/usr/local/opt/llvm/bin/opt") if shutil.which(c)), None)
    if not opt:
        print("vtargets: no `opt` found (set OPT=...); loop depths reported as 0", file=sys.stderr)
        return {}
    r = subprocess.run([opt, "-passes=print<loops>", "-disable-output", ll], capture_output=True, text=True)
    out, fn = collections.defaultdict(dict), None
    for line in r.stderr.splitlines():
        m = re.search(r"(?:Loop info for function|for function) '([^']+)'", line)
        if m:
            fn = m.group(1)
            continue
        m = re.search(r"Loop at depth (\d+) containing: (.*)", line)
        if m and fn:
            d = int(m.group(1))
            for b in m.group(2).split(","):
                b = re.sub(r"<[^>]*>", "", b.strip()).lstrip("%")
                out[fn][b] = max(out[fn].get(b, 0), d)
    return out


def parse(ll):
    text = open(ll, errors="replace").read()
    attrs = {}
    for m in re.finditer(r"^attributes #(\d+) = \{(.*)\}$", text, re.M):
        attrs[m.group(1)] = m.group(2)
    dloc = {m.group(1): int(m.group(2)) for m in re.finditer(r"^!(\d+) = !DILocation\(line: (\d+)", text, re.M)}
    files = {}
    for m in re.finditer(r'^!(\d+) = !DIFile\(filename: "([^"]*)"', text, re.M):
        files[m.group(1)] = m.group(2)
    pure_fns, decl_attr = set(), {}
    for m in re.finditer(r"^(define|declare) [^@]*@(\"[^\"]+\"|[\w.$\\]+)\(.*?\)([^{\n]*)", text, re.M):
        name = m.group(2).strip('"')
        grp = re.findall(r"#(\d+)", m.group(3))
        a = " ".join(attrs.get(g, "") for g in grp) + m.group(3)
        if "memory(none)" in a or re.search(r"\breadnone\b", a):
            pure_fns.add(name)
    funcs = []
    for m in re.finditer(r"^define [^@]*@(\"[^\"]+\"|[\w.$\\]+)\((.*?)\)[^{]*\{\n(.*?)^\}", text, re.M | re.S):
        name, body = m.group(1).strip('"'), m.group(3)
        blocks, cur = [], None
        for raw in body.split("\n"):
            line = raw.rstrip()
            if not line.strip() or line.lstrip().startswith(";"):
                continue
            bm = re.match(r"^([\w.$-]+):", line)
            if bm:
                cur = [bm.group(1), []]
                blocks.append(cur)
                continue
            if cur is None:
                cur = ["entry", []]
                blocks.append(cur)
            cur[1].append(line.strip())
        funcs.append((name, blocks))
    return funcs, pure_fns, dloc


def classify(ins, pure_fns, iot):
    """(kind, detail) for one instruction."""
    m = re.match(r"(?:%[\w.$-]+ = )?(?:tail |musttail |notail )?(\w+)", ins)
    op = m.group(1) if m else ""
    if op in SKIP_OPS:
        return "skip", op
    if op in ("call", "invoke"):
        cm = re.search(r"@(\"[^\"]+\"|[\w.$\\]+)\(", ins)
        callee = cm.group(1).strip('"') if cm else "?"
        if callee.startswith(IGNORED_INTRINSICS):
            return "skip", callee
        if callee.startswith(MEM_INTRINSICS):
            return "memory", callee
        if callee.startswith("llvm."):
            return "pure", callee
        if callee in pure_fns:
            return "pure", callee
        cls = iot.get(canon(callee))
        if cls is not None:
            if not cls:
                return "pure", callee
            if any(a.startswith("io.") or a == "rand" for a in cls):
                return "io", callee
            return "memory", callee            # reads.arg / writes.arg / alloc / free
        return "call", callee
    if op in MEM_OPS:
        return "memory", op
    if op in PURE_OPS:
        return "pure", op
    return "call", op


def defined(ins):
    m = re.match(r"(%[\w.$-]+) = ", ins)
    return m.group(1) if m else None


def operands(ins):
    body = ins.split(" = ", 1)[-1]
    body = re.sub(r"!\w+ !\d+", "", body)
    return set(re.findall(r"%[\w.$-]+", body))


def vtype(ins):
    if re.search(r"<\s*\d+ x ", ins):
        return "vector"
    return None


def int_width(ins):
    ws = [int(w) for w in re.findall(r"\bi(\d+)\b", ins.split(", !dbg")[0])]
    return max(ws) if ws else 0


def analyze(ll, iot, top):
    funcs, pure_fns, dloc = parse(ll)
    loops = loops_of(ll)
    regions, ios, mems, census = [], [], [], collections.Counter()
    for fname, blocks in funcs:
        depth_of = loops.get(fname, {})
        uses_after = collections.Counter()
        for _, inss in blocks:
            for ins in inss:
                for o in operands(ins):
                    uses_after[o] += 1
        tainted = set()
        allins = [i for _, b in blocks for i in b]
        for i in allins:
            if re.match(r"%[\w.$-]+ = load ", i):
                tainted.add(defined(i))
        changed = True
        while changed:
            changed = False
            for i in allins:
                d = defined(i)
                if d and d not in tainted and operands(i) & tainted and \
                        (classify(i, pure_fns, iot)[0] == "pure" or re.match(r"%[\w.$-]+ = phi ", i)):
                    tainted.add(d); changed = True
        for bname, inss in blocks:
            depth = depth_of.get(bname, 0)
            run = []
            nload = nstore = 0
            indirect = False

            def flush():
                if not run:
                    return
                defs = {defined(i) for i in run} - {None}
                ins_in = set().union(*(operands(i) for i in run)) - defs
                ins_in = {x for x in ins_in if not re.fullmatch(r"%\d+", x) or True}
                uses_in = collections.Counter(o for i in run for o in operands(i))
                outs = {d for d in defs if uses_after[d] > uses_in[d]}
                kinds = {vtype(i) for i in run} - {None}
                fl = any(re.match(r"(?:%[\w.$-]+ = )?(\w+)", i.split(" = ", 1)[-1]).group(1) in FLOAT_OPS for i in run)
                width = max(int_width(i) for i in run)
                n_ops = sum(1 for i in run if not classify(i, pure_fns, iot)[1].startswith(("getelementptr",)))
                if fl:
                    target = "float"
                elif kinds:
                    target = "vector"
                elif len(ins_in) == 1 and len(outs) <= 1 and width <= 32:
                    target = "s32"
                else:
                    target = "ir-tree"
                lines = sorted({dloc[d] for i in run for d in re.findall(r"!dbg !(\d+)", i) if d in dloc})
                regions.append(dict(file=ll, function=fname, block=bname, loop_depth=depth, size=len(run),
                                    inputs=len(ins_in), outputs=len(outs), width=width, target=target,
                                    lines=f"{lines[0]}-{lines[-1]}" if lines else "?",
                                    ops=collections.Counter(re.match(r"(?:%[\w.$-]+ = )?(?:tail )?(\w+)", i).group(1) if not i.startswith("call") and " call " not in i else
                                                            (re.search(r"@([\w.$\\]+)\(", i).group(1) if re.search(r"@([\w.$\\]+)\(", i) else "call")
                                                            for i in run).most_common(6)))
                run.clear()

            for ins in inss:
                kind, det = classify(ins, pure_fns, iot)
                census[kind] += 1
                if kind == "skip":
                    continue
                if kind == "pure":
                    run.append(ins)
                    continue
                flush()
                if kind == "memory":
                    # the address is the last `ptr %x` operand of a load or store
                    addr = re.findall(r"ptr (%[\w.$-]+)", ins.split(", !")[0])
                    addr = addr[-1] if addr else None
                    if det == "load":
                        nload += 1
                        if addr in tainted:
                            indirect = True          # gather: address computed from loaded data
                    elif det == "store":
                        nstore += 1
                        if addr in tainted:
                            indirect = True          # scatter / histogram
                elif kind == "io":
                    consts = re.findall(r"\bi(?:32|64) (\d+)", ins)
                    ln = next((dloc[d] for d in re.findall(r"!dbg !(\d+)", ins) if d in dloc), "?")
                    ios.append(dict(file=ll, function=fname, block=bname, loop_depth=depth, callee=canon(det),
                                    classes=iot.get(canon(det), []), const_args=[int(c) for c in consts][:4], line=ln))
            flush()
            if nload or nstore:
                mems.append(dict(file=ll, function=fname, block=bname, loop_depth=depth, loads=nload,
                                 stores=nstore, data_dependent_address=indirect))
    return regions, ios, mems, census


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ll", nargs="+")
    ap.add_argument("--json", default="")
    ap.add_argument("--top", type=int, default=15)
    ap.add_argument("--min-size", type=int, default=3)
    ap.add_argument("--arch", default="arm64", help="slice of a fat Mach-O binary (arm64, arm64e)")
    ap.add_argument("--asm", action="store_true", help="print the instructions of each listed pure region")
    ap.add_argument("--only", default="", help="regex: functions to report (e.g. the solver, not a harness)")
    a = ap.parse_args()
    iot = load_iotable()
    R, I, Mm, C = [], [], [], collections.Counter()
    sys.path.insert(0, HERE)
    import vtargets_asm
    for ll in a.ll:
        if ll.endswith((".ll", ".bc")) and not vtargets_asm.file_format(ll):
            if ll.endswith(".bc"):
                tmp = ll[:-3] + ".vtargets.ll"
                subprocess.run([shutil.which("llvm-dis") or "llvm-dis-18", ll, "-o", tmp], check=True)
                ll = tmp
            r, i, m, c = analyze(ll, iot, a.top)
        else:
            r, i, m, c = vtargets_asm.analyze(ll, iot, canon, a.arch)
        R += r; I += i; Mm += m; C += c
    if a.only:
        keep = re.compile(a.only)
        R = [r for r in R if keep.search(r["function"])]
        I = [r for r in I if keep.search(r["function"])]
        Mm = [r for r in Mm if keep.search(r["function"])]
    # one line per IO call site (same function, line and callee), with a count
    seen = collections.OrderedDict()
    for r in I:
        k = (r["function"], r["line"], r["callee"])
        if k in seen:
            seen[k]["count"] += 1
        else:
            seen[k] = dict(r, count=1)
    I = list(seen.values())
    R = [r for r in R if r["size"] >= a.min_size]
    R.sort(key=lambda r: (-r["loop_depth"], -r["size"]))
    I.sort(key=lambda r: (-r["loop_depth"], r["function"]))
    Mm.sort(key=lambda r: (-r["loop_depth"], -(r["loads"] + r["stores"])))
    tot = sum(C[k] for k in ("pure", "memory", "io", "call"))
    print(f"vtargets: {tot} instructions: pure {C['pure']}, memory {C['memory']}, io {C['io']}, other calls {C['call']}")
    by = collections.Counter(r["target"] for r in R)
    print(f"\nPURE REGIONS (superoptimizer targets, size >= {a.min_size}): {len(R)}  by target: {dict(by)}")
    print(f"  {'function':34s} {'block':12s} {'depth':>5s} {'size':>4s} {'in':>3s} {'out':>3s} {'target':8s} lines    ops")
    for r in R[:a.top]:
        ops = ", ".join(f"{k}×{v}" for k, v in r["ops"])
        print(f"  {('…' + r['function'][-33:]) if len(r['function']) > 34 else r['function']:34s} {r['block'][-12:]:12s} {r['loop_depth']:5d} {r['size']:4d} {r['inputs']:3d} "
              f"{r['outputs']:3d} {r['target']:8s} {r['lines']:10s} {ops}")
        if a.asm and r.get("asm"):
            print(f"      live-in {','.join(r['live_in'])}  live-out {','.join(r['live_out'])}")
            for x in r["asm"]:
                print(f"        {x}")
    print(f"\nIO SITES (IO-optimizer targets): {len(I)}")
    for r in I[:a.top]:
        print(f"  {('…' + r['function'][-33:]) if len(r['function']) > 34 else r['function']:34s} line {str(r['line']):5s} depth {r['loop_depth']}  {r['callee']:10s} ×{r['count']:<3d}"
              f"{'/'.join(r['classes'])}  const args {r['const_args']}"
              + ("   <- in a loop: buffer/batch (zoo: iobuffer)" if r["loop_depth"] else ""))
    print(f"\nMEMORY BLOCKS (layout/scheduling targets): {len(Mm)}")
    for r in Mm[:min(a.top, 10)]:
        print(f"  {('…' + r['function'][-33:]) if len(r['function']) > 34 else r['function']:34s} {r['block'][-12:]:12s} depth {r['loop_depth']}  loads {r['loads']:3d}  stores {r['stores']:3d}"
              + ("   data-dependent addresses (histogram / gather / scatter)" if r["data_dependent_address"] else ""))
    if a.json:
        json.dump(dict(census=dict(C), pure=R, io=I, memory=Mm), open(a.json, "w"), indent=1)


if __name__ == "__main__":
    main()
