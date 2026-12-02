"""vtargets_asm: the AArch64 machine-code front end for vtargets.py. AI-assisted (Claude), human review required.

Inputs:
  .s / .S        assembler text (Apple clang `-S` or ELF gas syntax); `.loc` directives give source lines
  Mach-O         object files, executables, dylibs, fat binaries (arch picked with --arch, default arm64);
                 disassembled with `llvm-objdump --macho -d`, so calls through dyld stubs are named
                 ("symbol stub for: _fread") and calls in .o files are named from their relocations
  ELF aarch64    objects and executables (`llvm-objdump -d -r`, PLT names from <sym@plt>)

Method (per function):
  basic blocks   leaders = function entry, branch targets, the instruction after any branch
  loops          a branch back to an earlier instruction of the same function closes a loop over
                 [target, branch]; loop depth = number of such ranges containing the instruction
  liveness       backward dataflow over the CFG on architectural registers (wN and xN are one register,
                 bN/hN/sN/dN/qN/vN are one register, plus the NZCV flags). Calls use the argument
                 registers (x0-x7, v0-v7) and clobber the caller-saved set; ret uses x0/x1/v0-v3;
                 an indirect branch is treated as an exit that uses every register.
  pure regions   maximal runs of ALU / SIMD instructions inside a block (no load, store, branch, call,
                 system instruction). inputs = registers read before written in the run;
                 outputs = registers written in the run and live after it.
  targets        s32     1 input, 1 output, only w registers: mpeep / s32search (exhaustive on 2^32)
                 s64     1 input, 1 output, x registers: mpeep (Z3 over 64-bit)
                 scalar  several inputs: multi-input machine superoptimization (mpeep CEGIS windows)
                 vector  NEON: no superoptimizer; prove the lane arithmetic instead (Day01/Kernel.lean)
                 float   floating point: out of scope
  memory blocks  loads/stores per block; addresses computed in the same block from loaded data are
                 flagged data-dependent (histogram / gather / scatter)
  IO sites       bl to a function named in sf_iotable.json, `svc` (raw syscalls), `mrs cntvct_el0`
                 (time). Calls to the binary's own functions are reported as unknown-effect calls.
"""
import collections, os, re, shutil, subprocess

BRANCH = re.compile(r"^(b|bl|blr|br|ret|reta[ab]|bra[ab]z?|blra[ab]z?|eret|b\.\w+|bc\.\w+|cbn?z|tbn?z)$")
UNCOND = re.compile(r"^(b|br|ret|reta[ab]|bra[ab]z?|eret)$")
CALL = re.compile(r"^(bl|blr|blra[ab]z?)$")
MEMORY = re.compile(r"^(ld|st|prfm|prfum|cas|swp)")
BARRIER = {"dmb", "dsb", "isb", "dc", "ic", "tlbi", "sb", "clrex"}
SKIP = {"nop", "hint", "bti", "pacibsp", "paciasp", "autibsp", "autiasp", "xpaclri", "brk", "udf", "csdb",
        "yield", "wfe", "wfi", "sev", "sevl"}
FLAG_SET = re.compile(r"^(cmp|cmn|tst|ccmp|ccmn|fcmp|fcmpe|fccmp|fccmpe|adds|subs|ands|bics|adcs|sbcs|negs|ngcs)$")
FLAG_USE = re.compile(r"^(csel|csinc|csinv|csneg|cset|csetm|cinc|cinv|cneg|adc|adcs|sbc|sbcs|ngc|ngcs|ccmp|ccmn|"
                      r"fcsel|fccmp|fccmpe|b\.\w+|bc\.\w+)$")
# instructions that read their destination too (accumulate / insert / bitwise select / move-keep)
READS_DEST = re.compile(r"^(movk|ins|mla|mls|fmla|fmls|udot|sdot|usdot|bsl|bit|bif|sli|sri|usra|ssra|ursra|srsra|"
                        r"uaba|saba|uabal2?|sabal2?|umlal2?|smlal2?|umlsl2?|smlsl2?|uadalp|sadalp|tbx|"
                        r"bfi|bfxil|bfm|sqdmlal2?|sqrdmlah|fcmla|bfdot|ummla|smmla)$")
FLOAT_MN = re.compile(r"^(f(?!mov$)\w+|scvtf|ucvtf|frint\w*)$")
REG = re.compile(r"(?<![\w@$.])(?:([wx])(\d+|zr)|(sp|wsp)|([bhsdqvz])(\d+))(?:\.(\d*[bhsdq]))?(?![\w@$])")
ARGS = [("g", i) for i in range(8)] + [("v", i) for i in range(8)]
CLOBBER = [("g", i) for i in range(19)] + [("g", 30)] + [("v", i) for i in range(8)] + \
          [("v", i) for i in range(16, 32)] + [("f", "nzcv")]
RETUSE = [("g", 0), ("g", 1)] + [("v", i) for i in range(4)]
ALL = [("g", i) for i in range(31)] + [("v", i) for i in range(32)]


def regs_of(text):
    """[(reg, is_vector_form, is_w)] in order of appearance."""
    out = []
    for m in REG.finditer(text):
        gx, gn, sp, vk, vn, arr = m.groups()
        if gx:
            if gn == "zr":
                continue
            out.append((("g", int(gn)), False, gx == "w"))
        elif sp:
            continue
        else:
            out.append((("v", int(vn)), vk in "vq" or bool(arr), False))
    return out


def split_ops(ops):
    """Top-level comma split that keeps [..] and {..} together."""
    parts, depth, cur = [], 0, ""
    for ch in ops:
        if ch in "[{":
            depth += 1
        elif ch in "]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur.strip()); cur = ""
        else:
            cur += ch
    if cur.strip():
        parts.append(cur.strip())
    return parts


def kind_of(mn, ops):
    if mn in SKIP or mn.startswith("."):
        return "skip"
    if BRANCH.match(mn):
        return "call" if CALL.match(mn) else "branch"
    if mn == "svc":
        return "io"
    if mn in ("mrs", "msr"):
        return "io" if re.search(r"cnt[vp]ct", ops, re.I) else "system"
    if mn in BARRIER:
        return "memory"
    if MEMORY.match(mn):
        return "memory"
    return "pure"


def defs_uses(ins):
    """(defs, uses, addr_regs) as sets of registers for one instruction."""
    mn, ops, k = ins["mn"], ins["ops"], ins["kind"]
    parts = split_ops(ops)
    defs, uses, addr = set(), set(), set()
    if k == "call":
        uses |= set(ARGS)
        if mn != "bl":
            uses |= {r for r, _, _ in regs_of(ops)}
        defs |= set(CLOBBER)
        return defs, uses, addr
    if k == "branch":
        uses |= {r for r, _, _ in regs_of(ops)}
        if FLAG_USE.match(mn):
            uses.add(("f", "nzcv"))
        if re.match(r"^reta?|^ret", mn):
            uses |= set(RETUSE)
        if re.match(r"^br", mn):
            uses |= set(ALL)
        return defs, uses, addr
    if k in ("io", "system"):
        if mn == "svc":
            uses |= set(ARGS) | {("g", 16)}
            defs |= {("g", 0), ("g", 1), ("f", "nzcv")}
        elif mn == "mrs" and parts:
            defs |= {r for r, _, _ in regs_of(parts[0])}
        else:
            uses |= {r for r, _, _ in regs_of(ops)}
        return defs, uses, addr
    if k == "memory":
        memop = next((i for i, p in enumerate(parts) if p.startswith("[")), None)
        if memop is not None:
            a = {r for r, _, _ in regs_of(parts[memop])}
            addr |= a
            uses |= a
            if parts[memop].endswith("!") or memop + 1 < len(parts):     # pre/post-index writeback
                defs |= {r for r, _, _ in regs_of(parts[memop])[:1]}
            data = parts[:memop]
        else:
            data = parts
        dregs = [r for p in data for r, _, _ in regs_of(p)]
        if re.match(r"^(ld(?!add|clr|eor|set|smax|smin|umax|umin)|prf)", mn):
            if "{" in ops and re.search(r"\[\d+\]", ops.split("[")[0] if "[" in ops else ops):
                uses |= set(dregs)                                         # ld1 {v0.b}[3]: lane insert
            defs |= set(dregs)
        elif re.match(r"^(ldadd|ldclr|ldeor|ldset|ld[su]max|ld[su]min|swp|cas)", mn):
            uses |= set(dregs)
            if len(dregs) >= 2:
                defs.add(dregs[1] if not mn.startswith("cas") else dregs[0])
        elif re.match(r"^st[lx]?xr|^stlxp|^stxp", mn):
            defs |= set(dregs[:1]); uses |= set(dregs[1:])
        else:                                                              # stores
            uses |= set(dregs)
        return defs, uses, addr
    # pure ALU / SIMD
    if FLAG_SET.match(mn) and mn in ("cmp", "cmn", "tst", "ccmp", "ccmn", "fcmp", "fcmpe", "fccmp", "fccmpe"):
        uses |= {r for r, _, _ in regs_of(ops)}
        defs.add(("f", "nzcv"))
    else:
        if parts:
            d = [r for r, _, _ in regs_of(parts[0])]
            if "{" in parts[0] and mn.startswith("tb"):
                d = []
            defs |= set(d)
            if READS_DEST.match(mn) or re.search(r"\[\d+\]", parts[0]):    # mov v0.s[1], w2: lane insert
                uses |= set(d)
        if parts[0:1] and "{" in parts[0] and mn.startswith("tb"):
            uses |= {r for r, _, _ in regs_of(ops)}
        else:
            uses |= {r for p in parts[1:] for r, _, _ in regs_of(p)}
        if FLAG_SET.match(mn):
            defs.add(("f", "nzcv"))
    if FLAG_USE.match(mn):
        uses.add(("f", "nzcv"))
    return defs, uses, addr


# ----------------------------------------------------------------------------------------- parsing

def _ins(mn, ops, addr=None, line=None, comment=""):
    mn = mn.lower()
    arr = None
    m = re.fullmatch(r"([a-z][a-z0-9]*?)\.(\d+[bhsdq]|[bhsdq])", mn)      # Apple syntax: and.16b, mov.s
    if m and not BRANCH.match(mn):
        mn, arr = m.group(1), m.group(2)
    return dict(mn=mn, ops=ops, addr=addr, line=line, comment=comment, kind=kind_of(mn, ops),
                target=None, callee=None, labels=[], arr=arr)


def parse_s(path):
    """Assembler text -> {function: [ins]} with labels attached to the next instruction."""
    funcs, cur, pending, line = collections.OrderedDict(), None, [], None
    for raw in open(path, errors="replace"):
        s = re.split(r"\s(?:;|//)|^\s*(?:;|//)", raw.rstrip("\n"), maxsplit=1)[0]
        m = re.match(r"^\s*\.loc\s+\d+\s+(\d+)", raw)
        if m:
            line = int(m.group(1)) or line
            continue
        m = re.match(r"^([\w.$]+):", s)
        if m:
            lab = m.group(1)
            if re.match(r"^(L|\.L|ltmp|Lloh|Ltmp|Lfunc|Lcfi|Ldebug|Lsec|Lset|Lexception|Lttbase|lCPI|LCPI|\.Ltmp)", lab):
                pending.append(lab)
            else:
                cur = funcs.setdefault(lab, [])
                pending = [lab]
            s = s[m.end():]
        st = s.strip()
        if not st or st.startswith("."):
            if re.match(r"^\s*\.(section|text|data|cstring|const|zerofill|bss)", s) and \
                    not re.search(r"__text|\.text|^\s*\.text", s):
                cur = None
            continue
        if cur is None:
            continue
        m = re.match(r"^([\w.]+)\s*(.*)$", st)
        if not m:
            continue
        ins = _ins(m.group(1), m.group(2).strip(), line=line)
        ins["labels"], pending = pending, []
        if ins["kind"] in ("branch", "call"):
            tgt = split_ops(ins["ops"])[-1:] or [""]
            if re.fullmatch(r"[\w.$@]+", tgt[0]) and not REG.fullmatch(tgt[0]):
                if ins["kind"] == "call":
                    ins["callee"] = tgt[0]
                else:
                    ins["target"] = tgt[0]
        cur.append(ins)
    return funcs


def objdump_bin():
    for c in (os.environ.get("OBJDUMP"), "llvm-objdump", "llvm-objdump-18", "/usr/lib/llvm-18/bin/llvm-objdump",
              "/opt/homebrew/opt/llvm/bin/llvm-objdump", "objdump"):
        if c and shutil.which(c):
            return c
    raise SystemExit("vtargets: need llvm-objdump (set OBJDUMP=...)")


def file_format(path):
    head = open(path, "rb").read(4)
    if head in (b"\xcf\xfa\xed\xfe", b"\xce\xfa\xed\xfe", b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca"):
        return "macho"
    if head == b"\x7fELF":
        return "elf"
    return None


def parse_bin(path, arch="arm64"):
    fmt = file_format(path)
    od = objdump_bin()
    if fmt == "macho":
        cmd = [od, "--macho", "-d", f"--mcpu={os.environ.get('VT_MCPU', 'apple-m2')}"]
        if open(path, "rb").read(4) in (b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca"):
            cmd.append(f"--arch={arch}")
    else:
        cmd = [od, "-d", "-r", f"--mcpu={os.environ.get('VT_MCPU', 'apple-m2')}"]
    r = subprocess.run(cmd + [path], capture_output=True, text=True)
    if r.returncode and not r.stdout:
        r = subprocess.run([c for c in cmd if c != "--full-leading-addr"] + [path], capture_output=True, text=True)
    funcs, cur, in_text, pending = collections.OrderedDict(), None, fmt != "macho", []
    for raw in r.stdout.splitlines():
        m = re.match(r"^\((\w+),(\w+)\) section", raw)
        if m:
            in_text = m.group(2) == "__text"
            cur = None
            continue
        m = re.match(r"^Disassembly of section (\S+):", raw)
        if m:
            in_text = m.group(1) in (".text", "__text") or m.group(1).endswith("__text")
            cur = None
            continue
        if not in_text:
            continue
        m = re.match(r"^(?:[0-9a-f]+ )?<?([^\s<>:]+)>?:\s*$", raw)
        if m:
            funcs[m.group(1)] = cur = []
            continue
        m = re.match(r"^\s*[0-9a-f]+:\s+R_AARCH64_(\w+)\s+(\S+)", raw)               # ELF -r relocation
        if m:
            if cur and m.group(1) in ("CALL26", "JUMP26"):
                name = re.sub(r"\+0x[0-9a-f]+$", "", m.group(2))
                if cur[-1]["kind"] == "call" or cur[-1]["mn"] == "b":
                    cur[-1]["callee"] = name
                    cur[-1]["target"] = None
            continue
        m = re.match(r"^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} ){3}[0-9a-f]{2}|[0-9a-f]{8})?\s+(\S+)\s*(.*)$", raw)
        if m and cur is not None:
            ops, _, cmt = m.group(4).partition(";")
            if "//" in ops and not cmt:
                ops, _, cmt = ops.partition("//")
            ops = ops.strip()
            mn = m.group(3)
            if m.group(2) and (mn.startswith(".") or (not ops and not NOOPS.match(mn.lower()))):
                dec = redecode(m.group(2))          # objdump prints some SIMD ops without operands
                if dec:
                    mn, ops = dec
            ins = _ins(mn, ops, addr=int(m.group(1), 16), comment=cmt.strip())
            if ins["kind"] in ("branch", "call"):
                sm = re.search(r"symbol stub for: (\S+)", cmt) or re.search(r"<([^>+]+)(?:@plt)?>", ops)
                am = re.search(r"0x([0-9a-f]+)", ops) or re.fullmatch(r"([0-9a-f]+)(?:\s+<.*)?", ops.split(",")[-1].strip())
                if ins["kind"] == "call":
                    if sm:
                        ins["callee"] = sm.group(1).replace("@plt", "")
                    elif am:
                        ins["callee"] = int(am.group(1), 16)
                    else:
                        cm = re.fullmatch(r"([\w.$]+)", ops.strip())
                        if cm:
                            ins["callee"] = cm.group(1)              # Mach-O .o: named from relocation
                elif am:
                    ins["target"] = int(am.group(1), 16)
            cur.append(ins)
            continue
    addr2fn = {v[0]["addr"]: k for k, v in funcs.items() if v and v[0]["addr"] is not None}
    for k, v in funcs.items():
        for ins in v:
            if isinstance(ins["callee"], int):
                ins["callee"] = addr2fn.get(ins["callee"], hex(ins["callee"]))
            if ins["kind"] == "branch" and mn_is_tail(ins) and ins["target"] in addr2fn and ins["target"] != v[0]["addr"]:
                ins["callee"] = addr2fn[ins["target"]]              # tail call to another function
    return funcs


NOOPS = re.compile(r"^(ret|reta[ab]|eret|nop|isb|csdb|sb|yield|wfe|wfi|sev|sevl|clrex|pacibsp|paciasp|autibsp|"
                   r"autiasp|xpaclri|bti|hint|dmb|dsb|ret\w*|drps|eretaa|eretab|autia1716|pacia1716)$")
_DEC = {}


def redecode(hexbytes):
    """Decode one little-endian instruction word with llvm-mc; cached per encoding."""
    if hexbytes in _DEC:
        return _DEC[hexbytes]
    if re.fullmatch(r"[0-9a-f]{8}", hexbytes):                 # ELF prints the 32-bit word: make it LE bytes
        hexbytes = " ".join(hexbytes[i:i + 2] for i in (6, 4, 2, 0))
    mc = next((c for c in (os.environ.get("LLVM_MC"), "llvm-mc", "llvm-mc-18", "/usr/lib/llvm-18/bin/llvm-mc",
                           "/opt/homebrew/opt/llvm/bin/llvm-mc") if c and shutil.which(c)), None)
    res = None
    if mc:
        r = subprocess.run([mc, "--disassemble", "-triple=aarch64", f"-mcpu={os.environ.get('VT_MCPU', 'apple-m2')}"],
                           input=" ".join("0x" + b for b in hexbytes.split()), capture_output=True, text=True)
        for line in r.stdout.splitlines():
            t = line.strip()
            if t and not t.startswith("."):
                mn, _, ops = t.partition("\t") if "\t" in t else t.partition(" ")
                res = (mn.strip(), ops.strip())
                break
    _DEC[hexbytes] = res
    return res


def mn_is_tail(ins):
    return ins["mn"] == "b"


# ----------------------------------------------------------------------------------------- analysis

def cfg(ins_list):
    """leaders, blocks [(start, end)], successors, loop depth per instruction."""
    n = len(ins_list)
    if not n:
        return [], {}, []
    by_addr = {x["addr"]: i for i, x in enumerate(ins_list) if x["addr"] is not None}
    by_label = {lab: i for i, x in enumerate(ins_list) for lab in x["labels"]}
    tgt = {}
    for i, x in enumerate(ins_list):
        t = x["target"]
        if t is None or x["callee"]:
            continue
        j = by_addr.get(t) if isinstance(t, int) else by_label.get(t)
        if j is not None:
            tgt[i] = j
    leaders = {0} | set(tgt.values())
    for i, x in enumerate(ins_list):
        if x["kind"] == "branch" and i + 1 < n:
            leaders.add(i + 1)
    starts = sorted(leaders)
    blocks = [(s, (starts[k + 1] if k + 1 < len(starts) else n)) for k, s in enumerate(starts)]
    bidx = {s: k for k, (s, _) in enumerate(blocks)}
    succ = collections.defaultdict(set)
    for k, (s, e) in enumerate(blocks):
        last = ins_list[e - 1]
        if (e - 1) in tgt:
            succ[k].add(bidx[tgt[e - 1]])
        if not (last["kind"] == "branch" and UNCOND.match(last["mn"])) and e < n:
            succ[k].add(bidx[e])
    depth = natural_loop_depth(blocks, succ, n)
    return blocks, succ, depth


def natural_loop_depth(blocks, succ, n):
    """Loop depth per instruction from natural loops: an edge t->h is a back edge when h dominates t;
    the loop of header h is every block that reaches a back-edge tail without passing h."""
    nb = len(blocks)
    pred = collections.defaultdict(set)
    for k, ss in succ.items():
        for t in ss:
            pred[t].add(k)
    full = (1 << nb) - 1
    dom = [full] * nb
    dom[0] = 1
    # reverse postorder from the entry
    order, seen, stack = [], {0}, [(0, iter(sorted(succ[0])))]
    while stack:
        k, it = stack[-1]
        nxt = next((t for t in it if t not in seen), None)
        if nxt is None:
            order.append(k); stack.pop()
        else:
            seen.add(nxt); stack.append((nxt, iter(sorted(succ[nxt]))))
    rpo = order[::-1]
    changed = True
    while changed:
        changed = False
        for k in rpo[1:]:
            ps = [dom[p] for p in pred[k] if p in seen]
            d = (ps[0] if ps else 0)
            for x in ps[1:]:
                d &= x
            d |= 1 << k
            if d != dom[k]:
                dom[k] = d; changed = True
    body = collections.defaultdict(set)
    for t in seen:
        for h in succ[t]:
            if h in seen and dom[t] >> h & 1:              # back edge t -> h
                b, work = {h, t}, ([t] if t != h else [])     # a self-loop is just its block
                while work:
                    x = work.pop()
                    for p in pred[x]:
                        if p not in b and p in seen:
                            b.add(p); work.append(p)
                body[h] |= b
    bdepth = [0] * nb
    for b in body.values():
        for k in b:
            bdepth[k] += 1
    depth = [0] * n
    for k, (s_, e_) in enumerate(blocks):
        for i in range(s_, e_):
            depth[i] = bdepth[k]
    return depth


def liveness(ins_list, blocks, succ, du):
    live_in = [set() for _ in blocks]
    changed = True
    while changed:
        changed = False
        for k in reversed(range(len(blocks))):
            s, e = blocks[k]
            live = set().union(*(live_in[t] for t in succ[k])) if succ[k] else set()
            for i in range(e - 1, s - 1, -1):
                d, u, _ = du[i]
                live = (live - d) | u
            if live != live_in[k]:
                live_in[k] = live; changed = True
    # live-after per instruction
    after = [set() for _ in ins_list]
    for k, (s, e) in enumerate(blocks):
        live = set().union(*(live_in[t] for t in succ[k])) if succ[k] else set()
        for i in range(e - 1, s - 1, -1):
            after[i] = set(live)
            d, u, _ = du[i]
            live = (live - d) | u
    return after


def regname(r):
    return "nzcv" if r[0] == "f" else (f"x{r[1]}" if r[0] == "g" else f"v{r[1]}")


def analyze_funcs(src, funcs, iot, canon):
    regions, ios, mems, census = [], [], [], collections.Counter()
    for fname, L in funcs.items():
        if not L:
            continue
        blocks, succ, depth = cfg(L)
        du = [defs_uses(x) for x in L]
        after = liveness(L, blocks, succ, du)
        for (s, e) in blocks:
            bname = (L[s]["labels"][-1] if L[s]["labels"] else None) or \
                    (hex(L[s]["addr"]) if L[s]["addr"] is not None else f"+{s}")
            run, nload, nstore, indirect, taint = [], 0, 0, False, set()

            def flush():
                if not run:
                    return
                written, ins_in, wonly, vec, flt = set(), set(), True, False, False
                for i in run:
                    d, u, _ = du[i]
                    ins_in |= (u - written)
                    written |= d
                    for r, isv, isw in regs_of(L[i]["ops"]):
                        if r[0] == "g" and not isw:
                            wonly = False
                        if isv:
                            vec = True
                    if L[i].get("arr"):
                        vec = True
                    if FLOAT_MN.match(L[i]["mn"]) and not L[i].get("arr"):
                        flt = True
                outs = written & after[run[-1]]
                data_in = {r for r in ins_in if r[0] != "f"}
                if flt:
                    target = "float"
                elif vec or any(r[0] == "v" for r in ins_in | written):
                    target = "vector"
                elif len(data_in) <= 1 and len(outs) <= 1:
                    target = "s32" if wonly else "s64"
                else:
                    target = "scalar"
                lines = sorted({L[i]["line"] for i in run if L[i]["line"]})
                if lines:
                    where = f"{lines[0]}-{lines[-1]}" if lines[0] != lines[-1] else str(lines[0])
                elif L[run[0]]["addr"] is not None:
                    where = f"{L[run[0]]['addr']:x}"
                else:
                    where = "?"
                regions.append(dict(file=src, function=fname, block=bname, loop_depth=depth[run[0]], size=len(run),
                                    inputs=len(ins_in), outputs=len(outs), width=32 if wonly else 64, target=target,
                                    lines=where, ops=collections.Counter(L[i]["mn"] for i in run).most_common(6),
                                    live_in=sorted(map(regname, ins_in)), live_out=sorted(map(regname, outs)),
                                    asm=[f"{L[i]['mn']}\t{L[i]['ops']}" for i in run]))
                run.clear()

            for i in range(s, e):
                x, k = L[i], L[i]["kind"]
                d, u, a = du[i]
                if k == "call":
                    cls = iot.get(canon(str(x["callee"] or "")))
                    if cls is not None and cls == []:
                        k = "pure-call"
                    elif cls and any(c.startswith("io.") or c == "rand" for c in cls):
                        k = "io"
                    elif cls:
                        k = "memory-call"
                census[{"pure-call": "pure", "memory-call": "memory", "branch": "skip", "system": "call"}.get(k, k)] += 1
                if k == "skip":
                    continue
                if k == "pure":
                    run.append(i)
                    if u & taint:
                        taint |= d
                    else:
                        taint -= d
                    continue
                flush()
                if k == "memory":
                    if a & taint:
                        indirect = True
                    if MEMORY.match(x["mn"]):
                        if x["mn"].startswith(("ld", "cas", "swp")):
                            nload += 1
                            taint |= d - a
                        if x["mn"].startswith(("st", "cas", "swp")) or re.match(r"^ld(add|clr|eor|set|[su]max|[su]min)", x["mn"]):
                            nstore += 1
                elif k == "io":
                    name = "svc" if x["mn"] == "svc" else ("cntvct" if x["mn"] == "mrs" else canon(str(x["callee"])))
                    cls = ["io.proc"] if name == "svc" else (["io.time"] if name == "cntvct" else iot.get(name, []))
                    ios.append(dict(file=src, function=fname, block=bname, loop_depth=depth[i], callee=name,
                                    classes=cls, const_args=[], line=x["line"] or (hex(x["addr"]) if x["addr"] else "?")))
                    taint -= d
                else:
                    taint -= d
            flush()
            if nload or nstore:
                mems.append(dict(file=src, function=fname, block=bname, loop_depth=max(depth[s:e]), loads=nload,
                                 stores=nstore, data_dependent_address=indirect))
    return regions, ios, mems, census


def analyze(path, iot, canon, arch="arm64"):
    if path.endswith((".s", ".S", ".asm")):
        funcs = parse_s(path)
    else:
        funcs = parse_bin(path, arch)
    return analyze_funcs(path, funcs, iot, canon)
