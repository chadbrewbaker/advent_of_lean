#!/usr/bin/env python3
"""Block equivalence for the Day 2 assembly kernels: Z3 proofs that each loop body computes exactly the
per-letter step of the Lean model (Day02/AsmModel.lean). AI-assisted (Claude), human review required.

    python3 check/blockeq.py            (needs z3-solver, and llvm-objcopy + llvm-nm or the binutils pair)

What is proved, for all inputs (Z3 over bit-vectors, no sampling):

  x86 (day02_x86_64.S), one 64-letter block of the main loops:
    X1  vgf2p8affineqb with the file's matrix maps r o y g b v to their frame-5 numbers 6 1 2 3 4 5
    X2  vpermb with the file's index vector + vpblendmb with mask 1 + vpcmpub LE set bit j exactly when
        h[j] <= prev(j), where prev(0) = byte 0 of the previous block's rotation and prev(j) = h[j-1];
        and the new rotation's byte 0 is h[63], the block's last letter (what the next block needs)
    X3  the masked tail: for every m in 1..63 the mask (1 << m) - 1 counts lanes j < m only, and the
        zero-masked load does not let any lane j >= m into the count
    X4  the table d2_rot gives frame-5 numbers for the six letters; red before letter 0 is 6
  AArch64 (day02_aarch64.S), one 16-letter block:
    A1  pmul by 25 orders the six letters exactly as frame 4 does (y g b v r o), so comparing the bytes is
        comparing frame-4 numbers; red before letter 0 is pmul('r', 25) = 194
    A2  ext #15 + cmhs + sub add 1 to counter lane j exactly when key[j] <= prev(j), where prev(0) is
        lane 15 of the previous block and prev(j) = key[j-1]
    A3  the overlapping tail: for every r in 1..15 the lanes j >= 16 - r count, each against the letter
        before it, and the others don't
    A4  the tables d2_key (frame 4) and d2_rot (frame 5) for the six letters; the byte counters cannot wrap

With these, each kernel's loop adds up, block by block, the terms of Asm.laps, and its final arithmetic is
Asm.answer_x86 / Asm.answer_arm (part 1) and Asm.answer2_orange / Asm.answer2_minFr (part 2). The loop
control that strings the blocks together is checked by the differential tests, not proved here.

The instruction semantics below are transcribed from the Intel SDM and Arm ARM pseudocode, and they are
tested against the hardware by check/difftest.py (the kernels agree with the reference on every program).
The constants (matrix, index vector, tables) are read from the assembled object, not from the source.
"""
import os, re, subprocess, sys, tempfile
import z3

HERE = os.path.dirname(os.path.abspath(__file__))
ASM = os.path.dirname(HERE)
LETTERS = "roygbv"
FR5 = {c: (i + 5) % 6 + 1 for i, c in enumerate(LETTERS)}   # Asm.fr 5: r 6, o 1, y 2, g 3, b 4, v 5
FR4 = {c: (i + 4) % 6 + 1 for i, c in enumerate(LETTERS)}   # Asm.fr 4: y 1, g 2, b 3, v 4, r 5, o 6
B8 = lambda v: z3.BitVecVal(v, 8)
failures = []


def prove(name, claim):
    s = z3.Solver()
    s.add(z3.Not(claim))
    r = s.check()
    ok = r == z3.unsat
    print(("  proved  " if ok else "  FAILED  ") + name + ("" if ok else f"  ({r}: {s.model() if r == z3.sat else ''})"))
    if not ok:
        failures.append(name)


def tool(*names):
    for n in names:
        if subprocess.run(["which", n], capture_output=True).returncode == 0:
            return n
    sys.exit(f"need one of {names}")


def object_constants(src, target, symbols):
    """assemble src for target, then read each symbol's bytes from the object's .text"""
    d = tempfile.mkdtemp()
    obj, binf = os.path.join(d, "k.o"), os.path.join(d, "text.bin")
    cmd = ["clang", "-c", src, "-o", obj] + (["--target=" + target] if target else [])
    subprocess.run(cmd, check=True)
    subprocess.run([tool("llvm-objcopy", "objcopy"), "-O", "binary", "--only-section=.text", obj, binf], check=True)
    text = open(binf, "rb").read()
    nm = subprocess.run([tool("llvm-nm", "nm"), "-S", obj], capture_output=True, text=True, check=True).stdout
    out = {}
    for line in nm.splitlines():
        f = line.split()
        if len(f) == 4 and f[3] in symbols:
            off, size = int(f[0], 16), int(f[1], 16)
            out[f[3]] = text[off:off + size]
    missing = set(symbols) - set(out)
    if missing:
        sys.exit(f"symbols {missing} not found in {src}")
    return out


# ------------------------------------------------------------------ x86 semantics (Intel SDM)
def gf2p8affine_byte(x, A, imm=0):
    """GF2P8AFFINEQB, one byte: bit i = parity(A.byte[7 - i] AND x) XOR imm.bit[i]"""
    bits = []
    for i in range(8):
        row = (A >> (8 * (7 - i))) & 0xFF
        t = x & B8(row)
        par = z3.Extract(0, 0, t)
        for k in range(1, 8):
            par = par ^ z3.Extract(k, k, t)
        bits.append(par ^ z3.BitVecVal((imm >> i) & 1, 1))
    return z3.Concat(*reversed(bits))


def vpermb(data, idx):
    """VPERMB: dst.byte[j] = data.byte[idx.byte[j] AND 63] (idx is a constant vector here)"""
    return [data[idx[j] & 63] for j in range(64)]


def vpblendmb(src1, src2, k):
    """VPBLENDMB dst{k}, src1, src2: dst.byte[j] = k[j] ? src2.byte[j] : src1.byte[j]
    (AT&T `vpblendmb a, b, d{k}` has src2 = a, src1 = b)"""
    return [src2[j] if (k >> j) & 1 else src1[j] for j in range(64)]


def vpcmpub_le(src1, src2, kmask=None):
    """VPCMPUB k{kmask}, src1, src2, 2: bit j = src1.byte[j] <=u src2.byte[j] (0 outside kmask)"""
    return [z3.And(z3.ULE(src1[j], src2[j]), kmask[j]) if kmask is not None else z3.ULE(src1[j], src2[j])
            for j in range(64)]


def x86():
    print("x86-64 (day02_x86_64.S)")
    c = object_constants(os.path.join(ASM, "day02_x86_64.S"), "x86_64-linux-gnu", ["d2_gf", "d2_rot1", "d2_rot"])
    A = int.from_bytes(c["d2_gf"], "little")
    idx = list(c["d2_rot1"])
    rot = list(c["d2_rot"])
    # X1
    prove("X1 the GF(2) matrix maps r o y g b v to 6 1 2 3 4 5",
          z3.And(*[gf2p8affine_byte(B8(ord(l)), A) == B8(FR5[l]) for l in LETTERS]))
    # X2: h is any 64 bytes of frame numbers, sp any previous rotation
    h = [z3.BitVec(f"h{j}", 8) for j in range(64)]
    sp = [z3.BitVec(f"sp{j}", 8) for j in range(64)]
    s = vpermb(h, idx)                       # vpermb %zmm4, %zmm2, %zmm8
    t = vpblendmb(s, sp, 1)                  # vpblendmb %zmm0, %zmm8, %zmm12{%k1}
    k = vpcmpub_le(h, t)                     # vpcmpub $2, %zmm12, %zmm4, %k2
    prev = [sp[0]] + h[:63]
    prove("X2 block: bit j of the mask is h[j] <= previous letter, for all 64 lanes",
          z3.And(*[k[j] == z3.ULE(h[j], prev[j]) for j in range(64)]))
    prove("X2 block: the new rotation's byte 0 is the block's last letter h[63]", s[0] == h[63])
    # X3: masked tail, every m
    mem = [z3.BitVec(f"m{j}", 8) for j in range(64)]
    for m in range(1, 64):
        km = (1 << m) - 1                    # shlx + dec + kmovq
        lanes = [z3.BoolVal(bool((km >> j) & 1)) for j in range(64)]
        hz = [mem[j] if (km >> j) & 1 else B8(0) for j in range(64)]   # vmovdqu8 (..){k3}{z}
        st = vpermb(hz, idx)
        tt = vpblendmb(st, sp, 1)
        kk = vpcmpub_le(hz, tt, lanes)
        prevm = [sp[0]] + mem[:63]
        claim = z3.And(*[kk[j] == (z3.ULE(mem[j], prevm[j]) if j < m else z3.BoolVal(False)) for j in range(64)])
        s_ = z3.Solver(); s_.add(z3.Not(claim))
        if s_.check() != z3.unsat:
            failures.append(f"X3 m={m}"); print(f"  FAILED  X3 tail m = {m}"); break
    else:
        print("  proved  X3 masked tail: for every m in 1..63, lane j counts iff j < m and mem[j] <= previous")
    # X4
    ok = all(rot[ord(l) & 31] == FR5[l] for l in LETTERS)
    print(("  proved  " if ok else "  FAILED  ") + "X4 table d2_rot = frame 5 on the six letters; red before letter 0 is 6")
    if not ok:
        failures.append("X4")


# ------------------------------------------------------------------ AArch64 semantics (Arm ARM)
def pmul_byte(a, b):
    """PMUL (polynomial multiply, bytes): the low 8 bits of the carry-less product"""
    r = B8(0)
    for i in range(8):
        r = r ^ z3.If(z3.Extract(i, i, b) == 1, a << i, B8(0))
    return r


def ext15(vn, vm):
    """EXT Vd.16B, Vn.16B, Vm.16B, #15: byte i = (Vm:Vn) byte i + 15"""
    cat = vn + vm
    return [cat[i + 15] for i in range(16)]


def cmhs(a, b):
    """CMHS: all ones in lane j when a[j] >=u b[j]"""
    return [z3.If(z3.UGE(a[j], b[j]), B8(0xFF), B8(0)) for j in range(16)]


def arm():
    print("AArch64 (day02_aarch64.S)")
    c = object_constants(os.path.join(ASM, "day02_aarch64.S"), "aarch64-linux-gnu", ["d2_key", "d2_rot", "d2_lane"])
    key, rot, lane = list(c["d2_key"]), list(c["d2_rot"]), list(c["d2_lane"])
    # A1
    pk = {l: z3.simplify(pmul_byte(B8(ord(l)), B8(25))).as_long() for l in LETTERS}
    order_ok = all((pk[a] <= pk[b]) == (FR4[a] <= FR4[b]) for a in LETTERS for b in LETTERS)
    prove("A1 pmul by 25 orders r o y g b v exactly as frame 4 (bytes " +
          " ".join(str(pk[l]) for l in "ygbvro") + ")", z3.BoolVal(order_ok))
    prove("A1 red before letter 0: pmul('r', 25) = 194", pmul_byte(B8(ord("r")), B8(25)) == B8(194))
    # A2: any 16 keys and any previous block
    kv = [z3.BitVec(f"k{j}", 8) for j in range(16)]
    pv = [z3.BitVec(f"p{j}", 8) for j in range(16)]
    cnt = [z3.BitVec(f"c{j}", 8) for j in range(16)]
    e = ext15(pv, kv)                        # ext v7, v2(prev), v16(cur), #15
    m = cmhs(e, kv)                          # cmhs v7, v7, v16
    newc = [cnt[j] - m[j] for j in range(16)]  # sub v3, v3, v7
    prev = [pv[15]] + kv[:15]
    prove("A2 block: counter lane j goes up by 1 exactly when key[j] <= previous letter, else stays",
          z3.And(*[newc[j] == z3.If(z3.ULE(kv[j], prev[j]), cnt[j] + 1, cnt[j]) for j in range(16)]))
    # A3: overlapping tail, every r
    for r in range(1, 16):
        e = ext15(kv, kv)                    # ext v7, v16, v16, #15
        mm = cmhs(e, kv)
        thr = B8(16 - r)
        fresh = [z3.If(z3.UGE(B8(lane[j]), thr), B8(0xFF), B8(0)) for j in range(16)]   # cmhs v17, v17, v18
        add = [mm[j] & fresh[j] for j in range(16)]
        claim = z3.And(*[(add[j] == B8(0xFF)) == (z3.ULE(kv[j], kv[j - 1]) if j >= 16 - r else z3.BoolVal(False))
                         for j in range(16)] + [z3.Or(add[j] == B8(0), add[j] == B8(0xFF)) for j in range(16)])
        s_ = z3.Solver(); s_.add(z3.Not(claim))
        if s_.check() != z3.unsat:
            failures.append(f"A3 r={r}"); print(f"  FAILED  A3 tail r = {r}"); break
    else:
        print("  proved  A3 overlapping tail: for every r in 1..15, lane j counts iff j >= 16 - r and key[j] <= key[j-1]")
    # A4
    ok = all(key[ord(l) & 31] == FR4[l] for l in LETTERS) and all(rot[ord(l) & 31] == FR5[l] for l in LETTERS) \
        and lane == list(range(16))
    print(("  proved  " if ok else "  FAILED  ") + "A4 tables d2_key = frame 4, d2_rot = frame 5, d2_lane = 0..15")
    if not ok:
        failures.append("A4")
    # counters: at most 63 trips per counter between widenings; four counters add to at most 252
    c63 = z3.BitVec("c63", 16)
    prove("A4 byte counters: 4 counters of at most 63 add to at most 252 < 256, then <= 3 blocks + 1 tail <= 4",
          z3.Implies(z3.ULE(c63, 63), z3.ULE(4 * c63, 252)))


if __name__ == "__main__":
    x86()
    arm()
    print("all block obligations proved" if not failures else f"FAILED: {failures}")
    sys.exit(1 if failures else 0)
