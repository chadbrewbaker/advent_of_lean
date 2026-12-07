import Std.Tactic.BVDecide

/-
Day 6 window -> its digit bytes as values (bytes above the last non-digit), 0 elsewhere.
Written with costkit synth's Lean emitter. AI-assisted (Claude), human review required.

digits512 in 06/perf/day06_fast.c, one 32-bit lane (vpaddb, vpandnd, vplzcntd, vpsrlvd, then one vpternlogd = xor and and-not),
checked by `bv_decide` on every window of the domain (bytes: digits, '-', ',', newline, space, 0):
    t0 = addb(w, 0x50505050)
    t1 = andn(0x80808080, t0)
    t2 = lzcnt(t1)
    t3 = shr(0xffffffff, t2)
    t4 = xor(w, 0x30303030)
    t5 = andn(t4, t3)
-/
namespace Day06.Lanes


def isDig (b : BitVec 8) : Bool := 0x30#8 ≤ b && b ≤ 0x39#8
def inDom (b : BitVec 8) : Bool := isDig b || b == 0x2d#8 || b == 0x2c#8 || b == 0x0a#8 || b == 0x20#8 || b == 0#8
def byte (w : BitVec 32) (i : Nat) : BitVec 8 := (w >>> (8 * i)).truncate 8

/-- Count of leading zeros, written as a chain of tests (so `bv_decide` can bit-blast it). -/
def clz (x : BitVec 32) : BitVec 32 :=
  if x.getLsbD 31 then 0#32 else if x.getLsbD 30 then 1#32 else if x.getLsbD 29 then 2#32 else if x.getLsbD 28 then 3#32 else if x.getLsbD 27 then 4#32 else if x.getLsbD 26 then 5#32 else if x.getLsbD 25 then 6#32 else if x.getLsbD 24 then 7#32 else if x.getLsbD 23 then 8#32 else if x.getLsbD 22 then 9#32 else if x.getLsbD 21 then 10#32 else if x.getLsbD 20 then 11#32 else if x.getLsbD 19 then 12#32 else if x.getLsbD 18 then 13#32 else if x.getLsbD 17 then 14#32 else if x.getLsbD 16 then 15#32 else if x.getLsbD 15 then 16#32 else if x.getLsbD 14 then 17#32 else if x.getLsbD 13 then 18#32 else if x.getLsbD 12 then 19#32 else if x.getLsbD 11 then 20#32 else if x.getLsbD 10 then 21#32 else if x.getLsbD 9 then 22#32 else if x.getLsbD 8 then 23#32 else if x.getLsbD 7 then 24#32 else if x.getLsbD 6 then 25#32 else if x.getLsbD 5 then 26#32 else if x.getLsbD 4 then 27#32 else if x.getLsbD 3 then 28#32 else if x.getLsbD 2 then 29#32 else if x.getLsbD 1 then 30#32 else if x.getLsbD 0 then 31#32 else 32#32


def spec (w : BitVec 32) : BitVec 32 :=
  let k3 := isDig (byte w 3)
  let k2 := k3 && isDig (byte w 2)
  let k1 := k2 && isDig (byte w 1)
  let k0 := k1 && isDig (byte w 0)
  let v (k : Bool) (i : Nat) : BitVec 32 := if k then ((byte w i - 0x30#8).zeroExtend 32) <<< (8 * i) else 0#32
  v k3 3 ||| v k2 2 ||| v k1 1 ||| v k0 0

def prog (w : BitVec 32) : BitVec 32 :=
  let t0 := ((((w >>> 0).truncate 8 + (1347440720#32 >>> 0).truncate 8).zeroExtend 32 <<< 0) ||| (((w >>> 8).truncate 8 + (1347440720#32 >>> 8).truncate 8).zeroExtend 32 <<< 8) ||| (((w >>> 16).truncate 8 + (1347440720#32 >>> 16).truncate 8).zeroExtend 32 <<< 16) ||| (((w >>> 24).truncate 8 + (1347440720#32 >>> 24).truncate 8).zeroExtend 32 <<< 24))
  let t1 := (2155905152#32 &&& ~~~t0)
  let t2 := (clz t1)
  let t3 := (4294967295#32 >>> t2)
  let t4 := (w ^^^ 808464432#32)
  let t5 := (t4 &&& ~~~t3)
  t5

theorem prog_eq_spec (w : BitVec 32)
    (h : inDom (byte w 0) && inDom (byte w 1) && inDom (byte w 2) && inDom (byte w 3)) :
    prog w = spec w := by
  simp only [prog, spec, byte, isDig, inDom, clz] at *
  bv_decide

end Day06.Lanes
