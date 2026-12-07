import Std.Tactic.BVDecide
/-!
Day 1, the x86 assembly's lane arithmetic (01/perf/day01_x86.S), one 32-bit lane = one record.
AI-assisted (Claude), human review required. Checked by `bv_decide` (SAT, LRAT proof checked by the kernel).

Per record of 4 bytes w (byte 0 first), the assembly computes
* the counter address: `vpdpbusd` of the raw bytes with WT = bytes 100, 10, 1, 0, added to the region base
  (the base is a multiple of 2^12 handled outside the lane; here the lane value alone);
* the format check: `vpsubb` of PAT = "000\n" and a running unsigned byte maximum, compared with
  LIM = 9, 9, 9, 0 at the end.
`format_iff`: the check passes exactly when the record is three digits and a newline.
`addr_eq`: then the dot product is 5328 + the ID (5328 = 111 · 48), and the ID is below 1000.
-/
namespace Day01.AsmLanes

def byte (w : BitVec 32) (i : Nat) : BitVec 8 := (w >>> (8 * i)).truncate 8

/-- vpdpbusd lane with WT = (100, 10, 1, 0): unsigned bytes times signed weights, summed to 32 bits. -/
def dot (w : BitVec 32) : BitVec 32 :=
  (byte w 0).zeroExtend 32 * 100#32 + (byte w 1).zeroExtend 32 * 10#32 + (byte w 2).zeroExtend 32

/-- vpsubb with PAT, then the unsigned per-byte comparison with LIM that ends the format check. -/
def fmtOk (w : BitVec 32) : Bool :=
  (byte w 0 - 0x30#8) ≤ 9#8 && (byte w 1 - 0x30#8) ≤ 9#8 && (byte w 2 - 0x30#8) ≤ 9#8 && (byte w 3 - 0x0a#8) ≤ 0#8

def isRecord (w : BitVec 32) : Bool :=
  0x30#8 ≤ byte w 0 && byte w 0 ≤ 0x39#8 && 0x30#8 ≤ byte w 1 && byte w 1 ≤ 0x39#8 &&
  0x30#8 ≤ byte w 2 && byte w 2 ≤ 0x39#8 && byte w 3 == 0x0a#8

def id (w : BitVec 32) : BitVec 32 :=
  (byte w 0 - 0x30#8).zeroExtend 32 * 100#32 + (byte w 1 - 0x30#8).zeroExtend 32 * 10#32 + (byte w 2 - 0x30#8).zeroExtend 32

theorem format_iff (w : BitVec 32) : fmtOk w = isRecord w := by
  simp only [fmtOk, isRecord, byte]; bv_decide

theorem addr_eq (w : BitVec 32) (h : isRecord w = true) : dot w = 5328#32 + id w ∧ id w < 1000#32 := by
  simp only [isRecord, dot, id, byte] at *; bv_decide

end Day01.AsmLanes
