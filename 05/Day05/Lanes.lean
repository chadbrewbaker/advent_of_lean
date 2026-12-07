import Std.Tactic.BVDecide
/-!
Day 5, the x86 assembly's lane formulas (05/asm/day05_x86_64.S), one 16-bit lane = one screen v ≤ 9999.
AI-assisted (Claude), human review required. Checked by `bv_decide` (SAT, LRAT proof checked by the kernel).

* `oct_c`: [oct] as the C code writes it is the octal digits of v read as a decimal number, for v < 4096.
* `oct_eq`: [oct] as the assembly now computes it, v + ((v >> 2) & 14) + 36·((v >> 6) & 7) + 488·(v >> 9),
  is the octal digits of v read as a decimal number, for v < 4096.
* `oct_changed`: its change mask, (v − 8) <u 4088, holds exactly when 8 ≤ v < 4096 (the press changes v).
* `bksp_eq`: [bksp] = v / 10 is one `vpmulhuw` by 6554 for every v ≤ 9999.
-/
namespace Day05.Lanes

def octDec (v : BitVec 16) : BitVec 16 :=
  ((v >>> 9) &&& 7#16) * 1000#16 + ((v >>> 6) &&& 7#16) * 100#16 + ((v >>> 3) &&& 7#16) * 10#16 + (v &&& 7#16)

def octAsm (v : BitVec 16) : BitVec 16 :=
  v + ((v >>> 2) &&& 14#16) + ((v >>> 6) &&& 7#16) * 36#16 + (v >>> 9) * 488#16

/-- The form in 05/perf/day05_fast.c (part 1's integer presses and the NEON / AVX-512 C kernels). -/
theorem oct_c (v : BitVec 16) (h : v < 4096#16) :
    v + 2#16 * ((v >>> 3) &&& 7#16) + 36#16 * ((v >>> 6) &&& 7#16) + 488#16 * ((v >>> 9) &&& 7#16) = octDec v := by
  simp only [octDec]; bv_decide

theorem oct_eq (v : BitVec 16) (h : v < 4096#16) : octAsm v = octDec v := by
  simp only [octAsm, octDec]; bv_decide

theorem oct_changed (v : BitVec 16) (h : v < 4096#16) : (v - 8#16 < 4088#16) = (octDec v != v) := by
  simp only [octDec]; bv_decide

def mulhu (a b : BitVec 16) : BitVec 16 := ((a.zeroExtend 32 * b.zeroExtend 32) >>> 16).truncate 16

theorem bksp_eq (v : BitVec 16) (h : v ≤ 9999#16) : mulhu v 6554#16 = v / 10#16 := by
  simp only [mulhu]; bv_decide

end Day05.Lanes
