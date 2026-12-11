/-
Day 1, run 3: the Lemire/Muła SWAR record parser and the synthesized mask rewrite used by
`day01_tricks.c` (v22-v24). AI-assisted (Claude), human review required.

Proved with `bv_decide` (bit-blasting to SAT; the kernel checks the LRAT certificate), over all
64-bit / 32-bit values:

* `swar_valid`  : the format check `(X + A) ||| (X − B) ||| X` has no byte with bit 7 set exactly
                  when the 8 bytes are "ddd\nddd\n" (digits and newlines in place).
* `swar_ids`    : on such a word, the two multiply-mask-multiply steps give both record IDs
                  100a + 10b + c and 100d + 10e + f.
* `swar_ids_lt` : for any word, the extracted indices stay below 1024 (memory safety).
* `fold_mask`   : the rewrite found by `tools/vsynth.py`: with the table offset folded into the
                  udot accumulator, one `and` with 2047 gives the same index as the original
                  `(d &&& 1023) + off` on every valid record, and never leaves the 2048-entry arena.
* `fold_umin`   : the same with `umin` against a shared constant, for 4 tables (arena 4096).
* `fold_mask_nat`: `fold_mask` again, over natural numbers with the 32-bit wrap made explicit,
                  proved by `omega` alone (kernel-checked, standard axioms only).

Trust note: in this Lean version `bv_decide` checks its LRAT certificate with compiled code, so
`swar_valid`, `swar_ids`, `swar_ids_lt` and `fold_mask` also depend on an axiom of the form
`…._native.bv_decide.ax_…` (the same trust class as `native_decide`, which the rest of the
project avoids). `fold_mask_nat` and `fold_umin` do not. The SWAR theorems are additionally
cross-checked by an exhaustive C test (`01/perf/swar_check.c`: all 10^6 valid record pairs, and
the format check on 10^8 random and near-valid words and every one-byte corruption of 4000 valid words).
-/
import Std.Tactic.BVDecide

namespace Day01.Swar

def A : BitVec 64 := 0x7546464675464646
def B : BitVec 64 := 0x0A3030300A303030
def H : BitVec 64 := 0x8080808080808080

def byte (X : BitVec 64) (i : Nat) : BitVec 64 := (X >>> (8 * i)) &&& 0xFF

def isDigit (b : BitVec 64) : Prop := 0x30 ≤ b ∧ b ≤ 0x39

/-- the 8 bytes are two fixed-width records: digit, digit, digit, newline, twice -/
def validW (X : BitVec 64) : Prop :=
  isDigit (byte X 0) ∧ isDigit (byte X 1) ∧ isDigit (byte X 2) ∧ byte X 3 = 0x0A ∧
  isDigit (byte X 4) ∧ isDigit (byte X 5) ∧ isDigit (byte X 6) ∧ byte X 7 = 0x0A

def bad (X : BitVec 64) : BitVec 64 := ((X + A) ||| (X - B) ||| X) &&& H

theorem swar_valid (X : BitVec 64) : bad X = 0 ↔ validW X := by
  unfold bad validW isDigit byte A B H
  bv_decide

/-- the format check without its `||| X` (found by `santa swar --prune`): a byte with bit 7 set already
sets bit 7 of the sum or of the difference, so the third term never adds a flag. `day01_tricks.c` uses this. -/
def bad2 (X : BitVec 64) : BitVec 64 := ((X + A) ||| (X - B)) &&& H

theorem swar_valid_short (X : BitVec 64) : bad2 X = 0 ↔ validW X := by
  unfold bad2 validW isDigit byte A B H
  bv_decide

/-- the SWAR parse of `day01_tricks.c` (`SWAR_IDS`) -/
def swarZ (X : BitVec 64) : BitVec 64 := (((X - B) * 0x0A01) &&& 0x00FF00FF00FF00FF) * 0x640001
def id0 (X : BitVec 64) : BitVec 64 := (swarZ X >>> 16) &&& 1023
def id1 (X : BitVec 64) : BitVec 64 := (swarZ X >>> 48) &&& 1023

theorem swar_ids (X : BitVec 64) (h : validW X) :
    id0 X = 100 * (byte X 0 - 0x30) + 10 * (byte X 1 - 0x30) + (byte X 2 - 0x30) ∧
    id1 X = 100 * (byte X 4 - 0x30) + 10 * (byte X 5 - 0x30) + (byte X 6 - 0x30) := by
  unfold validW isDigit at h
  unfold id0 id1 swarZ byte B at *
  bv_decide

theorem swar_ids_lt (X : BitVec 64) : id0 X < 1024 ∧ id1 X < 1024 := by
  unfold id0 id1
  bv_decide

/-- v22: `d` is the udot lane (the record's value minus nothing: the bias is in the accumulator);
for lanes with offset 0 or 1024 the original computes `(d &&& 1023) + off`, the rewrite
`(d + off) &&& 2047` (the offset folded into the accumulator). -/
theorem fold_mask (d off : BitVec 32) (hoff : off = 0 ∨ off = 1024) :
    (d ≤ 999 → (d + off) &&& 2047 = (d &&& 1023) + off) ∧ (d + off) &&& 2047 < 2048 := by
  bv_decide

/-- the `umin` form, for 4 tables of 1024 entries: one shared constant 4095 -/
theorem fold_umin (d off : Nat) (hd : d ≤ 999) (hoff : off ≤ 3072) (x : Nat) :
    min (d + off) 4095 = d + off ∧ min x 4095 < 4096 := by
  omega

/-- `fold_mask` with the 32-bit wrap explicit, kernel-checked: `d` is the udot lane as a number
below 2³², `(d + off) % 2³²` the lane after folding the offset into the accumulator. -/
theorem fold_mask_nat (d off : Nat) (hoff : off = 0 ∨ off = 1024) :
    (d ≤ 999 → ((d + off) % 2 ^ 32) &&& 2047 = (d &&& 1023) + off) ∧
      ((d + off) % 2 ^ 32) &&& 2047 < 2048 := by
  have h11 : ∀ x : Nat, x &&& 2047 = x % 2048 := fun x => by
    have := Nat.and_two_pow_sub_one_eq_mod x 11; simpa using this
  have h10 : ∀ x : Nat, x &&& 1023 = x % 1024 := fun x => by
    have := Nat.and_two_pow_sub_one_eq_mod x 10; simpa using this
  rw [h11, h10]
  omega

end Day01.Swar
