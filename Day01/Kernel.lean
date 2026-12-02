/-
Day 1: the lane arithmetic of the NEON kernels in `01/perf/day01_perf.c`, proved.
AI-assisted (Claude), human review required.

Each 16-byte block holds four records "d d d \n". One `udot` lane computes, with wrap-around at
2^32, 100·b0 + 10·b1 + 1·b2 + 0·b3 + acc, where acc = 2^32 − 5328 (the bias). `uzp1` keeps the low
16 bits of each 32-bit lane, and `bic #252, lsl #8` keeps the low 10. The format check subtracts
(48, 48, 48, 10) per lane, mod 256, and requires at most (9, 9, 9, 0), accumulated as a lane-wise
running maximum.

* `laneId_record` : for every record of digits the lane is exactly the ID.
* `laneId_enc`    : the same for `encRec v` (the encoding in `Day01.Roofline`), every v < 1000.
* `digit_check`, `newline_check` : the per-lane format test accepts exactly digits / newline.
* `foldl_max_le`  : comparing the running maximum once equals checking every block.
* `bic_mask`      : clearing bits 10..15 of a 16-bit lane is reduction mod 1024.

This covers the arithmetic. That the assembly computes these lanes is checked by test (all
1000 records in all four lane positions, and differential runs), not by proof.
-/
import Day01.Roofline

namespace Day01

/-- One lane: dot product with weights (100, 10, 1, 0), bias 2^32 − 5328, 32-bit wrap, then the low
16 bits (`uzp1`), then the low 10 bits (`bic`). -/
def laneId (b0 b1 b2 b3 : Nat) : Nat :=
  ((100 * b0 + 10 * b1 + 1 * b2 + 0 * b3 + (2 ^ 32 - 5328)) % 2 ^ 32) % 2 ^ 16 % 2 ^ 10

theorem laneId_record (d0 d1 d2 : Nat) (h0 : d0 < 10) (h1 : d1 < 10) (h2 : d2 < 10) :
    laneId (48 + d0) (48 + d1) (48 + d2) 10 = 100 * d0 + 10 * d1 + d2 := by
  unfold laneId; omega

theorem laneId_enc (v : Nat) (hv : v < 1000) :
    laneId (recByte v 0) (recByte v 1) (recByte v 2) (recByte v 3) = v := by
  have e : recByte v 0 = 48 + v / 100 % 10 ∧ recByte v 1 = 48 + v / 10 % 10 ∧
      recByte v 2 = 48 + v % 10 ∧ recByte v 3 = 10 := by
    simp [recByte, encRec, List.getD_eq_getElem?_getD]
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2, laneId_record _ _ _ (by omega) (by omega) (by omega)]
  omega

/-- Digit lanes: subtract 48 mod 256, accept ≤ 9. -/
theorem digit_check (b : Nat) (hb : b < 256) : (b + 256 - 48) % 256 ≤ 9 ↔ 48 ≤ b ∧ b ≤ 57 := by
  omega

/-- Newline lanes: subtract 10 mod 256, accept ≤ 0. -/
theorem newline_check (b : Nat) (hb : b < 256) : (b + 256 - 10) % 256 ≤ 0 ↔ b = 10 := by
  omega

/-- Checking the running maximum once is the same as checking every value. -/
theorem foldl_max_le (L : Nat) : ∀ (xs : List Nat) (m : Nat),
    xs.foldl max m ≤ L ↔ m ≤ L ∧ ∀ x ∈ xs, x ≤ L
  | [], m => by simp
  | x :: xs, m => by
    rw [List.foldl_cons, foldl_max_le L xs (max m x)]
    simp only [List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h3⟩

/-- `bic v.8h, #252, lsl #8` clears bits 10..15: on a 16-bit lane that is `% 1024`. -/
theorem bic_mask (x : Nat) : x &&& 1023 = x % 1024 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 10
  simpa using this

end Day01
