/-
Day 1, run 4: the arithmetic behind v25-v29 in `day01_tricks.c`. AI-assisted (Claude), human
review required. Kernel-checked (`omega` and `decide`), standard axioms only.

* `raw_dot_bound` / `raw_dot_valid`: the udot of four bytes with weights 100, 10, 1, 0 and a zero
  accumulator is at most 28305 for any bytes (so a 28306-entry table needs no mask), and for a
  valid record "abc\n" it is 5328 + abc.
* `top16_orn`  : for counts below 64 the top key c·1024 + (1023 − v) is the 16-bit
                 `(c << 10) | ~bc` computed by `orn`, with bc = (v − 1024) mod 2¹⁶.
* `bot16_add`  : the bottom key `(c << 10) + bc` (mod 2¹⁶) is (c − 1)·1024 + v for a present ID
                 and at least 64512 for an absent one; present keys stay below 64512.
* `sat_flag`   : with the saturating shift `uqshl #10`, any count ≥ 64 makes the top key 0xFFFF,
                 and a count below 64 gives 0xFFFF only for count 63 at ID 0 (a harmless fallback).
* the order of the 16-bit keys is the order of `topKey` / `botKey` (`Day01.Pack`), so the
  selection picks the same IDs as `ins`.
-/
import Day01.Pack

namespace Day01.Pack16
open Day01.Pack

theorem raw_dot_bound (a b c : Nat) (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    100 * a + 10 * b + c ≤ 28305 := by
  have := ha; have := hb; have := hc; omega

theorem raw_dot_valid (a b c : Nat) (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9) :
    100 * (48 + a) + 10 * (48 + b) + (48 + c) = 5328 + (100 * a + 10 * b + c) := by omega

/-- bc = (v − 1024) mod 2¹⁶ -/
def bc (v : Nat) : Nat := (v + 65536 - 1024) % 65536

/-- 16-bit NOT -/
def not16 (x : Nat) : Nat := 65535 - x % 65536

theorem not_bc (v : Nat) (hv : v < 1024) : not16 (bc v) = 1023 - v := by
  unfold not16 bc; omega

/-- the `orn` result: OR of disjoint bit ranges is addition (`Nat.two_pow_add_eq_or_of_lt`) -/
theorem top16_orn {c v : Nat} (hc : c < 64) (hv : v < 1024) :
    ((c * 1024) % 65536 ||| not16 (bc v)) = topKey c v := by
  rw [not_bc v hv]
  have hm : (c * 1024) % 65536 = 2 ^ 10 * c := by omega
  rw [hm, ← Nat.two_pow_add_eq_or_of_lt (show 1023 - v < 2 ^ 10 by omega)]
  unfold topKey; omega

theorem top16_lt {c v : Nat} (hc : c < 64) (hv : v < 1024) : topKey c v < 65536 := by
  unfold topKey; omega

theorem bot16_add {c v : Nat} (hc0 : c ≠ 0) (hc : c < 64) (hv : v < 1024) :
    (c * 1024 + bc v) % 65536 = (c - 1) * 1024 + v ∧ (c - 1) * 1024 + v < 64512 := by
  unfold bc; omega

theorem bot16_absent {v : Nat} (hv : v < 1024) : 64512 ≤ (0 * 1024 + bc v) % 65536 := by
  unfold bc; omega

/-- `uqshl #10` on a 16-bit lane -/
def uqshl10 (c : Nat) : Nat := min (c * 1024) 65535

theorem sat_flag {c v : Nat} (hc : 64 ≤ c) (hv : v < 1024) :
    (uqshl10 c ||| not16 (bc v)) = 65535 := by
  have h : uqshl10 c = 65535 := by unfold uqshl10; omega
  rw [h]
  have hn : not16 (bc v) < 2 ^ 16 := by unfold not16; omega
  have hlo : 65535 ≤ 65535 ||| not16 (bc v) := Nat.left_le_or
  have hhi : 65535 ||| not16 (bc v) < 2 ^ 16 := Nat.or_lt_two_pow (by decide) hn
  omega

theorem no_sat {c : Nat} (hc : c < 64) : uqshl10 c = c * 1024 := by
  unfold uqshl10; omega

theorem flag_only_63_0 {c v : Nat} (hc : c < 64) (hv : v < 1024) (h : topKey c v = 65535) :
    c = 63 ∧ v = 0 := by
  unfold topKey at h; omega

end Day01.Pack16
