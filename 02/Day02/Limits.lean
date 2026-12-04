/-
Day 2: why a NEON block cannot count laps with fewer steps of certain shapes.
AI-assisted (Claude), human review required.

A block hands each lane a previous letter p and a current letter c (color indices 0..5) and adds
an amount `C p c` to a lane counter. Summed over a program, the counters determine the laps exactly
when

    C p c = a · lap p c + G c − G p + e      for all p, c,  with a ≠ 0         (`Counts C a`)

because the `G` terms cancel along the program (`lanes.py` tests the same condition). The number
of laps does not depend on where the cycle is numbered from: `lap_rotation` shows the lap
indicator of the orange-first numbering (`Fast.rot`) differs from the red-first one only by such
`G` terms.

* `symmetric_no` : an amount symmetric in the two letters cannot count laps. So no instruction
                   that treats its two inputs alike (uaba, mla, udot, uabd, umin, add, eor, ...)
                   can do it when both inputs carry the same map, as `ext` provides.
* `separable_no` : an amount that splits as (part from c) + (part from p) cannot count laps. This
                   rules out bsl with a constant mask, sli and sri (they place bits of the two
                   letters side by side) followed by any shift-and-add accumulate.
* `product_no`   : an amount u c · v p (exact products: umlal, udot, sdot, usdot) cannot count
                   laps, whatever the maps u and v.
* `rows_distinct`: if two previous letters give the same amounts for every current letter, the
                   amounts cannot count laps; so the step must tell all six letters apart.
The absolute difference |u c − v p| (uaba, saba) with two different maps is ruled out by Z3
(`superopt/twoinput.py`, outside this repo), and 8-bit wrapping products (mla, mls) with small enough amounts
by enumeration (README).
-/
import Day02.Fast

namespace Day02.Limits

/-- The lap indicator, red-first numbering: moving from p to c costs a lap iff c ≤ p. -/
def lap (p c : Nat) : Int := if c ≤ p then 1 else 0

/-- `C` counts laps with scale `a`. -/
def Counts (C : Nat → Nat → Int) (a : Int) : Prop :=
  ∃ (G : Nat → Int) (e : Int), ∀ p c, p < 6 → c < 6 → C p c = a * lap p c + G c - G p + e

/-- Numbering the cycle from orange instead changes the lap indicator only by telescoping terms. -/
theorem lap_rotation : Counts (fun p c => if rotN c ≤ rotN p then 1 else 0) 1 := by
  refine ⟨fun i => if i = 0 then -1 else 0, 0, ?_⟩
  have key : ∀ p, p < 6 → ∀ c, c < 6 → (if rotN c ≤ rotN p then (1 : Int) else 0) =
      1 * lap p c + (if c = 0 then -1 else 0) - (if p = 0 then -1 else 0) + 0 := by decide
  exact fun p c hp hc => key p hp c hc

theorem symmetric_no (C : Nat → Nat → Int) (a : Int)
    (hs : ∀ p c, p < 6 → c < 6 → C p c = C c p) (h : Counts C a) : a = 0 := by
  obtain ⟨G, e, hG⟩ := h
  have h10 := hG 1 0 (by decide) (by decide)
  have h01 := hG 0 1 (by decide) (by decide)
  have h20 := hG 2 0 (by decide) (by decide)
  have h02 := hG 0 2 (by decide) (by decide)
  have h21 := hG 2 1 (by decide) (by decide)
  have h12 := hG 1 2 (by decide) (by decide)
  have s1 := hs 1 0 (by decide) (by decide)
  have s2 := hs 2 0 (by decide) (by decide)
  have s3 := hs 2 1 (by decide) (by decide)
  simp only [lap] at h10 h01 h20 h02 h21 h12
  simp at h10 h01 h20 h02 h21 h12
  omega

theorem separable_no (C : Nat → Nat → Int) (a : Int) (A B : Nat → Int)
    (hsep : ∀ p c, p < 6 → c < 6 → C p c = A c + B p) (h : Counts C a) : a = 0 := by
  obtain ⟨G, e, hG⟩ := h
  have h00 := hG 0 0 (by decide) (by decide)
  have h10 := hG 1 0 (by decide) (by decide)
  have h01 := hG 0 1 (by decide) (by decide)
  have h11 := hG 1 1 (by decide) (by decide)
  have s00 := hsep 0 0 (by decide) (by decide)
  have s10 := hsep 1 0 (by decide) (by decide)
  have s01 := hsep 0 1 (by decide) (by decide)
  have s11 := hsep 1 1 (by decide) (by decide)
  simp only [lap] at h00 h10 h01 h11
  simp at h00 h10 h01 h11
  omega

/-- The 2 × 2 second difference of the amounts over previous letters p, p' and current letters
c, c' is a times that of the lap indicator. -/
theorem second_difference {C : Nat → Nat → Int} {a : Int} (h : Counts C a) (p p' c c' : Nat)
    (hp : p < 6) (hp' : p' < 6) (hc : c < 6) (hc' : c' < 6) :
    C p c - C p' c - C p c' + C p' c' = a * (lap p c - lap p' c - lap p c' + lap p' c') := by
  obtain ⟨G, e, hG⟩ := h
  rw [hG p c hp hc, hG p' c hp' hc, hG p c' hp hc', hG p' c' hp' hc', Int.mul_add, Int.mul_sub,
    Int.mul_sub]
  omega

theorem product_no (C : Nat → Nat → Int) (a : Int) (u v : Nat → Int)
    (hprod : ∀ p c, p < 6 → c < 6 → C p c = u c * v p) (h : Counts C a) : a = 0 := by
  have d1 := second_difference h 0 1 0 1 (by decide) (by decide) (by decide) (by decide)
  have d2 := second_difference h 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have d3 := second_difference h 2 3 2 3 (by decide) (by decide) (by decide) (by decide)
  simp only [lap] at d1 d2 d3
  simp at d1 d2 d3
  rw [hprod 0 0 (by decide) (by decide), hprod 1 0 (by decide) (by decide),
    hprod 0 1 (by decide) (by decide), hprod 1 1 (by decide) (by decide)] at d1
  rw [hprod 0 2 (by decide) (by decide), hprod 1 2 (by decide) (by decide),
    hprod 0 3 (by decide) (by decide), hprod 1 3 (by decide) (by decide)] at d2
  rw [hprod 2 2 (by decide) (by decide), hprod 3 2 (by decide) (by decide),
    hprod 2 3 (by decide) (by decide), hprod 3 3 (by decide) (by decide)] at d3
  have f1 : (u 0 - u 1) * (v 0 - v 1) = a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have f2 : (u 2 - u 3) * (v 0 - v 1) = 0 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have f3 : (u 2 - u 3) * (v 2 - v 3) = a := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  apply Classical.byContradiction
  intro ha
  have hv : v 0 - v 1 ≠ 0 := by
    intro hz
    rw [hz, Int.mul_zero] at f1
    exact ha f1.symm
  rcases Int.mul_eq_zero.1 f2 with hu | hv'
  · rw [hu, Int.zero_mul] at f3
    exact ha f3.symm
  · exact hv hv'

theorem rows_distinct (C : Nat → Nat → Int) (a : Int) (p p' : Nat) (hp : p < 6) (hp' : p' < 6)
    (hne : p ≠ p') (hrow : ∀ c, c < 6 → C p c = C p' c) (h : Counts C a) : a = 0 := by
  obtain ⟨G, e, hG⟩ := h
  have e0 := hG p 0 hp (by decide)
  have e0' := hG p' 0 hp' (by decide)
  have r0 := hrow 0 (by decide)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have e1 := hG p p' hp hp'
    have e1' := hG p' p' hp' hp'
    have r1 := hrow p' hp'
    simp only [lap, Nat.zero_le, if_true, Nat.le_refl, show ¬ p' ≤ p by omega, if_false]
      at e0 e0' e1 e1'
    omega
  · have e1 := hG p p hp hp
    have e1' := hG p' p hp' hp
    have r1 := hrow p hp
    simp only [lap, Nat.zero_le, if_true, Nat.le_refl, show ¬ p ≤ p' by omega, if_false]
      at e0 e0' e1 e1'
    omega

end Day02.Limits
