/-
Day 1, part 2 on the actual puzzle input. AI-assisted (Claude), human review required.

Checked by the Lean kernel (`decide +kernel`, never the compiler-trusting variant): 585 and 889
occur once, 611 twice, and every other ID of the list at least three times. The last part is split
into ten checks of 100 IDs, like part 1.
-/
import Day01.Input
import Day01.Part2

namespace Day01

/-- Every ID in `[lo, lo + len)` other than a, b, c either does not occur or occurs ≥ t times. -/
def okRange2 (xs : List Nat) (a b c t lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 =>
    (Nat.beq (lo + len) a || Nat.beq (lo + len) b || Nat.beq (lo + len) c ||
      Nat.beq (cntN xs (lo + len)) 0 || Nat.ble t (cntN xs (lo + len))) && okRange2 xs a b c t lo len

theorem okRange2_sound {xs : List Nat} {a b c t lo : Nat} :
    ∀ {len : Nat}, okRange2 xs a b c t lo len = true →
    ∀ {v : Nat}, lo ≤ v → v < lo + len → v ∈ xs → v ≠ a → v ≠ b → v ≠ c → t ≤ cnt xs v
  | 0, _, _, h1, h2, _, _, _, _ => by omega
  | len + 1, h, v, h1, h2, hm, hva, hvb, hvc => by
    simp only [okRange2, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    obtain ⟨hv, hrest⟩ := h
    by_cases e : v = lo + len
    · subst e
      rcases hv with (((h | h) | h) | h) | h
      · exact absurd (Nat.eq_of_beq_eq_true h) hva
      · exact absurd (Nat.eq_of_beq_eq_true h) hvb
      · exact absurd (Nat.eq_of_beq_eq_true h) hvc
      · have h0 : cnt xs (lo + len) = 0 := by rw [← cntN_eq]; exact Nat.eq_of_beq_eq_true h
        have hp : 0 < cnt xs (lo + len) := List.count_pos_iff.mpr hm
        omega
      · rw [← cntN_eq]; exact h
    · exact okRange2_sound hrest h1 (by omega) hm hva hvb hvc

theorem input_cnt585 : cnt input 585 = 1 := by rw [← cntN_eq]; decide +kernel
theorem input_cnt889 : cnt input 889 = 1 := by rw [← cntN_eq]; decide +kernel
theorem input_cnt611 : cnt input 611 = 2 := by rw [← cntN_eq]; decide +kernel

theorem input2_range0 : okRange2 input 585 889 611 3 0 100 = true := by decide +kernel
theorem input2_range1 : okRange2 input 585 889 611 3 100 100 = true := by decide +kernel
theorem input2_range2 : okRange2 input 585 889 611 3 200 100 = true := by decide +kernel
theorem input2_range3 : okRange2 input 585 889 611 3 300 100 = true := by decide +kernel
theorem input2_range4 : okRange2 input 585 889 611 3 400 100 = true := by decide +kernel
theorem input2_range5 : okRange2 input 585 889 611 3 500 100 = true := by decide +kernel
theorem input2_range6 : okRange2 input 585 889 611 3 600 100 = true := by decide +kernel
theorem input2_range7 : okRange2 input 585 889 611 3 700 100 = true := by decide +kernel
theorem input2_range8 : okRange2 input 585 889 611 3 800 100 = true := by decide +kernel
theorem input2_range9 : okRange2 input 585 889 611 3 900 100 = true := by decide +kernel

/-- Kernel-checked: 585, 889 and 611 are *the* three least common IDs of the input. -/
theorem input_strict2 : StrictBot3 input 585 889 611 := by
  have m : ∀ v, 0 < cnt input v → v ∈ input := fun v h => List.count_pos_iff.mp h
  refine ⟨by decide, by decide, by decide, m _ (by rw [input_cnt585]; decide),
    m _ (by rw [input_cnt889]; decide), m _ (by rw [input_cnt611]; decide), ?_⟩
  intro v hm hva hvb hvc
  rw [input_cnt585, input_cnt889, input_cnt611]
  suffices 3 ≤ cnt input v by omega
  have hv : v < 1000 := input_bounded v hm
  have : v < 100 ∨ (100 ≤ v ∧ v < 200) ∨ (200 ≤ v ∧ v < 300) ∨ (300 ≤ v ∧ v < 400) ∨
      (400 ≤ v ∧ v < 500) ∨ (500 ≤ v ∧ v < 600) ∨ (600 ≤ v ∧ v < 700) ∨
      (700 ≤ v ∧ v < 800) ∨ (800 ≤ v ∧ v < 900) ∨ (900 ≤ v ∧ v < 1000) := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h
  · exact okRange2_sound input2_range0 (by omega) (by omega) hm hva hvb hvc
  · exact okRange2_sound input2_range1 (by omega) (by omega) hm hva hvb hvc
  · exact okRange2_sound input2_range2 (by omega) (by omega) hm hva hvb hvc
  · exact okRange2_sound input2_range3 (by omega) (by omega) hm hva hvb hvc
  · exact okRange2_sound input2_range4 (by omega) (by omega) hm hva hvb hvc
  · exact okRange2_sound input2_range5 (by omega) (by omega) hm hva hvb hvc
  · exact okRange2_sound input2_range6 (by omega) (by omega) hm hva hvb hvc
  · exact okRange2_sound input2_range7 (by omega) (by omega) hm hva hvb hvc
  · exact okRange2_sound input2_range8 (by omega) (by omega) hm hva hvb hvc
  · exact okRange2_sound input2_range9 (by omega) (by omega) hm hva hvb hvc

/-- The answer to part 2: every valid triple of least common IDs has product 317759715. -/
theorem input_answer2 : ∀ a b c, IsBot3 input a b c → a * b * c = 317759715 :=
  fun _ _ _ h => by rw [input_strict2.prod_eq h]

theorem input_bot3Distinct : answerOf (bot3Distinct input) = some 317759715 :=
  bot3Distinct_answer input input_strict2

end Day01
