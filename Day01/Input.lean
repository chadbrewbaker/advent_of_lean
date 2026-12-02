/-
Day 1 on the actual puzzle input. AI-assisted (Claude), human review required.

Everything here is checked by the Lean kernel (`decide +kernel`, never the compiler-trusting variant, so the
compiler is not trusted). The kernel is slow on a 1970-element list, so the "every other ID
occurs at most 5 times" part is split into ten checks of 100 IDs each, combined by
`okRange_sound`.
-/
import Day01.Algo
import Day01.InputData

namespace Day01

/-- Counting with `Nat.beq`, which the kernel evaluates natively. -/
def cntN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, v => if Nat.beq x v then cntN xs v + 1 else cntN xs v

theorem cntN_eq (v : Nat) : ∀ xs : List Nat, cntN xs v = cnt xs v
  | [] => rfl
  | x :: xs => by
    simp only [cntN, cnt, List.count_cons, beq_iff_eq]
    rw [cntN_eq v xs]; split <;> simp_all [cnt]

/-- Every ID in `[lo, lo + len)` other than a, b, c occurs at most `t` times. -/
def okRange (xs : List Nat) (a b c t lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 =>
    (Nat.beq (lo + len) a || Nat.beq (lo + len) b || Nat.beq (lo + len) c ||
      Nat.ble (cntN xs (lo + len)) t) && okRange xs a b c t lo len

theorem okRange_sound {xs : List Nat} {a b c t lo : Nat} :
    ∀ {len : Nat}, okRange xs a b c t lo len = true →
    ∀ {v : Nat}, lo ≤ v → v < lo + len → v ≠ a → v ≠ b → v ≠ c → cnt xs v ≤ t
  | 0, _, _, h1, h2, _, _, _ => by omega
  | len + 1, h, v, h1, h2, hva, hvb, hvc => by
    simp only [okRange, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    obtain ⟨hv, hrest⟩ := h
    by_cases e : v = lo + len
    · subst e
      rcases hv with ((h | h) | h) | h
      · exact absurd (Nat.eq_of_beq_eq_true h) hva
      · exact absurd (Nat.eq_of_beq_eq_true h) hvb
      · exact absurd (Nat.eq_of_beq_eq_true h) hvc
      · rw [← cntN_eq]; exact h
    · exact okRange_sound hrest h1 (by omega) hva hvb hvc

theorem input_bounded : Bounded 1000 input := by
  intro v hv
  have h : input.all (· < 1000) = true := by decide +kernel
  simp [List.all_eq_true] at h; exact h v hv

theorem input_cnt514 : cnt input 514 = 7 := by rw [← cntN_eq]; decide +kernel
theorem input_cnt551 : cnt input 551 = 6 := by rw [← cntN_eq]; decide +kernel
theorem input_cnt181 : cnt input 181 = 6 := by rw [← cntN_eq]; decide +kernel

theorem input_range0 : okRange input 514 551 181 5 0 100 = true := by decide +kernel
theorem input_range1 : okRange input 514 551 181 5 100 100 = true := by decide +kernel
theorem input_range2 : okRange input 514 551 181 5 200 100 = true := by decide +kernel
theorem input_range3 : okRange input 514 551 181 5 300 100 = true := by decide +kernel
theorem input_range4 : okRange input 514 551 181 5 400 100 = true := by decide +kernel
theorem input_range5 : okRange input 514 551 181 5 500 100 = true := by decide +kernel
theorem input_range6 : okRange input 514 551 181 5 600 100 = true := by decide +kernel
theorem input_range7 : okRange input 514 551 181 5 700 100 = true := by decide +kernel
theorem input_range8 : okRange input 514 551 181 5 800 100 = true := by decide +kernel
theorem input_range9 : okRange input 514 551 181 5 900 100 = true := by decide +kernel

/-- Kernel-checked: 514, 551 and 181 are *the* three most common IDs of the input
(514 occurs 7 times, 551 and 181 six times each, every other ID at most 5 times). -/
theorem input_strict : StrictTop3 input 514 551 181 := by
  have m : ∀ v, 0 < cnt input v → v ∈ input := fun v h => List.count_pos_iff.mp h
  refine ⟨by decide, by decide, by decide, m _ (by rw [input_cnt514]; decide),
    m _ (by rw [input_cnt551]; decide), m _ (by rw [input_cnt181]; decide), ?_⟩
  intro v hva hvb hvc
  rw [input_cnt514, input_cnt551, input_cnt181]
  suffices cnt input v ≤ 5 by omega
  by_cases hv : v < 1000
  · have : v < 100 ∨ (100 ≤ v ∧ v < 200) ∨ (200 ≤ v ∧ v < 300) ∨ (300 ≤ v ∧ v < 400) ∨
        (400 ≤ v ∧ v < 500) ∨ (500 ≤ v ∧ v < 600) ∨ (600 ≤ v ∧ v < 700) ∨
        (700 ≤ v ∧ v < 800) ∨ (800 ≤ v ∧ v < 900) ∨ (900 ≤ v ∧ v < 1000) := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h
    · exact okRange_sound input_range0 (by omega) (by omega) hva hvb hvc
    · exact okRange_sound input_range1 (by omega) (by omega) hva hvb hvc
    · exact okRange_sound input_range2 (by omega) (by omega) hva hvb hvc
    · exact okRange_sound input_range3 (by omega) (by omega) hva hvb hvc
    · exact okRange_sound input_range4 (by omega) (by omega) hva hvb hvc
    · exact okRange_sound input_range5 (by omega) (by omega) hva hvb hvc
    · exact okRange_sound input_range6 (by omega) (by omega) hva hvb hvc
    · exact okRange_sound input_range7 (by omega) (by omega) hva hvb hvc
    · exact okRange_sound input_range8 (by omega) (by omega) hva hvb hvc
    · exact okRange_sound input_range9 (by omega) (by omega) hva hvb hvc
  · have : v ∉ input := fun h => hv (input_bounded v h)
    simp [cnt, List.count_eq_zero.mpr this]

/-- The answer to part 1: every qualifying triple has product 51261734. -/
theorem input_answer : ∀ a b c, IsTop3 input a b c → a * b * c = 51261734 :=
  fun _ _ _ h => by rw [input_strict.prod_eq h]

/-- Both verified algorithms return it. -/
theorem input_solveHist : answerOf (solveHist 1000 input) = some 51261734 :=
  solveHist_answer 1000 input input_bounded input_strict

theorem input_solveDistinct : answerOf (solveDistinct input) = some 51261734 :=
  solveDistinct_answer input input_strict

end Day01
