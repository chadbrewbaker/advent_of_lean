/-
Advent of Code 2026, Day 5, part 2: any number of presses, on a screen of at most four digits.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

A press that would show more than four digits does nothing (`press2`). The question: the sum of the distinct
numbers reachable with any number of presses.

The reachable set is proved from a certificate, a mask m with bit v set for each reachable v:
* `reachable_le_mask`: if m has bit 0 and every v in m stays in m under every button (`Closed`), then every
  reachable number is in m;
* `mask_le_reachable`: a list of steps (v, u, i), each pressing button i on an earlier u (`certB`), shows
  that every number in m is reachable;
* `answer2_spec`: then every repeat-free list of the reachable numbers sums to the sum of m's bits.
-/
import Day05.Spec

namespace Day05

/-- A press, on a screen of at most four digits: a press that would go past 9999 does nothing. -/
def press2 (v : Nat) (b : Button) : Nat := if press v b < 10000 then press v b else v

def run2 (ps : List Button) : Nat := ps.foldl press2 0

/-- v can be shown with some sequence of presses of the buttons bs. -/
def Reachable2 (bs : List Button) (v : Nat) : Prop :=
  ∃ ps : List Button, (∀ b ∈ ps, b ∈ bs) ∧ run2 ps = v

theorem run2_append (ps : List Button) (b : Button) : run2 (ps ++ [b]) = press2 (run2 ps) b := by
  simp [run2, List.foldl_append]

theorem press2_lt {v : Nat} (h : v < 10000) (b : Button) : press2 v b < 10000 := by
  unfold press2; split <;> omega

/-! ### Every reachable number is in a closed mask -/

/-- Every v in [1000 k, 1000 k + 1000) that is in m stays in m under every button. (The check is split into
ten blocks so that the kernel checks each one separately.) -/
def chunkB (bs : List Button) (m k : Nat) : Bool :=
  (List.range' (1000 * k) 1000).all fun v => !m.testBit v || bs.all fun b => m.testBit (press2 v b)

/-- m has bit 0, and every v < 10000 in m stays in m under every button. -/
def Closed (bs : List Button) (m : Nat) : Prop := m.testBit 0 = true ∧ ∀ k < 10, chunkB bs m k = true

theorem reachable_le_mask {bs : List Button} {m : Nat} (h : Closed bs m) :
    ∀ v, Reachable2 bs v → m.testBit v = true ∧ v < 10000 := by
  obtain ⟨h0, hk⟩ := h
  have hc : ∀ v, v < 10000 → m.testBit v = false ∨ ∀ b ∈ bs, m.testBit (press2 v b) = true := by
    intro v hv
    have := hk (v / 1000) (by omega)
    simp only [chunkB, List.all_eq_true, List.mem_range'_1, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this v ⟨by omega, by omega⟩ with h | h
    · exact Or.inl h
    · exact Or.inr h
  have step : ∀ (ps : List Button) (u : Nat), (∀ b ∈ ps, b ∈ bs) → m.testBit u = true → u < 10000 →
      m.testBit (ps.foldl press2 u) = true ∧ ps.foldl press2 u < 10000 := by
    intro ps
    induction ps with
    | nil => intro u _ hb hl; exact ⟨hb, hl⟩
    | cons b ps ih =>
      intro u hps hb hl
      simp only [List.foldl_cons]
      apply ih _ (fun c hc => hps c (by simp [hc]))
      · rcases hc _ hl with h | h
        · rw [hb] at h; exact absurd h (by simp)
        · exact h b (hps b (by simp))
      · exact press2_lt hl b
  intro v ⟨ps, hps, hv⟩
  subst hv
  exact step ps 0 hps h0 (by decide)

/-! ### Every number in the mask is reachable -/

/-- Run the steps from the mask {0}: each step (v, u, i) needs u already in, and button i on u to show v.
Returns the final mask. -/
def certB (bs : List Button) : Nat → List (Nat × Nat × Nat) → Option Nat
  | acc, [] => some acc
  | acc, (v, u, i) :: rest =>
    match bs[i]? with
    | some b => if acc.testBit u && press2 u b == v then certB bs (acc ||| 1 <<< v) rest else none
    | none => none

theorem testBit_or_shift (acc v w : Nat) : (acc ||| 1 <<< v).testBit w = (acc.testBit w || decide (w = v)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul]
  by_cases h : w = v
  · subst h; rw [Nat.testBit_two_pow_self]; simp
  · rw [Nat.testBit_two_pow_of_ne (Ne.symm h)]; simp [h]

theorem certB_sound (bs : List Button) : ∀ (cert : List (Nat × Nat × Nat)) (acc m : Nat),
    (∀ w, acc.testBit w = true → Reachable2 bs w) → certB bs acc cert = some m →
    ∀ w, m.testBit w = true → Reachable2 bs w
  | [], acc, m, h, hc => by simp only [certB, Option.some.injEq] at hc; subst hc; exact h
  | (v, u, i) :: rest, acc, m, h, hc => by
    simp only [certB] at hc
    split at hc
    · rename_i b hb
      split at hc
      · rename_i hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨hu, hv⟩ := hok
        refine certB_sound bs rest _ m (fun w hw => ?_) hc
        rw [testBit_or_shift] at hw
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with hw | rfl
        · exact h w hw
        · obtain ⟨ps, hps, hrun⟩ := h u hu
          refine ⟨ps ++ [b], fun c hc => ?_, by rw [run2_append, hrun, hv]⟩
          rcases List.mem_append.1 hc with hc | hc
          · exact hps c hc
          · simp at hc; subst hc; exact List.mem_of_getElem? hb
      · simp at hc
    · simp at hc

theorem mask_le_reachable {bs : List Button} {cert : List (Nat × Nat × Nat)} {m : Nat}
    (hc : certB bs 1 cert = some m) : ∀ w, m.testBit w = true → Reachable2 bs w :=
  certB_sound bs cert 1 m (fun w hw => by
    have : w = 0 := by
      apply Classical.byContradiction; intro hne
      rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow_of_ne (Ne.symm hne)] at hw
      simp at hw
    subst this; exact ⟨[], by simp, rfl⟩) hc

/-! ### The answer -/

/-- The numbers of a mask below 10000. -/
def maskList (m : Nat) : List Nat := (List.range 10000).filter fun v => m.testBit v

theorem mask_set {bs : List Button} {cert : List (Nat × Nat × Nat)} {m : Nat}
    (hcl : Closed bs m) (hc : certB bs 1 cert = some m) (v : Nat) :
    Reachable2 bs v ↔ v ∈ maskList m := by
  simp only [maskList, List.mem_filter, List.mem_range]
  constructor
  · intro h; have := reachable_le_mask hcl v h; exact ⟨this.2, this.1⟩
  · intro ⟨_, h⟩; exact mask_le_reachable hc v h

/-- Every repeat-free list of the reachable numbers sums to the sum of the mask's numbers. -/
theorem answer2_spec {bs : List Button} {cert : List (Nat × Nat × Nat)} {m : Nat}
    (hcl : Closed bs m) (hc : certB bs 1 cert = some m)
    (l : List Nat) (hl : l.Nodup) (hm : ∀ v, v ∈ l ↔ Reachable2 bs v) : l.sum = (maskList m).sum := by
  have hnd : (maskList m).Nodup := (List.nodup_range).filter _
  have hp : l.Perm (maskList m) := List.perm_iff_count.2 fun v => by
    rw [hl.count, hnd.count]
    have : v ∈ l ↔ v ∈ maskList m := by rw [hm, mask_set hcl hc]
    by_cases h : v ∈ l
    · simp [h, this.1 h]
    · simp [h, mt this.2 h]
  exact hp.sum_nat

end Day05
