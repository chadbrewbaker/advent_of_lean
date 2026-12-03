/-
Advent of Code 2026, Day 1 ("Dusty Shed"): the specification and its combinatorics.
AI-assisted (Claude), human review required.

The input is a list of container IDs. The puzzle asks for the product of the three IDs that
appear most often. The statement does not say how ties are broken, so this file makes the
condition under which the answer is determined explicit:

* `IsTop3 xs a b c`     : a, b, c are distinct IDs of the list and no other ID occurs more
                          often than any of them (ties allowed: several triples may qualify).
* `StrictTop3 xs a b c` : the same, with every other ID occurring strictly less often.

Main results
* `StrictTop3.unique`        : under the strict condition every qualifying triple is the same
                               set of IDs, so the product is determined (`StrictTop3.prod_eq`).
* `IsTop3.swap_of_not_strict`: if a qualifying triple is not strict, another qualifying triple
                               with a different set of IDs exists -- the strict gap is exactly
                               the condition under which the puzzle has one answer.
* `sum_count_range`          : the counts of all IDs below M add up to the length of the list.
* `pigeonhole`               : at most n / k IDs can occur k or more times.
* `example_answer`           : the worked example, checked by the kernel.
-/

namespace Day01

/-- How often `v` occurs in `xs`. -/
abbrev cnt (xs : List Nat) (v : Nat) : Nat := xs.count v

/-- `a`, `b`, `c` are three most common IDs of `xs` (ties allowed). -/
structure IsTop3 (xs : List Nat) (a b c : Nat) : Prop where
  ne_ab : a ≠ b
  ne_ac : a ≠ c
  ne_bc : b ≠ c
  mem_a : a ∈ xs
  mem_b : b ∈ xs
  mem_c : c ∈ xs
  dom : ∀ v, v ≠ a → v ≠ b → v ≠ c →
    cnt xs v ≤ cnt xs a ∧ cnt xs v ≤ cnt xs b ∧ cnt xs v ≤ cnt xs c

/-- `a`, `b`, `c` are *the* three most common IDs: every other ID is strictly less common. -/
structure StrictTop3 (xs : List Nat) (a b c : Nat) : Prop where
  ne_ab : a ≠ b
  ne_ac : a ≠ c
  ne_bc : b ≠ c
  mem_a : a ∈ xs
  mem_b : b ∈ xs
  mem_c : c ∈ xs
  dom : ∀ v, v ≠ a → v ≠ b → v ≠ c →
    cnt xs v < cnt xs a ∧ cnt xs v < cnt xs b ∧ cnt xs v < cnt xs c

theorem StrictTop3.toIsTop3 {xs : List Nat} {a b c : Nat} (h : StrictTop3 xs a b c) :
    IsTop3 xs a b c :=
  ⟨h.ne_ab, h.ne_ac, h.ne_bc, h.mem_a, h.mem_b, h.mem_c, fun v h1 h2 h3 => by
    have := h.dom v h1 h2 h3; omega⟩

/-- Under the strict condition, any qualifying triple consists of the same three IDs. -/
theorem StrictTop3.unique {xs : List Nat} {a b c a' b' c' : Nat}
    (h : StrictTop3 xs a b c) (h' : IsTop3 xs a' b' c') :
    ∀ v, (v = a' ∨ v = b' ∨ v = c') ↔ (v = a ∨ v = b ∨ v = c) := by
  -- every member of the primed triple is one of a, b, c
  have inS : ∀ u, (u = a' ∨ u = b' ∨ u = c') → (u = a ∨ u = b ∨ u = c) := by
    intro u hu
    refine Classical.byContradiction fun hn => ?_
    have hna : u ≠ a := fun e => hn (Or.inl e)
    have hnb : u ≠ b := fun e => hn (Or.inr (Or.inl e))
    have hnc : u ≠ c := fun e => hn (Or.inr (Or.inr e))
    have hs := h.dom u hna hnb hnc
    -- one of a, b, c lies outside the primed triple (four distinct values, three slots)
    have hcnt : cnt xs u ≥ cnt xs a' ∨ cnt xs u ≥ cnt xs b' ∨ cnt xs u ≥ cnt xs c' := by
      rcases hu with rfl | rfl | rfl <;> omega
    have key : ∀ w, (w = a ∨ w = b ∨ w = c) → ¬(w = a' ∨ w = b' ∨ w = c') →
        cnt xs w ≤ cnt xs a' ∧ cnt xs w ≤ cnt xs b' ∧ cnt xs w ≤ cnt xs c' := by
      intro w _ hw
      exact h'.dom w (fun e => hw (Or.inl e)) (fun e => hw (Or.inr (Or.inl e)))
        (fun e => hw (Or.inr (Or.inr e)))
    have hab := h.ne_ab; have hac := h.ne_ac; have hbc := h.ne_bc
    have hab' := h'.ne_ab; have hac' := h'.ne_ac; have hbc' := h'.ne_bc
    by_cases ha : (a = a' ∨ a = b' ∨ a = c')
    · by_cases hb : (b = a' ∨ b = b' ∨ b = c')
      · by_cases hc : (c = a' ∨ c = b' ∨ c = c')
        · -- a, b, c fill the three primed slots, so u (a primed member) is one of them
          rcases hu with rfl | rfl | rfl <;>
            rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
            rcases hc with hc | hc | hc <;> subst_vars <;> simp_all
        · have := key c (Or.inr (Or.inr rfl)) hc; omega
      · have := key b (Or.inr (Or.inl rfl)) hb; omega
    · have := key a (Or.inl rfl) ha; omega
  -- and conversely, by counting: three distinct primed values inside {a, b, c}
  intro v
  constructor
  · exact inS v
  · intro hv
    have h1 := inS a' (Or.inl rfl)
    have h2 := inS b' (Or.inr (Or.inl rfl))
    have h3 := inS c' (Or.inr (Or.inr rfl))
    have hab := h.ne_ab; have hac := h.ne_ac; have hbc := h.ne_bc
    have hab' := h'.ne_ab; have hac' := h'.ne_ac; have hbc' := h'.ne_bc
    rcases hv with rfl | rfl | rfl <;>
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      rcases h3 with h3 | h3 | h3 <;> subst_vars <;> simp_all

/-- The answer (the product) is determined under the strict condition. -/
theorem StrictTop3.prod_eq {xs : List Nat} {a b c a' b' c' : Nat}
    (h : StrictTop3 xs a b c) (h' : IsTop3 xs a' b' c') : a' * b' * c' = a * b * c := by
  have u := h.unique h'
  have h1 := (u a').mp (Or.inl rfl)
  have h2 := (u b').mp (Or.inr (Or.inl rfl))
  have h3 := (u c').mp (Or.inr (Or.inr rfl))
  have hab' := h'.ne_ab; have hac' := h'.ne_ac; have hbc' := h'.ne_bc
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> simp_all [Nat.mul_comm, Nat.mul_left_comm]

/-- If a qualifying triple is not strict, a minimum member can be swapped for an outside ID of
equal count, giving a qualifying triple with a different set of IDs: the puzzle's answer is
then not determined by its statement. (Stated for the third slot; the slots are symmetric.) -/
theorem IsTop3.swap_of_not_strict {xs : List Nat} {a b c v : Nat} (h : IsTop3 xs a b c)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (heq : cnt xs v = cnt xs c) :
    IsTop3 xs a b v := by
  have hc := h.dom v hva hvb hvc
  refine ⟨h.ne_ab, hva.symm, hvb.symm, h.mem_a, h.mem_b, ?_, ?_⟩
  · have : 0 < cnt xs c := List.count_pos_iff.mpr h.mem_c
    exact List.count_pos_iff.mp (show 0 < cnt xs v by omega)
  · intro w hwa hwb hwv
    by_cases hwc : w = c
    · subst hwc; omega
    · have := h.dom w hwa hwb hwc; omega

/-- Sum of `f i` over `i < M`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => sumBelow f M + f M

/-- Every list element is below `M` (IDs are bounded; the puzzle input has M = 1000). -/
def Bounded (M : Nat) (xs : List Nat) : Prop := ∀ v ∈ xs, v < M

theorem sumBelow_count_cons (x : Nat) (xs : List Nat) :
    ∀ M, sumBelow (cnt (x :: xs)) M = sumBelow (cnt xs) M + (if x < M then 1 else 0)
  | 0 => by simp [sumBelow]
  | M + 1 => by
    simp only [sumBelow, sumBelow_count_cons x xs M, cnt, List.count_cons, beq_iff_eq]
    by_cases h : x = M
    · subst h; simp; omega
    · have : (x < M + 1) = (x < M) := by apply propext; omega
      simp [h, this]; omega

/-- The counts of all IDs below `M` add up to the number of containers. -/
theorem sum_count_range (M : Nat) : ∀ xs : List Nat, Bounded M xs → sumBelow (cnt xs) M = xs.length
  | [] => by
    intro _
    show sumBelow (fun _ => 0) M = 0
    induction M with
    | zero => rfl
    | succ M ih => simp [sumBelow, ih (fun v hv => nomatch hv)]
  | x :: xs => by
    intro hb
    have hx : x < M := hb x (List.mem_cons_self ..)
    rw [sumBelow_count_cons, sum_count_range M xs (fun v hv => hb v (List.mem_cons_of_mem _ hv))]
    simp [hx]

/-- Number of `i < M` with `p i`. -/
def countBelow (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | M + 1 => countBelow p M + (if p M then 1 else 0)

theorem countBelow_mul_le (f : Nat → Nat) (k : Nat) :
    ∀ M, countBelow (fun v => k ≤ f v) M * k ≤ sumBelow f M
  | 0 => by simp [countBelow, sumBelow]
  | M + 1 => by
    have ih := countBelow_mul_le f k M
    simp only [countBelow, sumBelow]
    by_cases h : k ≤ f M
    · simp [h, Nat.add_mul]; omega
    · simp [h]; omega

/-- Pigeonhole: at most `n / k` IDs occur `k` or more times. -/
theorem pigeonhole (M k : Nat) (xs : List Nat) (hb : Bounded M xs) :
    countBelow (fun v => k ≤ cnt xs v) M * k ≤ xs.length := by
  have := countBelow_mul_le (cnt xs) k M
  rw [sum_count_range M xs hb] at this
  exact this

/-! ### The worked example -/

def example1 : List Nat :=
  [57, 57, 55, 57, 76, 78, 57, 45, 43, 78, 43, 76, 43, 78, 57, 45, 57, 76, 43, 43, 76]

/-- Kernel-checked: in the example, 57, 43, 76 are *the* three most common IDs. -/
theorem example_strict : StrictTop3 example1 57 43 76 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro v h1 h2 h3
  -- outside {57, 43, 76} the counts are at most 3, while those three occur 6, 5 and 4 times
  have hv : cnt example1 v ≤ 3 := by
    by_cases hm : v ∈ example1
    · have : v = 57 ∨ v = 55 ∨ v = 76 ∨ v = 78 ∨ v = 45 ∨ v = 43 := by
        simp [example1] at hm; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide
    · simp [cnt, List.count_eq_zero.mpr hm]
  have e1 : cnt example1 57 = 6 := by decide
  have e2 : cnt example1 43 = 5 := by decide
  have e3 : cnt example1 76 = 4 := by decide
  omega

theorem example_answer : ∀ a b c, IsTop3 example1 a b c → a * b * c = 186276 :=
  fun _ _ _ h => by rw [example_strict.prod_eq h]

end Day01
