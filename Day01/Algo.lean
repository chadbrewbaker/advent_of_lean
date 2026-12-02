/-
Day 1: correct algorithms. AI-assisted (Claude), human review required.

`top3 f cs` picks the three most common IDs among the candidates `cs` (no duplicates), where
`f v` is how often `v` occurs: the maximum, then the maximum of the rest, then of the rest
again (`argmax` keeps the first maximum, so ties go to earlier candidates).

`top3_correct` is the one theorem both algorithms rest on: if the candidates include every ID
in the list and `f` agrees with the true counts on them, the result is a qualifying triple
(`IsTop3`), provided the list has three distinct IDs. Instances:

* `solveDistinct xs`  : candidates = the distinct IDs of `xs`, f = `List.count`  (O(n·d))
* `solveHist M xs`    : candidates = 0..M-1, f = a counting array built in one pass (O(n + M))

With `StrictTop3.prod_eq`, either algorithm returns *the* answer whenever the puzzle has one.
-/
import Day01.Spec

namespace Day01

/-! ### Selection -/

/-- First candidate with the largest `f` value. -/
def argmax (f : Nat → Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match argmax f xs with
    | none => some x
    | some y => if f x < f y then some y else some x

theorem argmax_eq_none (f : Nat → Nat) : ∀ (l : List Nat), argmax f l = none → l = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [argmax] at h
    split at h
    · cases h
    · split at h <;> cases h

theorem argmax_spec (f : Nat → Nat) :
    ∀ (l : List Nat) (m : Nat), argmax f l = some m → m ∈ l ∧ ∀ w ∈ l, f w ≤ f m
  | [], _, h => by simp [argmax] at h
  | x :: xs, m, h => by
    simp only [argmax] at h
    split at h
    · rename_i hn
      cases h
      refine ⟨List.mem_cons_self .., fun w hw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Nat.le_refl _
      · rw [argmax_eq_none f xs hn] at hw; simp at hw
    · rename_i y hy
      have ⟨hym, hyle⟩ := argmax_spec f xs y hy
      split at h
      · cases h
        refine ⟨List.mem_cons_of_mem _ hym, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · omega
        · exact hyle w hw
      · cases h
        refine ⟨List.mem_cons_self .., fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.le_refl _
        · have := hyle w hw; omega

theorem argmax_isSome (f : Nat → Nat) : ∀ (l : List Nat), l ≠ [] → ∃ m, argmax f l = some m
  | [], h => absurd rfl h
  | x :: xs, _ => by
    simp only [argmax]
    split
    · exact ⟨x, rfl⟩
    · split <;> exact ⟨_, rfl⟩

/-- The three most common candidates: max, then max of the rest, then max of the rest. -/
def top3 (f : Nat → Nat) (cs : List Nat) : Option (Nat × Nat × Nat) := do
  let a ← argmax f cs
  let b ← argmax f (cs.erase a)
  let c ← argmax f ((cs.erase a).erase b)
  pure (a, b, c)

/-- The list has at least three distinct IDs (otherwise there are no three most common). -/
def ThreeDistinct (xs : List Nat) : Prop :=
  ∃ p q r, p ∈ xs ∧ q ∈ xs ∧ r ∈ xs ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r

theorem top3_correct (xs cs : List Nat) (f : Nat → Nat)
    (hnd : cs.Nodup) (hcov : ∀ v ∈ xs, v ∈ cs) (hf : ∀ v ∈ cs, f v = cnt xs v)
    (h3 : ThreeDistinct xs) :
    ∃ a b c, top3 f cs = some (a, b, c) ∧ IsTop3 xs a b c := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := h3
  have hpc := hcov p hp; have hqc := hcov q hq; have hrc := hcov r hr
  -- a
  obtain ⟨a, ha⟩ := argmax_isSome f cs (List.ne_nil_of_mem hpc)
  have ⟨haM, haL⟩ := argmax_spec f cs a ha
  have nd1 : (cs.erase a).Nodup := hnd.erase a
  have mem1 : ∀ {v}, v ∈ cs.erase a ↔ v ≠ a ∧ v ∈ cs := fun {v} => hnd.mem_erase_iff
  -- one of p, q survives removing a
  have ⟨s1, hs1a, hs1c⟩ : ∃ s, s ≠ a ∧ s ∈ cs := by
    by_cases h : p = a
    · exact ⟨q, fun e => hpq (h.trans e.symm), hqc⟩
    · exact ⟨p, h, hpc⟩
  -- b
  obtain ⟨b, hb⟩ := argmax_isSome f (cs.erase a) (List.ne_nil_of_mem (mem1.mpr ⟨hs1a, hs1c⟩))
  have ⟨hbM, hbL⟩ := argmax_spec f (cs.erase a) b hb
  have ⟨hba, hbc⟩ := mem1.mp hbM
  have mem2 : ∀ {v}, v ∈ (cs.erase a).erase b ↔ v ≠ b ∧ v ≠ a ∧ v ∈ cs := fun {v} => by
    rw [nd1.mem_erase_iff, mem1]
  -- one of p, q, r is in xs and is neither a nor b
  have ⟨t, htx, htb, hta⟩ : ∃ t, t ∈ xs ∧ t ≠ b ∧ t ≠ a := by
    by_cases h1 : p ≠ b ∧ p ≠ a
    · exact ⟨p, hp, h1.1, h1.2⟩
    · by_cases h2 : q ≠ b ∧ q ≠ a
      · exact ⟨q, hq, h2.1, h2.2⟩
      · refine ⟨r, hr, ?_, ?_⟩ <;> intro e <;> subst e <;> omega
  have htc := hcov t htx
  -- c
  obtain ⟨c, hc⟩ := argmax_isSome f ((cs.erase a).erase b)
    (List.ne_nil_of_mem (mem2.mpr ⟨htb, hta, htc⟩))
  have ⟨hcM, hcL⟩ := argmax_spec f ((cs.erase a).erase b) c hc
  have ⟨hcb, hca, hcc⟩ := mem2.mp hcM
  refine ⟨a, b, c, by simp [top3, ha, hb, hc], ?_⟩
  -- the selected counts are ordered, and the third is at least the (positive) count of t
  have fba : f b ≤ f a := haL b hbc
  have fcb : f c ≤ f b := hbL c (mem1.mpr ⟨hca, hcc⟩)
  have ftc : f t ≤ f c := hcL t (mem2.mpr ⟨htb, hta, htc⟩)
  have ht0 : 0 < cnt xs t := List.count_pos_iff.mpr htx
  rw [hf t htc] at ftc
  rw [hf c hcc] at ftc fcb
  rw [hf b hbc] at fcb fba
  rw [hf a haM] at fba
  have memx : ∀ v, 0 < cnt xs v → v ∈ xs := fun v h => List.count_pos_iff.mp h
  refine ⟨Ne.symm hba, Ne.symm hca, Ne.symm hcb, memx a (by omega), memx b (by omega),
    memx c (by omega), fun v hva hvb hvc => ?_⟩
  by_cases hv : v ∈ cs
  · have := hcL v (mem2.mpr ⟨hvb, hva, hv⟩)
    rw [hf v hv, hf c hcc] at this
    omega
  · have : v ∉ xs := fun h => hv (hcov v h)
    have : cnt xs v = 0 := List.count_eq_zero.mpr this
    omega

/-! ### Algorithm 1: candidates are the distinct IDs -/

/-- The distinct IDs of a list (first occurrences kept, in order of the reversed list). -/
def uniq : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ uniq xs then uniq xs else x :: uniq xs

theorem mem_uniq : ∀ {xs : List Nat} {v : Nat}, v ∈ uniq xs ↔ v ∈ xs
  | [], _ => by simp [uniq]
  | x :: xs, v => by
    simp only [uniq]
    split
    · rename_i h; rw [mem_uniq]; simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h'); exact mem_uniq.mp h; exact h'
    · simp [List.mem_cons, mem_uniq]

theorem nodup_uniq : ∀ xs : List Nat, (uniq xs).Nodup
  | [] => by simp [uniq]
  | x :: xs => by
    simp only [uniq]
    split
    · exact nodup_uniq xs
    · rename_i h; exact List.nodup_cons.mpr ⟨h, nodup_uniq xs⟩

def solveDistinct (xs : List Nat) : Option (Nat × Nat × Nat) := top3 (cnt xs) (uniq xs)

theorem solveDistinct_correct (xs : List Nat) (h3 : ThreeDistinct xs) :
    ∃ a b c, solveDistinct xs = some (a, b, c) ∧ IsTop3 xs a b c :=
  top3_correct xs (uniq xs) (cnt xs) (nodup_uniq xs) (fun _ h => mem_uniq.mpr h)
    (fun _ _ => rfl) h3

/-! ### Algorithm 2: counting array (IDs below M) -/

/-- Count every ID into an array of `M` counters, in one pass. IDs ≥ M are ignored. -/
def hist (M : Nat) (xs : List Nat) : Array Nat :=
  xs.foldl (fun h v => h.modify v (· + 1)) (Array.replicate M 0)

theorem size_foldl_modify (xs : List Nat) : ∀ (h : Array Nat),
    (xs.foldl (fun h v => h.modify v (· + 1)) h).size = h.size := by
  induction xs with
  | nil => intro h; rfl
  | cons x xs ih => intro h; simp [List.foldl_cons, ih, Array.size_modify]

theorem getD_modify_succ (h : Array Nat) (x v : Nat) (hv : v < h.size) :
    (h.modify x (· + 1)).getD v 0 = h.getD v 0 + (if x = v then 1 else 0) := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split <;> simp_all

theorem getD_foldl_modify (xs : List Nat) : ∀ (h : Array Nat) (v : Nat), v < h.size →
    (xs.foldl (fun h v => h.modify v (· + 1)) h).getD v 0 = h.getD v 0 + cnt xs v := by
  induction xs with
  | nil => intro h v _; simp [cnt]
  | cons x xs ih =>
    intro h v hv
    rw [List.foldl_cons, ih _ v (by simpa [Array.size_modify] using hv)]
    rw [getD_modify_succ h x v hv]
    simp only [cnt, List.count_cons, beq_iff_eq]
    omega

theorem hist_size (M : Nat) (xs : List Nat) : (hist M xs).size = M := by
  simp [hist, size_foldl_modify]

/-- The counting array holds the true counts. -/
theorem hist_getD (M : Nat) (xs : List Nat) (v : Nat) (hv : v < M) :
    (hist M xs).getD v 0 = cnt xs v := by
  unfold hist
  rw [getD_foldl_modify xs _ v (by simpa using hv)]
  simp [Array.getD, hv]

def solveHist (M : Nat) (xs : List Nat) : Option (Nat × Nat × Nat) :=
  let h := hist M xs
  top3 (fun v => h.getD v 0) (List.range M)

theorem solveHist_correct (M : Nat) (xs : List Nat) (hb : Bounded M xs) (h3 : ThreeDistinct xs) :
    ∃ a b c, solveHist M xs = some (a, b, c) ∧ IsTop3 xs a b c :=
  top3_correct xs (List.range M) _ List.nodup_range (fun v h => List.mem_range.mpr (hb v h))
    (fun v h => hist_getD M xs v (List.mem_range.mp h)) h3

/-- The answer a solver reports: the product of its triple. -/
def answerOf : Option (Nat × Nat × Nat) → Option Nat
  | some (a, b, c) => some (a * b * c)
  | none => none

/-- Whenever the puzzle has an answer (a strict top three), the counting-array algorithm
returns exactly it. -/
theorem solveHist_answer (M : Nat) (xs : List Nat) (hb : Bounded M xs) {a b c : Nat}
    (hs : StrictTop3 xs a b c) : answerOf (solveHist M xs) = some (a * b * c) := by
  have h3 : ThreeDistinct xs := ⟨a, b, c, hs.mem_a, hs.mem_b, hs.mem_c, hs.ne_ab, hs.ne_ac, hs.ne_bc⟩
  obtain ⟨a', b', c', he, hi⟩ := solveHist_correct M xs hb h3
  rw [he]; simp [answerOf, hs.prod_eq hi]

theorem solveDistinct_answer (xs : List Nat) {a b c : Nat} (hs : StrictTop3 xs a b c) :
    answerOf (solveDistinct xs) = some (a * b * c) := by
  have h3 : ThreeDistinct xs := ⟨a, b, c, hs.mem_a, hs.mem_b, hs.mem_c, hs.ne_ab, hs.ne_ac, hs.ne_bc⟩
  obtain ⟨a', b', c', he, hi⟩ := solveDistinct_correct xs h3
  rw [he]; simp [answerOf, hs.prod_eq hi]

end Day01
