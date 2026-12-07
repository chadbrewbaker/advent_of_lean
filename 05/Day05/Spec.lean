/-
Advent of Code 2026, Day 5 ("Rhythmic Factory"), part 1: the specification and its solution.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The screen shows a natural number, written in decimal; it starts at 0. A button changes it:
  [A]     append the digits of A (on 0: the screen becomes A)
  [*A]    multiply by A
  [/A]    divide by A, rounded down
  [A->B]  replace every occurrence of the digits A in the screen by the digits B, left to right
  [oct]   the digits of the octal representation, read as a decimal number
  [bksp]  remove the last digit (one digit: 0)
The question: the sum of the distinct numbers reachable with at most three presses.

* `Reachable bs k v`: some sequence of at most k presses of buttons from bs shows v.
* `reach bs k`: a list without duplicates (`reach_nodup`) of exactly those numbers (`mem_reach`).
* `answer_spec`: every list without duplicates of exactly the reachable numbers has the same sum,
  `answer bs`. So `answer` is the puzzle's number.
-/
namespace Day05

/-- The decimal digits of a number, most significant first (`digits 0 = ['0']`). -/
def digits (v : Nat) : List Char := Nat.toDigits 10 v

/-- A list of digit characters read as a decimal number. -/
def ofDigits (l : List Char) : Nat := l.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- Replace every occurrence of `pat` in `s` by `rep`, scanning left to right (as Python's
`str.replace`). `fuel` is at least the length of `s`. -/
def replaceAll (pat rep : List Char) : Nat → List Char → List Char
  | 0, s => s
  | _ + 1, [] => []
  | f + 1, c :: s =>
    if pat ≠ [] ∧ pat.isPrefixOf (c :: s) then rep ++ replaceAll pat rep f ((c :: s).drop pat.length)
    else c :: replaceAll pat rep f s

inductive Button where
  | app (a : List Char)
  | mul (a : Nat)
  | div (a : Nat)
  | rep (a b : List Char)
  | oct
  | bksp
  deriving DecidableEq, Repr

/-- What a press does to the screen. -/
def press (v : Nat) : Button → Nat
  | .app a => if v = 0 then ofDigits a else ofDigits (digits v ++ a)
  | .mul a => v * a
  | .div a => v / a
  | .rep a b => ofDigits (replaceAll a b (digits v).length (digits v))
  | .oct => ofDigits (Nat.toDigits 8 v)
  | .bksp => v / 10

/-- The screen after a sequence of presses, from 0. -/
def run (ps : List Button) : Nat := ps.foldl press 0

/-- v can be shown with at most k presses of the buttons bs. -/
def Reachable (bs : List Button) (k v : Nat) : Prop :=
  ∃ ps : List Button, ps.length ≤ k ∧ (∀ b ∈ ps, b ∈ bs) ∧ run ps = v

/-! ### A list of the reachable numbers -/

/-- Keep the first occurrence of each number. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup {x : Nat} : ∀ {l : List Nat}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: ys => by
    simp only [dedup]
    split
    · rename_i h
      rw [mem_dedup]
      constructor
      · intro hx; exact List.mem_cons_of_mem _ hx
      · intro hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact mem_dedup.1 h
        · exact hx
    · simp [mem_dedup]

theorem nodup_dedup : ∀ l : List Nat, (dedup l).Nodup
  | [] => List.nodup_nil
  | y :: ys => by
    simp only [dedup]
    split
    · exact nodup_dedup ys
    · rename_i h
      exact List.nodup_cons.2 ⟨h, nodup_dedup ys⟩

/-- The numbers reachable with at most k presses. -/
def reach (bs : List Button) : Nat → List Nat
  | 0 => [0]
  | k + 1 => dedup (reach bs k ++ (reach bs k).flatMap fun v => bs.map (press v))

theorem reach_nodup (bs : List Button) : ∀ k, (reach bs k).Nodup
  | 0 => by simp [reach]
  | _ + 1 => nodup_dedup _

theorem run_append (ps : List Button) (b : Button) : run (ps ++ [b]) = press (run ps) b := by
  simp [run, List.foldl_append]

theorem reachable_succ (bs : List Button) (k v : Nat) :
    Reachable bs (k + 1) v ↔ Reachable bs k v ∨ ∃ u, Reachable bs k u ∧ ∃ b ∈ bs, press u b = v := by
  constructor
  · rintro ⟨ps, hl, hb, rfl⟩
    by_cases h : ps.length ≤ k
    · exact Or.inl ⟨ps, h, hb, rfl⟩
    · right
      have hne : ps ≠ [] := by intro e; subst e; simp at h
      refine ⟨run ps.dropLast, ⟨ps.dropLast, by simp; omega, fun b hb' => hb b (List.dropLast_subset _ hb'), rfl⟩,
        ps.getLast hne, hb _ (List.getLast_mem hne), ?_⟩
      rw [← run_append, List.dropLast_concat_getLast]
  · rintro (⟨ps, hl, hb, rfl⟩ | ⟨u, ⟨ps, hl, hb, rfl⟩, b, hbm, rfl⟩)
    · exact ⟨ps, by omega, hb, rfl⟩
    · refine ⟨ps ++ [b], by simp; omega, fun c hc => ?_, run_append ps b⟩
      rcases List.mem_append.1 hc with hc | hc
      · exact hb c hc
      · simp at hc; subst hc; exact hbm

theorem mem_reach (bs : List Button) : ∀ k v, v ∈ reach bs k ↔ Reachable bs k v
  | 0, v => by
    simp only [reach, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], by simp, by simp, rfl⟩
    · rintro ⟨ps, hl, _, rfl⟩
      have : ps = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; rfl
  | k + 1, v => by
    rw [reachable_succ]
    simp only [reach, mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (h | ⟨u, hu, b, hb, rfl⟩)
      · exact Or.inl ((mem_reach bs k v).1 h)
      · exact Or.inr ⟨u, (mem_reach bs k u).1 hu, b, hb, rfl⟩
    · rintro (h | ⟨u, hu, b, hb, rfl⟩)
      · exact Or.inl ((mem_reach bs k v).2 h)
      · exact Or.inr ⟨u, (mem_reach bs k u).2 hu, b, hb, rfl⟩

/-- The sum of the distinct numbers reachable with at most three presses. -/
def answer (bs : List Button) : Nat := (reach bs 3).sum

/-- Any list of the reachable numbers without repeats has this sum: the answer is determined. -/
theorem answer_spec (bs : List Button) (l : List Nat) (hl : l.Nodup) (hm : ∀ v, v ∈ l ↔ Reachable bs 3 v) :
    l.sum = answer bs := by
  have hp : l.Perm (reach bs 3) := List.perm_iff_count.2 fun v => by
    rw [hl.count, (reach_nodup bs 3).count]
    have : v ∈ l ↔ v ∈ reach bs 3 := by rw [hm, mem_reach]
    by_cases h : v ∈ l
    · simp [h, this.1 h]
    · simp [h, mt this.2 h]
  exact hp.sum_nat

end Day05
