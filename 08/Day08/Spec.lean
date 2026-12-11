/-
Advent of Code 2026, Day 8 ("Word Pass"), part 1: the specification.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The seed grows one step at a time. Step N (N = 1, 2, ...) takes the N letters that start at the Nth letter
(1-based) and copies them, reversed, onto the end. The password is the `len` letters starting at the
`start`th letter (1-based) of a string long enough to hold them.

Each step only appends, so every string is a prefix of the next ones (`extend_prefix`): once a string holds
the password's letters, every later one holds the same letters. The puzzle's question, `Answer`, therefore
has one answer (`answer_unique`).
-/
namespace Day08

/-- Step `n`: copy the `n` letters starting at the `n`th (1-based), reversed, onto the end. -/
def step (s : List Char) (n : Nat) : List Char :=
  s ++ ((s.drop (n - 1)).take n).reverse

/-- The seed after steps 1, ..., k. -/
def extend (seed : List Char) : Nat → List Char
  | 0 => seed
  | k + 1 => step (extend seed k) (k + 1)

/-- The `len` letters starting at the `start`th letter (1-based). -/
def slice (s : List Char) (start len : Nat) : List Char :=
  (s.drop (start - 1)).take len

/-- The puzzle's question: some string of the extension holds all `len` letters from the `start`th, and they
spell `pw`. -/
def Answer (seed : List Char) (start len : Nat) (pw : List Char) : Prop :=
  ∃ k, start - 1 + len ≤ (extend seed k).length ∧ slice (extend seed k) start len = pw

/-- Each string of the extension is a prefix of every later one. -/
theorem extend_prefix (seed : List Char) (k : Nat) : ∀ m, extend seed k <+: extend seed (k + m)
  | 0 => List.prefix_refl _
  | m + 1 => (extend_prefix seed k m).trans (List.prefix_append _ _)

/-- A slice that fits in a prefix is the same slice of the longer list. -/
theorem slice_prefix {s t : List Char} {start len : Nat} (h : s <+: t) (hl : start - 1 + len ≤ s.length) :
    slice s start len = slice t start len := by
  obtain ⟨u, rfl⟩ := h
  unfold slice
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

/-- The answer does not depend on which long-enough string it is read from. -/
theorem answer_unique {seed : List Char} {start len : Nat} {p q : List Char}
    (hp : Answer seed start len p) (hq : Answer seed start len q) : p = q := by
  obtain ⟨k, hk, rfl⟩ := hp
  obtain ⟨m, hm, rfl⟩ := hq
  rcases Nat.le_total k m with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact slice_prefix (extend_prefix seed k d) hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (slice_prefix (extend_prefix seed m d) hm).symm

end Day08
