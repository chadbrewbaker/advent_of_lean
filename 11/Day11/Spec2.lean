/-
Advent of Code 2026, Day 11, part 2: the specification. AI-assisted (Claude), human review required.
Core Lean only; kernel-checked, standard axioms.

The manual says the software runs the other way round: it takes a location ID (any integer, negative ones
too) and returns an item number. `Answer2 p n`: exactly n location IDs make p return item 2026, written as
"there is a list of n distinct integers, and an integer is in it exactly when p sends it to 2026". The count
is never ambiguous (`answer2_unique`).
-/
import Day11.Spec

namespace Day11

/-- Exactly n location IDs x give `run p x = 2026`. -/
def Answer2 (p : Program) (n : Nat) : Prop :=
  ∃ l : List Int, l.Nodup ∧ (∀ x, x ∈ l ↔ run p x = item) ∧ l.length = n

/-- A list without repeats, all of whose elements lie in l', is no longer than l'. -/
theorem length_le_of_nodup {l l' : List Int} (hn : l.Nodup) (hs : ∀ x ∈ l, x ∈ l') :
    l.length ≤ l'.length := by
  induction l generalizing l' with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hn
    have ha : a ∈ l' := hs a (by simp)
    have h1 : t.length ≤ (l'.erase a).length :=
      ih hn.2 fun x hx => List.mem_erase_of_ne (by intro e; subst e; exact hn.1 hx) |>.mpr (hs x (by simp [hx]))
    have h2 := List.length_erase_of_mem ha
    have h3 : 0 < l'.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem answer2_unique {p : Program} {n m : Nat} (h : Answer2 p n) (h' : Answer2 p m) : n = m := by
  obtain ⟨l, hn, hl, rfl⟩ := h
  obtain ⟨l', hn', hl', rfl⟩ := h'
  have a := length_le_of_nodup hn fun x hx => (hl' x).mpr ((hl x).mp hx)
  have b := length_le_of_nodup hn' fun x hx => (hl x).mpr ((hl' x).mp hx)
  omega

end Day11
