/-
Advent of Code 2026, Day 8, part 2: the specification and a checker for far-away letters.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

Part 2 asks the same question as part 1 (`Answer`) with 100000000000000 added to the start: `Answer2`.
The string that holds those letters has about 10^14 letters, so no proof can build it. Instead:

* `len_extend`: for a seed of 2 letters or more, step n always finds its n letters, so after k steps the
  string has `seed.length + tri k` letters, where `tri k = k (k + 1) / 2`.
* `step_new`: the letter at `|s| + j` after step n is the copy of the letter at `(n - 1) + (n - 1 - j)`.
* `At seed p c`: some string of the extension has c at position p (0-based). `agree`: all strings that
  reach p have the same letter there.
* `walk`: from position p, find the step that wrote it and go to the letter it copied, until a position of
  the seed; `walk_sound` proves that the seed's letter there is the letter at p. Each jump takes p to about
  2 sqrt(2 p), so a few jumps reach the seed.
* `answer_of_walk`: if every letter of pw walks back to the seed's same letter, `Answer` holds.
-/
import Day08.Spec

namespace Day08

/-- The puzzle's part-2 question: part 1's, 100000000000000 letters further on. -/
def Answer2 (seed : List Char) (start len : Nat) (pw : List Char) : Prop :=
  Answer seed (start + 100000000000000) len pw

/-- 1 + 2 + ... + k. -/
def tri (k : Nat) : Nat := k * (k + 1) / 2

theorem tri_zero : tri 0 = 0 := rfl

theorem tri_succ (k : Nat) : tri (k + 1) = tri k + (k + 1) := by
  unfold tri
  have : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  rw [this, Nat.add_mul_div_left _ _ (by decide)]

theorem two_mul_le_tri (k : Nat) : 2 * k ≤ tri k + 1 := by
  induction k with
  | zero => simp [tri_zero]
  | succ k ih =>
    rw [tri_succ]
    cases k with
    | zero => simp [tri_zero]
    | succ k => omega

/-- After k steps a seed of 2 letters or more has `tri k` more letters. -/
theorem len_extend {seed : List Char} (h : 2 ≤ seed.length) (k : Nat) :
    (extend seed k).length = seed.length + tri k := by
  induction k with
  | zero => simp [extend, tri_zero]
  | succ k ih =>
    have := two_mul_le_tri k
    simp only [extend, step, List.length_append, List.length_reverse, List.length_take, List.length_drop, ih,
      tri_succ, Nat.add_sub_cancel]
    omega

/-- The new letters of step n: the copy, reversed, of the n letters from the nth. -/
theorem step_new (s : List Char) {n j : Nat} (hj : j < n) (hs : 2 * n ≤ s.length + 1) :
    (step s n)[s.length + j]? = s[(n - 1) + (n - 1 - j)]? := by
  unfold step
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_reverse (by simp [List.length_take, List.length_drop]; omega)]
  simp only [List.length_take, List.length_drop, List.getElem?_take, List.getElem?_drop]
  rw [if_pos (by omega)]
  congr 1
  omega

/-- Strings of the extension agree wherever both have a letter. -/
theorem agree (seed : List Char) {a b q : Nat} {c : Char} (ha : (extend seed a)[q]? = some c)
    (hb : q < (extend seed b).length) : (extend seed b)[q]? = some c := by
  have hqa : q < (extend seed a).length := by
    rcases Nat.lt_or_ge q (extend seed a).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha; cases ha
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨u, hu⟩ := extend_prefix seed a d
    rw [← hu, List.getElem?_append_left hqa, ha]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨u, hu⟩ := extend_prefix seed b d
    rw [← hu, List.getElem?_append_left hb] at ha
    exact ha

/-- Some string of the extension has c at position p (0-based). -/
def At (seed : List Char) (p : Nat) (c : Char) : Prop := ∃ k, (extend seed k)[p]? = some c

/-- The letter at position `|s_{n-1}| + j`, written by step n, is the one at `(n - 1) + (n - 1 - j)`. -/
theorem At.back {seed : List Char} (h2 : 2 ≤ seed.length) {n j : Nat} {c : Char} (hn : 1 ≤ n) (hj : j < n)
    (h : At seed ((n - 1) + (n - 1 - j)) c) : At seed (seed.length + tri (n - 1) + j) c := by
  obtain ⟨k, hk⟩ := h
  refine ⟨n, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hl := len_extend h2 m
  have := two_mul_le_tri m
  have hs : 2 * (m + 1) ≤ (extend seed m).length + 1 := by omega
  show (step (extend seed m) (m + 1))[_]? = _
  rw [show seed.length + tri (m + 1 - 1) + j = (extend seed m).length + j by rw [hl]; simp]
  rw [step_new _ hj hs]
  exact agree seed hk (by omega)

/-- The smallest n with `L0 + tri n > p`, searched in `[lo, hi)` (binary search with fuel). -/
def findStep (L0 p : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if L0 + tri mid > p then findStep L0 p fuel lo mid else findStep L0 p fuel mid hi

/-- From position p, jump back to the letter each step copied, at most `fuel` times, until a position of
the seed. `none` if something does not fit (then nothing is claimed). -/
def walk (L0 : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, p =>
    if p < L0 then some p
    else
      let n := findStep L0 p 128 0 (p + 2)
      if 1 ≤ n ∧ L0 + tri (n - 1) ≤ p ∧ p < L0 + tri n then
        walk L0 fuel ((n - 1) + (n - 1 - (p - L0 - tri (n - 1))))
      else none

theorem walk_sound {seed : List Char} (h2 : 2 ≤ seed.length) {c : Char} :
    ∀ fuel p q, walk seed.length fuel p = some q → seed[q]? = some c → At seed p c
  | 0, p, q, h, _ => by simp [walk] at h
  | fuel + 1, p, q, h, hc => by
    unfold walk at h
    by_cases hp : p < seed.length
    · rw [if_pos hp] at h
      cases h
      exact ⟨0, hc⟩
    · rw [if_neg hp] at h
      simp only at h
      split at h
      · rename_i hn
        obtain ⟨h1, h2', h3⟩ := hn
        generalize findStep seed.length p 128 0 (p + 2) = n at h1 h2' h3 h
        have ih := walk_sound h2 fuel _ q h hc
        have hj : p - seed.length - tri (n - 1) < n := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [tri_succ] at h3; simp at h2' ⊢; omega
        have := At.back h2 h1 hj ih
        rwa [show seed.length + tri (n - 1) + (p - seed.length - tri (n - 1)) = p by omega] at this
      · cases h

/-- The checker: every letter of pw walks back to a position of the seed that holds the same letter. -/
def checkLetters (seed : List Char) (start : Nat) : List Char → Nat → Bool
  | [], _ => true
  | c :: cs, i =>
    (match walk seed.length 64 (start - 1 + i) with
     | some q => seed[q]? == some c
     | none => false) && checkLetters seed start cs (i + 1)

theorem checkLetters_sound {seed : List Char} (h2 : 2 ≤ seed.length) (start : Nat) :
    ∀ (pw : List Char) (i : Nat), checkLetters seed start pw i = true →
      ∀ t (ht : t < pw.length), At seed (start - 1 + i + t) pw[t]
  | [], _, _, t, ht => by simp at ht
  | c :: cs, i, h, t, ht => by
    simp only [checkLetters, Bool.and_eq_true] at h
    obtain ⟨hc, hr⟩ := h
    cases t with
    | zero =>
      split at hc
      · rename_i q hq
        simp only [beq_iff_eq] at hc
        exact walk_sound h2 64 _ q hq hc
      · cases hc
    | succ t =>
      have := checkLetters_sound h2 start cs (i + 1) hr t (by simp at ht; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using this

/-- Letters that all hold in the extension spell the answer read from a string long enough for them. -/
theorem answer_of_check {seed : List Char} (h2 : 2 ≤ seed.length) {start len K : Nat} {pw : List Char}
    (hpw : pw.length = len) (hK : start - 1 + len ≤ seed.length + tri K)
    (hc : checkLetters seed start pw 0 = true) : Answer seed start len pw := by
  have hlen := len_extend h2 K
  refine ⟨K, by omega, ?_⟩
  apply List.ext_getElem?
  intro t
  simp only [slice, List.getElem?_take, List.getElem?_drop]
  by_cases ht : t < len
  · rw [if_pos ht]
    have hat := checkLetters_sound h2 start pw 0 hc t (by omega)
    obtain ⟨k, hk⟩ := hat
    rw [Nat.add_zero] at hk
    rw [agree seed hk (by omega), List.getElem?_eq_getElem (by omega)]
  · rw [if_neg ht, List.getElem?_eq_none (by omega)]

end Day08
