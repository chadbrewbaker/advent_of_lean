/-
Advent of Code 2026, Day 4 ("Perilous Pier"), part 1: the specification and its solution.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

A barcode is a list of cells. A cell is a known color (`some c`) or unreadable (`none`, a `?` in the input). The
printer takes a nonempty list of colors `t` and prints `t[i % t.length]` at position `i`. It reproduces a barcode
when every known color is printed where it stands (`Prints`). The cost of a barcode is the fewest instructions
that reproduce it (`MinCost`), and the answer is the sum of the costs.

* `prints_fits`, `fits_prints`: some instruction list of length `p` reproduces `s` exactly when every residue
  class mod `p` holds at most one known color (`Fits s p`).
* `cost`: the least `p ≥ 1` that fits, by search. `cost_spec`: `cost s` is the minimum, and `minCost_unique`: the
  minimum is unique, so `answer` is the puzzle's number.
-/

namespace Day04

/-- The six colors. -/
def colors : List Char := ['r', 'o', 'y', 'g', 'b', 'v']

abbrev Cell := Option Char

/-- An input line: `?` is unreadable, anything else a color. -/
def parseLine (l : List Char) : List Cell := l.map fun c => if c = '?' then none else some c

/-- `t` reproduces `s`: a nonempty list of colors whose repetition agrees with every known cell. -/
def Prints (t : List Char) (s : List Cell) : Prop :=
  t ≠ [] ∧ (∀ c ∈ t, c ∈ colors) ∧ ∀ (i : Nat) (c : Char), s[i]? = some (some c) → t[i % t.length]? = some c

/-- The fewest instructions: some list of `m` instructions reproduces `s`, and none shorter does. -/
def MinCost (s : List Cell) (m : Nat) : Prop :=
  (∃ t, t.length = m ∧ Prints t s) ∧ ∀ t, Prints t s → m ≤ t.length

theorem minCost_unique {s : List Cell} {m m' : Nat} (h : MinCost s m) (h' : MinCost s m') : m = m' := by
  obtain ⟨⟨t, ht, hp⟩, hmin⟩ := h
  obtain ⟨⟨t', ht', hp'⟩, hmin'⟩ := h'
  have := hmin t' hp'
  have := hmin' t hp
  omega

/-! ### Residue classes -/

/-- Every residue class mod `p` holds at most one known color. -/
def Fits (s : List Cell) (p : Nat) : Prop :=
  0 < p ∧ ∀ (i j : Nat) (a b : Char), s[i]? = some (some a) → s[j]? = some (some b) → i % p = j % p → a = b

theorem prints_fits {t : List Char} {s : List Cell} (h : Prints t s) : Fits s t.length := by
  obtain ⟨hne, -, hp⟩ := h
  refine ⟨List.length_pos_iff.2 hne, fun i j a b hi hj hij => ?_⟩
  have h1 := hp i a hi
  have h2 := hp j b hj
  rw [hij] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- The first index of residue class `r` mod `p` with a known color. -/
def firstKnown (s : List Cell) (p r : Nat) : Option Nat :=
  (List.range s.length).find? fun j => j % p == r && (s.getD j none).isSome

/-- The instruction list built from `s`: each class prints its known color, or `r` if it has none. -/
def build (s : List Cell) (p : Nat) : List Char :=
  (List.range p).map fun r => ((firstKnown s p r).bind fun j => s.getD j none).getD 'r'

theorem build_length (s : List Cell) (p : Nat) : (build s p).length = p := by
  simp [build]

theorem fits_prints {s : List Cell} {p : Nat} (hf : Fits s p) (hc : ∀ (i : Nat) (c : Char), s[i]? = some (some c) → c ∈ colors) :
    Prints (build s p) s := by
  obtain ⟨hp, hfit⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg List.length h
    rw [build_length] at this
    simp at this; omega
  · intro c hcm
    simp only [build, List.mem_map, List.mem_range] at hcm
    obtain ⟨r, -, rfl⟩ := hcm
    cases hk : firstKnown s p r with
    | none => simp [colors]
    | some j =>
      simp only [Option.bind_some]
      cases hs : s.getD j none with
      | none => simp [colors]
      | some c =>
        simp only [Option.getD_some]
        apply hc j c
        rw [List.getD_eq_getElem?_getD] at hs
        cases hj : s[j]? with
        | none => rw [hj] at hs; simp at hs
        | some x => rw [hj] at hs; simp at hs; rw [hs]
  · intro i c hi
    have hilt : i < s.length := by
      by_cases h : i < s.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
    rw [build_length]
    have hmod : i % p < p := Nat.mod_lt _ hp
    simp only [build, List.getElem?_map, List.getElem?_range hmod, Option.map_some]
    -- the class of i has a known cell (i itself), so firstKnown finds some j0 in it
    have hsome : (firstKnown s p (i % p)).isSome := by
      unfold firstKnown
      rw [List.find?_isSome]
      refine ⟨i, List.mem_range.2 hilt, ?_⟩
      simp [List.getD_eq_getElem?_getD, hi]
    obtain ⟨j0, hj0⟩ := Option.isSome_iff_exists.1 hsome
    have hpred := List.find?_some hj0
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    obtain ⟨hjm, hjk⟩ := hpred
    rw [hj0]
    cases hs : s[j0]? with
    | none => simp [List.getD_eq_getElem?_getD, hs] at hjk
    | some x =>
      cases x with
      | none => simp [List.getD_eq_getElem?_getD, hs] at hjk
      | some a =>
        have := hfit j0 i a c hs hi (by rw [hjm])
        simp [List.getD_eq_getElem?_getD, hs, this]

/-! ### The cost, by search -/

/-- `Fits` as a computation over the barcode's positions. -/
def fitsB (s : List Cell) (p : Nat) : Bool :=
  0 < p && (List.range s.length).all fun i => (List.range s.length).all fun j =>
    i % p != j % p || match s.getD i none, s.getD j none with
      | some a, some b => a == b
      | _, _ => true

theorem fitsB_iff (s : List Cell) (p : Nat) : fitsB s p = true ↔ Fits s p := by
  constructor
  · intro h
    simp only [fitsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨hp, h⟩ := h
    refine ⟨hp, fun i j a b hi hj hij => ?_⟩
    have hil : i < s.length := by
      by_cases hh : i < s.length
      · exact hh
      · rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
    have hjl : j < s.length := by
      by_cases hh : j < s.length
      · exact hh
      · rw [List.getElem?_eq_none (by omega)] at hj; simp at hj
    have := h i hil j hjl
    simp only [List.getD_eq_getElem?_getD, hi, hj, Option.getD_some, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at this
    rcases this with h1 | h1
    · exact absurd hij h1
    · exact h1
  · intro ⟨hp, h⟩
    simp only [fitsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨hp, fun i _ j _ => ?_⟩
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
    by_cases hij : i % p = j % p
    · right
      cases hi : s[i]? with
      | none => simp [List.getD_eq_getElem?_getD, hi]
      | some x =>
        cases hj : s[j]? with
        | none => cases x <;> simp [List.getD_eq_getElem?_getD, hi, hj]
        | some y =>
          cases x with
          | none => simp [List.getD_eq_getElem?_getD, hi, hj]
          | some a =>
            cases y with
            | none => simp [List.getD_eq_getElem?_getD, hi, hj]
            | some b =>
              have := h i j a b hi hj hij
              simp [List.getD_eq_getElem?_getD, hi, hj, this]
    · left; exact hij

/-- The least `q` in `p, p + 1, …, p + k − 1` with `fitsB s q`, or `p + k` if there is none. -/
def firstFit (s : List Cell) : Nat → Nat → Nat
  | p, 0 => p
  | p, k + 1 => if fitsB s p then p else firstFit s (p + 1) k

theorem firstFit_le (s : List Cell) : ∀ p k q, p ≤ q → q < p + k → fitsB s q = true → firstFit s p k ≤ q
  | p, 0, q, h1, h2, _ => by omega
  | p, k + 1, q, h1, h2, hq => by
    unfold firstFit
    split
    · exact h1
    · rename_i hp
      by_cases hpq : p = q
      · subst hpq; exact absurd hq hp
      · exact firstFit_le s (p + 1) k q (by omega) (by omega) hq

theorem firstFit_spec (s : List Cell) : ∀ p k, fitsB s (firstFit s p k) = true ∨ firstFit s p k = p + k
  | p, 0 => Or.inr rfl
  | p, k + 1 => by
    unfold firstFit
    split
    · left; assumption
    · rcases firstFit_spec s (p + 1) k with h | h
      · left; exact h
      · right; omega

/-- The cost of a barcode: the least period that fits. -/
def cost (s : List Cell) : Nat := firstFit s 1 s.length

/-- Every barcode fits its own length (each class has one position). -/
theorem fits_length (s : List Cell) (h : 0 < s.length) : Fits s s.length := by
  refine ⟨h, fun i j a b hi hj hij => ?_⟩
  have hil : i < s.length := by
    by_cases hh : i < s.length
    · exact hh
    · rw [List.getElem?_eq_none (by omega)] at hi; simp at hi
  have hjl : j < s.length := by
    by_cases hh : j < s.length
    · exact hh
    · rw [List.getElem?_eq_none (by omega)] at hj; simp at hj
  rw [Nat.mod_eq_of_lt hil, Nat.mod_eq_of_lt hjl] at hij
  subst hij
  rw [hi] at hj
  exact Option.some.inj (Option.some.inj hj)

theorem cost_fits (s : List Cell) : Fits s (cost s) ∨ s = [] := by
  cases hs : s with
  | nil => right; rfl
  | cons x xs =>
    left
    rw [← hs]
    have hn : 0 < s.length := by rw [hs]; simp
    have hle := firstFit_le s 1 s.length s.length (by omega) (by omega) ((fitsB_iff s _).2 (fits_length s hn))
    rcases firstFit_spec s 1 s.length with h | h
    · exact (fitsB_iff s _).1 h
    · unfold cost at *; omega

/-- `cost s` is the fewest instructions that reproduce `s`, for any barcode whose known cells are colors. -/
theorem cost_spec (s : List Cell) (hc : ∀ (i : Nat) (c : Char), s[i]? = some (some c) → c ∈ colors) : MinCost s (cost s) := by
  refine ⟨?_, fun t ht => ?_⟩
  · rcases cost_fits s with h | h
    · exact ⟨build s (cost s), build_length s _, fits_prints h hc⟩
    · subst h
      refine ⟨['r'], rfl, by simp, by simp [colors], fun i c h => by simp at h⟩
  · have hf := prints_fits ht
    have hL := hf.1
    by_cases hle : t.length ≤ s.length
    · exact firstFit_le s 1 s.length t.length (by omega) (by omega) ((fitsB_iff s _).2 hf)
    · cases hs : s with
      | nil => simp [cost, firstFit]; omega
      | cons x xs =>
        have hn : 0 < s.length := by rw [hs]; simp
        have := firstFit_le s 1 s.length s.length (by omega) (by omega) ((fitsB_iff s _).2 (fits_length s hn))
        unfold cost; rw [← hs]; omega

/-- The puzzle's answer for a list of input lines. -/
def answer (ls : List (List Char)) : Nat := (ls.map fun l => cost (parseLine l)).sum

/-- A line's known cells are its non-`?` characters: colors when the line uses only `roygbv?`. -/
theorem parse_colors (l : List Char) (hl : ∀ c ∈ l, c = '?' ∨ c ∈ colors) :
    ∀ (i : Nat) (c : Char), (parseLine l)[i]? = some (some c) → c ∈ colors := by
  intro i c h
  simp only [parseLine, List.getElem?_map] at h
  cases hi : l[i]? with
  | none => rw [hi] at h; simp at h
  | some x =>
    rw [hi] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hx := hl x (List.mem_of_getElem? hi)
    split at h
    · simp at h
    · rename_i hq
      cases h
      rcases hx with hx | hx
      · exact absurd hx hq
      · exact hx

/-- The specification: `answer ls` is the sum of the unique minimum costs of the lines. -/
theorem answer_spec (ls : List (List Char)) (hl : ∀ l ∈ ls, ∀ c ∈ l, c = '?' ∨ c ∈ colors) :
    ∀ l ∈ ls, MinCost (parseLine l) (cost (parseLine l)) :=
  fun l h => cost_spec _ (parse_colors l (hl l h))

end Day04
