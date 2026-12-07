/-
Advent of Code 2026, Day 4: the facts the assembly kernels (04/asm) rely on.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

* `code_conflict`: the codes are the cells doubled (a color becomes 0xc4..0xf2, '?' becomes 0x7e). For two
  cells a, b, the byte 2a ^ 2b read as a signed number is > 0 exactly when both are colors and they differ.
  This is the one compare per pair in both kernels.
* `exact_column`: the exact check of part 2 folds a column of codes with an unsigned max (from 0x7e) and an
  unsigned min of the codes ^ 0x80 (from 0xfe). The column holds at most one color exactly when
  max ^ 0x80 = min.
* `cost_eq_one_add_count`: for a line of at most 8 cells, with bad p = "some distance d in 1..7 that p
  divides has a conflicting pair", the cost is 1 + the number of q in 1..7 with bad 1, ..., bad q all true.
  So part 1's total is the line count plus seven popcounts per group of lines, as the kernels add it.
-/
import Day04.Spec

namespace Day04.Roofline2

open Day04

/-! ### Codes -/

def cellChars : List Char := ['r', 'o', 'y', 'g', 'b', 'v', '?']

/-- A cell's code: its byte doubled. -/
def code (c : Char) : UInt8 := (2 * c.toNat).toUInt8

/-- A byte is > 0 as a signed byte. -/
def posS (x : UInt8) : Bool := 0 < x.toNat && x.toNat < 128

theorem code_conflict : ∀ a ∈ cellChars, ∀ b ∈ cellChars,
    posS (code a ^^^ code b) = (a != '?' && b != '?' && a != b) := by decide

/-- The codes, as the assembly computes them from the text bytes: every text byte (a color, '?' or '\n')
is below 0x80, so doubling a word doubles each byte with no carry between bytes. -/
theorem bytes_small : ∀ c ∈ '\n' :: cellChars, c.toNat < 128 := by decide

/-! ### The exact check of part 2: one column -/

def colorIdx (c : Char) : Nat := (colors.idxOf c)

/-- The column's state after a list of cells: the colors seen, as a 6-bit mask. -/
def seen (l : List Char) : Nat := l.foldl (fun S c => if c = '?' then S else S ||| (1 <<< colorIdx c)) 0

/-- The folds the assembly does. -/
def mx (l : List Char) : UInt8 := l.foldl (fun m c => max m (code c)) 0x7e
def mn (l : List Char) : UInt8 := l.foldl (fun m c => min m (code c ^^^ 0x80)) 0xfe

/-- The state a mask of colors determines. -/
def gmx (S : Nat) : UInt8 := (colors.filter fun c => (S >>> colorIdx c) % 2 == 1).foldl (fun m c => max m (code c)) 0x7e
def gmn (S : Nat) : UInt8 :=
  (colors.filter fun c => (S >>> colorIdx c) % 2 == 1).foldl (fun m c => min m (code c ^^^ 0x80)) 0xfe

/-- One step keeps the folds equal to the mask's state (every mask, every cell). -/
theorem step_ok : ∀ S < 64, ∀ c ∈ cellChars,
    max (gmx S) (code c) = gmx (if c = '?' then S else S ||| (1 <<< colorIdx c)) ∧
    min (gmn S) (code c ^^^ 0x80) = gmn (if c = '?' then S else S ||| (1 <<< colorIdx c)) := by decide

theorem step_lt : ∀ S < 64, ∀ c ∈ cellChars, (if c = '?' then S else S ||| (1 <<< colorIdx c)) < 64 := by decide

theorem fold_state (l : List Char) (hl : ∀ c ∈ l, c ∈ cellChars) :
    ∀ m₁ m₂ S, S < 64 → m₁ = gmx S → m₂ = gmn S →
      l.foldl (fun m c => max m (code c)) m₁ = gmx (l.foldl (fun S c => if c = '?' then S else S ||| (1 <<< colorIdx c)) S) ∧
      l.foldl (fun m c => min m (code c ^^^ 0x80)) m₂ = gmn (l.foldl (fun S c => if c = '?' then S else S ||| (1 <<< colorIdx c)) S) ∧
      l.foldl (fun S c => if c = '?' then S else S ||| (1 <<< colorIdx c)) S < 64 := by
  induction l with
  | nil => intro m₁ m₂ S hS h1 h2; exact ⟨h1, h2, hS⟩
  | cons c l ih =>
    intro m₁ m₂ S hS h1 h2
    have hc := hl c (by simp)
    simp only [List.foldl_cons]
    exact ih (fun x hx => hl x (by simp [hx])) _ _ _ (step_lt S hS c hc)
      (by rw [h1]; exact (step_ok S hS c hc).1) (by rw [h2]; exact (step_ok S hS c hc).2)

/-- At the end: max ^ 0x80 = min exactly when the mask has at most one color. -/
def bit (S i : Nat) : Bool := (S >>> i) % 2 == 1

/-- At most one of the six color bits is set. -/
def atMostOne (S : Nat) : Bool := (List.range 6).all fun i => (List.range 6).all fun j => !(bit S i && bit S j) || i == j

theorem final_ok : ∀ S < 64, (gmx S ^^^ 0x80 == gmn S) = atMostOne S := by
  decide

theorem seen_bit (l : List Char) (hl : ∀ c ∈ l, c ∈ cellChars) :
    ∀ S, S < 64 → ∀ i < 6,
      (bit (l.foldl (fun S c => if c = '?' then S else S ||| (1 <<< colorIdx c)) S) i = true ↔
        (bit S i = true ∨ ∃ c ∈ l, c ≠ '?' ∧ colorIdx c = i)) := by
  induction l with
  | nil => intro S _ i _; simp
  | cons c l ih =>
    intro S hS i hi
    have hc := hl c (by simp)
    simp only [List.foldl_cons]
    rw [ih (fun x hx => hl x (by simp [hx])) _ (step_lt S hS c hc) i hi]
    have key : ∀ S < 64, ∀ c ∈ cellChars, ∀ i < 6,
        (bit (if c = '?' then S else S ||| (1 <<< colorIdx c)) i = true ↔
          (bit S i = true ∨ (c ≠ '?' ∧ colorIdx c = i))) := by decide
    rw [key S hS c hc i hi]
    constructor
    · rintro ((h | h) | ⟨d, hd, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, by simp, h⟩
      · exact Or.inr ⟨d, by simp [hd], h⟩
    · rintro (h | ⟨d, hd, h⟩)
      · exact Or.inl (Or.inl h)
      · simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨d, hd, h⟩

theorem colorIdx_inj : ∀ a ∈ cellChars, ∀ b ∈ cellChars, a ≠ '?' → b ≠ '?' → colorIdx a = colorIdx b → a = b := by
  decide

theorem colorIdx_lt : ∀ a ∈ cellChars, a ≠ '?' → colorIdx a < 6 := by decide

/-- The exact check, one column: max ^ 0x80 = min exactly when the column's colors are all equal. -/
theorem exact_column (l : List Char) (hl : ∀ c ∈ l, c ∈ cellChars) :
    (mx l ^^^ 0x80 == mn l) = decide (∀ a ∈ l, ∀ b ∈ l, a ≠ '?' → b ≠ '?' → a = b) := by
  obtain ⟨h1, h2, h3⟩ := fold_state l hl 0x7e 0xfe 0 (by decide) (by decide) (by decide)
  simp only [mx, mn]
  rw [h1, h2, final_ok _ h3]
  have hb := seen_bit l hl 0 (by decide)
  have h0 : ∀ i, bit 0 i = false := by intro i; simp [bit]
  have amo : ∀ S, atMostOne S = true ↔ ∀ i < 6, ∀ j < 6, bit S i = true → bit S j = true → i = j := by
    intro S
    simp only [atMostOne, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_iff_eq]
    constructor
    · intro h i hi j hj bi bj
      rcases h i hi j hj with (h | h) | h
      · simp [h] at bi
      · simp [h] at bj
      · exact h
    · intro h i hi j hj
      by_cases hij : i = j
      · exact Or.inr hij
      · left
        cases hbi : bit S i <;> cases hbj : bit S j <;> simp
        exact hij (h i hi j hj hbi hbj)
  apply Bool.eq_iff_iff.2
  rw [amo]
  simp only [decide_eq_true_iff]
  constructor
  · intro h a ha b hb' qa qb
    apply colorIdx_inj a (hl a ha) b (hl b hb') qa qb
    exact h _ (colorIdx_lt a (hl a ha) qa) _ (colorIdx_lt b (hl b hb') qb)
      ((hb _ (colorIdx_lt a (hl a ha) qa)).2 (Or.inr ⟨a, ha, qa, rfl⟩))
      ((hb _ (colorIdx_lt b (hl b hb') qb)).2 (Or.inr ⟨b, hb', qb, rfl⟩))
  · intro h i hi j hj bi bj
    rcases (hb i hi).1 bi with bi | ⟨a, ha, qa, rfl⟩
    · simp [h0] at bi
    rcases (hb j hj).1 bj with bj | ⟨b, hb', qb, rfl⟩
    · simp [h0] at bj
    rw [h a ha b hb' qa qb]

/-! ### Part 1: the cost of a short line from its conflicting distances -/

/-- Cells i and i + d are both colors and differ. -/
def conflictAt (s : List Cell) (d : Nat) : Bool :=
  (List.range 8).any fun i => match s[i]?, s[i + d]? with
    | some (some a), some (some b) => a != b
    | _, _ => false

/-- Some distance in 1..7 that p divides has a conflict. -/
def bad (s : List Cell) (p : Nat) : Bool := (List.range' 1 7).any fun d => d % p == 0 && conflictAt s d

theorem fits_iff_not_bad (s : List Cell) (hs : s.length ≤ 8) (p : Nat) (hp : 1 ≤ p) :
    Fits s p ↔ bad s p = false := by
  constructor
  · intro ⟨_, hf⟩
    apply Classical.byContradiction; intro hb
    simp only [Bool.not_eq_false, bad, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨d, ⟨hd1, hd2⟩, hdp, hc⟩ := hb
    simp only [conflictAt, List.any_eq_true, List.mem_range] at hc
    obtain ⟨i, hi, hc⟩ := hc
    split at hc
    · rename_i a b ha hb
      have := hf i (i + d) a b ha hb (by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mod_eq_zero hdp)]; simp)
      simp [this] at hc
    · simp at hc
  · intro hb
    refine ⟨hp, fun i j a b ha hb' hij => ?_⟩
    have hi : i < s.length := by
      apply Classical.byContradiction; intro h; rw [List.getElem?_eq_none (by omega)] at ha; simp at ha
    have hj : j < s.length := by
      apply Classical.byContradiction; intro h; rw [List.getElem?_eq_none (by omega)] at hb'; simp at hb'
    apply Classical.byContradiction; intro hab
    -- the pair, in increasing order, is a conflict at distance |j - i|, which p divides
    have key : ∀ i j a b, i < j → j < s.length → s[i]? = some (some a) → s[j]? = some (some b) → a ≠ b →
        i % p = j % p → bad s p = true := by
      intro i j a b hlt hj ha hb hab hij
      simp only [bad, List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, beq_iff_eq]
      refine ⟨j - i, ⟨by omega, by omega⟩, ?_, ?_⟩
      · exact Nat.sub_mod_eq_zero_of_mod_eq hij.symm
      · simp only [conflictAt, List.any_eq_true, List.mem_range]
        refine ⟨i, by omega, ?_⟩
        rw [show i + (j - i) = j by omega, ha, hb]
        simpa using hab
    rcases Nat.lt_trichotomy i j with h | h | h
    · rw [key i j a b h hj ha hb' hab hij] at hb; simp at hb
    · subst h; rw [ha] at hb'; simp at hb'; exact hab hb'
    · rw [key j i b a h hi hb' ha (Ne.symm hab) hij.symm] at hb; simp at hb

theorem fits_big (s : List Cell) (hs : s.length ≤ 8) (p : Nat) (hp : 8 ≤ p) : Fits s p := by
  refine ⟨by omega, fun i j a b ha hb hij => ?_⟩
  have hi : i < s.length := by
    apply Classical.byContradiction; intro h; rw [List.getElem?_eq_none (by omega)] at ha; simp at ha
  have hj : j < s.length := by
    apply Classical.byContradiction; intro h; rw [List.getElem?_eq_none (by omega)] at hb; simp at hb
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
  subst hij; rw [ha] at hb; simpa using hb

/-- For bs = [b 1, ..., b 7]: the least p with b p = false, else 8. -/
def least (bs : List Bool) : Nat := (bs.findIdx? (· == false)).elim 8 (· + 1)

/-- 1 + the number of q in 1..7 with b 1, ..., b q all true. -/
def onePlusCount (bs : List Bool) : Nat := 1 + ((List.range' 1 7).filter fun q => (bs.take q).all id).length

/-- Every list of 7 booleans. -/
def all7 : List (List Bool) :=
  (List.range 7).foldl (fun acc _ => acc.flatMap fun l => [false :: l, true :: l]) [[]]

theorem mem_all7 (bs : List Bool) (h : bs.length = 7) : bs ∈ all7 := by
  match bs, h with
  | [a, b, c, d, e, f, g], _ => cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

set_option maxRecDepth 20000 in
/-- The facts about least, over all 128 cases. -/
theorem least_facts : ∀ bs ∈ all7, least bs = onePlusCount bs ∧ 1 ≤ least bs ∧ least bs ≤ 8 ∧
    (least bs ≤ 7 → bs[least bs - 1]? = some false) ∧ ∀ p < 8, 1 ≤ p → p < least bs → bs[p - 1]? = some true := by
  decide

/-- The cost of a line of at most 8 cells: the least p with no conflict at a distance p divides. -/
theorem cost_eq_least (s : List Cell) (hs : s.length ≤ 8)
    (hc : ∀ (i : Nat) (c : Char), s[i]? = some (some c) → c ∈ colors) :
    cost s = least ((List.range' 1 7).map (bad s)) := by
  let bs := (List.range' 1 7).map (bad s)
  have hlen : bs.length = 7 := by simp [bs]
  obtain ⟨_, h1, h8, hfalse, htrue⟩ := least_facts bs (mem_all7 bs hlen)
  have hget : ∀ p, 1 ≤ p → p ≤ 7 → bs[p - 1]? = some (bad s p) := by
    intro p h1 h7
    have hr : (List.range' 1 7)[p - 1]? = some p := by
      rw [List.getElem?_range' (by omega : p - 1 < 7)]; congr 1; omega
    simp only [bs, List.getElem?_map, hr, Option.map_some]
  have hfit : Fits s (least bs) := by
    by_cases h7 : least bs ≤ 7
    · have := hfalse h7
      rw [hget _ h1 h7] at this
      exact (fits_iff_not_bad s hs _ h1).2 (Option.some.inj this)
    · exact fits_big s hs _ (by omega)
  have hmin : MinCost s (least bs) := by
    refine ⟨⟨build s (least bs), build_length s _, fits_prints hfit hc⟩, fun t ht => ?_⟩
    have hf := prints_fits ht
    apply Classical.byContradiction; intro hlt
    have hp := hf.1
    have := htrue t.length (by omega) hp (by omega)
    rw [hget _ hp (by omega)] at this
    have hb := Option.some.inj this
    rw [(fits_iff_not_bad s hs _ hp).1 hf] at hb
    exact Bool.noConfusion hb
  exact minCost_unique (cost_spec s hc) hmin

/-- The count the kernels add: cost = 1 + #{q in 1..7 : bad 1, ..., bad q}. -/
theorem cost_eq_one_add_count (s : List Cell) (hs : s.length ≤ 8)
    (hc : ∀ (i : Nat) (c : Char), s[i]? = some (some c) → c ∈ colors) :
    cost s = onePlusCount ((List.range' 1 7).map (bad s)) := by
  rw [cost_eq_least s hs hc]
  exact (least_facts _ (mem_all7 _ (by simp))).1

end Day04.Roofline2
