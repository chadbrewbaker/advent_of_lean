/-
Advent of Code 2026, Day 3, part 1: a fast algorithm, proved equal to the specification.
AI-assisted (Claude), human review required.

Store each row as a number whose bit `c` is the tree in column `c` (`rowMask`). For rows `a` (row
`r`) and `b` (row `r + d`), the squares of side `d` with top row `r` are exactly the set bits of

    a &&& (a >>> d) &&& b &&& (b >>> d)

(bit `c` needs trees at `c` and `c + d` in both rows). So the answer is a sum of popcounts over
the pairs of rows `d` apart, `fast`: `fast_eq : fast g = answer g`. On a 141 × 141 map that is
9,870 row pairs instead of 2.8 million corner checks, and it is what the kernel evaluates to
check the answer for the puzzle input.

* `rowMask`, `testBit_rowMask` : the row as a number, bit by bit.
* `pop k n`, `pop_eq`          : the number of set bits of `n` below bit `k`.
* `pairCount`, `fastM`, `fast` : the algorithm; `fast_eq`.
-/
import Day03.Spec

namespace Day03

/-- A row as a number: bit `c` is the tree in column `c`. -/
def rowMask : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * rowMask bs

theorem testBit_rowMask (row : List Bool) (c : Nat) :
    (rowMask row).testBit c = row.getD c false := by
  induction row generalizing c with
  | nil => simp [rowMask]
  | cons b bs ih =>
    cases c with
    | zero =>
      simp only [rowMask, Nat.testBit_zero, List.getD_cons_zero]
      cases b <;> simp <;> omega
    | succ c =>
      rw [Nat.testBit_succ, List.getD_cons_succ, ← ih]
      congr 1
      simp only [rowMask]
      cases b <;> simp <;> omega

/-- The number of set bits of `n` among bits `0 … k - 1`. -/
def pop : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => if n = 0 then 0 else n % 2 + pop k (n / 2)

theorem pop_eq (k n : Nat) : pop k n = ((List.range k).filter n.testBit).length := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.filter_cons, List.filter_map, pop]
    by_cases h0 : n = 0
    · subst h0; simp [Function.comp_def]; rw [List.filter_eq_nil_iff.2 (by simp)]; rfl
    · rw [if_neg h0, ih (n / 2)]
      have hf : List.filter (n.testBit ∘ Nat.succ) (List.range k)
          = List.filter (n / 2).testBit (List.range k) := by
        congr 1; funext i; simp [Nat.testBit_succ]
      rw [hf]
      by_cases h1 : n.testBit 0 = true
      · rw [if_pos h1]
        simp only [List.length_cons, List.length_map]
        rw [Nat.testBit_zero] at h1; simp at h1; omega
      · rw [if_neg h1]
        simp only [List.length_map]
        rw [Nat.testBit_zero] at h1; simp at h1; omega

/-- Squares of side `d` whose top row has mask `a` and bottom row mask `b`, on a map `w` wide. -/
def pairCount (w d a b : Nat) : Nat := pop (w - d) (a &&& (a >>> d) &&& b &&& (b >>> d))

/-- The fast algorithm on row masks `ms` of a map `w` wide: for each side `d`, pair every row with
the row `d` below it. -/
def fastM (w : Nat) (ms : List Nat) : Nat :=
  ((List.range' 1 w).map fun d => (List.zipWith (pairCount w d) ms (ms.drop d)).sum).sum

/-- The fast algorithm on a map. -/
def fast (g : Grid) : Nat := fastM (width g) (g.map rowMask)

theorem getD_map_rowMask (g : Grid) (r : Nat) :
    (g.map rowMask).getD r 0 = rowMask (g.getD r []) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases g[r]? <;> rfl

theorem tree_eq_testBit (g : Grid) (r c : Nat) :
    tree g r c = (rowMask (g.getD r [])).testBit c := by
  rw [testBit_rowMask]; rfl

/-- One row pair: the popcount counts the squares of side `d` with top row `r`. -/
theorem length_squaresAt (g : Grid) (d r : Nat) :
    (squaresAt g d r).length
      = pairCount (width g) d (rowMask (g.getD r [])) (rowMask (g.getD (r + d) [])) := by
  rw [pairCount, pop_eq, squaresAt]
  congr 2
  funext c
  simp only [corners, tree_eq_testBit, Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm d c]

theorem zipWith_drop (f : Nat → Nat → Nat) (ms : List Nat) (d : Nat) :
    List.zipWith f ms (ms.drop d)
      = (List.range (ms.length - d)).map fun r => f (ms.getD r 0) (ms.getD (r + d) 0) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_drop, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD]
    simp only [List.length_zipWith, List.length_drop] at h1
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    simp [Nat.add_comm d i]

theorem fast_eq (g : Grid) : fast g = answer g := by
  simp only [fast, fastM, answer, squares, List.length_flatMap, List.length_map]
  congr 1
  apply List.map_congr_left
  intro d _
  rw [zipWith_drop, List.length_map]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [length_squaresAt, getD_map_rowMask, getD_map_rowMask]

end Day03
