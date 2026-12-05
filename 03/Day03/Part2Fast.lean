/-
Advent of Code 2026, Day 3, part 2: a fast algorithm, proved equal to the specification.
AI-assisted (Claude), human review required.

A canonical square with edge `(a, b)` and top corner in row `s` has its corners in rows `s + b`,
`s + a + b`, `s + a` and `s` (`cornersR`). With the rows as numbers (`rowMask`, from part 1), the
columns `c` where all four are trees are the set bits of

    m₀ &&& (m₁ >>> b) &&& (m₂ >>> (a + b)) &&& (m₃ >>> a)

so the answer is a sum of popcounts over `a`, `b` and `s` (`fastM2`, `fast2`), and
`fast2_eq : fast2 g = answer2 g`. Pairing the list of row numbers with itself dropped by `b`,
`a + b` and `a` walks the four rows together (`zip_drop`).
-/
import Day03.Part2
import Day03.Fast

namespace Day03

/-- Canonical squares with edge `(a, b)` whose four corner rows have numbers `m₀ … m₃`. -/
def pairCount2 (w a b m0 m1 m2 m3 : Nat) : Nat :=
  pop w (m0 &&& (m1 >>> b) &&& (m2 >>> (a + b)) &&& (m3 >>> a))

/-- For one `a`: the squares with edge `(a, b)` for every `b`, over row numbers `ms`. -/
def fastA (w : Nat) (ms : List Nat) (a : Nat) : Nat :=
  ((List.range ms.length).map fun b =>
    (List.zipWith (fun p q => pairCount2 w a b p.1 p.2 q.1 q.2)
      (List.zip (ms.drop b) (ms.drop (a + b))) (List.zip (ms.drop a) ms)).sum).sum

/-- The fast algorithm on the row numbers `ms` of a map `w` wide. -/
def fastM2 (w : Nat) (ms : List Nat) : Nat :=
  ((List.range' 1 ms.length).map (fastA w ms)).sum

def fast2 (g : Grid) : Nat := fastM2 (width g) (g.map rowMask)

theorem zip_drop_zip_drop (f : Nat × Nat → Nat × Nat → Nat) (ms : List Nat) (a b : Nat) :
    List.zipWith f (List.zip (ms.drop b) (ms.drop (a + b))) (List.zip (ms.drop a) ms)
      = (List.range (ms.length - a - b)).map fun s =>
          f (ms.getD (s + b) 0, ms.getD (s + a + b) 0) (ms.getD (s + a) 0, ms.getD s 0) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_zipWith, List.length_zip, List.length_drop] at h1
    simp only [List.getElem_zipWith, List.getElem_zip, List.getElem_drop, List.getElem_map,
      List.getElem_range, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    congr 2 <;> congr 1 <;> omega

theorem length_squaresAt2 (g : Grid) (a b s : Nat) :
    (squaresAt2 g a b s).length
      = pairCount2 (width g) a b (rowMask (g.getD (s + b) [])) (rowMask (g.getD (s + a + b) []))
          (rowMask (g.getD (s + a) [])) (rowMask (g.getD s [])) := by
  rw [pairCount2, pop_eq, squaresAt2]
  congr 2
  funext c
  simp only [cornersR, tree_eq_testBit, Nat.testBit_and, Nat.testBit_shiftRight]
  rw [Nat.add_comm b c, Nat.add_comm (a + b) c, Nat.add_comm a c, Nat.add_assoc c a b]

theorem fast2_eq (g : Grid) : fast2 g = answer2 g := by
  simp only [fast2, fastM2, answer2, squares2, List.length_flatMap, List.length_map]
  have hl : (g.map rowMask).length = height g := by simp [height]
  rw [show g.length = height g from rfl]
  congr 1
  apply List.map_congr_left
  intro a _
  unfold fastA
  rw [hl]
  congr 1
  apply List.map_congr_left
  intro b _
  rw [zip_drop_zip_drop, List.length_map, show g.length = height g from rfl]
  congr 1
  apply List.map_congr_left
  intro s _
  simp only [getD_map_rowMask, length_squaresAt2]

end Day03
