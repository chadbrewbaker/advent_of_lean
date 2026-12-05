/-
Advent of Code 2026, Day 3: the corner sweep (v3 of `03/perf/day03_fast.c`), proved equal to the
specification for both parts.
AI-assisted (Claude), human review required.

**Part 2.** Fix the first corner `p₀ = (r, c)` of a canonical square (a tree) and the row step `a`
of its edge. As `b` runs over `0, 1, 2, …` the other corners move along three lines of the map:

* `p₁ = (r + a, c + b)` along row `r + a`: bit `b` of `R[r + a] >>> c`;
* `p₃ = (r − b, c + a)` up column `c + a`: bit `b` of `colRev (c + a) >>> (H − 1 − r)`, where
  `colRev col` has bit `j` = the tree at row `H − 1 − j` (`testBit_colRev`);
* `p₂ = (r + a − b, c + a + b)` up the anti-diagonal `d = r + c + 2a`: bit `b` of
  `antiJ d >>> ⌊(c + H − 1 − r) / 2⌋`, where `antiJ d` has bit `j` = the cell of the anti-diagonal
  at row `⌊(d + H − 1) / 2⌋ − j` (`testBit_antiJ`). This index moves by one along the
  anti-diagonal, and its start is the same for every `a`: that is what lets the C code fix all
  three shifts for a given `p₀`.

So the squares with first corner `p₀` and row step `a` are the set bits of one AND of three
shifted lines (`sweepBs_pop`), and

* `answer2_eq_sweep2` : `answer2 g` is the sum of those popcounts over trees `p₀` and steps `a`.

**Part 1.** A grid-aligned square is its top-left corner `p₀ = (r, c)` and side `a`; the other
corners are on column `c`, row `r` and the diagonal through `p₀`, at step `a`:

* `answer_eq_sweep1` : `answer g` is the sum over trees `p₀` of the popcount of
  `colMask c >>> (r + 1)`, `R[r] >>> (c + 1)` and `diagMask (c + H − 1 − r) >>> (r + 1)` ANDed.

Both are proved by listing the squares in the sweep's order (`sweepList`, `sweep1List`), showing
the lists hold exactly the squares of the specification with no repeats, and counting.
-/
import Day03.Part2
import Day03.Fast
import Day03.Full

namespace Day03

/-! ### Lines as numbers -/

theorem getD_map_range (n : Nat) (f : Nat → Bool) (j : Nat) :
    ((List.range n).map f).getD j false = (decide (j < n) && f j) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : j < n
  · rw [List.getElem?_eq_getElem (by simpa using h)]; simp [h]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]

/-- Column `col` read upwards: bit `j` is the tree at row `H − 1 − j`. -/
def colRev (g : Grid) (col : Nat) : Nat :=
  rowMask ((List.range (height g)).map fun j => tree g (height g - 1 - j) col)

/-- Column `col` read downwards: bit `i` is the tree at row `i`. -/
def colMask (g : Grid) (col : Nat) : Nat :=
  rowMask ((List.range (height g)).map fun i => tree g i col)

/-- Anti-diagonal `d` (row + column = `d`): bit `j` is the cell at row `⌊(d + H − 1)/2⌋ − j`. -/
def antiJ (g : Grid) (d : Nat) : Nat :=
  rowMask ((List.range ((d + height g - 1) / 2 + 1)).map fun j =>
    decide ((d + height g - 1) / 2 - j ≤ d) && tree g ((d + height g - 1) / 2 - j) (d - ((d + height g - 1) / 2 - j)))

/-- Diagonal `e` (column − row = `e − (H − 1)`): bit `i` is the cell at row `i`. -/
def diagMask (g : Grid) (e : Nat) : Nat :=
  rowMask ((List.range (height g)).map fun i => decide (height g - 1 ≤ i + e) && tree g i (i + e - (height g - 1)))

theorem testBit_colRev (g : Grid) (col j : Nat) :
    (colRev g col).testBit j = (decide (j < height g) && tree g (height g - 1 - j) col) := by
  rw [colRev, testBit_rowMask, getD_map_range]

theorem testBit_colMask (g : Grid) (col i : Nat) :
    (colMask g col).testBit i = (decide (i < height g) && tree g i col) := by
  rw [colMask, testBit_rowMask, getD_map_range]

theorem testBit_antiJ (g : Grid) (d j : Nat) :
    (antiJ g d).testBit j = (decide (j < (d + height g - 1) / 2 + 1) &&
      (decide ((d + height g - 1) / 2 - j ≤ d) && tree g ((d + height g - 1) / 2 - j) (d - ((d + height g - 1) / 2 - j)))) := by
  rw [antiJ, testBit_rowMask, getD_map_range]

theorem testBit_diagMask (g : Grid) (e i : Nat) :
    (diagMask g e).testBit i = (decide (i < height g) &&
      (decide (height g - 1 ≤ i + e) && tree g i (i + e - (height g - 1)))) := by
  rw [diagMask, testBit_rowMask, getD_map_range]

/-! ### Part 2 -/

/-- The steps `b` of the squares with first corner `(r, c)` and row step `a`. -/
def sweepBs (g : Grid) (r c a : Nat) : List Nat :=
  (List.range (width g)).filter fun b =>
    tree g (r + a) (c + b) && (decide (b ≤ r + a) && tree g (r + a - b) (c + a + b)) &&
      (decide (b ≤ r) && tree g (r - b) (c + a))

/-- The squares in the sweep's order: first corner, then row step, then `b`. -/
def sweepList (g : Grid) : List (Int × Int × Int × Int) :=
  (List.range (height g)).flatMap fun r => (List.range (width g)).flatMap fun c =>
    if tree g r c then
      (List.range' 1 (height g)).flatMap fun a => (sweepBs g r c a).map fun (b : Nat) => ((r : Int), (c : Int), (a : Int), (b : Int))
    else []

theorem cornersR_shift (g : Grid) {r c a b : Nat} (hb : b ≤ r) :
    cornersR g (r - b) c a b = (tree g r c && tree g (r + a) (c + b) && tree g (r + a - b) (c + a + b) && tree g (r - b) (c + a)) := by
  unfold cornersR
  rw [show r - b + b = r by omega, show r - b + a + b = r + a by omega, show r - b + a = r + a - b by omega]

theorem mem_sweepList {g : Grid} {t : Int × Int × Int × Int} : t ∈ sweepList g ↔ t ∈ squares2 g := by
  obtain ⟨R, C, A, B⟩ := t
  constructor
  · intro h
    simp only [sweepList, sweepBs, List.mem_flatMap, List.mem_range, List.mem_range'_1] at h
    obtain ⟨r, hr, c, hc, h⟩ := h
    split at h
    · rename_i htree
      simp only [List.mem_flatMap, List.mem_range'_1, List.mem_map, List.mem_filter, List.mem_range,
        Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨a, ⟨ha1, _⟩, b, ⟨_, ⟨⟨h1, hb2, h2⟩, hb3, h3⟩⟩, rfl, rfl, rfl, rfl⟩ := h
      rw [mem_squares2]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have e : ((r : Nat) : Int) = (((r - b) + b : Nat) : Int) := by congr 1; omega
      rw [e, isSq_iff_cornersR g (r - b) c a b (by omega), cornersR_shift g hb3]
      simp [htree, h1, h2, h3]
    · simp at h
  · intro h
    simp only [squares2, squaresAt2, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, List.mem_range'_1, Prod.mk.injEq] at h
    obtain ⟨a, ⟨ha1, _⟩, b, hbH, s, hs, c, ⟨hcW, hc⟩, rfl, rfl, rfl, rfl⟩ := h
    have hb := cornersR_bounds hc
    have hc' := hc
    rw [show s = s + b - b by omega, cornersR_shift g (by omega)] at hc'
    simp only [Bool.and_eq_true] at hc'
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc'
    simp only [sweepList, sweepBs, List.mem_flatMap, List.mem_range, List.mem_range'_1]
    refine ⟨s + b, by omega, c, hcW, ?_⟩
    rw [if_pos h0]
    simp only [List.mem_flatMap, List.mem_range'_1, List.mem_map, List.mem_filter, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨a, ⟨ha1, by omega⟩, b, ⟨by omega, ⟨⟨h1, by omega, h2⟩, by omega, h3⟩⟩, by simp⟩

theorem sweepList_nodup (g : Grid) : (sweepList g).Nodup := by
  unfold sweepList
  refine nodup_flatMap_key (fun t => t.1.toNat) List.nodup_range ?_ ?_
  · intro r _
    refine nodup_flatMap_key (fun t => t.2.1.toNat) List.nodup_range ?_ ?_
    · intro c _
      split
      · refine nodup_flatMap_key (fun t => t.2.2.1.toNat) List.nodup_range' ?_ ?_
        · intro a _
          exact nodup_map_of_inj (List.nodup_range.filter _) (fun x y e => by simp at e; omega)
        · intro a _ y hy
          simp only [List.mem_map] at hy
          obtain ⟨b, _, rfl⟩ := hy
          simp
      · exact List.nodup_nil
    · intro c _ y hy
      simp only [List.mem_flatMap] at hy
      split at hy
      · simp only [List.mem_flatMap, List.mem_map] at hy
        obtain ⟨a, _, b, _, rfl⟩ := hy
        simp
      · simp at hy
  · intro r _ y hy
    simp only [List.mem_flatMap] at hy
    obtain ⟨c, _, hy⟩ := hy
    split at hy
    · simp only [List.mem_flatMap, List.mem_map] at hy
      obtain ⟨a, _, b, _, rfl⟩ := hy
      simp
    · simp at hy

/-- Part 2's answer is the number of squares in the sweep's order. -/
theorem answer2_eq_sweepList (g : Grid) : answer2 g = (sweepList g).length := by
  unfold answer2
  apply Nat.le_antisymm
  · exact nodup_length_le (squares2_nodup g) (fun t ht => mem_sweepList.2 ht)
  · exact nodup_length_le (sweepList_nodup g) (fun t ht => mem_sweepList.1 ht)

/-- The `b`'s of one first corner and row step are the set bits of three shifted lines ANDed. -/
theorem sweepBs_pop (g : Grid) {r : Nat} (hr : r < height g) (c a : Nat) :
    (sweepBs g r c a).length =
      pop (width g) ((rowMask (g.getD (r + a) []) >>> c) &&& (colRev g (c + a) >>> (height g - 1 - r)) &&&
        (antiJ g (r + c + 2 * a) >>> ((c + height g - 1 - r) / 2))) := by
  rw [pop_eq, sweepBs]
  congr 1
  apply List.filter_congr
  intro b _
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_rowMask, testBit_colRev, testBit_antiJ]
  have e1 : (r + c + 2 * a + height g - 1) / 2 = (c + height g - 1 - r) / 2 + (r + a) := by omega
  rw [e1]
  have e2 : (c + height g - 1 - r) / 2 + (r + a) - ((c + height g - 1 - r) / 2 + b) = r + a - b := by omega
  rw [e2, Nat.add_comm c b]
  rw [show (tree g (r + a) (b + c) : Bool) = (g.getD (r + a) []).getD (c + b) false by
    rw [Nat.add_comm b c]; rfl]
  by_cases h1 : b ≤ r
  · have e3 : height g - 1 - (height g - 1 - r + b) = r - b := by omega
    have e4 : r + c + 2 * a - (r + a - b) = c + a + b := by omega
    simp only [e3, e4, show height g - 1 - r + b < height g by omega,
      show (c + height g - 1 - r) / 2 + b < (c + height g - 1 - r) / 2 + (r + a) + 1 by omega,
      show r + a - b ≤ r + c + 2 * a by omega, h1, show b ≤ r + a by omega, decide_true, Bool.true_and]
    rw [Nat.add_comm b c]
    cases tree g (r + a - b) (c + a + b) <;> cases tree g (r - b) (c + a) <;> simp
  · simp only [show ¬(height g - 1 - r + b < height g) by omega, h1, decide_false, Bool.false_and,
      Bool.and_false]

/-- Part 2 as the C code's v3 computes it: for each tree `(r, c)` and row step `a`, one popcount. -/
theorem answer2_eq_sweep2 (g : Grid) :
    answer2 g = ((List.range (height g)).map fun r => ((List.range (width g)).map fun c =>
      if tree g r c then ((List.range' 1 (height g)).map fun a =>
        pop (width g) ((rowMask (g.getD (r + a) []) >>> c) &&& (colRev g (c + a) >>> (height g - 1 - r)) &&&
          (antiJ g (r + c + 2 * a) >>> ((c + height g - 1 - r) / 2)))).sum
      else 0).sum).sum := by
  rw [answer2_eq_sweepList, sweepList, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro c _
  split
  · rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro a _
    rw [List.length_map, sweepBs_pop g hr]
  · rfl

/-! ### Part 1 -/

/-- The sides `a` of the grid-aligned squares with top-left corner `(r, c)`. -/
def sweep1As (g : Grid) (r c : Nat) : List Nat :=
  (List.range (width g)).filter fun i =>
    tree g (r + (i + 1)) c && tree g r (c + (i + 1)) && tree g (r + (i + 1)) (c + (i + 1))

def sweep1List (g : Grid) : List (Nat × Nat × Nat) :=
  (List.range (height g)).flatMap fun r => (List.range (width g)).flatMap fun c =>
    if tree g r c then (sweep1As g r c).map fun i => (r, c, i + 1) else []

theorem mem_sweep1List {g : Grid} {t : Nat × Nat × Nat} : t ∈ sweep1List g ↔ t ∈ squares g := by
  obtain ⟨r, c, d⟩ := t
  rw [mem_squares]
  constructor
  · intro h
    simp only [sweep1List, List.mem_flatMap, List.mem_range] at h
    obtain ⟨r', _, c', _, h⟩ := h
    split at h
    · rename_i htree
      simp only [sweep1As, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
        Bool.and_eq_true] at h
      obtain ⟨i, ⟨_, ⟨h1, h2⟩, h3⟩, rfl, rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      simp [corners, htree, h1, h2, h3]
    · simp at h
  · rintro ⟨hd, hc⟩
    have hb := corners_bounds hc
    simp only [corners, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hc
    simp only [sweep1List, List.mem_flatMap, List.mem_range]
    refine ⟨r, by omega, c, by omega, ?_⟩
    rw [if_pos h0]
    simp only [sweep1As, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true]
    refine ⟨d - 1, ⟨by omega, ⟨?_, ?_⟩, ?_⟩, by rw [show d - 1 + 1 = d by omega]⟩ <;>
      rw [show d - 1 + 1 = d by omega] <;> assumption

theorem sweep1List_nodup (g : Grid) : (sweep1List g).Nodup := by
  unfold sweep1List
  refine nodup_flatMap_key (fun t => t.1) List.nodup_range ?_ ?_
  · intro r _
    refine nodup_flatMap_key (fun t => t.2.1) List.nodup_range ?_ ?_
    · intro c _
      split
      · exact nodup_map_of_inj (List.nodup_range.filter _) (fun x y e => by simp at e; omega)
      · exact List.nodup_nil
    · intro c _ y hy
      split at hy
      · simp only [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; rfl
      · simp at hy
  · intro r _ y hy
    simp only [List.mem_flatMap] at hy
    obtain ⟨c, _, hy⟩ := hy
    split at hy
    · simp only [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; rfl
    · simp at hy

theorem sweep1As_pop (g : Grid) {r c : Nat} (hr : r < height g) :
    (sweep1As g r c).length =
      pop (width g) ((colMask g c >>> (r + 1)) &&& (rowMask (g.getD r []) >>> (c + 1)) &&&
        (diagMask g (c + height g - 1 - r) >>> (r + 1))) := by
  rw [pop_eq, sweep1As]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_rowMask, testBit_colMask, testBit_diagMask]
  have e : r + 1 + i + (c + height g - 1 - r) - (height g - 1) = c + (i + 1) := by omega
  simp only [e, show height g - 1 ≤ r + 1 + i + (c + height g - 1 - r) by omega, decide_true,
    Bool.true_and, show r + 1 + i = r + (i + 1) by omega, show c + 1 + i = c + (i + 1) by omega]
  by_cases h : r + (i + 1) < height g
  · simp only [h, decide_true, Bool.true_and,
      show height g - 1 ≤ r + (i + 1) + (c + height g - 1 - r) by omega,
      show r + (i + 1) + (c + height g - 1 - r) - (height g - 1) = c + (i + 1) by omega]
    rfl
  · have : tree g (r + (i + 1)) c = false := by
      cases ht : tree g (r + (i + 1)) c
      · rfl
      · exact absurd (tree_bounds ht).1 h
    simp only [h, decide_false, Bool.false_and, this]

/-- Part 1 as the C code's v3 computes it: one popcount for each tree `(r, c)`. -/
theorem answer_eq_sweep1 (g : Grid) :
    answer g = ((List.range (height g)).map fun r => ((List.range (width g)).map fun c =>
      if tree g r c then
        pop (width g) ((colMask g c >>> (r + 1)) &&& (rowMask (g.getD r []) >>> (c + 1)) &&&
          (diagMask g (c + height g - 1 - r) >>> (r + 1)))
      else 0).sum).sum := by
  have : answer g = (sweep1List g).length := by
    unfold answer
    apply Nat.le_antisymm
    · exact nodup_length_le (squares_nodup g) (fun t ht => mem_sweep1List.2 ht)
    · exact nodup_length_le (sweep1List_nodup g) (fun t ht => mem_sweep1List.1 ht)
  rw [this, sweep1List, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro c _
  split
  · rw [List.length_map, sweep1As_pop g hr]
  · rfl

end Day03
