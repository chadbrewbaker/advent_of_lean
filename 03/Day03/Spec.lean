/-
Advent of Code 2026, Day 3 ("Foggy Forest"), part 1: the specification.
AI-assisted (Claude), human review required.

The map is a grid of trees (`#`) and ground (`.`). The puzzle asks how many times four trees sit
exactly at the four corners of a grid-aligned square.

* `Grid`, `tree g r c`        : the map as rows of booleans; `tree` is `false` off the map.
* `IsSquare g r c d`          : the statement: side `d ≥ 1`, top-left corner at row `r`, column `c`,
                                and a tree on each of the four corners.
* `squares g`, `answer g`     : the list of all squares, enumerated side by side, row by row, and its
                                length.
* `mem_squares`               : a triple is in the list exactly when it is a square;
* `squares_nodup`             : and it is listed once. So `answer g` counts the squares of the map.
-/

namespace Day03

/-- A map: a list of rows, each a list of booleans (`true` = tree). Rows may differ in length. -/
abbrev Grid := List (List Bool)

/-- Is there a tree at row `r`, column `c`? Off the map there is none. -/
def tree (g : Grid) (r c : Nat) : Bool := (g.getD r []).getD c false

/-- Trees on all four corners of the square with top-left corner `(r, c)` and side `d`. -/
def corners (g : Grid) (r c d : Nat) : Bool :=
  tree g r c && tree g r (c + d) && tree g (r + d) c && tree g (r + d) (c + d)

/-- The statement: a grid-aligned square of side `d ≥ 1` with a tree on each corner. -/
def IsSquare (g : Grid) (r c d : Nat) : Prop := 0 < d ∧ corners g r c d = true

def height (g : Grid) : Nat := g.length

/-- The length of the longest row. -/
def width (g : Grid) : Nat := g.foldr (fun row w => max row.length w) 0

/-- The columns `c` where a square of side `d` has its top-left corner in row `r`. -/
def squaresAt (g : Grid) (d r : Nat) : List Nat :=
  (List.range (width g - d)).filter (corners g r · d)

/-- All squares `(r, c, d)`: by side `d`, then top row `r`, then left column `c`. -/
def squares (g : Grid) : List (Nat × Nat × Nat) :=
  (List.range' 1 (width g)).flatMap fun d =>
    (List.range (height g - d)).flatMap fun r =>
      (squaresAt g d r).map fun c => (r, c, d)

/-- The puzzle's answer: the number of squares. -/
def answer (g : Grid) : Nat := (squares g).length

theorem length_le_width {g : Grid} {row : List Bool} (h : row ∈ g) : row.length ≤ width g := by
  induction g with
  | nil => simp at h
  | cons x xs ih =>
    simp only [width, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- A tree lies on the map. -/
theorem tree_bounds {g : Grid} {r c : Nat} (h : tree g r c = true) : r < height g ∧ c < width g := by
  unfold tree at h
  simp only [List.getD_eq_getElem?_getD] at h
  cases hr : g[r]? with
  | none => rw [hr] at h; simp at h
  | some row =>
    rw [hr, Option.getD_some] at h
    obtain ⟨hlt, hrow⟩ := List.getElem?_eq_some_iff.1 hr
    have hmem : row ∈ g := hrow ▸ List.getElem_mem hlt
    cases hc : row[c]? with
    | none => rw [hc] at h; simp at h
    | some b =>
      obtain ⟨hc', _⟩ := List.getElem?_eq_some_iff.1 hc
      exact ⟨hlt, Nat.lt_of_lt_of_le hc' (length_le_width hmem)⟩

theorem corners_bounds {g : Grid} {r c d : Nat} (h : corners g r c d = true) :
    r + d < height g ∧ c + d < width g := by
  simp only [corners, Bool.and_eq_true] at h
  exact ⟨(tree_bounds h.2).1, (tree_bounds h.2).2⟩

theorem mem_squares {g : Grid} {r c d : Nat} : (r, c, d) ∈ squares g ↔ IsSquare g r c d := by
  simp only [squares, squaresAt, IsSquare, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨d', ⟨hd1, _⟩, r', _, c', ⟨_, hc⟩, rfl, rfl, rfl⟩
    exact ⟨hd1, hc⟩
  · rintro ⟨hd, hc⟩
    have hb := corners_bounds hc
    exact ⟨d, ⟨hd, by omega⟩, r, by unfold height at *; omega, c, ⟨by omega, hc⟩, rfl, rfl, rfl⟩

theorem squares_nodup (g : Grid) : (squares g).Nodup := by
  unfold squares List.Nodup
  rw [List.pairwise_flatMap]
  constructor
  · intro d _
    rw [List.pairwise_flatMap]
    constructor
    · intro r _
      rw [List.pairwise_map]
      exact (List.nodup_range.filter _).imp fun h e => h (by simpa using e)
    · refine (List.pairwise_lt_range).imp ?_
      intro r₁ r₂ hlt x hx y hy hxy
      simp only [List.mem_map] at hx hy
      obtain ⟨c₁, _, rfl⟩ := hx
      obtain ⟨c₂, _, rfl⟩ := hy
      simp at hxy; omega
  · refine (List.pairwise_lt_range' (s := 1) (n := width g)).imp ?_
    intro d₁ d₂ hlt x hx y hy hxy
    simp only [List.mem_flatMap, List.mem_map] at hx hy
    obtain ⟨_, _, c₁, _, rfl⟩ := hx
    obtain ⟨_, _, c₂, _, rfl⟩ := hy
    simp at hxy; omega

/-- `answer g` is the number of squares: every square is listed, nothing else is, and none twice. -/
theorem answer_spec (g : Grid) :
    (∀ r c d, (r, c, d) ∈ squares g ↔ IsSquare g r c d) ∧ (squares g).Nodup ∧
      answer g = (squares g).length :=
  ⟨fun _ _ _ => mem_squares, squares_nodup g, rfl⟩

end Day03
