/-
Advent of Code 2026, Day 12 ("Unfathomable Workshop"), part 1: the specification.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

A schematic lists rooms. A room has a one-character name, an N × N recursive diagram (room names) and an
N × N mundane diagram (`#` wall, `.` floor). A room deployed k levels deep (a level-k block) is, at level 0,
its mundane diagram; at level k + 1, an N × N grid of level-k blocks, the one in row a and column b being the
room named at (a, b) of its recursive diagram. A level-k block is a square of side N^(k+1); `cell s k x i j`
is the character at row i, column j of room x's level-k block.

The workshop is room T deployed recursively, expanded 8 more times, then deployed mundanely: room T's level-9
block (0 expansions would be its level-1 block, the puzzle's 25 × 25 example). A walk steps up, down, left
or right between floor cells. `MinSteps s k x n`: some walk from a floor cell in the leftmost column of x's
level-k block to one in its rightmost column takes n steps, and none takes fewer. `Answer s n`: that for
room T at level 9.
-/
namespace Day12

/-- A room: its name, its recursive diagram and its mundane diagram (rows, top to bottom). -/
structure Room where
  name : Char
  recur : List (List Char)
  mun : List (List Char)
  deriving Repr, DecidableEq

abbrev Schematic := List Room

/-- The room with this name (the first one listed), if any. -/
def Schematic.room? (s : Schematic) (x : Char) : Option Room := s.find? (·.name == x)

/-- The side of every diagram: the number of rows of the first room's recursive diagram. -/
def Schematic.n (s : Schematic) : Nat := ((s.head?.map (·.recur)).getD []).length

/-- Row i, column j of a diagram ('#' off its edge). -/
def at2 (g : List (List Char)) (i j : Nat) : Char := (g.getD i []).getD j '#'

/-- The character at (i, j) of room x's level-k block. An unlisted room is all wall. -/
def cell (s : Schematic) : Nat → Char → Nat → Nat → Char
  | 0, x, i, j => match s.room? x with
    | some r => at2 r.mun i j
    | none => '#'
  | k + 1, x, i, j =>
    let b := s.n ^ (k + 1)
    match s.room? x with
    | some r => cell s k (at2 r.recur (i / b) (j / b)) (i % b) (j % b)
    | none => '#'

/-- The side of a level-k block. -/
def side (s : Schematic) (k : Nat) : Nat := s.n ^ (k + 1)

/-- (i, j) is a floor cell of room x's level-k block. -/
def Floor (s : Schematic) (k : Nat) (x : Char) (p : Nat × Nat) : Prop :=
  p.1 < side s k ∧ p.2 < side s k ∧ cell s k x p.1 p.2 = '.'

/-- p and q are next to each other. -/
def Adj (p q : Nat × Nat) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

/-- A walk on floor cells, each step to a neighbour. -/
def Walk (s : Schematic) (k : Nat) (x : Char) : List (Nat × Nat) → Prop
  | [] => False
  | [p] => Floor s k x p
  | p :: q :: w => Floor s k x p ∧ Adj p q ∧ Walk s k x (q :: w)

/-- A walk across: it starts in the leftmost column and ends in the rightmost. -/
def Across (s : Schematic) (k : Nat) (x : Char) (w : List (Nat × Nat)) : Prop :=
  Walk s k x w ∧ (w.head?.map (·.2)) = some 0 ∧ (w.getLast?.map (·.2)) = some (side s k - 1)

/-- The fewest steps across room x's level-k block is n. -/
def MinSteps (s : Schematic) (k : Nat) (x : Char) (n : Nat) : Prop :=
  (∃ w, Across s k x w ∧ w.length = n + 1) ∧ ∀ w, Across s k x w → n + 1 ≤ w.length

theorem minSteps_unique {s : Schematic} {k : Nat} {x : Char} {n m : Nat}
    (h : MinSteps s k x n) (h' : MinSteps s k x m) : n = m := by
  obtain ⟨⟨w, hw, hl⟩, hmin⟩ := h
  obtain ⟨⟨w', hw', hl'⟩, hmin'⟩ := h'
  have := hmin w' hw'; have := hmin' w hw; omega

/-- Part 1: room T, eight expansions after the first deployment: its level-9 block. -/
def Answer (s : Schematic) (n : Nat) : Prop := MinSteps s 9 'T' n

theorem answer_unique {s : Schematic} {n m : Nat} (h : Answer s n) (h' : Answer s m) : n = m :=
  minSteps_unique h h'

end Day12
