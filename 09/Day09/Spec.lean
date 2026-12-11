/-
Advent of Code 2026, Day 9 ("Peaceful Parlor"), part 1: the specification.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The board is a grid of tiles: `#` obstructions, `.` damaged traces, and the six trace shapes. Every trace
connects in exactly two of its four directions, and a connection runs between two adjacent traces. So each
edge between adjacent tiles is either connected or not. An edge to an obstruction is not connected, and
nothing connects across the board's border.

What can be deduced is the least set of edge facts closed under three rules (`Derived`):

* `given`: an obstruction or an intact trace fixes all of its edges;
* `two_on`: a tile (not an obstruction) with two edges known connected has no third;
* `two_open`: a tile (not an obstruction) whose other two sides are known unconnected (or the border)
  connects on its remaining two sides.

A damaged tile is deduced as a shape when every one of its sides is known and agrees with the shape. This is
the puzzle's step-by-step deduction, not "forced in every completion": in the puzzle's third example,
8 tiles are forced in every completion yet stay damaged in its answer (checked with z3).

`Answer g n`: n is the total print time of the intact traces and the deduced ones. It has at most one value
(`answer_unique`); when no edge is deduced both ways (`Consistent`) each tile has at most one shape
(`shape_unique`), so a value exists.
-/
namespace Day09

inductive Dir | up | down | left | right
  deriving DecidableEq, Repr

def Dir.all : List Dir := [.up, .down, .left, .right]

theorem Dir.mem_all (d : Dir) : d ∈ Dir.all := by cases d <;> decide

/-- The board: its rows, top to bottom. -/
abbrev Grid := List (List Char)

def Grid.h (g : Grid) : Nat := g.length
def Grid.w (g : Grid) : Nat := (g.headD []).length

/-- The tile in row r, column c (0-based); off the board, an obstruction. -/
def tile (g : Grid) (r c : Nat) : Char := (g.getD r []).getD c '#'

def traces : List Char := ['|', '-', 'F', '7', 'L', 'J']

def isTrace (ch : Char) : Bool := traces.contains ch

/-- The sides a tile connects: none for an obstruction or a damaged trace. -/
def conn : Char → Dir → Bool
  | '|', d => d == .up || d == .down
  | '-', d => d == .left || d == .right
  | 'F', d => d == .down || d == .right
  | '7', d => d == .down || d == .left
  | 'L', d => d == .up || d == .right
  | 'J', d => d == .up || d == .left
  | _, _ => false

/-- Microseconds to print each trace. -/
def cost : Char → Nat
  | '|' => 2 | '-' => 3 | 'F' => 5 | '7' => 7 | 'L' => 11 | 'J' => 13 | _ => 0

/-- An edge between two adjacent tiles: (vertical?, r, c). Vertical edges join (r, c) and (r + 1, c);
horizontal ones join (r, c) and (r, c + 1). -/
abbrev Edge := Bool × Nat × Nat

/-- The edge on side d of tile (r, c), or none at the border. -/
def side (g : Grid) (r c : Nat) : Dir → Option Edge
  | .up => if r = 0 then none else some (true, r - 1, c)
  | .down => if r + 1 < g.h then some (true, r, c) else none
  | .left => if c = 0 then none else some (false, r, c - 1)
  | .right => if c + 1 < g.w then some (false, r, c) else none

/-- What can be deduced: edge e is connected (true) or not (false). -/
inductive Derived (g : Grid) : Edge → Bool → Prop
  | given (r c : Nat) (d : Dir) (e : Edge) :
      r < g.h → c < g.w → side g r c d = some e → (tile g r c = '#' ∨ isTrace (tile g r c) = true) →
      Derived g e (conn (tile g r c) d)
  | two_on (r c : Nat) (d d1 d2 : Dir) (e e1 e2 : Edge) :
      r < g.h → c < g.w → tile g r c ≠ '#' → [d, d1, d2].Nodup →
      side g r c d = some e → side g r c d1 = some e1 → side g r c d2 = some e2 →
      Derived g e1 true → Derived g e2 true → Derived g e false
  | two_open (r c : Nat) (d d2 d3 d4 : Dir) (e : Edge) :
      r < g.h → c < g.w → tile g r c ≠ '#' → [d, d2, d3, d4].Nodup → side g r c d = some e →
      (∀ e3, side g r c d3 = some e3 → Derived g e3 false) →
      (∀ e4, side g r c d4 = some e4 → Derived g e4 false) → Derived g e true

/-- A damaged tile's shape is deduced: every side is known and agrees with it (no connection to the border). -/
def Deduced (g : Grid) (r c : Nat) (ch : Char) : Prop :=
  isTrace ch = true ∧ ∀ d, (side g r c d = none → conn ch d = false) ∧
    ∀ e, side g r c d = some e → Derived g e (conn ch d)

/-- The shape counted at (r, c): an intact trace, or a deduced damaged one. -/
def Shape (g : Grid) (r c : Nat) (ch : Char) : Prop :=
  (isTrace (tile g r c) = true ∧ ch = tile g r c) ∨ (tile g r c = '.' ∧ Deduced g r c ch)

/-- Total print time of the counted shapes, f giving the shape (if any) at each tile. -/
def total (h w : Nat) (f : Nat → Nat → Option Char) : Nat :=
  (List.range h).foldl (fun s r => (List.range w).foldl (fun s c =>
    s + match f r c with
      | some ch => cost ch * (1 + r + 1000 * c)
      | none => 0) s) 0

/-- The puzzle's question. -/
def Answer (g : Grid) (n : Nat) : Prop :=
  ∃ f : Nat → Nat → Option Char,
    (∀ r c ch, r < g.h → c < g.w → (f r c = some ch ↔ Shape g r c ch)) ∧ n = total g.h g.w f

def Consistent (g : Grid) : Prop := ∀ e, ¬ (Derived g e true ∧ Derived g e false)

/-- Two different shapes differ on some side. -/
theorem traces_differ : ∀ a ∈ traces, ∀ b ∈ traces, a ≠ b → ∃ d ∈ Dir.all, conn a d ≠ conn b d := by
  decide

theorem shape_unique {g : Grid} (hc : Consistent g) {r c : Nat} {a b : Char}
    (ha : Shape g r c a) (hb : Shape g r c b) : a = b := by
  rcases ha with ⟨ha1, rfl⟩ | ⟨ht, hda⟩ <;> rcases hb with ⟨hb1, rfl⟩ | ⟨ht', hdb⟩
  · rfl
  · rw [ht'] at ha1; simp [isTrace, traces] at ha1
  · rw [ht] at hb1; simp [isTrace, traces] at hb1
  · apply Classical.byContradiction
    intro hne
    have hta : a ∈ traces := by simpa [isTrace] using hda.1
    have htb : b ∈ traces := by simpa [isTrace] using hdb.1
    obtain ⟨d, -, hd⟩ := traces_differ a hta b htb hne
    cases hs : side g r c d with
    | none => exact hd (by rw [(hda.2 d).1 hs, (hdb.2 d).1 hs])
    | some e =>
      have h1 := (hda.2 d).2 e hs
      have h2 := (hdb.2 d).2 e hs
      cases h3 : conn a d <;> cases h4 : conn b d <;> rw [h3] at h1 <;> rw [h4] at h2
      · exact hd (by rw [h3, h4])
      · exact hc e ⟨h2, h1⟩
      · exact hc e ⟨h1, h2⟩
      · exact hd (by rw [h3, h4])

theorem foldl_congr {α β : Type} (f f' : β → α → β) :
    ∀ (l : List α) (s : β), (∀ t x, x ∈ l → f t x = f' t x) → l.foldl f s = l.foldl f' s
  | [], _, _ => rfl
  | x :: l, s, h => by
    simp only [List.foldl_cons]
    rw [h s x (List.mem_cons_self ..)]
    exact foldl_congr f f' l _ fun t y hy => h t y (List.mem_cons_of_mem _ hy)

theorem total_congr {h w : Nat} {f f' : Nat → Nat → Option Char}
    (hf : ∀ r c, r < h → c < w → f r c = f' r c) : total h w f = total h w f' := by
  unfold total
  refine foldl_congr _ _ _ _ fun s r hr => foldl_congr _ _ _ _ fun t c hcol => ?_
  rw [hf r c (List.mem_range.mp hr) (List.mem_range.mp hcol)]

/-- The answer is unique: two shape functions agree on the board. (One exists when the deduction is
`Consistent`, by `shape_unique`.) -/
theorem answer_unique {g : Grid} {n m : Nat} (hn : Answer g n) (hm : Answer g m) :
    n = m := by
  obtain ⟨f, hf, rfl⟩ := hn
  obtain ⟨f', hf', rfl⟩ := hm
  apply total_congr
  intro r c hr hcol
  cases h1 : f r c with
  | none =>
    cases h2 : f' r c with
    | none => rfl
    | some b =>
      have := (hf' r c b hr hcol).mp h2
      exact absurd ((hf r c b hr hcol).mpr this) (by rw [h1]; simp)
  | some a =>
    have ha := (hf r c a hr hcol).mp h1
    have := (hf' r c a hr hcol).mpr ha
    rw [this]

end Day09
