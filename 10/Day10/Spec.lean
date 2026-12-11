/-
Advent of Code 2026, Day 10 ("Icy Expanse"), part 1: the specification.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

A region is a grid of tiles: `#` crystals (impassable), `.` paths, `@` robots (each on a path), `S` shelters.
Off the grid everything is a crystal. A configuration lists where each robot is, in reading order at the
start. One instruction moves one robot one step up, down, left or right onto a tile that is not a crystal
and holds no robot (`Step`). The goal is every robot on a shelter (`Goal`); since two robots never share a
tile, each is then in its own shelter.

`MinMoves g n`: some n instructions reach the goal from the start, and no fewer do. `Answer gs n`: n is the
product, over the regions, of their minimum instruction counts.

The minimum is never ambiguous (`minMoves_unique`, `answer_unique`). The certificate in Cert.lean pins down
its value; the C program computes it by breadth-first search.
-/
namespace Day10

/-- A region: its rows, top to bottom. -/
abbrev Grid := List (List Char)

/-- (row, column), 0-based. -/
abbrev Pos := Nat × Nat

/-- The tile at p; off the grid, a crystal. -/
def tile (g : Grid) (p : Pos) : Char := (g.getD p.1 []).getD p.2 '#'

/-- A tile a robot may stand on. -/
def Free (g : Grid) (p : Pos) : Prop := tile g p ≠ '#'

/-- p and q are next to each other (one step up, down, left or right). -/
def Adj (p q : Pos) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

theorem Adj.symm {p q : Pos} (h : Adj p q) : Adj q p := by
  unfold Adj at *; omega

/-- A configuration: the position of each robot. -/
abbrev Config := List Pos

/-- One instruction: robot i moves to the next tile q, which is free and holds no robot. -/
def Step (g : Grid) (c c' : Config) : Prop :=
  ∃ (i : Nat) (h : i < c.length) (q : Pos), Adj c[i] q ∧ Free g q ∧ q ∉ c ∧ c' = c.set i q

/-- n instructions. -/
inductive Steps (g : Grid) : Nat → Config → Config → Prop
  | refl (c : Config) : Steps g 0 c c
  | step {n : Nat} {c c' c'' : Config} : Step g c c' → Steps g n c' c'' → Steps g (n + 1) c c''

/-- Every robot is on a shelter. -/
def Goal (g : Grid) (c : Config) : Prop := ∀ p ∈ c, tile g p = 'S'

/-- The robots' starting positions, in reading order. -/
def start (g : Grid) : Config :=
  (List.range g.length).flatMap fun r =>
    ((List.range (g.getD r []).length).filter fun c => tile g (r, c) == '@').map fun c => (r, c)

/-- The fewest instructions that put every robot on a shelter is n. -/
def MinMoves (g : Grid) (n : Nat) : Prop :=
  (∃ c, Steps g n (start g) c ∧ Goal g c) ∧ ∀ m c, Steps g m (start g) c → Goal g c → n ≤ m

theorem minMoves_unique {g : Grid} {n m : Nat} (h₁ : MinMoves g n) (h₂ : MinMoves g m) : n = m := by
  obtain ⟨⟨c, hc, hg⟩, hn⟩ := h₁
  obtain ⟨⟨d, hd, hg'⟩, hm⟩ := h₂
  have := hn m d hd hg'
  have := hm n c hc hg
  omega

def prod : List Nat → Nat
  | [] => 1
  | n :: ns => n * prod ns

/-- ns lists each region's fewest instructions. -/
inductive AllMin : List Grid → List Nat → Prop
  | nil : AllMin [] []
  | cons {g : Grid} {gs : List Grid} {n : Nat} {ns : List Nat} : MinMoves g n → AllMin gs ns → AllMin (g :: gs) (n :: ns)

/-- Part 1: the product over the regions of each region's fewest instructions. -/
def Answer (gs : List Grid) (n : Nat) : Prop :=
  ∃ ns : List Nat, AllMin gs ns ∧ prod ns = n

theorem allMin_unique : ∀ {gs : List Grid} {ns ms : List Nat}, AllMin gs ns → AllMin gs ms → ns = ms
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => by
    rw [minMoves_unique h₁ h₂, allMin_unique t₁ t₂]

theorem answer_unique {gs : List Grid} {n m : Nat} (h₁ : Answer gs n) (h₂ : Answer gs m) : n = m := by
  obtain ⟨ns, hns, rfl⟩ := h₁
  obtain ⟨ms, hms, rfl⟩ := h₂
  rw [allMin_unique hns hms]

end Day10
