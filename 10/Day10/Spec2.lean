/-
Advent of Code 2026, Day 10, part 2 ("broadcast mode"): the specification.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

Now one instruction goes to every robot of a region at once: each robot moves one step in the given
direction if it can, and otherwise stays put (`bstep`). A robot can move when the tile it would enter is not
a crystal and, at the moment the instruction is given, holds no robot. (In the puzzle input and examples
every robot is alone in its own maze, so no robot ever blocks another and this choice does not matter.)
Robots in a shelter still follow instructions, so the goal is every robot on a shelter after the last one.

`MinBroadcast g n`: some sequence of n instructions ends with every robot on a shelter, and none shorter
does. `Answer2 gs n`: n is the product over the regions. Both are unambiguous (`minBroadcast_unique`,
`answer2_unique`). Examples2.lean replays the puzzle's three example sequences in this model; the C program
finds each region's minimum by A* search over the robots' joint positions.
-/
import Day10.Spec

namespace Day10

inductive Dir | up | down | left | right
  deriving DecidableEq, Repr

/-- The tile one step from p in direction d (none off the top or left edge, where there are only crystals). -/
def Dir.go : Dir → Pos → Option Pos
  | .up, (r, c) => if r = 0 then none else some (r - 1, c)
  | .down, (r, c) => some (r + 1, c)
  | .left, (r, c) => if c = 0 then none else some (r, c - 1)
  | .right, (r, c) => some (r, c + 1)

/-- One broadcast instruction: every robot that can step in direction d does. -/
def bstep (g : Grid) (d : Dir) (c : Config) : Config :=
  c.map fun p =>
    match d.go p with
    | some q => if tile g q ≠ '#' ∧ q ∉ c then q else p
    | none => p

/-- A sequence of broadcast instructions, given in order. -/
def run (g : Grid) (w : List Dir) (c : Config) : Config := w.foldl (fun c d => bstep g d c) c

/-- The fewest broadcast instructions after which every robot is on a shelter is n. -/
def MinBroadcast (g : Grid) (n : Nat) : Prop :=
  (∃ w : List Dir, w.length = n ∧ Goal g (run g w (start g))) ∧
    ∀ w : List Dir, Goal g (run g w (start g)) → n ≤ w.length

theorem minBroadcast_unique {g : Grid} {n m : Nat} (h₁ : MinBroadcast g n) (h₂ : MinBroadcast g m) : n = m := by
  obtain ⟨⟨w, hw, hg⟩, hn⟩ := h₁
  obtain ⟨⟨v, hv, hg'⟩, hm⟩ := h₂
  have := hn v hg'
  have := hm w hg
  omega

inductive AllMin2 : List Grid → List Nat → Prop
  | nil : AllMin2 [] []
  | cons {g : Grid} {gs : List Grid} {n : Nat} {ns : List Nat} :
      MinBroadcast g n → AllMin2 gs ns → AllMin2 (g :: gs) (n :: ns)

/-- Part 2: the product over the regions of each region's fewest broadcast instructions. -/
def Answer2 (gs : List Grid) (n : Nat) : Prop :=
  ∃ ns : List Nat, AllMin2 gs ns ∧ prod ns = n

theorem allMin2_unique : ∀ {gs : List Grid} {ns ms : List Nat}, AllMin2 gs ns → AllMin2 gs ms → ns = ms
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => by
    rw [minBroadcast_unique h₁ h₂, allMin2_unique t₁ t₂]

theorem answer2_unique {gs : List Grid} {n m : Nat} (h₁ : Answer2 gs n) (h₂ : Answer2 gs m) : n = m := by
  obtain ⟨ns, hns, rfl⟩ := h₁
  obtain ⟨ms, hms, rfl⟩ := h₂
  rw [allMin2_unique hns hms]

instance (g : Grid) (c : Config) : Decidable (Goal g c) :=
  inferInstanceAs (Decidable (∀ p ∈ c, tile g p = 'S'))

/-- The letters the puzzle uses for instructions: U, D, L, R. -/
def Dir.ofChar : Char → Dir
  | 'U' => .up | 'D' => .down | 'L' => .left | _ => .right

def word (s : List Char) : List Dir := s.map Dir.ofChar

end Day10
