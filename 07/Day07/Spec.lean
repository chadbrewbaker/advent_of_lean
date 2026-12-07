/-
Advent of Code 2026, Day 7 ("Lava Flows"), part 1: the specification.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The instructions place named locations on the integer plane, one line each:

* `X is at x,y`            — `Rule.pt x y`
* `Y is dx,dy from X`      — `Rule.rel X dx dy`: Y = X + (dx, dy)
* `Z is between X and Y`   — `Rule.mid X Y`: Z is exactly halfway, 2 Z = X + Y

A name can have several lines (the input describes 193 locations twice and one three times); each line is a
true statement about that location. `Loc ins n p`: following the lines forwards from known places, as the
puzzle does ("by following the instructions as necessary"), shows that n is at p. A halfway point exists
only where X + Y is even in both coordinates, since locations have whole coordinates.

The question: `Answer ins p`: the SHOVEL can be placed at p, and at nothing else.

Names are capital letters, read as base-27 numerals with A = 1, ..., Z = 26 (`nameOf`), so different names
are different numbers.
-/
namespace Day07

/-- One line of the instructions, without its subject. -/
inductive Rule where
  | pt (x y : Int)
  | rel (src : Nat) (dx dy : Int)
  | mid (a b : Nat)
  deriving DecidableEq, Repr

/-- The instructions: each line's subject and what it says. -/
abbrev Instrs := List (Nat × Rule)

/-- A name as a number: capital letters as base-27 digits, A = 1, ..., Z = 26. -/
def nameOf (s : String) : Nat := s.toList.foldl (fun acc c => acc * 27 + (c.toNat - 64)) 0

/-- `Loc ins n p`: the lines, followed forwards, place n at p. -/
inductive Loc (ins : Instrs) : Nat → Int × Int → Prop
  | pt {n : Nat} {x y : Int} : (n, .pt x y) ∈ ins → Loc ins n (x, y)
  | rel {n m : Nat} {dx dy : Int} {p : Int × Int} :
      (n, .rel m dx dy) ∈ ins → Loc ins m p → Loc ins n (p.1 + dx, p.2 + dy)
  | mid {n a b : Nat} {pa pb z : Int × Int} :
      (n, .mid a b) ∈ ins → Loc ins a pa → Loc ins b pb →
      2 * z.1 = pa.1 + pb.1 → 2 * z.2 = pa.2 + pb.2 → Loc ins n z

/-- The name SHOVEL. -/
def shovel : Nat := 277192191

theorem shovel_name : nameOf "SHOVEL" = shovel := by decide

/-- The puzzle's question: the SHOVEL is at p, and the instructions place it nowhere else. -/
def Answer (ins : Instrs) (p : Int × Int) : Prop :=
  Loc ins shovel p ∧ ∀ q, Loc ins shovel q → q = p

/-! Printing the instructions back, to check a Lean copy against the input text. -/

/-- The letters of a name (at most `fuel` of them). -/
def lettersOf : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n = 0 then acc else lettersOf fuel (n / 27) (Char.ofNat (n % 27 + 64) :: acc)

def nameStr (n : Nat) : String := String.ofList (lettersOf 12 n [])

/-- An offset with its sign, as in the input (`+0` for zero). -/
def signed (d : Int) : String := if d < 0 then toString d else "+" ++ toString d

def renderLine (l : Nat × Rule) : String :=
  nameStr l.1 ++ match l.2 with
    | .pt x y => s!" is at {x},{y}"
    | .rel m dx dy => s!" is {signed dx},{signed dy} from {nameStr m}"
    | .mid a b => s!" is between {nameStr a} and {nameStr b}"

def render (ins : Instrs) : String := "\n".intercalate (ins.map renderLine)

end Day07
