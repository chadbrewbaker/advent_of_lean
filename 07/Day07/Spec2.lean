/-
Advent of Code 2026, Day 7 ("Lava Flows"), part 2: the specification.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The barrel is under the X. The name X appears once, as an input: `JQ is between X and TKVK`. Following the
lines forwards (part 1's `Loc`) never places it, and neither does running each line backwards as well
(Y = Z - d, X = 2 Z - Y). But the lines are linear equations, and together they force X: every placement
that makes all lines true puts X at the same point.

Placements may need fractions: the input forces some locations onto half-integer points (`Part2.no_whole`),
so no placement with whole coordinates satisfies every line. A placement with fractional coordinates is
written over a common denominator d: `SatAt ins d P` says P, read as P / d, makes every line true.

`Answer2 ins p`: some placement makes every line true, and every one puts X at p.
-/
import Day07.Spec

namespace Day07

/-- The name X. -/
def xName : Nat := 24

theorem xName_name : nameOf "X" = xName := by decide

/-- Line `n : r` holds for the placement P / d. -/
def HoldsAt (d : Int) (P : Nat → Int × Int) (n : Nat) : Rule → Prop
  | .pt x y => P n = (d * x, d * y)
  | .rel m dx dy => P n = ((P m).1 + d * dx, (P m).2 + d * dy)
  | .mid a b => 2 * (P n).1 = (P a).1 + (P b).1 ∧ 2 * (P n).2 = (P a).2 + (P b).2

/-- Every line holds for the placement P / d. -/
def SatAt (ins : Instrs) (d : Int) (P : Nat → Int × Int) : Prop := ∀ l ∈ ins, HoldsAt d P l.1 l.2

/-- Part 2's question: the lines can all hold, and whenever they do, X is at p. -/
def Answer2 (ins : Instrs) (p : Int × Int) : Prop :=
  (∃ d P, 0 < d ∧ SatAt ins d P) ∧ ∀ d P, 0 < d → SatAt ins d P → P xName = (d * p.1, d * p.2)

/-- Part 1's reading agrees: a place found by following the lines forwards is the place in every
placement. -/
theorem loc_forced {ins : Instrs} {d : Int} {P : Nat → Int × Int} (hs : SatAt ins d P) :
    ∀ {n p}, Loc ins n p → P n = (d * p.1, d * p.2) := by
  intro n p h
  induction h with
  | pt hr => exact hs _ hr
  | rel hr _ ih =>
    have h := hs _ hr
    simp only [HoldsAt] at h
    rw [h, ih]
    simp only [Int.mul_add]
  | @mid n a b pa pb z hr _ _ h1 h2 iha ihb =>
    have h := hs _ hr
    simp only [HoldsAt, iha, ihb] at h
    have e1 : d * (2 * z.1) = d * (pa.1 + pb.1) := by rw [h1]
    have e2 : d * (2 * z.2) = d * (pa.2 + pb.2) := by rw [h2]
    rw [Int.mul_add, Int.mul_left_comm] at e1 e2
    apply Prod.ext <;> simp only <;> omega

end Day07
