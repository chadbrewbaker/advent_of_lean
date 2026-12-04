/-
Advent of Code 2026, Day 2, part 1: two ways to compute the answer, proved equal to the spec.
AI-assisted (Claude), human review required.

* `loop` / `solve`   : the loop of the C program (`02/day02.c`): keep the color index the robot is
                       on and the distance so far; each instruction adds `(c + 5 - prev) % 6 + 1`.
                       `solve_eq : solve prog = answer prog`.
* `distance_mod`     : only the color of the starting waypoint matters, not how far along it is.
* `wraps`, `lastIdx` : a closed form. Write the colors of the instructions as indices
                       c₀ = 0 (the start), c₁, …, cₙ. A move to a later color covers cᵢ - cᵢ₋₁
                       waypoints, a move to the same or an earlier color one lap more. The
                       differences telescope, so
                         `answer prog = 6 * wraps 0 prog + lastIdx 0 prog`   (`answer_closed`)
                       where `wraps` counts the moves with cᵢ ≤ cᵢ₋₁ and `lastIdx` is cₙ. The C
                       program computes this too, as a cross-check.
-/
import Day02.Spec

namespace Day02

/-- Only the color of the starting waypoint matters. -/
theorem distance_mod : ∀ (prog : List Color) (p : Nat), distance p prog = distance (p % 6) prog
  | [], _ => rfl
  | c :: cs, p => by
    simp only [distance]
    rw [distance_mod cs (next p c), distance_mod cs (next (p % 6) c), next_mod, next_mod]
    have : next p c - p = next (p % 6) c - p % 6 := by unfold next; omega
    omega

/-- One instruction from a waypoint of color index `a < 6`: the move covers `(c + 5 - a) % 6 + 1`
waypoints and the rest of the program starts from color `c`. -/
theorem distance_cons {a : Nat} (ha : a < 6) (c : Color) (cs : List Color) :
    distance a (c :: cs) = ((c.idx + 5 - a) % 6 + 1) + distance c.idx cs := by
  simp only [distance]
  rw [distance_mod cs (next a c), next_mod]
  have : next a c - a = (c.idx + 5 - a) % 6 + 1 := by unfold next; omega
  omega

/-! ## The loop of the C program -/

/-- `prev` is the color index the robot is on, `acc` the distance traveled so far. -/
def loop : Nat → Nat → List Color → Nat
  | _, acc, [] => acc
  | prev, acc, c :: cs => loop c.idx (acc + ((c.idx + 5 - prev) % 6 + 1)) cs

/-- The C program: start on red (index 0) with distance 0. -/
def solve (prog : List Color) : Nat := loop 0 0 prog

theorem loop_eq : ∀ (prog : List Color) (prev acc : Nat), prev < 6 →
    loop prev acc prog = acc + distance prev prog
  | [], _, _, _ => rfl
  | c :: cs, prev, acc, h => by
    simp only [loop]
    rw [loop_eq cs c.idx _ c.idx_lt, distance_cons h]
    omega

theorem solve_eq (prog : List Color) : solve prog = answer prog := by
  unfold solve answer
  rw [loop_eq prog 0 0 (by decide)]
  omega

/-! ## The closed form -/

/-- The number of moves to the same or an earlier color in `roygbv` (each costs a lap). -/
def wraps : Nat → List Color → Nat
  | _, [] => 0
  | a, c :: cs => (if c.idx ≤ a then 1 else 0) + wraps c.idx cs

/-- The color index the robot ends on. -/
def lastIdx : Nat → List Color → Nat
  | a, [] => a
  | _, c :: cs => lastIdx c.idx cs

/-- Telescoping: the distance from color `a` plus `a` is six per lap plus the final color. -/
theorem distance_closed : ∀ (prog : List Color) (a : Nat), a < 6 →
    distance a prog + a = 6 * wraps a prog + lastIdx a prog
  | [], _, _ => by simp [distance, wraps, lastIdx]
  | c :: cs, a, h => by
    have ih := distance_closed cs c.idx c.idx_lt
    have hc := c.idx_lt
    rw [distance_cons h]
    simp only [wraps, lastIdx]
    by_cases hle : c.idx ≤ a
    · simp only [hle, if_true]
      have : (c.idx + 5 - a) % 6 + 1 + a = c.idx + 6 := by omega
      omega
    · simp only [hle, if_false]
      have : (c.idx + 5 - a) % 6 + 1 + a = c.idx := by omega
      omega

theorem answer_closed (prog : List Color) :
    answer prog = 6 * wraps 0 prog + lastIdx 0 prog := by
  have := distance_closed prog 0 (by decide)
  unfold answer
  omega

example : wraps 0 [.o, .b, .b, .v, .b] = 2 ∧ lastIdx 0 [.o, .b, .b, .v, .b] = 4 := by decide

end Day02
