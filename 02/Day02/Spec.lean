/-
Advent of Code 2026, Day 2 ("Fulminating Farmland"), part 1: the specification.
AI-assisted (Claude), human review required.

Waypoints repeat the six colors red, orange, yellow, green, blue, violet (`roygbv`) forever. The
robot starts on a red waypoint; number the waypoints from there, so waypoint `n` has color
`tape n` (the `n % 6`-th letter of `roygbv`). Each instruction of the program names a color, and
the robot travels to the very next waypoint of that color. The puzzle asks for the total distance.

* `Color`, `parse`          : the six colors and the input format (one letter per instruction).
* `tape n`                  : the color of waypoint `n`.
* `IsNext p c q`            : the statement of one move -- `q` is the very next waypoint of color `c`
                              after waypoint `p`.
* `next p c`                : a formula for it; `next_isNext` and `IsNext.unique` (so `isNext_iff`)
                              show that the formula gives that waypoint and that there is exactly one.
* `Trip p prog q d`         : the statement of a whole run -- following `prog` move by move from `p`,
                              the robot ends on waypoint `q` having traveled distance `d`.
* `finalPos`, `distance`, `answer` : the same run computed with `next`.
* `trip_iff`                : the statement determines the run: a trip of `prog` from the start exists,
                              and every one has distance `answer prog`.
* `distance_add`            : the distance is the final waypoint minus the start.
* `distance_bounds`         : every move is 1 to 6 waypoints, so `n ≤ distance ≤ 6 n`.
* examples                  : the worked example (positions 1, 4, 10, 11, 16; distance 16) and the
                              three further examples (11, 30, 35), checked by the kernel.
-/

namespace Day02

/-- The six waypoint colors, in the order of the repeating pattern. -/
inductive Color where
  | r | o | y | g | b | v
  deriving DecidableEq, Repr

namespace Color

/-- Position of the color in the pattern `roygbv`: red 0, orange 1, ..., violet 5. -/
def idx : Color → Nat
  | r => 0 | o => 1 | y => 2 | g => 3 | b => 4 | v => 5

theorem idx_lt (c : Color) : c.idx < 6 := by cases c <;> decide

theorem idx_inj {c d : Color} (h : c.idx = d.idx) : c = d := by
  cases c <;> cases d <;> first | rfl | exact absurd h (by decide)

/-- The letter the input uses for each color. -/
def ofChar? : Char → Option Color
  | 'r' => some r | 'o' => some o | 'y' => some y
  | 'g' => some g | 'b' => some b | 'v' => some v
  | _ => none

end Color

/-- A program is a string of color letters; any other character makes it invalid. -/
def parse (s : String) : Option (List Color) := s.toList.mapM Color.ofChar?

/-- The waypoints: `roygbv` repeated forever, starting with the red waypoint 0 the robot is on. -/
def tape (n : Nat) : Color :=
  match n % 6 with
  | 0 => .r | 1 => .o | 2 => .y | 3 => .g | 4 => .b | _ => .v

example : (List.range 12).map tape = [.r, .o, .y, .g, .b, .v, .r, .o, .y, .g, .b, .v] := by decide

theorem tape_eq_iff (n : Nat) (c : Color) : tape n = c ↔ n % 6 = c.idx := by
  have h : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h <;> simp only [tape, h] <;> cases c <;> decide

/-! ## One move -/

/-- The statement of one move: `q` is the very next waypoint of color `c` after waypoint `p`
(strictly after it, of color `c`, and no waypoint of color `c` in between). -/
def IsNext (p : Nat) (c : Color) (q : Nat) : Prop :=
  p < q ∧ tape q = c ∧ ∀ k, p < k → k < q → tape k ≠ c

/-- A formula for the next waypoint of color `c` after `p`. -/
def next (p : Nat) (c : Color) : Nat := p + ((c.idx + 5 - p % 6) % 6 + 1)

theorem next_isNext (p : Nat) (c : Color) : IsNext p c (next p c) := by
  have hc := c.idx_lt
  refine ⟨by unfold next; omega, ?_, ?_⟩
  · rw [tape_eq_iff]; unfold next; omega
  · intro k h1 h2 h3
    rw [tape_eq_iff] at h3; unfold next at h2; omega

/-- There is only one very next waypoint of a given color. -/
theorem IsNext.unique {p q q' : Nat} {c : Color} (h : IsNext p c q) (h' : IsNext p c q') :
    q = q' := by
  rcases Nat.lt_trichotomy q q' with hl | he | hg
  · exact absurd h.2.1 (h'.2.2 q h.1 hl)
  · exact he
  · exact absurd h'.2.1 (h.2.2 q' h'.1 hg)

theorem isNext_iff {p q : Nat} {c : Color} : IsNext p c q ↔ q = next p c :=
  ⟨fun h => h.unique (next_isNext p c), fun h => h ▸ next_isNext p c⟩

/-- A move covers 1 to 6 waypoints. -/
theorem next_sub (p : Nat) (c : Color) : 1 ≤ next p c - p ∧ next p c - p ≤ 6 := by
  have := c.idx_lt; unfold next; omega

/-- After a move to color `c` the robot is on a waypoint of color `c`. -/
theorem next_mod (p : Nat) (c : Color) : next p c % 6 = c.idx := by
  have := c.idx_lt; unfold next; omega

/-- The examples in the statement: from red, `o` is 1 away and `r` is 6 away. -/
example : next 0 .o = 1 ∧ next 0 .r = 6 := by decide

/-! ## A whole program -/

/-- The statement of a run: following `prog` from waypoint `p`, one move per instruction, the
robot ends on waypoint `q` having traveled distance `d` in total. -/
inductive Trip : Nat → List Color → Nat → Nat → Prop
  | nil (p : Nat) : Trip p [] p 0
  | cons {p q r d : Nat} {c : Color} {cs : List Color} :
      IsNext p c q → Trip q cs r d → Trip p (c :: cs) r (q - p + d)

/-- The waypoints the robot stops at, computed with `next`. -/
def positions : Nat → List Color → List Nat
  | _, [] => []
  | p, c :: cs => next p c :: positions (next p c) cs

/-- The final waypoint, computed with `next`. -/
def finalPos : Nat → List Color → Nat
  | p, [] => p
  | p, c :: cs => finalPos (next p c) cs

/-- The total distance, computed with `next`: the sum of the moves. -/
def distance : Nat → List Color → Nat
  | _, [] => 0
  | p, c :: cs => (next p c - p) + distance (next p c) cs

/-- The puzzle's answer: the distance traveled from the starting red waypoint 0. -/
def answer (prog : List Color) : Nat := distance 0 prog

theorem trip_computed (p : Nat) (prog : List Color) :
    Trip p prog (finalPos p prog) (distance p prog) := by
  induction prog generalizing p with
  | nil => exact Trip.nil p
  | cons c cs ih => exact Trip.cons (next_isNext p c) (ih _)

theorem Trip.eq {p : Nat} {prog : List Color} {q d : Nat} (h : Trip p prog q d) :
    q = finalPos p prog ∧ d = distance p prog := by
  induction h with
  | nil p => exact ⟨rfl, rfl⟩
  | cons hn _ ih =>
    rw [isNext_iff] at hn
    subst hn
    simp only [finalPos, distance]
    exact ⟨ih.1, by rw [ih.2]⟩

/-- The statement determines the run: from the starting red waypoint, `prog` has a trip, and
every trip ends on `finalPos 0 prog` with total distance `answer prog`. -/
theorem trip_iff (prog : List Color) (q d : Nat) :
    Trip 0 prog q d ↔ q = finalPos 0 prog ∧ d = answer prog :=
  ⟨Trip.eq, fun ⟨hq, hd⟩ => hq ▸ hd ▸ trip_computed 0 prog⟩

/-- The total distance is how far along the waypoints the robot got. -/
theorem distance_add (p : Nat) (prog : List Color) : distance p prog + p = finalPos p prog := by
  induction prog generalizing p with
  | nil => simp [distance, finalPos]
  | cons c cs ih =>
    have h1 := ih (next p c)
    have h2 := next_sub p c
    simp only [distance, finalPos]
    omega

theorem answer_eq_finalPos (prog : List Color) : answer prog = finalPos 0 prog := by
  have := distance_add 0 prog
  unfold answer
  omega

/-- Every move covers 1 to 6 waypoints, so a program of `n` instructions travels between `n`
and `6 n`. -/
theorem distance_bounds (p : Nat) (prog : List Color) :
    prog.length ≤ distance p prog ∧ distance p prog ≤ 6 * prog.length := by
  induction prog generalizing p with
  | nil => simp [distance]
  | cons c cs ih =>
    have h1 := ih (next p c)
    have h2 := next_sub p c
    simp only [distance, List.length_cons]
    omega

/-! ## The examples of the statement -/

/-- The worked example `obbvb`: the robot stops at waypoints 1, 4, 10, 11 and 16. -/
example : parse "obbvb" = some [.o, .b, .b, .v, .b] := by decide
example : positions 0 [.o, .b, .b, .v, .b] = [1, 4, 10, 11, 16] := by decide
theorem example_obbvb : (parse "obbvb").map answer = some 16 := by decide

theorem example_roygbv : (parse "roygbv").map answer = some 11 := by decide
theorem example_vbgyor : (parse "vbgyor").map answer = some 30 := by decide
theorem example_vvvvvv : (parse "vvvvvv").map answer = some 35 := by decide

end Day02
