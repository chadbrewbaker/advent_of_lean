/-
Advent of Code 2026, Day 2, part 2: the specification of the Elves' trick.
AI-assisted (Claude), human review required.

The Elves can only rearrange the program. Their trick is that whenever the robot is about to move,
it gets the instruction, among those not yet used, that moves it furthest.

* `move p c`        : how far instruction `c` moves the robot from waypoint `p` (to `next p c`, the
                      very next waypoint of color `c` by part 1's `isNext_iff`).
* `move_inj`        : different colors move the robot different distances, so there are no ties.
* `Greedy p rem q`  : the trick as stated: starting on waypoint `p` with instructions `rem` to use,
                      `q` takes, at every move, an unused instruction that moves the robot furthest.
* `Greedy.perm`     : such a `q` is a rearrangement of `rem`.
* `Greedy.unique`   : the trick determines the rearrangement.
* `greedy`, `rearrange` : the rearrangement computed (`greedy_spec`), so `greedy_iff`:
                      `Greedy 0 prog q ↔ q = rearrange prog`.
* `answer2`, `part2_iff` : part 2's answer is the distance of the rearranged program; every trip of
                      the rearranged program (in part 1's sense) has that distance.
* examples          : `rybryb` becomes `rrbbyy` (32), `vrvbvg` becomes `rvvvbg` (33),
                      `groovyyoyo` gives 55 and `roygbv` three times 103 (kernel).
-/
import Day02.Spec

namespace Day02

/-- How far instruction `c` moves the robot from waypoint `p`. -/
def move (p : Nat) (c : Color) : Nat := next p c - p

theorem move_eq (p : Nat) (c : Color) : move p c = (c.idx + 5 - p % 6) % 6 + 1 := by
  unfold move next; omega

/-- Different colors move the robot different distances (1 to 6), so the trick never has a tie. -/
theorem move_inj {p : Nat} {c d : Color} (h : move p c = move p d) : c = d := by
  apply Color.idx_inj
  have := c.idx_lt
  have := d.idx_lt
  rw [move_eq, move_eq] at h
  omega

/-- The Elves' trick: from waypoint `p`, with the instructions `rem` still to use, the program
`q` uses them one by one, each time taking an unused instruction that moves the robot furthest. -/
inductive Greedy : Nat → List Color → List Color → Prop
  | nil (p : Nat) : Greedy p [] []
  | cons {p : Nat} {rem rest : List Color} {c : Color} :
      c ∈ rem → (∀ d ∈ rem, move p d ≤ move p c) →
      Greedy (next p c) (rem.erase c) rest → Greedy p rem (c :: rest)

/-- The trick only rearranges the program. -/
theorem Greedy.perm {p : Nat} {rem q : List Color} (h : Greedy p rem q) : q.Perm rem := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons hc _ _ ih => exact (ih.cons _).trans (List.perm_cons_erase hc).symm

/-- The trick determines the rearrangement. -/
theorem Greedy.unique {p : Nat} {rem q q' : List Color} (h : Greedy p rem q)
    (h' : Greedy p rem q') : q = q' := by
  induction h generalizing q' with
  | nil p =>
    cases h' with
    | nil => rfl
    | cons hc _ _ => exact absurd hc List.not_mem_nil
  | cons hc hmax _ ih =>
    cases h' with
    | nil => exact absurd hc List.not_mem_nil
    | cons hc' hmax' hr' =>
      have e := move_inj (Nat.le_antisymm (hmax' _ hc) (hmax _ hc'))
      subst e
      rw [ih hr']

/-! ## Computing the rearrangement -/

/-- The instruction among `c :: ds` that moves the robot furthest from `p`. -/
def best (p : Nat) : Color → List Color → Color
  | c, [] => c
  | c, d :: ds => best p (if move p c < move p d then d else c) ds

theorem best_mem (p : Nat) : ∀ (c : Color) (ds : List Color), best p c ds ∈ c :: ds
  | c, [] => by simp [best]
  | c, d :: ds => by
    have ih := best_mem p (if move p c < move p d then d else c) ds
    unfold best
    generalize best p (if move p c < move p d then d else c) ds = x at ih ⊢
    by_cases h : move p c < move p d
    · rw [if_pos h] at ih
      exact List.mem_cons_of_mem _ ih
    · rw [if_neg h] at ih
      simp only [List.mem_cons] at ih ⊢
      rcases ih with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)

theorem best_max (p : Nat) :
    ∀ (c : Color) (ds : List Color), ∀ x ∈ c :: ds, move p x ≤ move p (best p c ds)
  | c, [] => by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact Nat.le_refl _
  | c, d :: ds => by
    intro x hx
    have ih := best_max p (if move p c < move p d then d else c) ds
    unfold best
    generalize he : (if move p c < move p d then d else c) = e at ih ⊢
    have hce : move p c ≤ move p e ∧ move p d ≤ move p e := by
      by_cases h : move p c < move p d
      · rw [if_pos h] at he; subst he; omega
      · rw [if_neg h] at he; subst he; omega
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact Nat.le_trans hce.1 (ih e (by simp))
    · exact Nat.le_trans hce.2 (ih e (by simp))
    · exact ih x (by simp [hx])

/-- The trick, computed; `fuel` bounds the number of instructions left. -/
def greedy : Nat → Nat → List Color → List Color
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | n + 1, p, c :: cs =>
    best p c cs :: greedy n (next p (best p c cs)) ((c :: cs).erase (best p c cs))

theorem greedy_spec : ∀ (fuel p : Nat) (rem : List Color), rem.length ≤ fuel →
    Greedy p rem (greedy fuel p rem)
  | 0, p, rem, h => by
    have : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact Greedy.nil p
  | _ + 1, p, [], _ => Greedy.nil p
  | n + 1, p, c :: cs, h => by
    have hm := best_mem p c cs
    refine Greedy.cons hm (best_max p c cs) (greedy_spec n _ _ ?_)
    rw [List.length_erase_of_mem hm]
    simp only [List.length_cons] at h ⊢
    omega

/-- The program rearranged by the trick, starting from the red waypoint 0. -/
def rearrange (prog : List Color) : List Color := greedy prog.length 0 prog

theorem rearrange_greedy (prog : List Color) : Greedy 0 prog (rearrange prog) :=
  greedy_spec _ _ _ (Nat.le_refl _)

theorem greedy_iff (prog q : List Color) : Greedy 0 prog q ↔ q = rearrange prog :=
  ⟨fun h => h.unique (rearrange_greedy prog), fun h => h ▸ rearrange_greedy prog⟩

theorem rearrange_perm (prog : List Color) : (rearrange prog).Perm prog :=
  (rearrange_greedy prog).perm

/-- Part 2's answer: the distance the rearranged program makes the robot travel. -/
def answer2 (prog : List Color) : Nat := answer (rearrange prog)

/-- The statement determines the answer: the trick gives one rearrangement `q`, and every trip of
`q` from the start (part 1's `Trip`) has distance `answer2 prog`. -/
theorem part2_iff (prog q : List Color) (e d : Nat) :
    Greedy 0 prog q ∧ Trip 0 q e d ↔ q = rearrange prog ∧ e = finalPos 0 q ∧ d = answer2 prog := by
  constructor
  · rintro ⟨hg, ht⟩
    have hq := (greedy_iff prog q).1 hg
    subst hq
    exact ⟨rfl, (trip_iff _ e d).1 ht⟩
  · rintro ⟨hq, he, hd⟩
    subst hq
    exact ⟨rearrange_greedy prog, (trip_iff _ e d).2 ⟨he, hd⟩⟩

/-! ## The examples of the statement -/

theorem example2_rybryb_order : (parse "rybryb").map rearrange = parse "rrbbyy" := by decide +kernel
theorem example2_rybryb : (parse "rybryb").map answer2 = some 32 := by decide +kernel
theorem example2_vrvbvg_order : (parse "vrvbvg").map rearrange = parse "rvvvbg" := by decide +kernel
theorem example2_vrvbvg : (parse "vrvbvg").map answer2 = some 33 := by decide +kernel
theorem example2_groovyyoyo : (parse "groovyyoyo").map answer2 = some 55 := by decide +kernel
theorem example2_roygbv3 : (parse "roygbvroygbvroygbv").map answer2 = some 103 := by decide +kernel

end Day02
