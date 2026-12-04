/-
Advent of Code 2026, Day 2, part 2: a closed form for the trick's distance.
AI-assisted (Claude), human review required.

Count colors backwards from red: `key` is red 0, violet 1, blue 2, green 3, yellow 4, orange 5.
Under the trick the robot first uses every red instruction (6 each), then moves back to the
nearest color it still has and uses all of those, and so on backwards around `roygbv`. It never
passes a color it still has, so it goes round backwards at most once. A move to the color the
robot is on covers 6 waypoints, and a move `j` colors back covers `6 - j`. The shortfalls add up
to how far back the robot ends, which is the largest key in the program:

  `answer2 prog = 6 * prog.length - maxKey prog`        (`answer2_closed`)

The proof is an invariant of `Greedy` (`Greedy.closed`): every unused instruction is at least as
far back as the color the robot is on.
-/
import Day02.Part2

namespace Day02

/-- How many colors back from red color index `a` is: red 0, violet 1, ..., orange 5. -/
def keyN (a : Nat) : Nat := (6 - a) % 6

/-- How many colors back from red a color is. -/
def key (c : Color) : Nat := keyN c.idx

/-- The largest key in a program (0 for the empty program). -/
def maxKey : List Color → Nat
  | [] => 0
  | c :: cs => max (key c) (maxKey cs)

theorem maxKey_perm {l₁ l₂ : List Color} (h : l₁.Perm l₂) : maxKey l₁ = maxKey l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [maxKey, ih]
  | swap x₁ x₂ l => simp only [maxKey]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem maxKey_erase {l : List Color} {c : Color} (h : c ∈ l) :
    maxKey l = max (key c) (maxKey (l.erase c)) := by
  rw [maxKey_perm (List.perm_cons_erase h)]
  rfl

/-- If the robot is on color index `p % 6` and color `c` is at least as far back from red, the
move to `c` covers `6` minus the number of colors between them, going backwards. -/
theorem move_key {p : Nat} {c : Color} (h : keyN (p % 6) ≤ key c) :
    move p c + key c = 6 + keyN (p % 6) := by
  have := c.idx_lt
  rw [move_eq]
  unfold key keyN at *
  omega

/-- The invariant: if every unused instruction is at least as far back from red as the robot's
color, the trick travels six per instruction less how much further back the robot ends. -/
theorem Greedy.closed {p : Nat} {rem q : List Color} (h : Greedy p rem q) :
    (∀ d ∈ rem, keyN (p % 6) ≤ key d) →
    distance p q + max (keyN (p % 6)) (maxKey rem) = 6 * q.length + keyN (p % 6) := by
  induction h with
  | nil p =>
    intro _
    simp [distance, maxKey]
  | @cons p rem rest c hc hmax _ ih =>
    intro hinv
    have hkc := hinv c hc
    have hmv := move_key hkc
    have hc6 : keyN (next p c % 6) = key c := by rw [next_mod]; rfl
    have hinv' : ∀ d ∈ rem.erase c, keyN (next p c % 6) ≤ key d := by
      intro d hd
      have hd' := List.mem_of_mem_erase hd
      have h1 := hmax d hd'
      have h2 := move_key (hinv d hd')
      rw [hc6]
      omega
    have ih' := ih hinv'
    rw [hc6] at ih'
    rw [maxKey_erase hc]
    simp only [distance, List.length_cons]
    have hm : next p c - p = move p c := rfl
    omega

theorem answer2_closed (prog : List Color) : answer2 prog = 6 * prog.length - maxKey prog := by
  have h := (rearrange_greedy prog).closed (fun d _ => Nat.zero_le (key d))
  have hl := (rearrange_perm prog).length_eq
  have h0 : keyN (0 % 6) = 0 := rfl
  rw [h0] at h
  unfold answer2 answer
  omega

/-- The examples again, from the closed form. -/
example : (parse "rybryb").map maxKey = some 4 ∧ (parse "vrvbvg").map maxKey = some 3 ∧
    (parse "groovyyoyo").map maxKey = some 5 := by decide

end Day02
