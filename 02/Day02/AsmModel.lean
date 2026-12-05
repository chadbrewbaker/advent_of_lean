/-
Day 2: the per-letter formulas that the assembly kernels (02/asm) compute, proved equal to the
specification. AI-assisted (Claude), human review required. Standard axioms only.

A kernel never walks the waypoints. It numbers the colors 1 to 6 in some rotation of `roygbv`
(a *frame*), counts the letters whose number is not above the previous letter's (wrap-arounds),
and adds the number of the last letter. The x86 kernel's numbers come from one GF(2) matrix
(r 6, o 1, y 2, g 3, b 4, v 5: frame 5); the AArch64 kernel's from `pmul` by 25
(y 1, g 2, b 3, v 4, r 5, o 6: frame 4). Any frame works:

* `fr s c`            : color `c`'s number in frame `s`, `(c.idx + s) % 6 + 1`.
* `laps`, `lastFr`    : wrap-arounds counted in a frame, and the last letter's number.
* `frame_closed`      : from waypoint `a < 6`, distance + frame number of `a`
                        = 6 · wrap-arounds + number of the last letter.
* `answer_frame`      : `answer prog = 6 · laps + lastFr − fr(red)`, for every frame.
* `answer_x86`, `answer_arm` : the two kernels' part 1 formulas.
* `answer2_minFr`, `answer2_orange` : part 2 is `6n − 6 + (least frame-5 number)`, and
                        `6n − 5` as soon as the program has an orange.
-/
import Day02.Algo
import Day02.Part2Closed

namespace Day02.Asm
open Day02

/-- Color `c`'s number in frame `s`: 1 to 6, in the order of `roygbv` rotated by `s`. -/
def fr (s : Nat) (c : Color) : Nat := (c.idx + s) % 6 + 1

/-- The frame number of waypoint (or color index) `a`. -/
def frN (s a : Nat) : Nat := (a + s) % 6 + 1

/-- Wrap-arounds in frame `s`: letters whose number is at most the previous one's (`a` before
the first letter). -/
def laps (s : Nat) : Nat → List Color → Nat
  | _, [] => 0
  | a, c :: cs => (if fr s c ≤ a then 1 else 0) + laps s (fr s c) cs

/-- The frame number of the last letter (`a` for the empty program). -/
def lastFr (s : Nat) : Nat → List Color → Nat
  | a, [] => a
  | _, c :: cs => lastFr s (fr s c) cs

theorem frame_closed (s : Nat) : ∀ (prog : List Color) (a : Nat), a < 6 →
    distance a prog + frN s a = 6 * laps s (frN s a) prog + lastFr s (frN s a) prog
  | [], a, _ => by simp [distance, laps, lastFr]
  | c :: cs, a, h => by
    have ih := frame_closed s cs c.idx c.idx_lt
    have hc := c.idx_lt
    rw [distance_cons h]
    simp only [laps, lastFr]
    have hf : fr s c = frN s c.idx := rfl
    rw [hf]
    by_cases hle : frN s c.idx ≤ frN s a
    · simp only [hle, if_true]
      unfold frN at *
      omega
    · simp only [hle, if_false]
      unfold frN at *
      omega

/-- Part 1 in any frame: the robot starts on red, waypoint 0. -/
theorem answer_frame (s : Nat) (prog : List Color) :
    answer prog = 6 * laps s (frN s 0) prog + lastFr s (frN s 0) prog - frN s 0 := by
  have := frame_closed s prog 0 (by decide)
  unfold answer
  omega

/-- The x86 kernel: r 6, o 1, y 2, g 3, b 4, v 5; red before the first letter is 6. -/
theorem answer_x86 (prog : List Color) :
    answer prog = 6 * laps 5 6 prog + lastFr 5 6 prog - 6 :=
  answer_frame 5 prog

/-- The AArch64 kernel: y 1, g 2, b 3, v 4, r 5, o 6; red before the first letter is 5. -/
theorem answer_arm (prog : List Color) :
    answer prog = 6 * laps 4 5 prog + lastFr 4 5 prog - 5 :=
  answer_frame 4 prog

example : (List.map (fr 5) [.r, .o, .y, .g, .b, .v]) = [6, 1, 2, 3, 4, 5] := by decide
example : (List.map (fr 4) [.y, .g, .b, .v, .r, .o]) = [1, 2, 3, 4, 5, 6] := by decide

/-! ### Part 2 -/

/-- The least frame number in the program, starting from `m`. -/
def minFr (s : Nat) : Nat → List Color → Nat
  | m, [] => m
  | m, c :: cs => minFr s (min m (fr s c)) cs

theorem key_eq (c : Color) : key c = 6 - fr 5 c := by
  cases c <;> decide

theorem fr_le (s : Nat) (c : Color) : 1 ≤ fr s c ∧ fr s c ≤ 6 := by
  unfold fr; omega

theorem minFr_le (s : Nat) : ∀ (prog : List Color) (m : Nat), minFr s m prog ≤ m
  | [], m => by simp [minFr]
  | c :: cs, m => by
    have := minFr_le s cs (min m (fr s c))
    simp only [minFr]; omega

theorem maxKey_minFr : ∀ (prog : List Color) (m : Nat), m ≤ 6 →
    max (6 - m) (maxKey prog) = 6 - minFr 5 m prog
  | [], m, _ => by simp [maxKey, minFr]
  | c :: cs, m, h => by
    have hb := fr_le 5 c
    have ih := maxKey_minFr cs (min m (fr 5 c)) (by omega)
    simp only [maxKey, minFr]
    rw [key_eq]
    omega

/-- Part 2 from the least frame-5 number (the scalar path of both kernels). -/
theorem answer2_minFr (prog : List Color) (h : prog ≠ []) :
    answer2 prog = 6 * prog.length - 6 + minFr 5 6 prog := by
  rw [answer2_closed]
  have hm := maxKey_minFr prog 6 (by decide)
  have hle := minFr_le 5 prog 6
  have hlen : 1 ≤ prog.length := by
    cases prog with
    | nil => exact absurd rfl h
    | cons _ _ => simp
  simp only [Nat.sub_self, Nat.zero_max] at hm
  omega

theorem minFr_orange : ∀ (prog : List Color) (m : Nat), 1 ≤ m → Color.o ∈ prog →
    minFr 5 m prog = 1
  | [], _, _, h => absurd h (by simp)
  | c :: cs, m, hm, h => by
    simp only [minFr]
    rcases List.mem_cons.mp h with rfl | h'
    · have h1 : fr 5 Color.o = 1 := by decide
      have : min m (fr 5 Color.o) = 1 := by rw [h1]; omega
      rw [this]
      have := minFr_le 5 cs 1
      have hpos : ∀ (l : List Color) (k : Nat), 1 ≤ k → 1 ≤ minFr 5 k l := by
        intro l
        induction l with
        | nil => intro k hk; simpa [minFr] using hk
        | cons d ds ih => intro k hk; simp only [minFr]; exact ih _ (by have := fr_le 5 d; omega)
      have := hpos cs 1 (Nat.le_refl 1)
      omega
    · exact minFr_orange cs _ (by have := fr_le 5 c; omega) h'

/-- The fast path of both kernels: an orange anywhere gives `6n − 5`. -/
theorem answer2_orange (prog : List Color) (h : Color.o ∈ prog) :
    answer2 prog = 6 * prog.length - 5 := by
  have hne : prog ≠ [] := by intro e; subst e; simp at h
  rw [answer2_minFr prog hne, minFr_orange prog 6 (by decide) h]
  have hlen : 1 ≤ prog.length := by
    cases prog with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  omega

end Day02.Asm
