/-
Day 2: the arithmetic of the superoptimized NEON kernel v3 (`02/perf/day02_fast.c`, `solve_v3`).
AI-assisted (Claude), human review required.

The lane superoptimizer (`superopt/lanes.py`, outside this repo) found that one polynomial multiply,
`pmul x, #25`, orders the letters around the cycle starting at yellow: r o y g b v map to
194 231 33 47 82 166, and y < g < b < v < r < o. So part 1 needs four NEON operations per block of 16
letters (pmul, ext, cmhs, sub) instead of six.

* `pmul8`, `hmap`        : NEON `pmul` on bytes (carry-less multiply, low 8 bits), and the lane value.
* `hmap_le_iff`          : lane values compare like `rotY` (y 1, g 2, b 3, v 4, r 5, o 6).
* `answer_rotY`          : counting laps in the yellow-first numbering, from red (5):
                           part 1 = 6 · laps + rotY(last) − 5.
* `hLaps_eq`             : the kernel's lane count (lane value at most the previous one's, red
                           before the first letter) is those laps.
* `answer2_of_orange`    : if the program contains an orange, part 2 = 6 · n − 5 (orange has the
                           largest key), so v3 does no part 2 work per block once it has seen one.
                           Without an orange v3 runs v2.
Every numbering of the cycle gives the same distance (the moves telescope), so this is the same
answer as `Fast.fused`; the theorems check it directly against `answer` and `answer2`.
-/
import Day02.Fast

namespace Day02

/-- NEON `pmul` on one byte lane: carry-less product, low 8 bits. -/
def pmul8 (a b : Nat) : Nat :=
  ((List.range 8).foldl (fun acc i => if (b >>> i) % 2 = 1 then acc ^^^ (a <<< i) else acc) 0) % 256

/-- v3's lane value of a letter. -/
def hmap (c : Color) : Nat := pmul8 c.byte 25

example : [Color.r, .o, .y, .g, .b, .v].map hmap = [194, 231, 33, 47, 82, 166] := by decide

/-- The cycle numbered from yellow: y 1, g 2, b 3, v 4, r 5, o 6. -/
def rotYN (a : Nat) : Nat := (a + 4) % 6 + 1

def Color.rotY (c : Color) : Nat := rotYN c.idx

theorem hmap_le_iff (c d : Color) : hmap c ≤ hmap d ↔ c.rotY ≤ d.rotY := by
  cases c <;> cases d <;> decide

/-- One move in the yellow-first numbering. -/
theorem move_rotY {a : Nat} (ha : a < 6) (c : Color) :
    (c.idx + 5 - a) % 6 + 1 + rotYN a = c.rotY + 6 * (if c.rotY ≤ rotYN a then 1 else 0) := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases this with h | h | h | h | h | h <;> subst h <;> cases c <;> decide

/-- The yellow-first lap count after a prefix, and the color the robot is on. -/
structure StY where
  prev : Nat
  laps : Nat

def StY.step (s : StY) (c : Color) : StY :=
  ⟨c.rotY, s.laps + (if c.rotY ≤ s.prev then 1 else 0)⟩

/-- On red: `rotY` 5. -/
def StY.start : StY := ⟨5, 0⟩

theorem foldY_inv : ∀ (prog : List Color) (a : Nat) (s : StY), a < 6 → s.prev = rotYN a →
    distance a prog + s.prev + 6 * s.laps =
      6 * (prog.foldl StY.step s).laps + (prog.foldl StY.step s).prev
  | [], _, _, _, _ => by simp only [List.foldl_nil, distance]; omega
  | c :: cs, a, s, ha, hp => by
    have ih := foldY_inv cs c.idx (s.step c) c.idx_lt rfl
    have hd := distance_cons ha c cs
    have hmv := move_rotY ha c
    simp only [List.foldl_cons, StY.step] at ih ⊢
    rw [hd, hp]
    rw [hp] at ih
    have : c.rotY = rotYN c.idx := rfl
    omega

/-- Part 1 from the yellow-first laps. -/
theorem answer_rotY (prog : List Color) :
    answer prog + 5 = 6 * (prog.foldl StY.step StY.start).laps + (prog.foldl StY.step StY.start).prev := by
  have := foldY_inv prog 0 StY.start (by decide) rfl
  unfold answer
  simp only [StY.start] at this ⊢
  omega

/-- The kernel's count: lane value at most the previous byte's, starting after byte `p`. -/
def hLapsFrom (p : Nat) (bs : List Nat) : Nat :=
  ((p :: bs).zip bs).countP (fun pc => decide (pmul8 pc.2 25 ≤ pmul8 pc.1 25))

theorem hLapsFrom_eq : ∀ (prog : List Color) (d : Color) (s : StY), s.prev = d.rotY →
    s.laps + hLapsFrom d.byte (prog.map Color.byte) = (prog.foldl StY.step s).laps
  | [], _, s, _ => by simp [hLapsFrom]
  | c :: cs, d, s, hp => by
    have ih := hLapsFrom_eq cs c (s.step c) rfl
    simp only [List.map_cons, List.foldl_cons, hLapsFrom, List.zip_cons_cons,
      List.countP_cons] at ih ⊢
    rw [← ih]
    simp only [StY.step, hp]
    have h := hmap_le_iff c d
    unfold hmap at h
    by_cases hc : c.rotY ≤ d.rotY
    · simp [hc, h.2 hc]; omega
    · have : ¬ pmul8 c.byte 25 ≤ pmul8 d.byte 25 := fun e => hc (h.1 e)
      simp [hc, this]

/-- The kernel's lap count, with red (114) before the first letter, gives part 1. -/
theorem hLaps_eq (prog : List Color) :
    answer prog + 5 =
      6 * hLapsFrom 114 (prog.map Color.byte) + (prog.foldl StY.step StY.start).prev := by
  have := hLapsFrom_eq prog .r StY.start rfl
  have h0 : StY.start.laps = 0 := rfl
  have hb : Color.r.byte = 114 := rfl
  rw [h0, hb, Nat.zero_add] at this
  rw [answer_rotY, ← this]

/-- The robot ends on the last letter's color (red, 5, for the empty program). -/
theorem foldY_prev : ∀ (prog : List Color) (s : StY),
    (prog.foldl StY.step s).prev = (prog.getLast?.map Color.rotY).getD s.prev
  | [], _ => rfl
  | [c], _ => rfl
  | c :: d :: ds, s => by
    rw [List.foldl_cons, foldY_prev (d :: ds) (s.step c), List.getLast?_cons_cons]
    cases h : (d :: ds).getLast? with
    | none => simp at h
    | some x => rfl

theorem le_maxKey : ∀ {l : List Color} {c : Color}, c ∈ l → key c ≤ maxKey l
  | d :: ds, c, h => by
    simp only [maxKey]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_maxKey h; omega

/-- With an orange in the program, part 2 is 6 · n − 5. -/
theorem answer2_of_orange (prog : List Color) (h : Color.o ∈ prog) :
    answer2 prog = 6 * prog.length - 5 := by
  have h1 := le_maxKey h
  have h2 := maxKey_le_five prog
  have : key .o = 5 := rfl
  rw [answer2_closed]
  omega

end Day02
