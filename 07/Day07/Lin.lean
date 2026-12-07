/-
Advent of Code 2026, Day 7, part 2: certificates that a location is forced.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

Each line is a linear equation in the coordinates (`lineForm`): `n is at x,y` says n = (x, y), `n is d from m`
says n - m = d, `n is between a and b` says 2 n - a - b = 0. A certificate is a list of lines (by index) with
integer weights c_i. If the weighted sum of the left sides collapses to D times the coordinate of one name,
then in every placement P / d that makes the lines true, D * P n = d * (the weighted sum of the right sides)
(`forced_mul`). This is the linear-algebra fact behind "X is forced", checked term by term.

`place`: a whole placement, given as a list; `placeOk` checks that every line holds for it.
-/
import Day07.Cert
import Day07.Spec2

namespace Day07

/-- The i-th element. -/
def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, k + 1 => nth l k

theorem nth_mem {α : Type} {a : α} : ∀ {l : List α} {k : Nat}, nth l k = some a → a ∈ l
  | [], _, h => by simp [nth] at h
  | b :: l, 0, h => by simp only [nth, Option.some.injEq] at h; subst h; simp
  | b :: l, k + 1, h => List.mem_cons_of_mem _ (nth_mem (l := l) (k := k) h)

/-- A linear form: a list of (name, coefficient). -/
abbrev Form := List (Nat × Int)

def ev (g : Nat → Int) : Form → Int
  | [] => 0
  | (n, c) :: f => c * g n + ev g f

theorem ev_append (g : Nat → Int) : ∀ f h : Form, ev g (f ++ h) = ev g f + ev g h
  | [], h => by simp [ev]
  | (n, c) :: f, h => by simp only [List.cons_append, ev, ev_append g f h, Int.add_assoc]

def scale (k : Int) (f : Form) : Form := f.map fun e => (e.1, k * e.2)

theorem ev_scale (g : Nat → Int) (k : Int) : ∀ f : Form, ev g (scale k f) = k * ev g f
  | [] => by simp [scale, ev]
  | (n, c) :: f => by
    have ih := ev_scale g k f
    simp only [scale, List.map_cons, ev] at ih ⊢
    rw [ih, Int.mul_add, Int.mul_assoc]

/-- A line as an equation: left side (a form), right side (x, y). -/
def lineForm (n : Nat) : Rule → Form × Int × Int
  | .pt x y => ([(n, 1)], x, y)
  | .rel m dx dy => ([(n, 1), (m, -1)], dx, dy)
  | .mid a b => ([(n, 2), (a, -1), (b, -1)], 0, 0)

theorem lineForm_ev {d : Int} {P : Nat → Int × Int} {n : Nat} {r : Rule} (h : HoldsAt d P n r) :
    ev (fun k => (P k).1) (lineForm n r).1 = d * (lineForm n r).2.1 ∧
    ev (fun k => (P k).2) (lineForm n r).1 = d * (lineForm n r).2.2 := by
  cases r with
  | pt x y =>
    simp only [HoldsAt] at h
    simp only [lineForm, ev, h]; omega
  | rel m dx dy =>
    simp only [HoldsAt] at h
    simp only [lineForm, ev, h]; omega
  | mid a b =>
    simp only [HoldsAt] at h
    simp only [lineForm, ev]; omega

/-- The weighted sum of the listed lines: left side and right sides. -/
def combine (ins : Instrs) : List (Int × Nat) → Option (Form × Int × Int)
  | [] => some ([], 0, 0)
  | (c, i) :: rest =>
    match nth ins i, combine ins rest with
    | some l, some s => some (scale c (lineForm l.1 l.2).1 ++ s.1,
        c * (lineForm l.1 l.2).2.1 + s.2.1, c * (lineForm l.1 l.2).2.2 + s.2.2)
    | _, _ => none

theorem combine_ev {ins : Instrs} {d : Int} {P : Nat → Int × Int} (hs : SatAt ins d P) :
    ∀ {cs : List (Int × Nat)} {s : Form × Int × Int}, combine ins cs = some s →
      ev (fun k => (P k).1) s.1 = d * s.2.1 ∧ ev (fun k => (P k).2) s.1 = d * s.2.2
  | [], s, h => by
    simp only [combine, Option.some.injEq] at h; subst h; simp [ev]
  | (c, i) :: rest, s, h => by
    simp only [combine] at h
    cases hl : nth ins i with
    | none => simp [hl] at h
    | some l =>
      cases hr : combine ins rest with
      | none => simp [hl, hr] at h
      | some s' =>
        simp only [hl, hr, Option.some.injEq] at h
        subst h
        have hline := lineForm_ev (hs l (nth_mem hl))
        have ih := combine_ev hs hr
        simp only [ev_append, ev_scale, hline.1, hline.2, ih.1, ih.2]
        constructor <;> rw [Int.mul_add, Int.mul_left_comm]

/-- Add c times name n to a form, merging with an existing term for n. -/
def addTerm (n : Nat) (c : Int) : Form → Form
  | [] => if c = 0 then [] else [(n, c)]
  | (m, e) :: f => if m = n then (if e + c = 0 then f else (m, e + c) :: f) else (m, e) :: addTerm n c f

theorem ev_addTerm (g : Nat → Int) (n : Nat) (c : Int) :
    ∀ f : Form, ev g (addTerm n c f) = c * g n + ev g f
  | [] => by
    by_cases hc : c = 0
    · simp [addTerm, ev, hc]
    · simp [addTerm, ev, hc]
  | (m, e) :: f => by
    rw [addTerm]
    by_cases hm : m = n
    · rw [if_pos hm]
      subst hm
      have hd : (e + c) * g m = e * g m + c * g m := Int.add_mul _ _ _
      by_cases h0 : e + c = 0
      · rw [if_pos h0]
        simp only [ev]
        rw [h0, Int.zero_mul] at hd
        omega
      · rw [if_neg h0]
        simp only [ev]
        omega
    · rw [if_neg hm]
      simp only [ev, ev_addTerm g n c f]
      omega

/-- Collect like terms: add the terms of f into acc, one at a time. -/
def norm : Form → Form → Form
  | acc, [] => acc
  | acc, (n, c) :: f => norm (addTerm n c acc) f

theorem ev_norm (g : Nat → Int) : ∀ acc f : Form, ev g (norm acc f) = ev g acc + ev g f
  | acc, [] => by simp [norm, ev]
  | acc, (n, c) :: f => by
    simp only [norm, ev_norm g _ f, ev_addTerm, ev]
    omega

/-- The weighted lines collapse to D times name n, with right sides (sx, sy). -/
def forcedBy (ins : Instrs) (cs : List (Int × Nat)) (n : Nat) (D sx sy : Int) : Bool :=
  match combine ins cs with
  | some s => decide (norm [] s.1 = [(n, D)]) && decide (s.2.1 = sx) && decide (s.2.2 = sy)
  | none => false

theorem forced_mul {ins : Instrs} {cs : List (Int × Nat)} {n : Nat} {D sx sy d : Int}
    {P : Nat → Int × Int} (h : forcedBy ins cs n D sx sy = true) (hs : SatAt ins d P) :
    D * (P n).1 = d * sx ∧ D * (P n).2 = d * sy := by
  simp only [forcedBy] at h
  cases hc : combine ins cs with
  | none => simp [hc] at h
  | some s =>
    simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hn, h1⟩, h2⟩ := h
    have he := combine_ev hs hc
    have ex := ev_norm (fun k => (P k).1) [] s.1
    have ey := ev_norm (fun k => (P k).2) [] s.1
    rw [hn] at ex ey
    simp only [ev] at ex ey
    rw [← h1, ← h2]
    omega

/-- n is forced to p: D * n = D * p in every placement, with D ≠ 0. -/
theorem forced_eq {ins : Instrs} {cs : List (Int × Nat)} {n : Nat} {D : Int} {p : Int × Int}
    (h : forcedBy ins cs n D (D * p.1) (D * p.2) = true) (hD : D ≠ 0) :
    ∀ d P, SatAt ins d P → P n = (d * p.1, d * p.2) := by
  intro d P hs
  have ⟨h1, h2⟩ := forced_mul h hs
  rw [Int.mul_left_comm] at h1 h2
  exact Prod.ext (Int.eq_of_mul_eq_mul_left hD h1) (Int.eq_of_mul_eq_mul_left hD h2)

/-- The placement a list gives: listed names at their listed points, others at the origin. -/
def place (c : Cert) (n : Nat) : Int × Int := (find c n).getD (0, 0)

def holdsB (d : Int) (c : Cert) (n : Nat) : Rule → Bool
  | .pt x y => decide (place c n = (d * x, d * y))
  | .rel m dx dy => decide (place c n = ((place c m).1 + d * dx, (place c m).2 + d * dy))
  | .mid a b => decide (2 * (place c n).1 = (place c a).1 + (place c b).1) &&
                decide (2 * (place c n).2 = (place c a).2 + (place c b).2)

def placeOk (ins : Instrs) (d : Int) (c : Cert) : Bool := ins.all fun l => holdsB d c l.1 l.2

theorem placeOk_sat {ins : Instrs} {d : Int} {c : Cert} (h : placeOk ins d c = true) :
    SatAt ins d (place c) := by
  intro l hl
  simp only [placeOk, List.all_eq_true] at h
  have h1 := h l hl
  cases hr : l.2 with
  | pt x y => simp only [hr, holdsB, decide_eq_true_eq] at h1; simp only [HoldsAt]; exact h1
  | rel m dx dy => simp only [hr, holdsB, decide_eq_true_eq] at h1; simp only [HoldsAt]; exact h1
  | mid a b =>
    simp only [hr, holdsB, Bool.and_eq_true, decide_eq_true_eq] at h1; simp only [HoldsAt]; exact h1

end Day07
