/-
Advent of Code 2026, Day 12: checking a fewest-steps claim on a block small enough to list cell by cell.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

Upper bound: a walk, listed. Lower bound: a labelling φ of the cells with φ = 0 on the left column's floor,
changing by at most one from a floor cell to a floor neighbour (`lipschitz`): along any walk φ grows by at
most one a step, so a walk ending at a right-column floor cell with φ ≥ n takes at least n steps.
`minSteps_of_cert` puts the two together.
-/
import Day12.Spec

namespace Day12

/-- The label of (i, j) (0 off the table). -/
def lab (φ : List (List Nat)) (p : Nat × Nat) : Nat := (φ.getD p.1 []).getD p.2 0

/-- Floor, as a Bool. -/
def floorB (s : Schematic) (k : Nat) (x : Char) (p : Nat × Nat) : Bool :=
  decide (p.1 < side s k) && decide (p.2 < side s k) && cell s k x p.1 p.2 == '.'

theorem floorB_iff {s : Schematic} {k : Nat} {x : Char} {p : Nat × Nat} :
    floorB s k x p = true ↔ Floor s k x p := by
  simp [floorB, Floor, and_assoc]

/-- The checks at one cell p = (i, j): if p is floor, its right and lower floor neighbours differ from it by
at most one in φ, it is 0 if in the left column, and at least n if in the right column. -/
def cellOk (s : Schematic) (k : Nat) (x : Char) (φ : List (List Nat)) (n i j : Nat) : Bool :=
  !floorB s k x (i, j) ||
    ((!floorB s k x (i, j + 1) || (lab φ (i, j + 1) ≤ lab φ (i, j) + 1 && lab φ (i, j) ≤ lab φ (i, j + 1) + 1)) &&
     (!floorB s k x (i + 1, j) || (lab φ (i + 1, j) ≤ lab φ (i, j) + 1 && lab φ (i, j) ≤ lab φ (i + 1, j) + 1)) &&
     (j != 0 || lab φ (i, j) == 0) &&
     (j != side s k - 1 || n ≤ lab φ (i, j)))

/-- The checks at every cell. -/
def certOk (s : Schematic) (k : Nat) (x : Char) (φ : List (List Nat)) (n : Nat) : Bool :=
  (List.range (side s k)).all fun i => (List.range (side s k)).all fun j => cellOk s k x φ n i j

theorem cellOk_of {s : Schematic} {k : Nat} {x : Char} {φ : List (List Nat)} {n : Nat}
    (h : certOk s k x φ n = true) {p : Nat × Nat} (hp : Floor s k x p) :
    (floorB s k x (p.1, p.2 + 1) = true → lab φ (p.1, p.2 + 1) ≤ lab φ p + 1 ∧ lab φ p ≤ lab φ (p.1, p.2 + 1) + 1) ∧
    (floorB s k x (p.1 + 1, p.2) = true → lab φ (p.1 + 1, p.2) ≤ lab φ p + 1 ∧ lab φ p ≤ lab φ (p.1 + 1, p.2) + 1) ∧
    (p.2 = 0 → lab φ p = 0) ∧ (p.2 = side s k - 1 → n ≤ lab φ p) := by
  have hc : cellOk s k x φ n p.1 p.2 = true := by
    simp only [certOk, List.all_eq_true, List.mem_range] at h
    exact h p.1 hp.1 p.2 hp.2.1
  have hpB : floorB s k x (p.1, p.2) = true := floorB_iff.mpr hp
  simp only [cellOk, hpB, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hr, hd⟩, hl⟩, hrt⟩ := hc
  refine ⟨fun hq => ?_, fun hq => ?_, fun h0 => ?_, fun h1 => ?_⟩
  · rcases hr with h | h
    · simp [hq] at h
    · exact h
  · rcases hd with h | h
    · simp [hq] at h
    · exact h
  · rcases hl with h | h
    · exact absurd h0 h
    · exact h
  · rcases hrt with h | h
    · exact absurd h1 h
    · exact h

theorem cert_step {s : Schematic} {k : Nat} {x : Char} {φ : List (List Nat)} {n : Nat}
    (h : certOk s k x φ n = true) {p q : Nat × Nat} (hp : Floor s k x p) (hq : Floor s k x q)
    (hadj : Adj p q) : lab φ q ≤ lab φ p + 1 := by
  have hpB := floorB_iff.mpr hp
  have hqB := floorB_iff.mpr hq
  rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have e : q = (p.1, p.2 + 1) := by ext <;> simp <;> omega
    rw [e] at hqB ⊢; exact ((cellOk_of h hp).1 hqB).1
  · have e : p = (q.1, q.2 + 1) := by ext <;> simp <;> omega
    have := (cellOk_of h hq).1 (e ▸ hpB); rw [← e] at this; exact this.2
  · have e : q = (p.1 + 1, p.2) := by ext <;> simp <;> omega
    rw [e] at hqB ⊢; exact ((cellOk_of h hp).2.1 hqB).1
  · have e : p = (q.1 + 1, q.2) := by ext <;> simp <;> omega
    have := (cellOk_of h hq).2.1 (e ▸ hpB); rw [← e] at this; exact this.2

theorem walk_head {s : Schematic} {k : Nat} {x : Char} : ∀ {p : Nat × Nat} {w : List (Nat × Nat)},
    Walk s k x (p :: w) → Floor s k x p
  | _, [], h => h
  | _, _ :: _, h => h.1

/-- Along a walk, φ at the end is at most φ at the start plus the number of steps. -/
theorem lab_walk {s : Schematic} {k : Nat} {x : Char} {φ : List (List Nat)} {n : Nat}
    (h : certOk s k x φ n = true) : ∀ (w : List (Nat × Nat)) (p : Nat × Nat), Walk s k x (p :: w) →
      lab φ ((p :: w).getLast (by simp)) ≤ lab φ p + w.length ∧ Floor s k x ((p :: w).getLast (by simp))
  | [], p, hw => by simp; exact hw
  | q :: w, p, hw => by
    obtain ⟨hp, hadj, hw'⟩ := hw
    have h1 := cert_step h hp (walk_head hw') hadj
    have h2 := lab_walk h w q hw'
    simp only [List.getLast_cons_cons, List.length_cons] at h2 ⊢
    exact ⟨by omega, h2.2⟩

theorem minSteps_of_cert {s : Schematic} {k : Nat} {x : Char} {φ : List (List Nat)} {n : Nat}
    (h : certOk s k x φ n = true) (w : List (Nat × Nat)) (hw : Across s k x w) (hl : w.length = n + 1) :
    MinSteps s k x n := by
  refine ⟨⟨w, hw, hl⟩, fun v hv => ?_⟩
  obtain ⟨hv, h0, h1⟩ := hv
  match v, hv, h0, h1 with
  | p :: v', hv, h0, h1 =>
    have hp := walk_head hv
    obtain ⟨hlab, hend⟩ := lab_walk h v' p hv
    have hp0 := (cellOk_of h hp).2.2.1 (by simpa using h0)
    rw [List.getLast?_eq_some_getLast (by simp)] at h1
    have heN := (cellOk_of h hend).2.2.2 (by simpa using h1)
    simp; omega

/-- Walk, as a Bool check. -/
def walkB (s : Schematic) (k : Nat) (x : Char) : List (Nat × Nat) → Bool
  | [] => false
  | [p] => floorB s k x p
  | p :: q :: w => floorB s k x p &&
      (decide (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) || decide (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1)))
      && walkB s k x (q :: w)

theorem walk_of_walkB {s : Schematic} {k : Nat} {x : Char} : ∀ w, walkB s k x w = true → Walk s k x w
  | [], h => by simp [walkB] at h
  | [p], h => floorB_iff.mp h
  | p :: q :: w, h => by
    simp only [walkB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨floorB_iff.mp h.1.1, h.1.2, walk_of_walkB (q :: w) h.2⟩

end Day12
