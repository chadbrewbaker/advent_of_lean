/-
Advent of Code 2026, Day 6, part 2: the specification, and why the grid's distances settle the placement.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

Part 2 sets the grid down in the plane. Wired lights are the same distance apart and the wires form squares,
so cell (i, j) of some grid goes to `o + i·u + j·v`, where v is u turned a quarter turn (either way) and
u ≠ 0 (`Placement`). Three lights are pinned to given points (`Placed`). The question: where does a given
light go?

The tool here is distance. In every grid, the number of wires between two lights equals the distance between
their cells (`path_exists`, with part 1's `within_dist`). So two grids of the same manual agree on every
distance between cells (`dist_eq`), even though the grids may be turned or flipped relative to each other.
`Part2.lean` uses those distances to pin the corners and the anchors of any grid, then solves for o, u and v.
-/
import Day06.Check

namespace Day06

/-- A placement of the grid in the plane: light x goes to `o + i·u + j·v` where (i, j) is its cell in some
grid, v is u turned a quarter turn either way, and u ≠ 0. -/
def Placement (m : Manual) (P : Nat → Int × Int) : Prop :=
  ∃ n pos, IsGrid m n pos ∧ ∃ o u v : Int × Int, u ≠ (0, 0) ∧ (v = (-u.2, u.1) ∨ v = (u.2, -u.1)) ∧
    ∀ x, Light m x → P x = (o.1 + (pos x).1 * u.1 + (pos x).2 * v.1, o.2 + (pos x).1 * u.2 + (pos x).2 * v.2)

/-- A placement that puts each anchor light at its point. -/
def Placed (m : Manual) (anchors : List (Nat × (Int × Int))) (P : Nat → Int × Int) : Prop :=
  Placement m P ∧ ∀ a ∈ anchors, P a.1 = a.2

/-- In a grid, two lights are joined by a path of as many wires as the distance between their cells. -/
theorem path_exists {m : Manual} {n : Nat} {pos : Nat → Nat × Nat} (hg : IsGrid m n pos) {x : Nat}
    (hx : Light m x) : ∀ d z, Light m z → dist (pos x) (pos z) = d → Within m x d z := by
  intro d
  induction d with
  | zero =>
    intro z hz h
    have e : pos x = pos z := by unfold dist at h; exact Prod.ext (by omega) (by omega)
    rw [hg.inj z x hz hx e.symm]; exact .refl
  | succ d ih =>
    intro z hz h
    have hin := hg.inside z hz
    have hxin := hg.inside x hx
    -- a neighbouring cell q of z's cell, one step closer to x's cell
    have : ∃ q : Nat × Nat, q.1 < n ∧ q.2 < n ∧ Adj q (pos z) ∧ dist (pos x) q = d := by
      unfold dist at h
      by_cases h1 : (pos x).1 < (pos z).1
      · exact ⟨((pos z).1 - 1, (pos z).2), by simp; omega, by simp; omega, by unfold Adj; simp <;> omega,
          by unfold dist; simp; omega⟩
      by_cases h2 : (pos z).1 < (pos x).1
      · exact ⟨((pos z).1 + 1, (pos z).2), by simp; omega, by simp; omega, by unfold Adj; simp <;> omega,
          by unfold dist; simp; omega⟩
      by_cases h3 : (pos x).2 < (pos z).2
      · exact ⟨((pos z).1, (pos z).2 - 1), by simp; omega, by simp; omega, by unfold Adj; simp <;> omega,
          by unfold dist; simp; omega⟩
      · exact ⟨((pos z).1, (pos z).2 + 1), by simp; omega, by simp; omega, by unfold Adj; simp <;> omega,
          by unfold dist; simp; omega⟩
    obtain ⟨q, hq1, hq2, ha, hd⟩ := this
    obtain ⟨y, hy, e⟩ := hg.onto q.1 q.2 hq1 hq2
    have hyq : pos y = q := e
    exact .step (ih y hy (hyq ▸ hd)) ((hg.wires y z hy hz).2 (hyq ▸ ha))

/-- Two grids of the same manual agree on the distance between the cells of any two lights. -/
theorem dist_eq {m : Manual} {n n' : Nat} {pos pos' : Nat → Nat × Nat} (hg : IsGrid m n pos)
    (hg' : IsGrid m n' pos') {x z : Nat} (hx : Light m x) (hz : Light m z) :
    dist (pos' x) (pos' z) = dist (pos x) (pos z) := by
  have h1 := within_dist hg' hx (path_exists hg hx _ z hz rfl)
  have h2 := within_dist hg hx (path_exists hg' hx _ z hz rfl)
  omega

/-- A passing certificate fixes the side of every grid. -/
theorem check_side {c : Cert} {m : Manual} (h : check c m = true) {n : Nat} {pos : Nat → Nat × Nat}
    (hg : IsGrid m n pos) : n = c.d + 1 := by
  have hp := passed h
  have hnd : (lightList c).Nodup := List.nodup_range.filter _
  have hll : ∀ y ∈ lightList c, Light m y := fun y hy => (light_iff hp).2 (List.mem_filter.1 hy).2
  exact (middle_of_bound hg ((light_iff hp).2 hp.mid) (check_within h) _ hnd hll hp.count).2.1

theorem light_of_check {c : Cert} {m : Manual} (h : check c m = true) {x : Nat} (hx : c.lightB x = true) :
    Light m x := (light_iff (passed h)).2 hx

end Day06
