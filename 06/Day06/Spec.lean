/-
Advent of Code 2026, Day 6 ("Obscured Airfield"), part 1: the specification and the theorem that pins the
middle light.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The manual lists lines `a-b,c,...`: light a is wired to lights b, c, ... (wires have no direction). The
lights form a square grid of side n, each wired to its orthogonal neighbours and nothing else. The question:
the light in the middle of the grid.

* `Conn m a b`: the manual wires a and b (in either direction). `Light m x`: x appears in the manual.
* `IsGrid m n pos`: `pos` puts the lights on an n × n grid, one light per cell, every cell used, and two
  lights are wired exactly when their cells are neighbours.
* `Middle m x`: for some such grid with n odd, x sits in the middle cell `(n / 2, n / 2)`.

The manual does not say which way up the grid is, so a grid is not unique. `middle_of_bound` shows that the
middle is the same for every grid anyway. Suppose x is within d wires of every light (`Within`), and there are
at least (d + 1)² lights. Then in every grid `pos x` is the middle, n = d + 1, and n is odd: the four corners
are each within d steps of x, and that forces x to the centre (`center_of_corners`).
-/
namespace Day06

/-- The manual: one entry per line, a light and the lights its line lists. -/
abbrev Manual := List (Nat × List Nat)

/-- A manual line printed back as in the input: `a-b,c` (just `a` when it lists nothing). -/
def renderLine (l : Nat × List Nat) : String :=
  toString l.1 ++ (if l.2.isEmpty then "" else "-" ++ ",".intercalate (l.2.map toString))

/-- The manual printed back, lines joined by newlines. -/
def render (m : Manual) : String := "\n".intercalate (m.map renderLine)

/-- The manual wires a and b: a's line lists b, or b's line lists a. -/
def Conn (m : Manual) (a b : Nat) : Prop :=
  (∃ l ∈ m, l.1 = a ∧ b ∈ l.2) ∨ (∃ l ∈ m, l.1 = b ∧ a ∈ l.2)

/-- x is a light: it appears in the manual. -/
def Light (m : Manual) (x : Nat) : Prop := ∃ l ∈ m, l.1 = x ∨ x ∈ l.2

/-- Two cells of the grid are neighbours: same row and next column, or same column and next row. -/
def Adj (p q : Nat × Nat) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

/-- `pos` lays the lights out as an n × n grid whose neighbours are exactly the wired pairs. -/
structure IsGrid (m : Manual) (n : Nat) (pos : Nat → Nat × Nat) : Prop where
  inside : ∀ x, Light m x → (pos x).1 < n ∧ (pos x).2 < n
  onto : ∀ i j, i < n → j < n → ∃ x, Light m x ∧ pos x = (i, j)
  inj : ∀ x y, Light m x → Light m y → pos x = pos y → x = y
  wires : ∀ x y, Light m x → Light m y → (Conn m x y ↔ Adj (pos x) (pos y))

/-- x is in the middle of some grid of odd side. -/
def Middle (m : Manual) (x : Nat) : Prop :=
  ∃ n pos, IsGrid m n pos ∧ n % 2 = 1 ∧ Light m x ∧ pos x = (n / 2, n / 2)

theorem Conn.light_left {m : Manual} {a b : Nat} : Conn m a b → Light m a
  | Or.inl ⟨l, hl, e, _⟩ => ⟨l, hl, Or.inl e⟩
  | Or.inr ⟨l, hl, _, h⟩ => ⟨l, hl, Or.inr h⟩

theorem Conn.light_right {m : Manual} {a b : Nat} : Conn m a b → Light m b
  | Or.inl ⟨l, hl, _, h⟩ => ⟨l, hl, Or.inr h⟩
  | Or.inr ⟨l, hl, e, _⟩ => ⟨l, hl, Or.inl e⟩

theorem Conn.symm {m : Manual} {a b : Nat} : Conn m a b → Conn m b a := Or.symm

/-- x reaches z along d wires. -/
inductive Within (m : Manual) (x : Nat) : Nat → Nat → Prop
  | refl : Within m x 0 x
  | step {d y z : Nat} : Within m x d y → Conn m y z → Within m x (d + 1) z

/-- The grid distance between two cells. -/
def dist (p q : Nat × Nat) : Nat := (p.1 - q.1) + (q.1 - p.1) + (p.2 - q.2) + (q.2 - p.2)

/-- One wire moves at most one cell. -/
theorem dist_adj {p q : Nat × Nat} (r : Nat × Nat) (h : Adj p q) : dist r q ≤ dist r p + 1 := by
  unfold Adj at h; unfold dist; omega

/-- In a grid, d wires move at most d cells. -/
theorem within_dist {m : Manual} {n : Nat} {pos : Nat → Nat × Nat} (hg : IsGrid m n pos) {x : Nat}
    (hx : Light m x) : ∀ {d z}, Within m x d z → dist (pos x) (pos z) ≤ d
  | _, _, .refl => by unfold dist; omega
  | _, _, .step (y := y) h c => by
    have := within_dist hg hx h
    have := dist_adj (pos x) ((hg.wires y _ c.light_left c.light_right).1 c)
    omega

/-- A cell within d of the four corners of an n × n grid, with d + 1 ≤ n, is the centre, and n = d + 1 is odd. -/
theorem center_of_corners {n d i j : Nat} (hi : i < n) (hj : j < n) (hd : d + 1 ≤ n)
    (h00 : dist (i, j) (0, 0) ≤ d) (h01 : dist (i, j) (0, n - 1) ≤ d)
    (h10 : dist (i, j) (n - 1, 0) ≤ d) (h11 : dist (i, j) (n - 1, n - 1) ≤ d) :
    i = n / 2 ∧ j = n / 2 ∧ n = d + 1 ∧ n % 2 = 1 := by
  unfold dist at *; simp only at *; omega

/-- A list without repeats mapped injectively into P is no longer than P. -/
theorem length_le_of_inj {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ {L : List α} {P : List β}, L.Nodup → (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (∀ x ∈ L, f x ∈ P) →
      L.length ≤ P.length
  | [], _, _, _, _ => Nat.zero_le _
  | x :: L, P, hl, hi, hs => by
    have hn := List.nodup_cons.1 hl
    have hx : f x ∈ P := hs x (by simp)
    have hsub : ∀ y ∈ L, f y ∈ P.erase (f x) := fun y hy =>
      (List.mem_erase_of_ne (fun e => hn.1 (hi y (by simp [hy]) x (by simp) e ▸ hy))).2 (hs y (by simp [hy]))
    have ih := length_le_of_inj f hn.2 (fun a ha b hb e => hi a (by simp [ha]) b (by simp [hb]) e) hsub
    have := List.length_erase_of_mem hx
    have : 0 < P.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

/-- The cells of the n × n grid. -/
def cells (n : Nat) : List (Nat × Nat) := (List.range n).flatMap fun i => (List.range n).map (i, ·)

theorem sum_const (c : Nat) : ∀ l : List Nat, (l.map fun _ => c).sum = l.length * c
  | [] => by simp
  | _ :: l => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_const c l, Nat.succ_mul]; omega

theorem cells_length (n : Nat) : (cells n).length = n * n := by
  simp only [cells, List.length_flatMap, List.length_map, List.length_range, sum_const]

theorem mem_cells {n : Nat} {p : Nat × Nat} (h1 : p.1 < n) (h2 : p.2 < n) : p ∈ cells n := by
  simp only [cells, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨p.1, h1, p.2, h2, rfl⟩

/-- In a grid holding k² distinct lights, the side is at least k. -/
theorem side_ge {m : Manual} {n : Nat} {pos : Nat → Nat × Nat} (hg : IsGrid m n pos) (L : List Nat)
    (hL : L.Nodup) (hl : ∀ x ∈ L, Light m x) {k : Nat} (hk : k * k ≤ L.length) : k ≤ n := by
  have h := length_le_of_inj pos hL (fun x hx y hy e => hg.inj x y (hl x hx) (hl y hy) e)
    (fun x hx => mem_cells (hg.inside x (hl x hx)).1 (hg.inside x (hl x hx)).2)
  rw [cells_length] at h
  apply Classical.byContradiction
  intro hlt
  have : n * n < k * k := Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  omega

/-- The middle is pinned: if x is within d wires of every light and there are (d + 1)² distinct lights, then
in every grid x is at the centre, the side is d + 1, and it is odd. -/
theorem middle_of_bound {m : Manual} {n : Nat} {pos : Nat → Nat × Nat} (hg : IsGrid m n pos) {x d : Nat}
    (hx : Light m x) (hw : ∀ z, Light m z → ∃ e, e ≤ d ∧ Within m x e z) (L : List Nat) (hL : L.Nodup)
    (hl : ∀ y ∈ L, Light m y) (hk : (d + 1) * (d + 1) ≤ L.length) :
    pos x = (n / 2, n / 2) ∧ n = d + 1 ∧ n % 2 = 1 := by
  have hn := side_ge hg L hL hl hk
  have corner : ∀ i j, i < n → j < n → dist (pos x) (i, j) ≤ d := fun i j hi hj => by
    obtain ⟨z, hz, e⟩ := hg.onto i j hi hj
    obtain ⟨e', he', hw'⟩ := hw z hz
    have := within_dist hg hx hw'
    rw [e] at this; omega
  have hin := hg.inside x hx
  obtain ⟨h1, h2, h3, h4⟩ := center_of_corners hin.1 hin.2 hn
    (corner 0 0 (by omega) (by omega)) (corner 0 (n - 1) (by omega) (by omega))
    (corner (n - 1) 0 (by omega) (by omega)) (corner (n - 1) (n - 1) (by omega) (by omega))
  exact ⟨Prod.ext h1 h2, h3, h4⟩

/-- So the middle light is unique: every light that is in the middle of some odd grid is x. -/
theorem middle_unique {m : Manual} {x d : Nat} (hx : Light m x)
    (hw : ∀ z, Light m z → ∃ e, e ≤ d ∧ Within m x e z) (L : List Nat) (hL : L.Nodup)
    (hl : ∀ y ∈ L, Light m y) (hk : (d + 1) * (d + 1) ≤ L.length) {y : Nat} (hy : Middle m y) : y = x := by
  obtain ⟨n, pos, hg, _, hly, hp⟩ := hy
  have := (middle_of_bound hg hx hw L hL hl hk).1
  exact hg.inj y x hly hx (hp.trans this.symm)

end Day06
