/-
Advent of Code 2026, Day 6, part 1: checking a grid certificate.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

A certificate (`Cert`) packs tables into big numbers (the kernel does arithmetic on big numbers quickly):
* `mask`: bit x is set when x is a light; checked equal to `lightMask m`, computed from the manual.
* `wmask`: bit 2k (2k + 1) is set when the wire from cell k to its right (lower) neighbour is listed; checked
  equal to `wireMask c m`, computed from the manual.
* `posN`: the cell of light x (row · 256 + column), 16 bits per light. `invN`: the light in cell `n i + j`.
* `parN`, `depN`: a tree of wires from the middle light `mid`: each other light's parent and depth (≤ d).

`check` tests all of it with `Bool` code. `check_grid` shows that a passing certificate gives a grid,
`check_within` that every light is within d wires of `mid`, and `check_middle` puts these together with
`middle_unique`.
-/
import Day06.Spec

namespace Day06

structure Cert where
  n : Nat        -- side of the grid
  N : Nat        -- every light is below N
  mid : Nat      -- the middle light
  d : Nat        -- every light is within d wires of mid
  mask : Nat     -- bit x: x is a light
  wmask : Nat    -- bit 2k / 2k + 1: the wire from cell k to its right / lower neighbour is listed
  posN : Nat
  invN : Nat
  parN : Nat
  depN : Nat

/-- Entry k (16 bits) of a packed table. -/
def field (P k : Nat) : Nat := (P >>> (16 * k)) % 65536

namespace Cert
variable (c : Cert)
def lightB (x : Nat) : Bool := c.mask.testBit x
def pos (x : Nat) : Nat × Nat := (field c.posN x / 256, field c.posN x % 256)
def inv (i j : Nat) : Nat := field c.invN (c.n * i + j)
def par (x : Nat) : Nat := field c.parN x
def dep (x : Nat) : Nat := field c.depN x
end Cert

/-- Set bit b of acc for each b in l. -/
def setBits (acc : Nat) (l : List Nat) : Nat := l.foldl (fun a b => a ||| 1 <<< b) acc

/-- Bit x is set for each light x of the manual. -/
def lightMask (m : Manual) : Nat := m.foldl (fun acc l => setBits (acc ||| 1 <<< l.1) l.2) 0

/-- The number of the grid edge between neighbouring cells p and q: 2k for the edge from cell k = n i + j to its
right neighbour, 2k + 1 to its lower neighbour. -/
def edgeIdx (n : Nat) (p q : Nat × Nat) : Nat :=
  if p.1 = q.1 then 2 * (n * p.1 + min p.2 q.2) else 2 * (n * min p.1 q.1 + p.2) + 1

/-- Bit e is set for each listed wire, numbered by the grid edge between its cells. -/
def wireMask (c : Cert) (m : Manual) : Nat :=
  m.foldl (fun acc l => l.2.foldl (fun a b => a ||| 1 <<< edgeIdx c.n (c.pos l.1) (c.pos b)) acc) 0

def adjB (p q : Nat × Nat) : Bool :=
  (p.1 == q.1 && (p.2 + 1 == q.2 || q.2 + 1 == p.2)) || (p.2 == q.2 && (p.1 + 1 == q.1 || q.1 + 1 == p.1))

theorem adjB_iff {p q : Nat × Nat} : adjB p q = true ↔ Adj p q := by
  simp only [adjB, Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- Every listed wire joins neighbouring cells. -/
def checkWires (c : Cert) (m : Manual) : Bool := m.all fun l => l.2.all fun b => adjB (c.pos l.1) (c.pos b)

/-- Light x: inside the grid, back from its cell, and one step of the tree from mid. -/
def lightOk (c : Cert) (x : Nat) : Bool :=
  decide ((c.pos x).1 < c.n) && decide ((c.pos x).2 < c.n) &&
  c.inv (c.pos x).1 (c.pos x).2 == x && decide (c.dep x ≤ c.d) &&
  ((x == c.mid && c.dep x == 0) ||
    (c.lightB (c.par x) && adjB (c.pos (c.par x)) (c.pos x) && c.dep (c.par x) + 1 == c.dep x))

def checkLights (c : Cert) : Bool := (List.range c.N).all fun x => !c.lightB x || lightOk c x

/-- Cell k = n i + j: its light is there, and the wires to the right and below are listed. -/
def cellOk (c : Cert) (k : Nat) : Bool :=
  let i := k / c.n; let j := k % c.n
  c.lightB (c.inv i j) && c.pos (c.inv i j) == (i, j) &&
  (!decide (j + 1 < c.n) || c.wmask.testBit (2 * k)) && (!decide (i + 1 < c.n) || c.wmask.testBit (2 * k + 1))

def checkCells (c : Cert) : Bool := (List.range (c.n * c.n)).all (cellOk c)

/-- The lights, in order. -/
def lightList (c : Cert) : List Nat := (List.range c.N).filter c.lightB

def check (c : Cert) (m : Manual) : Bool :=
  c.mask == lightMask m && decide (c.mask < 2 ^ c.N) && c.wmask == wireMask c m && checkWires c m &&
  checkLights c && checkCells c && c.lightB c.mid &&
  decide ((c.d + 1) * (c.d + 1) ≤ (lightList c).length) && decide (0 < c.n)

/-! ### Soundness -/

theorem testBit_or_shift (acc v w : Nat) : (acc ||| 1 <<< v).testBit w = (acc.testBit w || decide (w = v)) := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul]
  by_cases h : w = v
  · subst h; rw [Nat.testBit_two_pow_self]; simp
  · rw [Nat.testBit_two_pow_of_ne (Ne.symm h)]; simp [h]

theorem testBit_setBits (w : Nat) : ∀ (l : List Nat) (acc : Nat),
    (setBits acc l).testBit w = true ↔ acc.testBit w = true ∨ w ∈ l
  | [], acc => by simp [setBits]
  | b :: l, acc => by
    have := testBit_setBits w l (acc ||| 1 <<< b)
    simp only [setBits, List.foldl_cons] at this ⊢
    rw [this, testBit_or_shift]; simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, or_assoc]

theorem testBit_lightMask_aux (w : Nat) : ∀ (m : Manual) (acc : Nat),
    (m.foldl (fun acc l => setBits (acc ||| 1 <<< l.1) l.2) acc).testBit w = true ↔
      acc.testBit w = true ∨ Light m w
  | [], acc => by simp [Light]
  | l :: m, acc => by
    rw [List.foldl_cons, testBit_lightMask_aux w m, testBit_setBits, testBit_or_shift]
    simp only [Light, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp, or_assoc,
      eq_comm (a := l.1)]

theorem testBit_lightMask (m : Manual) (w : Nat) : (lightMask m).testBit w = true ↔ Light m w := by
  rw [lightMask, testBit_lightMask_aux]; simp

theorem testBit_wireMask_aux (c : Cert) (e : Nat) : ∀ (m : Manual) (acc : Nat),
    (m.foldl (fun acc l => l.2.foldl (fun a b => a ||| 1 <<< edgeIdx c.n (c.pos l.1) (c.pos b)) acc) acc).testBit e
      = true ↔ acc.testBit e = true ∨ ∃ l ∈ m, ∃ b ∈ l.2, edgeIdx c.n (c.pos l.1) (c.pos b) = e
  | [], acc => by simp
  | l :: m, acc => by
    have inner : ∀ (bs : List Nat) (a : Nat),
        (bs.foldl (fun a b => a ||| 1 <<< edgeIdx c.n (c.pos l.1) (c.pos b)) a).testBit e = true ↔
          a.testBit e = true ∨ ∃ b ∈ bs, edgeIdx c.n (c.pos l.1) (c.pos b) = e := by
      intro bs
      induction bs with
      | nil => simp
      | cons b bs ih =>
        intro a
        rw [List.foldl_cons, ih, testBit_or_shift]
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp, or_assoc,
          eq_comm (a := e)]
    rw [List.foldl_cons, testBit_wireMask_aux c e m, inner]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem testBit_wireMask (c : Cert) (m : Manual) (e : Nat) :
    (wireMask c m).testBit e = true ↔ ∃ l ∈ m, ∃ b ∈ l.2, edgeIdx c.n (c.pos l.1) (c.pos b) = e := by
  rw [wireMask, testBit_wireMask_aux]; simp

theorem mul_add_inj {n a b c d : Nat} (hb : b < n) (hd : d < n) (h : n * a + b = n * c + d) : a = c ∧ b = d := by
  have hn : 0 < n := by omega
  have e1 := Nat.mul_add_div hn a b
  have e2 := Nat.mul_add_div hn c d
  rw [Nat.div_eq_of_lt hb] at e1; rw [Nat.div_eq_of_lt hd] at e2
  have hac : a = c := by rw [h] at e1; omega
  subst hac; omega

/-- Two pairs of neighbouring cells with the same edge number are the same pair. -/
theorem edge_inj {n : Nat} {p q p' q' : Nat × Nat} (h : Adj p q) (h' : Adj p' q')
    (hp : p.1 < n ∧ p.2 < n) (hq : q.1 < n ∧ q.2 < n) (hp' : p'.1 < n ∧ p'.2 < n) (hq' : q'.1 < n ∧ q'.2 < n)
    (he : edgeIdx n p q = edgeIdx n p' q') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨r1, r2⟩ := p'; obtain ⟨s1, s2⟩ := q'
  simp only [Adj, edgeIdx, Prod.mk.injEq] at *
  split at he <;> split at he
  · have := mul_add_inj (n := n) (a := p1) (c := r1) (b := min p2 q2) (d := min r2 s2) (by omega) (by omega)
      (by omega)
    omega
  · omega
  · omega
  · have := mul_add_inj (n := n) (a := min p1 q1) (c := min r1 s1) (b := p2) (d := r2) (by omega) (by omega)
      (by omega)
    omega

section
variable {c : Cert} {m : Manual}

theorem lightOk_of (hc : checkLights c = true) (hN : c.mask < 2 ^ c.N) {x : Nat} (h : c.lightB x = true) :
    lightOk c x = true := by
  have hx : x < c.N := by
    apply Classical.byContradiction; intro hlt
    have : c.mask < 2 ^ x := Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by omega) (by omega))
    simp [Cert.lightB, Nat.testBit_lt_two_pow this] at h
  have := List.all_eq_true.1 hc x (List.mem_range.2 hx)
  simpa [h] using this

theorem lightOk_parts {x : Nat} (h : lightOk c x = true) :
    (c.pos x).1 < c.n ∧ (c.pos x).2 < c.n ∧ c.inv (c.pos x).1 (c.pos x).2 = x ∧ c.dep x ≤ c.d ∧
    ((x = c.mid ∧ c.dep x = 0) ∨
      (c.lightB (c.par x) = true ∧ Adj (c.pos (c.par x)) (c.pos x) ∧ c.dep (c.par x) + 1 = c.dep x)) := by
  simp only [lightOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, adjB_iff] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2.imp id fun ⟨⟨a, b⟩, e⟩ => ⟨a, b, e⟩⟩

theorem cellOk_of (hc : checkCells c = true) {i j : Nat} (hi : i < c.n) (hj : j < c.n) :
    cellOk c (c.n * i + j) = true := by
  have hk : c.n * i + j < c.n * c.n := by
    have := Nat.mul_le_mul_left c.n (show i + 1 ≤ c.n by omega)
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  exact List.all_eq_true.1 hc _ (List.mem_range.2 hk)

theorem cellOk_parts {i j : Nat} (hj : j < c.n) (h : cellOk c (c.n * i + j) = true) :
    c.lightB (c.inv i j) = true ∧ c.pos (c.inv i j) = (i, j) ∧
    (j + 1 < c.n → c.wmask.testBit (2 * (c.n * i + j)) = true) ∧
    (i + 1 < c.n → c.wmask.testBit (2 * (c.n * i + j) + 1) = true) := by
  have hn : 0 < c.n := by omega
  have e1 : (c.n * i + j) / c.n = i := by
    rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hj, Nat.add_zero]
  have e2 : (c.n * i + j) % c.n = j := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [cellOk, e1, e2, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_iff_eq] at h
  refine ⟨h.1.1.1, h.1.1.2, fun hj' => ?_, fun hi' => ?_⟩
  · rcases h.1.2 with h' | h'
    · exact absurd hj' h'
    · exact h'
  · rcases h.2 with h' | h'
    · exact absurd hi' h'
    · exact h'

/-- The parts of a passing check, by name. -/
structure Passed (c : Cert) (m : Manual) : Prop where
  mask : c.mask = lightMask m
  maskN : c.mask < 2 ^ c.N
  wmask : c.wmask = wireMask c m
  wires : checkWires c m = true
  lights : checkLights c = true
  cells : checkCells c = true
  mid : c.lightB c.mid = true
  count : (c.d + 1) * (c.d + 1) ≤ (lightList c).length
  n : 0 < c.n

theorem passed (h : check c m = true) : Passed c m := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem light_iff (hp : Passed c m) {x : Nat} : Light m x ↔ c.lightB x = true := by
  rw [Cert.lightB, hp.mask, testBit_lightMask]

/-- A passing certificate gives a grid. -/
theorem check_grid (h : check c m = true) : IsGrid m c.n c.pos := by
  have hp := passed h
  have ok : ∀ x, Light m x → _ := fun x hx => lightOk_parts (lightOk_of hp.lights hp.maskN ((light_iff hp).1 hx))
  have back : ∀ x, Light m x → c.inv (c.pos x).1 (c.pos x).2 = x := fun x hx => (ok x hx).2.2.1
  have ins : ∀ x, Light m x → (c.pos x).1 < c.n ∧ (c.pos x).2 < c.n := fun x hx => ⟨(ok x hx).1, (ok x hx).2.1⟩
  have wire : ∀ l ∈ m, ∀ b ∈ l.2, Adj (c.pos l.1) (c.pos b) := fun l hl b hb => by
    have := List.all_eq_true.1 hp.wires l hl
    exact adjB_iff.1 (List.all_eq_true.1 this b hb)
  have inj : ∀ x y, Light m x → Light m y → c.pos x = c.pos y → x = y := fun x y hx hy e => by
    rw [← back x hx, ← back y hy, e]
  refine ⟨ins, fun i j hi hj => ?_, inj, fun x y hx hy => ⟨fun hxy => ?_, fun ha => ?_⟩⟩
  · have := cellOk_parts hj (cellOk_of hp.cells hi hj)
    exact ⟨_, (light_iff hp).2 this.1, this.2.1⟩
  · rcases hxy with ⟨l, hl, e, hb⟩ | ⟨l, hl, e, hb⟩
    · exact e ▸ wire l hl y hb
    · have := e ▸ wire l hl x hb
      unfold Adj at this ⊢; omega
  · -- the edge between the two cells is listed: find its wire
    have px := ins x hx; have py := ins y hy
    have hbit : c.wmask.testBit (edgeIdx c.n (c.pos x) (c.pos y)) = true := by
      have cx := cellOk_parts px.2 (cellOk_of hp.cells px.1 px.2)
      have cy := cellOk_parts py.2 (cellOk_of hp.cells py.1 py.2)
      unfold Adj at ha; unfold edgeIdx
      rcases ha with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · rw [if_pos h1, Nat.min_eq_left (by omega)]; exact cx.2.2.1 (by omega)
      · rw [if_pos h1, Nat.min_eq_right (by omega), h1]; exact cy.2.2.1 (by omega)
      · rw [if_neg (by omega), Nat.min_eq_left (by omega)]; exact cx.2.2.2 (by omega)
      · rw [if_neg (by omega), Nat.min_eq_right (by omega), h1]; exact cy.2.2.2 (by omega)
    rw [hp.wmask, testBit_wireMask] at hbit
    obtain ⟨l, hl, b, hb, e⟩ := hbit
    have la : Light m l.1 := ⟨l, hl, Or.inl rfl⟩
    have lb : Light m b := ⟨l, hl, Or.inr hb⟩
    rcases edge_inj (wire l hl b hb) ha (ins _ la) (ins _ lb) px py e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [← inj _ _ la hx e1, ← inj _ _ lb hy e2]; exact Or.inl ⟨l, hl, rfl, hb⟩
    · rw [← inj _ _ la hy e1, ← inj _ _ lb hx e2]; exact Or.inr ⟨l, hl, rfl, hb⟩

/-- Every light is within d wires of mid. -/
theorem check_within (h : check c m = true) : ∀ z, Light m z → ∃ e, e ≤ c.d ∧ Within m c.mid e z := by
  have hg := check_grid h
  have hp := passed h
  have ok : ∀ x, c.lightB x = true → _ := fun x hx => lightOk_parts (lightOk_of hp.lights hp.maskN hx)
  have key : ∀ k x, c.lightB x = true → c.dep x = k → Within m c.mid k x := by
    intro k
    induction k with
    | zero =>
      intro x hx hd
      rcases (ok x hx).2.2.2.2 with ⟨rfl, _⟩ | ⟨_, _, e⟩
      · exact .refl
      · omega
    | succ k ih =>
      intro x hx hd
      rcases (ok x hx).2.2.2.2 with ⟨_, e⟩ | ⟨hpb, ha, e⟩
      · omega
      · exact .step (ih (c.par x) hpb (by omega))
          ((hg.wires _ _ ((light_iff hp).2 hpb) ((light_iff hp).2 hx)).2 ha)
  intro z hz
  have hb := (light_iff hp).1 hz
  exact ⟨c.dep z, (ok z hb).2.2.2.1, key _ z hb rfl⟩

/-- A passing certificate answers the puzzle: mid is in the middle, and it is the only light that is. -/
theorem check_middle (h : check c m = true) : Middle m c.mid ∧ ∀ y, Middle m y → y = c.mid := by
  have hg := check_grid h
  have hw := check_within h
  have hp := passed h
  have hnd : (lightList c).Nodup := List.nodup_range.filter _
  have hll : ∀ y ∈ lightList c, Light m y := fun y hy => (light_iff hp).2 (List.mem_filter.1 hy).2
  have hmid : Light m c.mid := (light_iff hp).2 hp.mid
  obtain ⟨hpos, _, hodd⟩ := middle_of_bound hg hmid hw _ hnd hll hp.count
  exact ⟨⟨c.n, c.pos, hg, hodd, hmid, hpos⟩, fun y hy => middle_unique hmid hw _ hnd hll hp.count hy⟩

end

end Day06
