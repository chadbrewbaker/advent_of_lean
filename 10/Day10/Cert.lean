/-
Advent of Code 2026, Day 10, part 1: a checkable certificate for the fewest instructions.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

A certificate gives every tile a number L (a distance label) and a number C (a component label). If

* (lip)   next-door free tiles have labels at most one apart and the same component label;
* (shelt) every shelter has label 0;
* (desc)  a free tile in a robot's component (C ≠ 0) with label 0 is a shelter, and one with label k > 0
          has a free neighbour with label k - 1;
* (apart) the robots start on tiles with different, nonzero component labels;

then the fewest instructions is the sum of the robots' starting labels (`minMoves_of_labels`):

* no fewer: one instruction moves one robot one step, which lowers the sum of labels by at most one (lip),
  and at the goal every robot is on a shelter, label 0 (shelt);
* that many: move any robot with a positive label to a neighbour one lower (desc). That tile holds no
  other robot, since another robot has a different component label (apart), and component labels never
  change along a move (lip). At sum 0 every robot is on a shelter (desc).

This holds for any number of robots per region, as long as no two share a component. (In the puzzle input,
and in the examples, every robot is alone in its own maze with one shelter.)

The labels are stored one number per row: L as base-4096 digits, C as base-64 digits, the tiles as base-4
digits (`tilesOk` matches them with the grid). `regionOk` checks every tile in one pass;
`minMoves_of_cert` turns a passing certificate into the minimum.
-/
import Day10.Spec

namespace Day10

/-! ## The argument, for any labels -/

def phi (L : Pos → Nat) (c : Config) : Nat := (c.map L).sum

theorem sum_set (f : Pos → Nat) : ∀ (l : Config) (i : Nat) (h : i < l.length) (x : Pos),
    ((l.set i x).map f).sum + f l[i] = (l.map f).sum + f x
  | [], _, h, _ => by simp at h
  | a :: l, 0, _, x => by simp; omega
  | a :: l, i + 1, h, x => by
    have := sum_set f l i (by simpa using h) x
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    omega

theorem pos_of_sum_pos (f : Pos → Nat) : ∀ (l : Config), 0 < (l.map f).sum → ∃ i, ∃ h : i < l.length, 0 < f l[i]
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : 0 < f a
    · exact ⟨0, by simp, by simpa using ha⟩
    · simp only [List.map_cons, List.sum_cons] at h
      obtain ⟨i, hi, hp⟩ := pos_of_sum_pos f l (by omega)
      exact ⟨i + 1, by simpa using hi, by simpa using hp⟩

theorem zero_of_sum_zero (f : Pos → Nat) : ∀ (l : Config), (l.map f).sum = 0 → ∀ p ∈ l, f p = 0
  | [], _, p, hp => by simp at hp
  | a :: l, h, p, hp => by
    simp only [List.map_cons, List.sum_cons] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · exact zero_of_sum_zero f l (by omega) p hp

theorem nodup_inj : ∀ (l : List Nat) (i j : Nat) (hi : i < l.length) (hj : j < l.length),
    l.Nodup → l[i] = l[j] → i = j
  | [], _, _, hi, _, _, _ => by simp at hi
  | a :: l, i, j, hi, hj, hn, he => by
    rw [List.nodup_cons] at hn
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
        exact absurd (he ▸ List.getElem_mem (by simpa using hj)) hn.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
        exact absurd (he ▸ List.getElem_mem (by simpa using hi)) hn.1
      | succ j =>
        simp only [List.getElem_cons_succ] at he
        rw [nodup_inj l i j (by simpa using hi) (by simpa using hj) hn.2 he]

/-- The hypotheses on the labels (see the module docstring). -/
structure Labels (g : Grid) (L C : Pos → Nat) : Prop where
  lip : ∀ p q, Adj p q → Free g p → Free g q → L p ≤ L q + 1
  comp : ∀ p q, Adj p q → Free g p → Free g q → C p = C q
  shelt : ∀ p, tile g p = 'S' → L p = 0
  done : ∀ p, Free g p → C p ≠ 0 → L p = 0 → tile g p = 'S'
  desc : ∀ p, Free g p → C p ≠ 0 → 0 < L p → ∃ q, Adj p q ∧ Free g q ∧ L q + 1 = L p
  apart : ((start g).map C).Nodup
  live : ∀ p ∈ start g, C p ≠ 0

theorem start_tile (g : Grid) : ∀ p ∈ start g, tile g p = '@' := by
  intro p hp
  simp only [start, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq] at hp
  obtain ⟨r, _, c, ⟨_, hc⟩, rfl⟩ := hp
  exact hc

theorem free_of_tile {g : Grid} {p : Pos} {ch : Char} (h : tile g p = ch) (hc : ch ≠ '#') : Free g p := by
  unfold Free; rw [h]; exact hc

section
variable {g : Grid} {L C : Pos → Nat}

theorem phi_step (H : Labels g L C) {c c' : Config} (hs : Step g c c') (hf : ∀ p ∈ c, Free g p) :
    phi L c ≤ phi L c' + 1 ∧ ∀ p ∈ c', Free g p := by
  obtain ⟨i, hi, q, ha, hq, _, rfl⟩ := hs
  have e := sum_set L c i hi q
  have l := H.lip c[i] q ha (hf _ (List.getElem_mem hi)) hq
  refine ⟨by unfold phi; omega, fun p hp => ?_⟩
  rcases List.mem_or_eq_of_mem_set hp with h | rfl
  · exact hf p h
  · exact hq

theorem phi_steps (H : Labels g L C) {n : Nat} {c c' : Config} (hs : Steps g n c c') :
    (∀ p ∈ c, Free g p) → phi L c ≤ phi L c' + n := by
  induction hs with
  | refl => intro; omega
  | step h _ ih =>
    intro hf
    have ⟨a, b⟩ := phi_step H h hf
    have := ih b
    omega

theorem phi_goal (H : Labels g L C) {c : Config} (hg : Goal g c) : phi L c = 0 := by
  unfold phi
  have : ∀ p ∈ c, L p = 0 := fun p hp => H.shelt p (hg p hp)
  induction c with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [this a (by simp), ih (fun p hp => hg p (by simp [hp])) (fun p hp => this p (by simp [hp]))]

/-- The descent invariant: robots on free tiles in distinct, nonzero components. -/
def Inv (g : Grid) (C : Pos → Nat) (c : Config) : Prop :=
  (∀ p ∈ c, Free g p) ∧ (c.map C).Nodup ∧ ∀ p ∈ c, C p ≠ 0

theorem descend (H : Labels g L C) : ∀ (n : Nat) (c : Config), Inv g C c → phi L c = n →
    ∃ c', Steps g n c c' ∧ phi L c' = 0 ∧ Inv g C c'
  | 0, c, hi, hn => ⟨c, .refl c, hn, hi⟩
  | n + 1, c, ⟨hf, hd, hz⟩, hn => by
    obtain ⟨i, hi, hp⟩ := pos_of_sum_pos L c (by unfold phi at hn; omega)
    have hfi := hf _ (List.getElem_mem hi)
    have hzi := hz _ (List.getElem_mem hi)
    obtain ⟨q, ha, hq, hl⟩ := H.desc c[i] hfi hzi hp
    have hcq : C c[i] = C q := H.comp c[i] q ha hfi hq
    have hnot : q ∉ c := by
      intro hm
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
      have hij : i = j := nodup_inj (c.map C) i j (by simpa using hi) (by simpa using hj) hd
        (by simp [hcq])
      subst hij
      omega
    have hmap : (c.set i q).map C = c.map C := by
      rw [List.map_set, ← hcq]
      have : (c.map C)[i]'(by simpa using hi) = C c[i] := List.getElem_map C
      rw [← this, List.set_getElem_self]
    have hinv : Inv g C (c.set i q) := by
      refine ⟨fun p hp => ?_, hmap ▸ hd, fun p hp => ?_⟩
      · rcases List.mem_or_eq_of_mem_set hp with h | rfl
        · exact hf p h
        · exact hq
      · rcases List.mem_or_eq_of_mem_set hp with h | rfl
        · exact hz p h
        · rw [← hcq]; exact hzi
    have e := sum_set L c i hi q
    obtain ⟨c', hs, h0, hi'⟩ := descend H n (c.set i q) hinv (by unfold phi at *; omega)
    exact ⟨c', .step ⟨i, hi, q, ha, hq, hnot, rfl⟩ hs, h0, hi'⟩

theorem goal_of_phi (H : Labels g L C) {c : Config} (hi : Inv g C c) (h0 : phi L c = 0) : Goal g c :=
  fun p hp => H.done p (hi.1 p hp) (hi.2.2 p hp) (zero_of_sum_zero L c h0 p hp)

/-- Labels satisfying the hypotheses give the fewest instructions: the sum of the robots' labels. -/
theorem minMoves_of_labels (H : Labels g L C) : MinMoves g (phi L (start g)) := by
  have hf : ∀ p ∈ start g, Free g p := fun p hp => free_of_tile (start_tile g p hp) (by decide)
  refine ⟨?_, fun m c hs hg => ?_⟩
  · obtain ⟨c', hs, h0, hi⟩ := descend H _ (start g) ⟨hf, H.apart, H.live⟩ rfl
    exact ⟨c', hs, goal_of_phi H hi h0⟩
  · have := phi_steps H hs hf
    rw [phi_goal H hg] at this
    omega

end

/-! ## The certificate, as numbers, and its check -/

structure Cert where
  tiles : List Nat
  lab : List Nat
  comp : List Nat

/-- Tile codes: 0 `#`, 1 `.`, 2 `@`, 3 `S`. -/
def decode : Nat → Char
  | 1 => '.' | 2 => '@' | 3 => 'S' | _ => '#'

def Cert.tile (k : Cert) (p : Pos) : Char := decode (k.tiles.getD p.1 0 / 4 ^ p.2 % 4)
def Cert.L (k : Cert) (p : Pos) : Nat := k.lab.getD p.1 0 / 4096 ^ p.2 % 4096
def Cert.C (k : Cert) (p : Pos) : Nat := k.comp.getD p.1 0 / 64 ^ p.2 % 64

def rowMatches : List Char → Nat → Bool
  | [], n => n == 0
  | ch :: row, n => decode (n % 4) == ch && rowMatches row (n / 4)

def matchRows : List (List Char) → List Nat → Bool
  | [], [] => true
  | row :: g, n :: ns => rowMatches row n && matchRows g ns
  | _, _ => false

theorem rowMatches_getD : ∀ (row : List Char) (n : Nat), rowMatches row n = true →
    ∀ c, row.getD c '#' = decode (n / 4 ^ c % 4)
  | [], n, h, c => by
    simp only [rowMatches, beq_iff_eq] at h; subst h; simp [decode]
  | ch :: row, n, h, c => by
    simp only [rowMatches, Bool.and_eq_true, beq_iff_eq] at h
    cases c with
    | zero => simp [h.1]
    | succ c =>
      rw [List.getD_cons_succ, rowMatches_getD row (n / 4) h.2 c, Nat.div_div_eq_div_mul, Nat.pow_succ,
        Nat.mul_comm (4 ^ c) 4]

theorem matchRows_getD : ∀ (g : List (List Char)) (ns : List Nat), matchRows g ns = true →
    ∀ r c, (g.getD r []).getD c '#' = decode (ns.getD r 0 / 4 ^ c % 4)
  | [], [], _, r, c => by simp [decode]
  | row :: g, n :: ns, h, r, c => by
    simp only [matchRows, Bool.and_eq_true] at h
    cases r with
    | zero => simpa using rowMatches_getD row n h.1 c
    | succ r => simpa using matchRows_getD g ns h.2 r c
  | [], _ :: _, h, _, _ => by simp [matchRows] at h
  | _ :: _, [], h, _, _ => by simp [matchRows] at h

theorem matchRows_tile (g : Grid) (k : Cert) (h : matchRows g k.tiles = true) (p : Pos) :
    tile g p = k.tile p :=
  matchRows_getD g k.tiles h p.1 p.2

def okShelter (k : Cert) (p : Pos) : Bool := k.tile p != 'S' || k.L p == 0
def okDone (k : Cert) (p : Pos) : Bool := k.C p == 0 || k.L p != 0 || k.tile p == 'S'
def okEdge (k : Cert) (p q : Pos) : Bool :=
  k.tile q == '#' || (decide (k.L p ≤ k.L q + 1) && decide (k.L q ≤ k.L p + 1) && k.C p == k.C q)
def okStep (k : Cert) (p q : Pos) : Bool := k.tile q != '#' && k.L q + 1 == k.L p
def okDesc (k : Cert) (r c : Nat) : Bool :=
  k.C (r, c) == 0 || k.L (r, c) == 0 || okStep k (r, c) (r, c + 1) || okStep k (r, c) (r + 1, c) ||
    (c != 0 && okStep k (r, c) (r, c - 1)) || (r != 0 && okStep k (r, c) (r - 1, c))

/-- The checks at tile (r, c): its own, and those of the edges to its right and below. -/
def cellOk (k : Cert) (r c : Nat) : Bool :=
  k.tile (r, c) == '#' ||
    (okShelter k (r, c) && okDone k (r, c) && okEdge k (r, c) (r, c + 1) && okEdge k (r, c) (r + 1, c) &&
      okDesc k r c)

theorem cell_parts {k : Cert} {r c : Nat} (h : cellOk k r c = true) (hf : k.tile (r, c) ≠ '#') :
    okShelter k (r, c) = true ∧ okDone k (r, c) = true ∧ okEdge k (r, c) (r, c + 1) = true ∧
      okEdge k (r, c) (r + 1, c) = true ∧ okDesc k r c = true := by
  simp only [cellOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact absurd h hf
  · exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem okEdge_sound {k : Cert} {p q : Pos} (h : okEdge k p q = true) (hq : k.tile q ≠ '#') :
    k.L p ≤ k.L q + 1 ∧ k.L q ≤ k.L p + 1 ∧ k.C p = k.C q := by
  simp only [okEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hq
  · exact ⟨h.1.1, h.1.2, h.2⟩

theorem okStep_sound {k : Cert} {p q : Pos} (h : okStep k p q = true) : k.tile q ≠ '#' ∧ k.L q + 1 = k.L p := by
  simp only [okStep, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact h

/-- f a, f (a + 1), ..., f (a + n - 1) all hold. -/
def allIn (f : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => f a && allIn f (a + 1) n

theorem allIn_get {f : Nat → Bool} : ∀ {a n : Nat}, allIn f a n = true → ∀ i, a ≤ i → i < a + n → f i = true
  | _, 0, _, i, h1, h2 => by omega
  | a, n + 1, h, i, h1, h2 => by
    simp only [allIn, Bool.and_eq_true] at h
    by_cases e : i = a
    · subst e; exact h.1
    · exact allIn_get h.2 i (by omega) (by omega)

theorem allIn_split {f : Nat → Bool} {a b c : Nat} (h₁ : allIn f c a = true) (h₂ : allIn f (c + a) b = true) :
    allIn f c (a + b) = true := by
  induction a generalizing c with
  | zero => simpa using h₂
  | succ a ih =>
    simp only [allIn, Bool.and_eq_true] at h₁ ⊢
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [allIn, Bool.and_eq_true]
    exact ⟨h₁.1, ih h₁.2 (by rw [show c + 1 + a = c + (a + 1) by omega]; exact h₂)⟩

def rowOk (g : Grid) (k : Cert) (r : Nat) : Bool := allIn (cellOk k r) 0 (g.getD r []).length

def regionOk (g : Grid) (k : Cert) : Bool :=
  matchRows g k.tiles && allIn (rowOk g k) 0 g.length &&
    decide ((start g).map k.C).Nodup && (start g).all (fun p => k.C p != 0)

theorem in_range {g : Grid} {p : Pos} (h : Free g p) : p.1 < g.length ∧ p.2 < (g.getD p.1 []).length := by
  unfold Free tile at h
  constructor
  · refine Nat.lt_of_not_le (fun hc => h ?_)
    simp [List.getD, List.getElem?_eq_none hc]
  · generalize g.getD p.1 [] = row at h ⊢
    refine Nat.lt_of_not_le (fun hc => h ?_)
    simp [List.getD, List.getElem?_eq_none hc]

theorem cell_of_ok {g : Grid} {k : Cert} (h : allIn (rowOk g k) 0 g.length = true) {p : Pos} (hp : Free g p) :
    cellOk k p.1 p.2 = true := by
  have ⟨h1, h2⟩ := in_range hp
  exact allIn_get (allIn_get h p.1 (Nat.zero_le _) (by omega)) p.2 (Nat.zero_le _) (by omega)

theorem labels_of_cert {g : Grid} {k : Cert} (h : regionOk g k = true) : Labels g k.L k.C := by
  simp only [regionOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨ht, hr⟩, hn⟩, hz⟩ := h
  have T := matchRows_tile g k ht
  have F : ∀ p, Free g p ↔ k.tile p ≠ '#' := fun p => by unfold Free; rw [T]
  have P : ∀ p, Free g p → _ := fun p (hp : Free g p) => cell_parts (cell_of_ok hr hp) ((F p).mp hp)
  have edge : ∀ p q, Free g p → Free g q → (q = (p.1, p.2 + 1) ∨ q = (p.1 + 1, p.2)) →
      k.L p ≤ k.L q + 1 ∧ k.L q ≤ k.L p + 1 ∧ k.C p = k.C q := by
    intro p q hp hq hpq
    have hc := P p hp
    rcases hpq with rfl | rfl
    · exact okEdge_sound hc.2.2.1 ((F _).mp hq)
    · exact okEdge_sound hc.2.2.2.1 ((F _).mp hq)
  have both : ∀ p q, Adj p q → Free g p → Free g q →
      k.L p ≤ k.L q + 1 ∧ k.L q ≤ k.L p + 1 ∧ k.C p = k.C q := by
    intro p q ha hp hq
    obtain ⟨r, c⟩ := p
    obtain ⟨r', c'⟩ := q
    unfold Adj at ha
    simp only at ha
    rcases ha with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
    · subst h; exact edge _ _ hp hq (Or.inl rfl)
    · subst h; have := edge _ _ hq hp (Or.inl rfl); exact ⟨this.2.1, this.1, this.2.2.symm⟩
    · subst h; exact edge _ _ hp hq (Or.inr rfl)
    · subst h; have := edge _ _ hq hp (Or.inr rfl); exact ⟨this.2.1, this.1, this.2.2.symm⟩
  refine ⟨fun p q ha hp hq => (both p q ha hp hq).1, fun p q ha hp hq => (both p q ha hp hq).2.2,
    fun p hs => ?_, fun p hp hz hl => ?_, fun p hp hz hl => ?_, hn, hz⟩
  · have hp : Free g p := free_of_tile hs (by decide)
    have hc := (P p hp).1
    rw [T] at hs
    simp only [okShelter, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    rcases hc with h' | h'
    · exact absurd hs h'
    · exact h'
  · have hc := (P p hp).2.1
    rw [T]
    simp only [okDone, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    rcases hc with (h' | h') | h'
    · exact absurd h' hz
    · exact absurd hl h'
    · exact h'
  · have hc := (P p hp).2.2.2.2
    obtain ⟨r, c⟩ := p
    simp only [okDesc, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    rcases hc with ((((h' | h') | h') | h') | h') | h'
    · exact absurd h' hz
    · omega
    · have := okStep_sound h'; exact ⟨_, by unfold Adj; omega, (F _).mpr this.1, this.2⟩
    · have := okStep_sound h'; exact ⟨_, by unfold Adj; omega, (F _).mpr this.1, this.2⟩
    · have := okStep_sound h'.2; exact ⟨_, by unfold Adj; omega, (F _).mpr this.1, this.2⟩
    · have := okStep_sound h'.2; exact ⟨_, by unfold Adj; omega, (F _).mpr this.1, this.2⟩

/-- A passing certificate gives the region's fewest instructions. -/
theorem minMoves_of_cert {g : Grid} {k : Cert} (h : regionOk g k = true) :
    MinMoves g (((start g).map k.L).sum) :=
  minMoves_of_labels (labels_of_cert h)

end Day10
