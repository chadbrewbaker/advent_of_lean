/-
Advent of Code 2026, Day 9, part 2: the specification.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

Every damaged tile must get a shape so that all traces form one closed loop. A repaired board `b`
(`Repair`) keeps the obstructions and the intact traces, puts a trace on every damaged tile, and makes
every connection mutual (so nothing connects to the border or an obstruction). It is one loop (`Loop`)
when the open tiles (those that are not obstructions) can be numbered 0, ..., N - 1 so that each tile
connects to the next one, the last to the first. `Answer2 g n`: some repaired board that is one loop
takes n microseconds to print.

`Derived2` adds one rule to part 1's three. `chain`: if a chain of known connections, shorter than the
whole loop, turns at every tile (each tile's two neighbours around the closed chain differ), the edge
joining its two ends is not connected, since it would close a loop that misses some tiles. Every fact `Derived2` finds holds on every repaired board that is one loop
(`derived2_sound`). That is how Cert2.lean proves the answer unique: the rules decide every edge.
-/
import Day09.Spec

namespace Day09

def Dir.opp : Dir → Dir
  | .up => .down | .down => .up | .left => .right | .right => .left

/-- The neighbouring position in direction d (only meaningful when that side is an edge). -/
def nbr (r c : Nat) : Dir → Nat × Nat
  | .up => (r - 1, c)
  | .down => (r + 1, c)
  | .left => (r, c - 1)
  | .right => (r, c + 1)

/-- A board repaired from g: shapes everywhere, obstructions outside g. -/
structure Repair (g : Grid) (b : Nat → Nat → Char) : Prop where
  outside : ∀ r c, ¬ (r < g.h ∧ c < g.w) → b r c = '#'
  wall : ∀ r c, r < g.h → c < g.w → tile g r c = '#' → b r c = '#'
  keep : ∀ r c, r < g.h → c < g.w → isTrace (tile g r c) = true → b r c = tile g r c
  fill : ∀ r c, r < g.h → c < g.w → tile g r c ≠ '#' → isTrace (b r c) = true
  twoWay : ∀ r c d, conn (b r c) d = true →
    conn (b (nbr r c d).1 (nbr r c d).2) d.opp = true ∧ (side g r c d).isSome

def IsOpen (g : Grid) (r c : Nat) : Prop := r < g.h ∧ c < g.w ∧ tile g r c ≠ '#'

/-- The number of open tiles. -/
def countOpen (g : Grid) : Nat :=
  (List.range g.h).foldl (fun s r => (List.range g.w).foldl (fun s c => s + if tile g r c = '#' then 0 else 1) s) 0

/-- Tile p connects to its neighbour q. -/
def Linked (b : Nat → Nat → Char) (p q : Nat × Nat) : Prop := ∃ d, q = nbr p.1 p.2 d ∧ conn (b p.1 p.2) d = true

/-- The open tiles, numbered 0 to N - 1 around one loop. -/
def Loop (g : Grid) (b : Nat → Nat → Char) : Prop :=
  ∃ pos : Nat → Nat → Nat,
    (∀ r c, IsOpen g r c → pos r c < countOpen g) ∧
    (∀ r c r' c', IsOpen g r c → IsOpen g r' c' → pos r c = pos r' c' → r = r' ∧ c = c') ∧
    (∀ r c, IsOpen g r c → ∃ r' c', IsOpen g r' c' ∧ pos r' c' = (pos r c + 1) % countOpen g ∧
      Linked b (r, c) (r', c'))

def Answer2 (g : Grid) (n : Nat) : Prop :=
  ∃ b, Repair g b ∧ Loop g b ∧ n = total g.h g.w (fun r c => if isTrace (b r c) then some (b r c) else none)

/-- The edge between two adjacent positions. -/
def edgeBetween (p q : Nat × Nat) : Option Edge :=
  if p.2 = q.2 ∧ q.1 = p.1 + 1 then some (true, p.1, p.2)
  else if p.2 = q.2 ∧ p.1 = q.1 + 1 then some (true, q.1, q.2)
  else if p.1 = q.1 ∧ q.2 = p.2 + 1 then some (false, p.1, p.2)
  else if p.1 = q.1 ∧ p.2 = q.2 + 1 then some (false, q.1, q.2)
  else none

/-- A chain's neighbours around the cycle it would close. -/
def prevC (ps : List (Nat × Nat)) (i : Nat) : Nat × Nat := ps.getD (if i = 0 then ps.length - 1 else i - 1) (0, 0)
def nextC (ps : List (Nat × Nat)) (i : Nat) : Nat × Nat := ps.getD ((i + 1) % ps.length) (0, 0)

inductive Derived2 (g : Grid) : Edge → Bool → Prop
  | given (r c : Nat) (d : Dir) (e : Edge) :
      r < g.h → c < g.w → side g r c d = some e → (tile g r c = '#' ∨ isTrace (tile g r c) = true) →
      Derived2 g e (conn (tile g r c) d)
  | two_on (r c : Nat) (d d1 d2 : Dir) (e e1 e2 : Edge) :
      r < g.h → c < g.w → tile g r c ≠ '#' → [d, d1, d2].Nodup →
      side g r c d = some e → side g r c d1 = some e1 → side g r c d2 = some e2 →
      Derived2 g e1 true → Derived2 g e2 true → Derived2 g e false
  | two_open (r c : Nat) (d d2 d3 d4 : Dir) (e : Edge) :
      r < g.h → c < g.w → tile g r c ≠ '#' → [d, d2, d3, d4].Nodup → side g r c d = some e →
      (∀ e3, side g r c d3 = some e3 → Derived2 g e3 false) →
      (∀ e4, side g r c d4 = some e4 → Derived2 g e4 false) → Derived2 g e true
  | chain (ps : List (Nat × Nat)) (e : Edge) :
      ps.length < countOpen g →
      edgeBetween (ps.getLastD (0, 0)) (ps.headD (0, 0)) = some e →
      (∀ pq ∈ ps.zip ps.tail, (edgeBetween pq.1 pq.2).isSome) →
      (∀ pq ∈ ps.zip ps.tail, ∀ e', edgeBetween pq.1 pq.2 = some e' → Derived2 g e' true) →
      (∀ t ∈ (ps.getLastD (0, 0) :: ps.dropLast).zip (ps.tail ++ [ps.headD (0, 0)]), t.1 ≠ t.2) →
      Derived2 g e false

/-- Whether a repaired board connects edge e. -/
def edgeOf (b : Nat → Nat → Char) : Edge → Bool
  | (true, r, c) => conn (b r c) .down
  | (false, r, c) => conn (b r c) .right

/-! ## Every derived fact holds on every repaired loop -/

theorem conn_trace {ch : Char} {d : Dir} (h : conn ch d = true) : isTrace ch = true := by
  unfold conn at h; split at h <;> first | decide | simp at h

theorem trace_cases {ch : Char} (h : isTrace ch = true) :
    ch = '|' ∨ ch = '-' ∨ ch = 'F' ∨ ch = '7' ∨ ch = 'L' ∨ ch = 'J' := by
  simpa [isTrace, traces] using h

/-- A trace connects exactly two sides: a third connected side is one of them. -/
theorem trace_third {ch : Char} (h : isTrace ch = true) (d1 d2 d3 : Dir) (h12 : d1 ≠ d2)
    (h1 : conn ch d1 = true) (h2 : conn ch d2 = true) (h3 : conn ch d3 = true) : d3 = d1 ∨ d3 = d2 := by
  revert h12 h1 h2 h3
  rcases trace_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

theorem trace_two_on {ch : Char} (h : isTrace ch = true) (d d1 d2 : Dir) (hn : [d, d1, d2].Nodup)
    (h1 : conn ch d1 = true) (h2 : conn ch d2 = true) : conn ch d = false := by
  revert hn h1 h2
  rcases trace_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases d <;> cases d1 <;> cases d2 <;> decide

theorem trace_two_open {ch : Char} (h : isTrace ch = true) (d d2 d3 d4 : Dir) (hn : [d, d2, d3, d4].Nodup)
    (h3 : conn ch d3 = false) (h4 : conn ch d4 = false) : conn ch d = true := by
  revert hn h3 h4
  rcases trace_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases d <;> cases d2 <;> cases d3 <;>
    cases d4 <;> decide

theorem side_edgeOf {g : Grid} {b : Nat → Nat → Char} (hb : Repair g b) {r c : Nat} {d : Dir} {e : Edge}
    (h : side g r c d = some e) : edgeOf b e = conn (b r c) d := by
  cases d <;> simp only [side] at h <;> split at h <;> simp at h <;> subst h
  · -- up: the edge below (r - 1, c)
    simp only [edgeOf]
    apply Bool.eq_iff_iff.mpr; constructor
    · intro h1
      have := (hb.twoWay _ _ _ h1).1
      simp only [nbr, Dir.opp] at this
      rwa [show r - 1 + 1 = r by omega] at this
    · intro h1; simpa [nbr, Dir.opp] using (hb.twoWay _ _ _ h1).1
  · rfl
  · simp only [edgeOf]
    apply Bool.eq_iff_iff.mpr; constructor
    · intro h1
      have := (hb.twoWay _ _ _ h1).1
      simp only [nbr, Dir.opp] at this
      rwa [show c - 1 + 1 = c by omega] at this
    · intro h1; simpa [nbr, Dir.opp] using (hb.twoWay _ _ _ h1).1
  · rfl

theorem conn_side {g : Grid} {b : Nat → Nat → Char} (hb : Repair g b) {r c : Nat} {d : Dir}
    (h : side g r c d = none) : conn (b r c) d = false := by
  cases h' : conn (b r c) d
  · rfl
  · have := (hb.twoWay _ _ _ h').2; rw [h] at this; cases this

theorem edgeBetween_symm (p q : Nat × Nat) : edgeBetween p q = edgeBetween q p := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  unfold edgeBetween; simp only
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (simp only [Option.some.injEq, Prod.mk.injEq]; omega)

theorem edgeBetween_self (p : Nat × Nat) : edgeBetween p p = none := by
  unfold edgeBetween
  repeat' split
  all_goals first | rfl | (exfalso; omega)

/-- A connected edge from p to q is a connection of p's shape towards q. -/
theorem edge_dir {g : Grid} {b : Nat → Nat → Char} (hb : Repair g b) {p q : Nat × Nat} {e : Edge}
    (he : edgeBetween p q = some e) (hon : edgeOf b e = true) :
    ∃ d, q = nbr p.1 p.2 d ∧ conn (b p.1 p.2) d = true := by
  obtain ⟨a, b'⟩ := p; obtain ⟨c, d⟩ := q
  unfold edgeBetween at he; simp only at he
  by_cases h1 : b' = d ∧ c = a + 1
  · rw [if_pos h1] at he; cases he
    exact ⟨.down, by simp [nbr]; omega, hon⟩
  rw [if_neg h1] at he
  by_cases h2 : b' = d ∧ a = c + 1
  · rw [if_pos h2] at he; cases he
    have := (hb.twoWay _ _ _ hon).1
    simp only [nbr, Dir.opp] at this
    refine ⟨.up, by simp [nbr]; omega, ?_⟩
    rwa [show c + 1 = a by omega, show d = b' by omega] at this
  rw [if_neg h2] at he
  by_cases h3 : a = c ∧ d = b' + 1
  · rw [if_pos h3] at he; cases he
    exact ⟨.right, by simp [nbr]; omega, hon⟩
  rw [if_neg h3] at he
  by_cases h4 : a = c ∧ b' = d + 1
  · rw [if_pos h4] at he; cases he
    have := (hb.twoWay _ _ _ hon).1
    simp only [nbr, Dir.opp] at this
    refine ⟨.left, by simp [nbr]; omega, ?_⟩
    rwa [show d + 1 = b' by omega, show c = a by omega] at this
  rw [if_neg h4] at he; cases he

theorem nbr_inj {r c : Nat} {d1 d2 : Dir} (h : nbr r c d1 = nbr r c d2) (h1 : nbr r c d1 ≠ (r, c)) : d1 = d2 := by
  cases d1 <;> cases d2 <;> simp_all [nbr] <;> omega

theorem length_le_of_subset : ∀ {l₁ l₂ : List Nat}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hn, hs => by
    have ha : a ∈ l₂ := hs a (List.mem_cons_self ..)
    have hn' := List.nodup_cons.mp hn
    have ht : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (by rintro rfl; exact hn'.1 hx)).mpr (hs x (List.mem_cons_of_mem _ hx))
    have := length_le_of_subset hn'.2 ht
    rw [List.length_erase_of_mem ha] at this
    have : 0 < l₂.length := List.length_pos_of_mem ha
    simp; omega

theorem getD_mem {ps : List (Nat × Nat)} {i : Nat} (h : i < ps.length) : ps.getD i (0, 0) ∈ ps := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

/-- The heart of the chain rule: on a repaired loop, a chain that turns at every tile, with its closing edge
connected, would be a closed set of tiles that the loop never leaves, so it would hold every open tile. -/
theorem chain_closed {g : Grid} {b : Nat → Nat → Char} (hb : Repair g b) (hl : Loop g b)
    {ps : List (Nat × Nat)} {e : Edge}
    (hlen : ps.length < countOpen g)
    (he : edgeBetween (ps.getD (ps.length - 1) (0, 0)) (ps.getD 0 (0, 0)) = some e)
    (hadj : ∀ i, i + 1 < ps.length → (edgeBetween (ps.getD i (0, 0)) (ps.getD (i + 1) (0, 0))).isSome)
    (hon : ∀ i e', i + 1 < ps.length → edgeBetween (ps.getD i (0, 0)) (ps.getD (i + 1) (0, 0)) = some e' →
      edgeOf b e' = true)
    (hturn : ∀ i, i < ps.length → prevC ps i ≠ nextC ps i) : edgeOf b e = false := by
  cases hE : edgeOf b e
  · rfl
  exfalso
  have hpos : 0 < ps.length := by
    cases ps with
    | nil => simp [edgeBetween_self] at he
    | cons _ _ => simp
  -- every tile of the chain is joined, by connected edges, to its two cycle neighbours
  have link_next : ∀ i, i < ps.length → ∃ e', edgeBetween (ps.getD i (0, 0)) (nextC ps i) = some e' ∧
      edgeOf b e' = true := by
    intro i hi
    by_cases h : i + 1 < ps.length
    · have hn : nextC ps i = ps.getD (i + 1) (0, 0) := by simp [nextC, Nat.mod_eq_of_lt h]
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp (hadj i h)
      exact ⟨e', by rw [hn, he'], hon i e' h he'⟩
    · have hi' : i = ps.length - 1 := by omega
      have hn : nextC ps i = ps.getD 0 (0, 0) := by
        simp [nextC, show i + 1 = ps.length by omega, Nat.mod_self]
      exact ⟨e, by rw [hn, hi', he], hE⟩
  have link_prev : ∀ i, i < ps.length → ∃ e', edgeBetween (ps.getD i (0, 0)) (prevC ps i) = some e' ∧
      edgeOf b e' = true := by
    intro i hi
    by_cases h : i = 0
    · subst h
      refine ⟨e, ?_, hE⟩
      simp only [prevC]; rw [edgeBetween_symm]; exact he
    · have hp : prevC ps i = ps.getD (i - 1) (0, 0) := by simp [prevC, h]
      have h' : i - 1 + 1 < ps.length := by omega
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp (hadj (i - 1) h')
      rw [show i - 1 + 1 = i by omega] at he'
      refine ⟨e', ?_, hon (i - 1) e' h' (by rw [show i - 1 + 1 = i by omega]; exact he')⟩
      rw [hp, edgeBetween_symm]; exact he'
  -- so the chain's tiles are closed under the board's connections
  have closed : ∀ p q, p ∈ ps → Linked b p q → q ∈ ps := by
    intro p q hp ⟨dq, hq, hcq⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hgi : ps.getD i (0, 0) = ps[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    obtain ⟨en, hen, hon_n⟩ := link_next i hi
    obtain ⟨ep, hep, hon_p⟩ := link_prev i hi
    rw [hgi] at hen hep
    obtain ⟨dn, hdn, hcn⟩ := edge_dir hb hen hon_n
    obtain ⟨dp, hdp, hcp⟩ := edge_dir hb hep hon_p
    have hne : dn ≠ dp := by
      intro h; subst h; exact hturn i hi (by rw [hdn, hdp])
    rcases trace_third (conn_trace hcq) dn dp dq hne hcn hcp hcq with rfl | rfl
    · rw [hq, ← hdn]; simp only [nextC]; exact getD_mem (Nat.mod_lt _ hpos)
    · rw [hq, ← hdp]; simp only [prevC]; split <;> exact getD_mem (by omega)
  -- the chain's tiles are open
  have opn : ∀ p ∈ ps, IsOpen g p.1 p.2 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨en, hen, hon_n⟩ := link_next i hi
    have hgi : ps.getD i (0, 0) = ps[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hgi] at hen
    obtain ⟨dn, -, hcn⟩ := edge_dir hb hen hon_n
    have htr := conn_trace hcn
    have hin : ps[i].1 < g.h ∧ ps[i].2 < g.w := by
      apply Classical.byContradiction; intro h
      rw [hb.outside _ _ h] at htr; simp [isTrace, traces] at htr
    refine ⟨hin.1, hin.2, fun hw => ?_⟩
    rw [hb.wall _ _ hin.1 hin.2 hw] at htr; simp [isTrace, traces] at htr
  -- walking the loop from the chain's first tile never leaves the chain
  obtain ⟨pos, hrange, _, hsucc⟩ := hl
  generalize hN : countOpen g = N at hrange hsucc hlen
  have hp0 : ps.getD 0 (0, 0) ∈ ps := getD_mem hpos
  have walk : ∀ m, ∃ q ∈ ps, pos q.1 q.2 = (pos (ps.getD 0 (0, 0)).1 (ps.getD 0 (0, 0)).2 + m) % N := by
    intro m
    induction m with
    | zero =>
      refine ⟨_, hp0, ?_⟩
      have := hrange _ _ (opn _ hp0)
      rw [Nat.add_zero, Nat.mod_eq_of_lt this]
    | succ m ih =>
      obtain ⟨q, hq, hpq⟩ := ih
      obtain ⟨r', c', ho, hp', hlk⟩ := hsucc _ _ (opn q hq)
      refine ⟨(r', c'), closed q (r', c') hq hlk, ?_⟩
      simp only at hp' ⊢
      rw [hp', hpq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have cover : ∀ i ∈ List.range N, i ∈ ps.map (fun q => pos q.1 q.2) := by
    intro i hi
    have hi := List.mem_range.mp hi
    have hp0N := hrange _ _ (opn _ hp0)
    obtain ⟨q, hq, hpq⟩ := walk (i + N - pos (ps.getD 0 (0, 0)).1 (ps.getD 0 (0, 0)).2)
    rw [show pos (ps.getD 0 (0, 0)).1 (ps.getD 0 (0, 0)).2 + (i + N - pos (ps.getD 0 (0, 0)).1 (ps.getD 0 (0, 0)).2)
      = i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi] at hpq
    exact List.mem_map.mpr ⟨q, hq, hpq⟩
  have := length_le_of_subset List.nodup_range cover
  simp at this
  omega

theorem getLastD_eq (ps : List (Nat × Nat)) : ps.getLastD (0, 0) = ps.getD (ps.length - 1) (0, 0) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

theorem headD_eq (ps : List (Nat × Nat)) : ps.headD (0, 0) = ps.getD 0 (0, 0) := by
  cases ps <;> rfl

theorem getD_eq_getElem' {ps : List (Nat × Nat)} {i : Nat} (h : i < ps.length) : ps.getD i (0, 0) = ps[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem of_zip_tail {ps : List (Nat × Nat)} {P : Nat × Nat → Nat × Nat → Prop}
    (h : ∀ pq ∈ ps.zip ps.tail, P pq.1 pq.2) (i : Nat) (hi : i + 1 < ps.length) :
    P (ps.getD i (0, 0)) (ps.getD (i + 1) (0, 0)) := by
  have hl : i < (ps.zip ps.tail).length := by simp; omega
  have := h _ (List.getElem_mem hl)
  rw [List.getElem_zip, List.getElem_tail] at this
  rwa [getD_eq_getElem' (by omega), getD_eq_getElem' hi]

theorem of_zip_turn {ps : List (Nat × Nat)}
    (h : ∀ t ∈ (ps.getLastD (0, 0) :: ps.dropLast).zip (ps.tail ++ [ps.headD (0, 0)]), t.1 ≠ t.2)
    (i : Nat) (hi : i < ps.length) : prevC ps i ≠ nextC ps i := by
  have hl : i < ((ps.getLastD (0, 0) :: ps.dropLast).zip (ps.tail ++ [ps.headD (0, 0)])).length := by
    simp; omega
  have := h _ (List.getElem_mem hl)
  rw [List.getElem_zip] at this
  have hp : (ps.getLastD (0, 0) :: ps.dropLast)[i]'(by simp; omega) = prevC ps i := by
    cases i with
    | zero => simp only [List.getElem_cons_zero, prevC]; exact getLastD_eq ps
    | succ i =>
      simp only [List.getElem_cons_succ, List.getElem_dropLast, prevC, Nat.add_one_ne_zero, if_false,
        Nat.add_sub_cancel]
      rw [getD_eq_getElem' (by omega)]
  have hn : (ps.tail ++ [ps.headD (0, 0)])[i]'(by simp; omega) = nextC ps i := by
    by_cases h' : i + 1 < ps.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_tail]
      simp only [nextC, Nat.mod_eq_of_lt h']; rw [getD_eq_getElem' h']
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [nextC, show i + 1 = ps.length by omega, Nat.mod_self, headD_eq]
      simp
  rwa [hp, hn] at this

/-- **Every derived fact holds on every repaired board that is one loop.** -/
theorem derived2_sound {g : Grid} {b : Nat → Nat → Char} (hb : Repair g b) (hl : Loop g b) {e : Edge}
    {v : Bool} (h : Derived2 g e v) : edgeOf b e = v := by
  induction h with
  | given r c d e hr hc hs ht =>
    rw [side_edgeOf hb hs]
    rcases ht with ht | ht
    · rw [hb.wall r c hr hc ht, ht]
    · rw [hb.keep r c hr hc ht]
  | two_on r c d d1 d2 e e1 e2 hr hc hnw hnd hs hs1 hs2 _ _ ih1 ih2 =>
    rw [side_edgeOf hb hs]
    rw [side_edgeOf hb hs1] at ih1; rw [side_edgeOf hb hs2] at ih2
    exact trace_two_on (hb.fill r c hr hc hnw) d d1 d2 hnd ih1 ih2
  | two_open r c d d2 d3 d4 e hr hc hnw hnd hs _ _ ih3 ih4 =>
    rw [side_edgeOf hb hs]
    have off : ∀ x, (∀ ex, side g r c x = some ex → edgeOf b ex = false) → conn (b r c) x = false := by
      intro x hx
      cases h' : side g r c x with
      | none => exact conn_side hb h'
      | some ex => rw [← side_edgeOf hb h']; exact hx ex h'
    exact trace_two_open (hb.fill r c hr hc hnw) d d2 d3 d4 hnd (off d3 ih3) (off d4 ih4)
  | chain ps e hlen he hadj _ hturn ih =>
    rw [getLastD_eq, headD_eq] at he
    exact chain_closed hb hl hlen he (of_zip_tail (P := fun p q => (edgeBetween p q).isSome = true) hadj)
      (fun i e' hi => of_zip_tail (P := fun p q =>
      edgeBetween p q = some e' → edgeOf b e' = true) (fun pq hpq => ih pq hpq e') i hi)
      (of_zip_turn hturn)

end Day09
