/-
Advent of Code 2026, Day 9, part 1: a checkable certificate for the deduction.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

A certificate lists every deduced edge fact and the round in which it was found. Row r of `tiles` is one number whose base-8 digit c codes the tile at
(r, c) (`decode`); `tilesOk` checks it against the board in one pass. Row r of `kh` (horizontal
edges) or `kv` (vertical) is one number whose base-4 digit c is the fact about edge (r, c): 2 connected,
1 not, 0 unknown (so digits past the end of a row are unknown). `rh`, `rv` give the rounds as base-1024
digits. (One number per row: the kernel's big-number arithmetic reads a digit far faster than it can walk
a list.) Two Boolean checks make it exactly the deduction:

* `closed`: applying any rule at any tile to the certificate's facts gives a fact already in it. So
  everything `Derived` is in the certificate (`closed_sound`), and no edge is deduced both ways.
* `ranked`: each fact follows by one rule at one of its two tiles from facts of earlier rounds. So
  everything in the certificate is `Derived` (`ranked_sound`).

`answer_of_cert` then reads the answer off the certificate. The C program finds the same facts by
running the rules to a fixed point.
-/
import Day09.Spec

namespace Day09

structure Cert where
  tiles : List Nat
  kh : List Nat
  kv : List Nat
  rh : List Nat
  rv : List Nat

/-- The certificate's fact about edge e. -/
def Cert.fact (k : Cert) (e : Edge) : Option Bool :=
  match (if e.1 then k.kv else k.kh).getD e.2.1 0 / 4 ^ e.2.2 % 4 with
  | 2 => some true
  | 1 => some false
  | _ => none

/-- The round in which the fact about e was found. -/
def Cert.rank (k : Cert) (e : Edge) : Nat := (if e.1 then k.rv else k.rh).getD e.2.1 0 / 1024 ^ e.2.2 % 1024

/-- Tile codes: 0 `#`, 1 `.`, 2 to 7 the shapes. -/
def decode : Nat → Char
  | 1 => '.' | 2 => '|' | 3 => '-' | 4 => 'F' | 5 => '7' | 6 => 'L' | 7 => 'J' | _ => '#'

/-- The certificate's tile at (r, c). -/
def tileK (k : Cert) (r c : Nat) : Char := decode (k.tiles.getD r 0 / 8 ^ c % 8)

def rowMatches : List Char → Nat → Bool
  | [], n => n == 0
  | ch :: row, n => decode (n % 8) == ch && rowMatches row (n / 8)

def matchRows : List (List Char) → List Nat → Bool
  | [], [] => true
  | row :: g, n :: ns => rowMatches row n && matchRows g ns
  | _, _ => false

def tilesOk (g : Grid) (k : Cert) : Bool := matchRows g k.tiles

theorem rowMatches_getD : ∀ (row : List Char) (n : Nat), rowMatches row n = true →
    ∀ c, row.getD c '#' = decode (n / 8 ^ c % 8)
  | [], n, h, c => by
    simp only [rowMatches, beq_iff_eq] at h; subst h; simp [decode]
  | ch :: row, n, h, c => by
    simp only [rowMatches, Bool.and_eq_true, beq_iff_eq] at h
    cases c with
    | zero => simp [h.1]
    | succ c =>
      rw [List.getD_cons_succ, rowMatches_getD row (n / 8) h.2 c, Nat.div_div_eq_div_mul, Nat.pow_succ,
        Nat.mul_comm (8 ^ c) 8]

theorem matchRows_getD : ∀ (g : List (List Char)) (ns : List Nat), matchRows g ns = true →
    ∀ r c, (g.getD r []).getD c '#' = decode (ns.getD r 0 / 8 ^ c % 8)
  | [], [], _, r, c => by simp [decode]
  | row :: g, n :: ns, h, r, c => by
    simp only [matchRows, Bool.and_eq_true] at h
    cases r with
    | zero => simpa using rowMatches_getD row n h.1 c
    | succ r => simpa using matchRows_getD g ns h.2 r c
  | [], _ :: _, h, _, _ => by simp [matchRows] at h
  | _ :: _, [], h, _, _ => by simp [matchRows] at h

theorem tile_eq {g : Grid} {k : Cert} (h : tilesOk g k = true) (r c : Nat) : tile g r c = tileK k r c :=
  matchRows_getD g k.tiles h r c

theorem nodup4_cover : ∀ a b c d x : Dir, [a, b, c, d].Nodup → x = a ∨ x = b ∨ x = c ∨ x = d := by
  intro a b c d x; cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> decide

theorem nodup_rest : ∀ a b : Dir, a ≠ b → ∃ c d : Dir, [a, b, c, d].Nodup := by
  intro a b h
  cases a <;> cases b <;> first
    | exact absurd rfl h
    | exact ⟨.up, .down, by decide⟩ | exact ⟨.up, .left, by decide⟩ | exact ⟨.up, .right, by decide⟩
    | exact ⟨.down, .left, by decide⟩ | exact ⟨.down, .right, by decide⟩ | exact ⟨.left, .right, by decide⟩

theorem side_lt {g : Grid} {r c : Nat} {d : Dir} {e : Edge} (hr : r < g.h) (hc : c < g.w)
    (h : side g r c d = some e) : e.2.1 < g.h ∧ e.2.2 < g.w := by
  cases d <;> simp only [side] at h <;> split at h <;> simp at h <;> subst h <;> simp <;> omega

/-! ## Splitting checks and sums into chunks -/

/-- p holds at lo, lo + 1, ..., lo + n - 1. -/
def allIn (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => p lo && allIn p (lo + 1) n

theorem allIn_iff (p : Nat → Bool) : ∀ (n lo : Nat), allIn p lo n = true ↔ ∀ i, lo ≤ i → i < lo + n → p i = true
  | 0, lo => by simp [allIn]; intro i h1 h2; omega
  | n + 1, lo => by
    rw [allIn, Bool.and_eq_true, allIn_iff p n (lo + 1)]
    constructor
    · rintro ⟨h0, h⟩ i h1 h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact h0
      · exact h i h1 (by omega)
    · intro h; exact ⟨h lo (Nat.le_refl _) (by omega), fun i h1 h2 => h i (by omega) (by omega)⟩

theorem allIn_split {p : Nat → Bool} {lo a b : Nat} (ha : allIn p lo a = true) (hb : allIn p (lo + a) b = true) :
    allIn p lo (a + b) = true := by
  rw [allIn_iff] at *
  intro i h1 h2
  by_cases h : i < lo + a
  · exact ha i h1 h
  · exact hb i (by omega) (by omega)

/-- G 0 + G 1 + ... + G (n - 1). -/
def sumBelow (G : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow G n + G n

/-- G lo + ... + G (lo + n - 1). -/
def sumFrom (G : Nat → Nat) (lo n : Nat) : Nat := sumBelow (fun i => G (lo + i)) n

theorem sumBelow_add (G : Nat → Nat) (a : Nat) : ∀ b, sumBelow G (a + b) = sumBelow G a + sumFrom G a b
  | 0 => by simp [sumFrom, sumBelow]
  | b + 1 => by
    rw [← Nat.add_assoc, sumBelow, sumBelow_add G a b, sumFrom, sumFrom, sumBelow, Nat.add_assoc]

theorem sumFrom_zero (G : Nat → Nat) (n : Nat) : sumFrom G 0 n = sumBelow G n := by
  simp [sumFrom]

theorem sumFrom_chain {G : Nat → Nat} {lo a b x y : Nat} (hx : sumFrom G lo a = x) (hy : sumFrom G (lo + a) b = y) :
    sumFrom G lo (a + b) = x + y := by
  rw [← hx, ← hy]
  unfold sumFrom
  rw [sumBelow_add]
  unfold sumFrom
  simp only [Nat.add_assoc]

theorem foldl_add_range (G : Nat → Nat) : ∀ (n s : Nat),
    (List.range n).foldl (fun t i => t + G i) s = s + sumBelow G n
  | 0, s => by simp [sumBelow]
  | n + 1, s => by
    rw [List.range_succ, List.foldl_append, foldl_add_range G n s]
    simp [sumBelow, Nat.add_assoc]

/-- The print time counted at (r, c). -/
def cellCost (f : Nat → Nat → Option Char) (r c : Nat) : Nat :=
  match f r c with
  | some ch => cost ch * (1 + r + 1000 * c)
  | none => 0

def rowCost (w : Nat) (f : Nat → Nat → Option Char) (r : Nat) : Nat := sumBelow (cellCost f r) w

theorem total_eq (h w : Nat) (f : Nat → Nat → Option Char) : total h w f = sumBelow (rowCost w f) h := by
  unfold total
  refine (foldl_congr _ (fun s r => s + rowCost w f r) (List.range h) 0 fun t r _ => ?_).trans ?_
  · exact foldl_add_range (cellCost f r) w t
  · rw [foldl_add_range (rowCost w f) h 0, Nat.zero_add]

/-! ## Counting sides -/

/-- How many of the four sides f holds for, and how many besides d. -/
def cnt (f : Dir → Bool) : Nat := (f .up).toNat + (f .down).toNat + (f .left).toNat + (f .right).toNat

def others (f : Dir → Bool) (d : Dir) : Nat := cnt f - (f d).toNat

def sel (a b c e : Bool) : Dir → Bool
  | .up => a | .down => b | .left => c | .right => e

theorem sel_eq (f : Dir → Bool) : f = sel (f .up) (f .down) (f .left) (f .right) := by
  funext x; cases x <;> rfl

theorem two_of_pair' : ∀ (a b c e : Bool) (d d1 d2 : Dir), [d, d1, d2].Nodup → sel a b c e d1 = true →
    sel a b c e d2 = true → 2 ≤ others (sel a b c e) d := by
  intro a b c e d d1 d2
  cases a <;> cases b <;> cases c <;> cases e <;> cases d <;> cases d1 <;> cases d2 <;> decide

theorem pair_of_two' : ∀ (a b c e : Bool) (d : Dir), 2 ≤ others (sel a b c e) d →
    ∃ d1 ∈ Dir.all, ∃ d2 ∈ Dir.all, [d, d1, d2].Nodup ∧ sel a b c e d1 = true ∧ sel a b c e d2 = true := by
  intro a b c e d
  cases a <;> cases b <;> cases c <;> cases e <;> cases d <;> decide

theorem two_of_rest' : ∀ (a b c e : Bool) (d d2 d3 d4 : Dir), [d, d2, d3, d4].Nodup →
    sel a b c e d3 = true → sel a b c e d4 = true → 2 ≤ others (sel a b c e) d := by
  intro a b c e d d2 d3 d4
  cases a <;> cases b <;> cases c <;> cases e <;> cases d <;> cases d2 <;> cases d3 <;> cases d4 <;> decide

theorem rest_of_two' : ∀ (a b c e : Bool) (d : Dir), 2 ≤ others (sel a b c e) d →
    ∃ d2 ∈ Dir.all, d2 ≠ d ∧ ∀ x ∈ Dir.all, x = d ∨ x = d2 ∨ sel a b c e x = true := by
  intro a b c e d
  cases a <;> cases b <;> cases c <;> cases e <;> cases d <;> decide

theorem two_of_pair {f : Dir → Bool} {d d1 d2 : Dir} (h : [d, d1, d2].Nodup) (h1 : f d1 = true)
    (h2 : f d2 = true) : 2 ≤ others f d := by
  rw [sel_eq f] at h1 h2 ⊢; exact two_of_pair' _ _ _ _ d d1 d2 h h1 h2

theorem pair_of_two {f : Dir → Bool} {d : Dir} (h : 2 ≤ others f d) :
    ∃ d1 d2, [d, d1, d2].Nodup ∧ f d1 = true ∧ f d2 = true := by
  rw [sel_eq f] at h ⊢
  obtain ⟨d1, -, d2, -, h'⟩ := pair_of_two' _ _ _ _ d h
  exact ⟨d1, d2, h'⟩

theorem two_of_rest {f : Dir → Bool} {d d2 d3 d4 : Dir} (h : [d, d2, d3, d4].Nodup) (h3 : f d3 = true)
    (h4 : f d4 = true) : 2 ≤ others f d := by
  rw [sel_eq f] at h3 h4 ⊢; exact two_of_rest' _ _ _ _ d d2 d3 d4 h h3 h4

theorem rest_of_two {f : Dir → Bool} {d : Dir} (h : 2 ≤ others f d) :
    ∃ d2, d2 ≠ d ∧ ∀ x, x ≠ d → x ≠ d2 → f x = true := by
  rw [sel_eq f] at h
  obtain ⟨d2, -, hne, hall⟩ := rest_of_two' _ _ _ _ d h
  refine ⟨d2, hne, fun x h1 h2 => ?_⟩
  rcases hall x (Dir.mem_all x) with h' | h' | h'
  · exact absurd h' h1
  · exact absurd h' h2
  · rw [sel_eq f]; exact h'

/-! ## Closed: everything derived is in the certificate -/

def onK (g : Grid) (k : Cert) (r c : Nat) (d : Dir) : Bool :=
  match side g r c d with
  | none => false
  | some e => k.fact e == some true

def offK (g : Grid) (k : Cert) (r c : Nat) (d : Dir) : Bool :=
  match side g r c d with
  | none => true
  | some e => k.fact e == some false

/-- At tile (r, c): the given edges agree with the tile, and each rule's conclusion is already listed. -/
def cellClosed (g : Grid) (k : Cert) (r c : Nat) : Bool :=
  (!(tileK k r c == '#' || isTrace (tileK k r c)) || Dir.all.all fun d =>
    match side g r c d with
    | none => true
    | some e => k.fact e == some (conn (tileK k r c) d)) &&
  (tileK k r c == '#' || Dir.all.all fun d =>
    match side g r c d with
    | none => true
    | some e =>
      (!decide (2 ≤ others (onK g k r c) d) || k.fact e == some false) &&
      (!decide (2 ≤ others (offK g k r c) d) || k.fact e == some true))

def rowClosed (g : Grid) (k : Cert) (r : Nat) : Bool := allIn (cellClosed g k r) 0 g.w

def closed (g : Grid) (k : Cert) : Bool := allIn (rowClosed g k) 0 g.h

theorem cell_of_closed {g : Grid} {k : Cert} (h : closed g k = true) {r c : Nat} (hr : r < g.h)
    (hc : c < g.w) : cellClosed g k r c = true := by
  have hrow := (allIn_iff _ _ _).mp h r (Nat.zero_le _) (by omega)
  exact (allIn_iff _ _ _).mp hrow c (Nat.zero_le _) (by omega)

theorem closed_sound {g : Grid} {k : Cert} (htk : tilesOk g k = true) (hk : closed g k = true) {e : Edge}
    {b : Bool} (h : Derived g e b) : k.fact e = some b := by
  induction h with
  | given r c d e hr hc hs ht =>
    rw [tile_eq htk] at ht ⊢
    have h := cell_of_closed hk hr hc
    simp only [cellClosed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    have ht' : (tileK k r c == '#' || isTrace (tileK k r c)) = true := by
      rcases ht with ht | ht <;> simp [ht]
    rcases h.1 with h1 | h1
    · rw [ht'] at h1; cases h1
    · have := h1 d (Dir.mem_all d); rw [hs] at this; simpa using this
  | two_on r c d d1 d2 e e1 e2 hr hc hnw hnd hs hs1 hs2 _ _ ih1 ih2 =>
    rw [tile_eq htk] at hnw
    have h := cell_of_closed hk hr hc
    simp only [cellClosed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    rcases h.2 with h2 | h2
    · simp at h2; exact absurd h2 hnw
    · have := h2 d (Dir.mem_all d)
      rw [hs] at this
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
      rcases this.1 with h3 | h3
      · exact absurd (two_of_pair hnd (by simp [onK, hs1, ih1]) (by simp [onK, hs2, ih2])) h3
      · simpa using h3
  | two_open r c d d2 d3 d4 e hr hc hnw hnd hs _ _ ih3 ih4 =>
    rw [tile_eq htk] at hnw
    have h := cell_of_closed hk hr hc
    simp only [cellClosed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    rcases h.2 with h2 | h2
    · simp at h2; exact absurd h2 hnw
    · have := h2 d (Dir.mem_all d)
      rw [hs] at this
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
      have hoff : ∀ x, (∀ ex, side g r c x = some ex → k.fact ex = some false) → offK g k r c x = true := by
        intro x hx; unfold offK; cases h' : side g r c x with
        | none => rfl
        | some ex => simp [hx ex h']
      rcases this.2 with h3 | h3
      · exact absurd (two_of_rest hnd (hoff d3 ih3) (hoff d4 ih4)) h3
      · simpa using h3

theorem consistent_of_closed {g : Grid} {k : Cert} (htk : tilesOk g k = true) (hk : closed g k = true) :
    Consistent g := by
  rintro e ⟨h1, h2⟩
  have := (closed_sound htk hk h1).symm.trans (closed_sound htk hk h2)
  cases this

/-! ## Ranked: everything in the certificate is derived -/

def onR (g : Grid) (k : Cert) (r c : Nat) (n : Nat) (d : Dir) : Bool :=
  match side g r c d with
  | none => false
  | some e => k.fact e == some true && decide (k.rank e < n)

def offR (g : Grid) (k : Cert) (r c : Nat) (n : Nat) (d : Dir) : Bool :=
  match side g r c d with
  | none => true
  | some e => k.fact e == some false && decide (k.rank e < n)

/-- Fact (e, b) follows at tile (r, c), whose side d is e, by one rule from facts of earlier rounds. -/
def justAt (g : Grid) (k : Cert) (r c : Nat) (d : Dir) (e : Edge) (b : Bool) : Bool :=
  side g r c d == some e && decide (r < g.h) && decide (c < g.w) &&
  (((tileK k r c == '#' || isTrace (tileK k r c)) && conn (tileK k r c) d == b) ||
   (tileK k r c != '#' && !b && decide (2 ≤ others (onR g k r c (k.rank e)) d)) ||
   (tileK k r c != '#' && b && decide (2 ≤ others (offR g k r c (k.rank e)) d)))

def edgeOk (g : Grid) (k : Cert) (e : Edge) : Bool :=
  match k.fact e with
  | none => true
  | some b =>
    if e.1 then justAt g k e.2.1 e.2.2 .down e b || justAt g k (e.2.1 + 1) e.2.2 .up e b
    else justAt g k e.2.1 e.2.2 .right e b || justAt g k e.2.1 (e.2.2 + 1) .left e b

def rowRanked (g : Grid) (k : Cert) (r : Nat) : Bool :=
  allIn (fun c => edgeOk g k (true, r, c) && edgeOk g k (false, r, c)) 0 g.w

def ranked (g : Grid) (k : Cert) : Bool := allIn (rowRanked g k) 0 g.h

theorem edgeOk_of_ranked {g : Grid} {k : Cert} (h : ranked g k = true) {e : Edge} (hr : e.2.1 < g.h)
    (hc : e.2.2 < g.w) : edgeOk g k e = true := by
  obtain ⟨v, r, c⟩ := e
  have hrow := (allIn_iff _ _ _).mp h r (Nat.zero_le _) (by simpa using hr)
  have := (allIn_iff _ _ _).mp hrow c (Nat.zero_le _) (by simpa using hc)
  simp only [Bool.and_eq_true] at this
  cases v
  · exact this.2
  · exact this.1

theorem derived_of_justAt {g : Grid} {k : Cert} (htk : tilesOk g k = true) {r c : Nat} {d : Dir} {e : Edge}
    {b : Bool} (ih : ∀ e', k.rank e' < k.rank e → e'.2.1 < g.h → e'.2.2 < g.w → ∀ b', k.fact e' = some b' →
      Derived g e' b')
    (h : justAt g k r c d e b = true) : Derived g e b := by
  rw [justAt, ← tile_eq htk r c] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hr⟩, hc⟩, h⟩ := h
  have premise : ∀ x e' (b' : Bool), side g r c x = some e' → k.fact e' = some b' → k.rank e' < k.rank e →
      Derived g e' b' := fun x e' b' hx hf hlt =>
    ih e' hlt (side_lt hr hc hx).1 (side_lt hr hc hx).2 b' hf
  rcases h with (⟨ht, hb⟩ | ⟨⟨hnw, hb⟩, hcnt⟩) | ⟨⟨hnw, hb⟩, hcnt⟩
  · rw [← hb]
    refine Derived.given r c d e hr hc hs ?_
    simpa [Bool.or_eq_true, beq_iff_eq] using ht
  · simp only [Bool.not_eq_true'] at hb; subst hb
    obtain ⟨d1, d2, hnd, h1, h2⟩ := pair_of_two hcnt
    unfold onR at h1 h2
    cases hs1 : side g r c d1 with
    | none => rw [hs1] at h1; cases h1
    | some e1 =>
    cases hs2 : side g r c d2 with
    | none => rw [hs2] at h2; cases h2
    | some e2 =>
    rw [hs1] at h1; rw [hs2] at h2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
    exact Derived.two_on r c d d1 d2 e e1 e2 hr hc (by simpa using hnw) hnd hs hs1 hs2
      (premise d1 e1 true hs1 h1.1 h1.2) (premise d2 e2 true hs2 h2.1 h2.2)
  · subst hb
    obtain ⟨d2, hne, hall⟩ := rest_of_two hcnt
    obtain ⟨d3, d4, hnd⟩ := nodup_rest d d2 (fun h' => hne h'.symm)
    have off : ∀ x, x ≠ d → x ≠ d2 → ∀ e', side g r c x = some e' → Derived g e' false := by
      intro x hx1 hx2 e' hx
      have h' := hall x hx1 hx2
      unfold offR at h'; rw [hx] at h'
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
      exact premise x e' false hx h'.1 h'.2
    have n3 : d3 ≠ d ∧ d3 ≠ d2 := by
      simp [List.nodup_cons] at hnd; exact ⟨fun h => hnd.1.2.1 h.symm, fun h => hnd.2.1.1 h.symm⟩
    have n4 : d4 ≠ d ∧ d4 ≠ d2 := by
      simp [List.nodup_cons] at hnd; exact ⟨fun h => hnd.1.2.2 h.symm, fun h => hnd.2.1.2 h.symm⟩
    exact Derived.two_open r c d d2 d3 d4 e hr hc (by simpa using hnw) hnd hs
      (off d3 n3.1 n3.2) (off d4 n4.1 n4.2)

theorem ranked_sound {g : Grid} {k : Cert} (htk : tilesOk g k = true) (hk : ranked g k = true) :
    ∀ n e, k.rank e = n → e.2.1 < g.h → e.2.2 < g.w → ∀ b, k.fact e = some b → Derived g e b := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro e hn hr hc b hf
  have ih : ∀ e', k.rank e' < k.rank e → e'.2.1 < g.h → e'.2.2 < g.w → ∀ b', k.fact e' = some b' →
      Derived g e' b' := fun e' hlt => ihn _ (hn ▸ hlt) e' rfl
  have h := edgeOk_of_ranked hk hr hc
  unfold edgeOk at h
  rw [hf] at h
  obtain ⟨v, r, c⟩ := e
  cases v <;> simp only [Bool.or_eq_true, ite_true, Bool.false_eq_true, ite_false] at h <;>
    rcases h with h | h <;> exact derived_of_justAt htk ih h

/-! ## The answer -/

/-- The certificate's shape at (r, c). -/
def deducedK (g : Grid) (k : Cert) (r c : Nat) (ch : Char) : Bool :=
  isTrace ch && Dir.all.all fun d =>
    match side g r c d with
    | none => !conn ch d
    | some e => k.fact e == some (conn ch d)

def shapeK (g : Grid) (k : Cert) (r c : Nat) : Option Char :=
  if isTrace (tileK k r c) then some (tileK k r c)
  else if tileK k r c == '.' then traces.find? (deducedK g k r c) else none

theorem deduced_iff {g : Grid} {k : Cert} (htk : tilesOk g k = true) (hcl : closed g k = true)
    (hrk : ranked g k = true) {r c : Nat}
    (hr : r < g.h) (hc : c < g.w) (ch : Char) : deducedK g k r c ch = true ↔ Deduced g r c ch := by
  have fact_iff : ∀ d e b, side g r c d = some e → (k.fact e = some b ↔ Derived g e b) := by
    intro d e b hs
    exact ⟨ranked_sound htk hrk _ e rfl (side_lt hr hc hs).1 (side_lt hr hc hs).2 b, closed_sound htk hcl⟩
  simp only [deducedK, Bool.and_eq_true, List.all_eq_true, Deduced]
  apply and_congr Iff.rfl
  constructor
  · intro h d
    have hd := h d (Dir.mem_all d)
    refine ⟨fun hs => ?_, fun e hs => ?_⟩
    · rw [hs] at hd; simpa using hd
    · rw [hs] at hd; exact (fact_iff d e _ hs).mp (by simpa using hd)
  · intro h d _
    cases hs : side g r c d with
    | none => simpa using (h d).1 hs
    | some e => simpa using (fact_iff d e _ hs).mpr ((h d).2 e hs)

theorem shapeK_iff {g : Grid} {k : Cert} (htk : tilesOk g k = true) (hcl : closed g k = true)
    (hrk : ranked g k = true) {r c : Nat} (hr : r < g.h) (hc : c < g.w) (ch : Char) :
    shapeK g k r c = some ch ↔ Shape g r c ch := by
  have hcons := consistent_of_closed htk hcl
  unfold shapeK Shape
  rw [← tile_eq htk r c]
  by_cases ht : isTrace (tile g r c) = true
  · rw [if_pos ht]
    constructor
    · intro h; exact Or.inl ⟨ht, (Option.some.inj h).symm⟩
    · rintro (⟨-, rfl⟩ | ⟨hd, -⟩)
      · rfl
      · rw [hd] at ht; simp [isTrace, traces] at ht
  · rw [if_neg ht]
    by_cases hd : tile g r c = '.'
    · rw [if_pos (by simp [hd])]
      constructor
      · intro h
        have h1 := List.find?_some h
        exact Or.inr ⟨hd, (deduced_iff htk hcl hrk hr hc ch).mp h1⟩
      · rintro (⟨h', -⟩ | ⟨-, hded⟩)
        · exact absurd h' ht
        · have hmem : ch ∈ traces := by simpa [isTrace] using hded.1
          have hex : (traces.find? (deducedK g k r c)).isSome := by
            rw [List.find?_isSome]
            exact ⟨ch, hmem, (deduced_iff htk hcl hrk hr hc ch).mpr hded⟩
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hex
          rw [hx]
          have hxd := (deduced_iff htk hcl hrk hr hc x).mp (List.find?_some hx)
          rw [shape_unique hcons (Or.inr ⟨hd, hxd⟩) (Or.inr ⟨hd, hded⟩)]
    · rw [if_neg (by simpa using hd)]
      constructor
      · intro h; cases h
      · rintro (⟨h', -⟩ | ⟨h', -⟩)
        · exact absurd h' ht
        · exact absurd h' hd

/-- A certificate that passes both checks gives the answer. -/
theorem answer_of_cert {g : Grid} {k : Cert} {n : Nat} (htk : tilesOk g k = true) (hcl : closed g k = true)
    (hrk : ranked g k = true) (hn : sumBelow (rowCost g.w (shapeK g k)) g.h = n) : Answer g n :=
  ⟨shapeK g k, fun _ _ ch hr hc => shapeK_iff htk hcl hrk hr hc ch, by rw [total_eq]; exact hn.symm⟩

end Day09
