/-
Advent of Code 2026, Day 9, part 2: a checkable certificate for the repaired board.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

Part 2's certificate is part 1's (`Cert`: tile codes, edge facts and rounds), now with every edge known,
plus the loop: each open tile's place on it (`posRows`, base-32768 digits) and the tiles in loop order
(`order`, digit i = r * w + c of the tile at place i). The checks:

* `ranked2`: each fact follows by one rule from facts of earlier rounds. For the chain rule the checker
  walks the chain itself (`walk`) and checks it (`chainOk`), so the certificate carries no chains.
  Everything listed is `Derived2` (`ranked2_sound`).
* `complete`: every edge is listed. With `derived2_sound`, every repaired loop has exactly the listed
  connections, so it is the certificate's board `boardK` (`unique_board`).
* `shaped` and `looped`: `boardK` is a repaired board (`boardK_repair`) and one loop (`boardK_loop`).

`answer2_of_cert` puts these together: `Answer2 g n` for the certificate's total n, and for no other.
-/
import Day09.Cert
import Day09.Spec2

namespace Day09

structure Cert2 where
  k : Cert
  n : Nat
  posRows : List Nat
  order : Nat

def Cert2.pos (q : Cert2) (r c : Nat) : Nat := q.posRows.getD r 0 / 32768 ^ c % 32768
def Cert2.at (q : Cert2) (i : Nat) : Nat := q.order / 32768 ^ i % 32768

/-! ## Ranked, with the chain rule -/

/-- The next tile along known connections of rounds before rk, not going back to prev. -/
def stepNext (g : Grid) (k : Cert) (rk : Nat) (prev cur : Nat × Nat) : Option (Nat × Nat) :=
  Dir.all.findSome? fun d =>
    match side g cur.1 cur.2 d with
    | none => none
    | some e' =>
      if k.fact e' == some true && decide (k.rank e' < rk) && nbr cur.1 cur.2 d != prev then
        some (nbr cur.1 cur.2 d) else none

/-- The chain from cur, coming from prev, for at most fuel steps. -/
def walk (g : Grid) (k : Cert) (rk : Nat) (prev cur : Nat × Nat) : Nat → List (Nat × Nat)
  | 0 => [cur]
  | fuel + 1 => cur :: match stepNext g k rk prev cur with
    | none => []
    | some nx => walk g k rk cur nx fuel

/-- The chain rule's conditions for chain ps and edge e, its links from rounds before rk. -/
def chainOk (g : Grid) (k : Cert) (rk n : Nat) (ps : List (Nat × Nat)) (e : Edge) : Bool :=
  decide (ps.length < n) && edgeBetween (ps.getLastD (0, 0)) (ps.headD (0, 0)) == some e &&
  (ps.zip ps.tail).all (fun pq => match edgeBetween pq.1 pq.2 with
    | none => false
    | some e' => k.fact e' == some true && decide (k.rank e' < rk) && decide (e'.2.1 < g.h) &&
        decide (e'.2.2 < g.w)) &&
  ((ps.getLastD (0, 0) :: ps.dropLast).zip (ps.tail ++ [ps.headD (0, 0)])).all (fun t => t.1 != t.2)

/-- The chain through edge e's first tile, away from its second. -/
def chainAt (g : Grid) (k : Cert) (n : Nat) (e : Edge) : Bool :=
  chainOk g k (k.rank e) n
    (walk g k (k.rank e) (if e.1 then (e.2.1 + 1, e.2.2) else (e.2.1, e.2.2 + 1)) (e.2.1, e.2.2) n) e

def edgeOk2 (g : Grid) (k : Cert) (n : Nat) (e : Edge) : Bool :=
  match k.fact e with
  | none => true
  | some b =>
    (if e.1 then justAt g k e.2.1 e.2.2 .down e b || justAt g k (e.2.1 + 1) e.2.2 .up e b
     else justAt g k e.2.1 e.2.2 .right e b || justAt g k e.2.1 (e.2.2 + 1) .left e b) ||
    (!b && chainAt g k n e)

def rowRanked2 (g : Grid) (k : Cert) (n r : Nat) : Bool :=
  allIn (fun c => edgeOk2 g k n (true, r, c) && edgeOk2 g k n (false, r, c)) 0 g.w

def ranked2 (g : Grid) (k : Cert) (n : Nat) : Bool := allIn (rowRanked2 g k n) 0 g.h

theorem derived2_of_justAt {g : Grid} {k : Cert} (htk : tilesOk g k = true) {r c : Nat} {d : Dir} {e : Edge}
    {b : Bool} (ih : ∀ e', k.rank e' < k.rank e → e'.2.1 < g.h → e'.2.2 < g.w → ∀ b', k.fact e' = some b' →
      Derived2 g e' b')
    (h : justAt g k r c d e b = true) : Derived2 g e b := by
  rw [justAt, ← tile_eq htk r c] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs, hr⟩, hc⟩, h⟩ := h
  have premise : ∀ x e' (b' : Bool), side g r c x = some e' → k.fact e' = some b' → k.rank e' < k.rank e →
      Derived2 g e' b' := fun x e' b' hx hf hlt =>
    ih e' hlt (side_lt hr hc hx).1 (side_lt hr hc hx).2 b' hf
  rcases h with (⟨ht, hb⟩ | ⟨⟨hnw, hb⟩, hcnt⟩) | ⟨⟨hnw, hb⟩, hcnt⟩
  · rw [← hb]
    refine Derived2.given r c d e hr hc hs ?_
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
    exact Derived2.two_on r c d d1 d2 e e1 e2 hr hc (by simpa using hnw) hnd hs hs1 hs2
      (premise d1 e1 true hs1 h1.1 h1.2) (premise d2 e2 true hs2 h2.1 h2.2)
  · subst hb
    obtain ⟨d2, hne, hall⟩ := rest_of_two hcnt
    obtain ⟨d3, d4, hnd⟩ := nodup_rest d d2 (fun h' => hne h'.symm)
    have off : ∀ x, x ≠ d → x ≠ d2 → ∀ e', side g r c x = some e' → Derived2 g e' false := by
      intro x hx1 hx2 e' hx
      have h' := hall x hx1 hx2
      unfold offR at h'; rw [hx] at h'
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
      exact premise x e' false hx h'.1 h'.2
    have n3 : d3 ≠ d ∧ d3 ≠ d2 := by
      simp [List.nodup_cons] at hnd; exact ⟨fun h => hnd.1.2.1 h.symm, fun h => hnd.2.1.1 h.symm⟩
    have n4 : d4 ≠ d ∧ d4 ≠ d2 := by
      simp [List.nodup_cons] at hnd; exact ⟨fun h => hnd.1.2.2 h.symm, fun h => hnd.2.1.2 h.symm⟩
    exact Derived2.two_open r c d d2 d3 d4 e hr hc (by simpa using hnw) hnd hs
      (off d3 n3.1 n3.2) (off d4 n4.1 n4.2)

theorem derived2_of_chainOk {g : Grid} {k : Cert} {n : Nat} (hn : countOpen g = n) {ps : List (Nat × Nat)}
    {e : Edge}
    (ih : ∀ e', k.rank e' < k.rank e → e'.2.1 < g.h → e'.2.2 < g.w → ∀ b', k.fact e' = some b' →
      Derived2 g e' b')
    (h : chainOk g k (k.rank e) n ps e = true) : Derived2 g e false := by
  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨⟨hlen, he⟩, hlinks⟩, hturn⟩ := h
  have link : ∀ pq ∈ ps.zip ps.tail, ∃ e', edgeBetween pq.1 pq.2 = some e' ∧ k.fact e' = some true ∧
      k.rank e' < k.rank e ∧ e'.2.1 < g.h ∧ e'.2.2 < g.w := by
    intro pq hpq
    have := hlinks pq hpq
    cases h' : edgeBetween pq.1 pq.2 with
    | none => rw [h'] at this; cases this
    | some e' =>
      rw [h'] at this
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      exact ⟨e', rfl, this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  refine Derived2.chain ps e (by omega) he (fun pq hpq => ?_) (fun pq hpq e' he' => ?_) hturn
  · obtain ⟨e', h1, -⟩ := link pq hpq; rw [h1]; rfl
  · obtain ⟨e'', h1, hf, hr, hh, hw⟩ := link pq hpq
    have : e'' = e' := Option.some.inj (h1.symm.trans he')
    subst this
    exact ih _ hr hh hw true hf

theorem ranked2_sound {g : Grid} {k : Cert} {n : Nat} (htk : tilesOk g k = true) (hn : countOpen g = n)
    (hk : ranked2 g k n = true) :
    ∀ m e, k.rank e = m → e.2.1 < g.h → e.2.2 < g.w → ∀ b, k.fact e = some b → Derived2 g e b := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ihm =>
  intro e hm hr hc b hf
  have ih : ∀ e', k.rank e' < k.rank e → e'.2.1 < g.h → e'.2.2 < g.w → ∀ b', k.fact e' = some b' →
      Derived2 g e' b' := fun e' hlt => ihm _ (hm ▸ hlt) e' rfl
  have hrow := (allIn_iff _ _ _).mp hk e.2.1 (Nat.zero_le _) (by omega)
  have hcell := (allIn_iff _ _ _).mp hrow e.2.2 (Nat.zero_le _) (by omega)
  simp only [Bool.and_eq_true] at hcell
  have h : edgeOk2 g k n e = true := by
    obtain ⟨v, r, c⟩ := e; cases v
    · exact hcell.2
    · exact hcell.1
  unfold edgeOk2 at h
  rw [hf] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨hb, hch⟩
  · obtain ⟨v, r, c⟩ := e
    cases v <;> simp only [Bool.or_eq_true, ite_true, Bool.false_eq_true, ite_false] at h <;>
      rcases h with h | h <;> exact derived2_of_justAt htk ih h
  · subst hb
    exact derived2_of_chainOk hn ih hch

/-! ## Complete: every repaired loop is the certificate's board -/

def complete (g : Grid) (k : Cert) : Bool :=
  allIn (fun r => allIn (fun c => Dir.all.all fun d =>
    match side g r c d with
    | none => true
    | some e => (k.fact e).isSome) 0 g.w) 0 g.h

/-- The certificate's board: obstructions, and elsewhere the shape its facts give. -/
def boardK (g : Grid) (k : Cert) (r c : Nat) : Char :=
  if r < g.h ∧ c < g.w then
    (if tileK k r c == '#' then '#' else (traces.find? (deducedK g k r c)).getD '#')
  else '#'

theorem deducedK_unique {g : Grid} {k : Cert} {r c : Nat} {a b : Char} (ha : deducedK g k r c a = true)
    (hb : deducedK g k r c b = true) : a = b := by
  simp only [deducedK, Bool.and_eq_true, List.all_eq_true] at ha hb
  apply Classical.byContradiction
  intro hne
  have hta : a ∈ traces := by simpa [isTrace] using ha.1
  have htb : b ∈ traces := by simpa [isTrace] using hb.1
  obtain ⟨d, -, hd⟩ := traces_differ a hta b htb hne
  have h1 := ha.2 d (Dir.mem_all d)
  have h2 := hb.2 d (Dir.mem_all d)
  cases hs : side g r c d with
  | none =>
    rw [hs] at h1 h2; simp only [Bool.not_eq_true'] at h1 h2; exact hd (by rw [h1, h2])
  | some e =>
    rw [hs] at h1 h2; simp only [beq_iff_eq] at h1 h2
    exact hd (Option.some.inj (h1.symm.trans h2))

theorem find_deduced {g : Grid} {k : Cert} {r c : Nat} {ch : Char} (h : deducedK g k r c ch = true) :
    traces.find? (deducedK g k r c) = some ch := by
  have hmem : ch ∈ traces := by
    simp only [deducedK, Bool.and_eq_true] at h; simpa [isTrace] using h.1
  have hex : (traces.find? (deducedK g k r c)).isSome := by
    rw [List.find?_isSome]; exact ⟨ch, hmem, h⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hex
  rw [hx, deducedK_unique (List.find?_some hx) h]

theorem unique_board {g : Grid} {k : Cert} {n : Nat} (htk : tilesOk g k = true) (hn : countOpen g = n)
    (hrk : ranked2 g k n = true) (hco : complete g k = true) {b : Nat → Nat → Char} (hb : Repair g b)
    (hl : Loop g b) (r c : Nat) : b r c = boardK g k r c := by
  unfold boardK
  by_cases hin : r < g.h ∧ c < g.w
  · rw [if_pos hin]
    by_cases hw : tileK k r c = '#'
    · rw [if_pos (by simp [hw])]; exact hb.wall r c hin.1 hin.2 (by rw [tile_eq htk]; exact hw)
    · rw [if_neg (by simpa using hw)]
      have hnw : tile g r c ≠ '#' := by rw [tile_eq htk]; exact hw
      have hd : deducedK g k r c (b r c) = true := by
        simp only [deducedK, Bool.and_eq_true, List.all_eq_true]
        refine ⟨hb.fill r c hin.1 hin.2 hnw, fun d _ => ?_⟩
        cases hs : side g r c d with
        | none => simp [conn_side hb hs]
        | some e =>
          have hrow := (allIn_iff _ _ _).mp hco r (Nat.zero_le _) (by omega)
          have hcell := (allIn_iff _ _ _).mp hrow c (Nat.zero_le _) (by omega)
          simp only [List.all_eq_true] at hcell
          have := hcell d (Dir.mem_all d); rw [hs] at this
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
          have hlt := side_lt hin.1 hin.2 hs
          have hder := ranked2_sound htk hn hrk _ e rfl hlt.1 hlt.2 v hv
          have := derived2_sound hb hl hder
          rw [side_edgeOf hb hs] at this
          simp [hv, this]
      rw [find_deduced hd]; rfl
  · rw [if_neg hin]; exact hb.outside r c hin

/-! ## Shaped and looped: the certificate's board is a repaired loop -/

/-- Obstructions have no connections; elsewhere the facts give a shape, the tile's own if it is intact. -/
def cellOk2 (g : Grid) (k : Cert) (r c : Nat) : Bool :=
  if tileK k r c == '#' then
    Dir.all.all fun d => match side g r c d with
      | none => true
      | some e => k.fact e == some false
  else (traces.find? (deducedK g k r c)).isSome && (!isTrace (tileK k r c) || deducedK g k r c (tileK k r c))

def shaped (g : Grid) (k : Cert) : Bool := allIn (fun r => allIn (cellOk2 g k r) 0 g.w) 0 g.h

theorem side_nbr {g : Grid} {r c : Nat} {d : Dir} {e : Edge} (hr : r < g.h) (hc : c < g.w)
    (h : side g r c d = some e) :
    (nbr r c d).1 < g.h ∧ (nbr r c d).2 < g.w ∧ side g (nbr r c d).1 (nbr r c d).2 d.opp = some e := by
  cases d <;> simp only [side] at h <;> split at h <;> simp at h <;> subst h <;>
    simp only [nbr, Dir.opp, side] <;> refine ⟨by omega, by omega, ?_⟩ <;> split <;>
    first | (simp only [Option.some.injEq, Prod.mk.injEq]; omega) | (exfalso; omega) | simp_all

theorem boardK_repair {g : Grid} {k : Cert} (htk : tilesOk g k = true) (hsh : shaped g k = true) :
    Repair g (boardK g k) := by
  have cell : ∀ r c, r < g.h → c < g.w → cellOk2 g k r c = true := fun r c hr hc =>
    (allIn_iff _ _ _).mp ((allIn_iff _ _ _).mp hsh r (Nat.zero_le _) (by omega)) c (Nat.zero_le _) (by omega)
  -- on an open tile, the board's shape is deduced from the facts
  have open_shape : ∀ r c, r < g.h → c < g.w → tileK k r c ≠ '#' →
      ∃ ch, boardK g k r c = ch ∧ deducedK g k r c ch = true := by
    intro r c hr hc hw
    have h := cell r c hr hc
    rw [cellOk2, if_neg (by simpa using hw)] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h.1
    refine ⟨x, ?_, List.find?_some hx⟩
    simp [boardK, hr, hc, hw, hx]
  refine ⟨fun r c h => by simp [boardK, h], fun r c hr hc hw => ?_, fun r c hr hc ht => ?_,
    fun r c hr hc hw => ?_, fun r c d h => ?_⟩
  · rw [tile_eq htk] at hw; simp [boardK, hr, hc, hw]
  · rw [tile_eq htk] at ht ⊢
    have hw : tileK k r c ≠ '#' := by intro h; rw [h] at ht; simp [isTrace, traces] at ht
    have h := cell r c hr hc
    rw [cellOk2, if_neg (by simpa using hw)] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h.2 with h' | h'
    · rw [ht] at h'; cases h'
    · simp [boardK, hr, hc, hw, find_deduced h']
  · rw [tile_eq htk] at hw
    obtain ⟨ch, h1, h2⟩ := open_shape r c hr hc hw
    rw [h1]; simp only [deducedK, Bool.and_eq_true] at h2; exact h2.1
  · -- connections are two-way
    have hne : boardK g k r c ≠ '#' := by intro h'; rw [h'] at h; simp [conn] at h
    have hin : r < g.h ∧ c < g.w := by
      apply Classical.byContradiction; intro h'; exact hne (by simp [boardK, h'])
    have hw : tileK k r c ≠ '#' := by intro h'; exact hne (by simp [boardK, hin, h'])
    obtain ⟨ch, h1, h2⟩ := open_shape r c hin.1 hin.2 hw
    rw [h1] at h
    simp only [deducedK, Bool.and_eq_true, List.all_eq_true] at h2
    have hd := h2.2 d (Dir.mem_all d)
    cases hs : side g r c d with
    | none => rw [hs] at hd; simp [h] at hd
    | some e =>
      rw [hs] at hd; simp only [h, beq_iff_eq] at hd
      refine ⟨?_, by simp⟩
      obtain ⟨hr', hc', hs'⟩ := side_nbr hin.1 hin.2 hs
      by_cases hw' : tileK k (nbr r c d).1 (nbr r c d).2 = '#'
      · exfalso
        have h' := cell _ _ hr' hc'
        rw [cellOk2, if_pos (by simp [hw'])] at h'
        simp only [List.all_eq_true] at h'
        have := h' d.opp (Dir.mem_all _); simp [hs', hd] at this
      · obtain ⟨ch', h1', h2'⟩ := open_shape _ _ hr' hc' hw'
        rw [h1']
        simp only [deducedK, Bool.and_eq_true, List.all_eq_true] at h2'
        have := h2'.2 d.opp (Dir.mem_all _)
        simp only [hs', hd, beq_iff_eq, Option.some.injEq] at this
        exact this.symm

/-- The number of open tiles, from the tile codes. -/
def countK (k : Cert) (h w : Nat) : Nat :=
  sumBelow (fun r => sumBelow (fun c => if tileK k r c == '#' then 0 else 1) w) h

theorem countOpen_eq {g : Grid} {k : Cert} (htk : tilesOk g k = true) : countOpen g = countK k g.h g.w := by
  unfold countOpen countK
  refine (foldl_congr _ (fun s r => s + sumBelow (fun c => if tileK k r c == '#' then 0 else 1) g.w)
    (List.range g.h) 0 fun t r _ => ?_).trans ?_
  · show _ = t + sumBelow (fun c => if tileK k r c == '#' then 0 else 1) g.w
    rw [← foldl_add_range]
    exact foldl_congr _ _ _ _ fun s c _ => by simp [tile_eq htk]
  · rw [foldl_add_range, Nat.zero_add]

/-- Open tile (r, c) is at its place, and the tile at the next place is open, numbered so, and joined. -/
def loopCell (g : Grid) (q : Cert2) (r c : Nat) : Bool :=
  tileK q.k r c == '#' ||
  (decide (q.pos r c < q.n) && q.at (q.pos r c) == r * g.w + c &&
   (decide (q.at ((q.pos r c + 1) % q.n) / g.w < g.h) &&
    tileK q.k (q.at ((q.pos r c + 1) % q.n) / g.w) (q.at ((q.pos r c + 1) % q.n) % g.w) != '#' &&
    q.pos (q.at ((q.pos r c + 1) % q.n) / g.w) (q.at ((q.pos r c + 1) % q.n) % g.w) == (q.pos r c + 1) % q.n &&
    Dir.all.any fun d => nbr r c d == (q.at ((q.pos r c + 1) % q.n) / g.w, q.at ((q.pos r c + 1) % q.n) % g.w) &&
      conn (boardK g q.k r c) d))

def looped (g : Grid) (q : Cert2) : Bool := allIn (fun r => allIn (loopCell g q r) 0 g.w) 0 g.h

theorem boardK_loop {g : Grid} {q : Cert2} (htk : tilesOk g q.k = true) (hn : countOpen g = q.n)
    (hlp : looped g q = true) : Loop g (boardK g q.k) := by
  have cell : ∀ r c, IsOpen g r c → (decide (q.pos r c < q.n) && q.at (q.pos r c) == r * g.w + c &&
      (decide (q.at ((q.pos r c + 1) % q.n) / g.w < g.h) &&
      tileK q.k (q.at ((q.pos r c + 1) % q.n) / g.w) (q.at ((q.pos r c + 1) % q.n) % g.w) != '#' &&
      q.pos (q.at ((q.pos r c + 1) % q.n) / g.w) (q.at ((q.pos r c + 1) % q.n) % g.w) == (q.pos r c + 1) % q.n &&
      Dir.all.any fun d => nbr r c d == (q.at ((q.pos r c + 1) % q.n) / g.w, q.at ((q.pos r c + 1) % q.n) % g.w) &&
        conn (boardK g q.k r c) d)) = true := by
    intro r c ⟨hr, hc, hw⟩
    have h := (allIn_iff _ _ _).mp ((allIn_iff _ _ _).mp hlp r (Nat.zero_le _) (by omega)) c (Nat.zero_le _)
      (by omega)
    rw [tile_eq htk] at hw
    simp only [loopCell, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact absurd h hw
    · exact h
  refine ⟨q.pos, fun r c ho => ?_, fun r c r' c' ho ho' he => ?_, fun r c ho => ?_⟩
  · have := cell r c ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [hn]; exact this.1.1
  · have h1 := cell r c ho; have h2 := cell r' c' ho'
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
    have e1 := h1.1.2; have e2 := h2.1.2
    rw [he] at e1
    have key := e1.symm.trans e2
    have hc := ho.2.1; have hc' := ho'.2.1
    have hw : 0 < g.w := by omega
    have h3 : (r * g.w + c) / g.w = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hc, Nat.zero_add]
    have h4 : (r' * g.w + c') / g.w = r' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hc', Nat.zero_add]
    have h5 : (r * g.w + c) % g.w = c := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have h6 : (r' * g.w + c') % g.w = c' := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc']
    exact ⟨by rw [← h3, ← h4, key], by rw [← h5, ← h6, key]⟩
  · have h := cell r c ho
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq, List.any_eq_true] at h
    obtain ⟨-, ⟨⟨⟨hr', hw'⟩, hp'⟩, d, -, hd, hcd⟩⟩ := h
    have hwpos : 0 < g.w := by have := ho.2.1; omega
    refine ⟨_, _, ⟨hr', Nat.mod_lt _ hwpos, by rw [tile_eq htk]; exact hw'⟩, by rw [hp', hn], d, hd.symm, hcd⟩

/-- **A certificate that passes the checks gives the answer, and the answer is unique.** -/
theorem answer2_of_cert {g : Grid} {q : Cert2} {t : Nat} (htk : tilesOk g q.k = true)
    (hn : countK q.k g.h g.w = q.n) (hrk : ranked2 g q.k q.n = true) (hco : complete g q.k = true)
    (hsh : shaped g q.k = true) (hlp : looped g q = true)
    (ht : sumBelow (rowCost g.w (fun r c => if isTrace (boardK g q.k r c) then some (boardK g q.k r c) else none))
      g.h = t) :
    Answer2 g t ∧ ∀ m, Answer2 g m → m = t := by
  have hn' : countOpen g = q.n := by rw [countOpen_eq htk, hn]
  refine ⟨⟨boardK g q.k, boardK_repair htk hsh, boardK_loop htk hn' hlp, by rw [total_eq, ht]⟩, ?_⟩
  rintro m ⟨b, hb, hl, rfl⟩
  have : b = boardK g q.k := funext fun r => funext fun c => unique_board htk hn' hrk hco hb hl r c
  rw [this, total_eq, ht]

end Day09
