/-
Day 1: the implementation that runs, proved correct. AI-assisted (Claude), human review required.

`fastSolve M bytes` is what the executable runs on the raw input file:
  1. one pass over the bytes: digits accumulate into a number; any other byte ends the number,
     which bumps its counter in an `Array Nat` of size M, updated in place (the array is
     uniquely referenced, so Lean's `Array.modify` does not copy);
  2. one pass over the M counters keeping the best three (`ins`).
It touches each byte once and each counter once: O(bytes + M) steps, no allocation per ID.

Specification side: `parse` is the same byte loop collecting the numbers into a list.

* `fastHist_eq`     : the counters equal `hist M (parse bytes)` (simulation between the loops).
* `scan_correct`    : the single-pass selection returns a qualifying triple (`IsTop3`).
* `fastSolve_answer`: whenever the parsed list has an answer, `fastSolve` returns it.
-/
import Day01.Algo

namespace Day01

/-! ### One generic byte step, two instances -/

/-- Parser state: the number being read, whether we are inside one, and what has been emitted. -/
structure PState (β : Type) where
  cur : Nat
  inNum : Bool
  out : β

@[inline] def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- One byte. `emit` says what to do with a finished number. -/
@[inline] def stepG {β : Type} (emit : β → Nat → β) (s : PState β) (b : UInt8) : PState β :=
  if isDigit b then ⟨s.cur * 10 + (b - 48).toNat, true, s.out⟩
  else if s.inNum then ⟨0, false, emit s.out s.cur⟩ else s

@[inline] def finishG {β : Type} (emit : β → Nat → β) (s : PState β) : β :=
  if s.inNum then emit s.out s.cur else s.out

/-- Specification: the numbers in the byte string, in reverse order of appearance. -/
def parseRev (bytes : List UInt8) : List Nat :=
  finishG (fun l x => x :: l) (bytes.foldl (stepG (fun l x => x :: l)) ⟨0, false, []⟩)

def parse (bytes : List UInt8) : List Nat := (parseRev bytes).reverse

/-- Counting a number into the counter array. -/
@[inline] def bump (h : Array Nat) (x : Nat) : Array Nat := h.modify x (· + 1)

/-- The two loops run in lock step: same `cur`/`inNum`, and outputs related by `R`. -/
theorem foldl_sim {β γ : Type} (e₁ : β → Nat → β) (e₂ : γ → Nat → γ) (R : β → γ → Prop)
    (hR : ∀ b c x, R b c → R (e₁ b x) (e₂ c x)) :
    ∀ (l : List UInt8) (cur : Nat) (inNum : Bool) (b : β) (c : γ), R b c →
      (l.foldl (stepG e₁) ⟨cur, inNum, b⟩).cur = (l.foldl (stepG e₂) ⟨cur, inNum, c⟩).cur ∧
      (l.foldl (stepG e₁) ⟨cur, inNum, b⟩).inNum = (l.foldl (stepG e₂) ⟨cur, inNum, c⟩).inNum ∧
      R (l.foldl (stepG e₁) ⟨cur, inNum, b⟩).out (l.foldl (stepG e₂) ⟨cur, inNum, c⟩).out
  | [], _, _, _, _, h => ⟨rfl, rfl, h⟩
  | x :: l, cur, inNum, b, c, h => by
    simp only [List.foldl_cons, stepG]
    by_cases hd : isDigit x
    · simp only [hd, if_true]; exact foldl_sim e₁ e₂ R hR l _ _ _ _ h
    · simp only [hd]
      cases inNum
      · simp only [Bool.false_eq_true, if_false]; exact foldl_sim e₁ e₂ R hR l _ _ _ _ h
      · simp only [if_true]; exact foldl_sim e₁ e₂ R hR l _ _ _ _ (hR _ _ _ h)

/-! ### The counting pass over the bytes -/

/-- Counter array related to an emitted list: same counts below M, size M. -/
def HistRel (M : Nat) (l : List Nat) (h : Array Nat) : Prop :=
  h.size = M ∧ ∀ v < M, h.getD v 0 = cnt l v

theorem histRel_bump (M : Nat) (l : List Nat) (h : Array Nat) (x : Nat) (hr : HistRel M l h) :
    HistRel M (x :: l) (bump h x) := by
  refine ⟨by simp [bump, Array.size_modify, hr.1], fun v hv => ?_⟩
  rw [bump, getD_modify_succ h x v (by rw [hr.1]; exact hv), hr.2 v hv]
  simp [cnt, List.count_cons, beq_iff_eq]

/-- The byte loop over a list (the proof's view of the array loop below). -/
def histOfList (M : Nat) (bytes : List UInt8) : Array Nat :=
  finishG bump (bytes.foldl (stepG bump) ⟨0, false, Array.replicate M 0⟩)

theorem histOfList_rel (M : Nat) (bytes : List UInt8) :
    HistRel M (parseRev bytes) (histOfList M bytes) := by
  have h0 : HistRel M ([] : List Nat) (Array.replicate M 0) :=
    ⟨by simp, fun v hv => by simp [Array.getD_eq_getD_getElem?, hv, cnt]⟩
  obtain ⟨hc, hi, ho⟩ := foldl_sim (fun l x => x :: l) bump (fun l h => HistRel M l h)
    (fun b c x h => histRel_bump M b c x h) bytes 0 false [] _ h0
  simp only [parseRev, histOfList, finishG, hc, hi]
  split
  · exact histRel_bump M _ _ _ ho
  · exact ho

/-- The executable loop: index over the `ByteArray`, updating in place. -/
def histLoop (M : Nat) (bytes : ByteArray) (i : Nat) (s : PState (Array Nat)) :
    PState (Array Nat) :=
  if h : i < bytes.size then histLoop M bytes (i + 1) (stepG bump s (bytes.get! i)) else s
termination_by bytes.size - i

theorem histLoop_eq (M : Nat) (bytes : ByteArray) :
    ∀ i s, histLoop M bytes i s = (bytes.data.toList.drop i).foldl (stepG bump) s := by
  intro i s
  induction i, s using histLoop.induct bytes with
  | case1 i s hi ih =>
    rw [histLoop, dif_pos hi, ih]
    have hl : i < bytes.data.toList.length := by simpa [Array.length_toList] using hi
    rw [List.drop_eq_getElem_cons hl, List.foldl_cons]
    congr 2
    show bytes.data[i]! = bytes.data.toList[i]
    rw [Array.getElem_toList, getElem!_pos bytes.data i hi]
    rfl
  | case2 i s hi =>
    rw [histLoop, dif_neg hi, List.drop_eq_nil_of_le]
    · rfl
    · simpa [Array.length_toList] using Nat.le_of_not_lt hi

def fastHist (M : Nat) (bytes : ByteArray) : Array Nat :=
  finishG bump (histLoop M bytes 0 ⟨0, false, Array.replicate M 0⟩)

theorem fastHist_eq (M : Nat) (bytes : ByteArray) :
    HistRel M (parseRev bytes.data.toList) (fastHist M bytes) := by
  have : fastHist M bytes = histOfList M bytes.data.toList := by
    simp [fastHist, histOfList, histLoop_eq]
  rw [this]; exact histOfList_rel M _

/-- The same loop with its state in separate arguments (no per-byte structure), as compiled. -/
def histLoopFast (bytes : ByteArray) (i cur : Nat) (inNum : Bool) (h : Array Nat) : Array Nat :=
  if hi : i < bytes.size then
    let b := bytes.get! i
    if isDigit b then histLoopFast bytes (i + 1) (cur * 10 + (b - 48).toNat) true h
    else if inNum then histLoopFast bytes (i + 1) 0 false (bump h cur)
    else histLoopFast bytes (i + 1) cur inNum h
  else if inNum then bump h cur else h
termination_by bytes.size - i

theorem histLoopFast_eq (M : Nat) (bytes : ByteArray) :
    ∀ i cur inNum h, histLoopFast bytes i cur inNum h = finishG bump (histLoop M bytes i ⟨cur, inNum, h⟩) := by
  suffices ∀ k i cur inNum h, bytes.size - i = k →
      histLoopFast bytes i cur inNum h = finishG bump (histLoop M bytes i ⟨cur, inNum, h⟩) from
    fun i cur inNum h => this _ i cur inNum h rfl
  intro k
  induction k with
  | zero =>
    intro i cur inNum h hk
    have hi : ¬ i < bytes.size := by omega
    rw [histLoopFast, dif_neg hi, histLoop, dif_neg hi]; simp [finishG]
  | succ k ih =>
    intro i cur inNum h hk
    have hi : i < bytes.size := by omega
    rw [histLoopFast, dif_pos hi, histLoop, dif_pos hi]
    simp only [stepG]
    by_cases hd : isDigit (bytes.get! i)
    · simp only [hd, if_true]; exact ih _ _ _ _ (by omega)
    · cases inNum
      · simp only [hd, Bool.false_eq_true, if_false]; exact ih _ _ _ _ (by omega)
      · simp only [hd, Bool.false_eq_true, if_false, if_true]; exact ih _ _ _ _ (by omega)

theorem fastHist_eq_fast (M : Nat) (bytes : ByteArray) :
    histLoopFast bytes 0 0 false (Array.replicate M 0) = fastHist M bytes := by
  rw [histLoopFast_eq M]; rfl

/-! ### One pass over the counters keeping the best three -/

/-- Best three so far: IDs with key = count + 1 (key 0 = empty slot), keys descending. -/
structure Best where
  a : Nat
  ka : Nat
  b : Nat
  kb : Nat
  c : Nat
  kc : Nat

@[inline] def ins (s : Best) (x k : Nat) : Best :=
  if s.ka < k then ⟨x, k, s.a, s.ka, s.b, s.kb⟩
  else if s.kb < k then ⟨s.a, s.ka, x, k, s.b, s.kb⟩
  else if s.kc < k then ⟨s.a, s.ka, s.b, s.kb, x, k⟩
  else s

/-- Invariant after the candidates `P` (and `f` the count function). -/
structure Inv (f : Nat → Nat) (P : List Nat) (s : Best) : Prop where
  ord₁ : s.kb ≤ s.ka
  ord₂ : s.kc ≤ s.kb
  slot_a : s.ka = 0 ∨ (s.ka = f s.a + 1 ∧ s.a ∈ P)
  slot_b : s.kb = 0 ∨ (s.kb = f s.b + 1 ∧ s.b ∈ P)
  slot_c : s.kc = 0 ∨ (s.kc = f s.c + 1 ∧ s.c ∈ P)
  ne_ab : s.kb ≠ 0 → s.a ≠ s.b
  ne_ac : s.kc ≠ 0 → s.a ≠ s.c
  ne_bc : s.kc ≠ 0 → s.b ≠ s.c
  rest : ∀ w ∈ P, ¬(s.ka ≠ 0 ∧ w = s.a) → ¬(s.kb ≠ 0 ∧ w = s.b) → ¬(s.kc ≠ 0 ∧ w = s.c) →
    f w + 1 ≤ s.kc

theorem inv_nil (f : Nat → Nat) : Inv f [] ⟨0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;> simp

theorem inv_ins (f : Nat → Nat) (P : List Nat) (s : Best) (x : Nat) (hx : x ∉ P)
    (h : Inv f P s) : Inv f (P ++ [x]) (ins s x (f x + 1)) := by
  have m : ∀ {w}, w ∈ P → w ∈ P ++ [x] := fun hw => List.mem_append_left _ hw
  have mx : x ∈ P ++ [x] := by simp
  have memP : ∀ {w}, w ∈ P ++ [x] → w ∈ P ∨ w = x := by intro w hw; simpa using hw
  have hxa : s.ka ≠ 0 → x ≠ s.a := fun h0 e => by
    rcases h.slot_a with z | ⟨_, ha⟩; exact h0 z; exact hx (e ▸ ha)
  have hxb : s.kb ≠ 0 → x ≠ s.b := fun h0 e => by
    rcases h.slot_b with z | ⟨_, hb⟩; exact h0 z; exact hx (e ▸ hb)
  have hxc : s.kc ≠ 0 → x ≠ s.c := fun h0 e => by
    rcases h.slot_c with z | ⟨_, hc⟩; exact h0 z; exact hx (e ▸ hc)
  have sa := h.slot_a; have sb := h.slot_b; have sc := h.slot_c
  have o1 := h.ord₁; have o2 := h.ord₂
  have nab := h.ne_ab; have nac := h.ne_ac; have nbc := h.ne_bc
  unfold ins
  split
  · -- x becomes first; c drops out (its key kc ≤ kb, the new third)
    rename_i h1
    refine ⟨by simp; omega, by simp; omega, Or.inr ⟨rfl, mx⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases sa with z | ⟨e, ha⟩; exact Or.inl z; exact Or.inr ⟨e, m ha⟩
    · rcases sb with z | ⟨e, hb⟩; exact Or.inl z; exact Or.inr ⟨e, m hb⟩
    · intro h0; exact hxa (by simp at h0; omega)
    · intro h0; exact hxb (by simp at h0; omega)
    · intro h0; exact nab (by simp at h0; omega)
    · intro w hw n1 n2 n3
      simp only at n1 n2 n3 ⊢
      rcases memP hw with hw | rfl
      · by_cases ec : s.kc ≠ 0 ∧ w = s.c
        · rcases sc with z | ⟨e, _⟩; omega; obtain ⟨_, rfl⟩ := ec; omega
        · have := h.rest w hw (fun e => n2 e) (fun e => n3 e) ec; omega
      · exact absurd ⟨by omega, rfl⟩ n1
  · split
    · -- x becomes second
      rename_i h1 h2
      refine ⟨by simp; omega, by simp; omega, ?_, Or.inr ⟨rfl, mx⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rcases sa with z | ⟨e, ha⟩; exact Or.inl z; exact Or.inr ⟨e, m ha⟩
      · rcases sb with z | ⟨e, hb⟩; exact Or.inl z; exact Or.inr ⟨e, m hb⟩
      · intro _; exact (hxa (by omega)).symm
      · intro h0; exact nab (by simp at h0; omega)
      · intro h0; exact hxb (by simp at h0; omega)
      · intro w hw n1 n2 n3
        simp only at n1 n2 n3 ⊢
        rcases memP hw with hw | rfl
        · by_cases ec : s.kc ≠ 0 ∧ w = s.c
          · rcases sc with z | ⟨e, _⟩; omega; obtain ⟨_, rfl⟩ := ec; omega
          · have := h.rest w hw (fun e => n1 e) (fun e => n3 e) ec; omega
        · exact absurd ⟨by omega, rfl⟩ n2
    · split
      · -- x becomes third; c drops out (kc < key of x)
        rename_i h1 h2 h3
        refine ⟨by simp; omega, by simp; omega, ?_, ?_, Or.inr ⟨rfl, mx⟩, ?_, ?_, ?_, ?_⟩
        · rcases sa with z | ⟨e, ha⟩; exact Or.inl z; exact Or.inr ⟨e, m ha⟩
        · rcases sb with z | ⟨e, hb⟩; exact Or.inl z; exact Or.inr ⟨e, m hb⟩
        · intro h0; exact nab (by simp at h0 ⊢; omega)
        · intro _; exact (hxa (by omega)).symm
        · intro _; exact (hxb (by omega)).symm
        · intro w hw n1 n2 n3
          simp only at n1 n2 n3 ⊢
          rcases memP hw with hw | rfl
          · by_cases ec : s.kc ≠ 0 ∧ w = s.c
            · rcases sc with z | ⟨e, _⟩; omega; obtain ⟨_, rfl⟩ := ec; omega
            · have := h.rest w hw (fun e => n1 e) (fun e => n2 e) ec; omega
          · exact absurd ⟨by omega, rfl⟩ n3
      · -- x is dominated by the third slot
        rename_i h1 h2 h3
        refine ⟨o1, o2, ?_, ?_, ?_, nab, nac, nbc, ?_⟩
        · rcases sa with z | ⟨e, ha⟩; exact Or.inl z; exact Or.inr ⟨e, m ha⟩
        · rcases sb with z | ⟨e, hb⟩; exact Or.inl z; exact Or.inr ⟨e, m hb⟩
        · rcases sc with z | ⟨e, hc⟩; exact Or.inl z; exact Or.inr ⟨e, m hc⟩
        · intro w hw n1 n2 n3
          rcases memP hw with hw | rfl
          · exact h.rest w hw n1 n2 n3
          · omega

theorem inv_foldl (f : Nat → Nat) : ∀ (L P : List Nat) (s : Best), (P ++ L).Nodup → Inv f P s →
    Inv f (P ++ L) (L.foldl (fun s x => ins s x (f x + 1)) s)
  | [], P, s, _, h => by simpa using h
  | x :: L, P, s, hnd, h => by
    have hx : x ∉ P := by
      intro hm; rw [List.nodup_append] at hnd
      exact hnd.2.2 x hm x (List.mem_cons_self ..) rfl
    have := inv_foldl f L (P ++ [x]) (ins s x (f x + 1)) (by simpa using hnd) (inv_ins f P s x hx h)
    simpa using this

/-- The executable scan: indices 0..M-1 of the counter array. -/
def scanLoop (h : Array Nat) (M : Nat) (i : Nat) (s : Best) : Best :=
  if i < M then scanLoop h M (i + 1) (ins s i (h.getD i 0 + 1)) else s
termination_by M - i

theorem scanLoop_eq (h : Array Nat) (M : Nat) :
    ∀ i s, scanLoop h M i s = ((List.range M).drop i).foldl (fun s x => ins s x (h.getD x 0 + 1)) s := by
  intro i s
  induction i, s using scanLoop.induct h M with
  | case1 i s hi ih =>
    rw [scanLoop, if_pos hi, ih]
    conv => rhs; rw [List.drop_eq_getElem_cons (by simpa using hi), List.foldl_cons]
    simp only [List.getElem_range]
  | case2 i s hi =>
    rw [scanLoop, if_neg hi, List.drop_eq_nil_of_le (by simp; omega)]; rfl

def scan (h : Array Nat) (M : Nat) : Best := scanLoop h M 0 ⟨0, 0, 0, 0, 0, 0⟩

/-- The single pass returns a qualifying triple, under the same hypotheses as `top3_correct`. -/
theorem scan_correct (xs : List Nat) (M : Nat) (h : Array Nat) (hb : Bounded M xs)
    (hf : ∀ v < M, h.getD v 0 = cnt xs v) (h3 : ThreeDistinct xs) :
    IsTop3 xs (scan h M).a (scan h M).b (scan h M).c := by
  let f := fun v => h.getD v 0
  have hinv : Inv f (List.range M) (scan h M) := by
    have := inv_foldl f (List.range M) [] ⟨0, 0, 0, 0, 0, 0⟩ (by simpa using List.nodup_range) (inv_nil f)
    rw [List.nil_append] at this
    have e : scan h M = (List.range M).foldl (fun s x => ins s x (f x + 1)) ⟨0, 0, 0, 0, 0, 0⟩ := by
      rw [scan, scanLoop_eq, List.drop_zero]
    rw [e]; exact this
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := h3
  have fcnt : ∀ v ∈ List.range M, f v = cnt xs v := fun v hv => hf v (List.mem_range.mp hv)
  have inR : ∀ v ∈ xs, v ∈ List.range M := fun v hv => List.mem_range.mpr (hb v hv)
  have pos : ∀ v ∈ xs, 1 ≤ f v := fun v hv => by
    rw [fcnt v (inR v hv)]; exact List.count_pos_iff.mpr hv
  generalize hs : scan h M = s at hinv ⊢
  have I := hinv
  -- the third slot is full: otherwise p, q, r would all sit in the first two slots
  have hkc : s.kc ≠ 0 := by
    intro z
    have occupied : ∀ w ∈ xs, (s.ka ≠ 0 ∧ w = s.a) ∨ (s.kb ≠ 0 ∧ w = s.b) := by
      intro w hw
      by_cases e1 : s.ka ≠ 0 ∧ w = s.a; · exact Or.inl e1
      by_cases e2 : s.kb ≠ 0 ∧ w = s.b; · exact Or.inr e2
      have := I.rest w (inR w hw) e1 e2 (by omega); omega
    rcases occupied p hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases occupied q hq with ⟨_, e⟩ | ⟨_, e⟩ <;>
      rcases occupied r hr with ⟨_, e'⟩ | ⟨_, e'⟩ <;> subst_vars <;> simp_all
  have hkb : s.kb ≠ 0 := by have := I.ord₂; omega
  have hka : s.ka ≠ 0 := by have := I.ord₁; omega
  obtain ⟨eka, ha⟩ := I.slot_a.resolve_left hka
  obtain ⟨ekb, hb'⟩ := I.slot_b.resolve_left hkb
  obtain ⟨ekc, hc⟩ := I.slot_c.resolve_left hkc
  -- some witness among p, q, r is outside the slots, so the third slot's count is positive
  have hcpos : 1 ≤ f s.c := by
    by_cases e : s.c ∈ xs
    · exact pos _ e
    · -- s.c ∉ xs: then p, q, r all occupy a or b, impossible
      exfalso
      have occ : ∀ w ∈ xs, w = s.a ∨ w = s.b := by
        intro w hw
        by_cases e1 : w = s.a; · exact Or.inl e1
        by_cases e2 : w = s.b; · exact Or.inr e2
        have hwc : w ≠ s.c := fun h => e (h ▸ hw)
        have := I.rest w (inR w hw) (fun h => e1 h.2) (fun h => e2 h.2) (fun h => hwc h.2)
        rw [fcnt s.c hc] at ekc
        have h0 : cnt xs s.c = 0 := List.count_eq_zero.mpr e
        rw [h0] at ekc
        have := pos w hw; omega
      rcases occ p hp with rfl | rfl <;> rcases occ q hq with e | e <;>
        rcases occ r hr with e' | e' <;> subst_vars <;> simp_all
  have memx : ∀ v ∈ List.range M, 1 ≤ f v → v ∈ xs := fun v hv h1 => by
    rw [fcnt v hv] at h1; exact List.count_pos_iff.mp h1
  have o1 := I.ord₁; have o2 := I.ord₂
  refine ⟨I.ne_ab hkb, I.ne_ac hkc, I.ne_bc hkc, memx _ ha (by omega), memx _ hb' (by omega),
    memx _ hc hcpos, fun v hva hvb hvc => ?_⟩
  rw [← fcnt _ ha, ← fcnt _ hb', ← fcnt _ hc]
  by_cases hv : v ∈ List.range M
  · have := I.rest v hv (fun h => hva h.2) (fun h => hvb h.2) (fun h => hvc h.2)
    rw [← fcnt v hv]; omega
  · have : v ∉ xs := fun h => hv (inR v h)
    have h0 : cnt xs v = 0 := List.count_eq_zero.mpr this
    rw [h0]; exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-! ### The whole thing -/

def fastSolve (M : Nat) (bytes : ByteArray) : Nat :=
  let s := scan (histLoopFast bytes 0 0 false (Array.replicate M 0)) M
  s.a * s.b * s.c

/-- Whenever the input has an answer, the executable computes it. -/
theorem fastSolve_answer (M : Nat) (bytes : ByteArray) {a b c : Nat}
    (hb : Bounded M (parse bytes.data.toList)) (hs : StrictTop3 (parse bytes.data.toList) a b c) :
    fastSolve M bytes = a * b * c := by
  let xs := parse bytes.data.toList
  have ⟨hsz, hval⟩ := fastHist_eq M bytes
  -- counts of the reversed list are the counts of the list
  have hf : ∀ v < M, (fastHist M bytes).getD v 0 = cnt xs v := fun v hv => by
    rw [hval v hv]; simp [xs, parse, cnt, List.count_reverse]
  have h3 : ThreeDistinct xs := ⟨a, b, c, hs.mem_a, hs.mem_b, hs.mem_c, hs.ne_ab, hs.ne_ac, hs.ne_bc⟩
  unfold fastSolve; rw [fastHist_eq_fast]
  exact hs.prod_eq (scan_correct xs M _ hb hf h3)

end Day01

namespace Day01

/-- Runtime check that a triple is the strict top three (used by the executable's report). -/
def strictCheck (xs : List Nat) (a b c : Nat) : Bool :=
  a != b && a != c && b != c && xs.contains a && xs.contains b && xs.contains c &&
  (uniq xs).all (fun v => v == a || v == b || v == c ||
    (xs.count v < xs.count a && xs.count v < xs.count b && xs.count v < xs.count c))

end Day01
