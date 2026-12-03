/-
Day 1, part 2: the three LEAST common IDs. AI-assisted (Claude), human review required.

"Least common" ranges over the IDs that occur in the list (an ID that does not occur is not a
container type). As in part 1 the statement says nothing about ties, so:

* `IsBot3 xs a b c`     : a, b, c are distinct IDs of the list and every other ID of the list
                          occurs at least as often as each of them.
* `StrictBot3 xs a b c` : every other ID of the list occurs strictly more often.

Results
* `StrictBot3.unique`, `StrictBot3.prod_eq` : under the strict condition the answer is determined.
* `IsBot3.swap_of_not_strict`               : without it, another valid triple exists.
* `example2_answer`                         : the worked example, 45 · 78 · 55 = 193050.
* `top3_spec`                               : what the generic selection `top3` guarantees.
* `bot3Distinct_correct`                    : selection with key (n − count) over the distinct IDs.
* `fastSolve2_answer`                       : the executable path (the verified byte loop of part 1,
                                              then one pass over the counters with key
                                              "absent ↦ 0, present ↦ B + 1 − count") returns the
                                              answer whenever there is one.
-/
import Day01.Fast

namespace Day01

/-! ### Specification -/

structure IsBot3 (xs : List Nat) (a b c : Nat) : Prop where
  ne_ab : a ≠ b
  ne_ac : a ≠ c
  ne_bc : b ≠ c
  mem_a : a ∈ xs
  mem_b : b ∈ xs
  mem_c : c ∈ xs
  dom : ∀ v ∈ xs, v ≠ a → v ≠ b → v ≠ c →
    cnt xs a ≤ cnt xs v ∧ cnt xs b ≤ cnt xs v ∧ cnt xs c ≤ cnt xs v

structure StrictBot3 (xs : List Nat) (a b c : Nat) : Prop where
  ne_ab : a ≠ b
  ne_ac : a ≠ c
  ne_bc : b ≠ c
  mem_a : a ∈ xs
  mem_b : b ∈ xs
  mem_c : c ∈ xs
  dom : ∀ v ∈ xs, v ≠ a → v ≠ b → v ≠ c →
    cnt xs a < cnt xs v ∧ cnt xs b < cnt xs v ∧ cnt xs c < cnt xs v

theorem StrictBot3.toIsBot3 {xs : List Nat} {a b c : Nat} (h : StrictBot3 xs a b c) :
    IsBot3 xs a b c :=
  ⟨h.ne_ab, h.ne_ac, h.ne_bc, h.mem_a, h.mem_b, h.mem_c, fun v hv h1 h2 h3 => by
    have := h.dom v hv h1 h2 h3; omega⟩

theorem StrictBot3.unique {xs : List Nat} {a b c a' b' c' : Nat}
    (h : StrictBot3 xs a b c) (h' : IsBot3 xs a' b' c') :
    ∀ v, (v = a' ∨ v = b' ∨ v = c') ↔ (v = a ∨ v = b ∨ v = c) := by
  have inS : ∀ u, (u = a' ∨ u = b' ∨ u = c') → (u = a ∨ u = b ∨ u = c) := by
    intro u hu
    refine Classical.byContradiction fun hn => ?_
    have hna : u ≠ a := fun e => hn (Or.inl e)
    have hnb : u ≠ b := fun e => hn (Or.inr (Or.inl e))
    have hnc : u ≠ c := fun e => hn (Or.inr (Or.inr e))
    have hum : u ∈ xs := by
      rcases hu with rfl | rfl | rfl
      · exact h'.mem_a
      · exact h'.mem_b
      · exact h'.mem_c
    have hs := h.dom u hum hna hnb hnc
    -- a member of {a, b, c} outside the primed triple would be at least as common as u
    have key : ∀ w, (w = a ∨ w = b ∨ w = c) → ¬(w = a' ∨ w = b' ∨ w = c') →
        cnt xs a' ≤ cnt xs w ∧ cnt xs b' ≤ cnt xs w ∧ cnt xs c' ≤ cnt xs w := by
      intro w hw hw'
      have hwm : w ∈ xs := by
        rcases hw with rfl | rfl | rfl
        · exact h.mem_a
        · exact h.mem_b
        · exact h.mem_c
      exact h'.dom w hwm (fun e => hw' (Or.inl e)) (fun e => hw' (Or.inr (Or.inl e)))
        (fun e => hw' (Or.inr (Or.inr e)))
    have hab := h.ne_ab; have hac := h.ne_ac; have hbc := h.ne_bc
    have hab' := h'.ne_ab; have hac' := h'.ne_ac; have hbc' := h'.ne_bc
    by_cases ha : (a = a' ∨ a = b' ∨ a = c')
    · by_cases hb : (b = a' ∨ b = b' ∨ b = c')
      · by_cases hc : (c = a' ∨ c = b' ∨ c = c')
        · rcases hu with rfl | rfl | rfl <;>
            rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
            rcases hc with hc | hc | hc <;> subst_vars <;> simp_all
        · have := key c (Or.inr (Or.inr rfl)) hc
          rcases hu with rfl | rfl | rfl <;> omega
      · have := key b (Or.inr (Or.inl rfl)) hb
        rcases hu with rfl | rfl | rfl <;> omega
    · have := key a (Or.inl rfl) ha
      rcases hu with rfl | rfl | rfl <;> omega
  intro v
  constructor
  · exact inS v
  · intro hv
    have h1 := inS a' (Or.inl rfl)
    have h2 := inS b' (Or.inr (Or.inl rfl))
    have h3 := inS c' (Or.inr (Or.inr rfl))
    have hab := h.ne_ab; have hac := h.ne_ac; have hbc := h.ne_bc
    have hab' := h'.ne_ab; have hac' := h'.ne_ac; have hbc' := h'.ne_bc
    rcases hv with rfl | rfl | rfl <;>
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      rcases h3 with h3 | h3 | h3 <;> subst_vars <;> simp_all

theorem StrictBot3.prod_eq {xs : List Nat} {a b c a' b' c' : Nat}
    (h : StrictBot3 xs a b c) (h' : IsBot3 xs a' b' c') : a' * b' * c' = a * b * c := by
  have u := h.unique h'
  have h1 := (u a').mp (Or.inl rfl)
  have h2 := (u b').mp (Or.inr (Or.inl rfl))
  have h3 := (u c').mp (Or.inr (Or.inr rfl))
  have hab' := h'.ne_ab; have hac' := h'.ne_ac; have hbc' := h'.ne_bc
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> simp_all [Nat.mul_comm, Nat.mul_left_comm]

/-- Without the strict gap, an outside ID as rare as the third member gives another valid triple. -/
theorem IsBot3.swap_of_not_strict {xs : List Nat} {a b c v : Nat} (h : IsBot3 xs a b c)
    (hv : v ∈ xs) (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) (heq : cnt xs v = cnt xs c) :
    IsBot3 xs a b v := by
  have hc := h.dom v hv hva hvb hvc
  refine ⟨h.ne_ab, hva.symm, hvb.symm, h.mem_a, h.mem_b, hv, ?_⟩
  intro w hw hwa hwb hwv
  by_cases hwc : w = c
  · subst hwc; omega
  · have := h.dom w hw hwa hwb hwc; omega

theorem example2_strict : StrictBot3 example1 55 45 78 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro v hv h1 h2 h3
  have : v = 57 ∨ v = 55 ∨ v = 76 ∨ v = 78 ∨ v = 45 ∨ v = 43 := by simp [example1] at hv; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | decide

theorem example2_answer : ∀ a b c, IsBot3 example1 a b c → a * b * c = 193050 :=
  fun _ _ _ h => by rw [example2_strict.prod_eq h]

/-! ### What the generic selection guarantees -/

theorem top3_spec (f : Nat → Nat) (cs : List Nat) (hnd : cs.Nodup)
    (h3 : ∃ p q r, p ∈ cs ∧ q ∈ cs ∧ r ∈ cs ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    ∃ a b c, top3 f cs = some (a, b, c) ∧ a ∈ cs ∧ b ∈ cs ∧ c ∈ cs ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      f b ≤ f a ∧ f c ≤ f b ∧ ∀ v ∈ cs, v ≠ a → v ≠ b → v ≠ c → f v ≤ f c := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := h3
  obtain ⟨a, ha⟩ := argmax_isSome f cs (List.ne_nil_of_mem hp)
  have ⟨haM, haL⟩ := argmax_spec f cs a ha
  have nd1 : (cs.erase a).Nodup := hnd.erase a
  have mem1 : ∀ {v}, v ∈ cs.erase a ↔ v ≠ a ∧ v ∈ cs := fun {v} => hnd.mem_erase_iff
  have ⟨s1, hs1a, hs1c⟩ : ∃ s, s ≠ a ∧ s ∈ cs := by
    by_cases h : p = a
    · exact ⟨q, fun e => hpq (h.trans e.symm), hq⟩
    · exact ⟨p, h, hp⟩
  obtain ⟨b, hb⟩ := argmax_isSome f (cs.erase a) (List.ne_nil_of_mem (mem1.mpr ⟨hs1a, hs1c⟩))
  have ⟨hbM, hbL⟩ := argmax_spec f (cs.erase a) b hb
  have ⟨hba, hbc⟩ := mem1.mp hbM
  have mem2 : ∀ {v}, v ∈ (cs.erase a).erase b ↔ v ≠ b ∧ v ≠ a ∧ v ∈ cs := fun {v} => by
    rw [nd1.mem_erase_iff, mem1]
  have ⟨t, htc, htb, hta⟩ : ∃ t, t ∈ cs ∧ t ≠ b ∧ t ≠ a := by
    by_cases h1 : p ≠ b ∧ p ≠ a
    · exact ⟨p, hp, h1.1, h1.2⟩
    · by_cases h2 : q ≠ b ∧ q ≠ a
      · exact ⟨q, hq, h2.1, h2.2⟩
      · refine ⟨r, hr, ?_, ?_⟩ <;> intro e <;> subst e <;> omega
  obtain ⟨c, hc⟩ := argmax_isSome f ((cs.erase a).erase b)
    (List.ne_nil_of_mem (mem2.mpr ⟨htb, hta, htc⟩))
  have ⟨hcM, hcL⟩ := argmax_spec f ((cs.erase a).erase b) c hc
  have ⟨hcb, hca, hcc⟩ := mem2.mp hcM
  refine ⟨a, b, c, by simp [top3, ha, hb, hc], haM, hbc, hcc, Ne.symm hba, Ne.symm hca, Ne.symm hcb,
    haL b hbc, hbL c (mem1.mpr ⟨hca, hcc⟩), fun v hv hva hvb hvc => hcL v (mem2.mpr ⟨hvb, hva, hv⟩)⟩

/-! ### Algorithm: selection over the distinct IDs with key n − count -/

def bot3Distinct (xs : List Nat) : Option (Nat × Nat × Nat) :=
  top3 (fun v => xs.length - cnt xs v) (uniq xs)

theorem bot3Distinct_correct (xs : List Nat) (h3 : ThreeDistinct xs) :
    ∃ a b c, bot3Distinct xs = some (a, b, c) ∧ IsBot3 xs a b c := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := h3
  obtain ⟨a, b, c, he, ha, hb, hc, hab, hac, hbc, fba, fcb, hrest⟩ :=
    top3_spec (fun v => xs.length - cnt xs v) (uniq xs) (nodup_uniq xs)
      ⟨p, q, r, mem_uniq.mpr hp, mem_uniq.mpr hq, mem_uniq.mpr hr, hpq, hpr, hqr⟩
  have le : ∀ v, cnt xs v ≤ xs.length := fun v => List.count_le_length
  have ha' := mem_uniq.mp ha; have hb' := mem_uniq.mp hb; have hc' := mem_uniq.mp hc
  refine ⟨a, b, c, he, ⟨hab, hac, hbc, ha', hb', hc', fun v hv hva hvb hvc => ?_⟩⟩
  have := hrest v (mem_uniq.mpr hv) hva hvb hvc
  have la := le a; have lb := le b; have lc := le c; have lv := le v
  simp only at fba fcb this
  omega

theorem bot3Distinct_answer (xs : List Nat) {a b c : Nat} (hs : StrictBot3 xs a b c) :
    answerOf (bot3Distinct xs) = some (a * b * c) := by
  have h3 : ThreeDistinct xs := ⟨a, b, c, hs.mem_a, hs.mem_b, hs.mem_c, hs.ne_ab, hs.ne_ac, hs.ne_bc⟩
  obtain ⟨a', b', c', he, hi⟩ := bot3Distinct_correct xs h3
  rw [he]; simp [answerOf, hs.prod_eq hi]

/-! ### The executable path -/

/-- Emitted numbers plus the one in progress. -/
def pmeasure (s : PState (List Nat)) : Nat := s.out.length + (if s.inNum then 1 else 0)

theorem pmeasure_step (s : PState (List Nat)) (x : UInt8) :
    pmeasure (stepG (fun l x => x :: l) s x) ≤ pmeasure s + 1 := by
  obtain ⟨cur, inNum, out⟩ := s
  simp only [stepG, pmeasure]
  by_cases hd : isDigit x
  · simp only [hd, if_true]; cases inNum <;> simp
  · simp only [hd]; cases inNum <;> simp

/-- Every emitted number used at least one byte: the parse is no longer than the input. -/
theorem pmeasure_foldl : ∀ (l : List UInt8) (s : PState (List Nat)),
    pmeasure (l.foldl (stepG (fun l x => x :: l)) s) ≤ pmeasure s + l.length
  | [], s => by simp
  | x :: l, s => by
    have := pmeasure_foldl l (stepG (fun l x => x :: l) s x)
    have := pmeasure_step s x
    simp only [List.foldl_cons, List.length_cons]; omega

theorem parse_length_le (bytes : List UInt8) : (parse bytes).length ≤ bytes.length := by
  have := pmeasure_foldl bytes ⟨0, false, []⟩
  simp only [pmeasure] at this
  simp only [parse, parseRev, finishG, List.length_reverse]
  split
  · rename_i h; simp only [h, if_true, List.length_cons] at this ⊢; simpa using this
  · rename_i h; simp only [h] at this; simpa using this

/-- The executable scan with an arbitrary key. -/
@[specialize] def scanLoopBy (f : Nat → Nat) (M : Nat) (i : Nat) (s : Best) : Best :=
  if i < M then scanLoopBy f M (i + 1) (ins s i (f i + 1)) else s
termination_by M - i

theorem scanLoopBy_eq (f : Nat → Nat) (M : Nat) :
    ∀ i s, scanLoopBy f M i s = ((List.range M).drop i).foldl (fun s x => ins s x (f x + 1)) s := by
  intro i s
  induction i, s using scanLoopBy.induct f M with
  | case1 i s hi ih =>
    rw [scanLoopBy, if_pos hi, ih]
    conv => rhs; rw [List.drop_eq_getElem_cons (by simpa using hi), List.foldl_cons]
    simp only [List.getElem_range]
  | case2 i s hi =>
    rw [scanLoopBy, if_neg hi, List.drop_eq_nil_of_le (by simp; omega)]; rfl

/-- Key for "least common": absent IDs 0, present IDs B + 1 − count (B bounds every count). -/
@[inline] def rareKey (h : Array Nat) (B : Nat) (v : Nat) : Nat :=
  let k := h.getD v 0
  if k = 0 then 0 else B + 1 - k

theorem scanRare_correct (xs : List Nat) (M B : Nat) (h : Array Nat) (hb : Bounded M xs)
    (hf : ∀ v < M, h.getD v 0 = cnt xs v) (hB : ∀ v, cnt xs v ≤ B) (h3 : ThreeDistinct xs) :
    IsBot3 xs (scanLoopBy (rareKey h B) M 0 ⟨0, 0, 0, 0, 0, 0⟩).a
      (scanLoopBy (rareKey h B) M 0 ⟨0, 0, 0, 0, 0, 0⟩).b
      (scanLoopBy (rareKey h B) M 0 ⟨0, 0, 0, 0, 0, 0⟩).c := by
  let f := rareKey h B
  have hinv : Inv f (List.range M) (scanLoopBy f M 0 ⟨0, 0, 0, 0, 0, 0⟩) := by
    have := inv_foldl f (List.range M) [] ⟨0, 0, 0, 0, 0, 0⟩ (by simpa using List.nodup_range) (inv_nil f)
    rw [List.nil_append] at this
    rw [scanLoopBy_eq, List.drop_zero]; exact this
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := h3
  have inR : ∀ v ∈ xs, v ∈ List.range M := fun v hv => List.mem_range.mpr (hb v hv)
  -- the key in terms of counts
  have fk : ∀ v ∈ List.range M, f v = if cnt xs v = 0 then 0 else B + 1 - cnt xs v := by
    intro v hv; simp only [f, rareKey, hf v (List.mem_range.mp hv)]
  have pos : ∀ v ∈ xs, 1 ≤ f v := fun v hv => by
    rw [fk v (inR v hv)]
    have : cnt xs v ≠ 0 := Nat.pos_iff_ne_zero.mp (List.count_pos_iff.mpr hv)
    have := hB v; simp [*]; omega
  have memOf : ∀ v ∈ List.range M, 1 ≤ f v → v ∈ xs := fun v hv h1 => by
    rw [fk v hv] at h1
    by_cases e : cnt xs v = 0
    · simp [e] at h1
    · exact List.count_pos_iff.mp (Nat.pos_of_ne_zero e)
  generalize hs : scanLoopBy f M 0 ⟨0, 0, 0, 0, 0, 0⟩ = s at hinv ⊢
  have I := hinv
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
  have o1 := I.ord₁; have o2 := I.ord₂
  -- the third slot holds an ID of the list: otherwise every list ID would sit in slot a or b
  have hcpos : 1 ≤ f s.c := by
    refine Classical.byContradiction fun hn => ?_
    have occ : ∀ w ∈ xs, w = s.a ∨ w = s.b := by
      intro w hw
      by_cases e1 : w = s.a; · exact Or.inl e1
      by_cases e2 : w = s.b; · exact Or.inr e2
      by_cases e3 : w = s.c
      · subst e3; exact absurd (pos _ hw) hn
      have := I.rest w (inR w hw) (fun h => e1 h.2) (fun h => e2 h.2) (fun h => e3 h.2)
      have := pos w hw; omega
    rcases occ p hp with rfl | rfl <;> rcases occ q hq with e | e <;>
      rcases occ r hr with e' | e' <;> subst_vars <;> simp_all
  have ma := memOf _ ha (by omega)
  have mb := memOf _ hb' (by omega)
  have mc := memOf _ hc hcpos
  refine ⟨I.ne_ab hkb, I.ne_ac hkc, I.ne_bc hkc, ma, mb, mc, fun v hv hva hvb hvc => ?_⟩
  have := I.rest v (inR v hv) (fun h => hva h.2) (fun h => hvb h.2) (fun h => hvc h.2)
  have fa := fk _ ha; have fb := fk _ hb'; have fc := fk _ hc; have fv := fk _ (inR v hv)
  have na : cnt xs s.a ≠ 0 := Nat.pos_iff_ne_zero.mp (List.count_pos_iff.mpr ma)
  have nb : cnt xs s.b ≠ 0 := Nat.pos_iff_ne_zero.mp (List.count_pos_iff.mpr mb)
  have nc : cnt xs s.c ≠ 0 := Nat.pos_iff_ne_zero.mp (List.count_pos_iff.mpr mc)
  have nv : cnt xs v ≠ 0 := Nat.pos_iff_ne_zero.mp (List.count_pos_iff.mpr hv)
  simp only [na, nb, nc, nv, if_false] at fa fb fc fv
  have := hB s.a; have := hB s.b; have := hB s.c; have := hB v
  omega

/-- Part 2 as executed: the verified byte loop of part 1, then one pass with the rarity key. -/
def fastSolve2 (M : Nat) (bytes : ByteArray) : Nat :=
  let h := histLoopFast bytes 0 0 false (Array.replicate M 0)
  let s := scanLoopBy (rareKey h bytes.size) M 0 ⟨0, 0, 0, 0, 0, 0⟩
  s.a * s.b * s.c

theorem fastSolve2_answer (M : Nat) (bytes : ByteArray) {a b c : Nat}
    (hb : Bounded M (parse bytes.data.toList)) (hs : StrictBot3 (parse bytes.data.toList) a b c) :
    fastSolve2 M bytes = a * b * c := by
  let xs := parse bytes.data.toList
  have ⟨_, hval⟩ := fastHist_eq M bytes
  have hf : ∀ v < M, (fastHist M bytes).getD v 0 = cnt xs v := fun v hv => by
    rw [hval v hv]; simp [xs, parse, cnt, List.count_reverse]
  have hB : ∀ v, cnt xs v ≤ bytes.size := fun v =>
    Nat.le_trans List.count_le_length (by
      have := parse_length_le bytes.data.toList; simpa [Array.length_toList] using this)
  have h3 : ThreeDistinct xs := ⟨a, b, c, hs.mem_a, hs.mem_b, hs.mem_c, hs.ne_ab, hs.ne_ac, hs.ne_bc⟩
  unfold fastSolve2; rw [fastHist_eq_fast]
  exact hs.prod_eq (scanRare_correct xs M bytes.size _ hb hf hB h3)

end Day01
