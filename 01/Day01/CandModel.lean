/-
Day 1, run 9: the candidate-block algorithm of `day01_tricks.c` (v35–v52), modelled and proved
correct end to end. AI-assisted (Claude), human review required. Kernel-checked, standard axioms.

The model follows the C code's structure:

* counting   : the raw-dot table `win` (`Blocked.win_eq`: the window holds the counts).
* summaries  : one packed key per block of 32 IDs, `bkey h b` = (best value in the block, then
               the earlier block). Top side h = count; bottom side h = 2²² − count for present IDs
               and 0 for absent ones (the C code minimises (count − 1) << 5 | blk, absent = 255).
* selection  : the three best blocks (`top3` over the 32 block keys), then the three best of
               their 96 IDs by `idKey h v` = (h v, then the earlier ID) — `pick`.
               The C code finds both triples with merge networks (`Cand.rep_spec`, `lanes8`) and
               writes the keys in 16 bits (`Cand.candTop_order`, `candBot_order`, `pos_order`).

Results
* `pick_spec`        : the picked IDs carry the three largest keys of the whole window (the
                       96 candidates suffice: `Cand.top3_in_top3_blocks`).
* `pick_isTop3`, `pick_isBot3` : with the count values these are `IsTop3` / `IsBot3` triples
                       whenever the input has three distinct IDs.
* `modelCand_spec`   : the model returns products of an `IsTop3` and an `IsBot3` triple.
* `modelCand_input`  : on the puzzle input it returns (51261734, 317759715).
* `network_eq_pick`  : a merge-network output representing the 96 candidate keys (`Cand.Rep`,
                       as `tree12` and `lanes8` produce) is exactly the picked triple's keys.
* `pick_threshold`   : v53's shortcut. With t the third block's best value, whenever at most
                       two candidates exceed t, a candidate is picked exactly when it exceeds t,
                       or equals t and (candidates above t) + (candidates at t before it) < 3.
-/
import Day01.Cand

namespace Day01.CandModel
open Day01 Day01.Blocked Day01.Cand

/-- top side: the count -/
def hT (ids : List Nat) (v : Nat) : Nat := win ids v

/-- bottom side, larger is better: 2²² − count for present IDs, 0 for absent ones -/
def hB (ids : List Nat) (v : Nat) : Nat := if win ids v = 0 then 0 else 2 ^ 22 - win ids v

/-- an ID's key: its value, then the earlier ID -/
def idKey (h : Nat → Nat) (v : Nat) : Nat := h v * 1024 + (1023 - v)

/-- the 96 candidates of three blocks -/
def cands (b1 b2 b3 : Nat) : List Nat := block b1 ++ block b2 ++ block b3

/-- the three best blocks by `bkey h`, then the three best of their IDs by `idKey h` -/
def pick (h : Nat → Nat) : Option (Nat × Nat × Nat) :=
  match top3 (bkey h) (List.range 32) with
  | some (b1, b2, b3) => top3 (idKey h) (cands b1 b2 b3)
  | none => none

/-- v35–v52 as a function of the IDs; Part 2 is 0 when the third bottom ID is absent -/
def modelCand (ids : List Nat) : Nat × Nat :=
  (match pick (hT ids) with
   | some (a, b, c) => a * b * c
   | none => 0,
   match pick (hB ids) with
   | some (a, b, c) => if win ids c = 0 then 0 else a * b * c
   | none => 0)

/-! ### The selection -/

theorem bkey_ne (h : Nat → Nat) {b b' : Nat} (hb : b < 32) (hb' : b' < 32) (hne : b ≠ b') :
    bkey h b ≠ bkey h b' := by
  unfold bkey; omega

theorem mem_block_lt {v b : Nat} (hm : v ∈ block b) (hb : b < 32) : v < 1024 := by
  have := mem_block.mp hm; omega

theorem block_nodup (b : Nat) : (block b).Nodup := List.nodup_range' 1 (by decide)

theorem cands_nodup {b1 b2 b3 : Nat} (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3) :
    (cands b1 b2 b3).Nodup := by
  unfold cands
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨block_nodup b1, block_nodup b2, ?_⟩,
    block_nodup b3, ?_⟩
  · intro x hx y hy e; subst e
    have := mem_block.mp hx; have := mem_block.mp hy; omega
  · intro x hx y hy e; subst e
    have := mem_block.mp hy
    rcases List.mem_append.mp hx with hx | hx <;> (have := mem_block.mp hx; omega)

theorem mem_cands {v b1 b2 b3 : Nat} : v ∈ cands b1 b2 b3 ↔ v / 32 = b1 ∨ v / 32 = b2 ∨ v / 32 = b3 := by
  simp only [cands, List.mem_append, mem_block, or_assoc]

/-- The picked IDs carry the three largest keys of the whole window. -/
theorem pick_spec (h : Nat → Nat) :
    ∃ a b c, pick h = some (a, b, c) ∧ a < 1024 ∧ b < 1024 ∧ c < 1024 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ idKey h b ≤ idKey h a ∧ idKey h c ≤ idKey h b ∧
      ∀ w, w < 1024 → w ≠ a → w ≠ b → w ≠ c → idKey h w ≤ idKey h c := by
  -- the three best blocks
  obtain ⟨b1, b2, b3, eB, m1, m2, m3, n12, n13, n23, o21, o32, domB⟩ :=
    top3_spec (bkey h) (List.range 32) List.nodup_range
      ⟨0, 1, 2, List.mem_range.mpr (by decide), List.mem_range.mpr (by decide),
        List.mem_range.mpr (by decide), by decide, by decide, by decide⟩
  have hb1 := List.mem_range.mp m1; have hb2 := List.mem_range.mp m2
  have hb3 := List.mem_range.mp m3
  -- the best three of their 96 IDs
  have c1 : b1 * 32 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inl (by omega))
  have c2 : b2 * 32 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inr (Or.inl (by omega)))
  have c3 : b3 * 32 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inr (Or.inr (by omega)))
  obtain ⟨a, b, c, eC, ma, mb, mc, nab, nac, nbc, oba, ocb, domC⟩ :=
    top3_spec (idKey h) (cands b1 b2 b3) (cands_nodup n12 n13 n23)
      ⟨_, _, _, c1, c2, c3, by omega, by omega, by omega⟩
  have below : ∀ {v}, v ∈ cands b1 b2 b3 → v < 1024 := fun {v} hv => by
    rcases mem_cands.mp hv with e | e | e <;> omega
  refine ⟨a, b, c, ?_, below ma, below mb, below mc, nab, nac, nbc, oba, ocb, ?_⟩
  · unfold pick; rw [eB]; exact eC
  intro w hw wa wb wc
  by_cases hwc : w ∈ cands b1 b2 b3
  · exact domC w hwc wa wb wc
  -- w's block is not among the three: three blocks beat it, so three candidates beat w
  have nb : w / 32 ≠ b1 ∧ w / 32 ≠ b2 ∧ w / 32 ≠ b3 := by
    refine ⟨fun e => hwc (mem_cands.mpr (Or.inl e)), fun e => hwc (mem_cands.mpr (Or.inr (Or.inl e))),
      fun e => hwc (mem_cands.mpr (Or.inr (Or.inr e)))⟩
  have hwb : w / 32 < 32 := by omega
  have le3 := domB (w / 32) (List.mem_range.mpr hwb) nb.1 nb.2.1 nb.2.2
  have s3 := bkey_ne h hwb hb3 nb.2.2
  have s2 := bkey_ne h hwb hb2 nb.2.1
  have s1 := bkey_ne h hwb hb1 nb.1
  obtain ⟨w1, w2, w3, e1, e2, e3, n12', n13', n23', k1, k2, k3⟩ :=
    top3_in_top3_blocks h hw hb1 hb2 hb3 n12 n13 n23 (by omega) (by omega) (by omega)
  have i1 : w1 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inl e1)
  have i2 : w2 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inr (Or.inl e2))
  have i3 : w3 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inr (Or.inr e3))
  -- one of w1, w2, w3 is neither a nor b; its key is at most c's
  have key_le_c : ∀ u, u ∈ cands b1 b2 b3 → u ≠ a → u ≠ b → idKey h u ≤ idKey h c := fun u hu ua ub => by
    by_cases uc : u = c
    · rw [uc]; exact Nat.le_refl _
    · exact domC u hu ua ub uc
  show h w * 1024 + (1023 - w) ≤ h c * 1024 + (1023 - c)
  have ex : ∃ u, (u = w1 ∨ u = w2 ∨ u = w3) ∧ u ≠ a ∧ u ≠ b := by
    by_cases h1 : w1 ≠ a ∧ w1 ≠ b
    · exact ⟨w1, Or.inl rfl, h1⟩
    · by_cases h2 : w2 ≠ a ∧ w2 ≠ b
      · exact ⟨w2, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨w3, Or.inr (Or.inr rfl), by omega, by omega⟩
  obtain ⟨u, hu, ua, ub⟩ := ex
  have mu : u ∈ cands b1 b2 b3 := by rcases hu with rfl | rfl | rfl <;> assumption
  have ku : h w * 1024 + (1023 - w) < h u * 1024 + (1023 - u) := by
    rcases hu with rfl | rfl | rfl <;> assumption
  have kc : idKey h u ≤ idKey h c := key_le_c u mu ua ub
  exact Nat.le_of_lt (Nat.lt_of_lt_of_le ku kc)

/-! ### Top side -/

theorem pick_isTop3 {ids : List Nat} (hbd : Bounded 1000 ids)
    {p q r : Nat} (mp : p ∈ ids) (mq : q ∈ ids) (mr : r ∈ ids)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ a b c, pick (hT ids) = some (a, b, c) ∧ IsTop3 ids a b c := by
  obtain ⟨a, b, c, e, ha, hb, hc, nab, nac, nbc, oba, ocb, dom⟩ := pick_spec (hT ids)
  refine ⟨a, b, c, e, ?_⟩
  have wc : ∀ v, v < 1024 → hT ids v = cnt ids v := fun v hv => win_eq hbd hv
  have key_le : ∀ x y, x < 1024 → y < 1024 → idKey (hT ids) x ≤ idKey (hT ids) y →
      cnt ids x ≤ cnt ids y := fun x y hx hy hk => by
    unfold idKey at hk; rw [wc x hx, wc y hy] at hk; omega
  have cba := key_le b a hb ha oba
  have ccb := key_le c b hc hb ocb
  have domc : ∀ w, w ≠ a → w ≠ b → w ≠ c → cnt ids w ≤ cnt ids c := fun w h1 h2 h3 => by
    by_cases hw : w < 1024
    · exact key_le w c hw hc (dom w hw h1 h2 h3)
    · have : w ∉ ids := fun m => by have := hbd w m; omega
      show List.count w ids ≤ cnt ids c
      rw [List.count_eq_zero_of_not_mem this]; omega
  have cpos : 0 < cnt ids c := by
    refine Classical.byContradiction fun h0 => ?_
    have out : ∃ s, s ∈ ids ∧ s ≠ a ∧ s ≠ b := by
      by_cases h1 : p = a
      · by_cases h2 : q = b
        · exact ⟨r, mr, fun e => hpr (h1.trans e.symm), fun e => hqr (h2.trans e.symm)⟩
        · exact ⟨q, mq, fun e => hpq (h1.trans e.symm), h2⟩
      · by_cases h2 : p = b
        · by_cases h3 : q = a
          · exact ⟨r, mr, fun e => hqr (h3.trans e.symm), fun e => hpr (h2.trans e.symm)⟩
          · exact ⟨q, mq, h3, fun e => hpq (h2.trans e.symm)⟩
        · exact ⟨p, mp, h1, h2⟩
    obtain ⟨s, ms, sa, sb⟩ := out
    have spos : 0 < cnt ids s := List.count_pos_iff.mpr ms
    have sc : s ≠ c := fun e => by rw [e] at spos; omega
    have := domc s sa sb sc
    omega
  refine ⟨nab, nac, nbc, List.count_pos_iff.mp (show 0 < cnt ids a by omega),
    List.count_pos_iff.mp (show 0 < cnt ids b by omega), List.count_pos_iff.mp cpos, ?_⟩
  intro w h1 h2 h3
  have := domc w h1 h2 h3
  omega

/-! ### Bottom side -/

theorem pick_isBot3 {ids : List Nat} (hbd : Bounded 1000 ids) (hl : ids.length < 2 ^ 22)
    {p q r : Nat} (mp : p ∈ ids) (mq : q ∈ ids) (mr : r ∈ ids)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ a b c, pick (hB ids) = some (a, b, c) ∧ IsBot3 ids a b c ∧ win ids c ≠ 0 := by
  obtain ⟨a, b, c, e, ha, hb, hc, nab, nac, nbc, oba, ocb, dom⟩ := pick_spec (hB ids)
  refine ⟨a, b, c, e, ?_⟩
  have wc : ∀ v, v < 1024 → win ids v = cnt ids v := fun v hv => win_eq hbd hv
  have cl : ∀ v, cnt ids v < 2 ^ 22 := fun v => by have := cnt_le_length ids v; omega
  -- present IDs have keys ≥ 1024, absent ones ≤ 1023
  have kp : ∀ x, x < 1024 → 0 < cnt ids x →
      idKey (hB ids) x = (2 ^ 22 - cnt ids x) * 1024 + (1023 - x) := fun x hx h => by
    unfold idKey hB; rw [wc x hx]; simp only [show cnt ids x ≠ 0 by omega, if_false]
  have ka : ∀ x, x < 1024 → cnt ids x = 0 → idKey (hB ids) x ≤ 1023 := fun x hx h => by
    unfold idKey hB; rw [wc x hx, h]; simp
  have big : ∀ x, x < 1024 → 0 < cnt ids x → 1024 ≤ idKey (hB ids) x := fun x hx h => by
    rw [kp x hx h]; have := cl x; omega
  have key_le : ∀ x y, x < 1024 → y < 1024 → 0 < cnt ids x → 0 < cnt ids y →
      idKey (hB ids) x ≤ idKey (hB ids) y → cnt ids y ≤ cnt ids x := fun x y hx hy px py hk => by
    rw [kp x hx px, kp y hy py] at hk; have := cl x; have := cl y; omega
  -- c is present
  have cpos : 0 < cnt ids c := by
    refine Classical.byContradiction fun h0 => ?_
    have kc := ka c hc (by omega)
    have out : ∃ s, s ∈ ids ∧ s ≠ a ∧ s ≠ b := by
      by_cases h1 : p = a
      · by_cases h2 : q = b
        · exact ⟨r, mr, fun e => hpr (h1.trans e.symm), fun e => hqr (h2.trans e.symm)⟩
        · exact ⟨q, mq, fun e => hpq (h1.trans e.symm), h2⟩
      · by_cases h2 : p = b
        · by_cases h3 : q = a
          · exact ⟨r, mr, fun e => hqr (h3.trans e.symm), fun e => hpr (h2.trans e.symm)⟩
          · exact ⟨q, mq, h3, fun e => hpq (h2.trans e.symm)⟩
        · exact ⟨p, mp, h1, h2⟩
    obtain ⟨t, mt, ta, tb⟩ := out
    have ht := hbd t mt
    have tpos : 0 < cnt ids t := List.count_pos_iff.mpr mt
    have tc : t ≠ c := fun e => by rw [e] at tpos; omega
    have := dom t (by omega) ta tb tc
    have := big t (by omega) tpos
    omega
  have bpos : 0 < cnt ids b := by
    refine Classical.byContradiction fun h0 => ?_
    have := ka b hb (by omega); have := big c hc cpos; omega
  have apos : 0 < cnt ids a := by
    refine Classical.byContradiction fun h0 => ?_
    have := ka a ha (by omega); have := big b hb bpos; omega
  have cba := key_le b a hb ha bpos apos oba
  have ccb := key_le c b hc hb cpos bpos ocb
  refine ⟨⟨nab, nac, nbc, List.count_pos_iff.mp apos, List.count_pos_iff.mp bpos,
    List.count_pos_iff.mp cpos, ?_⟩, by rw [wc c hc]; omega⟩
  intro v mv h1 h2 h3
  have hv := hbd v mv
  have vpos : 0 < cnt ids v := List.count_pos_iff.mpr mv
  have := key_le v c (by omega) hc vpos cpos (dom v (by omega) h1 h2 h3)
  omega

/-! ### The whole model -/

theorem modelCand_spec {ids : List Nat} (hbd : Bounded 1000 ids) (hl : ids.length < 2 ^ 22)
    {p q r : Nat} (mp : p ∈ ids) (mq : q ∈ ids) (mr : r ∈ ids)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (∃ a b c, IsTop3 ids a b c ∧ (modelCand ids).1 = a * b * c) ∧
    (∃ a b c, IsBot3 ids a b c ∧ (modelCand ids).2 = a * b * c) := by
  obtain ⟨a, b, c, e1, h1⟩ := pick_isTop3 hbd mp mq mr hpq hpr hqr
  obtain ⟨d, f, g, e2, h2, hg⟩ := pick_isBot3 hbd hl mp mq mr hpq hpr hqr
  refine ⟨⟨a, b, c, h1, ?_⟩, ⟨d, f, g, h2, ?_⟩⟩
  · simp only [modelCand, e1]
  · simp only [modelCand, e2, if_neg hg]

theorem modelCand_input : modelCand input = (51261734, 317759715) := by
  have hl : input.length < 2 ^ 22 := by rw [input_length]; decide
  have s := input_strict
  obtain ⟨⟨a, b, c, ht, e1⟩, ⟨d, e, f, hb', e2⟩⟩ :=
    modelCand_spec input_bounded hl s.mem_a s.mem_b s.mem_c s.ne_ab s.ne_ac s.ne_bc
  rw [Prod.ext_iff]; exact ⟨e1.trans (input_answer a b c ht), e2.trans (input_answer2 d e f hb')⟩

/-! ### The merge networks compute the picked keys

`Cand.rep_spec` says what a network output means (order statistics of the key list); with
distinct keys this pins the output down to the keys of the picked triple. So the C selection
(lane-wise trees, then `lanes8`) returns exactly the keys of `pick`. -/

theorem geL_cons' (x : Nat) (X : List Nat) (t : Nat) : geL (x :: X) t = ind t x + geL X t := by
  simp [geL]

theorem geL_erase (f : Nat → Nat) (t : Nat) : ∀ {l : List Nat} {a : Nat}, a ∈ l →
    geL (l.map f) t = ind t (f a) + geL ((l.erase a).map f) t
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    by_cases hx : x = a
    · subst hx; rw [List.erase_cons_head]; simp only [List.map_cons, geL_cons']
    · have ha : a ∈ xs := by
        rcases List.mem_cons.mp h with e | e
        · exact absurd e.symm hx
        · exact e
      rw [List.erase_cons_tail (by simpa using hx)]
      simp only [List.map_cons, geL_cons']
      rw [geL_erase f t ha]; omega

theorem geL_small (t : Nat) : ∀ L : List Nat, (∀ v ∈ L, v < t) → geL L t = 0
  | [], _ => by simp [geL]
  | x :: xs, h => by
    rw [geL_cons', geL_small t xs (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    have := h x (List.mem_cons_self ..); unfold ind; omega

/-- A representation of a key list whose top three are f a > f b > f c (all others below f c)
is exactly (f a, f b, f c). -/
theorem rep_eq_of_dom {x : Tri} {K l : List Nat} {f : Nat → Nat} (hx : Rep x K)
    (hK : ∀ t, geL K t = geL (l.map f) t) (hnd : l.Nodup) {a b c : Nat}
    (ma : a ∈ l) (mb : b ∈ l) (mc : c ∈ l) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c)
    (oba : f b < f a) (ocb : f c < f b) (c1 : 1 ≤ f c)
    (dom : ∀ v ∈ l, v ≠ a → v ≠ b → v ≠ c → f v < f c) : x = (f a, f b, f c) := by
  have mb' : b ∈ l.erase a := (hnd.mem_erase_iff).mpr ⟨fun e => nab e.symm, mb⟩
  have mc' : c ∈ (l.erase a).erase b :=
    ((hnd.erase a).mem_erase_iff).mpr ⟨fun e => nbc e.symm, (hnd.mem_erase_iff).mpr ⟨fun e => nac e.symm, mc⟩⟩
  have rest : ∀ v ∈ (((l.erase a).erase b).erase c).map f, v < f c := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have h3 := (((hnd.erase a).erase b).mem_erase_iff).mp hu
    have h2 := ((hnd.erase a).mem_erase_iff).mp h3.2
    have h1 := (hnd.mem_erase_iff).mp h2.2
    exact dom u h1.2 h1.1 h2.1 h3.1
  have split : ∀ t, geL (l.map f) t = ind t (f a) + ind t (f b) + ind t (f c) +
      geL ((((l.erase a).erase b).erase c).map f) t := fun t => by
    rw [geL_erase f t ma, geL_erase f t mb', geL_erase f t mc']; omega
  have above : ∀ t, f c < t → geL ((((l.erase a).erase b).erase c).map f) t = 0 := fun t ht =>
    geL_small t _ (fun v hv => by have := rest v hv; omega)
  have S := fun t (ht : 1 ≤ t) => rep_spec hx ht
  obtain ⟨x1, x2, x3⟩ := x
  simp only at S
  have A1 := (S (f a) (by omega)).1; have A2 := (S (f a + 1) (by omega)).1
  have B1 := (S (f b) (by omega)).2.1; have B2 := (S (f b + 1) (by omega)).2.1
  have C1 := (S (f c) (by omega)).2.2; have C2 := (S (f c + 1) (by omega)).2.2
  rw [hK, split] at A1 A2 B1 B2 C1 C2
  rw [above (f a + 1) (by omega)] at A2
  rw [above (f b + 1) (by omega)] at B2
  rw [above (f c + 1) (by omega)] at C2
  unfold ind at A1 A2 B1 B2 C1 C2
  have e1 : x1 = f a := by omega
  have e2 : x2 = f b := by omega
  have e3 : x3 = f c := by omega
  rw [e1, e2, e3]

theorem idKey_inj (h : Nat → Nat) {v w : Nat} (hv : v < 1024) (hw : w < 1024)
    (e : idKey h v = idKey h w) : v = w := by
  unfold idKey at e; omega

/-- The network output over the 96 candidate keys (shifted by 1 so that 0 stays padding)
is exactly the picked triple's keys. -/
theorem network_eq_pick (h : Nat → Nat) {b1 b2 b3 a b c : Nat}
    (eB : top3 (bkey h) (List.range 32) = some (b1, b2, b3))
    (eC : top3 (idKey h) (cands b1 b2 b3) = some (a, b, c))
    {x : Tri} {K : List Nat} (hx : Rep x K)
    (hK : ∀ t, geL K t = geL ((cands b1 b2 b3).map (fun v => idKey h v + 1)) t) :
    x = (idKey h a + 1, idKey h b + 1, idKey h c + 1) := by
  obtain ⟨b1', b2', b3', eB', m1, m2, m3, n12, n13, n23, -, -, -⟩ :=
    top3_spec (bkey h) (List.range 32) List.nodup_range
      ⟨0, 1, 2, List.mem_range.mpr (by decide), List.mem_range.mpr (by decide),
        List.mem_range.mpr (by decide), by decide, by decide, by decide⟩
  rw [eB] at eB'; injection eB' with eB'; injection eB' with e1 eB'; injection eB' with e2 e3
  subst e1 e2 e3
  have hb1 := List.mem_range.mp m1; have hb2 := List.mem_range.mp m2
  have hb3 := List.mem_range.mp m3
  have c1 : b1 * 32 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inl (by omega))
  have c2 : b2 * 32 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inr (Or.inl (by omega)))
  have c3 : b3 * 32 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inr (Or.inr (by omega)))
  have hnd := cands_nodup n12 n13 n23
  obtain ⟨a', b', c', eC', ma, mb, mc, nab, nac, nbc, oba, ocb, domC⟩ :=
    top3_spec (idKey h) (cands b1 b2 b3) hnd ⟨_, _, _, c1, c2, c3, by omega, by omega, by omega⟩
  rw [eC] at eC'; injection eC' with eC'; injection eC' with e1 eC'; injection eC' with e2 e3
  subst e1 e2 e3
  have below : ∀ {v}, v ∈ cands b1 b2 b3 → v < 1024 := fun {v} hv => by
    rcases mem_cands.mp hv with e | e | e <;> omega
  have lt_of_le_ne : ∀ {v w}, v ∈ cands b1 b2 b3 → w ∈ cands b1 b2 b3 → v ≠ w →
      idKey h v ≤ idKey h w → idKey h v < idKey h w := fun {v w} hv hw hne hle =>
    Nat.lt_of_le_of_ne hle (fun e => hne (idKey_inj h (below hv) (below hw) e))
  exact rep_eq_of_dom (f := fun v => idKey h v + 1) hx hK hnd ma mb mc nab nac nbc
    (by have := lt_of_le_ne mb ma (Ne.symm nab) oba; simp only; omega)
    (by have := lt_of_le_ne mc mb (Ne.symm nbc) ocb; simp only; omega)
    (by simp only; omega)
    (fun v hv va vb vc => by
      have := lt_of_le_ne hv mc vc (domC v hv va vb vc); simp only; omega)

/-! ### The threshold shortcut (v53–v55)

Stage 1 gives t = the third block's best value. If at most two candidates exceed t, the picked
triple is: every candidate above t, then the earliest candidates at t (`pick_threshold`). -/

/-- how many list elements have a larger key -/
def rank (h : Nat → Nat) (l : List Nat) (v : Nat) : Nat := l.countP (fun u => decide (idKey h v < idKey h u))

theorem idKey_lt_iff (h : Nat → Nat) {u v : Nat} (hu : u < 1024) (hv : v < 1024) :
    idKey h v < idKey h u ↔ h v < h u ∨ (h u = h v ∧ u < v) := by
  unfold idKey; omega

theorem countP_or_disj {l : List Nat} (p q : Nat → Bool) (hd : ∀ x ∈ l, ¬(p x = true ∧ q x = true)) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hd x (List.mem_cons_self ..)
    rw [List.countP_cons, List.countP_cons, List.countP_cons,
      ih (fun y hy => hd y (List.mem_cons_of_mem _ hy))]
    cases hp : p x <;> cases hq : q x <;> simp only [hp, hq] at hx ⊢ <;> simp at hx ⊢ <;> omega

theorem rank_eq (h : Nat → Nat) {l : List Nat} (hl : ∀ u ∈ l, u < 1024) {v : Nat} (hv : v < 1024) :
    rank h l v = l.countP (fun u => decide (h v < h u)) +
      l.countP (fun u => decide (h u = h v ∧ u < v)) := by
  unfold rank
  rw [← countP_or_disj]
  · apply List.countP_congr
    intro u hu
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact idKey_lt_iff h (hl u hu) hv
  · intro u _ hpq
    simp only [decide_eq_true_eq] at hpq
    omega

/-- The threshold rule on ranks: if at least three elements reach t and at most two exceed it,
an element has fewer than three larger keys exactly when it exceeds t, or equals t and
(elements above t) + (elements at t before it) < 3. -/
theorem thresh_rank (h : Nat → Nat) {l : List Nat} (hl : ∀ u ∈ l, u < 1024) {t : Nat}
    (h3 : 3 ≤ l.countP (fun u => decide (t ≤ h u)))
    (h2 : l.countP (fun u => decide (t < h u)) ≤ 2) {v : Nat} (hv : v < 1024) :
    rank h l v < 3 ↔ (t < h v ∨ (h v = t ∧
      l.countP (fun u => decide (t < h u)) + l.countP (fun u => decide (h u = t ∧ u < v)) < 3)) := by
  rcases Nat.lt_trichotomy t (h v) with hlt | heq | hgt
  · have : rank h l v ≤ l.countP (fun u => decide (t < h u)) := by
      unfold rank; apply List.countP_mono_left; intro u hu hk
      simp only [decide_eq_true_eq] at hk ⊢
      have := (idKey_lt_iff h (hl u hu) hv).mp hk; omega
    exact ⟨fun _ => Or.inl hlt, fun _ => by omega⟩
  · rw [rank_eq h hl hv, ← heq]
    exact ⟨fun hr => Or.inr ⟨rfl, hr⟩, fun hr => by rcases hr with hr | ⟨_, hr⟩ <;> omega⟩
  · have : l.countP (fun u => decide (t ≤ h u)) ≤ rank h l v := by
      unfold rank; apply List.countP_mono_left; intro u hu hk
      simp only [decide_eq_true_eq] at hk ⊢
      exact (idKey_lt_iff h (hl u hu) hv).mpr (Or.inl (by omega))
    exact ⟨fun hr => by omega, fun hr => by rcases hr with hr | ⟨hr, _⟩ <;> omega⟩

theorem countP_eq_le_one {l : List Nat} (hnd : l.Nodup) (a : Nat) :
    l.countP (fun u => decide (u = a)) ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.countP_cons]
    by_cases e : x = a
    · subst e
      have : xs.countP (fun u => decide (u = x)) = 0 :=
        List.countP_eq_zero.mpr (fun u hu hk => by
          simp only [decide_eq_true_eq] at hk; subst hk; exact hx hu)
      simp [this]
    · have := ih hxs; simp [e]; omega

theorem countP_eq_pos {l : List Nat} {a : Nat} (ha : a ∈ l) : 1 ≤ l.countP (fun u => decide (u = a)) :=
  List.countP_pos_iff.mpr ⟨a, ha, by simp⟩

/-- three distinct members are counted three times -/
theorem countP_three {l : List Nat} {p : Nat → Bool} {a b c : Nat} (ma : a ∈ l) (mb : b ∈ l) (mc : c ∈ l)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) (pa : p a = true) (pb : p b = true) (pc : p c = true) :
    3 ≤ l.countP p := by
  have e1 : l.countP (fun u => decide (u = a) || decide (u = b)) =
      l.countP (fun u => decide (u = a)) + l.countP (fun u => decide (u = b)) :=
    countP_or_disj _ _ (fun x _ hx => by simp only [decide_eq_true_eq] at hx; omega)
  have e2 : l.countP (fun u => (decide (u = a) || decide (u = b)) || decide (u = c)) =
      l.countP (fun u => decide (u = a) || decide (u = b)) + l.countP (fun u => decide (u = c)) :=
    countP_or_disj _ _ (fun x _ hx => by simp only [Bool.or_eq_true, decide_eq_true_eq] at hx; omega)
  have hle : l.countP (fun u => (decide (u = a) || decide (u = b)) || decide (u = c)) ≤ l.countP p :=
    List.countP_mono_left (fun x _ hx => by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with (rfl | rfl) | rfl <;> assumption)
  have := countP_eq_pos ma; have := countP_eq_pos mb; have := countP_eq_pos mc
  omega

/-- membership in a top triple with distinct keys is "fewer than three larger keys" -/
theorem mem_iff_rank (h : Nat → Nat) {l : List Nat} (hnd : l.Nodup) (hl : ∀ u ∈ l, u < 1024)
    {a b c : Nat} (ma : a ∈ l) (mb : b ∈ l) (mc : c ∈ l) (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c)
    (oba : idKey h b ≤ idKey h a) (ocb : idKey h c ≤ idKey h b)
    (dom : ∀ v ∈ l, v ≠ a → v ≠ b → v ≠ c → idKey h v ≤ idKey h c) {v : Nat} (mv : v ∈ l) :
    (v = a ∨ v = b ∨ v = c) ↔ rank h l v < 3 := by
  have inj : ∀ {x y}, x ∈ l → y ∈ l → x ≠ y → idKey h x ≠ idKey h y := fun hx hy hne e =>
    hne (idKey_inj h (hl _ hx) (hl _ hy) e)
  have sba := Nat.lt_of_le_of_ne oba (inj mb ma (Ne.symm nab))
  have scb := Nat.lt_of_le_of_ne ocb (inj mc mb (Ne.symm nbc))
  constructor
  · intro hv
    have le2 : rank h l v ≤ l.countP (fun u => decide (u = a) || decide (u = b)) := by
      unfold rank; apply List.countP_mono_left; intro u hu hk
      simp only [decide_eq_true_eq, Bool.or_eq_true] at hk ⊢
      by_cases ua : u = a; · exact Or.inl ua
      by_cases ub : u = b; · exact Or.inr ub
      exfalso
      have hu_le : idKey h u ≤ idKey h c := by
        by_cases uc : u = c
        · rw [uc]; exact Nat.le_refl _
        · exact dom u hu ua ub uc
      rcases hv with rfl | rfl | rfl
      · omega
      · omega
      · have : u ≠ v := fun e => by rw [e] at hk; omega
        exact absurd (Nat.lt_of_lt_of_le hk hu_le) (Nat.lt_irrefl _)
    have e : l.countP (fun u => decide (u = a) || decide (u = b)) =
        l.countP (fun u => decide (u = a)) + l.countP (fun u => decide (u = b)) :=
      countP_or_disj _ _ (fun x _ hx => by simp only [decide_eq_true_eq] at hx; omega)
    have := countP_eq_le_one hnd a; have := countP_eq_le_one hnd b
    omega
  · intro hr
    refine Classical.byContradiction fun hn => ?_
    simp only [not_or] at hn
    obtain ⟨va, vb, vc⟩ := hn
    have svc := Nat.lt_of_le_of_ne (dom v mv va vb vc) (inj mv mc vc)
    have : 3 ≤ rank h l v := countP_three ma mb mc nab nac nbc
      (by simp only [decide_eq_true_eq]; omega) (by simp only [decide_eq_true_eq]; omega)
      (by simp only [decide_eq_true_eq]; omega)
    omega

/-- The shortcut returns the picked triple: with t the third block's best value (each of the
three blocks attains a value of at least t, so at least three candidates reach it), whenever at
most two candidates exceed t, a candidate is picked exactly when it exceeds t, or
equals t and (candidates above t) + (candidates at t before it) < 3. -/
theorem pick_threshold (h : Nat → Nat) {b1 b2 b3 a b c : Nat}
    (eB : top3 (bkey h) (List.range 32) = some (b1, b2, b3))
    (eC : top3 (idKey h) (cands b1 b2 b3) = some (a, b, c))
    (h2 : (cands b1 b2 b3).countP (fun u => decide (lmax h (block b3) < h u)) ≤ 2)
    {v : Nat} (mv : v ∈ cands b1 b2 b3) :
    (v = a ∨ v = b ∨ v = c) ↔
      (lmax h (block b3) < h v ∨ (h v = lmax h (block b3) ∧
        (cands b1 b2 b3).countP (fun u => decide (lmax h (block b3) < h u)) +
        (cands b1 b2 b3).countP (fun u => decide (h u = lmax h (block b3) ∧ u < v)) < 3)) := by
  obtain ⟨b1', b2', b3', eB', m1, m2, m3, n12, n13, n23, o21, o32, -⟩ :=
    top3_spec (bkey h) (List.range 32) List.nodup_range
      ⟨0, 1, 2, List.mem_range.mpr (by decide), List.mem_range.mpr (by decide),
        List.mem_range.mpr (by decide), by decide, by decide, by decide⟩
  rw [eB] at eB'; injection eB' with eB'; injection eB' with e1 eB'; injection eB' with e2 e3
  subst e1 e2 e3
  have hb1 := List.mem_range.mp m1; have hb2 := List.mem_range.mp m2
  have hb3 := List.mem_range.mp m3
  have c1 : b1 * 32 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inl (by omega))
  have c2 : b2 * 32 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inr (Or.inl (by omega)))
  have c3 : b3 * 32 ∈ cands b1 b2 b3 := mem_cands.mpr (Or.inr (Or.inr (by omega)))
  have hnd := cands_nodup n12 n13 n23
  obtain ⟨a', b', c', eC', ma, mb, mc, nab, nac, nbc, oba, ocb, domC⟩ :=
    top3_spec (idKey h) (cands b1 b2 b3) hnd ⟨_, _, _, c1, c2, c3, by omega, by omega, by omega⟩
  rw [eC] at eC'; injection eC' with eC'; injection eC' with e1 eC'; injection eC' with e2 e3
  subst e1 e2 e3
  have below : ∀ u ∈ cands b1 b2 b3, u < 1024 := fun u hu => by
    rcases mem_cands.mp hu with e | e | e <;> omega
  -- the three block maxima are three candidates reaching t
  obtain ⟨w1, hw1, ew1⟩ := lmax_attained h (block b1) (block_ne_nil b1)
  obtain ⟨w2, hw2, ew2⟩ := lmax_attained h (block b2) (block_ne_nil b2)
  obtain ⟨w3, hw3, ew3⟩ := lmax_attained h (block b3) (block_ne_nil b3)
  have q1 := mem_block.mp hw1; have q2 := mem_block.mp hw2; have q3 := mem_block.mp hw3
  simp only [bkey] at o21 o32
  have h3 : 3 ≤ (cands b1 b2 b3).countP (fun u => decide (lmax h (block b3) ≤ h u)) :=
    countP_three (mem_cands.mpr (Or.inl q1)) (mem_cands.mpr (Or.inr (Or.inl q2)))
      (mem_cands.mpr (Or.inr (Or.inr q3)))
      (fun e => n12 (by rw [← q1, ← q2, e])) (fun e => n13 (by rw [← q1, ← q3, e]))
      (fun e => n23 (by rw [← q2, ← q3, e]))
      (by simp only [decide_eq_true_eq]; omega) (by simp only [decide_eq_true_eq]; omega)
      (by simp only [decide_eq_true_eq]; omega)
  rw [mem_iff_rank h hnd below ma mb mc nab nac nbc oba ocb domC mv]
  exact thresh_rank h below h3 h2 (below v mv)

end Day01.CandModel
