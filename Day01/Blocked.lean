/-
Day 1, run 5: the v29 algorithm of `day01_tricks.c`, modelled and proved correct.
AI-assisted (Claude), human review required. Kernel-checked, standard axioms only.

The model follows the C code's structure, not its vector instructions:

* counting  (`win`)     : every record's raw dot 100·b0 + 10·b1 + b2 (no bias, no mask) indexes
                          one table; for a valid record it is 5328 + ID (`rawDot_eq`), so the
                          window at 5328 holds exactly the counts (`win_eq`).
* summaries (`bt0`)     : one masked maximum per block of 32 IDs (`summaries16s`).
* selection (`select3`) : three rounds; each takes the largest block summary, decodes its ID from
                          the key, and re-summarises only that block below the key just taken
                          (`select16s`: `top16s` with `key < g`).
* top side              : keys `topKey c v` (`Day01.Pack`); bottom side: the complement
                          2³² − `botKey c v`, i.e. the C code's masked minimum read backwards
                          (`minAbove_comp`). An absent ID's bottom key is 2³² − 1024 + v, a
                          present one's is below that (`bot_absent_split`).

Results
* `round_spec`   : one round returns the largest key below the previous one and restores the
                   block invariant (keys distinct, nothing strictly between).
* `select3_spec` : three rounds give three distinct IDs with the three largest keys, every other
                   ID's key being smaller.
* `top_isTop3`, `bot_isBot3` : with the count keys these are `IsTop3` / `IsBot3` triples
                   whenever the input has three distinct IDs.
* `model_spec`   : the whole model returns products of an `IsTop3` and an `IsBot3` triple.
* `model_input`  : on the puzzle input it returns (51261734, 317759715).

The C code is not derived from this model by a tool; the correspondence is by construction and is
backed by the randomized and large-input self-tests in `day01_tricks.c`. The 16-bit key encoding
used by v29 is shown equal to `topKey` / order-equivalent to `botKey` in `Day01.Pack16`.
-/
import Day01.Pack
import Day01.Pack16
import Day01.Algo
import Day01.Roofline
import Day01.Part2
import Day01.Input
import Day01.Part2Input

namespace Day01.Blocked
open Day01.Pack

/-! ### Masked maxima -/

/-- the largest `key v` below `g` over a list, or 0 (`max(m, key & (key < g))` in the C code) -/
def maxBelow (key : Nat → Nat) (g : Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => if key v < g then max (key v) (maxBelow key g vs) else maxBelow key g vs

theorem maxBelow_append (key : Nat → Nat) (g : Nat) (l₁ l₂ : List Nat) :
    maxBelow key g (l₁ ++ l₂) = max (maxBelow key g l₁) (maxBelow key g l₂) := by
  induction l₁ with
  | nil => simp [maxBelow]
  | cons v vs ih =>
    simp only [List.cons_append, maxBelow]
    split <;> rw [ih] <;> omega

theorem le_maxBelow (key : Nat → Nat) (g : Nat) (l : List Nat) :
    ∀ v, v ∈ l → key v < g → key v ≤ maxBelow key g l := by
  induction l with
  | nil => intro v h; simp at h
  | cons w ws ih =>
    intro v h hk
    simp only [maxBelow]
    rcases List.mem_cons.mp h with rfl | h'
    · simp only [hk, if_true]; omega
    · have := ih v h' hk
      split <;> omega

theorem maxBelow_lt (key : Nat → Nat) {g : Nat} (hg : 0 < g) (l : List Nat) :
    maxBelow key g l < g := by
  induction l with
  | nil => exact hg
  | cons v vs ih => simp only [maxBelow]; split <;> omega

theorem maxBelow_spec (key : Nat → Nat) (g : Nat) (l : List Nat) :
    maxBelow key g l = 0 ∨ ∃ v ∈ l, key v = maxBelow key g l ∧ key v < g := by
  induction l with
  | nil => exact Or.inl rfl
  | cons v vs ih =>
    simp only [maxBelow]
    by_cases hk : key v < g
    · simp only [hk, if_true]
      by_cases hle : maxBelow key g vs ≤ key v
      · exact Or.inr ⟨v, by simp, by omega, hk⟩
      · rcases ih with h | ⟨w, hw, hkw, hlt⟩
        · omega
        · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, by omega, hlt⟩
    · simp only [hk, if_false]
      rcases ih with h | ⟨w, hw, hkw, hlt⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hkw, hlt⟩

theorem maxBelow_congr (key : Nat → Nat) (g g' : Nat) (l : List Nat)
    (h : ∀ v ∈ l, (key v < g ↔ key v < g')) : maxBelow key g l = maxBelow key g' l := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    simp only [maxBelow]
    have hv := h v (by simp)
    rw [ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    by_cases hk : key v < g
    · simp [hk, hv.mp hk]
    · have : ¬ key v < g' := fun h' => hk (hv.mpr h')
      simp [hk, this]

/-! ### Blocks of 32 IDs -/

def block (b : Nat) : List Nat := List.range' (b * 32) 32

theorem mem_block {b v : Nat} : v ∈ block b ↔ v / 32 = b := by
  simp only [block, List.mem_range'_1]
  omega

def blocks : List Nat → List Nat
  | [] => []
  | b :: bs => block b ++ blocks bs

theorem mem_blocks {v : Nat} : ∀ bs : List Nat, v ∈ blocks bs ↔ v / 32 ∈ bs
  | [] => by simp [blocks]
  | b :: bs => by
    simp only [blocks, List.mem_append, mem_block, mem_blocks bs, List.mem_cons]

/-- the 1024-ID window, as 32 blocks -/
def univ : List Nat := blocks (List.range 32)

theorem mem_univ {v : Nat} : v ∈ univ ↔ v < 1024 := by
  rw [univ, mem_blocks, List.mem_range]; omega

/-- maximum of the block summaries -/
def gmax (bt : Nat → Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => max (bt b) (gmax bt bs)

theorem gmax_eq (key : Nat → Nat) (g : Nat) (bt : Nat → Nat) :
    ∀ bs : List Nat, (∀ b ∈ bs, bt b = maxBelow key g (block b)) →
      gmax bt bs = maxBelow key g (blocks bs)
  | [], _ => by simp [gmax, blocks, maxBelow]
  | b :: bs, h => by
    simp only [gmax, blocks, maxBelow_append]
    rw [h b (by simp), gmax_eq key g bt bs (fun b' hb' => h b' (List.mem_cons_of_mem _ hb'))]

/-! ### Rounds -/

def upd (f : Nat → Nat) (b x : Nat) : Nat → Nat := fun b' => if b' = b then x else f b'

/-- every block summary is the masked maximum of its block below `g` -/
def Inv (key : Nat → Nat) (bt : Nat → Nat) (g : Nat) : Prop :=
  ∀ b, b < 32 → bt b = maxBelow key g (block b)

/-- one selection round: the largest summary, and its block re-summarised below it -/
def round (key dec : Nat → Nat) (bt : Nat → Nat) : Nat × (Nat → Nat) :=
  (gmax bt (List.range 32),
   upd bt (dec (gmax bt (List.range 32)) / 32)
     (maxBelow key (gmax bt (List.range 32)) (block (dec (gmax bt (List.range 32)) / 32))))

/-- `dec` reads the ID back from a key on the window -/
def Decodes (key dec : Nat → Nat) : Prop := ∀ v, v < 1024 → dec (key v) = v

theorem Decodes.inj {key dec : Nat → Nat} (K : Decodes key dec) {v w : Nat} (hv : v < 1024)
    (hw : w < 1024) (h : key v = key w) : v = w := by
  rw [← K v hv, ← K w hw, h]

theorem round_spec {key dec : Nat → Nat} (K : Decodes key dec) {bt : Nat → Nat} {g : Nat}
    (hI : Inv key bt g) (hg : 0 < g) (hpos : 0 < maxBelow key g univ) :
    (round key dec bt).1 = maxBelow key g univ ∧
      Inv key (round key dec bt).2 (maxBelow key g univ) := by
  have hgm : gmax bt (List.range 32) = maxBelow key g univ :=
    gmax_eq key g bt _ (fun b hb => hI b (List.mem_range.mp hb))
  obtain ⟨v0, hv0, hk0, _⟩ := (maxBelow_spec key g univ).resolve_left (by omega)
  have hv0' : v0 < 1024 := mem_univ.mp hv0
  have hdec : dec (maxBelow key g univ) = v0 := by rw [← hk0]; exact K v0 hv0'
  have hMg : maxBelow key g univ < g := maxBelow_lt key hg univ
  refine ⟨by simp [round, hgm], ?_⟩
  intro b hb
  simp only [round, hgm, hdec, upd]
  by_cases hbe : b = v0 / 32
  · simp [hbe]
  · simp only [hbe, if_false]
    rw [hI b hb]
    apply maxBelow_congr
    intro v hv
    have hvb : v / 32 = b := mem_block.mp hv
    have hvu : v ∈ univ := mem_univ.mpr (by omega)
    constructor
    · intro h
      have hle := le_maxBelow key g univ v hvu h
      have hne : key v ≠ maxBelow key g univ := by
        intro e
        have := K.inj (by omega) hv0' (e.trans hk0.symm)
        subst this; exact hbe hvb.symm
      omega
    · intro h; omega

/-! ### Three rounds -/

def bt0 (key : Nat → Nat) (T : Nat) : Nat → Nat := fun b => maxBelow key T (block b)

/-- the three keys taken, in order -/
def keys3 (key dec : Nat → Nat) (T : Nat) : Nat × Nat × Nat :=
  ((round key dec (bt0 key T)).1,
   (round key dec (round key dec (bt0 key T)).2).1,
   (round key dec (round key dec (round key dec (bt0 key T)).2).2).1)

/-- the three IDs chosen -/
def select3 (key dec : Nat → Nat) (T : Nat) : Nat × Nat × Nat :=
  (dec (keys3 key dec T).1, dec (keys3 key dec T).2.1, dec (keys3 key dec T).2.2)

/-- `M` is a key of the window below `g`, and the largest such -/
theorem attained {key dec : Nat → Nat} (K : Decodes key dec) {g : Nat}
    (hpos : 0 < maxBelow key g univ) :
    dec (maxBelow key g univ) < 1024 ∧ key (dec (maxBelow key g univ)) = maxBelow key g univ := by
  obtain ⟨v0, hv0, hk0, _⟩ := (maxBelow_spec key g univ).resolve_left (by omega)
  have hv0' : v0 < 1024 := mem_univ.mp hv0
  rw [← hk0, K v0 hv0']
  exact ⟨hv0', rfl⟩

theorem select3_spec {key dec : Nat → Nat} (K : Decodes key dec) {T : Nat}
    (hT : ∀ v, v < 1024 → key v < T)
    {p q r : Nat} (hp : p < 1024) (hq : q < 1024) (hr : r < 1024)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (kp : 0 < key p) (kq : 0 < key q) (kr : 0 < key r) :
    let s := select3 key dec T
    s.1 < 1024 ∧ s.2.1 < 1024 ∧ s.2.2 < 1024 ∧
    key s.2.1 < key s.1 ∧ key s.2.2 < key s.2.1 ∧
    ∀ w, w < 1024 → w ≠ s.1 → w ≠ s.2.1 → w ≠ s.2.2 → key w < key s.2.2 := by
  intro s
  -- round 1
  have hT0 : 0 < T := by have := hT p hp; omega
  have I0 : Inv key (bt0 key T) T := fun b _ => rfl
  have M1pos : 0 < maxBelow key T univ :=
    Nat.lt_of_lt_of_le kp (le_maxBelow key T univ p (mem_univ.mpr hp) (hT p hp))
  obtain ⟨e1, I1⟩ := round_spec K I0 hT0 M1pos
  generalize hg1 : maxBelow key T univ = g1 at M1pos e1 I1
  generalize hR1 : round key dec (bt0 key T) = R1 at e1 I1
  obtain ⟨a1, ka⟩ := attained K (g := T) (by omega)
  rw [hg1] at a1 ka
  -- every key of the window is ≤ g1
  have le1 : ∀ w, w < 1024 → key w ≤ g1 := fun w hw => by
    rw [← hg1]; exact le_maxBelow key T univ w (mem_univ.mpr hw) (hT w hw)
  -- round 2
  have ex2 : ∃ w, w < 1024 ∧ 0 < key w ∧ key w ≠ g1 := by
    by_cases h : key p = g1
    · refine ⟨q, hq, kq, fun e => hpq (K.inj hp hq (h.trans e.symm))⟩
    · exact ⟨p, hp, kp, h⟩
  obtain ⟨w2, hw2, kw2, nw2⟩ := ex2
  have M2pos : 0 < maxBelow key g1 univ :=
    Nat.lt_of_lt_of_le kw2 (le_maxBelow key g1 univ w2 (mem_univ.mpr hw2)
      (by have := le1 w2 hw2; omega))
  obtain ⟨e2, I2⟩ := round_spec K I1 M1pos M2pos
  generalize hg2 : maxBelow key g1 univ = g2 at M2pos e2 I2
  generalize hR2 : round key dec R1.2 = R2 at e2 I2
  obtain ⟨a2, kb⟩ := attained K (g := g1) (by omega)
  rw [hg2] at a2 kb
  have g21 : g2 < g1 := by rw [← hg2]; exact maxBelow_lt key M1pos univ
  have le2 : ∀ w, w < 1024 → key w ≠ g1 → key w ≤ g2 := fun w hw hne => by
    rw [← hg2]; exact le_maxBelow key g1 univ w (mem_univ.mpr hw) (by have := le1 w hw; omega)
  -- round 3
  have ex3 : ∃ w, w < 1024 ∧ 0 < key w ∧ key w ≠ g1 ∧ key w ≠ g2 := by
    by_cases h1 : key p = g1
    · by_cases h2 : key q = g2
      · refine ⟨r, hr, kr, fun e => hpr (K.inj hp hr (h1.trans e.symm)),
          fun e => hqr (K.inj hq hr (h2.trans e.symm))⟩
      · exact ⟨q, hq, kq, fun e => hpq (K.inj hp hq (h1.trans e.symm)), h2⟩
    · by_cases h2 : key p = g2
      · by_cases h3 : key q = g1
        · refine ⟨r, hr, kr, fun e => hqr (K.inj hq hr (h3.trans e.symm)),
            fun e => hpr (K.inj hp hr (h2.trans e.symm))⟩
        · exact ⟨q, hq, kq, h3, fun e => hpq (K.inj hp hq (h2.trans e.symm))⟩
      · exact ⟨p, hp, kp, h1, h2⟩
  obtain ⟨w3, hw3, kw3, nw31, nw32⟩ := ex3
  have M3pos : 0 < maxBelow key g2 univ :=
    Nat.lt_of_lt_of_le kw3 (le_maxBelow key g2 univ w3 (mem_univ.mpr hw3)
      (by have := le2 w3 hw3 nw31; omega))
  obtain ⟨e3, _⟩ := round_spec K I2 M2pos M3pos
  generalize hg3 : maxBelow key g2 univ = g3 at M3pos e3
  obtain ⟨a3, kc⟩ := attained K (g := g2) (by omega)
  rw [hg3] at a3 kc
  have g32 : g3 < g2 := by rw [← hg3]; exact maxBelow_lt key M2pos univ
  have le3 : ∀ w, w < 1024 → key w ≠ g1 → key w ≠ g2 → key w ≤ g3 := fun w hw h1 h2 => by
    rw [← hg3]; exact le_maxBelow key g2 univ w (mem_univ.mpr hw) (by have := le2 w hw h1; omega)
  -- the selection is (dec g1, dec g2, dec g3)
  have hs : s = (dec g1, dec g2, dec g3) := by
    show select3 key dec T = _
    simp only [select3, keys3]
    rw [hR1, e1, hR2, e2, e3]
  rw [hs]
  refine ⟨a1, a2, a3, by rw [ka, kb]; exact g21, by rw [kb, kc]; exact g32, ?_⟩
  intro w hw n1 n2 n3
  have h1 : key w ≠ g1 := fun e => n1 (K.inj hw a1 (e.trans ka.symm))
  have h2 : key w ≠ g2 := fun e => n2 (K.inj hw a2 (e.trans kb.symm))
  have h3 : key w ≠ g3 := fun e => n3 (K.inj hw a3 (e.trans kc.symm))
  have := le3 w hw h1 h2
  rw [kc]; omega

/-! ### Counting with the raw dot -/

/-- the udot lane of a record with a zero accumulator -/
def rawDot (v : Nat) : Nat := 100 * recByte v 0 + 10 * recByte v 1 + recByte v 2 + 0 * recByte v 3

theorem rawDot_eq {v : Nat} (hv : v < 1000) : rawDot v = 5328 + v := by
  have e : recByte v 0 = 48 + v / 100 % 10 ∧ recByte v 1 = 48 + v / 10 % 10 ∧
      recByte v 2 = 48 + v % 10 := by
    simp [recByte, encRec, List.getD_eq_getElem?_getD]
  unfold rawDot; rw [e.1, e.2.1, e.2.2]; omega

/-- the counting table after all records, and its window at 5328 -/
def table (ids : List Nat) : Array Nat := hist 28306 (ids.map rawDot)
def win (ids : List Nat) (v : Nat) : Nat := (table ids).getD (5328 + v) 0

theorem count_map_add (k v : Nat) : ∀ l : List Nat, (l.map (k + ·)).count (k + v) = l.count v
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.count_cons, count_map_add k v xs]
    by_cases h : x = v
    · subst h; simp
    · have : ¬ (k + x = k + v) := by omega
      simp [h, this]

theorem win_eq {ids : List Nat} (hb : Bounded 1000 ids) {v : Nat} (hv : v < 1024) :
    win ids v = cnt ids v := by
  unfold win table
  rw [hist_getD 28306 _ _ (by omega)]
  have hm : ids.map rawDot = ids.map (5328 + ·) :=
    List.map_congr_left (fun x hx => rawDot_eq (hb x hx))
  simp only [cnt] at *
  rw [hm, count_map_add]

/-! ### Top side -/

def topKeyOf (ids : List Nat) (v : Nat) : Nat := topKey (win ids v) v
def topDec (g : Nat) : Nat := 1023 - g % 1024

theorem cnt_le_length (ids : List Nat) (v : Nat) : cnt ids v ≤ ids.length := List.count_le_length

theorem top_isTop3 {ids : List Nat} (hb : Bounded 1000 ids) (hl : ids.length < 2 ^ 22)
    {p q r : Nat} (mp : p ∈ ids) (mq : q ∈ ids) (mr : r ∈ ids)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsTop3 ids (select3 (topKeyOf ids) topDec (2 ^ 32)).1
      (select3 (topKeyOf ids) topDec (2 ^ 32)).2.1 (select3 (topKeyOf ids) topDec (2 ^ 32)).2.2 := by
  have hp := hb p mp; have hq := hb q mq; have hr := hb r mr
  have K : Decodes (topKeyOf ids) topDec := fun v hv => by
    unfold topKeyOf topDec; exact topKey_id hv
  have wc : ∀ v, v < 1024 → win ids v = cnt ids v := fun v hv => win_eq hb hv
  have hT : ∀ v, v < 1024 → topKeyOf ids v < 2 ^ 32 := fun v hv => by
    unfold topKeyOf topKey; rw [wc v hv]; have := cnt_le_length ids v; omega
  have pos : ∀ v, v ∈ ids → 0 < topKeyOf ids v := fun v hv => by
    have h1 : 0 < cnt ids v := List.count_pos_iff.mpr hv
    have hv' := hb v hv
    unfold topKeyOf topKey; rw [wc v (by omega)]; omega
  obtain ⟨ha, hb', hc, kab, kbc, dom⟩ := select3_spec K hT (by omega) (by omega) (by omega)
    hpq hpr hqr (pos p mp) (pos q mq) (pos r mr)
  generalize hS : select3 (topKeyOf ids) topDec (2 ^ 32) = S at ha hb' hc kab kbc dom
  obtain ⟨a, b, c⟩ := S
  simp only at ha hb' hc kab kbc dom ⊢
  -- keys in terms of counts
  have key_lt : ∀ x y, x < 1024 → y < 1024 → topKeyOf ids x < topKeyOf ids y →
      cnt ids x ≤ cnt ids y := fun x y hx hy h => by
    unfold topKeyOf at h; rw [wc x hx, wc y hy] at h
    have := (topKey_lt_iff hy hx).mp h; omega
  have cba := key_lt b a hb' ha kab
  have ccb := key_lt c b hc hb' kbc
  have nab : a ≠ b := fun e => by rw [e] at kab; omega
  have nbc : b ≠ c := fun e => by rw [e] at kbc; omega
  have nac : a ≠ c := fun e => by rw [e] at kab; omega
  have domc : ∀ w, w ≠ a → w ≠ b → w ≠ c → cnt ids w ≤ cnt ids c := fun w h1 h2 h3 => by
    by_cases hw : w < 1024
    · exact key_lt w c hw hc (dom w hw h1 h2 h3)
    · have : w ∉ ids := fun m => by have := hb w m; omega
      show List.count w ids ≤ cnt ids c
      rw [List.count_eq_zero_of_not_mem this]; omega
  -- c occurs: otherwise one of p, q, r is outside {a, b, c} and would have count 0
  have cpos : 0 < cnt ids c := by
    refine Classical.byContradiction fun h0 => ?_
    have h0' : cnt ids c = 0 := by omega
    have occ : ∀ x, x ∈ ids → x ≠ c := fun x hx e => by
      subst e; have : 0 < cnt ids x := List.count_pos_iff.mpr hx; omega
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
    have h1 := domc s sa sb (occ s ms)
    have h2 : 0 < cnt ids s := List.count_pos_iff.mpr ms
    omega
  refine ⟨nab, nac, nbc, List.count_pos_iff.mp (show 0 < cnt ids a by omega),
    List.count_pos_iff.mp (show 0 < cnt ids b by omega), List.count_pos_iff.mp cpos, ?_⟩
  intro w h1 h2 h3
  have := domc w h1 h2 h3
  omega

/-! ### Bottom side -/

/-- absent IDs' bottom keys sit at 2³² − 1024 + v, present ones below (`BOTTOM_ABSENT`) -/
theorem bot_absent_split {c v : Nat} (hv : v < 1024) :
    (c = 0 → 2 ^ 32 - 1024 ≤ botKey c v) ∧ (c ≠ 0 → c < 2 ^ 22 → botKey c v < 2 ^ 32 - 1024) := by
  unfold botKey
  constructor
  · intro h; simp [h]
  · intro h hc; simp [h]; omega

/-- the C code's masked minimum (`bot16s`/`select3`) is the complement of a masked maximum -/
def minAbove (key : Nat → Nat) (T g : Nat) : List Nat → Nat
  | [] => T
  | v :: vs => if g < key v then min (key v) (minAbove key T g vs) else minAbove key T g vs

theorem minAbove_comp (key : Nat → Nat) (T g : Nat) (hg : g ≤ T) :
    ∀ l : List Nat, (∀ v ∈ l, key v ≤ T) →
      minAbove key T g l = T - maxBelow (fun v => T - key v) (T - g) l
  | [], _ => by simp [minAbove, maxBelow]
  | v :: vs, h => by
    have hv := h v (by simp)
    have ih := minAbove_comp key T g hg vs (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hle : maxBelow (fun v => T - key v) (T - g) vs ≤ T := by
      rcases maxBelow_spec (fun v => T - key v) (T - g) vs with h0 | ⟨w, _, hw, _⟩
      · omega
      · rw [← hw]; omega
    simp only [minAbove, maxBelow]
    by_cases hk : g < key v
    · have : T - key v < T - g := by omega
      simp only [hk, this, if_true]; rw [ih]; omega
    · have : ¬ (T - key v < T - g) := by omega
      simp only [hk, this, if_false]; exact ih

def botKeyOf (ids : List Nat) (v : Nat) : Nat := 2 ^ 32 - botKey (win ids v) v
def botDec (g : Nat) : Nat := (2 ^ 32 - g) % 1024

theorem botKey_le {c v : Nat} (hv : v < 1024) (hc : c < 2 ^ 22) : botKey c v ≤ 2 ^ 32 := by
  unfold botKey; split <;> omega

theorem bot_isBot3 {ids : List Nat} (hb : Bounded 1000 ids) (hl : ids.length < 2 ^ 22)
    {p q r : Nat} (mp : p ∈ ids) (mq : q ∈ ids) (mr : r ∈ ids)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsBot3 ids (select3 (botKeyOf ids) botDec (2 ^ 32 + 1)).1
      (select3 (botKeyOf ids) botDec (2 ^ 32 + 1)).2.1
      (select3 (botKeyOf ids) botDec (2 ^ 32 + 1)).2.2 ∧
    botKey (win ids (select3 (botKeyOf ids) botDec (2 ^ 32 + 1)).2.2)
      (select3 (botKeyOf ids) botDec (2 ^ 32 + 1)).2.2 < 2 ^ 32 - 1024 := by
  have hp := hb p mp; have hq := hb q mq; have hr := hb r mr
  have wc : ∀ v, v < 1024 → win ids v = cnt ids v := fun v hv => win_eq hb hv
  have cl : ∀ v, cnt ids v < 2 ^ 22 := fun v => by have := cnt_le_length ids v; omega
  have K : Decodes (botKeyOf ids) botDec := fun v hv => by
    unfold botKeyOf botDec
    have hle := botKey_le hv (cl v); rw [← wc v hv] at hle
    have e : 2 ^ 32 - (2 ^ 32 - botKey (win ids v) v) = botKey (win ids v) v := by omega
    rw [e]
    by_cases h0 : win ids v = 0
    · rw [h0]; unfold botKey; simp; omega
    · exact botKey_id h0 hv
  have hT : ∀ v, v < 1024 → botKeyOf ids v < 2 ^ 32 + 1 := fun v _ => by
    unfold botKeyOf; omega
  have pos : ∀ v, v < 1024 → 0 < botKeyOf ids v := fun v hv => by
    unfold botKeyOf; rw [wc v hv]
    by_cases h0 : cnt ids v = 0
    · rw [h0]; unfold botKey; simp; omega
    · have := (bot_absent_split (c := cnt ids v) hv).2 h0 (cl v); omega
  obtain ⟨ha, hb', hc, kab, kbc, dom⟩ := select3_spec K hT (by omega) (by omega) (by omega)
    hpq hpr hqr (pos p (by omega)) (pos q (by omega)) (pos r (by omega))
  generalize hS : select3 (botKeyOf ids) botDec (2 ^ 32 + 1) = S at ha hb' hc kab kbc dom ⊢
  obtain ⟨a, b, c⟩ := S
  simp only at ha hb' hc kab kbc dom ⊢
  -- present IDs have large complemented keys, absent ones small
  have big : ∀ x, x < 1024 → 0 < cnt ids x → 1024 < botKeyOf ids x := fun x hx h => by
    unfold botKeyOf; rw [wc x hx]
    have := (bot_absent_split (c := cnt ids x) hx).2 (by omega) (cl x)
    omega
  have small : ∀ x, x < 1024 → cnt ids x = 0 → botKeyOf ids x ≤ 1024 := fun x hx h => by
    unfold botKeyOf; rw [wc x hx, h]; unfold botKey; simp; omega
  have nab : a ≠ b := fun e => by rw [e] at kab; omega
  have nbc : b ≠ c := fun e => by rw [e] at kbc; omega
  have nac : a ≠ c := fun e => by rw [e] at kab; omega
  -- c is present
  have cpos : 0 < cnt ids c := by
    refine Classical.byContradiction fun h0 => ?_
    have h0' : cnt ids c = 0 := by omega
    have kc := small c hc h0'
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
    have ht := hb t mt
    have tpos : 0 < cnt ids t := List.count_pos_iff.mpr mt
    have tc : t ≠ c := fun e => by rw [e] at tpos; omega
    have := dom t (by omega) ta tb tc
    have := big t (by omega) tpos
    omega
  have bpos : 0 < cnt ids b := by
    refine Classical.byContradiction fun h0 => ?_
    have := small b hb' (by omega); have := big c hc cpos; omega
  have apos : 0 < cnt ids a := by
    refine Classical.byContradiction fun h0 => ?_
    have := small a ha (by omega); have := big b hb' bpos; omega
  -- complemented key order is reversed count order among present IDs
  have key_lt : ∀ x y, x < 1024 → y < 1024 → 0 < cnt ids x → 0 < cnt ids y →
      botKeyOf ids x < botKeyOf ids y → cnt ids y ≤ cnt ids x := fun x y hx hy px py h => by
    unfold botKeyOf at h; rw [wc x hx, wc y hy] at h
    have bx := (bot_absent_split (c := cnt ids x) hx).2 (by omega) (cl x)
    have by' := (bot_absent_split (c := cnt ids y) hy).2 (by omega) (cl y)
    have h' : botKey (cnt ids y) y < botKey (cnt ids x) x := by omega
    have := (botKey_lt_iff (by omega) (by omega) hy hx).mp h'
    omega
  have cba := key_lt b a hb' ha bpos apos kab
  have ccb := key_lt c b hc hb' cpos bpos kbc
  refine ⟨⟨nab, nac, nbc, List.count_pos_iff.mp apos, List.count_pos_iff.mp bpos,
    List.count_pos_iff.mp cpos, ?_⟩, ?_⟩
  · intro v mv h1 h2 h3
    have hv := hb v mv
    have vpos : 0 < cnt ids v := List.count_pos_iff.mpr mv
    have := key_lt v c (by omega) hc vpos cpos (dom v (by omega) h1 h2 h3)
    omega
  · rw [wc c hc]; exact (bot_absent_split hc).2 (by omega) (cl c)

/-! ### The whole model -/

/-- v29 as a function of the IDs: products of the top and bottom triples; Part 2 is 0 when the
third bottom key belongs to an absent ID (fewer than three distinct IDs) -/
def model (ids : List Nat) : Nat × Nat :=
  let t := select3 (topKeyOf ids) topDec (2 ^ 32)
  let u := select3 (botKeyOf ids) botDec (2 ^ 32 + 1)
  (t.1 * t.2.1 * t.2.2,
   if 2 ^ 32 - 1024 ≤ botKey (win ids u.2.2) u.2.2 then 0 else u.1 * u.2.1 * u.2.2)

theorem model_spec {ids : List Nat} (hb : Bounded 1000 ids) (hl : ids.length < 2 ^ 22)
    {p q r : Nat} (mp : p ∈ ids) (mq : q ∈ ids) (mr : r ∈ ids)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (∃ a b c, IsTop3 ids a b c ∧ (model ids).1 = a * b * c) ∧
    (∃ a b c, IsBot3 ids a b c ∧ (model ids).2 = a * b * c) := by
  constructor
  · exact ⟨_, _, _, top_isTop3 hb hl mp mq mr hpq hpr hqr, rfl⟩
  · obtain ⟨h3, hlt⟩ := bot_isBot3 hb hl mp mq mr hpq hpr hqr
    refine ⟨_, _, _, h3, ?_⟩
    simp only [model]
    rw [if_neg (by omega)]

set_option maxRecDepth 20000 in
theorem input_length : input.length = 1970 := by
  decide

theorem model_input : model input = (51261734, 317759715) := by
  have hl : input.length < 2 ^ 22 := by rw [input_length]; decide
  have s := input_strict
  obtain ⟨⟨a, b, c, ht, e1⟩, ⟨d, e, f, hb', e2⟩⟩ :=
    model_spec input_bounded hl s.mem_a s.mem_b s.mem_c s.ne_ab s.ne_ac s.ne_bc
  have v1 := input_answer a b c ht
  have v2 := input_answer2 d e f hb'
  rw [Prod.ext_iff]; exact ⟨e1.trans v1, e2.trans v2⟩

/-! ### v29's 16-bit bottom keys rank like `botKey` -/

/-- the 16-bit bottom key of `bot16s`: `(c << 10) + bc` mod 2¹⁶ -/
def bot16key (c v : Nat) : Nat := (c * 1024 + Day01.Pack16.bc v) % 65536

theorem bot16key_eq {c v : Nat} (hc : c < 64) (hv : v < 1024) :
    bot16key c v = if c = 0 then 64512 + v else (c - 1) * 1024 + v := by
  unfold bot16key Day01.Pack16.bc
  split <;> omega

/-- for counts below 64 the 16-bit bottom keys order IDs exactly as `botKey` does, so the 16-bit
selection of v29 and the 32-bit model pick the same IDs -/
theorem bot16_order {c d v w : Nat} (hc : c < 64) (hd : d < 64) (hv : v < 1024) (hw : w < 1024) :
    bot16key c v < bot16key d w ↔ botKey c v < botKey d w := by
  rw [bot16key_eq hc hv, bot16key_eq hd hw]
  unfold botKey
  by_cases h1 : c = 0 <;> by_cases h2 : d = 0 <;> simp [h1, h2] <;> omega

theorem bot16_decode {c v : Nat} (hc : c < 64) (hv : v < 1024) : bot16key c v % 1024 = v := by
  rw [bot16key_eq hc hv]; split <;> omega

/-! ### Count-level block summaries (v32, v34) -/

/-- largest value of `h` over a list -/
def lmax (h : Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: vs => max (h v) (lmax h vs)

theorem le_lmax (h : Nat → Nat) : ∀ (l : List Nat) (v : Nat), v ∈ l → h v ≤ lmax h l
  | [], v, hv => by simp at hv
  | w :: ws, v, hv => by
    simp only [lmax]
    rcases List.mem_cons.mp hv with rfl | h'
    · omega
    · have := le_lmax h ws v h'; omega

theorem lmax_attained (h : Nat → Nat) : ∀ (l : List Nat), l ≠ [] → ∃ u ∈ l, h u = lmax h l
  | [], hne => absurd rfl hne
  | [w], _ => ⟨w, by simp, by simp [lmax]⟩
  | w :: x :: xs, _ => by
    obtain ⟨u, hu, e⟩ := lmax_attained h (x :: xs) (by simp)
    simp only [lmax] at e ⊢
    by_cases hle : lmax h (x :: xs) ≤ h w
    · exact ⟨w, by simp, by simp only [lmax] at hle ⊢; omega⟩
    · exact ⟨u, List.mem_cons_of_mem _ hu, by simp only [lmax] at hle ⊢; omega⟩

theorem block_ne_nil (b : Nat) : block b ≠ [] := by
  simp [block, List.range'_succ]

/-- the packed block summary of `summaries_cnt`: best value of `h` in the block, then the earlier
block (top side: `h` = count; bottom side: `h` = 2²² − (smallest present count), or 2²² − 65536
for a block with no present ID, which is what `(min present count − 1) << 5 | blk` minimised
encodes) -/
def bkey (h : Nat → Nat) (b : Nat) : Nat := lmax h (block b) * 32 + (31 - b)

/-- If block `b*` has the largest packed summary, then block `b*` holds an ID whose key
`h v · 1024 + (1023 − v)` is the largest of the whole window: rescanning that one block finds it. -/
theorem blockKey_max (h : Nat → Nat) {bs : Nat} (hbs : bs < 32)
    (hmax : ∀ b, b < 32 → bkey h b ≤ bkey h bs) :
    ∃ u, u ∈ block bs ∧ ∀ v, v < 1024 → h v * 1024 + (1023 - v) ≤ h u * 1024 + (1023 - u) := by
  -- the largest value of h, attained at u0
  obtain ⟨u0, hu0, e0⟩ := lmax_attained h univ (List.ne_nil_of_mem (mem_univ.mpr (show 0 < 1024 by decide)))
  have hu0' : u0 < 1024 := mem_univ.mp hu0
  have hle : ∀ v, v < 1024 → h v ≤ h u0 := fun v hv => by
    rw [e0]; exact le_lmax h univ v (mem_univ.mpr hv)
  -- vs: the smallest ID with that value (descent from u0)
  have desc : ∀ n, ∀ u, u ≤ n → u < 1024 → h u = h u0 →
      ∃ vs, vs < 1024 ∧ h vs = h u0 ∧ ∀ w, w < vs → h w ≠ h u0 := by
    intro n
    induction n with
    | zero => intro u hu _ e; exact ⟨u, by omega, e, fun w hw => by omega⟩
    | succ n ih =>
      intro u hu hu1 e
      by_cases hsm : ∃ w, w < u ∧ h w = h u0
      · obtain ⟨w, hw, ew⟩ := hsm; exact ih w (by omega) (by omega) ew
      · exact ⟨u, hu1, e, fun w hw ew => hsm ⟨w, hw, ew⟩⟩
  obtain ⟨vs, hvs, evs, hmin⟩ := desc u0 u0 (Nat.le_refl _) hu0' rfl
  -- vs has the largest key of the window
  have hmaxk : ∀ v, v < 1024 → h v * 1024 + (1023 - v) ≤ h vs * 1024 + (1023 - vs) := by
    intro v hv
    have := hle v hv
    by_cases hv' : h v = h u0
    · have : ¬ v < vs := fun hlt => hmin v hlt hv'
      rw [hv', ← evs]; omega
    · have : h v < h vs := by omega
      have : h v * 1024 + 1024 ≤ h vs * 1024 := by omega
      omega
  have blk_le : ∀ b, b < 32 → lmax h (block b) ≤ h vs := fun b hb => by
    obtain ⟨u, hu, e⟩ := lmax_attained h (block b) (block_ne_nil b)
    rw [← e, evs]; exact hle u (by have := mem_block.mp hu; omega)
  have own : lmax h (block (vs / 32)) = h vs := by
    have := le_lmax h (block (vs / 32)) vs (mem_block.mpr rfl)
    have := blk_le (vs / 32) (by omega); omega
  have cmp := hmax (vs / 32) (by omega)
  simp only [bkey] at cmp
  rw [own] at cmp
  have hb_le := blk_le bs hbs
  have eqh : lmax h (block bs) = h vs := by omega
  -- bs = vs / 32: otherwise block bs holds an ID with the same h and a smaller number
  have hbeq : bs = vs / 32 := by
    refine Classical.byContradiction fun hne => ?_
    have bs_lt : bs < vs / 32 := by omega
    obtain ⟨u, hu, e⟩ := lmax_attained h (block bs) (block_ne_nil bs)
    have hub := mem_block.mp hu
    have hu_lt : u < vs := by omega
    have hhu : h u = h u0 := by rw [e, eqh, evs]
    exact hmin u hu_lt hhu
  exact ⟨vs, mem_block.mpr hbeq.symm, hmaxk⟩

end Day01.Blocked
