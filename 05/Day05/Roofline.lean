/-
Advent of Code 2026, Day 5: floors on running time for every algorithm (the left end of the roofline),
for the Apple M2 Ultra's performance cores and the cloud workspace's Xeon.
AI-assisted (Claude), human review required. Kernel-checked, standard axioms only.

**The model.** An algorithm sees the buttons only through a press table: it asks "what does button `i` do to
`y`?" and gets `f y i` (`DT`, a decision tree choosing each question from the answers so far). It must be
correct on every table (`Correct1`, `Correct2`; for part 2 every table whose results stay below 10000, as
`press2`'s do). Everything else (adding up, remembering what it has seen) is free here.

* `R f B k x`: x is reachable from 0 within k presses of buttons `0 .. B-1` of the table f.
* The adversary: if a correct tree never asks `(v, i)` with v reachable, change that one entry two ways: to
  `v` itself (`g`) and to some unreachable `w > 0` (`h`). The tree cannot tell f, g and h apart
  (`DT.eval_upd`), so it gives one answer; but h reaches everything g does and also w (`R_g_v`, `R_g_le`,
  `R_g_h`), so h's sum is at least w more than g's (`sum_le_of_nodup`).
* `part1_must_ask`: for part 1, every `(v, i)` with v reachable within 2 presses; `part2_must_ask`: for
  part 2, every `(v, i)` with v reachable at all.
* `part1_queries`, `part2_queries`: on the input's table, every correct algorithm asks at least
  9 · 19 = **171** questions (part 1) and 9 · 8837 = **79,533** (part 2).
* `part2_floor_m2`, `part2_floor_x86`: if each answer comes out of one lane of a SIMD instruction (8 lanes of
  16 bits on the M2, at most 4 SIMD instructions per cycle; 32 lanes on the Xeon, at most 2 per cycle on
  ports 0 and 5), part 2 takes at least **2,486 cycles** on the M2 and **1,243** on the Xeon.

The floors of our kernels come from their loops and from what they write (`05/README.md`).
-/
import Day05.Part2
import Day03.Roofline

namespace Day05.Roofline

open Day05

/-! ### Reachability on a press table -/

/-- `R f B k x`: x is reachable from 0 within k presses; button i (i < B) takes y to `f y i`. -/
def R (f : Nat → Nat → Nat) (B : Nat) : Nat → Nat → Prop
  | 0, x => x = 0
  | k + 1, x => R f B k x ∨ ∃ y, R f B k y ∧ ∃ i, i < B ∧ f y i = x

theorem R_zero (f : Nat → Nat → Nat) (B : Nat) : ∀ k, R f B k 0
  | 0 => rfl
  | k + 1 => Or.inl (R_zero f B k)

theorem R_step {f : Nat → Nat → Nat} {B k y i : Nat} (h : R f B k y) (hi : i < B) : R f B (k + 1) (f y i) :=
  Or.inr ⟨y, h, i, hi, rfl⟩

/-- f with entry `(v, i)` changed to w. -/
def upd (f : Nat → Nat → Nat) (v i w : Nat) : Nat → Nat → Nat := fun y j => if y = v ∧ j = i then w else f y j

theorem upd_ne {f : Nat → Nat → Nat} {v i w y j : Nat} (h : ¬(y = v ∧ j = i)) : upd f v i w y j = f y j := by
  simp [upd, h]

/-- With `(v, i)` made a self-loop: everything f reaches, g reaches too, or else g reaches v. -/
theorem R_g_or (f : Nat → Nat → Nat) (B v i : Nat) :
    ∀ k x, R f B k x → R (upd f v i v) B k x ∨ R (upd f v i v) B k v
  | 0, x, h => Or.inl h
  | k + 1, x, Or.inl h => (R_g_or f B v i k x h).imp Or.inl Or.inl
  | k + 1, x, Or.inr ⟨y, hy, j, hj, e⟩ => by
    rcases R_g_or f B v i k y hy with h | h
    · by_cases hyj : y = v ∧ j = i
      · exact Or.inr (Or.inl (hyj.1 ▸ h))
      · left; rw [← e, ← upd_ne (f := f) (w := v) hyj]; exact R_step h hj
    · exact Or.inr (Or.inl h)

/-- So g still reaches v. -/
theorem R_g_v {f : Nat → Nat → Nat} {B v i k : Nat} (h : R f B k v) : R (upd f v i v) B k v :=
  (R_g_or f B v i k v h).elim id id

/-- g reaches nothing f does not. -/
theorem R_g_le (f : Nat → Nat → Nat) (B v i : Nat) : ∀ k x, R (upd f v i v) B k x → R f B k x
  | 0, x, h => h
  | k + 1, x, Or.inl h => Or.inl (R_g_le f B v i k x h)
  | k + 1, x, Or.inr ⟨y, hy, j, hj, e⟩ => by
    have hy' := R_g_le f B v i k y hy
    by_cases hyj : y = v ∧ j = i
    · simp only [upd, hyj, and_self, if_true] at e
      exact Or.inl (e ▸ hyj.1 ▸ hy')
    · rw [upd_ne hyj] at e; exact e ▸ R_step hy' hj

/-- h (entry `(v, i)` changed to w) reaches everything g does. -/
theorem R_g_h (f : Nat → Nat → Nat) (B v i w : Nat) : ∀ k x, R (upd f v i v) B k x → R (upd f v i w) B k x
  | 0, x, h => h
  | k + 1, x, Or.inl h => Or.inl (R_g_h f B v i w k x h)
  | k + 1, x, Or.inr ⟨y, hy, j, hj, e⟩ => by
    have hy' := R_g_h f B v i w k y hy
    by_cases hyj : y = v ∧ j = i
    · simp only [upd, hyj, and_self, if_true] at e
      exact Or.inl (e ▸ hyj.1 ▸ hy')
    · rw [upd_ne hyj] at e; rw [← e, ← upd_ne (f := f) (w := w) hyj]; exact R_step hy' hj

/-- and also w, one press past v. -/
theorem R_h_w {f : Nat → Nat → Nat} {B v i w k : Nat} (h : R f B k v) (hi : i < B) :
    R (upd f v i w) B (k + 1) w := by
  have := R_step (R_g_h f B v i w k v (R_g_v h)) hi
  simpa [upd] using this

/-! ### Decision trees -/

/-- A decision tree: answer, or ask what button i does to v and go on with the answer. -/
inductive DT where
  | leaf (n : Nat)
  | ask (v i : Nat) (k : Nat → DT)

def DT.eval : DT → (Nat → Nat → Nat) → Nat
  | .leaf n, _ => n
  | .ask v i k, f => (k (f v i)).eval f

/-- The questions asked on table f, in order. -/
def DT.path : DT → (Nat → Nat → Nat) → List (Nat × Nat)
  | .leaf _, _ => []
  | .ask v i k, f => (v, i) :: (k (f v i)).path f

/-- A tree that never asks `(v, i)` on f gives the same answer when that entry changes. -/
theorem DT.eval_upd (f : Nat → Nat → Nat) (v i w : Nat) :
    ∀ t : DT, (v, i) ∉ t.path f → t.eval (upd f v i w) = t.eval f
  | .leaf _, _ => rfl
  | .ask v' i' k, h => by
    simp only [DT.path, List.mem_cons, Prod.mk.injEq, not_or] at h
    have hne : ¬(v' = v ∧ i' = i) := fun ⟨a, b⟩ => h.1 ⟨a.symm, b.symm⟩
    simp only [DT.eval, upd_ne hne]
    exact DT.eval_upd f v i w (k (f v' i')) h.2

/-! ### Sums of lists without repeats -/

theorem sum_le_of_nodup : ∀ {l p : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ p) → l.sum ≤ p.sum
  | [], _, _, _ => Nat.zero_le _
  | x :: l, p, hl, hs => by
    have hx : x ∈ p := hs x (by simp)
    have hn := List.nodup_cons.1 hl
    have hsub : ∀ y ∈ l, y ∈ p.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun (e : y = x) => hn.1 (e ▸ hy))).2 (hs y (by simp [hy]))
    have ih := sum_le_of_nodup hn.2 hsub
    have hp := (List.perm_cons_erase hx).sum_nat
    simp only [List.sum_cons] at hp ⊢
    omega

/-! ### Part 1: at most three presses -/

/-- The answer on table f with B buttons is n: some repeat-free list of the numbers reachable within three
presses sums to n (every such list has the same sum, as in `answer_spec`). -/
def Ans1 (f : Nat → Nat → Nat) (B n : Nat) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ (∀ x, x ∈ l ↔ R f B 3 x) ∧ l.sum = n

def Correct1 (t : DT) (B : Nat) : Prop := ∀ f n, Ans1 f B n → t.eval f = n

/-- The numbers reachable within k presses, with repeats. -/
def reachL (f : Nat → Nat → Nat) (B : Nat) : Nat → List Nat
  | 0 => [0]
  | k + 1 => reachL f B k ++ (reachL f B k).flatMap fun y => (List.range B).map (f y)

theorem mem_reachL (f : Nat → Nat → Nat) (B : Nat) : ∀ k x, x ∈ reachL f B k ↔ R f B k x
  | 0, x => by simp [reachL, R]
  | k + 1, x => by
    simp only [reachL, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, R, mem_reachL f B k]

/-- Every table has a part-1 answer. -/
theorem ans1_exists (f : Nat → Nat → Nat) (B : Nat) : Ans1 f B (dedup (reachL f B 3)).sum :=
  ⟨_, nodup_dedup _, fun x => by rw [mem_dedup, mem_reachL], rfl⟩

/-- The two answers differ: h's list holds g's and w more. -/
theorem sums_ne {lg lh : List Nat} {w : Nat} (hg : lg.Nodup) (hs : ∀ x ∈ lg, x ∈ lh) (hw : w ∈ lh)
    (hw' : w ∉ lg) (hw0 : 0 < w) : lg.sum ≠ lh.sum := by
  have := sum_le_of_nodup (l := w :: lg) (List.nodup_cons.2 ⟨hw', hg⟩)
    (fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ hw) (fun h => hs x h))
  simp only [List.sum_cons] at this
  omega

/-- Part 1: a correct tree asks every `(v, i)` with v reachable within two presses, given some w > 0 not
reachable within three. -/
theorem part1_must_ask (t : DT) (B : Nat) (hc : Correct1 t B) (f : Nat → Nat → Nat) {v i w : Nat}
    (hv : R f B 2 v) (hi : i < B) (hw0 : 0 < w) (hw : ¬R f B 3 w) : (v, i) ∈ t.path f := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨lg, hgn, hgm, hgs⟩ := ans1_exists (upd f v i v) B
  obtain ⟨lh, hhn, hhm, hhs⟩ := ans1_exists (upd f v i w) B
  have e1 := hc _ _ ⟨lg, hgn, hgm, rfl⟩
  have e2 := hc _ _ ⟨lh, hhn, hhm, rfl⟩
  rw [DT.eval_upd f v i v t hn] at e1
  rw [DT.eval_upd f v i w t hn] at e2
  refine sums_ne hgn (fun x hx => (hhm x).2 (R_g_h f B v i w 3 x ((hgm x).1 hx))) ((hhm w).2 (R_h_w hv hi))
    (fun h => hw (R_g_le f B v i 3 w ((hgm w).1 h))) hw0 (e1.symm.trans e2)

/-! ### Part 2: any number of presses, four digits -/

def Reach (f : Nat → Nat → Nat) (B x : Nat) : Prop := ∃ k, R f B k x

/-- Every result of a table below N stays below N. -/
def Valid (f : Nat → Nat → Nat) (B N : Nat) : Prop := ∀ y j, y < N → j < B → f y j < N

def Ans2 (f : Nat → Nat → Nat) (B n : Nat) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ (∀ x, x ∈ l ↔ Reach f B x) ∧ l.sum = n

def Correct2 (t : DT) (B N : Nat) : Prop := ∀ f, Valid f B N → ∀ n, Ans2 f B n → t.eval f = n

theorem R_lt {f : Nat → Nat → Nat} {B N : Nat} (hf : Valid f B N) (hN : 0 < N) : ∀ k x, R f B k x → x < N
  | 0, _, h => h ▸ hN
  | k + 1, x, Or.inl h => R_lt hf hN k x h
  | k + 1, _, Or.inr ⟨y, hy, j, hj, e⟩ => e ▸ hf y j (R_lt hf hN k y hy) hj

theorem ans2_exists (f : Nat → Nat → Nat) (B N : Nat) (hf : Valid f B N) (hN : 0 < N) :
    ∃ n, Ans2 f B n := by
  classical
  refine ⟨_, (List.range N).filter (fun x => decide (Reach f B x)), List.nodup_range.filter _, fun x => ?_, rfl⟩
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun ⟨k, h⟩ => ⟨R_lt hf hN k x h, k, h⟩⟩

theorem valid_upd {f : Nat → Nat → Nat} {B N : Nat} (hf : Valid f B N) (v i : Nat) {w : Nat} (hw : w < N) :
    Valid (upd f v i w) B N := fun y j hy hj => by
  unfold upd; split
  · exact hw
  · exact hf y j hy hj

/-- Part 2: a correct tree asks every `(v, i)` with v reachable, given some 0 < w < N not reachable. -/
theorem part2_must_ask (t : DT) (B N : Nat) (hc : Correct2 t B N) (f : Nat → Nat → Nat) (hf : Valid f B N)
    {v i w : Nat} (hv : Reach f B v) (hi : i < B) (hw0 : 0 < w) (hwN : w < N) (hw : ¬Reach f B w) :
    (v, i) ∈ t.path f := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨k, hk⟩ := hv
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hwN
  have hvN := R_lt hf hN k v hk
  obtain ⟨_, lg, hgn, hgm, rfl⟩ := ans2_exists (upd f v i v) B N (valid_upd hf v i hvN) hN
  obtain ⟨_, lh, hhn, hhm, rfl⟩ := ans2_exists (upd f v i w) B N (valid_upd hf v i hwN) hN
  have e1 := hc _ (valid_upd hf v i hvN) _ ⟨lg, hgn, hgm, rfl⟩
  have e2 := hc _ (valid_upd hf v i hwN) _ ⟨lh, hhn, hhm, rfl⟩
  rw [DT.eval_upd f v i v t hn] at e1
  rw [DT.eval_upd f v i w t hn] at e2
  refine sums_ne hgn (fun x hx => ?_) ((hhm w).2 ⟨k + 1, R_h_w hk hi⟩) (fun h => ?_) hw0 (e1.symm.trans e2)
  · obtain ⟨m, hm⟩ := (hgm x).1 hx; exact (hhm x).2 ⟨m, R_g_h f B v i w m x hm⟩
  · obtain ⟨m, hm⟩ := (hgm w).1 h; exact hw ⟨m, R_g_le f B v i m w hm⟩

/-! ### Counting the questions -/

/-- The pairs `(v, i)`, v in l, i < B. -/
def pairs (B : Nat) (l : List Nat) : List (Nat × Nat) := l.flatMap fun v => (List.range B).map (v, ·)

theorem pairs_length (B : Nat) : ∀ l : List Nat, (pairs B l).length = B * l.length
  | [] => rfl
  | v :: l => by
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_map, List.length_range,
      List.length_cons] at *
    rw [show (List.flatMap (fun v => (List.range B).map (v, ·)) l).length = B * l.length from pairs_length B l]
    rw [Nat.mul_succ, Nat.add_comm]

theorem pairs_nodup (B : Nat) : ∀ l : List Nat, l.Nodup → (pairs B l).Nodup
  | [], _ => List.nodup_nil
  | v :: l, h => by
    have hn := List.nodup_cons.1 h
    simp only [pairs, List.flatMap_cons]
    refine List.nodup_append.2 ⟨?_, pairs_nodup B l hn.2, ?_⟩
    · exact List.pairwise_map.2 (List.nodup_range.imp fun hne e => hne (Prod.mk.inj e).2)
    · intro a ha b hb e
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨u, hu, hb'⟩ := List.mem_flatMap.1 hb
      obtain ⟨j', _, rfl⟩ := List.mem_map.1 hb'
      exact hn.1 ((Prod.mk.inj e).1 ▸ hu)

/-- If every pair `(v, i)` for v in a repeat-free list of length n is asked, at least B · n are asked. -/
theorem queries_of (B : Nat) (path : List (Nat × Nat)) (l : List Nat) (hl : l.Nodup)
    (h : ∀ v ∈ l, ∀ i, i < B → (v, i) ∈ path) : B * l.length ≤ path.length := by
  rw [← pairs_length]
  refine Day03.nodup_length_le (pairs_nodup B l hl) fun p hp => ?_
  obtain ⟨v, hv, hp'⟩ := List.mem_flatMap.1 hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp'
  exact h v hv i (List.mem_range.1 hi)

/-! ### The input's tables -/

/-- Button i of bs as a table (part 1). -/
def table1 (bs : List Button) : Nat → Nat → Nat := fun y i => press y (bs.getD i (.mul 1))

/-- Button i of bs as a table (part 2: four digits). -/
def table2 (bs : List Button) : Nat → Nat → Nat := fun y i => press2 y (bs.getD i (.mul 1))

theorem exists_button {bs : List Button} {P : Button → Prop} :
    (∃ i, i < bs.length ∧ P (bs.getD i (.mul 1))) ↔ ∃ b ∈ bs, P b := by
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨bs[i], List.getElem_mem hi, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact ⟨i, hi, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h⟩

theorem R_table1 (bs : List Button) : ∀ k x, R (table1 bs) bs.length k x ↔ Reachable bs k x
  | 0, x => by
    simp only [R, Reachable, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, by simp, rfl⟩
    · rintro ⟨ps, rfl, _, rfl⟩; rfl
  | k + 1, x => by
    rw [reachable_succ]
    simp only [R, R_table1 bs k, table1]
    exact or_congr_right (exists_congr fun y => and_congr_right fun _ => exists_button (P := fun b => press y b = x))

theorem reachable2_step {bs : List Button} {y : Nat} (h : Reachable2 bs y) {b : Button} (hb : b ∈ bs) :
    Reachable2 bs (press2 y b) := by
  obtain ⟨ps, hps, rfl⟩ := h
  refine ⟨ps ++ [b], fun c hc => ?_, run2_append ps b⟩
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | rfl
  · exact hps c hc
  · exact hb

theorem R_table2_reach (bs : List Button) : ∀ k x, R (table2 bs) bs.length k x → Reachable2 bs x
  | 0, x, h => ⟨[], by simp, h.symm⟩
  | k + 1, x, Or.inl h => R_table2_reach bs k x h
  | k + 1, x, Or.inr ⟨y, hy, hb⟩ => by
    obtain ⟨b, hbs, e⟩ := (exists_button (P := fun b => press2 y b = x)).1 hb
    exact e ▸ reachable2_step (R_table2_reach bs k y hy) hbs

theorem foldl_R (bs : List Button) : ∀ ps : List Button, (∀ b ∈ ps, b ∈ bs) → ∀ s k,
    R (table2 bs) bs.length k s → Reach (table2 bs) bs.length (ps.foldl press2 s)
  | [], _, s, k, h => ⟨k, h⟩
  | b :: ps, hps, s, k, h => by
    have hb : b ∈ bs := hps b (by simp)
    have : R (table2 bs) bs.length (k + 1) (press2 s b) :=
      Or.inr ⟨s, h, (exists_button (P := fun c => press2 s c = press2 s b)).2 ⟨b, hb, rfl⟩⟩
    exact foldl_R bs ps (fun c hc => hps c (by simp [hc])) _ _ this

theorem reach_table2 (bs : List Button) (x : Nat) : Reach (table2 bs) bs.length x ↔ Reachable2 bs x :=
  ⟨fun ⟨k, h⟩ => R_table2_reach bs k x h, fun ⟨ps, hps, e⟩ => e ▸ foldl_R bs ps hps 0 0 rfl⟩

theorem valid_table2 (bs : List Button) : Valid (table2 bs) bs.length 10000 :=
  fun _ _ hy _ => press2_lt hy _

/-! ### The floors for the input -/

theorem input_length : input.length = 9 := by decide
theorem input_reach2 : (reach input 2).length = 19 := by decide +kernel
theorem three_not_reach3 : 3 ∉ reach input 3 := by decide +kernel

/-- Part 1: on the input's table, every correct algorithm asks at least 171 questions. -/
theorem part1_queries (t : DT) (hc : Correct1 t 9) : 171 ≤ (t.path (table1 input)).length := by
  have h := queries_of 9 (t.path (table1 input)) (reach input 2) (reach_nodup input 2) fun v hv i hi => by
    refine part1_must_ask t 9 hc (table1 input) (w := 3) ?_ hi (by decide) ?_
    · rw [← input_length, R_table1]; exact (mem_reach input 2 v).1 hv
    · rw [← input_length, R_table1, ← mem_reach]; exact three_not_reach3
  rw [input_reach2] at h; exact h

theorem w_unreachable : ¬Reachable2 input 2843 := by
  rw [mask_set input2_closed input2_cert]
  simp only [maskList, List.mem_filter, List.mem_range]
  intro ⟨_, h⟩
  exact absurd h (by decide +kernel)

/-- Part 2: on the input's table, a correct tree asks every pair `(v, i)` with v reachable. -/
theorem part2_asks (t : DT) (hc : Correct2 t 9 10000) :
    ∀ p ∈ pairs 9 (maskList inputMask), p ∈ t.path (table2 input) := by
  intro p hp
  obtain ⟨v, hv, hp'⟩ := List.mem_flatMap.1 hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp'
  have hc' : Correct2 t input.length 10000 := input_length ▸ hc
  refine part2_must_ask t input.length 10000 hc' (table2 input) (valid_table2 input) (w := 2843) ?_
    (input_length ▸ List.mem_range.1 hi) (by decide) (by decide) ?_
  · rw [reach_table2]; exact (mask_set input2_closed input2_cert v).2 hv
  · rw [reach_table2]; exact w_unreachable

theorem part2_pairs : (pairs 9 (maskList inputMask)).Nodup ∧ (pairs 9 (maskList inputMask)).length = 79533 :=
  ⟨pairs_nodup 9 _ ((List.nodup_range).filter _), by rw [pairs_length, input2_count]⟩

/-- Part 2: on the input's table, every correct algorithm asks at least 79,533 questions. -/
theorem part2_queries (t : DT) (hc : Correct2 t 9 10000) : 79533 ≤ (t.path (table2 input)).length := by
  have := Day03.nodup_length_le part2_pairs.1 (part2_asks t hc)
  rw [part2_pairs.2] at this; exact this

/-! ### Machine floors: one lane per answer -/

/-- If each of a repeat-free list of answers comes out of one of the w lanes of some SIMD instruction in S,
then S has at least `|answers| / w` instructions. -/
theorem lane_floor (qs : List (Nat × Nat)) (hd : qs.Nodup) (w : Nat) (S : List Nat)
    (lanes : Nat → List (Nat × Nat)) (hw : ∀ a ∈ S, (lanes a).length ≤ w) (hS : ∀ p ∈ qs, ∃ a ∈ S, p ∈ lanes a) :
    qs.length ≤ w * S.length := by
  have h1 := Day03.nodup_length_le hd (l₂ := S.flatMap lanes) fun p hp => by
    obtain ⟨a, ha, hp'⟩ := hS p hp; exact List.mem_flatMap.2 ⟨a, ha, hp'⟩
  have h2 := Day03.Roofline.bottleneck (S.map fun a => (lanes a).length) w fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hw a ha
  simp only [List.length_flatMap, List.length_map] at h1 h2
  omega

/-- Part 2, M2: every answer a correct algorithm gets on the input's table comes out of a lane of a SIMD
instruction (8 lanes of 16 bits): at least 9,942 of them, so at least 2,486 cycles (4 per cycle). -/
theorem part2_floor_m2 (t : DT) (hc : Correct2 t 9 10000)
    (S : List Nat) (lanes : Nat → List (Nat × Nat)) (hw : ∀ a ∈ S, (lanes a).length ≤ 8)
    (hS : ∀ p ∈ t.path (table2 input), ∃ a ∈ S, p ∈ lanes a)
    (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok) (hsimd : S.length ≤ (s.map (·.simd)).sum) :
    9942 ≤ S.length ∧ 2486 ≤ s.length := by
  have := lane_floor _ part2_pairs.1 8 S lanes hw fun p hp => hS p (part2_asks t hc p hp)
  have := (Day03.Roofline.m2_bounds s hok).2
  rw [part2_pairs.2] at *
  omega

/-- Part 2, Xeon: 32 lanes of 16 bits: at least 2,486 vector instructions, so at least 1,243 cycles (one on
each of ports 0 and 5 per cycle). -/
theorem part2_floor_x86 (t : DT) (hc : Correct2 t 9 10000)
    (S : List Nat) (lanes : Nat → List (Nat × Nat)) (hw : ∀ a ∈ S, (lanes a).length ≤ 32)
    (hS : ∀ p ∈ t.path (table2 input), ∃ a ∈ S, p ∈ lanes a)
    (s : List Day03.Roofline.XCycle) (hok : ∀ c ∈ s, c.ok)
    (hvec : S.length ≤ (s.map (·.p0)).sum + (s.map (·.p5)).sum) :
    2486 ≤ S.length ∧ 1243 ≤ s.length := by
  have := lane_floor _ part2_pairs.1 32 S lanes hw fun p hp => hS p (part2_asks t hc p hp)
  have := (Day03.Roofline.x_bounds s hok).1
  rw [part2_pairs.2] at *
  omega

end Day05.Roofline
