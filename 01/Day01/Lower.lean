/-
Day 1: lower bound. AI-assisted (Claude), human review required.

Model: an algorithm is a decision tree (`DT`) that sees the input only by asking "what is
entry i?" and may choose each question based on the answers so far (adaptive). It is
`Correct n M` if it returns the answer on every input of length `n` with IDs below `M` for
which the puzzle has one (a strict top three).

`lower_bound`: for n ≥ 7 and M ≥ 8, every correct algorithm reads all n entries on some
input (with IDs below M). The proof is an adversary. It answers the k-th new question with the
k-th value of
    1 × (t+1), 2 × (t+1), 3 × t, 4 × t, then r single values 5, 6, 7      (4t + r = n - 3).
If the algorithm stops with an unread entry j, two inputs agree with everything it saw:
j = 3 (answer 1·2·3 = 6) and j = 4 (answer 1·2·4 = 8), so it is wrong on one of them.

`readAll_correct` / `readAll_reads`: reading each entry once, then running the counting-array
algorithm, is correct and reads exactly n entries. So n reads is optimal in the worst case,
exactly, and the counting-array algorithm attains it (for this puzzle: n = 1970, M = 1000).
-/
import Day01.Algo

namespace Day01

/-! ### The model -/

/-- An adaptive algorithm that reads the input one entry at a time. -/
inductive DT where
  | leaf : Nat → DT
  | query : Nat → (Nat → DT) → DT

/-- Output on input `xs` (entry i is `xs.getD i 0`). -/
def DT.eval : DT → List Nat → Nat
  | .leaf o, _ => o
  | .query i k, xs => (k (xs.getD i 0)).eval xs

/-- The entries it reads on input `xs`, in order. -/
def DT.reads : DT → List Nat → List Nat
  | .leaf _, _ => []
  | .query i k, xs => i :: (k (xs.getD i 0)).reads xs

/-- Correct on every input of length `n` with IDs below `M` that has an answer. -/
def DT.Correct (t : DT) (n M : Nat) : Prop :=
  ∀ xs : List Nat, xs.length = n → Bounded M xs →
    ∀ a b c, StrictTop3 xs a b c → t.eval xs = a * b * c

/-! ### List facts -/

theorem perm_of_nodup_mem {l₁ l₂ : List Nat} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁.Perm l₂ := by
  rw [List.perm_iff_count]; intro a
  rw [h₁.count, h₂.count]; simp [h a]

theorem idxOf_cons_ne {x a : Nat} {xs : List Nat} (h : x ≠ a) :
    (x :: xs).idxOf a = xs.idxOf a + 1 := by
  rw [List.idxOf_cons]
  have : (x == a) = false := by simp [h]
  rw [this]; rfl

theorem idxOf_append_of_mem {l₁ l₂ : List Nat} {a : Nat} (h : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  induction l₁ with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : x = a
    · subst e; simp [List.idxOf_cons_self]
    · have : a ∈ xs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · exact h
      rw [List.cons_append, idxOf_cons_ne e, idxOf_cons_ne e, ih this]

theorem idxOf_append_of_not_mem {l₁ l₂ : List Nat} {a : Nat} (h : a ∉ l₁) :
    (l₁ ++ a :: l₂).idxOf a = l₁.length := by
  induction l₁ with
  | nil => simp [List.idxOf_cons_self]
  | cons x xs ih =>
    have e : x ≠ a := fun e => h (e ▸ List.mem_cons_self ..)
    have : a ∉ xs := fun m => h (List.mem_cons_of_mem _ m)
    rw [List.cons_append, idxOf_cons_ne e, ih this, List.length_cons]

theorem map_idxOf (f : Nat → Nat) : ∀ (L : List Nat), L.Nodup →
    L.map (fun i => f (L.idxOf i)) = (List.range L.length).map f
  | [], _ => rfl
  | a :: L, h => by
    have ⟨ha, hL⟩ := List.nodup_cons.mp h
    have step : L.map (fun i => f ((a :: L).idxOf i)) = L.map (fun i => (f ∘ Nat.succ) (L.idxOf i)) := by
      apply List.map_congr_left; intro i hi
      have : a ≠ i := fun e => ha (e ▸ hi)
      simp only [idxOf_cons_ne this, Function.comp, Nat.succ_eq_add_one]
    simp only [List.map_cons, List.idxOf_cons_self, List.length_cons, List.range_succ_eq_map,
      List.map_map]
    rw [step, map_idxOf (f ∘ Nat.succ) L hL]

theorem map_range_getD_take (s : List Nat) (k : Nat) (hk : k ≤ s.length) :
    (List.range k).map (fun r => s.getD r 0) = s.take k := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_map, List.getElem?_take]
  by_cases hi : i < k
  · simp [List.getElem?_range hi, hi, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  · simp [hi, List.getElem?_eq_none (show (List.range k).length ≤ i by simp; omega)]

theorem map_range_getD_drop (s : List Nat) (k m : Nat) (hm : k + m = s.length) :
    (List.range m).map (fun r => s.getD (k + r) 0) = s.drop k := by
  apply List.ext_getElem?; intro i
  simp only [List.getElem?_map, List.getElem?_drop]
  by_cases hi : i < m
  · simp [List.getElem?_range hi, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  · simp [List.getElem?_eq_none (show (List.range m).length ≤ i by simp; omega),
      List.getElem?_eq_none (show s.length ≤ k + i by omega)]

theorem getD_map_range (f : Nat → Nat) {n i : Nat} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

/-! ### The adversary -/

/-- Runs the algorithm, answering the k-th new question (about an entry below n) with `s[k]`
and repeated questions consistently. Returns the entries asked about, in order, and the output. -/
def adv (n : Nat) (s : List Nat) : DT → List Nat → List Nat × Nat
  | .leaf o, Q => (Q, o)
  | .query i k, Q =>
    if i < n then
      if i ∈ Q then adv n s (k (s.getD (Q.idxOf i) 0)) Q
      else adv n s (k (s.getD Q.length 0)) (Q ++ [i])
    else adv n s (k 0) Q

theorem adv_spec (n : Nat) (s : List Nat) : ∀ (t : DT) (Q : List Nat),
    (∃ R, (adv n s t Q).1 = Q ++ R) ∧
    (Q.Nodup → (∀ i ∈ Q, i < n) → (adv n s t Q).1.Nodup ∧ ∀ i ∈ (adv n s t Q).1, i < n) ∧
    (∀ xs : List Nat, xs.length = n →
      (∀ i ∈ (adv n s t Q).1, xs.getD i 0 = s.getD ((adv n s t Q).1.idxOf i) 0) →
      t.eval xs = (adv n s t Q).2 ∧ ∀ i ∈ (adv n s t Q).1, i ∈ Q ∨ i ∈ t.reads xs)
  | .leaf o, Q => by
    refine ⟨⟨[], by simp [adv]⟩, fun h1 h2 => ⟨by simpa [adv] using h1, by simpa [adv] using h2⟩,
      fun xs _ _ => ⟨rfl, fun i hi => Or.inl (by simpa [adv] using hi)⟩⟩
  | .query i k, Q => by
    by_cases hin : i < n
    · by_cases hQ : i ∈ Q
      · -- repeated question: answered as before
        have e : adv n s (.query i k) Q = adv n s (k (s.getD (Q.idxOf i) 0)) Q := by
          simp [adv, hin, hQ]
        obtain ⟨⟨R, hR⟩, hnd, hev⟩ := adv_spec n s (k (s.getD (Q.idxOf i) 0)) Q
        rw [e]
        refine ⟨⟨R, hR⟩, hnd, fun xs hl hc => ?_⟩
        have hxi : xs.getD i 0 = s.getD (Q.idxOf i) 0 := by
          have := hc i (by rw [hR]; exact List.mem_append_left _ hQ)
          rwa [hR, idxOf_append_of_mem hQ] at this
        obtain ⟨h1, h2⟩ := hev xs hl hc
        refine ⟨by show (k (xs.getD i 0)).eval xs = _; rw [hxi]; exact h1, fun j hj => ?_⟩
        rcases h2 j hj with h | h
        · exact Or.inl h
        · exact Or.inr (by show j ∈ i :: (k (xs.getD i 0)).reads xs; rw [hxi]; exact List.mem_cons_of_mem _ h)
      · -- new question: the next adversary value
        have e : adv n s (.query i k) Q = adv n s (k (s.getD Q.length 0)) (Q ++ [i]) := by
          simp [adv, hin, hQ]
        obtain ⟨⟨R, hR⟩, hnd, hev⟩ := adv_spec n s (k (s.getD Q.length 0)) (Q ++ [i])
        rw [e]
        refine ⟨⟨i :: R, by rw [hR]; simp⟩, fun h1 h2 => hnd ?_ ?_, fun xs hl hc => ?_⟩
        · exact List.nodup_append.mpr ⟨h1, by simp, by simp; intro a ha e; exact hQ (e ▸ ha)⟩
        · intro j hj; simp at hj; rcases hj with hj | rfl; exact h2 j hj; exact hin
        · have hxi : xs.getD i 0 = s.getD Q.length 0 := by
            have := hc i (by rw [hR]; simp)
            rwa [hR, List.append_assoc, List.singleton_append, idxOf_append_of_not_mem hQ] at this
          obtain ⟨h1, h2⟩ := hev xs hl hc
          refine ⟨by show (k (xs.getD i 0)).eval xs = _; rw [hxi]; exact h1, fun j hj => ?_⟩
          rcases h2 j hj with h | h
          · simp at h; rcases h with h | rfl
            · exact Or.inl h
            · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inr (by show j ∈ i :: (k (xs.getD i 0)).reads xs; rw [hxi]; exact List.mem_cons_of_mem _ h)
    · -- a question outside the input: the answer is 0 on every input of length n
      have e : adv n s (.query i k) Q = adv n s (k 0) Q := by simp [adv, hin]
      obtain ⟨hpre, hnd, hev⟩ := adv_spec n s (k 0) Q
      rw [e]
      refine ⟨hpre, hnd, fun xs hl hc => ?_⟩
      have hxi : xs.getD i 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show xs.length ≤ i by omega)]
      obtain ⟨h1, h2⟩ := hev xs hl hc
      refine ⟨by show (k (xs.getD i 0)).eval xs = _; rw [hxi]; exact h1, fun j hj => ?_⟩
      rcases h2 j hj with h | h
      · exact Or.inl h
      · exact Or.inr (by show j ∈ i :: (k (xs.getD i 0)).reads xs; rw [hxi]; exact List.mem_cons_of_mem _ h)

/-! ### The adversary's values -/

/-- t = (n-3)/4 copies plus one of 1 and 2, t copies of 3 and 4, then r = (n-3) % 4 single
values 5, 6, 7. Length n - 1; the n-th value (3 or 4) decides the answer. -/
def advSeq (n : Nat) : List Nat :=
  List.replicate ((n - 3) / 4 + 1) 1 ++ List.replicate ((n - 3) / 4 + 1) 2 ++
  List.replicate ((n - 3) / 4) 3 ++ List.replicate ((n - 3) / 4) 4 ++
  (List.range ((n - 3) % 4)).map (· + 5)

theorem advSeq_length (n : Nat) (hn : 7 ≤ n) : (advSeq n).length = n - 1 := by
  simp [advSeq]; omega

theorem advSeq_lt (n : Nat) : ∀ v ∈ advSeq n, v < 8 := by
  intro v hv
  simp [advSeq, List.mem_replicate] at hv
  omega

theorem count_pads (m v : Nat) (hm : m ≤ 3) :
    ((List.range m).map (· + 5)).count v = if 5 ≤ v ∧ v < m + 5 then 1 else 0 := by
  have hnd : ((List.range m).map (· + 5)).Nodup :=
    List.Pairwise.map (· + 5) (fun a b h e => h (by simp at e; omega)) List.nodup_range
  rw [hnd.count]
  simp only [List.mem_map, List.mem_range]
  by_cases h : 5 ≤ v ∧ v < m + 5
  · simp [h]; refine ⟨v - 5, ?_, ?_⟩ <;> omega
  · simp [h]; intro x hx e; omega

/-- Counts of the full adversary input (`advSeq n` plus a last value z ∈ {3, 4}). -/
theorem advSeq_count (n v : Nat) :
    (advSeq n).count v =
      (if v = 1 then (n - 3) / 4 + 1 else 0) + (if v = 2 then (n - 3) / 4 + 1 else 0) +
      (if v = 3 then (n - 3) / 4 else 0) + (if v = 4 then (n - 3) / 4 else 0) +
      (if 5 ≤ v ∧ v < (n - 3) % 4 + 5 then 1 else 0) := by
  have hp := count_pads ((n - 3) % 4) v (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
  simp only [advSeq, List.count_append, List.count_replicate, beq_iff_eq, hp]
  by_cases h1 : v = 1 <;> by_cases h2 : v = 2 <;> by_cases h3 : v = 3 <;> by_cases h4 : v = 4 <;>
    simp_all <;> omega

/-- In a completion (last value z ∈ {3, 4}), 1, 2 and z occur (n-3)/4 + 1 times... -/
theorem adv_full_top (n z v : Nat) (hz : z = 3 ∨ z = 4) (hv : v = 1 ∨ v = 2 ∨ v = z) :
    (advSeq n).count v + (if z = v then 1 else 0) = (n - 3) / 4 + 1 := by
  rw [advSeq_count]
  rcases hz with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp

/-- ... and every other ID strictly fewer times (for n ≥ 7). -/
theorem adv_full_rest (n z v : Nat) (hn : 7 ≤ n) (hz : z = 3 ∨ z = 4)
    (h1 : v ≠ 1) (h2 : v ≠ 2) (h3 : v ≠ z) :
    (advSeq n).count v + (if z = v then 1 else 0) < (n - 3) / 4 + 1 := by
  rw [advSeq_count]
  have hp : (if 5 ≤ v ∧ v < (n - 3) % 4 + 5 then 1 else 0) ≤ 1 := by split <;> omega
  have hT : 1 ≤ (n - 3) / 4 := by omega
  rcases hz with rfl | rfl <;> (repeat' split) <;> omega

/-! ### The lower bound -/

theorem lower_bound (n M : Nat) (hn : 7 ≤ n) (hM : 8 ≤ M) (t : DT) (ht : t.Correct n M) :
    ∃ xs : List Nat, xs.length = n ∧ Bounded M xs ∧ ∀ i < n, i ∈ t.reads xs := by
  let s := advSeq n
  have hs : s.length = n - 1 := advSeq_length n hn
  obtain ⟨_, hnd, hev⟩ := adv_spec n s t []
  have ⟨hQnd, hQlt⟩ := hnd List.nodup_nil (by simp)
  let Q := (adv n s t []).1
  -- every entry is asked about
  have hall : ∀ j < n, j ∈ Q := by
    intro j hj
    refine Classical.byContradiction fun hjQ => ?_
    let U := (List.range n).filter (fun i => !(decide (i ∈ Q)) && !(i == j))
    have hUnd : U.Nodup := List.nodup_range.sublist List.filter_sublist
    have hmemU : ∀ i, i ∈ U ↔ i < n ∧ i ∉ Q ∧ i ≠ j := by
      intro i; simp [U, List.mem_filter]
    have hperm : (List.range n).Perm (Q ++ j :: U) := by
      apply perm_of_nodup_mem List.nodup_range
      · refine List.nodup_append.mpr ⟨hQnd, List.nodup_cons.mpr ⟨fun h => ((hmemU j).mp h).2.2 rfl, hUnd⟩, ?_⟩
        intro a ha b hb e; subst e
        simp at hb; rcases hb with rfl | hb
        · exact hjQ ha
        · exact ((hmemU a).mp hb).2.1 ha
      · intro i; simp only [List.mem_range, List.mem_append, List.mem_cons, hmemU]
        constructor
        · intro hi; by_cases h1 : i ∈ Q; · exact Or.inl h1
          by_cases h2 : i = j; · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr ⟨hi, h1, h2⟩)
        · rintro (h | rfl | ⟨h, _, _⟩); exact hQlt i h; exact hj; exact h
    have hlen := hperm.length_eq
    simp only [List.length_range, List.length_append, List.length_cons] at hlen
    -- the two completions: entry j is z, the other unread entries continue the sequence
    let k := Q.length
    let fill (z : Nat) (i : Nat) : Nat :=
      if i ∈ Q then s.getD (Q.idxOf i) 0 else if i = j then z else s.getD (k + U.idxOf i) 0
    let xs (z : Nat) : List Nat := (List.range n).map (fill z)
    have hxs_len : ∀ z, (xs z).length = n := fun z => by simp [xs]
    have hcons : ∀ z, ∀ i ∈ Q, (xs z).getD i 0 = s.getD (Q.idxOf i) 0 := by
      intro z i hi
      show ((List.range n).map (fill z)).getD i 0 = _
      rw [getD_map_range _ (hQlt i hi)]; simp only [fill, if_pos hi]
    have hcount : ∀ z v, (xs z).count v = s.count v + (if z = v then 1 else 0) := by
      intro z v
      have h1 : (xs z).count v = ((Q ++ j :: U).map (fill z)).count v :=
        (hperm.map (fill z)).count_eq v
      have hQm : Q.map (fill z) = s.take k := by
        have e1 : Q.map (fill z) = Q.map (fun i => (fun r => s.getD r 0) (Q.idxOf i)) :=
          List.map_congr_left (fun i hi => by simp only [fill, if_pos hi])
        exact (e1.trans (map_idxOf (fun r => s.getD r 0) Q hQnd)).trans (map_range_getD_take s k (by omega))
      have hUm : U.map (fill z) = s.drop k := by
        have e1 : U.map (fill z) = U.map (fun i => (fun r => s.getD (k + r) 0) (U.idxOf i)) :=
          List.map_congr_left (fun i hi => by
            have := (hmemU i).mp hi; simp only [fill, if_neg this.2.1, if_neg this.2.2])
        exact (e1.trans (map_idxOf (fun r => s.getD (k + r) 0) U hUnd)).trans
          (map_range_getD_drop s k U.length (by omega))
      have hfj : fill z j = z := by simp [fill, hjQ]
      rw [h1, List.map_append, List.map_cons, List.count_append, List.count_cons, hQm, hUm, hfj]
      have := congrArg (List.count v) (List.take_append_drop k s)
      rw [List.count_append] at this
      simp only [beq_iff_eq]
      omega
    have hstrict : ∀ z, (z = 3 ∨ z = 4) → StrictTop3 (xs z) 1 2 z := by
      intro z hz
      have hc : ∀ v, cnt (xs z) v = s.count v + (if z = v then 1 else 0) := hcount z
      have top : ∀ v, (v = 1 ∨ v = 2 ∨ v = z) → cnt (xs z) v = (n - 3) / 4 + 1 :=
        fun v hv => (hc v).trans (adv_full_top n z v hz hv)
      have m : ∀ v, (v = 1 ∨ v = 2 ∨ v = z) → v ∈ xs z := fun v hv =>
        List.count_pos_iff.mp (show 0 < cnt (xs z) v by rw [top v hv]; omega)
      have hz1 : (1 : Nat) ≠ z := by omega
      have hz2 : (2 : Nat) ≠ z := by omega
      refine ⟨by decide, hz1, hz2, m 1 (Or.inl rfl), m 2 (Or.inr (Or.inl rfl)),
        m z (Or.inr (Or.inr rfl)), fun v h1 h2 h3 => ?_⟩
      have := adv_full_rest n z v hn hz h1 h2 h3
      rw [← hc v] at this
      rw [top 1 (Or.inl rfl), top 2 (Or.inr (Or.inl rfl)), top z (Or.inr (Or.inr rfl))]
      exact ⟨this, this, this⟩
    have hbd : ∀ z, z < 8 → Bounded M (xs z) := by
      intro z hz v hv
      simp only [xs, List.mem_map, List.mem_range] at hv
      obtain ⟨i, _, rfl⟩ := hv
      simp only [fill]
      have getD_lt : ∀ r, s.getD r 0 < 8 := fun r => by
        simp only [List.getD_eq_getElem?_getD]
        cases h : s[r]? with
        | none => simp
        | some w => simpa using advSeq_lt n w (List.mem_of_getElem? h)
      split; · exact Nat.lt_of_lt_of_le (getD_lt _) hM
      split; · omega
      exact Nat.lt_of_lt_of_le (getD_lt _) hM
    -- both completions agree with everything the algorithm saw, so it outputs the same value
    have e3 := (hev (xs 3) (hxs_len 3) (hcons 3)).1
    have e4 := (hev (xs 4) (hxs_len 4) (hcons 4)).1
    have r3 := ht (xs 3) (hxs_len 3) (hbd 3 (by decide)) 1 2 3 (hstrict 3 (Or.inl rfl))
    have r4 := ht (xs 4) (hxs_len 4) (hbd 4 (by decide)) 1 2 4 (hstrict 4 (Or.inr rfl))
    omega
  -- an input that agrees with the adversary: every entry is read on it
  let ys := (List.range n).map (fun i => s.getD (Q.idxOf i) 0)
  have hys : ∀ i ∈ Q, ys.getD i 0 = s.getD (Q.idxOf i) 0 := fun i hi =>
    getD_map_range (fun i => s.getD (Q.idxOf i) 0) (hQlt i hi)
  refine ⟨ys, by simp [ys], ?_, fun i hi => ?_⟩
  · intro v hv
    simp only [ys, List.mem_map, List.mem_range] at hv
    obtain ⟨i, _, rfl⟩ := hv
    simp only [List.getD_eq_getElem?_getD]
    cases h : s[Q.idxOf i]? with
    | none => simp; omega
    | some w => simpa using Nat.lt_of_lt_of_le (advSeq_lt n w (List.mem_of_getElem? h)) hM
  · rcases (hev ys (by simp [ys]) hys).2 i (hall i hi) with h | h
    · simp at h
    · exact h

/-! ### The matching algorithm: read every entry once, then count -/

/-- Reads entries 0, 1, ..., n-1 once each, then runs the counting-array algorithm. -/
def readAll (M n : Nat) : DT := go n []
where
  go : Nat → List Nat → DT
    | 0, acc => .leaf ((answerOf (solveHist M acc.reverse)).getD 0)
    | k + 1, acc => .query (n - (k + 1)) (fun v => go k (v :: acc))

theorem readAll_go (M n : Nat) (xs : List Nat) (hl : xs.length = n) :
    ∀ k acc, k ≤ n → acc.reverse = xs.take (n - k) →
      (readAll.go M n k acc).eval xs = (answerOf (solveHist M xs)).getD 0 ∧
      (readAll.go M n k acc).reads xs = (List.range k).map (· + (n - k))
  | 0, acc, _, h => by
    simp [readAll.go, DT.eval, DT.reads, h, ← hl]
  | k + 1, acc, hk, h => by
    have hv : (xs.getD (n - (k + 1)) 0 :: acc).reverse = xs.take (n - k) := by
      rw [List.reverse_cons, h]
      apply List.ext_getElem?; intro i
      simp only [List.getElem?_append, List.getElem?_take, List.length_take, List.getD_eq_getElem?_getD]
      by_cases h1 : i < n - (k + 1)
      · simp [h1, show i < n - k by omega, hl]
      · by_cases h2 : i = n - (k + 1)
        · subst h2; simp [hl, show n - (k + 1) < n - k by omega]
          rw [List.getElem?_eq_getElem (by omega)]; simp
        · simp [h1, hl, show ¬ i < n - k by omega]
          intro h3; omega
    obtain ⟨e1, e2⟩ := readAll_go M n xs hl k _ (by omega) hv
    refine ⟨e1, ?_⟩
    show (n - (k + 1)) :: (readAll.go M n k (xs.getD (n - (k + 1)) 0 :: acc)).reads xs = _
    rw [e2, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · omega
    · apply List.map_congr_left; intro i _; simp; omega

theorem readAll_correct (M n : Nat) : (readAll M n).Correct n M := by
  intro xs hl hb a b c hs
  have := (readAll_go M n xs hl n [] (Nat.le_refl _) (by simp)).1
  simp only [readAll] at *
  rw [this, solveHist_answer M xs hb hs]; rfl

/-- It reads every entry exactly once. -/
theorem readAll_reads (M n : Nat) (xs : List Nat) (hl : xs.length = n) :
    (readAll M n).reads xs = List.range n := by
  have := (readAll_go M n xs hl n [] (Nat.le_refl _) (by simp)).2
  simp only [readAll]; rw [this]; simp

end Day01
