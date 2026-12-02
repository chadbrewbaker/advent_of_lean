/-
Day 1, part 2: lower bound and matching algorithm. AI-assisted (Claude), human review required.

The adversary of part 1, factored out: `adv_completion` says that if an algorithm stops with
entry j unread, then for ANY value z there is an input that agrees with everything it saw (so it
gives the same output) and whose counts are those of the adversary's sequence plus one z.

`lower_bound2`: for n ≥ 10 and IDs below any M ≥ 6, every algorithm that finds the three least
common IDs reads all n entries on some input. The adversary hands out 1, 2, 3, 3, 4, 4, 5, 5, ...
If the last unread entry is 3, the three rarest are 1, 2, 4 (answer 8). If it is 4, they are
1, 2, 3 (answer 6).
`readAll2_correct`, `readAll2_reads`: reading each entry once and selecting is correct with n reads.
-/
import Day01.Lower
import Day01.Part2

namespace Day01

theorem adv_completion (n : Nat) (s : List Nat) (hs : s.length + 1 = n) (t : DT) (j : Nat)
    (hj : j < n) (hjQ : j ∉ (adv n s t []).1) (z : Nat) :
    ∃ xs : List Nat, xs.length = n ∧ t.eval xs = (adv n s t []).2 ∧
      ∀ v, xs.count v = s.count v + (if z = v then 1 else 0) := by
  obtain ⟨_, hnd, hev⟩ := adv_spec n s t []
  have ⟨hQnd, hQlt⟩ := hnd List.nodup_nil (by simp)
  let Q := (adv n s t []).1
  change j ∉ Q at hjQ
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
  exact ⟨xs z, hxs_len z, (hev (xs z) (hxs_len z) (hcons z)).1, hcount z⟩

/-- When every entry is asked about, some input agreeing with the adversary makes the algorithm
read all of them. -/
theorem adv_all_read (n : Nat) (s : List Nat) (t : DT) (hs : ∀ v ∈ s, v < 8)
    (hall : ∀ j < n, j ∈ (adv n s t []).1) (M : Nat) (hM : 8 ≤ M) :
    ∃ xs : List Nat, xs.length = n ∧ Bounded M xs ∧ ∀ i < n, i ∈ t.reads xs := by
  obtain ⟨_, hnd, hev⟩ := adv_spec n s t []
  have ⟨_, hQlt⟩ := hnd List.nodup_nil (by simp)
  let Q := (adv n s t []).1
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
    | some w => simpa using Nat.lt_of_lt_of_le (hs w (List.mem_of_getElem? h)) hM
  · rcases (hev ys (by simp [ys]) hys).2 i (hall i hi) with h | h
    · simp at h
    · exact h

/-! ### Part 2 -/

/-- Correct for part 2 on every input of length `n` with IDs below `M` that has an answer. -/
def DT.Correct2 (t : DT) (n M : Nat) : Prop :=
  ∀ xs : List Nat, xs.length = n → Bounded M xs →
    ∀ a b c, StrictBot3 xs a b c → t.eval xs = a * b * c

/-- 1, 2, 3, 3, 4, 4, then n − 7 copies of 5 (length n − 1). -/
def advSeq2 (n : Nat) : List Nat := [1, 2, 3, 3, 4, 4] ++ List.replicate (n - 7) 5

theorem advSeq2_count (n v : Nat) :
    (advSeq2 n).count v =
      (if v = 1 then 1 else 0) + (if v = 2 then 1 else 0) + (if v = 3 then 2 else 0) +
      (if v = 4 then 2 else 0) + (if v = 5 then n - 7 else 0) := by
  simp only [advSeq2, List.count_append, List.count_replicate, List.count_cons, List.count_nil,
    beq_iff_eq]
  by_cases h1 : v = 1 <;> by_cases h2 : v = 2 <;> by_cases h3 : v = 3 <;> by_cases h4 : v = 4 <;>
    by_cases h5 : v = 5 <;> simp_all <;> omega

/-- In a completion (last value z ∈ {3, 4}) the three rarest are 1, 2 and the other of 3, 4. -/
theorem adv2_strict (n z : Nat) (hn : 10 ≤ n) (hz : z = 3 ∨ z = 4) (xs : List Nat)
    (hc : ∀ v, xs.count v = (advSeq2 n).count v + (if z = v then 1 else 0)) :
    StrictBot3 xs 1 2 (7 - z) := by
  have c : ∀ v, cnt xs v = (if v = 1 then 1 else 0) + (if v = 2 then 1 else 0) +
      (if v = 3 then 2 else 0) + (if v = 4 then 2 else 0) + (if v = 5 then n - 7 else 0) +
      (if z = v then 1 else 0) := fun v => by rw [cnt, hc v, advSeq2_count]
  have m : ∀ v, 0 < cnt xs v → v ∈ xs := fun v h => List.count_pos_iff.mp h
  rcases hz with rfl | rfl <;>
  refine ⟨by decide, by decide, by decide, m 1 (by rw [c 1]; simp), m 2 (by rw [c 2]; simp),
    m _ (by rw [c _]; simp), fun v hv h1 h2 h3 => ?_⟩ <;>
  · have pv : 0 < cnt xs v := List.count_pos_iff.mpr hv
    rw [c v] at pv
    simp only [c]
    by_cases e3 : v = 3 <;> by_cases e4 : v = 4 <;> by_cases e5 : v = 5 <;> simp_all [eq_comm] <;> omega

theorem lower_bound2 (n M : Nat) (hn : 10 ≤ n) (hM : 8 ≤ M) (t : DT) (ht : t.Correct2 n M) :
    ∃ xs : List Nat, xs.length = n ∧ Bounded M xs ∧ ∀ i < n, i ∈ t.reads xs := by
  let s := advSeq2 n
  have hs : s.length + 1 = n := by simp [s, advSeq2]; omega
  have hlt : ∀ v ∈ s, v < 8 := by intro v hv; simp [s, advSeq2, List.mem_replicate] at hv; omega
  refine adv_all_read n s t hlt (fun j hj => Classical.byContradiction fun hjQ => ?_) M hM
  have bd : ∀ xs : List Nat, ∀ z, z < 8 → (∀ v, xs.count v = s.count v + (if z = v then 1 else 0)) →
      Bounded M xs := by
    intro xs z hz hc v hv
    have hcv := hc v
    have pos : 0 < xs.count v := List.count_pos_iff.mpr hv
    by_cases e : z = v
    · subst e; omega
    · rw [if_neg e] at hcv
      have : v ∈ s := List.count_pos_iff.mp (by omega)
      have := hlt v this; omega
  obtain ⟨x3, l3, e3, c3⟩ := adv_completion n s hs t j hj hjQ 3
  obtain ⟨x4, l4, e4, c4⟩ := adv_completion n s hs t j hj hjQ 4
  have r3 := ht x3 l3 (bd x3 3 (by decide) c3) 1 2 4 (adv2_strict n 3 hn (Or.inl rfl) x3 c3)
  have r4 := ht x4 l4 (bd x4 4 (by decide) c4) 1 2 3 (adv2_strict n 4 hn (Or.inr rfl) x4 c4)
  omega

/-! ### Matching algorithm: read every entry once, then select -/

/-- Reads entries 0, 1, ..., n-1 once each, then applies `solve` to what it read. -/
def readAllWith (solve : List Nat → Nat) (n : Nat) : DT := go n []
where
  go : Nat → List Nat → DT
    | 0, acc => .leaf (solve acc.reverse)
    | k + 1, acc => .query (n - (k + 1)) (fun v => go k (v :: acc))

theorem readAllWith_go (solve : List Nat → Nat) (n : Nat) (xs : List Nat) (hl : xs.length = n) :
    ∀ k acc, k ≤ n → acc.reverse = xs.take (n - k) →
      (readAllWith.go solve n k acc).eval xs = solve xs ∧
      (readAllWith.go solve n k acc).reads xs = (List.range k).map (· + (n - k))
  | 0, acc, _, h => by
    simp [readAllWith.go, DT.eval, DT.reads, h, ← hl]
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
    obtain ⟨e1, e2⟩ := readAllWith_go solve n xs hl k _ (by omega) hv
    refine ⟨e1, ?_⟩
    show (n - (k + 1)) :: (readAllWith.go solve n k (xs.getD (n - (k + 1)) 0 :: acc)).reads xs = _
    rw [e2, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · omega
    · apply List.map_congr_left; intro i _; simp; omega

def readAll2 (n : Nat) : DT := readAllWith (fun xs => (answerOf (bot3Distinct xs)).getD 0) n

theorem readAll2_correct (n M : Nat) : (readAll2 n).Correct2 n M := by
  intro xs hl _ a b c hs
  have := (readAllWith_go (fun xs => (answerOf (bot3Distinct xs)).getD 0) n xs hl n []
    (Nat.le_refl _) (by simp)).1
  simp only [readAll2, readAllWith] at *
  rw [this, bot3Distinct_answer xs hs]; rfl

theorem readAll2_reads (n : Nat) (xs : List Nat) (hl : xs.length = n) :
    (readAll2 n).reads xs = List.range n := by
  have := (readAllWith_go (fun xs => (answerOf (bot3Distinct xs)).getD 0) n xs hl n [] (Nat.le_refl _) (by simp)).2
  simp only [readAll2, readAllWith]; rw [this]; simp

end Day01
