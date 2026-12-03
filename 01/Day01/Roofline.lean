/-
Day 1: a provable floor on running time (roofline). AI-assisted (Claude), human review required.

Machine-level model: the input is the file's bytes in memory, in the puzzle's fixed-width format
(three digits and a newline per ID: `enc`). An algorithm reads bytes (a decision tree `DT` over
byte positions, as in `Day01.Lower`); on the machine its byte reads are served by 16-byte vector
loads, and at most `c` loads issue per cycle.

* `tr_eval`, `tr_reads`   : a byte algorithm is simulated by an entry algorithm that reads entry
                            k / 4 whenever it reads byte k.
* `byte_lower_bound`(2)   : so any correct byte algorithm (part 1 / part 2) reads some byte of
                            EVERY record on some input (from `lower_bound` / `lower_bound2`).
* `cover_bound`           : one 16-byte load spans at most 5 records, so n records need ≥ n/5 loads.
* `bottleneck`            : at most c loads per cycle: loads ≤ c · cycles (the roofline/bottleneck
                            law; `PerfLean.Roofline.time_lower_finset` is the general real form).
* `roofline` / `roofline2`: any correct algorithm takes ≥ n / (5c) cycles on some input.
* `roofline_input`        : n = 1970, c = 3 loads per cycle: at least 132 cycles, for either part.

This is a floor for every algorithm, not a model of our code: the measured implementation sits
above it, and `01/perf/README.md` reports the gap with hardware counters.
-/
import Day01.Lower
import Day01.Part2Lower

namespace Day01

/-! ### The fixed-width encoding -/

/-- One record: three digits and a newline (bytes as numbers). -/
def encRec (v : Nat) : List Nat := [48 + v / 100 % 10, 48 + v / 10 % 10, 48 + v % 10, 10]

/-- Byte `r` (0..3) of the record of `v`. -/
def recByte (v r : Nat) : Nat := (encRec v).getD r 0

def enc : List Nat → List Nat
  | [] => []
  | v :: vs => encRec v ++ enc vs

theorem enc_length : ∀ ids : List Nat, (enc ids).length = 4 * ids.length
  | [] => rfl
  | v :: vs => by simp [enc, encRec, enc_length vs]; omega

theorem enc_getD : ∀ (ids : List Nat) (k : Nat), (enc ids).getD k 0 =
    if k < 4 * ids.length then recByte (ids.getD (k / 4) 0) (k % 4) else 0
  | [], k => by simp [enc]
  | v :: vs, k => by
    by_cases hk : k < 4
    · have h1 : k / 4 = 0 := by omega
      have h2 : k % 4 = k := by omega
      simp only [enc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [encRec]; omega : k < (encRec v).length)]
      simp [h1, h2, recByte, List.getD_eq_getElem?_getD, show k < 4 * (vs.length + 1) by omega]
    · have e := enc_getD vs (k - 4)
      have hl : (encRec v).length = 4 := by simp [encRec]
      simp only [enc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (encRec v).length ≤ k), hl] at e ⊢
      rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD] at *
      rw [e]
      have h1 : (k - 4) / 4 = k / 4 - 1 := by omega
      have h2 : (k - 4) % 4 = k % 4 := by omega
      have h3 : (k - 4 < 4 * vs.length) ↔ (k < 4 * (vs.length + 1)) := by omega
      simp only [List.length_cons, h1, h2]
      by_cases hc : k < 4 * (vs.length + 1)
      · have hc' : k - 4 < 4 * vs.length := h3.mpr hc
        simp only [hc, hc', if_true]
        congr 1
        obtain ⟨j, hj⟩ : ∃ j, k / 4 = j + 1 := ⟨k / 4 - 1, by omega⟩
        rw [hj]; simp [List.getD_eq_getElem?_getD]
      · have hc' : ¬ (k - 4 < 4 * vs.length) := fun h => hc (h3.mp h)
        simp [hc, hc']

/-! ### Simulating a byte algorithm by an entry algorithm -/

/-- Reading byte k < 4n becomes reading entry k / 4 and computing the byte from it; bytes past
the end are 0 and need no read. -/
def tr (n : Nat) : DT → DT
  | .leaf o => .leaf o
  | .query k f =>
    if k < 4 * n then .query (k / 4) (fun v => tr n (f (recByte v (k % 4)))) else tr n (f 0)

theorem tr_spec (n : Nat) (ids : List Nat) (hl : ids.length = n) : ∀ t : DT,
    (tr n t).eval ids = t.eval (enc ids) ∧
    ∀ i ∈ (tr n t).reads ids, ∃ k ∈ t.reads (enc ids), k / 4 = i
  | .leaf o => ⟨rfl, by simp [tr, DT.reads]⟩
  | .query k f => by
    have hb : (enc ids).getD k 0 = if k < 4 * n then recByte (ids.getD (k / 4) 0) (k % 4) else 0 := by
      rw [enc_getD, hl]
    by_cases hk : k < 4 * n
    · rw [if_pos hk] at hb
      obtain ⟨e1, e2⟩ := tr_spec n ids hl (f (recByte (ids.getD (k / 4) 0) (k % 4)))
      refine ⟨?_, ?_⟩
      · simp only [tr, if_pos hk, DT.eval, hb]; exact e1
      · intro i hi
        simp only [tr, if_pos hk, DT.reads, List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact ⟨k, by simp [DT.reads], rfl⟩
        · obtain ⟨k', hk', e⟩ := e2 i hi
          exact ⟨k', by simp only [DT.reads, hb, List.mem_cons]; exact Or.inr hk', e⟩
    · rw [if_neg hk] at hb
      obtain ⟨e1, e2⟩ := tr_spec n ids hl (f 0)
      refine ⟨?_, ?_⟩
      · simp only [tr, if_neg hk, DT.eval, hb]; exact e1
      · intro i hi
        simp only [tr, if_neg hk] at hi
        obtain ⟨k', hk', e⟩ := e2 i hi
        exact ⟨k', by simp only [DT.reads, hb, List.mem_cons]; exact Or.inr hk', e⟩

/-- Correct on every fixed-width file of `n` records (IDs below 1000) that has a part-1 answer. -/
def ByteCorrect (t : DT) (n : Nat) : Prop :=
  ∀ ids : List Nat, ids.length = n → Bounded 1000 ids →
    ∀ a b c, StrictTop3 ids a b c → t.eval (enc ids) = a * b * c

def ByteCorrect2 (t : DT) (n : Nat) : Prop :=
  ∀ ids : List Nat, ids.length = n → Bounded 1000 ids →
    ∀ a b c, StrictBot3 ids a b c → t.eval (enc ids) = a * b * c

theorem byte_lower_bound (t : DT) (n : Nat) (hn : 7 ≤ n) (ht : ByteCorrect t n) :
    ∃ ids : List Nat, ids.length = n ∧ Bounded 1000 ids ∧
      ∀ i < n, ∃ k ∈ t.reads (enc ids), k / 4 = i := by
  have hc : (tr n t).Correct n 1000 := by
    intro ids hl hb a b c hs
    rw [(tr_spec n ids hl t).1]; exact ht ids hl hb a b c hs
  obtain ⟨ids, hl, hb, hall⟩ := lower_bound n 1000 hn (by decide) (tr n t) hc
  exact ⟨ids, hl, hb, fun i hi => (tr_spec n ids hl t).2 i (hall i hi)⟩

theorem byte_lower_bound2 (t : DT) (n : Nat) (hn : 10 ≤ n) (ht : ByteCorrect2 t n) :
    ∃ ids : List Nat, ids.length = n ∧ Bounded 1000 ids ∧
      ∀ i < n, ∃ k ∈ t.reads (enc ids), k / 4 = i := by
  have hc : (tr n t).Correct2 n 1000 := by
    intro ids hl hb a b c hs
    rw [(tr_spec n ids hl t).1]; exact ht ids hl hb a b c hs
  obtain ⟨ids, hl, hb, hall⟩ := lower_bound2 n 1000 hn (by decide) (tr n t) hc
  exact ⟨ids, hl, hb, fun i hi => (tr_spec n ids hl t).2 i (hall i hi)⟩

/-! ### Loads: one 16-byte load spans at most 5 records -/

theorem countBelow_mono (p q : Nat → Bool) : ∀ n, (∀ i < n, p i = true → q i = true) →
    countBelow p n ≤ countBelow q n
  | 0, _ => Nat.le_refl _
  | n + 1, h => by
    have ih := countBelow_mono p q n (fun i hi => h i (by omega))
    simp only [countBelow]
    by_cases hp : p n = true
    · simp [hp, h n (by omega) hp]; omega
    · cases hq : q n <;> simp [hp, hq] <;> omega

theorem countBelow_or (p q : Nat → Bool) : ∀ n,
    countBelow (fun i => p i || q i) n ≤ countBelow p n + countBelow q n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have ih := countBelow_or p q n
    simp only [countBelow]
    by_cases hp : p n = true <;> by_cases hq : q n = true <;> simp [hp, hq] <;> omega

/-- Records `s/4 .. s/4 + 4`: those a 16-byte load starting at byte `s` can touch. -/
def covers (s i : Nat) : Bool := s / 4 ≤ i && i ≤ s / 4 + 4

theorem countBelow_covers (s : Nat) : ∀ n, countBelow (covers s) n ≤ 5 := by
  suffices ∀ n, countBelow (covers s) n = min n (s / 4 + 5) - min n (s / 4) by
    intro n; rw [this n]; omega
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countBelow, ih, covers]
    by_cases h1 : s / 4 ≤ n <;> by_cases h2 : n ≤ s / 4 + 4 <;> simp [h1, h2] <;> omega

def coveredBy (S : List Nat) (i : Nat) : Bool := S.any (fun s => covers s i)

theorem countBelow_coveredBy : ∀ (S : List Nat) (n : Nat), countBelow (coveredBy S) n ≤ 5 * S.length
  | [], n => by
    have : countBelow (coveredBy []) n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [countBelow, ih, coveredBy]
    omega
  | s :: S, n => by
    have h1 := countBelow_or (covers s) (coveredBy S) n
    have h2 := countBelow_covers s n
    have h3 := countBelow_coveredBy S n
    have e : countBelow (coveredBy (s :: S)) n = countBelow (fun i => covers s i || coveredBy S i) n := rfl
    rw [e]; simp only [List.length_cons]; omega

theorem countBelow_true : ∀ n, countBelow (fun _ => true) n = n
  | 0 => rfl
  | n + 1 => by simp [countBelow, countBelow_true n]

/-- If every record below n is touched by one of the loads `S` (16 bytes from each start), then
there are at least n / 5 loads. -/
theorem cover_bound (n : Nat) (S : List Nat)
    (h : ∀ i < n, ∃ s ∈ S, s / 4 ≤ i ∧ i ≤ s / 4 + 4) : n ≤ 5 * S.length := by
  have := countBelow_mono (fun _ => true) (coveredBy S) n (fun i hi _ => by
    obtain ⟨s, hs, h1, h2⟩ := h i hi
    simp only [coveredBy, List.any_eq_true, covers, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨s, hs, h1, h2⟩)
  rw [countBelow_true] at this
  exact Nat.le_trans this (countBelow_coveredBy S n)

/-! ### The bottleneck law -/

/-- `sched` lists how many loads issue in each cycle. At most `c` per cycle: total ≤ c · cycles. -/
theorem bottleneck (sched : List Nat) (c : Nat) (h : ∀ x ∈ sched, x ≤ c) :
    sched.sum ≤ c * sched.length := by
  induction sched with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    have := h x (List.mem_cons_self ..)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.mul_succ]; omega

/-! ### The roofline -/

/-- Any correct algorithm (part 1), on some input, whatever 16-byte loads `S` serve its byte
reads and however they are scheduled (`sched`, at most `c` loads per cycle), needs
`n ≤ 5 · c · cycles`. -/
theorem roofline (t : DT) (n : Nat) (hn : 7 ≤ n) (ht : ByteCorrect t n) :
    ∃ ids : List Nat, ids.length = n ∧ Bounded 1000 ids ∧
      ∀ (S sched : List Nat) (c : Nat),
        (∀ k ∈ t.reads (enc ids), ∃ s ∈ S, s ≤ k ∧ k < s + 16) →
        S.length ≤ sched.sum → (∀ x ∈ sched, x ≤ c) →
        n ≤ 5 * c * sched.length := by
  obtain ⟨ids, hl, hb, hall⟩ := byte_lower_bound t n hn ht
  refine ⟨ids, hl, hb, fun S sched c hS hsum hc => ?_⟩
  have h1 : n ≤ 5 * S.length := cover_bound n S (fun i hi => by
    obtain ⟨k, hk, e⟩ := hall i hi
    obtain ⟨s, hs, h1, h2⟩ := hS k hk
    exact ⟨s, hs, by omega, by omega⟩)
  have h2 := bottleneck sched c hc
  rw [Nat.mul_assoc]; exact Nat.le_trans h1 (Nat.mul_le_mul_left 5 (Nat.le_trans hsum h2))

theorem roofline2 (t : DT) (n : Nat) (hn : 10 ≤ n) (ht : ByteCorrect2 t n) :
    ∃ ids : List Nat, ids.length = n ∧ Bounded 1000 ids ∧
      ∀ (S sched : List Nat) (c : Nat),
        (∀ k ∈ t.reads (enc ids), ∃ s ∈ S, s ≤ k ∧ k < s + 16) →
        S.length ≤ sched.sum → (∀ x ∈ sched, x ≤ c) →
        n ≤ 5 * c * sched.length := by
  obtain ⟨ids, hl, hb, hall⟩ := byte_lower_bound2 t n hn ht
  refine ⟨ids, hl, hb, fun S sched c hS hsum hc => ?_⟩
  have h1 : n ≤ 5 * S.length := cover_bound n S (fun i hi => by
    obtain ⟨k, hk, e⟩ := hall i hi
    obtain ⟨s, hs, h1, h2⟩ := hS k hk
    exact ⟨s, hs, by omega, by omega⟩)
  have h2 := bottleneck sched c hc
  rw [Nat.mul_assoc]; exact Nat.le_trans h1 (Nat.mul_le_mul_left 5 (Nat.le_trans hsum h2))

/-- For this puzzle (1970 records) at 3 loads per cycle: at least 132 cycles, for either part. -/
theorem roofline_input (t : DT) (ht : ByteCorrect t 1970) :
    ∃ ids : List Nat, ids.length = 1970 ∧ Bounded 1000 ids ∧
      ∀ (S sched : List Nat),
        (∀ k ∈ t.reads (enc ids), ∃ s ∈ S, s ≤ k ∧ k < s + 16) →
        S.length ≤ sched.sum → (∀ x ∈ sched, x ≤ 3) → 132 ≤ sched.length := by
  obtain ⟨ids, hl, hb, h⟩ := roofline t 1970 (by decide) ht
  exact ⟨ids, hl, hb, fun S sched hS hsum hc => by have := h S sched 3 hS hsum hc; omega⟩

theorem roofline_input2 (t : DT) (ht : ByteCorrect2 t 1970) :
    ∃ ids : List Nat, ids.length = 1970 ∧ Bounded 1000 ids ∧
      ∀ (S sched : List Nat),
        (∀ k ∈ t.reads (enc ids), ∃ s ∈ S, s ≤ k ∧ k < s + 16) →
        S.length ≤ sched.sum → (∀ x ∈ sched, x ≤ 3) → 132 ≤ sched.length := by
  obtain ⟨ids, hl, hb, h⟩ := roofline2 t 1970 (by decide) ht
  exact ⟨ids, hl, hb, fun S sched hS hsum hc => by have := h S sched 3 hS hsum hc; omega⟩

end Day01
