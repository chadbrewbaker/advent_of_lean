/-
Advent of Code 2026, Day 4, part 2: the whole document is one barcode (all lines joined, newlines removed).
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The question is the same `MinCost` as in part 1, for one barcode of 20000 cells. The search `cost` from part 1
is correct but quadratic, too slow for the kernel at this size, so part 2 is proved from a certificate:

* `chk_prints`: a linear walk (`chk`) that checks one instruction list `t` against the barcode proves `Prints t s`.
* `conflict_not_fits`: two known cells in the same class mod `p` with different colors prove `¬ Fits s p`.
* `minCost_of_cert`: a printer of length `m` plus a conflict for every `p < m` give `MinCost s m`, and then
  `cost s = m` by `cost_spec` and `minCost_unique`.
-/
import Day04.Spec

namespace Day04

/-- The whole document as one barcode. -/
def joined (ls : List (List Char)) : List Cell := parseLine ls.flatten

/-! ### Upper bound: one linear pass -/

/-- Walk `s` with a cursor `u` into `t` (`u = []` means: start `t` again). -/
def chk (t : List Char) : List Cell → List Char → Bool
  | [], _ => true
  | c :: s, u =>
    let v := if u = [] then t else u
    (match c, v with
      | none, _ => true
      | some a, x :: _ => a == x
      | some _, [] => false) && chk t s v.tail

theorem chk_spec (t : List Char) (ht : t ≠ []) :
    ∀ (s : List Cell) (u : List Char) (k : Nat), chk t s u = true → k ≤ t.length → u = t.drop k →
      ∀ (i : Nat) (c : Char), s[i]? = some (some c) → t[(k + i) % t.length]? = some c := by
  have hlen : 0 < t.length := List.length_pos_iff.2 ht
  intro s
  induction s with
  | nil => intro u k _ _ _ i c h; simp at h
  | cons x s ih =>
    intro u k hchk hk hu i c hi
    -- the position read now: k' (0 after a restart), with v = t.drop k'
    obtain ⟨k', hk'lt, hkk', hv⟩ : ∃ k', k' < t.length ∧ k % t.length = k' % t.length ∧
        (if u = [] then t else u) = t.drop k' := by
      by_cases h0 : u = []
      · refine ⟨0, hlen, ?_, by simp [h0]⟩
        have : k = t.length := by
          subst hu; have := List.drop_eq_nil_iff.1 h0; omega
        subst this; simp
      · refine ⟨k, ?_, rfl, by rw [if_neg h0, hu]⟩
        apply Classical.byContradiction; intro hc; apply h0; subst hu; exact List.drop_eq_nil_of_le (by omega)
    simp only [chk, Bool.and_eq_true] at hchk
    obtain ⟨hhead, hrest⟩ := hchk
    rw [hv] at hhead hrest
    cases i with
    | zero =>
      simp at hi; subst hi
      have hd : t.drop k' = t[k'] :: t.drop (k' + 1) := List.drop_eq_getElem_cons hk'lt
      rw [hd] at hhead; simp at hhead
      rw [Nat.add_zero, hkk', Nat.mod_eq_of_lt hk'lt]
      simp [hk'lt, hhead]
    | succ i =>
      simp at hi
      have htail : (t.drop k').tail = t.drop (k' + 1) := by simp [List.tail_drop]
      rw [htail] at hrest
      have := ih _ (k' + 1) hrest (by omega) rfl i c hi
      rw [show k + (i + 1) = k + (i + 1) from rfl, Nat.add_mod, hkk', ← Nat.add_mod]
      rw [show k' + (i + 1) = k' + 1 + i by omega]; exact this

theorem chk_prints {t : List Char} {s : List Cell} (ht : t ≠ []) (hc : ∀ c ∈ t, c ∈ colors)
    (h : chk t s t = true) : Prints t s :=
  ⟨ht, hc, fun i c hi => by
    have := chk_spec t ht s t 0 h (Nat.zero_le _) (by simp) i c hi
    simpa using this⟩

/-! ### Lower bound: one conflict per shorter period -/

/-- Raw characters `i` and `j` are known, different, and in the same class mod `p`. -/
def conflict (l : List Char) (p i j : Nat) : Bool :=
  i % p == j % p && match l[i]?, l[j]? with
    | some a, some b => a != '?' && b != '?' && a != b
    | _, _ => false

theorem conflict_not_fits {l : List Char} {p i j : Nat} (h : conflict l p i j = true) :
    ¬ Fits (parseLine l) p := by
  intro ⟨_, hf⟩
  simp only [conflict, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hij, hm⟩ := h
  revert hm
  cases hi : l[i]? <;> cases hj : l[j]? <;> simp
  rename_i a b
  intro ha hb
  exact hf i j a b (by simp [parseLine, hi, ha]) (by simp [parseLine, hj, hb]) hij

/-- A certificate: an instruction list `t` that passes `chk`, and one conflict for each `p = 1, …, |t| - 1`
(the `p`-th pair in `ws`). -/
def certOK (l : List Char) (t : List Char) (ws : List (Nat × Nat)) : Bool :=
  t != [] && t.all (· ∈ colors) && chk t (parseLine l) t && ws.length + 1 == t.length &&
    (ws.zipIdx.all fun (w, n) => conflict l (n + 1) w.1 w.2)

theorem minCost_of_cert {l t : List Char} {ws : List (Nat × Nat)} (h : certOK l t ws = true) :
    MinCost (parseLine l) t.length := by
  simp only [certOK, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ht, hc⟩, hk⟩, hn⟩, hw⟩ := h
  refine ⟨⟨t, rfl, chk_prints ht hc hk⟩, fun t' hp => ?_⟩
  have hf := prints_fits hp
  have hpos := hf.1
  apply Classical.byContradiction; intro hlt
  have hidx : t'.length - 1 < ws.length := by omega
  have := hw (ws[t'.length - 1], t'.length - 1) (by simp [List.mem_zipIdx_iff_getElem?, hidx])
  simp only [show t'.length - 1 + 1 = t'.length by omega] at this
  exact conflict_not_fits this hf

theorem cost_of_cert {l t : List Char} {ws : List (Nat × Nat)} (hl : ∀ c ∈ l, c = '?' ∨ c ∈ colors)
    (h : certOK l t ws = true) : cost (parseLine l) = t.length :=
  minCost_unique (cost_spec _ (parse_colors l hl)) (minCost_of_cert h)

end Day04
