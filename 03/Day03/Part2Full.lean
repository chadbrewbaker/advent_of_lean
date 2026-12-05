/-
Advent of Code 2026, Day 3, part 2: a map full of trees.
AI-assisted (Claude), human review required.

On the `n × n` map with a tree everywhere, a canonical square with edge `(a, b)` fits in
`(n - a - b)²` places (its corners span `a + b` rows and `a + b` columns). Summing:

* `answer2_full`      : `answer2 (full n) = P(1) + P(2) + ⋯ + P(n)`, where `P(k) = 0² + 1² + ⋯ + (k - 1)²`;
* `twelve_answer2_full` : `12 · answer2 (full n) + n² = n⁴`, so the answer is `n² (n² − 1) / 12`.

For `n = 7` that is 196, the puzzle's last example. It is also the most any `n × n` map can have
(`answer2_le_full`).
-/
import Day03.Part2
import Day03.Full

namespace Day03

/-- `P k = 0² + 1² + ⋯ + (k - 1)²`. -/
def sqSum (k : Nat) : Nat := ((List.range k).map fun j => j * j).sum

theorem six_sqSum (k : Nat) : 6 * sqSum k + 3 * (k * k) = 2 * (k * k * k) + k := by
  have := six_answer_full k
  rwa [answer_full] at this

theorem answer2_eq_sum (g : Grid) :
    answer2 g = ((List.range' 1 (height g)).map fun a => ((List.range (height g)).map fun b =>
      ((List.range (height g - a - b)).map fun s => (squaresAt2 g a b s).length).sum).sum).sum := by
  simp only [answer2, squares2, List.length_flatMap, List.length_map]

theorem width_full (n : Nat) : width (full n) = n := by
  cases n with
  | zero => rfl
  | succ m => rw [full, width_replicate, List.length_replicate]

theorem length_filter_prefix (n k : Nat) (p : Nat → Bool) (hp : ∀ c, c < n → (p c ↔ c + k < n)) :
    ((List.range n).filter p).length = n - k := by
  by_cases hk : k ≤ n
  · have e : List.range n = List.range' 0 (n - k) ++ List.range' (0 + (n - k)) k := by
      rw [List.range'_append_1, List.range_eq_range']; congr 1; omega
    rw [e, List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil,
      List.length_range']
    · intro c hc
      rw [List.mem_range'_1] at hc
      have := hp c (by omega)
      intro h; have := this.1 h; omega
    · intro c hc
      rw [List.mem_range'_1] at hc
      exact (hp c (by omega)).2 (by omega)
  · rw [List.filter_eq_nil_iff.2, List.length_nil]
    · omega
    · intro c hc h
      rw [List.mem_range] at hc
      have := (hp c hc).1 h; omega

theorem squaresAt2_full {n a b s : Nat} (h : s + a + b < n) :
    (squaresAt2 (full n) a b s).length = n - a - b := by
  rw [squaresAt2, width_full, Nat.sub_sub]
  apply length_filter_prefix
  intro c hc
  simp only [cornersR, tree_full, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem sum_sq_sub (n m : Nat) (h : m ≤ n) :
    ((List.range n).map fun b => (m - b) * (m - b)).sum = sqSum (m + 1) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    cases m with
    | zero =>
      have : ((List.range n).map ((fun b => (0 - b) * (0 - b)) ∘ Nat.succ)).sum = 0 := by
        rw [List.map_congr_left (g := fun _ => 0) (fun b _ => by simp), sum_const, Nat.mul_zero]
      rw [this]; rfl
    | succ m =>
      have e : ((fun b => (m + 1 - b) * (m + 1 - b)) ∘ Nat.succ) = fun b => (m - b) * (m - b) := by
        funext b; simp only [Function.comp_apply]; congr 1 <;> omega
      rw [e, ih m (by omega), sqSum, sqSum, List.range_succ (n := m + 1), List.map_append,
        List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.sub_zero]
      omega

/-- Every square that fits is there: `(n - a - b)²` with edge `(a, b)`. -/
theorem answer2_full (n : Nat) : answer2 (full n) = ((List.range n).map fun i => sqSum (i + 1)).sum := by
  have hh : height (full n) = n := by simp [height, full]
  rw [answer2_eq_sum, hh]
  have step : ∀ a ∈ List.range' 1 n, ((List.range n).map fun b =>
      ((List.range (n - a - b)).map fun s => (squaresAt2 (full n) a b s).length).sum).sum
      = sqSum (n - a + 1) := by
    intro a ha
    rw [List.mem_range'_1] at ha
    rw [← sum_sq_sub n (n - a) (by omega)]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [List.map_congr_left (g := fun _ => n - a - b), sum_const, List.length_range, Nat.sub_sub]
    intro s hs
    rw [List.mem_range] at hs
    exact squaresAt2_full (by omega)
  rw [List.map_congr_left step, ← List.sum_reverse_nat, ← List.map_reverse, List.reverse_range',
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp_apply]
  congr 1; omega

/-- The closed form: `12 · answer2 (full n) + n² = n⁴`, i.e. `n² (n² − 1) / 12`. -/
theorem twelve_answer2_full (n : Nat) :
    12 * answer2 (full n) + n * n = n * n * n * n := by
  rw [answer2_full]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h6 := six_sqSum (k + 1)
    grind

theorem example2_full7 : answer2 (full 7) = 196 := by
  have := twelve_answer2_full 7; omega

/-- No map that fits in `n × n` has more squares at any rotation than the full one. -/
theorem answer2_le_full {g : Grid} {n : Nat} (hh : height g ≤ n) (hw : width g ≤ n) :
    answer2 g ≤ answer2 (full n) := by
  unfold answer2
  apply nodup_length_le (squares2_nodup g)
  intro ⟨r, c, a, b⟩ h
  rw [mem_squares2] at h ⊢
  obtain ⟨hc, hne, hs⟩ := h
  refine ⟨hc, hne, fun q hq => ?_⟩
  have hq' := hs q hq
  obtain ⟨h0r, h0c⟩ := treeZ_nonneg hq'
  obtain ⟨x, y⟩ := q
  simp only at h0r h0c hq' ⊢
  obtain ⟨x', rfl⟩ : ∃ x' : Nat, x = x' := ⟨x.toNat, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y' : Nat, y = y' := ⟨y.toNat, by omega⟩
  rw [treeZ_ofNat] at hq' ⊢
  have hb := tree_bounds hq'
  rw [tree_full]; simp; omega

end Day03
