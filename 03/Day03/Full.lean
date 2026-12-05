/-
Advent of Code 2026, Day 3, part 1: a map full of trees.
AI-assisted (Claude), human review required.

On an `n × n` map with a tree everywhere, every square that fits is counted: there are
`(n - d)²` places for a square of side `d`, so the answer is `1² + 2² + ⋯ + (n - 1)²`
(`answer_full`), which is `(n - 1) n (2n - 1) / 6` (`six_answer_full`). For `n = 5` that is the
puzzle's 30. It is also the most any `n × n` map can have (`answer_le_full`): a square needs only
that its four corners are trees.

* `answer_eq_sum`  : the answer as a sum over sides and top rows (any map).
* `full n`, `answer_full`, `six_answer_full`, `answer_le_full`.
-/
import Day03.Spec

namespace Day03

theorem answer_eq_sum (g : Grid) :
    answer g = ((List.range' 1 (width g)).map fun d =>
      ((List.range (height g - d)).map fun r => (squaresAt g d r).length).sum).sum := by
  simp only [answer, squares, List.length_flatMap, List.length_map]

/-- The `n × n` map with a tree everywhere. -/
def full (n : Nat) : Grid := List.replicate n (List.replicate n true)

theorem width_replicate (k : Nat) (row : List Bool) :
    width (List.replicate (k + 1) row) = row.length := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    rw [List.replicate_succ, width, List.foldr_cons]
    rw [width] at ih; rw [ih]; exact Nat.max_self _

theorem tree_full (n r c : Nat) : tree (full n) r c = (decide (r < n) && decide (c < n)) := by
  simp only [tree, full, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases hr : r < n <;> by_cases hc : c < n <;> simp [hr, hc]

theorem squaresAt_full {n d r : Nat} (hr : r + d < n) :
    (squaresAt (full n) d r).length = n - d := by
  have hw : width (full n) = n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [full, width_replicate, List.length_replicate]
  rw [squaresAt, hw, List.filter_eq_self.2, List.length_range]
  intro c hc
  rw [List.mem_range] at hc
  simp only [corners, tree_full]
  simp; omega

theorem sum_const (l : List Nat) (k : Nat) : (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

/-- Every square that fits is there: `(n - d)²` of side `d`, so `0² + 1² + ⋯ + (n - 1)²`. -/
theorem answer_full (n : Nat) :
    answer (full n) = ((List.range n).map fun k => k * k).sum := by
  cases n with
  | zero => rfl
  | succ m =>
    have hw : width (full (m + 1)) = m + 1 := by rw [full, width_replicate, List.length_replicate]
    have hh : height (full (m + 1)) = m + 1 := by simp [height, full]
    rw [answer_eq_sum, hw, hh]
    have h1 : ((List.range' 1 (m + 1)).map fun d =>
        ((List.range (m + 1 - d)).map fun r => (squaresAt (full (m + 1)) d r).length).sum)
        = (List.range' 1 (m + 1)).map fun d => (m + 1 - d) * (m + 1 - d) := by
      apply List.map_congr_left
      intro d hd
      rw [List.mem_range'_1] at hd
      rw [List.map_congr_left (g := fun _ => m + 1 - d), sum_const, List.length_range]
      intro r hr
      rw [List.mem_range] at hr
      exact squaresAt_full (by omega)
    rw [h1, ← List.sum_reverse_nat, ← List.map_reverse, List.reverse_range', List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range] at hk
    simp only [Function.comp_apply]
    have : m + 1 - (1 + (m + 1) - 1 - k) = k := by omega
    rw [this]

/-- The closed form: `6 · (0² + ⋯ + (n - 1)²) + 3n² = 2n³ + n`, i.e. `(n - 1) n (2n - 1) / 6`. -/
theorem six_answer_full (n : Nat) : 6 * answer (full n) + 3 * (n * n) = 2 * (n * n * n) + n := by
  rw [answer_full]
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have e2 : (k + 1) * (k + 1) * (k + 1) = k * k * k + 3 * (k * k) + 3 * k + 1 := by
      grind
    rw [e2, e1]; omega

theorem nodup_length_le {α} [DecidableEq α] {l₁ l₂ : List α} (h : l₁.Nodup) (hs : l₁ ⊆ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    have ha : a ∈ l₂ := hs (List.mem_cons_self ..)
    have ht : t ⊆ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (e : x = a) => h.1 (e ▸ hx))).2 (hs (List.mem_cons_of_mem _ hx))
    have := ih h.2 ht
    rw [List.length_erase_of_mem ha] at this
    have : 0 < l₂.length := List.length_pos_of_mem ha
    simp; omega

/-- No `n × n` map has more squares than the full one: every square of `g` is a square of `full n`,
and both lists are duplicate-free. -/
theorem answer_le_full {g : Grid} {n : Nat} (hh : height g ≤ n) (hw : width g ≤ n) :
    answer g ≤ answer (full n) := by
  unfold answer
  apply nodup_length_le (squares_nodup g)
  intro ⟨r, c, d⟩ h
  rw [mem_squares] at h ⊢
  obtain ⟨hd, hc⟩ := h
  have hb := corners_bounds hc
  refine ⟨hd, ?_⟩
  simp only [corners, tree_full]
  simp; omega

theorem example_full5 : answer (full 5) = 30 := by rw [answer_full]; rfl

end Day03
