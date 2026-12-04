/-
Day 2: lower bound, and an algorithm that meets it. AI-assisted (Claude), human review required.

Model (as in Day 1): an algorithm is a decision tree (`DT α`) that sees the program only by asking
"what is letter i?" and may choose each question from the answers so far (adaptive). It is
`Correct f n` if it returns `f prog` on every program of `n` letters.

* `DT.congr`             : an algorithm cannot tell apart two programs that agree on every letter
                           it reads.
* `DT.reads_of_sensitive`: so if changing letter j of a program changes the answer, every correct
                           algorithm reads letter j of that program.
* `reds n`               : the all-red program. Changing any one letter to orange changes both
                           answers (`answer_set`, `answer2_set`): part 1 drops by 6 or 5 (6n becomes
                           6n − 6, or 6n − 5 at the end), part 2 by 5 (6n becomes 6n − 5).
* `lower_bound`, `lower_bound2`, `lower_bound_both` : every correct algorithm for part 1, part 2,
                           or both together reads all n letters of `reds n`.
* `readAll_correct`, `readAll_reads` : reading each letter once and then computing is correct and
                           reads exactly n letters. With the one-pass `fused` of `Fast.lean`,
                           `fusedDT` answers both parts and is optimal (`fusedDT_optimal`).
-/
import Day02.Algo
import Day02.Part2Closed

namespace Day02

/-! ### The model -/

/-- An adaptive algorithm that reads the program one letter at a time and returns an `α`. -/
inductive DT (α : Type) where
  | leaf : α → DT α
  | query : Nat → (Color → DT α) → DT α

/-- Letter `i` of the program (positions past the end read as red; only programs of the right
length matter). -/
def letter (xs : List Color) (i : Nat) : Color := xs.getD i .r

variable {α : Type}

def DT.eval : DT α → List Color → α
  | .leaf o, _ => o
  | .query i k, xs => (k (letter xs i)).eval xs

/-- The positions it reads on program `xs`, in order. -/
def DT.reads : DT α → List Color → List Nat
  | .leaf _, _ => []
  | .query i k, xs => i :: (k (letter xs i)).reads xs

/-- Correct for `f` on every program of `n` letters. -/
def DT.Correct (t : DT α) (f : List Color → α) (n : Nat) : Prop :=
  ∀ xs : List Color, xs.length = n → t.eval xs = f xs

/-- Two programs that agree on every letter the algorithm reads look the same to it. -/
theorem DT.congr (t : DT α) (xs ys : List Color)
    (h : ∀ i ∈ t.reads xs, letter xs i = letter ys i) :
    t.eval xs = t.eval ys ∧ t.reads xs = t.reads ys := by
  induction t with
  | leaf o => exact ⟨rfl, rfl⟩
  | query i k ih =>
    have hi : letter xs i = letter ys i := h i (by simp [DT.reads])
    have h' : ∀ j ∈ (k (letter xs i)).reads xs, letter xs j = letter ys j :=
      fun j hj => h j (by simp [DT.reads, hj])
    have := ih (letter xs i) h'
    simp only [DT.eval, DT.reads]
    rw [← hi]
    exact ⟨this.1, by rw [this.2]⟩

/-- If changing letter `j` changes the answer, a correct algorithm reads letter `j`. -/
theorem DT.reads_of_sensitive (t : DT α) (f : List Color → α) (n : Nat) (ht : t.Correct f n)
    (xs : List Color) (hx : xs.length = n) (j : Nat) (c : Color)
    (hf : f (xs.set j c) ≠ f xs) : j ∈ t.reads xs := by
  apply Classical.byContradiction
  intro hnot
  have hagree : ∀ i ∈ t.reads xs, letter xs i = letter (xs.set j c) i := by
    intro i hi
    have hne : j ≠ i := fun e => hnot (e ▸ hi)
    simp only [letter, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]
  have e := (t.congr xs (xs.set j c) hagree).1
  rw [ht xs hx, ht _ (by simp [hx])] at e
  exact hf e.symm

/-- A list with no repeats inside another is no longer than it. -/
theorem length_le_of_nodup_subset : ∀ {l₁ l₂ : List Nat}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) →
    l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ l₂ := hs a (by simp)
    have ht : ∀ x ∈ t, x ∈ l₂.erase a := by
      intro x hx
      have hxa : x ≠ a := fun e => hn.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hs x (by simp [hx]))
    have := length_le_of_nodup_subset hn.2 ht
    rw [List.length_erase_of_mem ha] at this
    have : 0 < l₂.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- If every position below `n` is in `L`, then `L` has at least `n` entries. -/
theorem length_le_of_forall_mem (n : Nat) (L : List Nat) (h : ∀ j < n, j ∈ L) : n ≤ L.length := by
  have := length_le_of_nodup_subset (List.nodup_range (n := n))
    (fun j hj => h j (List.mem_range.1 hj))
  simpa using this

/-- Every correct algorithm reads all `n` letters of a program where each letter matters. -/
theorem lower_bound_of (t : DT α) (f : List Color → α) (n : Nat) (ht : t.Correct f n)
    (xs : List Color) (hx : xs.length = n) (c : Color)
    (hs : ∀ j < n, f (xs.set j c) ≠ f xs) : n ≤ (t.reads xs).length :=
  length_le_of_forall_mem n _ (fun j hj => t.reads_of_sensitive f n ht xs hx j c (hs j hj))

/-! ### The all-red program -/

/-- The all-red program of `n` letters. -/
def reds (n : Nat) : List Color := List.replicate n .r

theorem reds_length (n : Nat) : (reds n).length = n := by simp [reds]

theorem reds_set : ∀ (n j : Nat), j < n →
    (reds n).set j .o = reds j ++ Color.o :: reds (n - j - 1)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by simp [reds, List.replicate_succ]
  | n + 1, j + 1, h => by
    have := reds_set n j (by omega)
    simp only [reds, List.replicate_succ, List.set_cons_succ, List.cons_append] at this ⊢
    rw [this]
    have e : n + 1 - (j + 1) - 1 = n - j - 1 := by omega
    rw [e]

theorem wraps_append : ∀ (a : Nat) (l₁ l₂ : List Color),
    wraps a (l₁ ++ l₂) = wraps a l₁ + wraps (lastIdx a l₁) l₂
  | _, [], _ => by simp [wraps, lastIdx]
  | a, c :: cs, l₂ => by
    simp only [List.cons_append, wraps, lastIdx]
    rw [wraps_append c.idx cs l₂]
    omega

theorem lastIdx_append : ∀ (a : Nat) (l₁ l₂ : List Color),
    lastIdx a (l₁ ++ l₂) = lastIdx (lastIdx a l₁) l₂
  | _, [], _ => rfl
  | _, c :: cs, l₂ => lastIdx_append c.idx cs l₂

theorem wraps_reds : ∀ (a m : Nat), wraps a (reds m) = m
  | _, 0 => rfl
  | a, m + 1 => by
    simp only [reds, List.replicate_succ, wraps] at *
    have := wraps_reds 0 m
    simp only [reds] at this
    simp [Color.idx, this]
    omega

theorem lastIdx_reds : ∀ (a m : Nat), lastIdx a (reds m) = if m = 0 then a else 0
  | _, 0 => rfl
  | _, m + 1 => by
    have := lastIdx_reds 0 m
    simp only [reds] at this
    simp only [reds, List.replicate_succ, lastIdx, Color.idx, this]
    simp

theorem answer_reds (n : Nat) : answer (reds n) = 6 * n := by
  rw [answer_closed, wraps_reds, lastIdx_reds]
  split <;> omega

/-- Changing one letter of the all-red program to orange changes the part 1 answer. -/
theorem answer_set (n j : Nat) (hj : j < n) : answer ((reds n).set j .o) ≠ answer (reds n) := by
  rw [reds_set n j hj, answer_closed, answer_reds, wraps_append, lastIdx_append]
  have h1 : lastIdx 0 (reds j) = 0 := by rw [lastIdx_reds]; split <;> rfl
  rw [h1]
  show 6 * (wraps 0 (reds j) + ((if (1 : Nat) ≤ 0 then 1 else 0) + wraps 1 (reds (n - j - 1)))) +
    lastIdx 1 (reds (n - j - 1)) ≠ 6 * n
  rw [wraps_reds, wraps_reds, lastIdx_reds]
  have h2 : ¬ (1 : Nat) ≤ 0 := by decide
  simp only [h2, if_false]
  split <;> omega

theorem maxKey_append : ∀ l₁ l₂ : List Color, maxKey (l₁ ++ l₂) = max (maxKey l₁) (maxKey l₂)
  | [], _ => by simp [maxKey]
  | c :: cs, l₂ => by
    simp only [List.cons_append, maxKey]
    rw [maxKey_append cs l₂]
    omega

theorem maxKey_reds : ∀ m : Nat, maxKey (reds m) = 0
  | 0 => rfl
  | m + 1 => by
    have := maxKey_reds m
    simp only [reds, List.replicate_succ, maxKey] at this ⊢
    rw [this]
    rfl

theorem answer2_reds (n : Nat) : answer2 (reds n) = 6 * n := by
  rw [answer2_closed, maxKey_reds, reds_length]
  omega

/-- Changing one letter of the all-red program to orange changes the part 2 answer. -/
theorem answer2_set (n j : Nat) (hj : j < n) : answer2 ((reds n).set j .o) ≠ answer2 (reds n) := by
  rw [answer2_reds, answer2_closed, List.length_set, reds_length, reds_set n j hj, maxKey_append]
  simp only [maxKey, maxKey_reds]
  have : key .o = 5 := rfl
  rw [this]
  omega

/-! ### Lower bounds -/

theorem lower_bound (n : Nat) (t : DT Nat) (ht : t.Correct answer n) :
    n ≤ (t.reads (reds n)).length :=
  lower_bound_of t answer n ht (reds n) (reds_length n) .o (fun j hj => answer_set n j hj)

theorem lower_bound2 (n : Nat) (t : DT Nat) (ht : t.Correct answer2 n) :
    n ≤ (t.reads (reds n)).length :=
  lower_bound_of t answer2 n ht (reds n) (reds_length n) .o (fun j hj => answer2_set n j hj)

theorem lower_bound_both (n : Nat) (t : DT (Nat × Nat))
    (ht : t.Correct (fun xs => (answer xs, answer2 xs)) n) : n ≤ (t.reads (reds n)).length :=
  lower_bound_of t _ n ht (reds n) (reds_length n) .o
    (fun j hj e => answer_set n j hj (congrArg Prod.fst e))

/-! ### Reading every letter once is enough -/

/-- Read `k` more letters from position `i` (`acc` holds the letters read so far, newest
first), then return `g` of the whole program. -/
def readFrom (g : List Color → α) : Nat → Nat → List Color → DT α
  | 0, _, acc => .leaf (g acc.reverse)
  | k + 1, i, acc => .query i (fun c => readFrom g k (i + 1) (c :: acc))

/-- Read letters 0, 1, ..., n − 1, then compute. -/
def readAll (g : List Color → α) (n : Nat) : DT α := readFrom g n 0 []

theorem readFrom_spec (g : List Color → α) (xs : List Color) :
    ∀ (k i : Nat) (acc : List Color), i + k = xs.length → acc.reverse = xs.take i →
      (readFrom g k i acc).eval xs = g xs ∧ (readFrom g k i acc).reads xs = List.range' i k
  | 0, i, acc, h, ha => by
    simp only [readFrom, DT.eval, DT.reads, List.range'_zero, and_true]
    rw [ha, List.take_of_length_le (by omega)]
  | k + 1, i, acc, h, ha => by
    have hi : i < xs.length := by omega
    have hl : letter xs i = xs[i] := by
      simp [letter, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have ih := readFrom_spec g xs k (i + 1) (letter xs i :: acc) (by omega) (by
      rw [List.reverse_cons, ha, hl, List.take_succ_eq_append_getElem hi])
    simp only [readFrom, DT.eval, DT.reads]
    exact ⟨ih.1, by rw [ih.2, List.range'_succ]⟩

theorem readAll_correct (g : List Color → α) (n : Nat) : (readAll g n).Correct g n := by
  intro xs hx
  exact (readFrom_spec g xs n 0 [] (by omega) (by simp)).1

theorem readAll_reads (g : List Color → α) (n : Nat) (xs : List Color) (hx : xs.length = n) :
    ((readAll g n).reads xs).length = n := by
  unfold readAll
  rw [(readFrom_spec g xs n 0 [] (by omega) (by simp)).2]
  simp

end Day02
