/-
Advent of Code 2026, Day 3: provable floors on running time (a roofline), for the Apple M2 Ultra's
performance cores and the cloud workspace's Xeon (AVX-512).
AI-assisted (Claude), human review required. Kernel-checked, standard axioms only.

**Every algorithm.** An algorithm is a decision tree that sees the map only by asking "is there a
tree at (r, c)?" (`DT`), possibly choosing each question from the answers so far.

* `DT.reads_of_sensitive` : if removing the tree at a cell changes the answer, every correct
                            algorithm reads that cell.
* `answer_lt_remove`, `answer2_lt_remove` : on the full `n × n` map (`n ≥ 2`) every cell is a corner
                            of a 1 × 1 square, so removing its tree lowers both answers.
* `lower_bound`, `lower_bound2` : every correct algorithm for part 1, or for part 2, reads all `n²`
                            cells of the full map.
* `load_floor`            : if the cells it reads come from the input text (cell `(r, c)` is byte
                            `r (n + 1) + c`) through loads of `w` bytes, it issues at least `n² / w`
                            loads.
* `any_floor_m2`, `any_floor_x86` : for `n = 141`, at least 1,243 loads of 16 bytes on the M2 (3 per
                            cycle): at least **415 cycles**; at least 311 loads of 64 bytes on the
                            Xeon (2 per cycle): at least **156 cycles**. For any algorithm, either part.

**Our algorithm** (`Part2Fast.lean`) does one popcount per edge `(a, b)` and top row `s`:

* `pops_fastA`, `pops_fastM2` : the lists `fastM2` sums have `n − a − b` entries for each edge, so
                            `quads n` popcounts in all;
* `six_quads`             : `6 · quads n = (n − 1) n (n + 1)`; `quads_input`: 467,180 for `n = 141`.
  Part 1 is the edges with `b = 0`: `n (n − 1) / 2 = 9,870` of them (`part1_quads_input`).
* `narrow_wide_input`     : 456,832 of them have `a + b ≥ 13`, so every set bit is below bit 128
                            (a 141-wide row shifted by 13 or more), and 10,348 need the wide rows.

**Our kernels** (`03/perf/day03_fast.c`), per the loops as written:

* `neon_floor` (M2: per cycle at most 3 loads of 16 bytes and 4 SIMD operations): 230,880
  iterations of two narrow rows and 10,348 of one wide row, each 8 loads and 10 SIMD operations:
  at least **643,275 cycles** (loads bind; the SIMD pipes need 603,070).
* `neon_issue_floor_measured`: with the 5,599,525 instructions the Mac's counters report for Apple
  clang's build, at 8 per cycle, at least **699,941 cycles**: there, issue binds.
* `avx512_floor` (Xeon: per cycle one vector operation on each of ports 0 and 5, two 64-byte loads,
  as measured in Day 2 and again in `03/perf/probes/x86pop.c`): 117,920 iterations of four narrow
  rows and 5,195 of two wide rows, each 4 loads and 4 vector operations (VPANDQ, VPTERNLOGQ,
  VPOPCNTQ, VPADDQ): at least **246,230 cycles** on the ports, and as many on the loads.
* `avx512_floor_split`: three of the four loads start 16, 32 or 48 bytes into a cache line for most
  edges; counting a split load as two load slots, at least **382,289 cycles**.
-/
import Day03.Part2Fast
import Day03.Part2Full

namespace Day03.Roofline

open Day03

/-! ### Every algorithm: the decision-tree model -/

/-- An adaptive algorithm that asks "is there a tree at (r, c)?" and returns an `α`. -/
inductive DT (α : Type) where
  | leaf : α → DT α
  | query : Nat → Nat → (Bool → DT α) → DT α

variable {α : Type}

def DT.eval : DT α → Grid → α
  | .leaf o, _ => o
  | .query r c k, g => (k (tree g r c)).eval g

/-- The cells it reads on map `g`, in order. -/
def DT.reads : DT α → Grid → List (Nat × Nat)
  | .leaf _, _ => []
  | .query r c k, g => (r, c) :: (k (tree g r c)).reads g

/-- An `n × n` map. -/
def Shape (n : Nat) (g : Grid) : Prop := g.length = n ∧ ∀ row ∈ g, row.length = n

/-- Correct for `f` on every `n × n` map. -/
def DT.Correct (t : DT α) (f : Grid → α) (n : Nat) : Prop := ∀ g, Shape n g → t.eval g = f g

theorem DT.congr (t : DT α) (g g' : Grid) (h : ∀ p ∈ t.reads g, tree g p.1 p.2 = tree g' p.1 p.2) :
    t.eval g = t.eval g' := by
  induction t with
  | leaf o => rfl
  | query r c k ih =>
    have hi : tree g r c = tree g' r c := h (r, c) (by simp [DT.reads])
    simp only [DT.eval]
    rw [← hi]
    exact ih _ fun p hp => h p (by simp [DT.reads, hp])

/-- The map with the cell `(r, c)` set to `v`. -/
def setCell (g : Grid) (r c : Nat) (v : Bool) : Grid := g.set r ((g.getD r []).set c v)

theorem tree_setCell_ne (g : Grid) {r c r' c' : Nat} (v : Bool) (h : (r', c') ≠ (r, c)) :
    tree (setCell g r c v) r' c' = tree g r' c' := by
  simp only [tree, setCell, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hr : r = r'
  · subst hr
    by_cases hlt : r < g.length
    · simp only [hlt, if_true, Option.getD_some, List.getElem?_set]
      have hc : c ≠ c' := fun e => h (by rw [e])
      simp [hc]
    · simp [hlt]
  · simp [hr]

/-- If changing the cell `(r, c)` changes the answer, a correct algorithm reads that cell. -/
theorem DT.reads_of_sensitive (t : DT α) (f : Grid → α) (n : Nat) (ht : t.Correct f n)
    (g : Grid) (hg : Shape n g) (r c : Nat) (v : Bool) (hg' : Shape n (setCell g r c v))
    (hf : f (setCell g r c v) ≠ f g) : (r, c) ∈ t.reads g := by
  apply Classical.byContradiction
  intro hnot
  have e := t.congr g (setCell g r c v) fun p hp =>
    (tree_setCell_ne g v (fun e => hnot (e ▸ hp))).symm
  rw [ht g hg, ht _ hg'] at e
  exact hf e.symm

/-! ### Removing a tree from the full map lowers both answers -/

theorem shape_full (n : Nat) : Shape n (full n) := by
  constructor
  · simp [full]
  · intro row h; simp [full] at h; rw [h.2]; simp

theorem shape_setCell {n : Nat} {g : Grid} (h : Shape n g) (r c : Nat) (v : Bool) :
    Shape n (setCell g r c v) := by
  obtain ⟨hl, hr⟩ := h
  constructor
  · simp [setCell, hl]
  · intro row hrow
    simp only [setCell] at hrow
    rcases List.mem_or_eq_of_mem_set hrow with h1 | h1
    · exact hr row h1
    · rw [h1, List.length_set]
      by_cases hlt : r < g.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hr _ (List.getElem_mem hlt)
      · -- setting past the end changes nothing
        have := hr row (by rw [List.set_eq_of_length_le (by omega)] at hrow; exact hrow)
        rw [h1, List.length_set] at this
        exact this

theorem nodup_length_lt {β} [DecidableEq β] {l₁ l₂ : List β} (h : l₁.Nodup) (hs : l₁ ⊆ l₂)
    {x : β} (hx : x ∈ l₂) (hx' : x ∉ l₁) : l₁.length < l₂.length := by
  have := nodup_length_le (l₁ := x :: l₁) (List.nodup_cons.2 ⟨hx', h⟩)
    (fun y hy => by
      rcases List.mem_cons.1 hy with h' | h'
      · exact h' ▸ hx
      · exact hs h')
  simpa using this

theorem tree_remove_full {n r c : Nat} (r' c' : Nat) :
    tree (setCell (full n) r c false) r' c' = (decide (r' < n) && decide (c' < n) && !(r' == r && c' == c)) := by
  by_cases h : (r', c') = (r, c)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [tree, setCell, List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases hr : r' < n
    · have hl : r' < (full n).length := by simp [full, hr]
      simp only [hl, if_true, Option.getD_some, List.getElem?_set]
      by_cases hc : c' < n
      · have : c' < ((full n)[r']?.getD []).length := by simp [full, hr, hc]
        simp [this]
      · simp [full, hr, hc]
    · simp [full, hr]
  · rw [tree_setCell_ne _ _ h, tree_full]
    have : ¬(r' = r ∧ c' = c) := fun e => h (by rw [e.1, e.2])
    by_cases h1 : r' = r <;> by_cases h2 : c' = c <;> simp_all

theorem squares_mono {g g' : Grid} (h : ∀ r c, tree g r c = true → tree g' r c = true) :
    squares g ⊆ squares g' := by
  intro ⟨r, c, d⟩ hm
  rw [mem_squares] at hm ⊢
  obtain ⟨hd, hc⟩ := hm
  refine ⟨hd, ?_⟩
  simp only [corners, Bool.and_eq_true] at hc ⊢
  exact ⟨⟨⟨h _ _ hc.1.1.1, h _ _ hc.1.1.2⟩, h _ _ hc.1.2⟩, h _ _ hc.2⟩

theorem squares2_mono {g g' : Grid} (h : ∀ r c, tree g r c = true → tree g' r c = true) :
    squares2 g ⊆ squares2 g' := by
  intro ⟨r, c, a, b⟩ hm
  rw [mem_squares2] at hm ⊢
  obtain ⟨hcan, hne, hs⟩ := hm
  refine ⟨hcan, hne, fun q hq => ?_⟩
  have := hs q hq
  obtain ⟨x, y⟩ := q
  obtain ⟨hx, hy⟩ := treeZ_nonneg this
  obtain ⟨x', rfl⟩ : ∃ x' : Nat, x = x' := ⟨x.toNat, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y' : Nat, y = y' := ⟨y.toNat, by omega⟩
  exact h _ _ this

theorem remove_le (n r c : Nat) (r' c' : Nat) :
    tree (setCell (full n) r c false) r' c' = true → tree (full n) r' c' = true := by
  rw [tree_remove_full, tree_full]; simp; omega

/-- Removing any tree from the full map lowers part 1's answer: the cell is a corner of a 1 × 1
square of the full map, which is gone. -/
theorem answer_lt_remove {n r c : Nat} (hn : 2 ≤ n) (hr : r < n) (hc : c < n) :
    answer (setCell (full n) r c false) < answer (full n) := by
  unfold answer
  let r0 := min r (n - 2)
  let c0 := min c (n - 2)
  apply nodup_length_lt (squares_nodup _) (squares_mono (remove_le n r c)) (x := (r0, c0, 1))
  · rw [mem_squares]; refine ⟨by omega, ?_⟩
    simp only [corners, tree_full, Bool.and_eq_true, decide_eq_true_eq]; omega
  · rw [mem_squares]; rintro ⟨_, hsq⟩
    simp only [corners, tree_remove_full, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hsq
    omega

/-- The same for part 2: the 1 × 1 square is the canonical square with edge `(1, 0)`. -/
theorem answer2_lt_remove {n r c : Nat} (hn : 2 ≤ n) (hr : r < n) (hc : c < n) :
    answer2 (setCell (full n) r c false) < answer2 (full n) := by
  unfold answer2
  let r0 := min r (n - 2)
  let c0 := min c (n - 2)
  have key : ∀ g : Grid,
      ((r0 : Int), (c0 : Int), (1 : Int), (0 : Int)) ∈ squares2 g ↔
      (tree g r0 c0 = true ∧ tree g (r0 + 1) c0 = true ∧ tree g (r0 + 1) (c0 + 1) = true ∧
        tree g r0 (c0 + 1) = true) := by
    intro g
    rw [mem_squares2]
    simp only [Canonical, IsSq, corners4, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq]
    simp only [Int.add_zero, Int.sub_zero]
    rw [show (r0 : Int) + 1 = ((r0 + 1 : Nat) : Int) by omega,
      show (c0 : Int) + 1 = ((c0 + 1 : Nat) : Int) by omega]
    simp only [treeZ_ofNat]
    constructor
    · rintro ⟨_, _, h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by omega, by omega⟩, Or.inl (by omega), h1, h2, h3, h4⟩
  apply nodup_length_lt (squares2_nodup _) (squares2_mono (remove_le n r c))
    (x := ((r0 : Int), (c0 : Int), (1 : Int), (0 : Int)))
  · rw [key (full n)]
    simp only [tree_full, Bool.and_eq_true, decide_eq_true_eq]; omega
  · rw [key]
    simp only [tree_remove_full, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    omega

/-! ### Every correct algorithm reads every cell -/

/-- The `n²` cells of an `n × n` map. -/
def cells (n : Nat) : List (Nat × Nat) := (List.range n).flatMap fun r => (List.range n).map (r, ·)

theorem cells_length (n : Nat) : (cells n).length = n * n := by
  simp [cells, List.length_flatMap, sum_const]

theorem cells_nodup (n : Nat) : (cells n).Nodup :=
  nodup_flatMap_key (fun p => p.1) List.nodup_range
    (fun _ _ => nodup_map_of_inj List.nodup_range (fun _ _ e => by simpa using e))
    (fun r _ y hy => by simp only [List.mem_map] at hy; obtain ⟨_, _, rfl⟩ := hy; rfl)

theorem mem_cells {n : Nat} {p : Nat × Nat} : p ∈ cells n ↔ p.1 < n ∧ p.2 < n := by
  obtain ⟨r, c⟩ := p
  simp [cells]

theorem lower_bound_of (t : DT α) (f : Grid → α) (n : Nat) (ht : t.Correct f n)
    (hs : ∀ r c, r < n → c < n → f (setCell (full n) r c false) ≠ f (full n)) :
    n * n ≤ (t.reads (full n)).length := by
  rw [← cells_length]
  apply nodup_length_le (cells_nodup n)
  intro ⟨r, c⟩ hp
  rw [mem_cells] at hp
  exact t.reads_of_sensitive f n ht (full n) (shape_full n) r c false
    (shape_setCell (shape_full n) r c false) (hs r c hp.1 hp.2)

/-- Every correct algorithm for part 1 reads all `n²` cells of the full map. -/
theorem lower_bound (t : DT Nat) (n : Nat) (hn : 2 ≤ n) (ht : t.Correct answer n) :
    n * n ≤ (t.reads (full n)).length :=
  lower_bound_of t answer n ht fun _ _ hr hc => Nat.ne_of_lt (answer_lt_remove hn hr hc)

/-- Every correct algorithm for part 2 reads all `n²` cells of the full map. -/
theorem lower_bound2 (t : DT Nat) (n : Nat) (hn : 2 ≤ n) (ht : t.Correct answer2 n) :
    n * n ≤ (t.reads (full n)).length :=
  lower_bound_of t answer2 n ht fun _ _ hr hc => Nat.ne_of_lt (answer2_lt_remove hn hr hc)

/-! ### From cells read to loads and cycles -/

/-- The bytes a load of `w` bytes at address `a` covers. -/
def window (w a : Nat) : List Nat := List.range' a w

/-- Cell `(r, c)` is byte `r (n + 1) + c` of the input text (rows of `n` characters and a newline). -/
def byteOf (n : Nat) (p : Nat × Nat) : Nat := p.1 * (n + 1) + p.2

/-- If every cell an algorithm reads lies in the window of one of its loads `S`, it issues at least
`n² / w` loads: `n² ≤ w · |S|`. -/
theorem load_floor (t : DT α) (n w : Nat) (hreads : n * n ≤ (t.reads (full n)).length)
    (hdist : (t.reads (full n)).Nodup) (hin : ∀ p ∈ t.reads (full n), p.1 < n ∧ p.2 < n)
    (S : List Nat) (hS : ∀ p ∈ t.reads (full n), ∃ a ∈ S, byteOf n p ∈ window w a) :
    n * n ≤ w * S.length := by
  have hinj : ((t.reads (full n)).map (byteOf n)).Nodup := by
    refine List.pairwise_map.2 (hdist.imp_of_mem ?_)
    intro p q hp hq hne e
    have h1 := hin p hp
    have h2 := hin q hq
    obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    simp only [byteOf] at e h1 h2
    apply hne
    have hd : ∀ x y : Nat, y < n + 1 → (x * (n + 1) + y) / (n + 1) = x := by
      intro x y hy
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]
    have : p1 = q1 := by
      rw [← hd p1 p2 (by omega), ← hd q1 q2 (by omega), e]
    subst this
    simp only [Prod.mk.injEq, true_and]; omega
  have hsub : (t.reads (full n)).map (byteOf n) ⊆ S.flatMap (window w) := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨a, ha, hw⟩ := hS p hp
    exact List.mem_flatMap.2 ⟨a, ha, hw⟩
  have := nodup_length_le hinj hsub
  simp only [List.length_map, List.length_flatMap, window, List.length_range'] at this
  rw [sum_const] at this
  rw [Nat.mul_comm w]
  omega

/-- The bottleneck law: steps doing at most `k` units each do at most `k · steps` units. -/
theorem bottleneck : ∀ (xs : List Nat) (k : Nat), (∀ x ∈ xs, x ≤ k) → xs.sum ≤ k * xs.length
  | [], _, _ => by simp
  | x :: xs, k, h => by
    have := bottleneck xs k (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- The M2 performance core, per cycle: at most 3 loads (of at most 16 bytes), 4 SIMD operations
and 8 instructions (Dougall Johnson's Firestorm measurements, as in Days 1 and 2). -/
structure M2Cycle where
  loads : Nat
  simd : Nat
  uops : Nat

def M2Cycle.ok (c : M2Cycle) : Prop := c.loads ≤ 3 ∧ c.simd ≤ 4 ∧ c.uops ≤ 8

theorem m2_bounds (s : List M2Cycle) (h : ∀ c ∈ s, c.ok) :
    (s.map (·.loads)).sum ≤ 3 * s.length ∧ (s.map (·.simd)).sum ≤ 4 * s.length := by
  constructor
  · have := bottleneck (s.map (·.loads)) 3 (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (h c hc).1)
    simpa using this
  · have := bottleneck (s.map (·.simd)) 4 (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (h c hc).2.1)
    simpa using this

/-- The Xeon core, per cycle: one 512-bit vector operation on each of ports 0 and 5, and two
64-byte loads (measured: Day 2's `x86ports.c`, and `03/perf/probes/x86pop.c` for VPOPCNTQ (port 5
only), VPTERNLOGQ, VPANDQ, VPADDQ (either port) and loads). -/
structure XCycle where
  p0 : Nat
  p5 : Nat
  loads : Nat

def XCycle.ok (c : XCycle) : Prop := c.p0 ≤ 1 ∧ c.p5 ≤ 1 ∧ c.loads ≤ 2

theorem x_bounds (s : List XCycle) (h : ∀ c ∈ s, c.ok) :
    (s.map (·.p0)).sum + (s.map (·.p5)).sum ≤ 2 * s.length ∧ (s.map (·.loads)).sum ≤ 2 * s.length := by
  have h0 := bottleneck (s.map (·.p0)) 1 (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (h c hc).1)
  have h5 := bottleneck (s.map (·.p5)) 1 (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (h c hc).2.1)
  have hl := bottleneck (s.map (·.loads)) 2 (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (h c hc).2.2)
  simp only [List.length_map] at h0 h5 hl
  omega

/-- Any algorithm, the 141 × 141 map, M2: its cell reads need at least 1,243 loads of 16 bytes,
so at least 415 cycles. -/
theorem any_floor_m2 (t : DT Nat) (ht : t.Correct answer 141 ∨ t.Correct answer2 141)
    (hdist : (t.reads (full 141)).Nodup) (hin : ∀ p ∈ t.reads (full 141), p.1 < 141 ∧ p.2 < 141)
    (S : List Nat) (hS : ∀ p ∈ t.reads (full 141), ∃ a ∈ S, byteOf 141 p ∈ window 16 a)
    (s : List M2Cycle) (hok : ∀ c ∈ s, c.ok) (hloads : S.length ≤ (s.map (·.loads)).sum) :
    1243 ≤ S.length ∧ 415 ≤ s.length := by
  have hr : 141 * 141 ≤ (t.reads (full 141)).length := by
    rcases ht with ht | ht
    · exact lower_bound t 141 (by decide) ht
    · exact lower_bound2 t 141 (by decide) ht
  have := load_floor t 141 16 hr hdist hin S hS
  have := (m2_bounds s hok).1
  omega

/-- Any algorithm, the 141 × 141 map, Xeon: at least 311 loads of 64 bytes, so at least 156 cycles. -/
theorem any_floor_x86 (t : DT Nat) (ht : t.Correct answer 141 ∨ t.Correct answer2 141)
    (hdist : (t.reads (full 141)).Nodup) (hin : ∀ p ∈ t.reads (full 141), p.1 < 141 ∧ p.2 < 141)
    (S : List Nat) (hS : ∀ p ∈ t.reads (full 141), ∃ a ∈ S, byteOf 141 p ∈ window 64 a)
    (s : List XCycle) (hok : ∀ c ∈ s, c.ok) (hloads : S.length ≤ (s.map (·.loads)).sum) :
    311 ≤ S.length ∧ 156 ≤ s.length := by
  have hr : 141 * 141 ≤ (t.reads (full 141)).length := by
    rcases ht with ht | ht
    · exact lower_bound t 141 (by decide) ht
    · exact lower_bound2 t 141 (by decide) ht
  have := load_floor t 141 64 hr hdist hin S hS
  have := (x_bounds s hok).2
  omega

/-! ### The work of our algorithm -/

/-- Popcounts of the fast algorithm on an `n`-row map: one per edge `(a, b)` and top row `s`. -/
def quads (n : Nat) : Nat :=
  ((List.range' 1 n).map fun a => ((List.range n).map fun b => n - a - b).sum).sum

theorem pops_fastA (w : Nat) (ms : List Nat) (a b : Nat) :
    (List.zipWith (fun p q => pairCount2 w a b p.1 p.2 q.1 q.2)
      (List.zip (ms.drop b) (ms.drop (a + b))) (List.zip (ms.drop a) ms)).length
      = ms.length - a - b := by
  simp; omega

/-- `fastM2` adds up exactly `quads n` popcounts. -/
theorem pops_fastM2 (w : Nat) (ms : List Nat) :
    ((List.range' 1 ms.length).map fun a => ((List.range ms.length).map fun b =>
      (List.zipWith (fun p q => pairCount2 w a b p.1 p.2 q.1 q.2)
        (List.zip (ms.drop b) (ms.drop (a + b))) (List.zip (ms.drop a) ms)).length).sum).sum
      = quads ms.length := by
  simp only [pops_fastA]; rfl

theorem sum_sub (n m : Nat) (h : m ≤ n) :
    2 * ((List.range n).map fun b => m - b).sum = m * (m + 1) := by
  induction n generalizing m with
  | zero => obtain rfl : m = 0 := by omega
            rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    cases m with
    | zero =>
      rw [List.map_congr_left (g := fun _ => 0) (fun b _ => by simp), sum_const]; simp
    | succ m =>
      have e : ((fun b => m + 1 - b) ∘ Nat.succ) = fun b => m - b := by
        funext b; simp only [Function.comp_apply]; omega
      have := ih m (by omega)
      rw [e, Nat.mul_add]
      simp only [Nat.sub_zero]
      grind

theorem sum_map_mul {β} (k : Nat) (l : List β) (f : β → Nat) :
    k * (l.map f).sum = (l.map fun x => k * f x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add, ih]

/-- `6 · quads n = (n − 1) n (n + 1)`. -/
theorem six_quads (n : Nat) : 6 * quads n = (n - 1) * n * (n + 1) := by
  have step : ∀ a ∈ List.range' 1 n, 2 * ((List.range n).map fun b => n - a - b).sum
      = (n - a) * (n - a + 1) := by
    intro a ha
    rw [List.mem_range'_1] at ha
    rw [← sum_sub n (n - a) (by omega)]
  have h2 : 2 * quads n = ((List.range' 1 n).map fun a => (n - a) * (n - a + 1)).sum := by
    unfold quads
    rw [sum_map_mul]
    congr 1
    exact List.map_congr_left step
  have h3 : ((List.range' 1 n).map fun a => (n - a) * (n - a + 1)).sum
      = ((List.range n).map fun i => i * (i + 1)).sum := by
    rw [← List.sum_reverse_nat, ← List.map_reverse, List.reverse_range', List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi; rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    have : n - (1 + n - 1 - i) = i := by omega
    rw [this]
  have h4 : ∀ m, 3 * ((List.range m).map fun i => i * (i + 1)).sum = (m - 1) * m * (m + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      cases k with
      | zero => rfl
      | succ j =>
        simp only [Nat.add_sub_cancel] at ih ⊢
        grind
  have := h4 n
  omega

theorem quads_input : quads 141 = 467180 := by
  have := six_quads 141; omega

/-- Part 1's popcounts: the edges `(a, 0)`, `n − a` rows each. -/
theorem part1_quads_input : ((List.range' 1 141).map fun a => 141 - a).sum = 9870 := by decide +kernel

/-- Rows of the 141 × 141 map by edge width: 456,832 rows with `a + b ≥ 13` (all bits below 128)
and 10,348 with `a + b < 13`. -/
def rowsWhere (p : Nat → Nat → Bool) : Nat :=
  ((List.range' 1 141).map fun a => ((List.range 141).map fun b =>
    if p a b then 141 - a - b else 0).sum).sum

theorem narrow_wide_input :
    rowsWhere (fun a b => decide (13 ≤ a + b)) = 456832 ∧
    rowsWhere (fun a b => decide (a + b < 13)) = 10348 := by decide +kernel

/-- Loop iterations of the kernels as written: groups of `g` rows per edge, `⌈(n − a − b) / g⌉`. -/
def itersWhere (p : Nat → Nat → Bool) (g : Nat) : Nat :=
  ((List.range' 1 141).map fun a => ((List.range 141).map fun b =>
    if p a b then (141 - a - b + g - 1) / g else 0).sum).sum

theorem iters_input :
    itersWhere (fun a b => decide (13 ≤ a + b)) 2 = 230880 ∧
    itersWhere (fun a b => decide (a + b < 13)) 1 = 10348 ∧
    itersWhere (fun a b => decide (13 ≤ a + b)) 4 = 117920 ∧
    itersWhere (fun a b => decide (a + b < 13)) 2 = 5195 := by decide +kernel

/-! ### Our kernels -/

/-- The NEON kernel on the M2: 230,880 iterations of two narrow rows and 10,348 of one wide row,
each with 8 loads and 10 SIMD operations (narrow: 6 AND, 2 CNT, 2 UADALP; wide: 6 AND, 2 CNT, ADD,
UADALP). Whatever else it does: at least 643,275 cycles for the loads, 603,070 for the SIMD pipes. -/
theorem neon_floor (s : List M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (hl : 8 * (230880 + 10348) ≤ (s.map (·.loads)).sum) :
    643275 ≤ s.length := by
  have := m2_bounds s hok
  omega

theorem neon_floor_simd (s : List M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (hv : 10 * (230880 + 10348) ≤ (s.map (·.simd)).sum) :
    603070 ≤ s.length := by
  have := m2_bounds s hok
  omega

/-- On the Mac (Apple clang), the counters report 5,599,525 instructions for a whole solve of the
input (`03/perf/results_bench_Darwin_arm64.txt`); at 8 per cycle that is at least 699,941 cycles,
above the load floor: as compiled there, issue binds. -/
theorem neon_issue_floor_measured (s : List M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (hu : 5599525 ≤ (s.map (·.uops)).sum) : 699941 ≤ s.length := by
  have := bottleneck (s.map (·.uops)) 8 (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hok c hc).2.2)
  simp only [List.length_map] at this
  omega

/-- The AVX-512 kernel on the Xeon: 117,920 iterations of four narrow rows and 5,195 of two wide
rows, each with 4 vector operations on ports 0 and 5 and 4 loads: at least 246,230 cycles on the
ports, and as many on the loads. -/
theorem avx512_floor (s : List XCycle) (hok : ∀ c ∈ s, c.ok)
    (hv : 4 * (117920 + 5195) ≤ (s.map (·.p0)).sum + (s.map (·.p5)).sum) :
    246230 ≤ s.length := by
  have := x_bounds s hok
  omega

theorem avx512_floor_loads (s : List XCycle) (hok : ∀ c ∈ s, c.ok)
    (hl : 4 * (117920 + 5195) ≤ (s.map (·.loads)).sum) :
    246230 ≤ s.length := by
  have := x_bounds s hok
  omega

/-- Load slots of the AVX-512 kernel when a load that splits a cache line takes two slots. Every
table starts on a 64-byte line and a narrow row is 16 bytes, so the load of rows `t + s .. t + s + 3`
(s a multiple of 4) splits unless `t ≡ 0 (mod 4)`; the four loads of edge `(a, b)` start at rows
`b`, `a + b`, `a` and `0` (wide rows are 32 bytes: modulo 2). -/
def splitSlots : Nat :=
  ((List.range' 1 141).map fun a => ((List.range 141).map fun b =>
    if 141 ≤ a + b then 0
    else if a + b < 13 then
      (141 - a - b + 1) / 2 * (4 + (if b % 2 = 0 then 0 else 1) + (if (a + b) % 2 = 0 then 0 else 1)
        + (if a % 2 = 0 then 0 else 1))
    else
      (141 - a - b + 3) / 4 * (4 + (if b % 4 = 0 then 0 else 1) + (if (a + b) % 4 = 0 then 0 else 1)
        + (if a % 4 = 0 then 0 else 1))).sum).sum

theorem splitSlots_input : splitSlots = 764578 := by decide +kernel

/-- Counting a split load as two load slots (measured in `03/perf/probes/x86pop.c`: the kernel loop
on rows in L1 takes 2.6 cycles per iteration with aligned loads and 3.6 with three split loads),
the AVX-512 kernel needs at least 382,289 cycles for its loads. -/
theorem avx512_floor_split (s : List XCycle) (hok : ∀ c ∈ s, c.ok)
    (hl : splitSlots ≤ (s.map (·.loads)).sum) :
    382289 ≤ s.length := by
  have := x_bounds s hok
  rw [splitSlots_input] at hl
  omega

end Day03.Roofline
