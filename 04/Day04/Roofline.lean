/-
Advent of Code 2026, Day 4: floors on running time for every algorithm (the left end of the roofline),
for the Apple M2 Ultra's performance cores and the cloud workspace's Xeon.
AI-assisted (Claude), human review required. Kernel-checked, standard axioms only.

**The model** (as in Day 3): an algorithm is a decision tree that sees the document only by asking
"what is cell `i` of line `k`?" (`DT`), choosing each question from the answers so far. It must be correct on
every document with the given line lengths `L` (`Shape`).

* `DT.reads_of_sensitive`: if changing one cell changes the answer, every correct algorithm reads that cell.
* `full L`: every cell `r`. `setCell (full L) k i 'o'` changes one cell. When every line has at least two
  cells, that line then holds two colors, so no single instruction prints it:
  `answer_full_lt` (part 1: that line's cost goes from 1 to at least 2) and `cost_joined_ne` (part 2: the
  joined barcode's cost goes from 1 to at least 2).
* `lower_bound1`, `lower_bound2`: every correct algorithm for either part reads every cell of `full L`.
* `load_floor`: cell `(k, i)` is byte `start L k + i` of the text (`byteOf`). An algorithm whose cell reads
  come through loads of `w` bytes issues at least `L.sum / w` loads.
* `any_floor_m2`, `any_floor_x86`: for the input's line lengths (4022 lines, 20000 cells, each line at least
  2 long), at least 1,250 loads of 16 bytes on the M2 (3 per cycle): at least **417 cycles**; at least 313
  loads of 64 bytes on the Xeon (2 per cycle): at least **157 cycles**. For any algorithm, either part.

These floors count only reading the cells. The floors of our kernels (`04/perf/day04_fast.c`) come from their
compiled loops (costkit floorgen; `04/perf/floors/`), as in `04/README.md`.
-/
import Day04.Part2
import Day03.Roofline

namespace Day04.Roofline

open Day04

/-! ### Documents and decision trees -/

abbrev Doc := List (List Char)

/-- Cell `i` of line `k` (`?` outside the document). -/
def cell : Doc → Nat → Nat → Char
  | [], _, _ => '?'
  | l :: _, 0, i => l.getD i '?'
  | _ :: d, k + 1, i => cell d k i

/-- The document with cell `i` of line `k` set to `c`. -/
def setCell : Doc → Nat → Nat → Char → Doc
  | [], _, _, _ => []
  | l :: d, 0, i, c => l.set i c :: d
  | l :: d, k + 1, i, c => l :: setCell d k i c

/-- An adaptive algorithm that asks for cells and returns an `α`. -/
inductive DT (α : Type) where
  | leaf : α → DT α
  | query : Nat → Nat → (Char → DT α) → DT α

variable {α : Type}

def DT.eval : DT α → Doc → α
  | .leaf o, _ => o
  | .query k i f, d => (f (cell d k i)).eval d

/-- The cells it reads on document `d`, in order. -/
def DT.reads : DT α → Doc → List (Nat × Nat)
  | .leaf _, _ => []
  | .query k i f, d => (k, i) :: (f (cell d k i)).reads d

/-- Lines of lengths `L`, each cell a color or `?`. -/
def Shape (L : List Nat) (d : Doc) : Prop := d.map List.length = L ∧ ∀ l ∈ d, ∀ c ∈ l, c = '?' ∨ c ∈ colors

/-- Correct for `f` on every document with line lengths `L`. -/
def DT.Correct (t : DT α) (f : Doc → α) (L : List Nat) : Prop := ∀ d, Shape L d → t.eval d = f d

theorem DT.congr (t : DT α) (d d' : Doc) (h : ∀ p ∈ t.reads d, cell d p.1 p.2 = cell d' p.1 p.2) :
    t.eval d = t.eval d' := by
  induction t with
  | leaf o => rfl
  | query k i f ih =>
    have hi : cell d k i = cell d' k i := h (k, i) (by simp [DT.reads])
    simp only [DT.eval]
    rw [← hi]
    exact ih _ fun p hp => h p (by simp [DT.reads, hp])

theorem cell_setCell_ne : ∀ (d : Doc) {k i k' i' : Nat} (c : Char), (k', i') ≠ (k, i) →
    cell (setCell d k i c) k' i' = cell d k' i'
  | [], _, _, _, _, _, _ => rfl
  | l :: d, 0, i, 0, i', c, h => by
    have : i ≠ i' := fun e => h (by rw [e])
    simp [setCell, cell, List.getD_eq_getElem?_getD, List.getElem?_set_ne this]
  | l :: d, 0, i, k' + 1, i', c, _ => rfl
  | l :: d, k + 1, i, 0, i', c, _ => rfl
  | l :: d, k + 1, i, k' + 1, i', c, h => by
    simp only [setCell, cell]
    exact cell_setCell_ne d c (fun e => h (by simp_all))

/-- If changing one cell changes the answer, a correct algorithm reads that cell. -/
theorem DT.reads_of_sensitive (t : DT α) (f : Doc → α) (L : List Nat) (ht : t.Correct f L)
    (d : Doc) (hd : Shape L d) (k i : Nat) (c : Char) (hd' : Shape L (setCell d k i c))
    (hf : f (setCell d k i c) ≠ f d) : (k, i) ∈ t.reads d := by
  apply Classical.byContradiction
  intro hnot
  have e := t.congr d (setCell d k i c) fun p hp =>
    (cell_setCell_ne d c (fun e => hnot (e ▸ hp))).symm
  rw [ht d hd, ht _ hd'] at e
  exact hf e.symm

/-! ### The all-`r` document, and one cell changed -/

def full (L : List Nat) : Doc := L.map fun n => List.replicate n 'r'

theorem r_mem : 'r' ∈ colors := by decide
theorem o_mem : 'o' ∈ colors := by decide

theorem shape_full (L : List Nat) : Shape L (full L) := by
  refine ⟨by simp [full, Function.comp_def], ?_⟩
  intro l hl c hc
  simp only [full, List.mem_map] at hl
  obtain ⟨n, _, rfl⟩ := hl
  rw [List.eq_of_mem_replicate hc]
  exact Or.inr r_mem

theorem length_setCell : ∀ (d : Doc) (k i : Nat) (c : Char),
    (setCell d k i c).map List.length = d.map List.length
  | [], _, _, _ => rfl
  | l :: d, 0, i, c => by simp [setCell]
  | l :: d, k + 1, i, c => by simp [setCell, length_setCell d k i c]

theorem mem_setCell : ∀ (d : Doc) (k i : Nat) (c : Char) (l : List Char), l ∈ setCell d k i c →
    l ∈ d ∨ ∃ l₀ ∈ d, l = l₀.set i c
  | [], _, _, _, _, h => by simp [setCell] at h
  | l :: d, 0, i, c, l', h => by
    simp only [setCell, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨l, by simp, rfl⟩
    · exact Or.inl (by simp [h])
  | l :: d, k + 1, i, c, l', h => by
    simp only [setCell, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl (by simp)
    · rcases mem_setCell d k i c l' h with h | ⟨l₀, h₀, e⟩
      · exact Or.inl (by simp [h])
      · exact Or.inr ⟨l₀, by simp [h₀], e⟩

theorem shape_setCell {L : List Nat} {d : Doc} (h : Shape L d) (k i : Nat) {c : Char} (hc : c ∈ colors) :
    Shape L (setCell d k i c) := by
  refine ⟨by rw [length_setCell]; exact h.1, ?_⟩
  intro l hl x hx
  rcases mem_setCell d k i c l hl with hl | ⟨l₀, h₀, rfl⟩
  · exact h.2 l hl x hx
  · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h.2 l₀ h₀ x hx
    · exact Or.inr hc

/-- Line `k` of the changed document. -/
theorem setCell_full_line : ∀ (L : List Nat) (k i : Nat), k < L.length →
    (List.replicate (L.getD k 0) 'r').set i 'o' ∈ setCell (full L) k i 'o'
  | [], _, _, h => by simp at h
  | n :: L, 0, i, _ => by simp [full, setCell]
  | n :: L, k + 1, i, h => by
    have := setCell_full_line L k i (by simp at h; omega)
    simp only [full, List.map_cons, setCell, List.mem_cons] at this ⊢
    exact Or.inr (by simpa using this)

/-! ### One instruction prints a line exactly when all its known cells agree -/

theorem fits_one_of (l : List Char) (x : Char) (h : ∀ c ∈ l, c = '?' ∨ c = x) : Fits (parseLine l) 1 := by
  refine ⟨by decide, fun i j a b hi hj _ => ?_⟩
  have get : ∀ (n : Nat) (a : Char), (parseLine l)[n]? = some (some a) → a = x := by
    intro n a hn
    simp only [parseLine, List.getElem?_map] at hn
    cases hl : l[n]? with
    | none => simp [hl] at hn
    | some c =>
      simp only [hl, Option.map_some, Option.some.injEq] at hn
      by_cases hq : c = '?'
      · simp [hq] at hn
      · simp only [hq, if_false, Option.some.injEq] at hn
        subst hn
        rcases h c (List.mem_of_getElem? hl) with e | e
        · exact absurd e hq
        · exact e
  rw [get i a hi, get j b hj]

theorem not_fits_one_of (l : List Char) {a b : Char} (ha : a ∈ l) (hb : b ∈ l) (ha' : a ≠ '?') (hb' : b ≠ '?')
    (hab : a ≠ b) : ¬ Fits (parseLine l) 1 := by
  intro ⟨_, hf⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
  exact hab (hf i j a b (by simp [parseLine, hi, ha']) (by simp [parseLine, hj, hb']) (by simp [Nat.mod_one]))

theorem cost_pos (s : List Cell) (hc : ∀ (i : Nat) (c : Char), s[i]? = some (some c) → c ∈ colors) :
    1 ≤ cost s := by
  obtain ⟨⟨t, ht, hp⟩, _⟩ := cost_spec s hc
  have := List.length_pos_iff.2 hp.1
  omega

theorem cost_eq_one (s : List Cell) (hc : ∀ (i : Nat) (c : Char), s[i]? = some (some c) → c ∈ colors)
    (hf : Fits s 1) : cost s = 1 := by
  have := (cost_spec s hc).2 _ (fits_prints hf hc)
  rw [build_length] at this
  have := cost_pos s hc
  omega

theorem cost_ge_two (s : List Cell) (hc : ∀ (i : Nat) (c : Char), s[i]? = some (some c) → c ∈ colors)
    (hs : s ≠ []) (hf : ¬ Fits s 1) : 2 ≤ cost s := by
  have := cost_pos s hc
  rcases cost_fits s with h | h
  · apply Classical.byContradiction; intro hlt
    have : cost s = 1 := by omega
    rw [this] at h; exact hf h
  · exact absurd h hs

/-- The changed line holds an `o` and an `r` (it has at least two cells). -/
theorem set_line_mem {n i : Nat} (hn : 2 ≤ n) (hi : i < n) :
    'o' ∈ (List.replicate n 'r').set i 'o' ∧ 'r' ∈ (List.replicate n 'r').set i 'o' := by
  constructor
  · exact List.mem_iff_getElem?.2 ⟨i, by simp [hi]⟩
  · refine List.mem_iff_getElem?.2 ⟨if i = 0 then 1 else 0, ?_⟩
    have hne : i ≠ (if i = 0 then 1 else 0) := by split <;> omega
    rw [List.getElem?_set_ne hne]
    simp only [List.getElem?_replicate]
    split <;> simp <;> omega

theorem set_line_chars {n i : Nat} : ∀ c ∈ (List.replicate n 'r').set i 'o', c = '?' ∨ c ∈ colors := by
  intro c hc
  rcases List.mem_or_eq_of_mem_set hc with h | rfl
  · rw [List.eq_of_mem_replicate h]; exact Or.inr r_mem
  · exact Or.inr o_mem

/-! ### Part 1: one changed cell raises the answer -/

theorem cost_full_line (n : Nat) : cost (parseLine (List.replicate n 'r')) = 1 := by
  cases n with
  | zero => decide
  | succ n =>
    refine cost_eq_one _ (parse_colors _ ?_) (fits_one_of _ 'r' fun c hc => Or.inr (List.eq_of_mem_replicate hc))
    intro c hc; rw [List.eq_of_mem_replicate hc]; exact Or.inr r_mem

theorem answer_full (L : List Nat) : answer (full L) = L.length := by
  induction L with
  | nil => rfl
  | cons n L ih =>
    simp only [answer, full, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [cost_full_line, ih]; omega

theorem answer_full_lt : ∀ (L : List Nat) (k i : Nat), (∀ n ∈ L, 2 ≤ n) → k < L.length → i < L.getD k 0 →
    L.length < answer (setCell (full L) k i 'o')
  | [], _, _, _, h, _ => by simp at h
  | n :: L, 0, i, h2, _, hi => by
    have hn : 2 ≤ n := h2 n (by simp)
    simp only [List.getD_cons_zero] at hi
    have hm := set_line_mem hn hi
    have hc := cost_ge_two (parseLine ((List.replicate n 'r').set i 'o')) (parse_colors _ set_line_chars)
      (by simp [parseLine]; omega) (not_fits_one_of _ hm.1 hm.2 (by decide) (by decide) (by decide))
    have := answer_full L
    simp only [answer, full, setCell, List.map_cons, List.sum_cons, List.length_cons] at this hc ⊢
    omega
  | n :: L, k + 1, i, h2, hk, hi => by
    have := answer_full_lt L k i (fun m hm => h2 m (by simp [hm])) (by simp at hk; omega)
      (by simpa using hi)
    simp only [answer, full, setCell, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    rw [cost_full_line]; omega

/-! ### Part 2: one changed cell changes the joined barcode's cost -/

theorem cost_joined_full (L : List Nat) : cost (joined (full L)) = 1 := by
  have hall : ∀ c ∈ (full L).flatten, c = '?' ∨ c = 'r' := by
    intro c hc
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
    simp only [full, List.mem_map] at hl
    obtain ⟨n, _, rfl⟩ := hl
    exact Or.inr (List.eq_of_mem_replicate hcl)
  refine cost_eq_one _ (parse_colors _ ?_) (fits_one_of _ 'r' hall)
  intro c hc; rcases hall c hc with h | h
  · exact Or.inl h
  · rw [h]; exact Or.inr r_mem

theorem cost_joined_ne (L : List Nat) (k i : Nat) (h2 : ∀ n ∈ L, 2 ≤ n) (hk : k < L.length)
    (hi : i < L.getD k 0) : cost (joined (setCell (full L) k i 'o')) ≠ cost (joined (full L)) := by
  have hn : 2 ≤ L.getD k 0 := h2 _ (by simp [List.getD_eq_getElem?_getD, hk])
  have hl := setCell_full_line L k i hk
  have hm := set_line_mem hn hi
  have hsh := shape_setCell (shape_full L) k i o_mem
  have hchars : ∀ c ∈ (setCell (full L) k i 'o').flatten, c = '?' ∨ c ∈ colors := by
    intro c hc
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
    exact hsh.2 l hl c hcl
  have hc := cost_ge_two (joined (setCell (full L) k i 'o')) (parse_colors _ hchars)
    (by
      intro e
      simp only [joined, parseLine, List.map_eq_nil_iff] at e
      have := List.mem_flatten.2 ⟨_, hl, hm.1⟩
      rw [e] at this; simp at this)
    (not_fits_one_of _ (List.mem_flatten.2 ⟨_, hl, hm.1⟩) (List.mem_flatten.2 ⟨_, hl, hm.2⟩)
      (by decide) (by decide) (by decide))
  rw [cost_joined_full]; omega

/-! ### Every correct algorithm reads every cell -/

/-- The cells of a document with line lengths `L`. -/
def cells : List Nat → List (Nat × Nat)
  | [] => []
  | n :: L => (List.range n).map (0, ·) ++ (cells L).map fun p => (p.1 + 1, p.2)

theorem mem_cells : ∀ {L : List Nat} {p : Nat × Nat}, p ∈ cells L → p.1 < L.length ∧ p.2 < L.getD p.1 0
  | [], _, h => by simp [cells] at h
  | n :: L, p, h => by
    simp only [cells, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨i, hi, rfl⟩ | ⟨q, hq, rfl⟩
    · simp [hi]
    · have := mem_cells hq
      simp only [List.length_cons, List.getD_cons_succ]; omega

theorem cells_length : ∀ L : List Nat, (cells L).length = L.sum
  | [] => rfl
  | n :: L => by simp [cells, cells_length L]

theorem nodup_map_of_inj {β γ : Type} {f : β → γ} {l : List β} (hf : ∀ a b, f a = f b → a = b)
    (h : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.2 (h.imp fun hne e => hne (hf _ _ e))

theorem cells_nodup : ∀ L : List Nat, (cells L).Nodup
  | [] => List.nodup_nil
  | n :: L => by
    simp only [cells]
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · exact nodup_map_of_inj (f := fun i => ((0 : Nat), i)) (fun a b e => by simpa using e) List.nodup_range
    · exact nodup_map_of_inj (f := fun p : Nat × Nat => (p.1 + 1, p.2)) (fun a b e => by
        obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
        simp only [Prod.mk.injEq] at e ⊢; omega) (cells_nodup L)
    · intro a ha b hb e
      simp only [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb
      simp at e

theorem lower_bound_of (t : DT α) (f : Doc → α) (L : List Nat) (ht : t.Correct f L)
    (hsens : ∀ k i, k < L.length → i < L.getD k 0 → f (setCell (full L) k i 'o') ≠ f (full L)) :
    ∀ p ∈ cells L, p ∈ t.reads (full L) := by
  intro ⟨k, i⟩ hp
  have := mem_cells hp
  exact t.reads_of_sensitive f L ht _ (shape_full L) k i 'o' (shape_setCell (shape_full L) k i o_mem)
    (hsens k i this.1 this.2)

theorem lower_bound1 (t : DT Nat) (L : List Nat) (h2 : ∀ n ∈ L, 2 ≤ n) (ht : t.Correct answer L) :
    ∀ p ∈ cells L, p ∈ t.reads (full L) :=
  lower_bound_of t answer L ht fun k i hk hi => by
    have := answer_full_lt L k i h2 hk hi
    rw [answer_full]; omega

theorem lower_bound2 (t : DT Nat) (L : List Nat) (h2 : ∀ n ∈ L, 2 ≤ n)
    (ht : t.Correct (fun d => cost (joined d)) L) : ∀ p ∈ cells L, p ∈ t.reads (full L) :=
  lower_bound_of t _ L ht fun k i hk hi => cost_joined_ne L k i h2 hk hi

/-! ### From cells to bytes, loads and cycles -/

/-- Where line `k` starts in the text (each line is followed by a newline). -/
def start : List Nat → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | n :: L, k + 1 => n + 1 + start L k

def byteOf (L : List Nat) (p : Nat × Nat) : Nat := start L p.1 + p.2

theorem byteOf_inj : ∀ (L : List Nat) (p q : Nat × Nat), p ∈ cells L → q ∈ cells L →
    byteOf L p = byteOf L q → p = q
  | [], p, _, hp, _, _ => by simp [cells] at hp
  | n :: L, ⟨0, i⟩, ⟨0, j⟩, _, _, e => by simp [byteOf, start] at e; simp [e]
  | n :: L, ⟨0, i⟩, ⟨k + 1, j⟩, hp, _, e => by
    have := (mem_cells hp).2; simp [byteOf, start] at e this; omega
  | n :: L, ⟨k + 1, i⟩, ⟨0, j⟩, _, hq, e => by
    have := (mem_cells hq).2; simp [byteOf, start] at e this; omega
  | n :: L, ⟨k + 1, i⟩, ⟨k' + 1, j⟩, hp, hq, e => by
    have hp' : (k, i) ∈ cells L := by
      simp only [cells, List.mem_append, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨_, _, h⟩ | ⟨q, hq, h⟩
      · simp at h
      · obtain ⟨q1, q2⟩ := q; simp only [Prod.mk.injEq] at h; obtain ⟨h1, rfl⟩ := h
        have : q1 = k := by omega
        subst this; exact hq
    have hq' : (k', j) ∈ cells L := by
      simp only [cells, List.mem_append, List.mem_map, List.mem_range] at hq
      rcases hq with ⟨_, _, h⟩ | ⟨q, hq, h⟩
      · simp at h
      · obtain ⟨q1, q2⟩ := q; simp only [Prod.mk.injEq] at h; obtain ⟨h1, rfl⟩ := h
        have : q1 = k' := by omega
        subst this; exact hq
    have := byteOf_inj L (k, i) (k', j) hp' hq' (by simp [byteOf, start] at e ⊢; omega)
    simp only [Prod.mk.injEq] at this ⊢; omega

/-- If every cell an algorithm reads lies in the window of one of its loads `S`, it issues at least
`L.sum / w` loads: `L.sum ≤ w · |S|`. -/
theorem load_floor (reads : List (Nat × Nat)) (L : List Nat) (w : Nat) (hall : ∀ p ∈ cells L, p ∈ reads)
    (S : List Nat) (hS : ∀ p ∈ reads, ∃ a ∈ S, byteOf L p ∈ Day03.Roofline.window w a) :
    L.sum ≤ w * S.length := by
  have hinj : ((cells L).map (byteOf L)).Nodup :=
    List.pairwise_map.2 ((cells_nodup L).imp_of_mem fun hp hq hne e => hne (byteOf_inj L _ _ hp hq e))
  have hsub : (cells L).map (byteOf L) ⊆ S.flatMap (Day03.Roofline.window w) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a, ha, hw⟩ := hS p (hall p hp)
    exact List.mem_flatMap.2 ⟨a, ha, hw⟩
  have := Day03.nodup_length_le hinj hsub
  simp only [List.length_map, List.length_flatMap, Day03.Roofline.window, List.length_range',
    cells_length] at this
  rw [Day03.sum_const] at this
  rw [Nat.mul_comm w]
  exact this

/-! ### The input -/

/-- The input's line lengths. -/
def inputL : List Nat := inputRows.map List.length

theorem inputL_facts : inputL.length = 4022 ∧ inputL.sum = 20000 ∧ ∀ n ∈ inputL, 2 ≤ n := by decide +kernel

/-- Any algorithm, either part, documents shaped like the input, M2: its cell reads need at least 1,250
loads of 16 bytes, so at least 417 cycles (3 loads per cycle). -/
theorem any_floor_m2 (t : DT Nat) (ht : t.Correct answer inputL ∨ t.Correct (fun d => cost (joined d)) inputL)
    (S : List Nat) (hS : ∀ p ∈ t.reads (full inputL), ∃ a ∈ S, byteOf inputL p ∈ Day03.Roofline.window 16 a)
    (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok) (hloads : S.length ≤ (s.map (·.loads)).sum) :
    1250 ≤ S.length ∧ 417 ≤ s.length := by
  obtain ⟨_, hsum, h2⟩ := inputL_facts
  have hall : ∀ p ∈ cells inputL, p ∈ t.reads (full inputL) := by
    rcases ht with ht | ht
    · exact lower_bound1 t inputL h2 ht
    · exact lower_bound2 t inputL h2 ht
  have := load_floor _ inputL 16 hall S hS
  have := (Day03.Roofline.m2_bounds s hok).1
  omega

/-- Any algorithm, either part, Xeon: at least 313 loads of 64 bytes, so at least 157 cycles (2 per cycle). -/
theorem any_floor_x86 (t : DT Nat) (ht : t.Correct answer inputL ∨ t.Correct (fun d => cost (joined d)) inputL)
    (S : List Nat) (hS : ∀ p ∈ t.reads (full inputL), ∃ a ∈ S, byteOf inputL p ∈ Day03.Roofline.window 64 a)
    (s : List Day03.Roofline.XCycle) (hok : ∀ c ∈ s, c.ok) (hloads : S.length ≤ (s.map (·.loads)).sum) :
    313 ≤ S.length ∧ 157 ≤ s.length := by
  obtain ⟨_, hsum, h2⟩ := inputL_facts
  have hall : ∀ p ∈ cells inputL, p ∈ t.reads (full inputL) := by
    rcases ht with ht | ht
    · exact lower_bound1 t inputL h2 ht
    · exact lower_bound2 t inputL h2 ht
  have := load_floor _ inputL 64 hall S hS
  have := (Day03.Roofline.x_bounds s hok).2
  omega

/-! ### Issue floors from the Mac's instruction counters

The M2 starts at most 8 instructions per cycle (`M2Cycle.ok`). The counters count every instruction a
version executes, loops or not, so these floors cover the whole run, not just the loops floorgen reads. -/

theorem issue_floor (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok) (n : Nat)
    (h : n ≤ (s.map (·.uops)).sum) : n ≤ 8 * s.length := by
  have := Day03.Roofline.bottleneck (s.map (·.uops)) 8 (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hok c hc).2.2)
  simp only [List.length_map] at this
  omega

/-- Part 1, NEON kernel as Apple clang builds it: 341,756 instructions (the least of three runs), so at least
42,720 cycles. -/
theorem p1_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 341756 ≤ (s.map (·.uops)).sum) : 42720 ≤ s.length := by
  have := issue_floor s hok _ h; omega

/-- Part 2, probe + NEON pass as Apple clang builds it: 392,241 instructions, so at least 49,031 cycles. -/
theorem p2_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 392241 ≤ (s.map (·.uops)).sum) : 49031 ≤ s.length := by
  have := issue_floor s hok _ h; omega

/-- The assembly (04/asm/day04_aarch64.S), part 1: 84,868 instructions natively, so at least 10,609 cycles. -/
theorem asm_p1_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 84868 ≤ (s.map (·.uops)).sum) : 10609 ≤ s.length := by
  have := issue_floor s hok _ h; omega

/-- The assembly, part 2: 67,370 instructions natively, so at least 8,422 cycles. -/
theorem asm_p2_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 67370 ≤ (s.map (·.uops)).sum) : 8422 ≤ s.length := by
  have := issue_floor s hok _ h; omega

end Day04.Roofline
