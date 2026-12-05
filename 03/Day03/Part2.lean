/-
Advent of Code 2026, Day 3, part 2: squares at any rotation, the specification.
AI-assisted (Claude), human review required.

Now the four trees may sit on the corners of a rotated square. In (row, column) coordinates a
square is a corner `p = (r, c)` and an edge `v = (a, b) ≠ 0`; turning `v` a quarter turn gives
`rot v = (-b, a)`, and the corners, in order around the square, are

    p,   p + v,   p + v + rot v,   p + rot v          (`corners4 r c a b`)

The same square has four such descriptions (start at any corner and go around), so the count
takes one of them, the *canonical* one, with `a > 0` and `b ≥ 0`:

* `canonical_exists` : every square has a canonical description with the same four corners;
* `canonical_unique` : two canonical descriptions with the same four corners are equal.

So squares (as sets of four corners) correspond one to one to canonical descriptions, and
`answer2` counts those:

* `mem_squares2`, `squares2_nodup` : `squares2 g` lists every canonical square on the map, once.
* `answer2_spec`                    : all of it together.
* `answer_le_answer2`               : every grid-aligned square is one of them (`b = 0`), so
                                       part 2's answer is at least part 1's.
-/
import Day03.Spec
import Day03.Full

namespace Day03

/-- A tree at integer coordinates (none at negative ones). -/
def treeZ (g : Grid) : Int → Int → Bool
  | .ofNat r, .ofNat c => tree g r c
  | _, _ => false

theorem treeZ_ofNat (g : Grid) (r c : Nat) : treeZ g r c = tree g r c := rfl

theorem treeZ_nonneg {g : Grid} {r c : Int} (h : treeZ g r c = true) : 0 ≤ r ∧ 0 ≤ c := by
  cases r <;> cases c <;> simp_all [treeZ] <;> omega

/-- The corners of the square with corner `(r, c)` and edge `(a, b)`, in order around it. -/
def corners4 (r c a b : Int) : List (Int × Int) :=
  [(r, c), (r + a, c + b), (r + a - b, c + b + a), (r - b, c + a)]

/-- The statement: a square (edge not zero) with a tree on each corner. -/
def IsSq (g : Grid) (r c a b : Int) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ ∀ q ∈ corners4 r c a b, treeZ g q.1 q.2 = true

/-- Two descriptions of the same square: the same four corners. -/
def SameCorners (r c a b r' c' a' b' : Int) : Prop :=
  ∀ q, q ∈ corners4 r c a b ↔ q ∈ corners4 r' c' a' b'

/-- The description used for counting: the edge points down and not to the left. -/
def Canonical (a b : Int) : Prop := 0 < a ∧ 0 ≤ b

theorem sameCorners_rot (r c a b : Int) : SameCorners r c a b (r + a) (c + b) (-b) a := by
  intro ⟨x, y⟩
  simp only [corners4, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
  omega

theorem SameCorners.trans {r c a b r' c' a' b' r'' c'' a'' b'' : Int}
    (h1 : SameCorners r c a b r' c' a' b') (h2 : SameCorners r' c' a' b' r'' c'' a'' b'') :
    SameCorners r c a b r'' c'' a'' b'' := fun q => (h1 q).trans (h2 q)

theorem SameCorners.isSq {g : Grid} {r c a b r' c' a' b' : Int}
    (h : SameCorners r c a b r' c' a' b') (hs : IsSq g r c a b) (hne : a' ≠ 0 ∨ b' ≠ 0) :
    IsSq g r' c' a' b' :=
  ⟨hne, fun q hq => hs.2 q ((h q).2 hq)⟩

/-- Every square has a canonical description with the same corners: start at the corner whose
outgoing edge points down and not to the left. -/
theorem canonical_exists {g : Grid} {r c a b : Int} (h : IsSq g r c a b) :
    ∃ r' c' a' b', Canonical a' b' ∧ IsSq g r' c' a' b' ∧ SameCorners r c a b r' c' a' b' := by
  have h1 := sameCorners_rot r c a b
  have h2 := sameCorners_rot (r + a) (c + b) (-b) a
  have h3 := sameCorners_rot (r + a + -b) (c + b + a) (-a) (-b)
  have hne := h.1
  by_cases ha : 0 < a ∧ 0 ≤ b
  · exact ⟨r, c, a, b, ha, h, fun _ => Iff.rfl⟩
  by_cases hb : 0 ≤ a ∧ b < 0
  · exact ⟨_, _, _, _, ⟨by omega, by omega⟩, h1.isSq h (by omega), h1⟩
  by_cases hc : a < 0 ∧ b ≤ 0
  · exact ⟨_, _, _, _, ⟨by omega, by omega⟩, (h1.trans h2).isSq h (by omega), h1.trans h2⟩
  · exact ⟨_, _, _, _, ⟨by omega, by omega⟩, ((h1.trans h2).trans h3).isSq h (by omega),
      (h1.trans h2).trans h3⟩

/-- The first corner of a canonical description is the leftmost corner, the higher one of two. -/
theorem canonical_first {r c a b : Int} (hc : Canonical a b) :
    ∀ q ∈ corners4 r c a b, c < q.2 ∨ (c = q.2 ∧ r ≤ q.1) := by
  unfold Canonical at hc
  simp only [corners4, List.mem_cons, List.mem_nil_iff, or_false]
  rintro q (rfl | rfl | rfl | rfl) <;> simp <;> omega

/-- A square has one canonical description. -/
theorem canonical_unique {r c a b r' c' a' b' : Int} (hc : Canonical a b) (hc' : Canonical a' b')
    (h : SameCorners r c a b r' c' a' b') : r = r' ∧ c = c' ∧ a = a' ∧ b = b' := by
  have p0 : (r, c) ∈ corners4 r' c' a' b' := (h _).1 (by simp [corners4])
  have p0' : (r', c') ∈ corners4 r c a b := (h _).2 (by simp [corners4])
  have m1 := canonical_first hc' _ p0
  have m2 := canonical_first hc _ p0'
  simp only at m1 m2
  have hr : r = r' := by omega
  have hcc : c = c' := by omega
  subst hr hcc
  have p1 : (r + a, c + b) ∈ corners4 r c a' b' := (h _).1 (by simp [corners4])
  have p1' : (r + a', c + b') ∈ corners4 r c a b := (h _).2 (by simp [corners4])
  unfold Canonical at hc hc'
  simp only [corners4, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at p1 p1'
  omega

/-! ### Counting -/

/-- The four corners in natural numbers, with `s` the row of the top corner: the canonical square
with corner `(s + b, c)` and edge `(a, b)`. -/
def cornersR (g : Grid) (s c a b : Nat) : Bool :=
  tree g (s + b) c && tree g (s + a + b) (c + b) && tree g (s + a) (c + a + b) && tree g s (c + a)

/-- The columns `c` of the canonical squares with edge `(a, b)` and top corner in row `s`. -/
def squaresAt2 (g : Grid) (a b s : Nat) : List Nat :=
  (List.range (width g)).filter (cornersR g s · a b)

/-- All canonical squares `(r, c, a, b)`: by `a`, then `b`, then top row, then column. -/
def squares2 (g : Grid) : List (Int × Int × Int × Int) :=
  (List.range' 1 (height g)).flatMap fun a =>
    (List.range (height g)).flatMap fun b =>
      (List.range (height g - a - b)).flatMap fun s =>
        (squaresAt2 g a b s).map fun (c : Nat) => (((s + b : Nat) : Int), (c : Int), (a : Int), (b : Int))

/-- Part 2's answer: the number of squares at any rotation. -/
def answer2 (g : Grid) : Nat := (squares2 g).length

theorem isSq_iff_cornersR (g : Grid) (s c a b : Nat) (ha : 0 < a) :
    IsSq g ((s + b : Nat) : Int) c a b ↔ cornersR g s c a b = true := by
  have e : corners4 ((s + b : Nat) : Int) c a b = [(((s + b : Nat) : Int), (c : Int)),
      (((s + a + b : Nat) : Int), ((c + b : Nat) : Int)), (((s + a : Nat) : Int), ((c + a + b : Nat) : Int)),
      ((s : Int), ((c + a : Nat) : Int))] := by
    unfold corners4; push_cast; grind
  simp only [IsSq, e, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, treeZ_ofNat, cornersR, Bool.and_eq_true]
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨Or.inl (by omega), h1, h2, h3, h4⟩

theorem cornersR_bounds {g : Grid} {s c a b : Nat} (h : cornersR g s c a b = true) :
    s + a + b < height g ∧ c + a + b < width g := by
  simp only [cornersR, Bool.and_eq_true] at h
  exact ⟨(tree_bounds h.1.1.2).1, (tree_bounds h.1.2).2⟩

theorem mem_squares2 {g : Grid} {r c a b : Int} :
    (r, c, a, b) ∈ squares2 g ↔ Canonical a b ∧ IsSq g r c a b := by
  constructor
  · intro h
    simp only [squares2, squaresAt2, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, List.mem_range'_1, Prod.mk.injEq] at h
    obtain ⟨a', ⟨ha, _⟩, b', _, s, _, c', ⟨_, hc⟩, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨⟨by omega, by omega⟩, (isSq_iff_cornersR g s c' a' b' ha).2 hc⟩
  · rintro ⟨⟨ha, hb⟩, hs⟩
    have hp0 := treeZ_nonneg (hs.2 (r, c) (by simp [corners4]))
    have hp3 := treeZ_nonneg (hs.2 (r - b, c + a) (by simp [corners4]))
    obtain ⟨a', rfl⟩ : ∃ a' : Nat, a = a' := ⟨a.toNat, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b' : Nat, b = b' := ⟨b.toNat, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c' : Nat, c = c' := ⟨c.toNat, by omega⟩
    obtain ⟨s, hsr⟩ : ∃ s : Nat, r = ((s + b' : Nat) : Int) := ⟨(r - b').toNat, by omega⟩
    subst hsr
    have hc := (isSq_iff_cornersR g s c' a' b' (by omega)).1 hs
    have hb := cornersR_bounds hc
    simp only [squares2, squaresAt2, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, List.mem_range'_1, Prod.mk.injEq]
    exact ⟨a', ⟨by omega, by omega⟩, b', by omega, s, by omega, c', ⟨by omega, hc⟩,
      rfl, rfl, rfl, rfl⟩

theorem nodup_map_of_inj {α β} {l : List α} {f : α → β} (hl : l.Nodup)
    (hf : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.2 (hl.imp fun h e => h (hf _ _ e))

/-- A flatMap is duplicate-free when each piece is and a key tells which piece an element came from. -/
theorem nodup_flatMap_key {α β} {l : List α} {f : α → List β} (k : β → α) (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup) (hk : ∀ x ∈ l, ∀ y ∈ f x, k y = x) : (l.flatMap f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine ⟨hf, ?_⟩
  have := List.Pairwise.and_mem.1 hl
  refine this.imp ?_
  rintro x₁ x₂ ⟨hx₁, hx₂, hne⟩ y₁ hy₁ y₂ hy₂ e
  exact hne ((hk x₁ hx₁ y₁ hy₁).symm.trans (e ▸ hk x₂ hx₂ y₂ hy₂))

theorem squares2_nodup (g : Grid) : (squares2 g).Nodup := by
  unfold squares2
  refine nodup_flatMap_key (fun t => t.2.2.1.toNat) List.nodup_range' ?_ ?_
  · intro a _
    refine nodup_flatMap_key (fun t => t.2.2.2.toNat) List.nodup_range ?_ ?_
    · intro b _
      refine nodup_flatMap_key (fun t => t.1.toNat - b) List.nodup_range ?_ ?_
      · intro s _
        refine nodup_map_of_inj (List.nodup_range.filter _) (fun x y e => ?_)
        simp only [Prod.mk.injEq] at e; omega
      · intro s _ y hy
        simp only [List.mem_map] at hy
        obtain ⟨c, _, rfl⟩ := hy
        simp only; omega
    · intro b _ y hy
      simp only [List.mem_flatMap, List.mem_map] at hy
      obtain ⟨s, _, c, _, rfl⟩ := hy
      simp
  · intro a _ y hy
    simp only [List.mem_flatMap, List.mem_map] at hy
    obtain ⟨b, _, s, _, c, _, rfl⟩ := hy
    simp

/-- `answer2 g` counts the squares at any rotation: each square is listed through its one canonical
description, and nothing else is listed. -/
theorem answer2_spec (g : Grid) :
    (∀ r c a b, (r, c, a, b) ∈ squares2 g ↔ Canonical a b ∧ IsSq g r c a b) ∧
    (squares2 g).Nodup ∧
    (∀ r c a b, IsSq g r c a b → ∃ r' c' a' b', (r', c', a', b') ∈ squares2 g ∧
      SameCorners r c a b r' c' a' b') ∧
    (∀ r c a b r' c' a' b', (r, c, a, b) ∈ squares2 g → (r', c', a', b') ∈ squares2 g →
      SameCorners r c a b r' c' a' b' → (r, c, a, b) = (r', c', a', b')) ∧
    answer2 g = (squares2 g).length := by
  refine ⟨fun _ _ _ _ => mem_squares2, squares2_nodup g, ?_, ?_, rfl⟩
  · intro r c a b h
    obtain ⟨r', c', a', b', hc, hs, hsame⟩ := canonical_exists h
    exact ⟨r', c', a', b', mem_squares2.2 ⟨hc, hs⟩, hsame⟩
  · intro r c a b r' c' a' b' h h' hsame
    obtain ⟨e1, e2, e3, e4⟩ := canonical_unique (mem_squares2.1 h).1 (mem_squares2.1 h').1 hsame
    subst e1 e2 e3 e4; rfl

/-- A grid-aligned square is the canonical square with edge `(d, 0)`: the same four corners. -/
theorem answer_le_answer2 (g : Grid) : answer g ≤ answer2 g := by
  unfold answer answer2
  have : ((squares g).map fun t => ((t.1 : Int), (t.2.1 : Int), (t.2.2 : Int), (0 : Int))).length
      ≤ (squares2 g).length := by
    apply nodup_length_le
    · refine nodup_map_of_inj (squares_nodup g) (fun x y e => ?_)
      simp only [Prod.mk.injEq] at e
      obtain ⟨x1, x2, x3⟩ := x; obtain ⟨y1, y2, y3⟩ := y
      simp only at e; simp only [Prod.mk.injEq]; omega
    · intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨⟨r, c, d⟩, hm, rfl⟩ := ht
      rw [mem_squares] at hm
      obtain ⟨hd, hc⟩ := hm
      dsimp only
      refine mem_squares2.2 ⟨⟨by omega, by omega⟩, Or.inl (by omega), ?_⟩
      simp only [corners, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      simp only [corners4, List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl | rfl | rfl)
      · exact h1
      · have : ((r : Int) + d, (c : Int) + 0) = (((r + d : Nat) : Int), (c : Int)) := by
          simp only [Prod.mk.injEq]; omega
        rw [this]; exact h3
      · have : ((r : Int) + d - 0, (c : Int) + 0 + d) = (((r + d : Nat) : Int), ((c + d : Nat) : Int)) := by
          simp only [Prod.mk.injEq]; omega
        rw [this]; exact h4
      · have : ((r : Int) - 0, (c : Int) + d) = ((r : Int), ((c + d : Nat) : Int)) := by
          simp only [Prod.mk.injEq]; omega
        rw [this]; exact h2
  simpa using this

end Day03
