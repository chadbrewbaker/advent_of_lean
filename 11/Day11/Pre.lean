/-
Advent of Code 2026, Day 11, part 2: counting the IDs by running the program backwards on intervals.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

Every line maps integers to integers one to one where its guard holds (x ↦ x + X or x ↦ X − x) and leaves
them alone where it fails, so the set of accumulators that a line sends into an interval [lo, hi] is at most
two intervals: the operation undone, clipped to where the guard holds, and [lo, hi] clipped to where it fails.
Starting from [2026, 2026] at the bottom and walking up the program gives the IDs as a list of intervals
(`preRun`); `mem_preRun` proves that it is exactly the set of IDs sent to 2026, whatever the merging does.

After each line the two lists are merged by left end and touching intervals joined, so the list stays sorted
and short (127,154 intervals at the top for the puzzle input). `gapped` checks that the final list is sorted
with gaps, so its intervals are disjoint, and then the number of IDs is the sum of the interval lengths
(`answer2_of_check`).
-/
import Day11.Spec2

namespace Day11

/-- A closed interval [lo, hi] of integers (empty when lo > hi). -/
abbrev Ivl := Int × Int

def InI (x : Int) (I : Ivl) : Prop := I.1 ≤ x ∧ x ≤ I.2

/-- x lies in one of the intervals. -/
def InS (x : Int) (S : List Ivl) : Prop := ∃ I ∈ S, InI x I

theorem inS_nil (x : Int) : ¬ InS x [] := by simp [InS]

theorem inS_cons (x : Int) (I : Ivl) (S : List Ivl) : InS x (I :: S) ↔ InI x I ∨ InS x S := by
  simp [InS]

theorem inS_append (x : Int) (S T : List Ivl) : InS x (S ++ T) ↔ InS x S ∨ InS x T := by
  simp only [InS, List.mem_append]
  constructor
  · rintro ⟨I, h | h, hx⟩
    · exact .inl ⟨I, h, hx⟩
    · exact .inr ⟨I, h, hx⟩
  · rintro (⟨I, h, hx⟩ | ⟨I, h, hx⟩)
    · exact ⟨I, .inl h, hx⟩
    · exact ⟨I, .inr h, hx⟩

/-! One line, backwards. -/

/-- The accumulators that the (unguarded) operation sends into I. -/
def Op.inv : Op → Ivl → Ivl
  | .add x, I => (I.1 - x, I.2 - x)
  | .sub x, I => (x - I.2, x - I.1)

theorem Op.mem_inv (o : Op) (I : Ivl) (a : Int) : InI a (o.inv I) ↔ InI (o.apply a) I := by
  cases o <;> simp only [Op.inv, Op.apply, InI] <;> omega

/-- I clipped to where the guard holds. -/
def Guard.clipYes : Guard → Ivl → Ivl
  | .always, I => I
  | .lt y, I => (I.1, min I.2 (y - 1))
  | .gt y, I => (max I.1 (y + 1), I.2)

/-- I clipped to where the guard fails (nothing for an unguarded line). -/
def Guard.clipNo : Guard → Ivl → List Ivl
  | .always, _ => []
  | .lt y, I => [(max I.1 y, I.2)]
  | .gt y, I => [(I.1, min I.2 y)]

theorem Guard.mem_clipYes (g : Guard) (I : Ivl) (a : Int) :
    InI a (g.clipYes I) ↔ g.holds a = true ∧ InI a I := by
  cases g <;> simp only [Guard.clipYes, Guard.holds, InI, decide_eq_true_eq, true_and] <;> omega

theorem Guard.mem_clipNo (g : Guard) (I : Ivl) (a : Int) :
    InS a (g.clipNo I) ↔ g.holds a = false ∧ InI a I := by
  cases g <;> simp [Guard.clipNo, Guard.holds, InS, InI] <;> omega

/-- Keep only nonempty intervals. -/
def nonempty (I : Ivl) : Bool := decide (I.1 ≤ I.2)

theorem inS_filter (x : Int) (S : List Ivl) : InS x (S.filter nonempty) ↔ InS x S := by
  simp only [InS, List.mem_filter, nonempty, InI, decide_eq_true_eq]
  constructor
  · rintro ⟨I, ⟨h, _⟩, hx⟩; exact ⟨I, h, hx⟩
  · rintro ⟨I, h, hx⟩; exact ⟨I, ⟨h, by omega⟩, hx⟩

/-- Merge two lists by left end (fuel only bounds the recursion: membership holds for any fuel). -/
def merge : Nat → List Ivl → List Ivl → List Ivl
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys => if x.1 ≤ y.1 then x :: merge n xs (y :: ys) else y :: merge n (x :: xs) ys

theorem mem_merge (n : Nat) (xs ys : List Ivl) (z : Ivl) : z ∈ merge n xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction n generalizing xs ys with
  | zero => simp [merge]
  | succ n ih =>
    cases xs with
    | nil => simp [merge]
    | cons x xs =>
      cases ys with
      | nil => simp [merge]
      | cons y ys =>
        simp only [merge]
        split
        · simp only [List.mem_cons, ih, or_assoc]
        · simp only [List.mem_cons, ih]
          constructor
          · rintro (h | (h | h) | h) <;> simp [h]
          · rintro ((h | h) | h | h) <;> simp [h]

theorem inS_merge (n : Nat) (xs ys : List Ivl) (x : Int) : InS x (merge n xs ys) ↔ InS x xs ∨ InS x ys := by
  simp only [InS, mem_merge]
  constructor
  · rintro ⟨I, h | h, hx⟩
    · exact .inl ⟨I, h, hx⟩
    · exact .inr ⟨I, h, hx⟩
  · rintro (⟨I, h, hx⟩ | ⟨I, h, hx⟩)
    · exact ⟨I, .inl h, hx⟩
    · exact ⟨I, .inr h, hx⟩

/-- Two intervals overlap or touch, so their union is one interval. -/
def touch (I J : Ivl) : Bool := decide (J.1 ≤ I.2 + 1 ∧ I.1 ≤ J.2 + 1)

def join (I J : Ivl) : Ivl := (min I.1 J.1, max I.2 J.2)

theorem inI_join (I J : Ivl) (h : touch I J = true) (x : Int) : InI x (join I J) ↔ InI x I ∨ InI x J := by
  simp only [touch, decide_eq_true_eq] at h
  simp only [join, InI]; omega

/-- Join each interval with the next while they touch. -/
def coalAux : Ivl → List Ivl → List Ivl
  | c, [] => [c]
  | c, J :: t => if touch c J then coalAux (join c J) t else c :: coalAux J t

def coal : List Ivl → List Ivl
  | [] => []
  | I :: t => coalAux I t

theorem inS_coalAux (c : Ivl) (t : List Ivl) (x : Int) : InS x (coalAux c t) ↔ InI x c ∨ InS x t := by
  induction t generalizing c with
  | nil => simp [coalAux, inS_cons, inS_nil]
  | cons J t ih =>
    simp only [coalAux]
    split
    · rw [ih, inI_join _ _ ‹_›, inS_cons, or_assoc]
    · rw [inS_cons, ih, inS_cons]

theorem inS_coal (S : List Ivl) (x : Int) : InS x (coal S) ↔ InS x S := by
  cases S with
  | nil => simp [coal]
  | cons I t => simp [coal, inS_coalAux, inS_cons]

/-- The accumulators that line i sends into S. (For `acc = X - acc` the undone intervals come out in
reverse order, so they are reversed back before the merge.) -/
def Instr.pre (i : Instr) (S : List Ivl) : List Ivl :=
  let ys := (S.map fun I => i.guard.clipYes (i.op.inv I)).filter nonempty
  let ys := match i.op with
    | .sub _ => ys.reverse
    | .add _ => ys
  let ns := (S.flatMap i.guard.clipNo).filter nonempty
  coal (merge (ys.length + ns.length) ys ns)

theorem Instr.mem_pre (i : Instr) (S : List Ivl) (a : Int) : InS a (i.pre S) ↔ InS (i.exec a) S := by
  have hy : InS a ((S.map fun I => i.guard.clipYes (i.op.inv I)).filter nonempty) ↔
      i.guard.holds a = true ∧ InS (i.op.apply a) S := by
    rw [inS_filter]; simp only [InS, List.mem_map]
    constructor
    · rintro ⟨_, ⟨I, hI, rfl⟩, hx⟩
      rw [Guard.mem_clipYes, Op.mem_inv] at hx; exact ⟨hx.1, I, hI, hx.2⟩
    · rintro ⟨hg, I, hI, hx⟩
      exact ⟨_, ⟨I, hI, rfl⟩, (Guard.mem_clipYes _ _ _).mpr ⟨hg, (Op.mem_inv _ _ _).mpr hx⟩⟩
  have hn : InS a ((S.flatMap i.guard.clipNo).filter nonempty) ↔ i.guard.holds a = false ∧ InS a S := by
    rw [inS_filter]
    constructor
    · rintro ⟨J, hJ, hx⟩
      obtain ⟨I, hI, hJI⟩ := List.mem_flatMap.mp hJ
      have := (Guard.mem_clipNo i.guard I a).mp ⟨J, hJI, hx⟩
      exact ⟨this.1, I, hI, this.2⟩
    · rintro ⟨hg, I, hI, hx⟩
      obtain ⟨J, hJ, hx'⟩ := (Guard.mem_clipNo i.guard I a).mpr ⟨hg, hx⟩
      exact ⟨J, List.mem_flatMap.mpr ⟨I, hI, hJ⟩, hx'⟩
  have hr : ∀ T : List Ivl, InS a T.reverse ↔ InS a T := by simp [InS]
  simp only [Instr.pre]
  rw [inS_coal, inS_merge]
  have hy' : InS a (match i.op with
      | .sub _ => ((S.map fun I => i.guard.clipYes (i.op.inv I)).filter nonempty).reverse
      | .add _ => (S.map fun I => i.guard.clipYes (i.op.inv I)).filter nonempty) ↔
      i.guard.holds a = true ∧ InS (i.op.apply a) S := by
    split <;> (try simp only [hr]) <;> exact hy
  rw [hy', hn, Instr.exec]
  cases i.guard.holds a <;> simp

/-- The whole program backwards: the accumulators it sends into S. -/
def preRun : Program → List Ivl → List Ivl
  | [], S => S
  | i :: p, S => i.pre (preRun p S)

theorem mem_preRun (p : Program) (S : List Ivl) (a : Int) : InS a (preRun p S) ↔ InS (run p a) S := by
  induction p generalizing a with
  | nil => rfl
  | cons i p ih => simp only [preRun, Instr.mem_pre, ih, run_cons]

/-! Counting. -/

def size (I : Ivl) : Nat := (I.2 - I.1 + 1).toNat

def total (S : List Ivl) : Nat := (S.map size).sum

/-- Every interval nonempty, and each ends before the next begins. -/
def gapped : List Ivl → Bool
  | [] => true
  | [I] => decide (I.1 ≤ I.2)
  | I :: J :: t => decide (I.1 ≤ I.2) && decide (I.2 < J.1) && gapped (J :: t)

/-- The integers of an interval, in order. -/
def enum (I : Ivl) : List Int := (List.range (size I)).map fun (k : Nat) => I.1 + (k : Int)

theorem mem_enum (I : Ivl) (x : Int) : x ∈ enum I ↔ InI x I := by
  simp only [enum, List.mem_map, List.mem_range, size, InI]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨(x - I.1).toNat, by omega, by omega⟩

theorem enum_nodup (I : Ivl) : (enum I).Nodup := by
  simp only [enum, List.Nodup, List.pairwise_map]
  exact List.nodup_range.imp fun h e => h (by omega)

theorem gapped_tail {I : Ivl} {t : List Ivl} (h : gapped (I :: t) = true) : gapped t = true := by
  cases t with
  | nil => rfl
  | cons J t => simp only [gapped, Bool.and_eq_true] at h; exact h.2

theorem gapped_head {I : Ivl} {t : List Ivl} (h : gapped (I :: t) = true) : I.1 ≤ I.2 := by
  cases t with
  | nil => simpa [gapped] using h
  | cons J t => simp only [gapped, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

theorem gapped_lt {I : Ivl} {t : List Ivl} (h : gapped (I :: t) = true) : ∀ K ∈ t, I.2 < K.1 := by
  induction t generalizing I with
  | nil => simp
  | cons J t ih =>
    simp only [gapped, Bool.and_eq_true, decide_eq_true_eq] at h
    have hJ := gapped_head h.2
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · exact h.1.2
    · have := ih h.2 K hK; omega

theorem gapped_pairwise {S : List Ivl} (h : gapped S = true) : S.Pairwise fun I J => I.2 < J.1 := by
  induction S with
  | nil => exact .nil
  | cons I t ih => exact List.Pairwise.cons (gapped_lt h) (ih (gapped_tail h))

/-- Exactly n integers satisfy P (the shape of `Answer2`, for any property). -/
def Count (P : Int → Prop) (n : Nat) : Prop :=
  ∃ l : List Int, l.Nodup ∧ (∀ x, x ∈ l ↔ P x) ∧ l.length = n

theorem answer2_iff (p : Program) (n : Nat) : Answer2 p n ↔ Count (fun x => run p x = item) n := Iff.rfl

theorem Count.congr {P Q : Int → Prop} {n : Nat} (h : Count P n) (e : ∀ x, P x ↔ Q x) : Count Q n := by
  obtain ⟨l, hn, hl, hlen⟩ := h
  exact ⟨l, hn, fun x => (hl x).trans (e x), hlen⟩

/-- Two properties that no integer has at once: their counts add up. -/
theorem Count.union {P Q : Int → Prop} {n m : Nat} (hp : Count P n) (hq : Count Q m)
    (d : ∀ x, P x → Q x → False) : Count (fun x => P x ∨ Q x) (n + m) := by
  obtain ⟨l, hn, hl, rfl⟩ := hp
  obtain ⟨l', hn', hl', rfl⟩ := hq
  refine ⟨l ++ l', ?_, fun x => by simp [hl, hl'], by simp⟩
  simp only [List.Nodup, List.pairwise_append]
  exact ⟨hn, hn', fun a ha b hb e => by subst e; exact d a ((hl a).mp ha) ((hl' a).mp hb)⟩

/-- A list of intervals that is sorted with gaps holds exactly `total S` integers. -/
theorem count_of_gapped {S : List Ivl} (h : gapped S = true) : Count (fun x => InS x S) (total S) := by
  refine ⟨S.flatMap enum, ?_, ?_, ?_⟩
  · simp only [List.Nodup]
    rw [List.pairwise_flatMap]
    refine ⟨fun I _ => enum_nodup I, (gapped_pairwise h).imp fun hlt x hx y hy e => ?_⟩
    subst e
    have := (mem_enum _ _).mp hx; have := (mem_enum _ _).mp hy
    simp only [InI] at *; omega
  · intro x; simp only [List.mem_flatMap, mem_enum, InS]
  · simp [total, List.length_flatMap, enum]

/-- What the kernel runs for one piece: the backward pass of p from S, the gap check and the count. -/
def check (p : Program) (S : List Ivl) (n : Nat) : Bool :=
  let R := preRun p S
  gapped R && total R == n

theorem count_of_check {p : Program} {S : List Ivl} {n : Nat} (h : check p S n = true) :
    Count (fun x => InS (run p x) S) n := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.2]; exact (count_of_gapped h.1).congr fun x => mem_preRun p S x

/-- The whole check for a short program. -/
def check2 (p : Program) (n : Nat) : Bool := check p [(item, item)] n

theorem answer2_of_check {p : Program} {n : Nat} (h : check2 p n = true) : Answer2 p n :=
  (count_of_check h).congr fun x => by simp [InS, InI]; omega

/-! Splitting the work. For the puzzle input one backward pass is too much for the kernel's memory, so the
IDs are cut into pieces by the value their accumulator has after the top lines, and each piece is checked by
its own theorem. -/

/-- The parts of S below c, and from c up. -/
def below (c : Int) (S : List Ivl) : List Ivl := (S.map fun I => (I.1, min I.2 (c - 1))).filter nonempty
def atLeast (c : Int) (S : List Ivl) : List Ivl := (S.map fun I => (max I.1 c, I.2)).filter nonempty

theorem inS_below (c : Int) (S : List Ivl) (v : Int) : InS v (below c S) ↔ v < c ∧ InS v S := by
  rw [below, inS_filter]; simp only [InS, List.mem_map, InI]
  constructor
  · rintro ⟨_, ⟨I, hI, rfl⟩, h⟩; exact ⟨by omega, I, hI, by omega⟩
  · rintro ⟨hc, I, hI, h⟩; exact ⟨_, ⟨I, hI, rfl⟩, by simp only; omega⟩

theorem inS_atLeast (c : Int) (S : List Ivl) (v : Int) : InS v (atLeast c S) ↔ c ≤ v ∧ InS v S := by
  rw [atLeast, inS_filter]; simp only [InS, List.mem_map, InI]
  constructor
  · rintro ⟨_, ⟨I, hI, rfl⟩, h⟩; exact ⟨by omega, I, hI, by omega⟩
  · rintro ⟨hc, I, hI, h⟩; exact ⟨_, ⟨I, hI, rfl⟩, by simp only; omega⟩

/-- Two lists, side by side, related element by element. -/
inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b l l'} : R a b → All2 R l l' → All2 R (a :: l) (b :: l')

/-- S cut at each of the values cs. -/
def pieces : List Int → List Ivl → List (List Ivl)
  | [], S => [S]
  | c :: cs, S => below c S :: pieces cs (atLeast c S)

theorem count_pieces (p : Program) (cs : List Int) (S : List Ivl) (ns : List Nat)
    (h : All2 (fun T n => Count (fun x => InS (run p x) T) n) (pieces cs S) ns) :
    Count (fun x => InS (run p x) S) ns.sum := by
  induction cs generalizing S ns with
  | nil =>
    cases h with
    | cons h₁ h₂ => cases h₂; simpa using h₁
  | cons c cs ih =>
    cases h with
    | cons h₁ h₂ =>
      rw [List.sum_cons]
      refine (Count.union h₁ (ih _ _ h₂) fun x a b => ?_).congr fun x => ?_
      · rw [inS_below] at a; rw [inS_atLeast] at b; omega
      · rw [inS_below, inS_atLeast]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; by_cases hc : run p x < c
          · exact .inl ⟨hc, h⟩
          · exact .inr ⟨by omega, h⟩

theorem forall₂_of_getD {α β : Type} {R : α → β → Prop} (d : α) (e : β) :
    ∀ (l : List α) (ns : List β), l.length = ns.length →
      (∀ j, j < l.length → R (l.getD j d) (ns.getD j e)) → All2 R l ns
  | [], [], _, _ => .nil
  | a :: l, n :: ns, hl, h =>
    .cons (h 0 (by simp)) (forall₂_of_getD d e l ns (by simpa using hl)
      fun j hj => by simpa using h (j + 1) (by simpa using hj))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- The program split after its top k lines: count, piece by piece, the IDs whose accumulator after those
lines lies in what the bottom lines send to 2026. -/
theorem answer2_of_pieces (p : Program) (k : Nat) (cs : List Int) (ns : List Nat)
    (hl : (pieces cs (preRun (p.drop k) [(item, item)])).length = ns.length)
    (h : ∀ j, j < ns.length →
      check (p.take k) ((pieces cs (preRun (p.drop k) [(item, item)])).getD j []) (ns.getD j 0) = true) :
    Answer2 p ns.sum := by
  have := count_pieces (p.take k) cs _ ns
    (forall₂_of_getD (R := fun T n => Count (fun x => InS (run (p.take k) x) T) n) [] 0 _ _ hl
      fun j hj => count_of_check (h j (hl ▸ hj)))
  refine this.congr fun x => ?_
  rw [mem_preRun, ← run_append, List.take_append_drop]
  simp [InS, InI]; omega

end Day11
