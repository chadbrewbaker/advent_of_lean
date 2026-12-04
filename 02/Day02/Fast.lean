/-
Day 2: the fastest algorithm, one pass for both parts, and the facts the NEON kernel relies on.
AI-assisted (Claude), human review required.

Number the colors around the cycle starting at orange, with red last: `rot` is o 1, y 2, g 3, b 4,
v 5, r 6 (the robot starts on red, 6). In this numbering one pass suffices for both parts:

* part 1: a move to a color with `rot` at most the current one costs a lap, and the moves telescope,
          so `answer = 6 · laps + rot(last) − 6`;
* part 2: `rot = 6 − key`, so `answer2 = 6 · n − maxKey = 6 · n + min rot − 6`.

* `St`, `St.step`, `fused` : the one-pass algorithm, O(1) state per letter.
  `fused_eq : fused prog = (answer prog, answer2 prog)`. With `Lower.readAll` it reads each letter
  once (`fusedDT_optimal`), matching the lower bound exactly.
* The kernel works on bytes. `kmap x = (x and 30) · 56 mod 256` (two NEON ops, `and` and `mul`) gives
  the letters o y g b v r the values 16 64 80 112 208 240, increasing like `rot` (`kmap_le_iff`), so
  comparing lane values compares `rot`, and `rotOfK` reads `rot` back from the smallest lane value
  (`rotOfK_kmap`, `rotOfK_min`).
* `kLaps` counts positions whose lane value is at most the previous one (red before the first
  letter); `kLaps_eq` shows it is `laps`. `kLapsFrom_append` splits the count at any block boundary,
  carrying the last byte of the previous block (what `ext` does).
* `lanes`: 16 lane counters, one per byte position in a block, each adding 0 or 1 per block. Their sum
  is the count (`lanes_sum`) and each is at most the number of blocks (`lanes_le`), so with at most
  255 blocks between widenings the 8-bit lanes never wrap (`lanes_mod`).
-/
import Day02.Algo
import Day02.Part2Closed
import Day02.Lower

namespace Day02

/-! ### One pass in the `rot` numbering -/

/-- A color index numbered around the cycle starting at orange, red last. -/
def rotN (a : Nat) : Nat := if a = 0 then 6 else a

/-- o 1, y 2, g 3, b 4, v 5, r 6. -/
def Color.rot (c : Color) : Nat := rotN c.idx

theorem rot_key (c : Color) : c.rot + key c = 6 := by cases c <;> rfl

theorem rot_le (c : Color) : 1 ≤ c.rot ∧ c.rot ≤ 6 := by cases c <;> decide

/-- One move from color index `a`, in the `rot` numbering: it costs the difference, plus a lap if
the new color is not later around the cycle. -/
theorem move_rot {a : Nat} (ha : a < 6) (c : Color) :
    (c.idx + 5 - a) % 6 + 1 + rotN a = c.rot + 6 * (if c.rot ≤ rotN a then 1 else 0) := by
  have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases this with h | h | h | h | h | h <;> subst h <;> cases c <;> decide

/-- The state after a prefix. -/
structure St where
  prev : Nat    -- `rot` of the color the robot is on
  laps : Nat    -- moves to a color with `rot` at most the current one
  minRot : Nat  -- smallest `rot` read (6 if none)
  len : Nat     -- letters read

def St.step (s : St) (c : Color) : St :=
  ⟨c.rot, s.laps + (if c.rot ≤ s.prev then 1 else 0), min s.minRot c.rot, s.len + 1⟩

/-- Start on red. -/
def St.start : St := ⟨6, 0, 6, 0⟩

/-- Both answers in one pass. -/
def fused (prog : List Color) : Nat × Nat :=
  let s := prog.foldl St.step St.start
  (6 * s.laps + s.prev - 6, 6 * s.len + s.minRot - 6)

/-- The smallest `rot` in a program (6 if empty). -/
def minRotL : List Color → Nat
  | [] => 6
  | c :: cs => min c.rot (minRotL cs)

theorem minRotL_maxKey : ∀ prog : List Color, minRotL prog + maxKey prog = 6
  | [] => rfl
  | c :: cs => by
    have := minRotL_maxKey cs
    have := rot_key c
    simp only [minRotL, maxKey]
    omega

theorem maxKey_le_five : ∀ prog : List Color, maxKey prog ≤ 5
  | [] => by decide
  | c :: cs => by
    have := maxKey_le_five cs
    have : key c ≤ 5 := by cases c <;> decide
    simp only [maxKey]
    omega

theorem fold_inv : ∀ (prog : List Color) (a : Nat) (s : St), a < 6 → s.prev = rotN a →
    s.minRot ≤ 6 →
    distance a prog + s.prev + 6 * s.laps =
        6 * (prog.foldl St.step s).laps + (prog.foldl St.step s).prev ∧
      (prog.foldl St.step s).minRot = min s.minRot (minRotL prog) ∧
      (prog.foldl St.step s).len = s.len + prog.length
  | [], a, s, _, _, hm => by
    simp only [List.foldl_nil, distance, minRotL, List.length_nil]
    omega
  | c :: cs, a, s, ha, hp, hm => by
    have hr := rot_le c
    have ih := fold_inv cs c.idx (s.step c) c.idx_lt rfl (by simp only [St.step]; omega)
    have hd := distance_cons ha c cs
    have hmv := move_rot ha c
    simp only [List.foldl_cons, St.step, minRotL, List.length_cons] at ih ⊢
    rw [hd, hp]
    rw [hp] at ih
    refine ⟨?_, ?_, ?_⟩
    · have e := ih.1
      have : c.rot = rotN c.idx := rfl
      omega
    · rw [ih.2.1]; omega
    · rw [ih.2.2]; omega

theorem fused_eq (prog : List Color) : fused prog = (answer prog, answer2 prog) := by
  have h := fold_inv prog 0 St.start (by decide) rfl (by decide)
  have hk := minRotL_maxKey prog
  have h5 := maxKey_le_five prog
  have hc1 := answer2_closed prog
  unfold fused
  simp only [St.start, Prod.mk.injEq] at h ⊢
  constructor
  · unfold answer; omega
  · rw [hc1, h.2.1, h.2.2]
    cases prog with
    | nil => simp [maxKey, minRotL]
    | cons c cs => simp only [List.length_cons] at *; omega

/-- The optimal algorithm: read each letter once, in order, and run the one pass. -/
def fusedDT (n : Nat) : DT (Nat × Nat) := readAll fused n

theorem fusedDT_optimal (n : Nat) :
    (fusedDT n).Correct (fun xs => (answer xs, answer2 xs)) n ∧
    (∀ xs : List Color, xs.length = n → ((fusedDT n).reads xs).length = n) ∧
    (∀ t : DT (Nat × Nat), t.Correct (fun xs => (answer xs, answer2 xs)) n →
      n ≤ (t.reads (reds n)).length) := by
  refine ⟨fun xs hx => ?_, fun xs hx => readAll_reads fused n xs hx,
    fun t ht => lower_bound_both n t ht⟩
  show (fusedDT n).eval xs = (answer xs, answer2 xs)
  rw [← fused_eq]
  exact readAll_correct fused n xs hx

/-! ### Bytes and lanes -/

/-- The letter's byte (ASCII). -/
def Color.byte : Color → Nat
  | .r => 114 | .o => 111 | .y => 121 | .g => 103 | .b => 98 | .v => 118

theorem ofChar_byte (c : Color) : Color.ofChar? (Char.ofNat c.byte) = some c := by
  cases c <;> decide

/-- The kernel's lane value of a byte: `and #30`, then `mul #56`, on 8-bit lanes. -/
def kmap (x : Nat) : Nat := (x &&& 30) * 56 % 256

example : [Color.o, .y, .g, .b, .v, .r].map (fun c => kmap c.byte) = [16, 64, 80, 112, 208, 240] := by
  decide

/-- Lane values compare like `rot`. -/
theorem kmap_le_iff (c d : Color) : kmap c.byte ≤ kmap d.byte ↔ c.rot ≤ d.rot := by
  cases c <;> cases d <;> decide

/-- `rot` from a lane value (any value above 208 is red, 6; the kernel starts its minimum at 255). -/
def rotOfK (k : Nat) : Nat :=
  if k ≤ 16 then 1 else if k ≤ 64 then 2 else if k ≤ 80 then 3 else if k ≤ 112 then 4
  else if k ≤ 208 then 5 else 6

theorem rotOfK_kmap (c : Color) : rotOfK (kmap c.byte) = c.rot := by cases c <;> decide

theorem rotOfK_mono {x y : Nat} (h : x ≤ y) : rotOfK x ≤ rotOfK y := by
  unfold rotOfK
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem rotOfK_min (x y : Nat) : rotOfK (min x y) = min (rotOfK x) (rotOfK y) := by
  rcases Nat.le_total x y with h | h
  · rw [Nat.min_eq_left h, Nat.min_eq_left (rotOfK_mono h)]
  · rw [Nat.min_eq_right h, Nat.min_eq_right (rotOfK_mono h)]

/-- The kernel's part 2: the smallest lane value, starting from 255, read back as `rot`. -/
theorem rotOfK_foldl_min : ∀ (prog : List Color) (m : Nat), m ≤ 255 → 208 < m →
    rotOfK ((prog.map fun c => kmap c.byte).foldl min m) = minRotL prog
  | [], m, h1, h2 => by
    simp only [List.map_nil, List.foldl_nil, minRotL, rotOfK]
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega
  | c :: cs, m, h1, h2 => by
    simp only [List.map_cons, List.foldl_cons, minRotL]
    have hk : kmap c.byte ≤ 240 := by cases c <;> decide
    rw [show ((cs.map fun c => kmap c.byte).foldl min (min m (kmap c.byte))) =
        min (kmap c.byte) ((cs.map fun c => kmap c.byte).foldl min m) from ?_]
    · rw [rotOfK_min, rotOfK_kmap, rotOfK_foldl_min cs m h1 h2]
    · exact foldl_min_comm _ _ _
where
  foldl_min_comm : ∀ (l : List Nat) (m x : Nat), l.foldl min (min m x) = min x (l.foldl min m)
    | [], m, x => by simp only [List.foldl_nil]; omega
    | y :: ys, m, x => by
      simp only [List.foldl_cons]
      rw [show min (min m x) y = min (min m y) x by omega, foldl_min_comm ys (min m y) x]

/-- Positions whose lane value is at most the previous byte's, starting after byte `p`. -/
def kLapsFrom (p : Nat) (bs : List Nat) : Nat :=
  ((p :: bs).zip bs).countP (fun pc => decide (kmap pc.2 ≤ kmap pc.1))

/-- The kernel's lap count: before the first letter is red (114). -/
def kLaps (bs : List Nat) : Nat := kLapsFrom 114 bs

/-- Split anywhere: the second part starts after the last byte of the first. -/
theorem kLapsFrom_append : ∀ (p : Nat) (l₁ l₂ : List Nat),
    kLapsFrom p (l₁ ++ l₂) = kLapsFrom p l₁ + kLapsFrom (l₁.getLastD p) l₂
  | p, [], l₂ => by simp [kLapsFrom]
  | p, x :: xs, l₂ => by
    have ih := kLapsFrom_append x xs l₂
    simp only [kLapsFrom, List.cons_append, List.zip_cons_cons, List.countP_cons] at ih ⊢
    rw [ih]
    have : (x :: xs).getLastD p = xs.getLastD x := by
      cases xs with
      | nil => rfl
      | cons y ys => simp [List.getLastD_eq_getLast?, List.getLast?_cons]
    rw [this]
    omega

/-- The lane count is the `laps` of the one pass. -/
theorem kLapsFrom_eq : ∀ (prog : List Color) (d : Color) (s : St), s.prev = d.rot →
    s.laps + kLapsFrom d.byte (prog.map Color.byte) = (prog.foldl St.step s).laps
  | [], _, s, _ => by simp [kLapsFrom]
  | c :: cs, d, s, hp => by
    have ih := kLapsFrom_eq cs c (s.step c) rfl
    simp only [List.map_cons, List.foldl_cons, kLapsFrom, List.zip_cons_cons, List.countP_cons] at ih ⊢
    rw [← ih]
    simp only [St.step, hp]
    have h := kmap_le_iff c d
    by_cases hc : c.rot ≤ d.rot
    · simp [hc, h.2 hc]; omega
    · have : ¬ kmap c.byte ≤ kmap d.byte := fun e => hc (h.1 e)
      simp [hc, this]

theorem kLaps_eq (prog : List Color) : kLaps (prog.map Color.byte) = (prog.foldl St.step St.start).laps := by
  have := kLapsFrom_eq prog .r St.start rfl
  simp only [St.start, Nat.zero_add] at this
  exact this

/-! ### Lane counters -/

/-- Add one block's 0/1 lane results to 16 lane counters. -/
def addLanes (acc : List Nat) (blk : List Bool) : List Nat :=
  List.zipWith (fun a b => a + if b then 1 else 0) acc blk

/-- The lane counters after a list of blocks, from zero. -/
def lanes (blocks : List (List Bool)) : List Nat :=
  blocks.foldl addLanes (List.replicate 16 0)

theorem addLanes_sum : ∀ (acc : List Nat) (blk : List Bool), acc.length = blk.length →
    (addLanes acc blk).sum = acc.sum + blk.count true
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    have := addLanes_sum as bs (by simpa using h)
    simp only [addLanes, List.zipWith_cons_cons, List.sum_cons, List.count_cons] at this ⊢
    rw [this]
    cases b <;> simp <;> omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem addLanes_length (acc : List Nat) (blk : List Bool) (h : acc.length = blk.length) :
    (addLanes acc blk).length = acc.length := by
  simp [addLanes, List.length_zipWith, h]

theorem foldl_lanes : ∀ (blocks : List (List Bool)) (acc : List Nat) (m : Nat),
    acc.length = 16 → (∀ blk ∈ blocks, blk.length = 16) → (∀ a ∈ acc, a ≤ m) →
    (blocks.foldl addLanes acc).length = 16 ∧
    (blocks.foldl addLanes acc).sum = acc.sum + (blocks.map (·.count true)).sum ∧
    ∀ a ∈ blocks.foldl addLanes acc, a ≤ m + blocks.length
  | [], acc, m, h1, _, h3 => by simp [h1]; exact h3
  | blk :: rest, acc, m, h1, h2, h3 => by
    have hb : blk.length = 16 := h2 blk (by simp)
    have hl : (addLanes acc blk).length = 16 := by rw [addLanes_length acc blk (by omega), h1]
    have hle : ∀ a ∈ addLanes acc blk, a ≤ m + 1 := by
      intro a ha
      simp only [addLanes, List.mem_iff_getElem, List.length_zipWith, List.getElem_zipWith] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      have := h3 acc[i] (List.getElem_mem _)
      split <;> omega
    have ih := foldl_lanes rest (addLanes acc blk) (m + 1) hl (fun b hb' => h2 b (by simp [hb'])) hle
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨ih.1, ?_, fun a ha => by have := ih.2.2 a ha; omega⟩
    rw [ih.2.1, addLanes_sum acc blk (by omega)]
    omega

/-- The lane counters add up to the number of `true` results. -/
theorem lanes_sum (blocks : List (List Bool)) (h : ∀ blk ∈ blocks, blk.length = 16) :
    (lanes blocks).sum = (blocks.map (·.count true)).sum := by
  have := (foldl_lanes blocks (List.replicate 16 0) 0 (by simp) h (by simp)).2.1
  simpa [lanes] using this

/-- Each lane counter is at most the number of blocks. -/
theorem lanes_le (blocks : List (List Bool)) (h : ∀ blk ∈ blocks, blk.length = 16) :
    ∀ a ∈ lanes blocks, a ≤ blocks.length := by
  intro a ha
  have := (foldl_lanes blocks (List.replicate 16 0) 0 (by simp) h (by simp)).2.2 a ha
  omega

/-- With at most 255 blocks the 8-bit lane counters hold the exact counts. -/
theorem lanes_mod (blocks : List (List Bool)) (h : ∀ blk ∈ blocks, blk.length = 16)
    (hm : blocks.length ≤ 255) : ∀ a ∈ lanes blocks, a % 256 = a := by
  intro a ha
  have := lanes_le blocks h a ha
  omega

end Day02
