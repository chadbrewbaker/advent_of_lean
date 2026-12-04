/-
Advent of Lean, day 2, on x86: the AVX-512 kernels of `02/perf/day02_fast.c` (Intel Xeon, Emerald
Rapids class: AVX-512 BW/VBMI/VBMI2 and GFNI).
AI-assisted (Claude), human review required.

* `gf_rot`        : `vgf2p8affineqb` with the matrix `0x043E210000000000` and constant 0 sends each
                    letter's byte straight to its `rot` (o1 y2 g3 b4 v5 r6). One instruction, port 0.
* `vb_rot`        : the `vpermb` table (indexed by the byte's low 6 bits) does the same, on port 5.
* `pshufb_rot`    : the AVX2 `vpshufb` table, indexed by `(byte >> 1) & 15`, does the same.
* `x6prev_eq`     : `valignq` by 7 qwords then `vpshldq` by 8 bits gives, in every byte, the byte
                    before it, with the previous block's last byte in byte 0.
* `ofFn_prevOf`   : read as lists, that is the block shifted up one, after the previous block's last.
* `rLapsFrom_append`, `rLaps_eq`, `answer_rLaps` : counting lanes whose `rot` is at most the previous
                    one's, block by block from red (6), gives the laps, and part 1 is
                    6 · laps + rot(last) − 6.
* `x7prev_eq`     : x7's shift: `vpermb` rotates the mapped block up one byte (byte 0 gets byte 63)
                    and a blend takes byte 0 from the previous block's rotation.
* `ternlog_cannot_count` : one `vpternlogd` per block cannot be the whole count: two programs of
                    256 letters, same length and last letter, leave every lane's counter in the same
                    state, for every bitwise update, while their part 1 answers differ.
* `aligned_floor` : without a split load, five vector operations per 64 letters (a map, two for the
                    shift, the compare, the count), so 2.5 cycles per block.
* `x5_floor`, `x6_floor`, `pt2_floor` : the port roofline from the measured throughputs
                    (`02/perf/probes/results/x86ports.txt`): with 512-bit operations in flight a cycle
                    issues at most one vector operation on port 0 and one on port 5.
-/
import Day02.Fast
import Day02.Roofline

namespace Day02.X86

open Day02

/-! ### Byte maps -/

/-- Parity of the low 8 bits. -/
def parity8 (x : Nat) : Nat := (List.range 8).foldl (fun acc i => acc ^^^ ((x >>> i) &&& 1)) 0

/-- `vgf2p8affineqb` on one byte (Intel SDM): output bit `i` is the parity of
`A.byte[7 - i] AND x`, XOR bit `i` of the constant. `A` is the qword holding the matrix. -/
def gfAffine (A imm x : Nat) : Nat :=
  (List.range 8).foldl
    (fun acc i => acc ||| (((parity8 (((A >>> (8 * (7 - i))) &&& 255) &&& x)) ^^^ ((imm >>> i) &&& 1)) <<< i)) 0

/-- The matrix of `day02_fast.c` (`GF_A`): rows 0x04, 0x3E, 0x21 for output bits 0, 1, 2. -/
def gfA : Nat := 0x043E210000000000

/-- One GFNI instruction maps each letter to its `rot`. -/
theorem gf_rot (c : Color) : gfAffine gfA 0 c.byte = c.rot := by
  cases c <;> decide

/-- The `vpermb` table: `rot` at the byte's low 6 bits (b 34, g 39, o 47, r 50, v 54, y 57). -/
def vbTab : List Nat :=
  (List.range 64).map fun i =>
    if i = 34 then 4 else if i = 39 then 3 else if i = 47 then 1 else if i = 50 then 6
    else if i = 54 then 5 else if i = 57 then 2 else 0

theorem vb_rot (c : Color) : vbTab.getD (c.byte % 64) 0 = c.rot := by
  cases c <;> decide

/-- The AVX2 `vpshufb` table (one 16-byte lane), indexed by `(byte >> 1) & 15`. -/
def shufTab : List Nat := [0, 4, 0, 3, 0, 0, 0, 1, 0, 6, 0, 5, 2, 0, 0, 0]

theorem pshufb_rot (c : Color) : shufTab.getD ((c.byte >>> 1) % 16) 0 = c.rot := by
  cases c <;> decide

/-! ### The shift of x6 -/

/-- `valignq dst, a, b, 7` on 64 bytes: qword `q` of the result is qword `q − 1` of `a`, and qword 0
is qword 7 of `b`. -/
def valignq7 {α : Type} (a b : Fin 64 → α) (j : Fin 64) : α :=
  if h : j.val < 8 then b ⟨56 + j.val, by omega⟩ else a ⟨j.val - 8, by have := j.isLt; omega⟩

/-- `vpshldq dst, a, b, 8`: each qword is `(a << 8) | (b >> 56)`, so byte 0 of a qword is byte 7 of
`b`'s qword and byte `k > 0` is byte `k − 1` of `a`'s. -/
def vpshldq8 {α : Type} (a b : Fin 64 → α) (j : Fin 64) : α :=
  if h : j.val % 8 = 0 then b ⟨j.val + 7, by have := j.isLt; omega⟩
  else a ⟨j.val - 1, by have := j.isLt; omega⟩

/-- What the compare needs: the previous byte in every lane, the previous block's last in lane 0. -/
def prevOf {α : Type} (h last : Fin 64 → α) (j : Fin 64) : α :=
  if h0 : j.val = 0 then last ⟨63, by omega⟩ else h ⟨j.val - 1, by have := j.isLt; omega⟩

/-- `x6prev` in `day02_fast.c` is right: two instructions (port 5, then port 0). -/
theorem x6prev_eq {α : Type} (h last : Fin 64 → α) : vpshldq8 h (valignq7 h last) = prevOf h last := by
  funext ⟨j, hj⟩
  simp only [vpshldq8, valignq7, prevOf]
  by_cases h0 : j = 0
  · subst h0; rfl
  · by_cases h8 : j % 8 = 0
    · have h7 : ¬ (j + 7 < 8) := by omega
      simp only [h8, h7, h0, dite_true, dite_false]
      exact congrArg h (Fin.ext (by simp only; omega))
    · simp only [h8, h0, dite_false]

/-- Read as lists, the shifted block is the previous block's last byte, then the block without its
own last byte. -/
theorem ofFn_prevOf {α : Type} (h last : Fin 64 → α) :
    List.ofFn (prevOf h last) = last ⟨63, by omega⟩ :: (List.ofFn h).dropLast := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_ofFn, prevOf]
    by_cases h0 : j = 0
    · subst h0; simp
    · simp only [h0, dite_false]
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [List.getElem_cons_succ, List.getElem_dropLast, List.getElem_ofFn]
      rfl

/-- `vpermb` with the index vector of x7 (`rot1`): byte `j` gets byte `j − 1`, byte 0 gets byte 63. -/
def vpermbRot {α : Type} (a : Fin 64 → α) (j : Fin 64) : α :=
  if h0 : j.val = 0 then a ⟨63, by omega⟩ else a ⟨j.val - 1, by have := j.isLt; omega⟩

/-- `vpblendmb` with mask 1: byte 0 from `b`, the rest from `a`. -/
def blend0 {α : Type} (a b : Fin 64 → α) (j : Fin 64) : α := if j.val = 0 then b j else a j

/-- x7's shift is right: the rotation of this block, with byte 0 from the previous block's rotation. -/
theorem x7prev_eq {α : Type} (h last : Fin 64 → α) :
    blend0 (vpermbRot h) (vpermbRot last) = prevOf h last := by
  funext ⟨j, hj⟩
  simp only [blend0, vpermbRot, prevOf]
  by_cases h0 : j = 0
  · subst h0; rfl
  · simp only [h0, if_false, dite_false]

/-! ### Counting laps on `rot` values -/

/-- Positions whose value is at most the previous one's, starting after `p`. -/
def rLapsFrom (p : Nat) (rs : List Nat) : Nat :=
  ((p :: rs).zip rs).countP (fun pc => decide (pc.2 ≤ pc.1))

/-- A block's count, as the kernel computes it: lanes whose value is at most the shifted block's. -/
def blockLaps (h last : Fin 64 → Nat) : Nat :=
  ((List.ofFn h).zip (List.ofFn (prevOf h last))).countP (fun q => decide (q.1 ≤ q.2))

/-- Counting `a ≤ b` over pairs is counting `b ≥ a` over the swapped pairs. -/
theorem countP_zip_comm : ∀ (l₁ l₂ : List Nat),
    (l₁.zip l₂).countP (fun q => decide (q.1 ≤ q.2)) = (l₂.zip l₁).countP (fun q => decide (q.2 ≤ q.1))
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: xs, y :: ys => by
    simp only [List.zip_cons_cons, List.countP_cons, countP_zip_comm xs ys]

theorem zip_cons_dropLast {α : Type} : ∀ (p : α) (l : List α), (p :: l).zip l = (p :: l.dropLast).zip l
  | _, [] => rfl
  | _, [_] => rfl
  | p, x :: y :: ys => by
    have := zip_cons_dropLast x (y :: ys)
    simp only [List.zip_cons_cons, List.dropLast_cons_cons] at this ⊢
    rw [this]

/-- The kernel's block count is `rLapsFrom` from the previous block's last value. -/
theorem blockLaps_eq (h last : Fin 64 → Nat) :
    blockLaps h last = rLapsFrom (last ⟨63, by omega⟩) (List.ofFn h) := by
  unfold blockLaps rLapsFrom
  rw [ofFn_prevOf, zip_cons_dropLast, countP_zip_comm]

/-- Split anywhere: the second part starts after the last value of the first. -/
theorem rLapsFrom_append : ∀ (p : Nat) (l₁ l₂ : List Nat),
    rLapsFrom p (l₁ ++ l₂) = rLapsFrom p l₁ + rLapsFrom (l₁.getLastD p) l₂
  | p, [], l₂ => by simp [rLapsFrom]
  | p, x :: xs, l₂ => by
    have ih := rLapsFrom_append x xs l₂
    simp only [rLapsFrom, List.cons_append, List.zip_cons_cons, List.countP_cons] at ih ⊢
    rw [ih]
    have : (x :: xs).getLastD p = xs.getLastD x := by
      cases xs with
      | nil => rfl
      | cons y ys => simp [List.getLastD_eq_getLast?, List.getLast?_cons]
    rw [this]
    omega

theorem rLapsFrom_eq : ∀ (prog : List Color) (s : St),
    s.laps + rLapsFrom s.prev (prog.map Color.rot) = (prog.foldl St.step s).laps
  | [], s => by simp [rLapsFrom]
  | c :: cs, s => by
    have ih := rLapsFrom_eq cs (s.step c)
    simp only [List.map_cons, List.foldl_cons, rLapsFrom, List.zip_cons_cons, List.countP_cons] at ih ⊢
    rw [← ih]
    simp only [St.step]
    by_cases hc : c.rot ≤ s.prev <;> simp [hc] <;> omega

/-- From red (6), the lane count is the `laps` of the one pass. -/
theorem rLaps_eq (prog : List Color) :
    rLapsFrom 6 (prog.map Color.rot) = (prog.foldl St.step St.start).laps := by
  have := rLapsFrom_eq prog St.start
  simp only [St.start, Nat.zero_add] at this
  exact this

/-- The robot ends on the last letter's `rot`. -/
theorem fold_prev : ∀ (prog : List Color) (s : St),
    (prog.foldl St.step s).prev = (prog.getLast?.map Color.rot).getD s.prev
  | [], _ => rfl
  | [_], _ => rfl
  | c :: d :: ds, s => by
    rw [List.foldl_cons, fold_prev (d :: ds) (s.step c), List.getLast?_cons_cons]
    cases h : (d :: ds).getLast? with
    | none => simp at h
    | some e => rfl

/-- What every x86 kernel returns for part 1 (`*a1 = 6 * laps + ROT[last] - 6`). -/
theorem answer_rLaps (prog : List Color) (hne : prog ≠ []) :
    answer prog = 6 * rLapsFrom 6 (prog.map Color.rot) + (prog.getLast hne).rot - 6 := by
  have h := congrArg Prod.fst (fused_eq prog)
  simp only [fused] at h
  rw [← h, rLaps_eq, fold_prev, List.getLast?_eq_some_getLast hne]
  rfl

/-! ### One bitwise instruction cannot count -/

/-- Every map `Bool → Bool` (identity, not, clear, set) satisfies `f ∘ f ∘ f = f`. -/
theorem cube (f : Bool → Bool) (b : Bool) : f (f (f b)) = f b := by
  cases b <;> cases h1 : f true <;> cases h2 : f false <;> simp [h1, h2]

/-- 64-letter blocks of orange, with letter 1 of block `k` set to `z[k]`. -/
def zprog (z : List Color) : List Color :=
  (List.range (64 * z.length)).map fun i => if i % 64 = 1 then z.getD (i / 64) .o else .o

/-- The pairs lane `j` sees, block by block: the letter before position `64 b + j` (red before the
first) and the letter there. -/
def lanePairs (x : List Color) (j : Nat) : List (Color × Color) :=
  (List.range (x.length / 64)).map fun b =>
    (if 64 * b + j = 0 then .r else x.getD (64 * b + j - 1) .o, x.getD (64 * b + j) .o)

/-- A counter updated once per block by one bitwise instruction: each bit of lane `j` goes through a
map `Bool → Bool` chosen by the lane's pair (the instruction, its constants and the letter maps are
the same in every block). -/
def bitRun (u : Nat → Color → Color → Bool → Bool) (x : List Color) (j : Nat) (s : Bool) : Bool :=
  (lanePairs x j).foldl (fun s pc => u j pc.1 pc.2 s) s

def progX : List Color := zprog [.o, .o, .o, .y]
def progY : List Color := zprog [.o, .y, .y, .y]

theorem lanes_XY : ∀ j : Fin 64, lanePairs progX j.val = lanePairs progY j.val ∨ j.val = 1 ∨ j.val = 2 := by
  decide +kernel

theorem lane1_XY : lanePairs progX 1 = [(.o, .o), (.o, .o), (.o, .o), (.o, .y)] ∧
    lanePairs progY 1 = [(.o, .o), (.o, .y), (.o, .y), (.o, .y)] := by decide +kernel

theorem lane2_XY : lanePairs progX 2 = [(.o, .o), (.o, .o), (.o, .o), (.y, .o)] ∧
    lanePairs progY 2 = [(.o, .o), (.y, .o), (.y, .o), (.y, .o)] := by decide +kernel

theorem answers_XY : progX.length = progY.length ∧ progX.getLast? = progY.getLast? ∧
    answer progX = 1525 ∧ answer progY = 1513 := by decide +kernel

/-- Whatever the bitwise update, every bit of every lane ends the same on `progX` and `progY`; the
programs have the same length and last letter, and part 1 differs (1525 against 1513). So no
readout of such a counter gives part 1: the count needs an add. -/
theorem ternlog_cannot_count (u : Nat → Color → Color → Bool → Bool) (s : Nat → Bool) :
    (∀ j < 64, bitRun u progX j (s j) = bitRun u progY j (s j)) ∧
    progX.length = progY.length ∧ progX.getLast? = progY.getLast? ∧ answer progX ≠ answer progY := by
  refine ⟨fun j hj => ?_, answers_XY.1, answers_XY.2.1, by rw [answers_XY.2.2.1, answers_XY.2.2.2]; decide⟩
  rcases lanes_XY ⟨j, hj⟩ with h | h | h
  · simp only [bitRun, h]
  · simp only at h; subst h
    simp only [bitRun, lane1_XY.1, lane1_XY.2, List.foldl_cons, List.foldl_nil, cube]
  · simp only at h; subst h
    simp only [bitRun, lane2_XY.1, lane2_XY.2, List.foldl_cons, List.foldl_nil, cube]

/-! ### Port roofline -/

/-- What one cycle issues: 512-bit vector operations on port 0 and on port 5 (port 1's vector unit is
off while 512-bit operations are in flight), and 64-byte loads (a load that splits a cache line takes
two). -/
structure PCycle where
  p0 : Nat
  p5 : Nat
  loads : Nat

/-- Measured: one vector operation per cycle on each of ports 0 and 5, two 64-byte loads. -/
def PCycle.ok (c : PCycle) : Prop := c.p0 ≤ 1 ∧ c.p5 ≤ 1 ∧ c.loads ≤ 2

def ptot (f : PCycle → Nat) (s : List PCycle) : Nat := (s.map f).sum

theorem pbound (f : PCycle → Nat) (k : Nat) (s : List PCycle) (h : ∀ c ∈ s, f c ≤ k) :
    ptot f s ≤ k * s.length := by
  have := Roofline.bottleneck (s.map f) k (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact h c hc)
  simpa [ptot] using this

theorem pcycle_bounds (s : List PCycle) (h : ∀ c ∈ s, c.ok) :
    ptot PCycle.p0 s ≤ s.length ∧ ptot PCycle.p5 s ≤ s.length ∧ ptot PCycle.loads s ≤ 2 * s.length :=
  ⟨by simpa using pbound _ 1 s (fun c hc => (h c hc).1), by simpa using pbound _ 1 s (fun c hc => (h c hc).2.1),
    pbound _ 2 s (fun c hc => (h c hc).2.2)⟩

/-- x5 on `B` blocks of 64 letters: `vgf2p8affineqb` and `kmovq` on port 0, `vpermb` and `vpcmpub` on
port 5 (four operations on two ports), one aligned and one split load per block (three load slots on
two load ports). At least 2 cycles per block; the loads alone need 1.5. -/
theorem x5_floor (B : Nat) (s : List PCycle) (hok : ∀ c ∈ s, c.ok)
    (hall : 4 * B ≤ ptot PCycle.p0 s + ptot PCycle.p5 s) (hl : 3 * B ≤ ptot PCycle.loads s) :
    2 * B ≤ s.length ∧ 3 * B ≤ 2 * s.length := by
  have := pcycle_bounds s hok
  omega

/-- x6 on `B` blocks: `vgf2p8affineqb` and `vpshldq` on port 0, `valignq` and `vpcmpub` on port 5,
and a masked add on either: five operations on two ports, at least 5 cycles per two blocks. -/
theorem x6_floor (B : Nat) (s : List PCycle) (hok : ∀ c ∈ s, c.ok)
    (hall : 5 * B ≤ ptot PCycle.p0 s + ptot PCycle.p5 s) :
    5 * B ≤ 2 * s.length := by
  have := pcycle_bounds s hok
  omega

/-- The shift by `vpermt2b` (two port-5 cycles, measured) with `vpcmpub`: at least 3 cycles per block. -/
theorem pt2_floor (B : Nat) (s : List PCycle) (hok : ∀ c ∈ s, c.ok) (h5 : 3 * B ≤ ptot PCycle.p5 s) :
    3 * B ≤ s.length := by
  have := pcycle_bounds s hok
  omega

/-- The puzzle input, 1020 letters: 16 blocks (the last holds 60). Floors: x5 32 cycles, x6 40,
`vpermt2b` 48. Measured (`02/perf/results_bench_x86.txt`, means of ten runs): x5 63, x6 64, x7 54 (x7
at its floor of 40 plus the orange check, the masked last block and the call). -/
theorem input_floors (s₅ s₆ s₇ : List PCycle) (h₅ : ∀ c ∈ s₅, c.ok) (h₆ : ∀ c ∈ s₆, c.ok)
    (h₇ : ∀ c ∈ s₇, c.ok)
    (aall : 4 * 16 ≤ ptot PCycle.p0 s₅ + ptot PCycle.p5 s₅) (al : 3 * 16 ≤ ptot PCycle.loads s₅)
    (ball : 5 * 16 ≤ ptot PCycle.p0 s₆ + ptot PCycle.p5 s₆)
    (c5 : 3 * 16 ≤ ptot PCycle.p5 s₇) :
    32 ≤ s₅.length ∧ 40 ≤ s₆.length ∧ 48 ≤ s₇.length := by
  have := x5_floor 16 s₅ h₅ aall al
  have := x6_floor 16 s₆ h₆ ball
  have := pt2_floor 16 s₇ h₇ c5
  omega

/-- Without a split load. Per 64 letters a kernel needs: a map (`superopt/x86lanes.py`, outside this repo, search
A: a compare with one side unmapped never counts laps, for any map); a compare and a separate count
(`ternlog_cannot_count`, and `Limits.product_no` for `vpdpbusd`); and the previous letters' values from
the mapped block, which takes two vector slots (no AVX-512 instruction moves bytes across qwords from
two registers in one slot: `vpermt2b` takes two port-5 cycles, measured). Five slots on two ports. -/
theorem aligned_floor (B map shift cmpcount : Nat) (s : List PCycle) (hok : ∀ c ∈ s, c.ok)
    (hm : 1 ≤ map) (hs : 2 ≤ shift) (hc : 2 ≤ cmpcount)
    (hall : (map + shift + cmpcount) * B ≤ ptot PCycle.p0 s + ptot PCycle.p5 s) :
    5 * B ≤ 2 * s.length := by
  have := pcycle_bounds s hok
  have : 5 * B ≤ (map + shift + cmpcount) * B := Nat.mul_le_mul_right B (by omega)
  omega

/-- x7: `vgf2p8affineqb` and `kmovq` on port 0, `vpermb` and `vpcmpub` on port 5, `vpblendmb` on
either: the same 2.5 cycles per block as x6, but with the count in `popcnt` there is no vector sum
at the end. -/
theorem x7_floor (B : Nat) (s : List PCycle) (hok : ∀ c ∈ s, c.ok)
    (hall : 5 * B ≤ ptot PCycle.p0 s + ptot PCycle.p5 s) : 5 * B ≤ 2 * s.length :=
  x6_floor B s hok hall

/-- Any kernel that spends four vector operations per 64 letters (two byte maps, or one map and a
one-instruction shift; a compare; a count) needs 2 cycles per block, so 32 for the input: x5's
design meets it on ports and loses it to the split load. -/
theorem four_op_floor (B : Nat) (s : List PCycle) (hok : ∀ c ∈ s, c.ok)
    (hall : 4 * B ≤ ptot PCycle.p0 s + ptot PCycle.p5 s) : 2 * B ≤ s.length := by
  have := pcycle_bounds s hok
  omega

end Day02.X86
