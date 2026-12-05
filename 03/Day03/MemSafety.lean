/-
Advent of Code 2026, Day 3: every array index of the corner sweep (`03/perf/day03_fast.c`: build_lines,
build_lines_masks, put_line, at, p1_bits, sweep_high and the v3 / v4 inner loops) is in bounds, for every map of
1 to 192 rows and columns. AI-assisted (Claude), human review required.

This is a proof about the index arithmetic, transcribed by hand from the C (each theorem names the line it covers).
It holds for every map size up to `MAXD`, but it is not a proof about the C semantics. `cbmc/` in
smt_solvers/_incoming/advent_of_lean_tools/03 checks the C source itself with CBMC, for small maps
(MAXD = 6). The shipped build is unchanged: no checks are added at run time.

* `at_add`: walking a line family by `SLOT * a` from `at(L, line, k)` reaches `at(L, line + a, k)`, so the
  loops' pointer arithmetic is a line index.
* `slot_ok`, `SlotRead`: a 16-byte load at byte `k / 8` of a 40-byte slot stays in its slot for every `k < 192`.
  Only the `line` and copy `k % 8` that the load names are touched.
* `v3_reads`, `v4_reads`: the three streams of the v3 inner loop (units 0 … A) and v4 (units 0 … A − 1) read only
  slots of lines that `build_lines` wrote.
* `p1_reads`, `high_reads`, `mask_writes`, `line_writes`: the same for the other accesses.
-/

namespace Day03.MemSafety

/-- The constants of `day03_fast.c`. -/
def MAXD : Nat := 192
def SLOT : Nat := 40
def NLINE : Nat := 2 * MAXD + 8

/-- `atOff line k`: byte offset of `at(L, line, k)` from the start of a line family `L[8][NLINE][SLOT]`. -/
def atOff (line k : Nat) : Nat := ((k % 8) * NLINE + line) * SLOT + k / 8

theorem at_add (line k a : Nat) : atOff line k + SLOT * a = atOff (line + a) k := by
  unfold atOff SLOT; omega

/-- A read of `len` bytes at `extra` bytes past `at(L, line, k)`: inside slot `line` of copy `k % 8`, and that
line is one of the `built` lines `build_lines` wrote. -/
def SlotRead (built line k extra len : Nat) : Prop := line < built ∧ k / 8 + extra + len ≤ SLOT

/-- Such a read is inside the array. -/
theorem slotRead_in_array {built line k extra len : Nat} (h : SlotRead built line k extra len)
    (hb : built ≤ NLINE) : atOff line k + extra + len ≤ 8 * NLINE * SLOT := by
  obtain ⟨h1, h2⟩ := h
  unfold atOff
  unfold SLOT at h2 ⊢
  have : k % 8 < 8 := Nat.mod_lt _ (by decide)
  have : (k % 8) * NLINE + line + 1 ≤ 8 * NLINE := by
    have : (k % 8) * NLINE + NLINE ≤ 8 * NLINE := by
      have := Nat.mul_le_mul_right NLINE (show k % 8 + 1 ≤ 8 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega
  have : ((k % 8) * NLINE + line) * 40 + 40 ≤ 8 * NLINE * 40 := by
    have := Nat.mul_le_mul_right 40 this
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  omega

/-- 40-byte slots suffice: the largest shift is 191, so a 16-byte load starts at byte 23 at most. -/
theorem slot_ok (k : Nat) (hk : k < MAXD) : k / 8 + 16 ≤ SLOT := by
  unfold MAXD at hk; unfold SLOT; omega

/-- The map: `h` rows, `w` columns, at most `MAXD`; a tree `(r, c)`; its row-step bound `A`. -/
structure Tree where
  h : Nat
  w : Nat
  r : Nat
  c : Nat
  hh : h ≤ MAXD
  hw : w ≤ MAXD
  hr : r < h
  hc : c < w

def Tree.A (t : Tree) : Nat := min (t.h - 1 - t.r) (t.w - 1 - t.c)

/-- `pR = at(LR, r + 1, c)`, `pC = at(LC, c + 1, h - 1 - r)`, `pA = at(LA, r + c + 2, j0)` with
`j0 = (c - r + h - 1) >> 1`. The loop reads `pR + SLOT·a`, `pC + SLOT·a`, `pA + 2·SLOT·a`. LR holds `h + 4`
lines, LC `w + 4`, LA `h + w - 1 + 8` (`build_lines`). v3 reads units `a = 0 … A` (the last one past A when A is
odd). -/
theorem v3_reads (t : Tree) (a : Nat) (ha : a ≤ t.A) :
    SlotRead (t.h + 4) (t.r + 1 + a) t.c 0 16 ∧
    SlotRead (t.w + 4) (t.c + 1 + a) (t.h - 1 - t.r) 0 16 ∧
    SlotRead (t.h + t.w - 1 + 8) (t.r + t.c + 2 + 2 * a) ((t.c + (t.h - 1 - t.r)) / 2) 0 16 := by
  have := t.hh; have := t.hw; have := t.hr; have := t.hc
  unfold Tree.A at ha
  unfold SlotRead SLOT
  unfold MAXD at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- v4 reads units `a = 0 … A − 1` only. -/
theorem v4_reads (t : Tree) (a : Nat) (ha : a < t.A) :
    SlotRead (t.h + 4) (t.r + 1 + a) t.c 0 16 ∧
    SlotRead (t.w + 4) (t.c + 1 + a) (t.h - 1 - t.r) 0 16 ∧
    SlotRead (t.h + t.w - 1 + 8) (t.r + t.c + 2 + 2 * a) ((t.c + (t.h - 1 - t.r)) / 2) 0 16 :=
  v3_reads t a (Nat.le_of_lt ha)

/-- Every family fits in `NLINE = 392` lines. -/
theorem built_le (t : Tree) : t.h + 4 ≤ NLINE ∧ t.w + 4 ≤ NLINE ∧ t.h + t.w - 1 + 8 ≤ NLINE := by
  have := t.hh; have := t.hw
  unfold NLINE MAXD at *; omega

/-- `p1_bits`: 8 bytes at `8·half` past `at(LK, c, r + 1)`, `at(LR, r, c + 1)`, `at(LM, c - r + h - 1, r + 1)`.
LK holds `w + 4` lines, LM `h + w - 1 + 4`. -/
theorem p1_reads (t : Tree) (half : Nat) (hh : half ≤ 1) :
    SlotRead (t.w + 4) t.c (t.r + 1) (8 * half) 8 ∧
    SlotRead (t.h + 4) t.r (t.c + 1) (8 * half) 8 ∧
    SlotRead (t.h + t.w - 1 + 4) (t.c + (t.h - 1 - t.r)) (t.r + 1) (8 * half) 8 := by
  have := t.hh; have := t.hw; have := t.hr; have := t.hc
  unfold SlotRead SLOT
  unfold MAXD at *
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- `RW[row][col >> 6]` with `RW[MAXD][3]` (`treeat`): a cell of the map. -/
def CellOk (t : Tree) (row col : Nat) : Prop := row < t.h ∧ col < t.w ∧ col / 64 < 3

/-- `sweep_high` and the part 1 tail (`A > 128`): `treeat(r + a, c + b)`, `treeat(r + a - b, c + a + b)`,
`treeat(r - b, c + a)` for `1 ≤ a ≤ A`, `b ≤ r`, `c + a + b < w`; and `treeat(r + a, c)`, `treeat(r, c + a)`,
`treeat(r + a, c + a)` for `a ≤ A`. -/
theorem high_reads (t : Tree) (a b : Nat) (ha : a ≤ t.A) (hb : b ≤ t.r) (hab : t.c + a + b < t.w) :
    CellOk t (t.r + a) (t.c + b) ∧ CellOk t (t.r + a - b) (t.c + a + b) ∧ CellOk t (t.r - b) (t.c + a) ∧
    CellOk t (t.r + a) t.c ∧ CellOk t t.r (t.c + a) ∧ CellOk t (t.r + a) (t.c + a) := by
  have := t.hh; have := t.hw; have := t.hr; have := t.hc
  unfold Tree.A at ha
  unfold CellOk
  unfold MAXD at *
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> omega

/-- `build_lines_masks`, per tree `(r, c)`: `CR[c][j >> 6]` (`CR[MAXD + 8][3]`, `j = h - 1 - r`), `CK[c][r >> 6]`,
`AJ[r + c][jj >> 6]` (`jj = (c - r + h - 1) >> 1`), `MD[c - r + h - 1][r >> 6]` (`CK`, `AJ`, `MD`: `[NLINE][3]`);
the memsets clear `w + 4`, `w + 4`, `h + w - 1 + 8` and `h + w - 1 + 4` rows. -/
theorem mask_writes (t : Tree) :
    t.c < MAXD + 8 ∧ (t.h - 1 - t.r) / 64 < 3 ∧ t.c < NLINE ∧ t.r / 64 < 3 ∧
    t.r + t.c < NLINE ∧ (t.c + (t.h - 1 - t.r)) / 2 / 64 < 3 ∧ t.c + (t.h - 1 - t.r) < NLINE ∧
    t.w + 4 ≤ MAXD + 8 ∧ t.w + 4 ≤ NLINE ∧ t.h + t.w - 1 + 8 ≤ NLINE := by
  have := t.hh; have := t.hw; have := t.hr; have := t.hc
  unfold NLINE MAXD at *
  omega

/-- `put_line(L, i, m)` writes 24 bytes at the start of slot `i` of each of the 8 copies, for `i` below the
family's line count, which is at most `NLINE`. -/
theorem line_writes (t : Tree) (i built : Nat) (hi : i < built)
    (hb : built = t.h + 4 ∨ built = t.w + 4 ∨ built = t.h + t.w - 1 + 8 ∨ built = t.h + t.w - 1 + 4) :
    i < NLINE ∧ 24 ≤ SLOT := by
  have := built_le t
  unfold SLOT
  rcases hb with hb | hb | hb | hb <;> subst hb <;> omega

end Day03.MemSafety
