/-
Advent of Code 2026, Day 11, part 2: pieces 0 to 24 of the input's check (see Pieces.lean).
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.
Each theorem is one kernel run; they are checked one after another to bound the memory.
-/
import Day11.Pieces

set_option Elab.async false

namespace Day11

theorem piece0_ok : PieceOk 0 := by unfold PieceOk; decide +kernel
theorem piece1_ok : PieceOk 1 := by unfold PieceOk; decide +kernel
theorem piece2_ok : PieceOk 2 := by unfold PieceOk; decide +kernel
theorem piece3_ok : PieceOk 3 := by unfold PieceOk; decide +kernel
theorem piece4_ok : PieceOk 4 := by unfold PieceOk; decide +kernel
theorem piece5_ok : PieceOk 5 := by unfold PieceOk; decide +kernel
theorem piece6_ok : PieceOk 6 := by unfold PieceOk; decide +kernel
theorem piece7_ok : PieceOk 7 := by unfold PieceOk; decide +kernel
theorem piece8_ok : PieceOk 8 := by unfold PieceOk; decide +kernel
theorem piece9_ok : PieceOk 9 := by unfold PieceOk; decide +kernel
theorem piece10_ok : PieceOk 10 := by unfold PieceOk; decide +kernel
theorem piece11_ok : PieceOk 11 := by unfold PieceOk; decide +kernel
theorem piece12_ok : PieceOk 12 := by unfold PieceOk; decide +kernel
theorem piece13_ok : PieceOk 13 := by unfold PieceOk; decide +kernel
theorem piece14_ok : PieceOk 14 := by unfold PieceOk; decide +kernel
theorem piece15_ok : PieceOk 15 := by unfold PieceOk; decide +kernel
theorem piece16_ok : PieceOk 16 := by unfold PieceOk; decide +kernel
theorem piece17_ok : PieceOk 17 := by unfold PieceOk; decide +kernel
theorem piece18_ok : PieceOk 18 := by unfold PieceOk; decide +kernel
theorem piece19_ok : PieceOk 19 := by unfold PieceOk; decide +kernel
theorem piece20_ok : PieceOk 20 := by unfold PieceOk; decide +kernel
theorem piece21_ok : PieceOk 21 := by unfold PieceOk; decide +kernel
theorem piece22_ok : PieceOk 22 := by unfold PieceOk; decide +kernel
theorem piece23_ok : PieceOk 23 := by unfold PieceOk; decide +kernel
theorem piece24_ok : PieceOk 24 := by unfold PieceOk; decide +kernel

end Day11
