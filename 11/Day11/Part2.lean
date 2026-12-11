/-
Advent of Code 2026, Day 11, part 2 on the puzzle input. AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The 98 pieces (Part2a to Part2d) together count every location ID that the program sends to 2026.
-/
import Day11.Part2a
import Day11.Part2b
import Day11.Part2c
import Day11.Part2d

namespace Day11

theorem pieces_len : (pieces cuts2 (preRun (input.drop topK) [(item, item)])).length = counts2.length := by
  decide +kernel

theorem counts2_sum : counts2.sum = 143417555920076 := by decide

/-- Part 2. -/
theorem part2 : Answer2 input 143417555920076 := by
  rw [← counts2_sum]
  refine answer2_of_pieces input topK cuts2 counts2 pieces_len fun j hj => ?_
  match j, hj with
  | 0, _ => exact piece0_ok
  | 1, _ => exact piece1_ok
  | 2, _ => exact piece2_ok
  | 3, _ => exact piece3_ok
  | 4, _ => exact piece4_ok
  | 5, _ => exact piece5_ok
  | 6, _ => exact piece6_ok
  | 7, _ => exact piece7_ok
  | 8, _ => exact piece8_ok
  | 9, _ => exact piece9_ok
  | 10, _ => exact piece10_ok
  | 11, _ => exact piece11_ok
  | 12, _ => exact piece12_ok
  | 13, _ => exact piece13_ok
  | 14, _ => exact piece14_ok
  | 15, _ => exact piece15_ok
  | 16, _ => exact piece16_ok
  | 17, _ => exact piece17_ok
  | 18, _ => exact piece18_ok
  | 19, _ => exact piece19_ok
  | 20, _ => exact piece20_ok
  | 21, _ => exact piece21_ok
  | 22, _ => exact piece22_ok
  | 23, _ => exact piece23_ok
  | 24, _ => exact piece24_ok
  | 25, _ => exact piece25_ok
  | 26, _ => exact piece26_ok
  | 27, _ => exact piece27_ok
  | 28, _ => exact piece28_ok
  | 29, _ => exact piece29_ok
  | 30, _ => exact piece30_ok
  | 31, _ => exact piece31_ok
  | 32, _ => exact piece32_ok
  | 33, _ => exact piece33_ok
  | 34, _ => exact piece34_ok
  | 35, _ => exact piece35_ok
  | 36, _ => exact piece36_ok
  | 37, _ => exact piece37_ok
  | 38, _ => exact piece38_ok
  | 39, _ => exact piece39_ok
  | 40, _ => exact piece40_ok
  | 41, _ => exact piece41_ok
  | 42, _ => exact piece42_ok
  | 43, _ => exact piece43_ok
  | 44, _ => exact piece44_ok
  | 45, _ => exact piece45_ok
  | 46, _ => exact piece46_ok
  | 47, _ => exact piece47_ok
  | 48, _ => exact piece48_ok
  | 49, _ => exact piece49_ok
  | 50, _ => exact piece50_ok
  | 51, _ => exact piece51_ok
  | 52, _ => exact piece52_ok
  | 53, _ => exact piece53_ok
  | 54, _ => exact piece54_ok
  | 55, _ => exact piece55_ok
  | 56, _ => exact piece56_ok
  | 57, _ => exact piece57_ok
  | 58, _ => exact piece58_ok
  | 59, _ => exact piece59_ok
  | 60, _ => exact piece60_ok
  | 61, _ => exact piece61_ok
  | 62, _ => exact piece62_ok
  | 63, _ => exact piece63_ok
  | 64, _ => exact piece64_ok
  | 65, _ => exact piece65_ok
  | 66, _ => exact piece66_ok
  | 67, _ => exact piece67_ok
  | 68, _ => exact piece68_ok
  | 69, _ => exact piece69_ok
  | 70, _ => exact piece70_ok
  | 71, _ => exact piece71_ok
  | 72, _ => exact piece72_ok
  | 73, _ => exact piece73_ok
  | 74, _ => exact piece74_ok
  | 75, _ => exact piece75_ok
  | 76, _ => exact piece76_ok
  | 77, _ => exact piece77_ok
  | 78, _ => exact piece78_ok
  | 79, _ => exact piece79_ok
  | 80, _ => exact piece80_ok
  | 81, _ => exact piece81_ok
  | 82, _ => exact piece82_ok
  | 83, _ => exact piece83_ok
  | 84, _ => exact piece84_ok
  | 85, _ => exact piece85_ok
  | 86, _ => exact piece86_ok
  | 87, _ => exact piece87_ok
  | 88, _ => exact piece88_ok
  | 89, _ => exact piece89_ok
  | 90, _ => exact piece90_ok
  | 91, _ => exact piece91_ok
  | 92, _ => exact piece92_ok
  | 93, _ => exact piece93_ok
  | 94, _ => exact piece94_ok
  | 95, _ => exact piece95_ok
  | 96, _ => exact piece96_ok
  | 97, _ => exact piece97_ok
  | _ + 98, hj => simp [counts2] at hj; omega

theorem part2_unique {n : Nat} (h : Answer2 input n) : n = 143417555920076 := answer2_unique h part2

end Day11
