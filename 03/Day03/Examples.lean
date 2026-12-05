/-
Advent of Code 2026, Day 3, part 1: the puzzle's examples, checked by the kernel.
AI-assisted (Claude), human review required.

Each small map of the puzzle text with the number of squares the text gives it: three maps with
one square, four with two, the 5 × 5 lattice of trees on even positions with 5 (four of side 2,
one of side 4), and the full 5 × 5 map with 30.
-/
import Day03.Spec
import Day03.Input

namespace Day03

/-- A small map from strings (the kernel decodes short strings fine). -/
def ex (rows : List String) : Grid := (parse (rows.map String.toList)).getD []

theorem ex_one_a : answer (ex ["#...#", ".....", ".....", ".....", "#...#"]) = 1 := by decide +kernel
theorem ex_one_b : answer (ex [".#..#", ".....", ".....", ".#..#", "....."]) = 1 := by decide +kernel
theorem ex_one_c : answer (ex [".....", ".....", ".##..", ".##..", "....."]) = 1 := by decide +kernel
theorem ex_one_d : answer (ex ["#.###", ".##.#", "##.##", ".#.#.", ".##.#"]) = 1 := by decide +kernel

theorem ex_two_a : answer (ex ["#..#", ".##.", ".##.", "#..#"]) = 2 := by decide +kernel
theorem ex_two_b : answer (ex ["#...#", ".....", "..#.#", ".....", "#.#.#"]) = 2 := by decide +kernel
theorem ex_two_c : answer (ex ["#...#..", ".......", "..#...#", ".......", "#...#..", ".......", "..#...#"]) = 2 := by
  decide +kernel
theorem ex_two_d : answer (ex [".##..", ".##.#", ".....", "#.##.", "..##."]) = 2 := by decide +kernel

theorem ex_five : answer (ex ["#.#.#", ".....", "#.#.#", ".....", "#.#.#"]) = 5 := by decide +kernel
theorem ex_thirty : answer (ex ["#####", "#####", "#####", "#####", "#####"]) = 30 := by decide +kernel

end Day03
