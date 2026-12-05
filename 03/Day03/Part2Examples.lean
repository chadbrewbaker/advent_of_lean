/-
Advent of Code 2026, Day 3, part 2: the puzzle's examples, checked by the kernel.
AI-assisted (Claude), human review required.

Four maps with one (rotated) square, two with six, the part 1 example map that now has 5, and the
full 7 × 7 map with 196. `example_part1_vs_part2` shows the same map counted both ways.
-/
import Day03.Part2
import Day03.Examples

namespace Day03

theorem ex2_one_a : answer2 (ex ["#...#", ".....", ".....", ".....", "#...#"]) = 1 := by decide +kernel
theorem ex2_one_b : answer2 (ex [".#...", "....#", ".....", "#....", "...#."]) = 1 := by decide +kernel
theorem ex2_one_c : answer2 (ex ["..#..", ".....", "#...#", ".....", "..#.."]) = 1 := by decide +kernel
theorem ex2_one_d : answer2 (ex ["....#..", ".......", "#......", ".......", "......#", ".......",
    "..#...."]) = 1 := by decide +kernel

theorem ex2_six_a : answer2 (ex ["#..#..#", ".......", ".......", "#..#..#", ".......", ".......",
    "#..#..#"]) = 6 := by decide +kernel
theorem ex2_six_b : answer2 (ex ["..#....", "....#..", ".#....#", "...#...", "#....#.", "..#....",
    "....#.."]) = 6 := by decide +kernel

theorem ex2_five : answer2 (ex ["#.###", ".##.#", "##.##", ".#.#.", ".##.#"]) = 5 := by decide +kernel

theorem ex2_196 : answer2 (ex ["#######", "#######", "#######", "#######", "#######", "#######",
    "#######"]) = 196 := by decide +kernel

/-- The map with one grid-aligned square in part 1 has five squares once rotations count. -/
theorem example_part1_vs_part2 :
    answer (ex ["#.###", ".##.#", "##.##", ".#.#.", ".##.#"]) = 1 ∧
    answer2 (ex ["#.###", ".##.#", "##.##", ".#.#.", ".##.#"]) = 5 := by decide +kernel

end Day03
