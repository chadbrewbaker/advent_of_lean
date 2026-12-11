/-
Advent of Code 2026, Day 11, part 1 on the puzzle input. AI-assisted (Claude), human review required.
Core Lean only; kernel-checked, standard axioms.

The kernel runs the 175 lines of the program on item 2026 with exact integers (no 64-bit wraparound to worry
about) and gets location 22731085.
-/
import Day11.Data

namespace Day11

/-- Part 1. -/
theorem part1 : Answer input 22731085 := by decide +kernel

theorem part1_unique {n : Int} (h : Answer input n) : n = 22731085 := answer_unique h part1

/-- The input as text (the run script compares it with 11/input.txt). -/
def render : String := Program.render input

end Day11
