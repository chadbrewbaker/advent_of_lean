/-
Day 4: the puzzle input and its answer. AI-assisted (Claude), human review required.
-/
import Day04.Spec
import Day04.InputData

namespace Day04

theorem input_length : inputRows.length = 4022 := by decide +kernel

/-- Every character of the input is a color or `?`. -/
theorem input_chars : ∀ l ∈ inputRows, ∀ c ∈ l, c = '?' ∨ c ∈ colors := by decide +kernel

theorem input_answer : answer inputRows = 8001 := by decide +kernel

/-- Part 1: 8001 instructions in all, each line at its unique minimum. -/
theorem part1 : answer inputRows = 8001 ∧ ∀ l ∈ inputRows, MinCost (parseLine l) (cost (parseLine l)) :=
  ⟨input_answer, answer_spec inputRows input_chars⟩

end Day04
