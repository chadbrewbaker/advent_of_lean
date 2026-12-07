/-
Advent of Code 2026, Day 6, part 1: the input's middle light.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.
-/
import Day06.Examples

namespace Day06

theorem input_check : check inputCert input = true := by decide +kernel

theorem input_mid : inputCert.mid = 943 := rfl

/-- Part 1: light 943 is in the middle of the grid, and no other light is in the middle of any grid. -/
theorem part1 : Middle input 943 ∧ ∀ y, Middle input y → y = 943 := check_middle input_check

end Day06
