/-
Advent of Code 2026, Day 6, part 1: the puzzle's example.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The example manual unfolds into
    4--9--2
    |  |  |
    1--6--5
    |  |  |
    3--8--7
and its middle light is 6.
-/
import Day06.Cert

namespace Day06

def exManual : Manual := [(7, [8]), (6, [9, 8]), (1, [4, 6]), (5, [7, 6, 2]), (9, [2, 4]), (3, [1]), (8, [3])]

theorem ex_render : render exManual = "7-8\n6-9,8\n1-4,6\n5-7,6,2\n9-2,4\n3-1\n8-3" := by decide

theorem ex_check : check exCert exManual = true := by decide +kernel

theorem ex_mid : exCert.mid = 6 := rfl

/-- The example's middle light is 6, and no other light is in the middle of any grid. -/
theorem ex_answer : Middle exManual 6 ∧ ∀ y, Middle exManual y → y = 6 := check_middle ex_check

end Day06
