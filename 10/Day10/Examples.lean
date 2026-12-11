/-
Advent of Code 2026, Day 10, part 1 on the puzzle's three example regions. AI-assisted (Claude), human
review required. Core Lean only; kernel-checked, standard axioms.

Each region's certificate passes `regionOk`, so its fewest instructions is the sum of the robots' labels:
28, 36 and 48, as the puzzle says, with product 48384.
-/
import Day10.ExampleData

namespace Day10

theorem ex1_ok : regionOk ex1 ex1Cert = true := by decide +kernel
theorem ex2_ok : regionOk ex2 ex2Cert = true := by decide +kernel
theorem ex3_ok : regionOk ex3 ex3Cert = true := by decide +kernel

theorem ex1_min : MinMoves ex1 28 := by
  have h := minMoves_of_cert ex1_ok
  rwa [show ((start ex1).map ex1Cert.L).sum = 28 by decide +kernel] at h

theorem ex2_min : MinMoves ex2 36 := by
  have h := minMoves_of_cert ex2_ok
  rwa [show ((start ex2).map ex2Cert.L).sum = 36 by decide +kernel] at h

theorem ex3_min : MinMoves ex3 48 := by
  have h := minMoves_of_cert ex3_ok
  rwa [show ((start ex3).map ex3Cert.L).sum = 48 by decide +kernel] at h

/-- The example's answer: 28 · 36 · 48. -/
theorem ex_answer : Answer exRegions 48384 :=
  ⟨[28, 36, 48], .cons ex1_min (.cons ex2_min (.cons ex3_min .nil)), by decide⟩

/-- The first region's robots start where the puzzle draws them, three of them. -/
theorem ex1_start : start ex1 = [(1, 1), (1, 7), (1, 13)] := by decide +kernel

end Day10
