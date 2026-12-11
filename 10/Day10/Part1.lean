/-
Advent of Code 2026, Day 10, part 1 on the puzzle input. AI-assisted (Claude), human review required.
Core Lean only; kernel-checked, standard axioms.

The kernel checks each region's certificate (Data.lean, from check/gen_cert.py) and adds up the robots'
labels: 48, 104, 84, 124 and 712 instructions. The answer is their product.
-/
import Day10.Data

namespace Day10

theorem input1_ok : regionOk input1 input1Cert = true := by decide +kernel
theorem input2_ok : regionOk input2 input2Cert = true := by decide +kernel
theorem input3_ok : regionOk input3 input3Cert = true := by decide +kernel
theorem input4_ok : regionOk input4 input4Cert = true := by decide +kernel
theorem input5_ok : regionOk input5 input5Cert = true := by decide +kernel

theorem input1_min : MinMoves input1 48 := by
  have h := minMoves_of_cert input1_ok
  rwa [show ((start input1).map input1Cert.L).sum = 48 by decide +kernel] at h

theorem input2_min : MinMoves input2 104 := by
  have h := minMoves_of_cert input2_ok
  rwa [show ((start input2).map input2Cert.L).sum = 104 by decide +kernel] at h

theorem input3_min : MinMoves input3 84 := by
  have h := minMoves_of_cert input3_ok
  rwa [show ((start input3).map input3Cert.L).sum = 84 by decide +kernel] at h

theorem input4_min : MinMoves input4 124 := by
  have h := minMoves_of_cert input4_ok
  rwa [show ((start input4).map input4Cert.L).sum = 124 by decide +kernel] at h

theorem input5_min : MinMoves input5 712 := by
  have h := minMoves_of_cert input5_ok
  rwa [show ((start input5).map input5Cert.L).sum = 712 by decide +kernel] at h

/-- Part 1: 48 · 104 · 84 · 124 · 712. -/
theorem part1 : Answer inputRegions 37021630464 :=
  ⟨[48, 104, 84, 124, 712],
    .cons input1_min (.cons input2_min (.cons input3_min (.cons input4_min (.cons input5_min .nil)))),
    by decide⟩

/-- The input as text (the run script compares it with 10/input.txt). -/
def render : String :=
  String.intercalate "\n\n" (inputRegions.map fun g => String.intercalate "\n" (g.map String.ofList))

theorem part1_unique {n : Nat} (h : Answer inputRegions n) : n = 37021630464 := answer_unique h part1

end Day10
