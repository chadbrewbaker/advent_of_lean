/-
Advent of Code 2026, Day 8: the puzzle's example. AI-assisted (Claude), human review required.
-/
import Day08.Spec2

namespace Day08

/-- The example's string after step 11, as the puzzle prints it. -/
theorem ex_extend :
    extend "abcde".toList 11 = "abcdeacbedccaedebcaecdebcaaccdebcdeaccdebbedeaccdeacbedeaccdceacbedeacc".toList := by
  decide +kernel

theorem ex_answer : Answer "abcde".toList 60 8 "dceacbed".toList :=
  ⟨11, by decide +kernel, by decide +kernel⟩

/-- Part 2 of the example: the 8 letters from the 100000000000060th, read from the string after
14142136 steps. -/
theorem ex_answer2 : Answer2 "abcde".toList 60 8 "edebcaac".toList :=
  answer_of_check (K := 14142136) (by decide) rfl (by decide +kernel) (by decide +kernel)

end Day08
