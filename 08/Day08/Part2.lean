/-
Advent of Code 2026, Day 8, part 2 on the puzzle input. AI-assisted (Claude), human review required.
Core Lean only; kernel-checked, standard axioms.

The 16 letters from the 100000000000400th are read from the string after 14142136 steps, which has
8 + 14142136 * 14142137 / 2 = 100000005086524 letters. The kernel never builds it: for each letter it runs
`walk`, which jumps back to the letter each step copied until it lands in the seed, and checks the seed's
letter there (`checkLetters`); `answer_of_check` turns that into `Answer2`, and `answer_unique` makes it the
only answer.
-/
import Day08.Input
import Day08.Spec2

namespace Day08

theorem part2 : Answer2 seed start len "pfvdqgbcpfvdqqfb".toList :=
  answer_of_check (K := 14142136) (by decide) rfl (by decide +kernel) (by decide +kernel)

theorem part2_unique (pw : List Char) (h : Answer2 seed start len pw) : pw = "pfvdqgbcpfvdqqfb".toList :=
  answer_unique h part2

end Day08
