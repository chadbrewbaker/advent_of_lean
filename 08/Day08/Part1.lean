/-
Advent of Code 2026, Day 8, part 1 on the puzzle input. AI-assisted (Claude), human review required.
Core Lean only; kernel-checked, standard axioms.

After 53 steps the seed has 8 + 53 * 54 / 2 = 1439 letters, enough for the 16 letters from the 1400th. The
kernel computes the string and reads the password; `answer_unique` makes it the only answer.
-/
import Day08.Input

namespace Day08

theorem part1 : Answer seed start len "dqgcpfcbfqgcbvdq".toList :=
  ⟨53, by decide +kernel, by decide +kernel⟩

theorem part1_unique (pw : List Char) (h : Answer seed start len pw) : pw = "dqgcpfcbfqgcbvdq".toList :=
  answer_unique h part1

end Day08
