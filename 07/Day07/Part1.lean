/-
Advent of Code 2026, Day 7, part 1 on the puzzle input.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

07/check/gen_input.py writes 07/Day07/Input.lean: the 825 lines and a certificate of 239 places, found by
applying the lines forwards to a fixed point (as 07/day07.c does). The kernel checks the certificate.
-/
import Day07.Input

namespace Day07

theorem part1 : Answer input (17845, 13930) :=
  check_answer (c := inputCert) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Day07
