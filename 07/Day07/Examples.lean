/-
Advent of Code 2026, Day 7, part 1: the puzzle's example.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

    A is at 10606,13707           A = 1, B = 2, ..., H = 8 (`nameOf`)
    B is +17,-161 from A
    C is -91,+60 from D
    E is at 10379,13888
    G is +0,-0 from H             H is never placed, so neither is G
    SHOVEL is between F and C
    F is at 9960,13817
    D is between E and B

The certificate follows the puzzle's walkthrough: B, then D, then C, then the SHOVEL at 10185,13797.
-/
import Day07.Cert

namespace Day07

def exIns : Instrs :=
  [(1, .pt 10606 13707), (2, .rel 1 17 (-161)), (3, .rel 4 (-91) 60), (5, .pt 10379 13888),
   (7, .rel 8 0 0), (shovel, .mid 6 3), (6, .pt 9960 13817), (4, .mid 5 2)]

theorem ex_render : render exIns = "A is at 10606,13707\nB is +17,-161 from A\nC is -91,+60 from D\n\
E is at 10379,13888\nG is +0,+0 from H\nSHOVEL is between F and C\nF is at 9960,13817\nD is between E and B" := by
  decide +kernel

def exCert : Cert :=
  [(1, (10606, 13707)), (5, (10379, 13888)), (6, (9960, 13817)), (2, (10623, 13546)), (4, (10501, 13717)),
   (3, (10410, 13777)), (shovel, (10185, 13797))]

/-- The example's SHOVEL is at 10185,13797, and nowhere else. -/
theorem ex_answer : Answer exIns (10185, 13797) := check_answer (c := exCert) (by decide) (by decide) (by decide)

/-- G is never placed: its line needs H, which no line places. -/
theorem ex_G : ∀ p, ¬ Loc exIns 7 p := by
  intro p h
  have := closed_find (c := exCert) (by decide) h
  simp [exCert, find, shovel] at this

end Day07
