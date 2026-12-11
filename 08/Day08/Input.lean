/-
Advent of Code 2026, Day 8: the puzzle input (08/input.txt). AI-assisted (Claude), human review required.
-/
import Day08.Spec

namespace Day08

def seed : List Char := "vpfbcgqd".toList
def start : Nat := 1400
def len : Nat := 16

/-- The input as 08/input.txt has it, to check this copy against the file. -/
def render : String :=
  s!"Seed: {String.ofList seed}\nPassword start: {start}\nPassword length: {len}\n"

end Day08
