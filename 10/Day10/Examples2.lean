/-
Advent of Code 2026, Day 10, part 2 on the puzzle's examples. AI-assisted (Claude), human review required.
Core Lean only; kernel-checked, standard axioms.

The puzzle gives one broadcast sequence for each example region (21, 16 and 34 instructions). Replayed in
the model of Spec2.lean, each ends with every robot on a shelter, and the first one passes through the
states the puzzle draws (after instruction 5, for one). So these lengths are upper bounds on the minimum;
that none shorter exists is what the C program's A* search shows (not proved here).
-/
import Day10.Spec2
import Day10.ExampleData

namespace Day10

def ex1Word : List Dir := word ('R' :: 'R' :: 'R' :: 'R' :: 'D' :: 'L' :: 'L' :: 'L' :: 'L' :: 'D' :: 'D' :: 'D' ::
  'D' :: 'R' :: 'R' :: 'U' :: 'U' :: 'R' :: 'R' :: 'D' :: 'D' :: [])
def ex2Word : List Dir := word ('D' :: 'D' :: 'R' :: 'R' :: 'R' :: 'R' :: 'D' :: 'D' :: 'L' :: 'L' :: 'D' :: 'R' ::
  'D' :: 'R' :: 'R' :: 'R' :: [])
def ex3Word : List Dir := word ('R' :: 'R' :: 'R' :: 'L' :: 'D' :: 'L' :: 'L' :: 'D' :: 'D' :: 'D' :: 'D' :: 'R' ::
  'R' :: 'D' :: 'D' :: 'R' :: 'R' :: 'R' :: 'R' :: 'U' :: 'U' :: 'L' :: 'L' :: 'L' :: 'U' :: 'U' :: 'R' :: 'R' ::
  'R' :: 'R' :: 'D' :: 'D' :: 'D' :: 'D' :: [])

theorem ex1_word : ex1Word.length = 21 ∧ Goal ex1 (run ex1 ex1Word (start ex1)) := by decide +kernel
theorem ex2_word : ex2Word.length = 16 ∧ Goal ex2 (run ex2 ex2Word (start ex2)) := by decide +kernel
theorem ex3_word : ex3Word.length = 34 ∧ Goal ex3 (run ex3 ex3Word (start ex3)) := by decide +kernel

/-- After instruction 5 (down) the robots stand where the puzzle draws them: the first moved down a row,
the second went right four and down one, the third right four and is blocked by the wall below. -/
theorem ex1_after5 : run ex1 (ex1Word.take 5) (start ex1) = [(2, 1), (2, 11), (1, 17)] := by decide +kernel

