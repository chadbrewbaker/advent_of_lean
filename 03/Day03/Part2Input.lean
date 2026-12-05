/-
Advent of Code 2026, Day 3, part 2: the answer for the puzzle input, checked by the Lean kernel
(`decide +kernel`, which adds no axioms).
AI-assisted (Claude), human review required.

The fast algorithm on the input does about 470,000 popcounts of 141-bit numbers. In one
`decide` the kernel runs out of memory (it keeps what it has evaluated), so the sum over the edge's
first component `a` is split into chunks of five values of `a` (`chunk s n`), each checked by
the kernel on its own and then added up (`chunk_split`).

* `input_answer2` : allowing rotated squares, the map contains **1596** squares.
-/
import Day03.Part2Fast
import Day03.Input

namespace Day03

/-- The squares of the input whose edge `(a, b)` has `s ≤ a < s + n`. -/
def chunk (s n : Nat) : Nat := ((List.range' s n).map (fastA 141 inputMasks)).sum

theorem chunk_split (s m n k s' : Nat) (h1 : m + n = k) (h2 : s + m = s') :
    chunk s k = chunk s m + chunk s' n := by
  subst h1 h2
  rw [chunk, chunk, chunk, ← List.range'_append_1, List.map_append, List.sum_append]

theorem inputMasks_length : inputMasks.length = 141 := by decide +kernel

theorem chunk_1 : chunk 1 5 = 162 := by decide +kernel
theorem chunk_6 : chunk 6 5 = 197 := by decide +kernel
theorem chunk_11 : chunk 11 5 = 195 := by decide +kernel
theorem chunk_16 : chunk 16 5 = 172 := by decide +kernel
theorem chunk_21 : chunk 21 5 = 135 := by decide +kernel
theorem chunk_26 : chunk 26 5 = 128 := by decide +kernel
theorem chunk_31 : chunk 31 5 = 107 := by decide +kernel
theorem chunk_36 : chunk 36 5 = 83 := by decide +kernel
theorem chunk_41 : chunk 41 5 = 74 := by decide +kernel
theorem chunk_46 : chunk 46 5 = 85 := by decide +kernel
theorem chunk_51 : chunk 51 5 = 67 := by decide +kernel
theorem chunk_56 : chunk 56 5 = 55 := by decide +kernel
theorem chunk_61 : chunk 61 5 = 44 := by decide +kernel
theorem chunk_66 : chunk 66 5 = 42 := by decide +kernel
theorem chunk_71 : chunk 71 5 = 14 := by decide +kernel
theorem chunk_76 : chunk 76 5 = 15 := by decide +kernel
theorem chunk_81 : chunk 81 5 = 10 := by decide +kernel
theorem chunk_86 : chunk 86 5 = 8 := by decide +kernel
theorem chunk_91 : chunk 91 5 = 1 := by decide +kernel
theorem chunk_96 : chunk 96 5 = 2 := by decide +kernel
theorem chunk_101 : chunk 101 5 = 0 := by decide +kernel
theorem chunk_106 : chunk 106 5 = 0 := by decide +kernel
theorem chunk_111 : chunk 111 5 = 0 := by decide +kernel
theorem chunk_116 : chunk 116 5 = 0 := by decide +kernel
theorem chunk_121 : chunk 121 5 = 0 := by decide +kernel
theorem chunk_126 : chunk 126 5 = 0 := by decide +kernel
theorem chunk_131 : chunk 131 5 = 0 := by decide +kernel
theorem chunk_136 : chunk 136 5 = 0 := by decide +kernel
theorem chunk_141 : chunk 141 1 = 0 := by decide +kernel

theorem input_fast2 : fast2 input = 1596 := by
  unfold fast2 fastM2
  rw [input_facts.2.2.1, input_facts.2.2.2, inputMasks_length]
  show chunk 1 141 = 1596
  rw [chunk_split 1 5 136 141 6 rfl rfl,
    chunk_split 6 5 131 136 11 rfl rfl,
    chunk_split 11 5 126 131 16 rfl rfl,
    chunk_split 16 5 121 126 21 rfl rfl,
    chunk_split 21 5 116 121 26 rfl rfl,
    chunk_split 26 5 111 116 31 rfl rfl,
    chunk_split 31 5 106 111 36 rfl rfl,
    chunk_split 36 5 101 106 41 rfl rfl,
    chunk_split 41 5 96 101 46 rfl rfl,
    chunk_split 46 5 91 96 51 rfl rfl,
    chunk_split 51 5 86 91 56 rfl rfl,
    chunk_split 56 5 81 86 61 rfl rfl,
    chunk_split 61 5 76 81 66 rfl rfl,
    chunk_split 66 5 71 76 71 rfl rfl,
    chunk_split 71 5 66 71 76 rfl rfl,
    chunk_split 76 5 61 66 81 rfl rfl,
    chunk_split 81 5 56 61 86 rfl rfl,
    chunk_split 86 5 51 56 91 rfl rfl,
    chunk_split 91 5 46 51 96 rfl rfl,
    chunk_split 96 5 41 46 101 rfl rfl,
    chunk_split 101 5 36 41 106 rfl rfl,
    chunk_split 106 5 31 36 111 rfl rfl,
    chunk_split 111 5 26 31 116 rfl rfl,
    chunk_split 116 5 21 26 121 rfl rfl,
    chunk_split 121 5 16 21 126 rfl rfl,
    chunk_split 126 5 11 16 131 rfl rfl,
    chunk_split 131 5 6 11 136 rfl rfl,
    chunk_split 136 5 1 6 141 rfl rfl]
  rw [chunk_1, chunk_6, chunk_11, chunk_16, chunk_21, chunk_26, chunk_31, chunk_36, chunk_41, chunk_46, chunk_51, chunk_56, chunk_61, chunk_66, chunk_71, chunk_76, chunk_81, chunk_86, chunk_91, chunk_96, chunk_101, chunk_106, chunk_111, chunk_116, chunk_121, chunk_126, chunk_131, chunk_136, chunk_141]

theorem input_answer2 : answer2 input = 1596 := by rw [← fast2_eq]; exact input_fast2

end Day03
