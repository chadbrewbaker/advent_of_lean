/-
Advent of Code 2026, Day 2, part 2: the answer for the puzzle input, checked by the Lean kernel
(`decide +kernel`, which adds no axioms; never the compiler-trusting variant).
AI-assisted (Claude), human review required.

* `input_maxKey`   : the program contains orange, five colors back from red (and no yellow).
* `input_answer2`  : the rearrangement by the trick is unique, and every trip of it travels
                     6 · 1020 - 5 = **6115** (`answer2_closed`).
* `input_fused`    : the one-pass algorithm of `Fast.lean` (proved equal to both answers), run by
                     the kernel on the input, gives (3690, 6115) directly.
(Evaluating `rearrange input` itself in the kernel is too slow -- about two minutes, then a
recursion-depth error; the C program computes the rearrangement directly and agrees.)
-/
import Day02.Input
import Day02.Part2
import Day02.Part2Closed
import Day02.Fast
import Day02.Fast3

namespace Day02

theorem input_maxKey : maxKey input = 5 := by decide +kernel

theorem input_answer2_val : answer2 input = 6115 := by
  rw [answer2_closed, input_maxKey, input_length]

/-- The answer: the program rearranged by the trick (there is exactly one, `greedy_iff`) makes
the robot travel 6115. -/
theorem input_answer2 : ∀ q e d, Greedy 0 input q → Trip 0 q e d → d = 6115 := by
  intro q e d hg ht
  rw [((part2_iff input q e d).1 ⟨hg, ht⟩).2.2, input_answer2_val]

/-- Both answers from the one-pass algorithm, computed by the kernel. -/
theorem input_fused : fused input = (3690, 6115) := by decide +kernel

/-- So both answers again, without the closed forms' input facts. -/
theorem input_both : answer input = 3690 ∧ answer2 input = 6115 := by
  have h := (fused_eq input).symm.trans input_fused
  exact Prod.mk.inj h

/-- The superoptimized kernel's lane count on the input (`Fast3.hLaps_eq`): 615 laps counted from
yellow, ending on red, so part 1 = 6 · 615 + 5 − 5 = 3690. -/
theorem input_v3 : hLapsFrom 114 (input.map Color.byte) = 615 ∧
    (input.foldl StY.step StY.start).prev = 5 := by decide +kernel

end Day02
