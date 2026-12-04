/-
Advent of Code 2026, Day 2, part 1: the answer for the puzzle input, checked by the Lean kernel
(`decide +kernel`, which adds no axioms; never the compiler-trusting variant).
AI-assisted (Claude), human review required.

* `input_parse`  : `02/input.txt` (`inputStr`, from `InputData.lean`) is a valid program of 1020
                   instructions.
* `input_answer` : every run of it allowed by the statement travels 3690 (and one exists,
                   `input_trip`), so the answer is **3690**.
* `input_solve`, `input_closed` : the C program's loop and the closed form give the same number
                   (615 laps, ending on red: 6 · 615 + 0).
-/
import Day02.Spec
import Day02.Algo
import Day02.InputData

namespace Day02

/-- The puzzle input as a string. -/
def inputStr : String := String.ofList inputChars

/-- The parsed puzzle input. -/
def input : List Color := (inputChars.mapM Color.ofChar?).getD []

theorem input_parse : parse inputStr = some input := by
  unfold parse inputStr
  rw [String.toList_ofList]
  decide +kernel

theorem input_length : input.length = 1020 := by decide +kernel

theorem input_distance : answer input = 3690 := by decide +kernel

/-- The answer: from the starting red waypoint, the input program travels 3690. -/
theorem input_answer : ∀ q d, Trip 0 input q d → d = 3690 := by
  intro q d h
  rw [(trip_iff input q d).1 h |>.2, input_distance]

theorem input_trip : Trip 0 input 3690 3690 := by
  have h := trip_computed 0 input
  rwa [← answer_eq_finalPos, show distance 0 input = answer input from rfl, input_distance] at h

theorem input_solve : solve input = 3690 := by rw [solve_eq, input_distance]

theorem input_closed : wraps 0 input = 615 ∧ lastIdx 0 input = 0 := by decide +kernel

end Day02
