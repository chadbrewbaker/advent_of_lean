/-
Advent of Code 2026, Day 11, part 2: the example from the puzzle text, checked by the kernel.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.
-/
import Day11.Pre
import Day11.Examples

namespace Day11

/-- Running the example program backwards from 2026 gives 19 intervals, 40 IDs in all. -/
theorem ex2_answer : Answer2 example1 40 := answer2_of_check (by decide)

/-- The 40 IDs themselves, as the text lists them. -/
theorem ex2_ids : (preRun example1 [(item, item)]).flatMap enum =
    [412, 415, 416, 421, 422, 423, 424, 429, 430, 433, 438, 441, 442, 447,
     448, 449, 450, 455, 456, 459, 460, 463, 464, 469, 470, 471, 472, 477,
     478, 481, 486, 489, 490, 495, 496, 497, 498, 503, 504, 507] := by decide

/-- And each of them does give 2026 when run forwards. -/
theorem ex2_forward : ([412, 415, 416, 421, 422, 423, 424, 429, 430, 433, 438, 441, 442, 447,
     448, 449, 450, 455, 456, 459, 460, 463, 464, 469, 470, 471, 472, 477,
     478, 481, 486, 489, 490, 495, 496, 497, 498, 503, 504, 507] : List Int).all
    (fun x => run example1 x == item) = true := by decide

end Day11
