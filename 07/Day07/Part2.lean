/-
Advent of Code 2026, Day 7, part 2 on the puzzle input.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

07/check/gen_part2.py writes 07/Day07/Input2.lean: 621 weighted lines that sum to 16 X, a placement of all
939 names at scale 4, and 18 weighted lines that sum to 4 TK with an x-side of 46286 (so TK's x is 11571.5).
-/
import Day07.Input2

namespace Day07

set_option maxHeartbeats 0 in
/-- 621 weighted lines sum to 16 X, with right sides 16 * (11957, 19491). -/
theorem x_forced : forcedBy input xComb xName 16 (16 * 11957) (16 * 19491) = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- A placement at scale 4 under which every line holds. -/
theorem place_ok : placeOk input 4 inputPlace = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- 18 weighted lines sum to 4 TK, with right sides tkSum. -/
theorem tk_forced : forcedBy input tkComb tkName 4 tkSum.1 tkSum.2 = true := by decide +kernel

/-- The X is at 11957,19491: some placement makes every line true, and every such placement puts X there. -/
theorem part2 : Answer2 input (11957, 19491) :=
  ⟨⟨4, place inputPlace, by decide, placeOk_sat place_ok⟩,
   fun d P _ hs => forced_eq (p := (11957, 19491)) x_forced (by decide) d P hs⟩

/-- No placement with whole coordinates makes every line true: TK's x would be 46286 / 4. -/
theorem no_whole : ¬ ∃ P, SatAt input 1 P := by
  intro ⟨P, hs⟩
  have h := (forced_mul tk_forced hs).1
  simp only [tkSum] at h
  omega

end Day07
