/-
Day 4: the puzzle's examples. AI-assisted (Claude), human review required.
-/
import Day04.Spec

namespace Day04

def ex : List (List Char) :=
  ["rgbrgbrgbr", "?rv", "o??v???y", "??bg?v??", "??b?????", "???"].map String.toList

theorem ex_costs : ex.map (fun l => cost (parseLine l)) = [3, 2, 5, 4, 1, 1] := by decide

theorem ex_answer : answer ex = 16 := by decide

/-- The instructions the puzzle names do reproduce their barcodes: `rgb`, `vr`, `ovyvo`, `bvbg`, `b`, `r`. -/
theorem ex_prints :
    Prints "rgb".toList (parseLine "rgbrgbrgbr".toList) ∧ Prints "vr".toList (parseLine "?rv".toList) ∧
    Prints "ovyvo".toList (parseLine "o??v???y".toList) ∧ Prints "bvbg".toList (parseLine "??bg?v??".toList) ∧
    Prints "b".toList (parseLine "??b?????".toList) ∧ Prints "r".toList (parseLine "???".toList) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  refine ⟨by decide, by decide, fun i c h => ?_⟩ <;>
  (rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [parseLine] at h <;>
    first | (subst h; rfl) | (simp at h) | skip)

/-- `o??v???y` needs five: every list of four or fewer instructions fails (`cost_spec`). -/
theorem ex_five (t : List Char) (h : Prints t (parseLine "o??v???y".toList)) : 5 ≤ t.length :=
  (cost_spec _ (parse_colors _ (by decide))).2 t h |> fun h' => by
    have : cost (parseLine "o??v???y".toList) = 5 := by decide
    omega

end Day04
