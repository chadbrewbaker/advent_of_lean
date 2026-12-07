/-
Advent of Code 2026, Day 4, part 2: the puzzle's example and the input, kernel-checked.
AI-assisted (Claude), human review required.
-/
import Day04.Part2Spec
import Day04.Input
import Day04.Part2Cert

namespace Day04

/-! ### The example: 14 lines join into one barcode of cost 16 -/

def ex2 : List (List Char) :=
  ["rro??", "?g", "?g???", "??r?????", "??g?", "??", "yy?v?o", "???v", "b?g??", "?y??v?or", "????r?o", "??",
   "?????", "?r??v?r"].map String.toList

theorem ex2_joined : ex2.flatten = "rro???g?g?????r???????g???yy?v?o???vb?g???y??v?or????r?o????????r??v?r".toList := by
  decide

/-- By the part-1 search. -/
theorem ex2_cost : cost (joined ex2) = 16 := by decide

/-- The instruction list the puzzle names reproduces it. -/
theorem ex2_prints : Prints "rrovbrgogryybvro".toList (joined ex2) :=
  chk_prints (by decide) (by decide) (by decide)

theorem ex2_min : MinCost (joined ex2) 16 :=
  ex2_cost ▸ cost_spec _ (parse_colors _ (by decide))

/-! ### The input -/

theorem input2_cert : certOK inputRows.flatten cert2T cert2W = true := by decide +kernel

theorem cert2T_length : cert2T.length = 1597 := by decide +kernel

theorem input2_flat_chars : ∀ c ∈ inputRows.flatten, c = '?' ∨ c ∈ colors := by
  intro c hc
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.1 hc
  exact input_chars l hl c hcl

/-- Part 2: the whole document, as one barcode, needs 1597 instructions, and no fewer. -/
theorem part2 : MinCost (joined inputRows) 1597 ∧ cost (joined inputRows) = 1597 :=
  ⟨cert2T_length ▸ minCost_of_cert input2_cert,
   cert2T_length ▸ cost_of_cert input2_flat_chars input2_cert⟩

end Day04
