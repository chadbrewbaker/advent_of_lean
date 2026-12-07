/-
Advent of Code 2026, Day 6: floors for our fast version (v3) on the M2, from the Mac's instruction counters.
AI-assisted (Claude), human review required. Core Lean; kernel-checked, standard axioms.

The model is Day 3's (`Day03.Roofline.M2Cycle`): an M2 performance core starts at most 8 instructions per cycle.
The counters see every instruction of a run (parsing, the walks, everything), so a run of n instructions
takes at least n / 8 cycles. The floors of the parse loops alone, per resource, are the floorgen certificates
in `Day06/Floors/`.
-/
import Day03.Roofline

namespace Day06.Roofline

theorem issue_floor (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok) (n : Nat)
    (h : n ≤ (s.map (·.uops)).sum) : n ≤ 8 * s.length := by
  have := Day03.Roofline.bottleneck (s.map (·.uops)) 8 (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hok c hc).2.2)
  simp only [List.length_map] at this
  omega

/-- Part 1, v3 as Apple clang builds it: 201,090 instructions (the least of three runs), so at least 25,137
cycles. -/
theorem p1_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 201090 ≤ (s.map (·.uops)).sum) : 25137 ≤ s.length := by
  have := issue_floor s hok _ h; omega

/-- Part 2, v3 as Apple clang builds it: 216,579 instructions, so at least 27,073 cycles. -/
theorem p2_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 216579 ≤ (s.map (·.uops)).sum) : 27073 ≤ s.length := by
  have := issue_floor s hok _ h; omega

end Day06.Roofline
