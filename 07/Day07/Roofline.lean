/-
Advent of Code 2026, Day 7: floors for the fast versions (v3) on the M2, from the Mac's instruction counters.
AI-assisted (Claude), human review required. Core Lean; kernel-checked, standard axioms.

The model is Day 3's (`Day03.Roofline.M2Cycle`): an M2 performance core starts at most 8 instructions per cycle.
The counters see every instruction of a run, so a run of n instructions takes at least n / 8 cycles. The
floors of the four line passes alone, per resource, are the floorgen certificates in `Day07/Floors/`
(M2: at least 8,274 cycles; Xeon: at least 11,628).

Measured natively (07/perf/results_bench_Darwin_arm64.txt, counter cycles, best of three, Apple clang -O3):
  part 1 v3    151,089 instructions   30,229 cycles   floor 18,887   (1.6x the floor)
  part 2 v3    505,980 instructions   96,254 cycles   floor 63,248   (1.5x)
  line passes   66,892 instructions   12,458 cycles   floor  8,362   (1.5x; floorgen per resource: 8,274)
  part 2 forms 386,612 instructions   72,590 cycles   floor 48,327   (1.5x)
-/
import Day03.Roofline

namespace Day07.Roofline

theorem issue_floor (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok) (n : Nat)
    (h : n ≤ (s.map (·.uops)).sum) : n ≤ 8 * s.length := by
  have := Day03.Roofline.bottleneck (s.map (·.uops)) 8 (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hok c hc).2.2)
  simp only [List.length_map] at this
  omega

/-- Part 1, v3 as Apple clang builds it (the line passes in assembly): 151,089 instructions (the least of
three runs), so at least 18,887 cycles. -/
theorem p1_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 151089 ≤ (s.map (·.uops)).sum) : 18887 ≤ s.length := by
  have := issue_floor s hok _ h; omega

/-- Part 2, v3: 505,980 instructions, so at least 63,248 cycles. -/
theorem p2_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 505980 ≤ (s.map (·.uops)).sum) : 63248 ≤ s.length := by
  have := issue_floor s hok _ h; omega

/-- The line passes alone (07/asm/day07_aarch64.S): 66,892 instructions, so at least 8,362 cycles. -/
theorem lines_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 66892 ≤ (s.map (·.uops)).sum) : 8362 ≤ s.length := by
  have := issue_floor s hok _ h; omega

/-- Part 2's forms alone (groups, propagation, elimination): 386,612 instructions, so at least 48,327
cycles. -/
theorem forms_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 386612 ≤ (s.map (·.uops)).sum) : 48327 ≤ s.length := by
  have := issue_floor s hok _ h; omega

end Day07.Roofline
