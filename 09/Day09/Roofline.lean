/-
Advent of Code 2026, Day 9: floors for the fast versions on the M2, from the Mac's instruction counters.
AI-assisted (Claude), human review required. Core Lean; kernel-checked, standard axioms.

The model is Day 3's (`Day03.Roofline.M2Cycle`): an M2 performance core starts at most 8 instructions per cycle.
The counters see every instruction of a run, so a run of n instructions takes at least n / 8 cycles.

Measured natively (09/perf/results_bench_Darwin_arm64.txt, counter cycles per call, best of 7 batches of
300 calls, Apple clang -O3; queue job 4059), the harness's own loop included:
  part 1 v7      616,132 instructions   117,149 cycles   floor  77,017   (1.52x the floor)
  part 2 v7    1,273,225 instructions   304,900 cycles   floor 159,154   (1.92x)
Part 1 issues 5.3 instructions a cycle: 1,386 row updates of about 400 instructions (two NEON registers a
row), each a short chain of dependent bitwise operations on its own row. Part 2 adds 19,032 joins of path
ends, each a load of both ends' partners and two stores into one 16-bit array, which wait on each other when
consecutive connections share a path.
-/
import Day03.Roofline

namespace Day09.Roofline

theorem issue_floor (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok) (n : Nat)
    (h : n ≤ (s.map (·.uops)).sum) : n ≤ 8 * s.length := by
  have := Day03.Roofline.bottleneck (s.map (·.uops)) 8 (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hok c hc).2.2)
  simp only [List.length_map] at this
  omega

/-- Part 1, v7 as Apple clang builds it: 616,132 instructions per call, so at least 77,017 cycles. -/
theorem p1_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 616132 ≤ (s.map (·.uops)).sum) : 77017 ≤ s.length := by
  have := issue_floor s hok _ h; omega

/-- Part 2, v7: 1,273,225 instructions per call, so at least 159,154 cycles. -/
theorem p2_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 1273225 ≤ (s.map (·.uops)).sum) : 159154 ≤ s.length := by
  have := issue_floor s hok _ h; omega

end Day09.Roofline
