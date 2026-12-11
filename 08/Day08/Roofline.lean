/-
Advent of Code 2026, Day 8: floors for the fast versions on the M2, from the Mac's instruction counters.
AI-assisted (Claude), human review required. Core Lean; kernel-checked, standard axioms.

The model is Day 3's (`Day03.Roofline.M2Cycle`): an M2 performance core starts at most 8 instructions per cycle.
The counters see every instruction of a run, so a run of n instructions takes at least n / 8 cycles.

Measured natively (08/perf/results_bench_Darwin_arm64.txt, counter cycles per call, best of 7 batches of
200,000 calls, Apple clang -O3; queue job 3384), the harness's own loop included:
  part 1 v7    185 instructions   25 cycles   floor 24   (1.04x the floor)
  part 2 v8    248 instructions   45 cycles   floor 31   (1.5x)
Part 1 issues at 7.4 instructions a cycle, at the floor. Part 2 waits on its chain of levels: one level of
the walk (a square root, a floor, three fused multiply-adds) takes 28.8 cycles when each waits for the last
(08/perf/chain.c), and part 2 has two of them before the tables take over; consecutive calls overlap, which
is why a call costs less than the chain.
-/
import Day03.Roofline

namespace Day08.Roofline

theorem issue_floor (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok) (n : Nat)
    (h : n ≤ (s.map (·.uops)).sum) : n ≤ 8 * s.length := by
  have := Day03.Roofline.bottleneck (s.map (·.uops)) 8 (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (hok c hc).2.2)
  simp only [List.length_map] at this
  omega

/-- Part 1, v7 as Apple clang builds it: 185 instructions per call, so at least 24 cycles. -/
theorem p1_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 185 ≤ (s.map (·.uops)).sum) : 24 ≤ s.length := by
  have := issue_floor s hok _ h; omega

/-- Part 2, v8: 248 instructions per call, so at least 31 cycles. -/
theorem p2_issue_floor_measured (s : List Day03.Roofline.M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (h : 248 ≤ (s.map (·.uops)).sum) : 31 ≤ s.length := by
  have := issue_floor s hok _ h; omega

end Day08.Roofline
