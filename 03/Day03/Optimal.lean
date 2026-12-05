/-
Advent of Code 2026, Day 3: how close the v4 sweep kernel is to the least SIMD work of any program that counts the
same units the same way. AI-assisted (Claude), human review required.

**The model.** The corner sweep (`Sweep.lean`) splits part 2 into units: one per tree and row step, 68,812 on the
input (`sweep_work_input`). A unit is three 16-byte lines, and its count is the popcount of their AND. Consider any
NEON program that treats each unit's three vectors as one unit's data, CNTs that unit's AND, and adds the counts up.
In such a program:

* each unit costs at least two logic instructions. No single NEON logic instruction computes the AND of three
  registers: `neon_no_one_op_and3` in `SweepRoofline.lean`, and `needs_80` in the generated
  `PerfLean/AC/BlockNeonK3.lean`, which proves every 3-input function's minimum;
* each unit costs one CNT (the model's assumption: a CNT counts one 16-byte unit);
* combining n counts into one total takes at least n − 1 two-input instructions, whatever the order (`leaves_le`).

So at least `4 n − 1` SIMD instructions (`simd_lower`), and at four per cycle on the M2, at least n cycles
(`cycles_lower`): **68,812 cycles** on the input (`any_model_floor`).

**v4** (`03/perf/day03_fast.c`, `solve_sweep4_neon`) does exactly A units per tree:
* steps of four units (16 SIMD ops), then at most one of two (8 ops) and one of one (4 ops);
* plus two ops per tree to fold its accumulators.

On the input that is 16,652 steps of four, 750 of two and 704 of one: 4 · 68,812 + 2 · 1,439 = **278,126** SIMD
instructions (`v4_simd_input`). The floor is **69,532** cycles (`v4_floor`), 720 cycles (1.05%) above the model
floor. On the Xeon each unit needs one VPOPCNTQ on port 5. v4 issues exactly 68,812 of them, the model floor.

Not claimed here: loads. Trees in a column share row lines, so a differently structured program could load each
row slot once for several trees. Three loads per unit is v4's choice, not a lower bound.
-/
import Day03.SweepRoofline

namespace Day03.Optimal

open Day03 Day03.Roofline

/-! ### Combining counts -/

/-- How a program folds its unit counts into one total: leaves are the unit counts; `un` is a one-input step
(a widening, a reduction of one register); `bin` a two-input step (ADD, UADALP into an accumulator). -/
inductive CTree where
  | leaf : CTree
  | un : CTree → CTree
  | bin : CTree → CTree → CTree

def CTree.leaves : CTree → Nat
  | .leaf => 1
  | .un t => t.leaves
  | .bin l r => l.leaves + r.leaves

def CTree.bins : CTree → Nat
  | .leaf => 0
  | .un t => t.bins
  | .bin l r => l.bins + r.bins + 1

/-- n counts need n − 1 two-input steps. -/
theorem leaves_le : ∀ t : CTree, t.leaves ≤ t.bins + 1
  | .leaf => by simp [CTree.leaves, CTree.bins]
  | .un t => by simpa [CTree.leaves, CTree.bins] using leaves_le t
  | .bin l r => by
    have := leaves_le l
    have := leaves_le r
    simp only [CTree.leaves, CTree.bins]
    omega

/-- SIMD instructions of a program in the model: two logic instructions and one CNT per unit, and a combining tree
over the n unit counts. -/
theorem simd_lower (n ands cnts : Nat) (t : CTree) (hand : 2 * n ≤ ands) (hcnt : n ≤ cnts) (ht : t.leaves = n) :
    4 * n ≤ ands + cnts + t.bins + 1 := by
  have := leaves_le t
  omega

/-- At four SIMD instructions per cycle (the M2: `M2Cycle.ok`), at least n cycles. -/
theorem cycles_lower (s : List M2Cycle) (hok : ∀ c ∈ s, c.ok) (n ands cnts : Nat) (t : CTree)
    (hand : 2 * n ≤ ands) (hcnt : n ≤ cnts) (ht : t.leaves = n)
    (hs : ands + cnts + t.bins ≤ (s.map (·.simd)).sum) : n ≤ s.length := by
  have := simd_lower n ands cnts t hand hcnt ht
  have := (m2_bounds s hok).2
  omega

/-- On the input: 68,812 units, so at least 68,812 cycles for any program in the model. -/
theorem any_model_floor (s : List M2Cycle) (hok : ∀ c ∈ s, c.ok) (ands cnts : Nat) (t : CTree)
    (hand : 2 * 68812 ≤ ands) (hcnt : 68812 ≤ cnts) (ht : t.leaves = 68812)
    (hs : ands + cnts + t.bins ≤ (s.map (·.simd)).sum) : 68812 ≤ s.length :=
  cycles_lower s hok 68812 ands cnts t hand hcnt ht hs

/-! ### v4 on the input -/

/-- v4's steps on map `g`: trees with `A > 0`, steps of four, two and one unit. -/
def v4WorkM (h w : Nat) (ms : List Nat) : Nat × Nat × Nat × Nat :=
  ((List.range h).flatMap fun r => (List.range w).map fun c =>
    if (ms.getD r 0).testBit c then
      let A := min (h - 1 - r) (w - 1 - c)
      if 0 < A then (1, A / 4, A % 4 / 2, A % 2) else (0, 0, 0, 0)
    else (0, 0, 0, 0)).foldl (fun s t => (s.1 + t.1, s.2.1 + t.2.1, s.2.2.1 + t.2.2.1, s.2.2.2 + t.2.2.2)) (0, 0, 0, 0)

theorem v4_work_input : v4WorkM 141 141 (input.map rowMask) = (1439, 16652, 750, 704) := by
  rw [input_facts.2.2.2]
  decide +kernel

/-- The steps cover each tree's units exactly once: 4 · 16,652 + 2 · 750 + 704 = 68,812 (`sweep_work_input`). -/
theorem v4_units : 4 * 16652 + 2 * 750 + 704 = 68812 := by decide

/-- SIMD instructions of v4: 16 per step of four, 8 per step of two, 4 per single unit, 2 per tree. -/
theorem v4_simd_input : 16 * 16652 + 8 * 750 + 4 * 704 + 2 * 1439 = 4 * 68812 + 2 * 1439 ∧
    4 * 68812 + 2 * 1439 = 278126 := by decide

/-- v4's floor on the M2's SIMD pipes, 720 cycles above the model floor. -/
theorem v4_floor (s : List M2Cycle) (hok : ∀ c ∈ s, c.ok) (h : 278126 ≤ (s.map (·.simd)).sum) :
    69532 ≤ s.length := by
  have := (m2_bounds s hok).2
  omega

/-- On the Xeon, v4 issues one VPOPCNTQ per unit: 68,812, at one per cycle the floor of `x128_bounds`, which is
also the model floor (one popcount per unit). -/
theorem v4_x86_floor (s : List X128Cycle) (hok : ∀ c ∈ s, c.ok) (h : 68812 ≤ (s.map (·.pop)).sum) :
    68812 ≤ s.length := by
  have := (x128_bounds s hok).2
  omega

end Day03.Optimal
