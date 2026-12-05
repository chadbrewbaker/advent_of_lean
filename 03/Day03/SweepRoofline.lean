/-
Advent of Code 2026, Day 3: floors for the corner sweep (v3), and why its block is as short as it
can be. AI-assisted (Claude), human review required.

**Work.** The C code's v3 visits each tree `p₀ = (r, c)` once and runs its row steps
`a = 1 … A`, `A = min (H − 1 − r) (W − 1 − c)` (larger `a` put a corner off the map), two steps per
loop iteration:

* `sweep_work_input` : on the input, 1,439 trees with `A > 0`, 68,812 units `(p₀, a)` and 34,758
  loop iterations, against 467,180 popcounts for v1.

**Floors** (same machine models as `Roofline.lean`; for 128-bit operations on the Xeon, three loads
and one VPOPCNTQ per cycle, measured in `03/perf/probes/x86pop.c`):

* `neon_v3_floor` : each iteration issues 6 loads and 8 SIMD operations (4 AND, 2 CNT, ADD,
  UADALP): at least **69,516 cycles** on the M2, on the loads and on the SIMD pipes alike.
* `x86_v3_floor`  : each iteration issues 6 loads and 2 VPOPCNTQ (with 2 VPTERNLOGQ and 2 VPADDQ):
  at least **69,516 cycles** on the Xeon, on the loads and on port 5 alike.

**The block.** Per unit the work is `acc += popcount (x &&& y &&& z)`. A count needs one CNT or
VPOPCNTQ, which do not accumulate, so one more operation adds it in. The AND of three registers:

* `neon_no_one_op_and3` : no single NEON logic instruction (AND, ORR, EOR, BIC, ORN, BSL, BIT, BIF,
  EOR3, BCAX, in any operand order, with x, y, z or an all-zeros/all-ones register) computes it,
  bit for bit: so the NEON block needs 2 + 1 + 1 = 4 SIMD operations, which is what v3 issues;
* `ternlog_and3` : VPTERNLOGQ with immediate 0x80 computes it in one: so 3 on the Xeon.
-/
import Day03.Sweep
import Day03.Roofline
import Day03.Input

namespace Day03.Roofline

open Day03

/-! ### Work of v3 on the input -/

/-- What the C code's v3 does on map `g`: trees with `A > 0`, units, and two-unit iterations. -/
def sweepWork (g : Grid) : Nat × Nat × Nat :=
  ((List.range (height g)).flatMap fun r => (List.range (width g)).map fun c =>
    if tree g r c then
      let A := min (height g - 1 - r) (width g - 1 - c)
      if 0 < A then (1, A, (A + 1) / 2) else (0, 0, 0)
    else (0, 0, 0)).foldl (fun s t => (s.1 + t.1, s.2.1 + t.2.1, s.2.2 + t.2.2)) (0, 0, 0)

/-- The same on row numbers `ms` (bit `c` of `ms[r]` is the tree at `(r, c)`). -/
def sweepWorkM (h w : Nat) (ms : List Nat) : Nat × Nat × Nat :=
  ((List.range h).flatMap fun r => (List.range w).map fun c =>
    if (ms.getD r 0).testBit c then
      let A := min (h - 1 - r) (w - 1 - c)
      if 0 < A then (1, A, (A + 1) / 2) else (0, 0, 0)
    else (0, 0, 0)).foldl (fun s t => (s.1 + t.1, s.2.1 + t.2.1, s.2.2 + t.2.2)) (0, 0, 0)

theorem sweepWork_eq (g : Grid) : sweepWork g = sweepWorkM (height g) (width g) (g.map rowMask) := by
  unfold sweepWork sweepWorkM
  congr 2
  funext r
  congr 1
  funext c
  rw [getD_map_rowMask, ← tree_eq_testBit]

theorem sweep_work_input : sweepWork input = (1439, 68812, 34758) := by
  rw [sweepWork_eq, input_facts.2.2.2, input_facts.2.2.1, show height input = 141 from input_facts.1]
  decide +kernel

/-! ### Floors of the v3 kernels -/

/-- The NEON v3 kernel: 34,758 iterations of 6 loads and 8 SIMD operations. -/
theorem neon_v3_floor (s : List M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (hl : 6 * 34758 ≤ (s.map (·.loads)).sum) : 69516 ≤ s.length := by
  have := m2_bounds s hok
  omega

theorem neon_v3_floor_simd (s : List M2Cycle) (hok : ∀ c ∈ s, c.ok)
    (hv : 8 * 34758 ≤ (s.map (·.simd)).sum) : 69516 ≤ s.length := by
  have := m2_bounds s hok
  omega

/-- The Xeon core with 128-bit operations, per cycle: at most three loads and one VPOPCNTQ (port 5
only; `x86pop.c`: 3.0 VPTERNLOGQ and 3.1 VPADDQ per cycle, 1.0 VPOPCNTQ). -/
structure X128Cycle where
  loads : Nat
  pop : Nat

def X128Cycle.ok (c : X128Cycle) : Prop := c.loads ≤ 3 ∧ c.pop ≤ 1

theorem x128_bounds (s : List X128Cycle) (h : ∀ c ∈ s, c.ok) :
    (s.map (·.loads)).sum ≤ 3 * s.length ∧ (s.map (·.pop)).sum ≤ 1 * s.length := by
  constructor
  · have := bottleneck (s.map (·.loads)) 3 (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (h c hc).1)
    simpa using this
  · have := bottleneck (s.map (·.pop)) 1 (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx; exact (h c hc).2)
    simpa using this

/-- The x86 v3 kernel: 34,758 iterations of 6 loads and 2 VPOPCNTQ. -/
theorem x86_v3_floor (s : List X128Cycle) (hok : ∀ c ∈ s, c.ok)
    (hp : 2 * 34758 ≤ (s.map (·.pop)).sum) : 69516 ≤ s.length := by
  have := x128_bounds s hok
  omega

theorem x86_v3_floor_loads (s : List X128Cycle) (hok : ∀ c ∈ s, c.ok)
    (hl : 6 * 34758 ≤ (s.map (·.loads)).sum) : 69516 ≤ s.length := by
  have := x128_bounds s hok
  omega

/-! ### The AND of three registers -/

/-- NEON's logic instructions, as bit functions of their (up to three) source registers. -/
def neonLogic : List (Bool → Bool → Bool → Bool) :=
  [fun a b _ => a && b, fun a b _ => a || b, fun a b _ => xor a b, fun a b _ => a && !b,
   fun a b _ => a || !b,
   fun m a b => if m then a else b,              -- BSL: the destination is the mask
   fun a b m => if m then b else a,              -- BIT: insert b where m
   fun a b m => if m then a else b,              -- BIF: insert b where not m
   fun a b c => xor (xor a b) c,                 -- EOR3
   fun a b c => xor a (b && !c)]                 -- BCAX

/-- The values an operand can take: one of x, y, z, or a constant all-zeros or all-ones register. -/
def operand (x y z : Bool) : Fin 5 → Bool
  | 0 => x | 1 => y | 2 => z | 3 => false | 4 => true

/-- No NEON logic instruction, with any choice of operands, is the AND of x, y and z. -/
theorem neon_no_one_op_and3 :
    ∀ f ∈ neonLogic, ∀ i j k : Fin 5,
      ∃ x y z : Bool, f (operand x y z i) (operand x y z j) (operand x y z k) ≠ (x && y && z) := by
  decide

/-- VPTERNLOGQ with immediate 0x80: bit `4a + 2b + c` of the immediate gives the result for
inputs `a, b, c`; only bit 7 is set, so the result is `a ∧ b ∧ c`. -/
def ternlog (imm : Nat) (a b c : Bool) : Bool :=
  imm.testBit (4 * a.toNat + 2 * b.toNat + c.toNat)

theorem ternlog_and3 : ∀ a b c : Bool, ternlog 0x80 a b c = (a && b && c) := by decide

end Day03.Roofline
