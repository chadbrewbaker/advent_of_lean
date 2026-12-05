/-
Day 1 on x86: floors for the counting phase on the Sapphire Rapids core of the Linux container
(`01/perf/day01_x86.S`). AI-assisted (Claude), human review required. Kernel-checked, standard axioms only.

Machine model, Golden Cove's published widths: per cycle at most 3 loads, 2 stores and 6 uops.

* `x86_bounds`: over any schedule, each total is at most its capacity times the cycles (`Roofline.bottleneck`).
* `hist_floor_x86`: a histogram over n records does n read-modify-writes, so n stores: at least n / 2 cycles.
* `hist_floor_x86_input`: n = 1970 gives at least 985 cycles, for any histogram-counting implementation.
* `asm_floor_input`: `day01_avx512` also stores 16 zeroing vectors and 124 address vectors (123 full 64-byte
  blocks and a tail of 2 records): 2,110 stores, at least 1,055 cycles.

Measured, not proved (`01/perf/results_x86.txt`):
* The kernel takes 2,180–2,340 cycles for the whole solve.
* The 1,970 counter stores alone, to the input's own addresses, take 1,840–1,940 cycles (0.93–0.98 cycles per
  store). Stores to scattered bytes retire at about 1.1 per cycle on this core, not 2. Stores to one cache line
  can pair.
* So the kernel is about 1.2x its own counter stores, and 2.1x the floor at the published store width.
-/
import Day01.Roofline

namespace Day01.MachineX86

structure Cycle where
  loads : Nat
  stores : Nat
  uops : Nat

def Cycle.ok (c : Cycle) : Prop := c.loads ≤ 3 ∧ c.stores ≤ 2 ∧ c.uops ≤ 6

def tot (f : Cycle → Nat) (s : List Cycle) : Nat := (s.map f).sum

theorem bound_of (f : Cycle → Nat) (k : Nat) (s : List Cycle) (h : ∀ c ∈ s, f c ≤ k) :
    tot f s ≤ k * s.length := by
  have := bottleneck (s.map f) k (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact h c hc)
  simpa [tot] using this

theorem x86_bounds (s : List Cycle) (h : ∀ c ∈ s, c.ok) :
    tot Cycle.loads s ≤ 3 * s.length ∧ tot Cycle.stores s ≤ 2 * s.length ∧ tot Cycle.uops s ≤ 6 * s.length :=
  ⟨bound_of _ 3 s (fun c hc => (h c hc).1), bound_of _ 2 s (fun c hc => (h c hc).2.1),
    bound_of _ 6 s (fun c hc => (h c hc).2.2)⟩

/-- n read-modify-writes: n stores, at two per cycle. -/
theorem hist_floor_x86 (s : List Cycle) (h : ∀ c ∈ s, c.ok) (n : Nat) (hS : n ≤ tot Cycle.stores s) :
    (n + 1) / 2 ≤ s.length := by
  have := (x86_bounds s h).2.1; omega

theorem hist_floor_x86_input (s : List Cycle) (h : ∀ c ∈ s, c.ok) (hS : 1970 ≤ tot Cycle.stores s) :
    985 ≤ s.length := by
  have := hist_floor_x86 s h 1970 hS; omega

/-- The assembly kernel's stores on the input: 1,970 counter updates, 16 zeroing stores and 124 stores of
16 addresses each (7,880 bytes: 123 full blocks and a tail of 2 records). -/
theorem asm_stores_input : 1970 + 16 + (7880 / 64 + 1) = 2110 := by decide

theorem asm_floor_input (s : List Cycle) (h : ∀ c ∈ s, c.ok) (hS : 2110 ≤ tot Cycle.stores s) :
    1055 ≤ s.length := by
  have := hist_floor_x86 s h 2110 hS; omega

end Day01.MachineX86
