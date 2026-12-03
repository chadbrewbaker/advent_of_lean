/-
Day 1, run 5: a multi-resource roofline for the counting phase on the M2's performance core.
AI-assisted (Claude), human review required. Kernel-checked, standard axioms only.

Machine model (Apple Firestorm-class core, from Dougall Johnson's measurements,
https://dougallj.github.io/applecpu/firestorm.html): per cycle at most 8 uops, 3 loads, 2 stores
and 4 loads + stores (four load/store units, one of them store-only, two load-only).

* `cycle_bounds`     : over any schedule, loads ≤ 3·cycles, stores ≤ 2·cycles,
                       loads + stores ≤ 4·cycles, uops ≤ 8·cycles (`Roofline.bottleneck` per pipe).
* `hist_floor`       : a histogram pass over n records does n read-modify-writes (one load and one
                       store each, `Updates.histU_updates`) and reads the input with at least n/5
                       16-byte loads (`Roofline.cover_bound`), so 2n + n/5 ≤ 4·cycles.
* `hist_floor_input` : n = 1970: at least 1084 cycles, for any histogram-counting implementation.
* `loop_floor_input` : the v26/v29 counting loop retires at least 83 uops per 16 IDs over 122 full
                       iterations: at least 1266 cycles for that implementation.
The counting phase measures about 1450-1480 cycles (450 ns at about 3.3 GHz in the VM): within
1.17x of its own uop floor and 1.37x of the floor for every histogram implementation.
-/
import Day01.Roofline

namespace Day01.Machine

structure Cycle where
  loads : Nat
  stores : Nat
  uops : Nat

def Cycle.ok (c : Cycle) : Prop := c.loads ≤ 3 ∧ c.stores ≤ 2 ∧ c.loads + c.stores ≤ 4 ∧ c.uops ≤ 8

def tot (f : Cycle → Nat) (s : List Cycle) : Nat := (s.map f).sum

theorem tot_add (s : List Cycle) :
    tot (fun c => c.loads + c.stores) s = tot Cycle.loads s + tot Cycle.stores s := by
  induction s with
  | nil => rfl
  | cons c cs ih => simp only [tot, List.map_cons, List.sum_cons] at *; rw [ih]; omega

theorem bound_of (f : Cycle → Nat) (k : Nat) (s : List Cycle) (h : ∀ c ∈ s, f c ≤ k) :
    tot f s ≤ k * s.length := by
  have := bottleneck (s.map f) k (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact h c hc)
  simpa [tot] using this

theorem cycle_bounds (s : List Cycle) (h : ∀ c ∈ s, c.ok) :
    tot Cycle.loads s ≤ 3 * s.length ∧ tot Cycle.stores s ≤ 2 * s.length ∧
    tot Cycle.loads s + tot Cycle.stores s ≤ 4 * s.length ∧ tot Cycle.uops s ≤ 8 * s.length := by
  refine ⟨bound_of _ 3 s (fun c hc => (h c hc).1), bound_of _ 2 s (fun c hc => (h c hc).2.1),
    ?_, bound_of _ 8 s (fun c hc => (h c hc).2.2.2)⟩
  rw [← tot_add]; exact bound_of _ 4 s (fun c hc => (h c hc).2.2.1)

/-- n read-modify-writes and the input loads of `cover_bound`: 2n + n/5 ≤ 4·cycles -/
theorem hist_floor (s : List Cycle) (h : ∀ c ∈ s, c.ok) (n : Nat) (S : List Nat)
    (hcov : ∀ i < n, ∃ x ∈ S, x / 4 ≤ i ∧ i ≤ x / 4 + 4)
    (hL : n + S.length ≤ tot Cycle.loads s) (hS : n ≤ tot Cycle.stores s) :
    2 * n + n / 5 ≤ 4 * s.length := by
  have hc := cover_bound n S hcov
  have := (cycle_bounds s h).2.2.1
  omega

theorem hist_floor_input (s : List Cycle) (h : ∀ c ∈ s, c.ok) (S : List Nat)
    (hcov : ∀ i < 1970, ∃ x ∈ S, x / 4 ≤ i ∧ i ≤ x / 4 + 4)
    (hL : 1970 + S.length ≤ tot Cycle.loads s) (hS : 1970 ≤ tot Cycle.stores s) :
    1084 ≤ s.length := by
  have := hist_floor s h 1970 S hcov hL hS
  omega

/-- the counting loop's own floor: at least 83 uops per 16 IDs, 122 full iterations -/
theorem loop_floor_input (s : List Cycle) (h : ∀ c ∈ s, c.ok)
    (hU : 122 * 83 ≤ tot Cycle.uops s) : 1266 ≤ s.length := by
  have := (cycle_bounds s h).2.2.2
  omega

end Day01.Machine
