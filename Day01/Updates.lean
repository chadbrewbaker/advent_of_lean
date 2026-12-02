/-
Day 1, trick 9: a second roofline from histogram updates. AI-assisted (Claude), human review required.

`Day01.Roofline` bounds every algorithm by the loads needed to read the input (≥ 132 cycles). Our
fast implementations all count with a histogram, and each record costs one data-dependent
read-modify-write of memory. This file proves the update count of that algorithm class and the
bottleneck law for updates:

* `histU`            : `hist` (from `Day01.Algo`) instrumented with an update counter.
* `histU_hist`       : it computes exactly `hist`.
* `histU_updates`    : it performs exactly one update per record (`xs.length`).
* `roofline_updates` : if at most `r` updates retire per cycle, n ≤ r · cycles.
* `roofline_updates_input` : n = 1970, r = 1 (the measured rate): at least 1970 cycles.

Scope, stated honestly: this bounds histogram-counting algorithms, not every algorithm. A general
store-side bound needs a machine model in which registers cannot be indexed by data. Information
alone does not give it: the state that must survive between records (the 1000 counts after k
records) takes at most log₂ C(k + 999, 999) bits, about 2,700 bits for k = 1970, which is less than
the 32 × 128 = 4,096 bits of the vector register file.
-/
import Day01.Algo
import Day01.Roofline

namespace Day01.Updates

/-- `hist` with an update counter: every record is one `modify` of the table -/
def histU (M : Nat) (xs : List Nat) : Array Nat × Nat :=
  xs.foldl (fun hu v => (hu.1.modify v (· + 1), hu.2 + 1)) (Array.replicate M 0, 0)

theorem foldl_histU (xs : List Nat) : ∀ (h : Array Nat) (u : Nat),
    (xs.foldl (fun hu v => (hu.1.modify v (· + 1), hu.2 + 1)) (h, u)) =
      (xs.foldl (fun h v => h.modify v (· + 1)) h, u + xs.length) := by
  induction xs with
  | nil => intro h u; simp
  | cons x xs ih =>
    intro h u
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]; simp only [Prod.mk.injEq, true_and]; omega

theorem histU_hist (M : Nat) (xs : List Nat) : (histU M xs).1 = hist M xs := by
  unfold histU hist; rw [foldl_histU]

theorem histU_updates (M : Nat) (xs : List Nat) : (histU M xs).2 = xs.length := by
  unfold histU; rw [foldl_histU]; simp

/-- `sched` lists how many updates retire in each cycle, at most `r` per cycle, and together they
are the updates of the histogram pass: then n ≤ r · cycles. -/
theorem roofline_updates (M : Nat) (xs : List Nat) (sched : List Nat) (r : Nat)
    (hr : ∀ x ∈ sched, x ≤ r) (hs : (histU M xs).2 ≤ sched.sum) :
    xs.length ≤ r * sched.length := by
  have := bottleneck sched r hr
  rw [histU_updates] at hs
  omega

/-- 1970 records at the measured one update per cycle: at least 1970 cycles. -/
theorem roofline_updates_input (xs : List Nat) (hl : xs.length = 1970) (sched : List Nat)
    (hr : ∀ x ∈ sched, x ≤ 1) (hs : (histU 1000 xs).2 ≤ sched.sum) :
    1970 ≤ sched.length := by
  have := roofline_updates 1000 xs sched 1 hr hs
  omega

end Day01.Updates
