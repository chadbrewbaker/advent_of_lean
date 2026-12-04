/-
Day 2: provable floors on running time on the M2's performance core (roofline).
AI-assisted (Claude), human review required. Kernel-checked, standard axioms only.

Machine model (as in Day 1, an Apple Firestorm/Avalanche-class performance core, from Dougall
Johnson's measurements, https://dougallj.github.io/applecpu/firestorm.html): per cycle at most
3 loads, 4 SIMD operations and 8 uops. A load reads at most 16 bytes (one q register; a pair
load `ldp q` counts as two). The program is one byte per letter.

* `bottleneck`, `cycle_bounds` : over any schedule, loads ≤ 3·cycles, SIMD ≤ 4·cycles,
                                 uops ≤ 8·cycles.
* `cover_bound`                : if every position below n lies in the 16-byte window of some load,
                                 there are at least n/16 loads.
* `reads_all`                  : a correct algorithm (part 1, part 2 or both) reads every letter of
                                 the all-red program (from `Lower`).
* `roofline`, `roofline2`, `roofline_both` : so if its letter reads are served by loads, it takes
                                 at least n/48 cycles on that program, whatever it computes.
* `roofline_input`             : n = 1020: at least 64 loads, so at least 22 cycles, for any
                                 algorithm and either part.
* `kernel_floor_input`         : the NEON kernel (`02/perf/day02_fast.c`, `solve_v2`) issues six
                                 SIMD operations per 16-letter block (and, mul, ext, cmhs, sub,
                                 umin; the final overlapping block at least as many) and, per four
                                 blocks, 31 uops and 64 bytes of loads. For 64 blocks: at least 96
                                 cycles on the SIMD pipes, 62 on decode, 22 on loads. SIMD binds.

* `kernel3_floor_input`        : the superoptimized kernel v3 (`Fast3.lean`) issues four SIMD
                                 operations per block (pmul, ext, cmhs, sub; part 2 needs none once
                                 an orange is seen) and 25 uops per four blocks: at least 64 cycles on
                                 the SIMD pipes, 50 on decode, 22 on loads. The lane superoptimizer
                                 (`superopt/`, outside this repo) found no correct part 1 block with fewer SIMD
                                 operations in its grammar.

* `hybrid_floor`, `hybrid_floor_v3loop`, `neon_only_floor` : sharing the letters with the six
                                 integer units (v4: 8 letters per 64-bit word, 8 uops) helps only
                                 until decode saturates. Over every split of the 1020 letters the
                                 floor is 55 cycles with an ideal NEON loop (21 uops per four blocks)
                                 and 58 with v3's loop (25 uops), against 64 for NEON alone. Measured,
                                 v4 does not beat v3 (README), even though the core sustains 8
                                 instructions per cycle on a plain mix (`02/perf/probes/width.c`).

* `issue_floors_measured`      : with the instruction counts the Mac's counters report, v3 (457) is
                                 limited by its SIMD floor of 64 and v4 (561) by issue, at least 71.

Measured natively on the M2 Ultra (macOS, Apple clang; the Mac's cycle counters agree with the clock
estimate): v2 takes 103-106 cycles, 1.07-1.10x its own floor of 96; v3 takes 73 cycles (21.1 ns),
1.14x its floor of 64 and 3.3x the floor of 22 for every algorithm; v4 takes 78. This is a floor for every algorithm, not a model of our code; that the
assembly computes the answers is checked by test, and `Fast.lean` proves the arithmetic it uses.
-/
import Day02.Lower
import Day02.Fast

namespace Day02.Roofline

open Day02

/-- The bottleneck law: steps doing at most `k` units each do at most `k · steps` units. -/
theorem bottleneck : ∀ (xs : List Nat) (k : Nat), (∀ x ∈ xs, x ≤ k) → xs.sum ≤ k * xs.length
  | [], _, _ => by simp
  | x :: xs, k, h => by
    have := bottleneck xs k (fun y hy => h y (by simp [hy]))
    have := h x (by simp)
    simp only [List.sum_cons, List.length_cons]
    rw [Nat.mul_succ]
    omega

/-- What one cycle issues. -/
structure Cycle where
  loads : Nat
  simd : Nat
  uops : Nat

/-- At most 3 loads, 4 SIMD operations and 8 uops per cycle. -/
def Cycle.ok (c : Cycle) : Prop := c.loads ≤ 3 ∧ c.simd ≤ 4 ∧ c.uops ≤ 8

def tot (f : Cycle → Nat) (s : List Cycle) : Nat := (s.map f).sum

theorem bound_of (f : Cycle → Nat) (k : Nat) (s : List Cycle) (h : ∀ c ∈ s, f c ≤ k) :
    tot f s ≤ k * s.length := by
  have := bottleneck (s.map f) k (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact h c hc)
  simpa [tot] using this

theorem cycle_bounds (s : List Cycle) (h : ∀ c ∈ s, c.ok) :
    tot Cycle.loads s ≤ 3 * s.length ∧ tot Cycle.simd s ≤ 4 * s.length ∧
    tot Cycle.uops s ≤ 8 * s.length :=
  ⟨bound_of _ 3 s (fun c hc => (h c hc).1), bound_of _ 4 s (fun c hc => (h c hc).2.1),
    bound_of _ 8 s (fun c hc => (h c hc).2.2)⟩

/-- The positions a load at address `a` reads. -/
def window (a : Nat) : List Nat := List.range' a 16

theorem windows_length : ∀ S : List Nat, (S.flatMap window).length = 16 * S.length
  | [] => rfl
  | a :: S => by
    simp only [List.flatMap_cons, List.length_append, window, List.length_range',
      List.length_cons]
    rw [show (S.flatMap window).length = 16 * S.length from windows_length S]
    rw [Nat.mul_succ]
    omega

/-- n positions, each in the 16-byte window of some load: at least n/16 loads. -/
theorem cover_bound (n : Nat) (S : List Nat) (h : ∀ j < n, ∃ a ∈ S, a ≤ j ∧ j < a + 16) :
    n ≤ 16 * S.length := by
  rw [← windows_length]
  apply length_le_of_forall_mem
  intro j hj
  obtain ⟨a, ha, h1, h2⟩ := h j hj
  exact List.mem_flatMap.2 ⟨a, ha, List.mem_range'_1.2 ⟨h1, h2⟩⟩

/-- A correct algorithm reads every letter of the all-red program. -/
theorem reads_all {α : Type} (n : Nat) (t : DT α) (f : List Color → α) (ht : t.Correct f n)
    (hs : ∀ j < n, f ((reds n).set j .o) ≠ f (reds n)) : ∀ j < n, j ∈ t.reads (reds n) :=
  fun j hj => t.reads_of_sensitive f n ht (reds n) (reds_length n) j .o (hs j hj)

/-- The general floor: if the letters the algorithm reads come from loads in `S`, issued by the
schedule `s`, then `n ≤ 48 · cycles`. -/
theorem roofline_of {α : Type} (n : Nat) (t : DT α) (f : List Color → α) (ht : t.Correct f n)
    (hs : ∀ j < n, f ((reds n).set j .o) ≠ f (reds n)) (S : List Nat)
    (hS : ∀ j ∈ t.reads (reds n), ∃ a ∈ S, a ≤ j ∧ j < a + 16)
    (s : List Cycle) (hok : ∀ c ∈ s, c.ok) (hL : S.length ≤ tot Cycle.loads s) :
    n ≤ 16 * S.length ∧ n ≤ 48 * s.length := by
  have hc := cover_bound n S (fun j hj => hS j (reads_all n t f ht hs j hj))
  have := (cycle_bounds s hok).1
  omega

theorem roofline (n : Nat) (t : DT Nat) (ht : t.Correct answer n) (S : List Nat)
    (hS : ∀ j ∈ t.reads (reds n), ∃ a ∈ S, a ≤ j ∧ j < a + 16)
    (s : List Cycle) (hok : ∀ c ∈ s, c.ok) (hL : S.length ≤ tot Cycle.loads s) :
    n ≤ 16 * S.length ∧ n ≤ 48 * s.length :=
  roofline_of n t answer ht (fun j hj => answer_set n j hj) S hS s hok hL

theorem roofline2 (n : Nat) (t : DT Nat) (ht : t.Correct answer2 n) (S : List Nat)
    (hS : ∀ j ∈ t.reads (reds n), ∃ a ∈ S, a ≤ j ∧ j < a + 16)
    (s : List Cycle) (hok : ∀ c ∈ s, c.ok) (hL : S.length ≤ tot Cycle.loads s) :
    n ≤ 16 * S.length ∧ n ≤ 48 * s.length :=
  roofline_of n t answer2 ht (fun j hj => answer2_set n j hj) S hS s hok hL

theorem roofline_both (n : Nat) (t : DT (Nat × Nat))
    (ht : t.Correct (fun xs => (answer xs, answer2 xs)) n) (S : List Nat)
    (hS : ∀ j ∈ t.reads (reds n), ∃ a ∈ S, a ≤ j ∧ j < a + 16)
    (s : List Cycle) (hok : ∀ c ∈ s, c.ok) (hL : S.length ≤ tot Cycle.loads s) :
    n ≤ 16 * S.length ∧ n ≤ 48 * s.length :=
  roofline_of n t _ ht (fun j hj e => answer_set n j hj (congrArg Prod.fst e)) S hS s hok hL

/-- The puzzle input has 1020 letters: every algorithm for either part issues at least 64 loads
and takes at least 22 cycles on some program of that length. -/
theorem roofline_input (t : DT Nat) (ht : t.Correct answer 1020 ∨ t.Correct answer2 1020)
    (S : List Nat) (hS : ∀ j ∈ t.reads (reds 1020), ∃ a ∈ S, a ≤ j ∧ j < a + 16)
    (s : List Cycle) (hok : ∀ c ∈ s, c.ok) (hL : S.length ≤ tot Cycle.loads s) :
    64 ≤ S.length ∧ 22 ≤ s.length := by
  have h : 1020 ≤ 16 * S.length ∧ 1020 ≤ 48 * s.length := by
    rcases ht with ht | ht
    · exact roofline 1020 t ht S hS s hok hL
    · exact roofline2 1020 t ht S hS s hok hL
  have := (cycle_bounds s hok).1
  omega

/-- The NEON kernel on `B` blocks of 16 letters: 6 SIMD operations per block, and per four blocks
31 uops and four 16-byte loads (two `ldp q`). Any schedule of it obeys all three bounds. -/
theorem kernel_floor (B : Nat) (s : List Cycle) (hok : ∀ c ∈ s, c.ok)
    (hsimd : 6 * B ≤ tot Cycle.simd s) (huops : 31 * (B / 4) ≤ tot Cycle.uops s)
    (hload : 4 * (B / 4) ≤ tot Cycle.loads s) :
    6 * B ≤ 4 * s.length ∧ 31 * (B / 4) ≤ 8 * s.length ∧ 4 * (B / 4) ≤ 3 * s.length := by
  have := cycle_bounds s hok
  omega

/-- For the puzzle input (1020 letters, 64 blocks): at least 96 cycles on the SIMD pipes, 62 on
decode and 22 on loads, so at least 96. -/
theorem kernel_floor_input (s : List Cycle) (hok : ∀ c ∈ s, c.ok)
    (hsimd : 6 * 64 ≤ tot Cycle.simd s) (huops : 31 * 16 ≤ tot Cycle.uops s)
    (hload : 64 ≤ tot Cycle.loads s) :
    96 ≤ s.length ∧ 62 ≤ s.length ∧ 22 ≤ s.length := by
  have := kernel_floor 64 s hok hsimd huops hload
  omega

/-- The superoptimized kernel v3 on 64 blocks: 4 SIMD operations per block, 25 uops and four
16-byte loads per four blocks. At least 64 cycles on the SIMD pipes, 50 on decode, 22 on loads. -/
theorem kernel3_floor (B : Nat) (s : List Cycle) (hok : ∀ c ∈ s, c.ok)
    (hsimd : 4 * B ≤ tot Cycle.simd s) (huops : 25 * (B / 4) ≤ tot Cycle.uops s)
    (hload : 4 * (B / 4) ≤ tot Cycle.loads s) :
    4 * B ≤ 4 * s.length ∧ 25 * (B / 4) ≤ 8 * s.length ∧ 4 * (B / 4) ≤ 3 * s.length := by
  have := cycle_bounds s hok
  omega

theorem kernel3_floor_input (s : List Cycle) (hok : ∀ c ∈ s, c.ok)
    (hsimd : 4 * 64 ≤ tot Cycle.simd s) (huops : 25 * 16 ≤ tot Cycle.uops s)
    (hload : 64 ≤ tot Cycle.loads s) :
    64 ≤ s.length ∧ 50 ≤ s.length ∧ 22 ≤ s.length := by
  have := kernel3_floor 64 s hok hsimd huops hload
  omega

/-- NEON alone (four SIMD operations per 16-letter block): at least 64 cycles for 1020 letters. -/
theorem neon_only_floor (b : Nat) (s : List Cycle) (hok : ∀ c ∈ s, c.ok)
    (hcover : 1020 ≤ 16 * b) (hsimd : 4 * b ≤ tot Cycle.simd s) : 64 ≤ s.length := by
  have := cycle_bounds s hok
  omega

/-- `b` NEON blocks (16 letters, 4 SIMD operations, 21/4 uops each in an ideal loop) and `w` integer
words (8 letters, 8 uops each) covering the 1020 letters: at least 55 cycles, whatever the split. -/
theorem hybrid_floor (b w : Nat) (s : List Cycle) (hok : ∀ c ∈ s, c.ok)
    (hcover : 1020 ≤ 16 * b + 8 * w) (hsimd : 4 * b ≤ tot Cycle.simd s)
    (huops : 21 * b + 32 * w ≤ 4 * tot Cycle.uops s) : 55 ≤ s.length := by
  have := cycle_bounds s hok
  omega

/-- The same with v3's compiled loop (25 uops per four blocks): at least 58 cycles. -/
theorem hybrid_floor_v3loop (b w : Nat) (s : List Cycle) (hok : ∀ c ∈ s, c.ok)
    (hcover : 1020 ≤ 16 * b + 8 * w) (hsimd : 4 * b ≤ tot Cycle.simd s)
    (huops : 25 * b + 32 * w ≤ 4 * tot Cycle.uops s) : 58 ≤ s.length := by
  have := cycle_bounds s hok
  omega

/-- Measured instruction counts (the Mac's counters, `02/perf/results_bench_Darwin.txt`) give floors
for the code as compiled, since every instruction is at least one uop. v3 retires 457 instructions
per call: at least 58 cycles on issue, below its SIMD floor of 64, so v3 is limited by the vector
units. v4 retires 561: at least 71 cycles, above v3's floor, so v4 cannot match v3's best case
(it measures 78 against v3's 73). -/
theorem issue_floors_measured (s₃ s₄ : List Cycle) (h₃ : ∀ c ∈ s₃, c.ok) (h₄ : ∀ c ∈ s₄, c.ok)
    (i₃ : 457 ≤ tot Cycle.uops s₃) (v₃ : 4 * 64 ≤ tot Cycle.simd s₃)
    (i₄ : 561 ≤ tot Cycle.uops s₄) :
    58 ≤ s₃.length ∧ 64 ≤ s₃.length ∧ 71 ≤ s₄.length := by
  have := cycle_bounds s₃ h₃
  have := cycle_bounds s₄ h₄
  omega

/-- The split that reaches 55 exists in the model: 55 blocks and 18 words fit 55 cycles. -/
example : 1020 ≤ 16 * 55 + 8 * 18 ∧ 4 * 55 ≤ 4 * 55 ∧ 21 * 55 + 32 * 18 ≤ 32 * 55 := by decide

end Day02.Roofline
