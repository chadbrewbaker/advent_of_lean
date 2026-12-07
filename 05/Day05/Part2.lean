/-
Advent of Code 2026, Day 5, part 2: the example and the input, kernel-checked from the certificates in
Part2Cert.lean. AI-assisted (Claude), human review required.
-/
import Day05.Part2Spec
import Day05.Part2Cert
import Day05.Examples
import Day05.Input

namespace Day05

/-- The puzzle's example of part 2: 4096 [*2] -> 8192, and [*2] on 8192 does nothing. -/
theorem ex2_limit : press2 4096 (.mul 2) = 8192 ∧ press2 8192 (.mul 2) = 8192 := by decide

theorem ex2_c0 : chunkB ex exMask 0 = true := by decide +kernel
theorem ex2_c1 : chunkB ex exMask 1 = true := by decide +kernel
theorem ex2_c2 : chunkB ex exMask 2 = true := by decide +kernel
theorem ex2_c3 : chunkB ex exMask 3 = true := by decide +kernel
theorem ex2_c4 : chunkB ex exMask 4 = true := by decide +kernel
theorem ex2_c5 : chunkB ex exMask 5 = true := by decide +kernel
theorem ex2_c6 : chunkB ex exMask 6 = true := by decide +kernel
theorem ex2_c7 : chunkB ex exMask 7 = true := by decide +kernel
theorem ex2_c8 : chunkB ex exMask 8 = true := by decide +kernel
theorem ex2_c9 : chunkB ex exMask 9 = true := by decide +kernel
theorem ex2_closed : Closed ex exMask := by
  refine ⟨by decide +kernel, fun k hk => ?_⟩
  match k, hk with
  | 0, _ => exact ex2_c0 | 1, _ => exact ex2_c1 | 2, _ => exact ex2_c2 | 3, _ => exact ex2_c3
  | 4, _ => exact ex2_c4 | 5, _ => exact ex2_c5 | 6, _ => exact ex2_c6 | 7, _ => exact ex2_c7
  | 8, _ => exact ex2_c8 | 9, _ => exact ex2_c9
theorem ex2_cert : certB ex 1 exCert = some exMask := by decide +kernel
theorem ex2_sum : (maskList exMask).sum = 35332647 := by decide +kernel

/-- The example: every repeat-free list of the reachable numbers sums to 35332647. -/
theorem ex2_answer (l : List Nat) (hl : l.Nodup) (hm : ∀ v, v ∈ l ↔ Reachable2 ex v) : l.sum = 35332647 :=
  ex2_sum ▸ answer2_spec ex2_closed ex2_cert l hl hm

theorem input2_c0 : chunkB input inputMask 0 = true := by decide +kernel
theorem input2_c1 : chunkB input inputMask 1 = true := by decide +kernel
theorem input2_c2 : chunkB input inputMask 2 = true := by decide +kernel
theorem input2_c3 : chunkB input inputMask 3 = true := by decide +kernel
theorem input2_c4 : chunkB input inputMask 4 = true := by decide +kernel
theorem input2_c5 : chunkB input inputMask 5 = true := by decide +kernel
theorem input2_c6 : chunkB input inputMask 6 = true := by decide +kernel
theorem input2_c7 : chunkB input inputMask 7 = true := by decide +kernel
theorem input2_c8 : chunkB input inputMask 8 = true := by decide +kernel
theorem input2_c9 : chunkB input inputMask 9 = true := by decide +kernel
theorem input2_closed : Closed input inputMask := by
  refine ⟨by decide +kernel, fun k hk => ?_⟩
  match k, hk with
  | 0, _ => exact input2_c0 | 1, _ => exact input2_c1 | 2, _ => exact input2_c2 | 3, _ => exact input2_c3
  | 4, _ => exact input2_c4 | 5, _ => exact input2_c5 | 6, _ => exact input2_c6 | 7, _ => exact input2_c7
  | 8, _ => exact input2_c8 | 9, _ => exact input2_c9
theorem input2_cert : certB input 1 inputCert = some inputMask := by decide +kernel
theorem input2_count : (maskList inputMask).length = 8837 := by decide +kernel
theorem input2_sum : (maskList inputMask).sum = 40676585 := by decide +kernel

/-- Part 2: the sum of the distinct numbers reachable with any number of presses is 40676585, for any way of
listing them without repeats. -/
theorem part2 (l : List Nat) (hl : l.Nodup) (hm : ∀ v, v ∈ l ↔ Reachable2 input v) : l.sum = 40676585 :=
  input2_sum ▸ answer2_spec input2_closed input2_cert l hl hm

end Day05
