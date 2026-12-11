/-
Advent of Code 2026, Day 11: the examples from the puzzle text, checked by the kernel.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.
-/
import Day11.Spec

namespace Day11

/-! The single instructions of the text. -/

/-- With 11 in the accumulator, `acc = acc + -3` leaves 8, and then `acc = 93 - acc` leaves 85. -/
theorem ex_ops : run [⟨.add (-3), .always⟩, ⟨.sub 93, .always⟩] 11 = 85 := by decide
theorem ex_add : Instr.exec ⟨.add (-3), .always⟩ 11 = 8 := by decide

/-- From 90, `acc = acc + 10 if acc < 100` gives 100; run a second time, it does nothing. -/
theorem ex_guard_once : Instr.exec ⟨.add 10, .lt 100⟩ 90 = 100 := by decide
theorem ex_guard_twice : run [⟨.add 10, .lt 100⟩, ⟨.add 10, .lt 100⟩] 90 = 100 := by decide

/-- The example program from the puzzle text. -/
def example1 : Program := [
  ⟨.add (48), .lt (460)⟩,
  ⟨.sub (1538), .always⟩,
  ⟨.sub (2109), .gt (1055)⟩,
  ⟨.add (513), .always⟩,
  ⟨.add (-8), .gt (1554)⟩,
  ⟨.sub (3937), .always⟩,
  ⟨.sub (4773), .gt (2385)⟩,
  ⟨.add (1), .gt (2380)⟩,
  ⟨.sub (4765), .lt (2382)⟩,
  ⟨.add (-1), .lt (2384)⟩,
  ⟨.sub (4769), .lt (2385)⟩,
  ⟨.add (-359), .always⟩
]

/-- The example program reports location 3545 for item 2026. -/
theorem ex_answer : Answer example1 3545 := by decide

end Day11
