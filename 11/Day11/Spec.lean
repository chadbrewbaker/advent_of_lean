/-
Advent of Code 2026, Day 11 ("Sprawling Warehouse"), part 1: the specification.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The logistics software runs on a machine with one register, the accumulator, holding an integer of any size.
An instruction is either `acc = acc + X` (`Op.add X`) or `acc = X - acc` (`Op.sub X`), optionally guarded by
`if acc < Y` or `if acc > Y`; a guarded instruction runs only when its guard holds, and otherwise leaves the
accumulator unchanged. A program runs once, from top to bottom (there are no jumps).

`run p a`: the accumulator after running p from a. `Answer p n`: n is what p reports for item 2026.
-/
namespace Day11

/-- The two instructions: `acc = acc + X` and `acc = X - acc`. -/
inductive Op
  | add (x : Int)
  | sub (x : Int)
  deriving Repr, DecidableEq

/-- The optional guard after an instruction. -/
inductive Guard
  | always
  | lt (y : Int)
  | gt (y : Int)
  deriving Repr, DecidableEq

/-- One line of the program. -/
structure Instr where
  op : Op
  guard : Guard := .always
  deriving Repr, DecidableEq

abbrev Program := List Instr

/-- Whether the guard lets the instruction run, given the accumulator a. -/
def Guard.holds : Guard → Int → Bool
  | .always, _ => true
  | .lt y, a => decide (a < y)
  | .gt y, a => decide (a > y)

/-- The operation itself, unguarded. -/
def Op.apply : Op → Int → Int
  | .add x, a => a + x
  | .sub x, a => x - a

/-- One instruction: apply the operation if the guard holds, else keep the accumulator. -/
def Instr.exec (i : Instr) (a : Int) : Int :=
  if i.guard.holds a then i.op.apply a else a

/-- The program, top to bottom, from accumulator a. -/
def run (p : Program) (a : Int) : Int := p.foldl (fun a i => i.exec a) a

/-- The item number of the official North Pole hard copy of pi. -/
def item : Int := 2026

/-- n is the location ID the program reports for the item. -/
def Answer (p : Program) (n : Int) : Prop := run p item = n

instance (p : Program) (n : Int) : Decidable (Answer p n) :=
  inferInstanceAs (Decidable (run p item = n))

theorem answer_unique {p : Program} {n m : Int} (h : Answer p n) (h' : Answer p m) : n = m := h.symm.trans h'

/-! Basic facts about `run`. -/

@[simp] theorem run_nil (a : Int) : run [] a = a := rfl

@[simp] theorem run_cons (i : Instr) (p : Program) (a : Int) : run (i :: p) a = run p (i.exec a) := rfl

theorem run_append (p q : Program) (a : Int) : run (p ++ q) a = run q (run p a) := by
  simp [run, List.foldl_append]

/-- An unguarded `acc = X - acc` undoes itself: running it twice gives back the accumulator. -/
theorem sub_sub (x a : Int) : (Instr.exec ⟨.sub x, .always⟩ (Instr.exec ⟨.sub x, .always⟩ a)) = a := by
  simp [Instr.exec, Guard.holds, Op.apply]; omega

/-! Text: how a line is written, so the input in Data.lean can be compared with input.txt. -/

def Op.render : Op → String
  | .add x => s!"acc = acc + {x}"
  | .sub x => s!"acc = {x} - acc"

def Guard.render : Guard → String
  | .always => ""
  | .lt y => s!" if acc < {y}"
  | .gt y => s!" if acc > {y}"

def Instr.render (i : Instr) : String := i.op.render ++ i.guard.render

def Program.render (p : Program) : String := String.intercalate "\n" (p.map Instr.render)

end Day11
