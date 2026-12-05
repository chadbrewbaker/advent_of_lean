/-
Day 2 executable: Lean reads the input and calls the assembly kernels in 02/asm directly
(no C). AI-assisted (Claude), human review required.

    lake exe day02 02/input.txt        both answers, checked against the proved closed forms
    lake exe day02 --selftest [N]      N random programs (default 3000), kernels vs closed forms
    lake exe day02 --bench FILE        time the kernels on FILE

The kernels are `aoc_d2_part1` and `aoc_d2_part2` in 02/asm/day02_<arch>.S, assembled by
02/asm/build.sh. Their per-letter formulas are proved equal to the specification in
Day02/AsmModel.lean; the closed forms used as the run-time check are Day02.answer_closed and
Day02.answer2_closed.
-/
import Day02.Spec
import Day02.Algo
import Day02.Part2Closed
import Day02.AsmModel

open Day02

instance : Inhabited Color := ⟨.r⟩

/-- `d2_part1` on the bytes of the program (02/asm). -/
@[extern "aoc_d2_part1"] opaque asmPart1 : @& ByteArray → UInt64
/-- `d2_part2` on the bytes of the program (02/asm). -/
@[extern "aoc_d2_part2"] opaque asmPart2 : @& ByteArray → UInt64

/-- Part 1 by its proved closed form (`answer_closed`). -/
def model1 (prog : List Color) : Nat := 6 * wraps 0 prog + lastIdx 0 prog
/-- Part 2 by its proved closed form (`answer2_closed`). -/
def model2 (prog : List Color) : Nat := 6 * prog.length - maxKey prog

def letter : Color → UInt8
  | .r => 114 | .o => 111 | .y => 121 | .g => 103 | .b => 98 | .v => 118

def toBytes (prog : List Color) : ByteArray := ⟨(prog.map letter).toArray⟩

def check (prog : List Color) : Option (Nat × Nat × Nat × Nat) :=
  let b := toBytes prog
  let a1 := (asmPart1 b).toNat
  let a2 := (asmPart2 b).toNat
  let m1 := model1 prog
  let m2 := model2 prog
  if a1 == m1 && a2 == m2 then none else some (a1, m1, a2, m2)

def colors : Array Color := #[.r, .o, .y, .g, .b, .v]

def randomProg (len : Nat) (alphabet : Array Color) : IO (List Color) := do
  let mut out := []
  for _ in [0:len] do
    let i ← IO.rand 0 (alphabet.size - 1)
    out := alphabet[i]! :: out
  return out

def selftest (count : Nat) : IO UInt32 := do
  let lengths := #[0, 1, 2, 15, 16, 17, 63, 64, 65, 255, 256, 257, 1020, 4031, 4032, 4033, 8065]
  let alphabets := #[colors, #[.r], #[.r, .o], #[.y, .g, .b, .v, .r], #[.g, .b, .v], colors.push .o]
  let mut bad := 0
  for t in [0:count] do
    let len ← if t < lengths.size * 3 then pure lengths[t % lengths.size]! else IO.rand 0 1100
    let alpha := alphabets[t % alphabets.size]!
    let prog ← randomProg len alpha
    if let some (a1, m1, a2, m2) := check prog then
      bad := bad + 1
      IO.println s!"MISMATCH length {len}: part 1 asm {a1} model {m1}, part 2 asm {a2} model {m2}"
  IO.println s!"{count} random programs: {bad} mismatches between the assembly and the proved closed forms"
  return if bad == 0 then 0 else 1

def readProg (path : String) : IO (Option (List Color)) := do
  let s ← IO.FS.readFile path
  return parse s.trimAscii.toString

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--selftest"] => selftest 3000
  | ["--selftest", n] => selftest n.toNat!
  | ["--bench", path] =>
    let some prog ← readProg path | IO.eprintln "not a program of r o y g b v"; return 1
    let b := toBytes prog
    let reps := 200000
    let mut sink : UInt64 := 0
    let t0 ← IO.monoNanosNow
    for _ in [0:reps] do
      sink := sink + asmPart1 b + asmPart2 b
    let t1 ← IO.monoNanosNow
    IO.println s!"{prog.length} letters: {(t1 - t0).toFloat / reps.toFloat} ns per call of both kernels (Lean loop and call overhead included; checksum {sink % 1000})"
    return 0
  | [path] =>
    let some prog ← readProg path | IO.eprintln "not a program of r o y g b v"; return 1
    let b := toBytes prog
    let a1 := (asmPart1 b).toNat
    let a2 := (asmPart2 b).toNat
    IO.println s!"part 1: {a1}"
    IO.println s!"part 2: {a2}"
    if a1 == model1 prog && a2 == model2 prog then
      IO.println "(the assembly agrees with the proved closed forms)"
      return 0
    else
      IO.eprintln s!"MISMATCH: closed forms give {model1 prog} and {model2 prog}"
      return 1
  | _ =>
    IO.eprintln "usage: day02 FILE | --selftest [N] | --bench FILE"
    return 2
