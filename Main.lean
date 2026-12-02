/-
Day 1 executable. AI-assisted (Claude), human review required.
  day01 [input.txt] [iterations]     (iterations 0: print the answer only)
Prints both answers, computed by the verified `fastSolve` / `fastSolve2` (Day01/Fast.lean,
Day01/Part2.lean), checks that the
file parses to the kernel-checked list `Day01.input` and that the answer is determined
(strict top three), and times the verified fast path against the two reference algorithms.
-/
import Day01
open Day01

/-- ns per call of `f i`, over `iters` calls (the index keeps calls from being shared). -/
def bench (iters : Nat) (f : Nat → Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let mut acc := 0
  for i in [0:iters] do
    acc := acc + f i
  let t1 ← IO.monoNanosNow
  return ((t1 - t0) / iters, acc)

/-- Runtime check that a triple is the strict bottom three (for the report only). -/
def strictCheck2 (xs : List Nat) (a b c : Nat) : Bool :=
  a != b && a != c && b != c && xs.contains a && xs.contains b && xs.contains c &&
  (uniq xs).all (fun v => v == a || v == b || v == c ||
    (xs.count a < xs.count v && xs.count b < xs.count v && xs.count c < xs.count v))

def main (args : List String) : IO UInt32 := do
  let path := args.headD "input.txt"
  let iters := (args.getD 1 "10000").toNat!
  let bytes ← IO.FS.readBinFile path
  let ans := fastSolve 1000 bytes
  let ans2 := fastSolve2 1000 bytes
  IO.println s!"part 1 answer (verified fastSolve): {ans}"
  IO.println s!"part 2 answer (verified fastSolve2): {ans2}"
  if iters == 0 then return 0     -- answers only (for timing whole-process runs)
  let xs := parse bytes.data.toList
  IO.println s!"IDs parsed: {xs.length}; equal to the kernel-checked Day01.input: {xs == input}"
  match solveDistinct xs with
  | some (a, b, c) =>
    IO.println s!"top three {a} {b} {c}; strict (answer determined): {strictCheck xs a b c}"
  | none => IO.println "fewer than three distinct IDs"
  match bot3Distinct xs with
  | some (a, b, c) =>
    IO.println s!"part 2: least common {a} {b} {c}; strict (answer determined): {strictCheck2 xs a b c}"
  | none => IO.println "fewer than three distinct IDs"
  let (tFast, s1) ← bench iters (fun i => fastSolve (1000 + i % 2) bytes)
  let (tFast2, s4) ← bench iters (fun i => fastSolve2 (1000 + i % 2) bytes)
  let (tHist, s2) ← bench (iters / 10 + 1) (fun i => (answerOf (solveHist (1000 + i % 2) (parse bytes.data.toList))).getD 0)
  let (tDist, s3) ← bench (iters / 1000 + 1) (fun i => (answerOf (solveDistinct (parse (bytes.data.toList.take (bytes.size - i % 2))))).getD 0)
  let (tDist2, s5) ← bench (iters / 1000 + 1) (fun i => (answerOf (bot3Distinct (parse (bytes.data.toList.take (bytes.size - i % 2))))).getD 0)
  IO.println s!"part 1 ns per run: fastSolve {tFast}  |  parse + counting-array spec {tHist}  |  parse + distinct-values spec {tDist}"
  IO.println s!"part 2 ns per run: fastSolve2 {tFast2}  |  parse + distinct-values spec {tDist2}"
  IO.println s!"(checksums {s1 % 7} {s2 % 7} {s3 % 7} {s4 % 7} {s5 % 7})"
  return 0
