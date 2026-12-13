/-
Advent of Code 2026, Day 12, part 1 on the puzzle input: what the kernel checks, and what it does not.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

The workshop is 19^10 cells on a side, far past listing. The kernel checks:
* the input as text (`render`, compared with 12/input.txt by the run script);
* every mundane room's openings lie in the middle of its walls, and every name in a recursive diagram is
  a listed room (`input_shape`).
(A cell-by-cell certificate for the input's level-1 block, 361 x 361, was tried and is too slow for the
kernel with these list-based definitions.)
The answer itself, 999931864271214 at level 9, is the C program's (day12.c): door-to-door distances of
level-k blocks from those of level k - 1, under a condition the program checks at every level (each block
has one door per side, in its middle), and cross-checked against its own cell-by-cell search at levels 1
and 2.
-/
import Day12.Data

namespace Day12

/-- Every mundane diagram is N × N with openings only in the middle of each outer wall, every recursive
diagram is N × N, and every name in it is a listed room. -/
def shapeOk (s : Schematic) : Bool :=
  let N := s.n
  let m := N / 2
  s.all fun r =>
    r.recur.length == N && r.recur.all (·.length == N) && r.mun.length == N && r.mun.all (·.length == N) &&
    r.recur.all (·.all fun c => (s.room? c).isSome) &&
    (List.range N).all fun k => k == m ||
      (at2 r.mun 0 k == '#' && at2 r.mun (N - 1) k == '#' && at2 r.mun k 0 == '#' && at2 r.mun k (N - 1) == '#')

theorem input_shape : shapeOk input = true ∧ input.n = 19 ∧ input.length = 36 := by decide +kernel

/-- The input as text (the run script compares it with 12/input.txt). -/
def render : String :=
  String.intercalate "\n\n\n" (input.map fun r =>
    s!"Room \"{r.name}\":\n\n" ++ String.intercalate "\n" (r.recur.map String.ofList) ++ "\n\n" ++
      String.intercalate "\n" (r.mun.map String.ofList))

end Day12
