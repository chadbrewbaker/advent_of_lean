/- Day 2 puzzle input: the 1020 letters of 02/input.txt (without its final newline), 25 per line.
Generated from 02/input.txt; 02/run_day02.command checks that the two agree.
AI-assisted (Claude), human review required.
(The input is a list of characters rather than a string literal because the kernel cannot unfold
`String.toList` on a literal this long; `Input.lean` turns it into a string with `String.ofList`.) -/
namespace Day02

def inputChars : List Char := [
  'r', 'o', 'b', 'v', 'b', 'v', 'o', 'o', 'v', 'b', 'r', 'b', 'r', 'r', 'g', 'b', 'o', 'v', 'g', 'b', 'g', 'o', 'r', 'g', 'o',
  'b', 'o', 'b', 'g', 'o', 'g', 'o', 'b', 'b', 'b', 'r', 'r', 'b', 'o', 'o', 'v', 'r', 'r', 'o', 'r', 'r', 'r', 'r', 'r', 'b',
  'g', 'r', 'g', 'o', 'r', 'b', 'r', 'v', 'o', 'r', 'o', 'r', 'b', 'r', 'o', 'o', 'b', 'b', 'b', 'o', 'o', 'o', 'v', 'o', 'g',
  'r', 'b', 'o', 'g', 'b', 'r', 'b', 'b', 'g', 'r', 'b', 'o', 'r', 'o', 'v', 'v', 'o', 'o', 'o', 'o', 'b', 'o', 'o', 'r', 'b',
  'b', 'b', 'r', 'b', 'b', 'b', 'r', 'b', 'v', 'b', 'v', 'o', 'b', 'b', 'b', 'b', 'b', 'b', 'r', 'r', 'o', 'o', 'g', 'r', 'o',
  'b', 'v', 'v', 'r', 'b', 'b', 'b', 'r', 'o', 'g', 'r', 'b', 'v', 'r', 'b', 'o', 'r', 'r', 'v', 'v', 'r', 'o', 'b', 'b', 'b',
  'g', 'b', 'g', 'b', 'o', 'r', 'o', 'r', 'r', 'r', 'v', 'o', 'r', 'r', 'v', 'b', 'b', 'b', 'o', 'b', 'b', 'r', 'v', 'v', 'o',
  'g', 'b', 'o', 'r', 'o', 'o', 'b', 'b', 'o', 'r', 'r', 'o', 'o', 'g', 'r', 'b', 'b', 'b', 'o', 'g', 'o', 'b', 'o', 'r', 'b',
  'o', 'r', 'b', 'r', 'v', 'r', 'b', 'o', 'v', 'b', 'o', 'o', 'v', 'b', 'v', 'o', 'o', 'b', 'o', 'b', 'g', 'v', 'b', 'v', 'g',
  'r', 'o', 'b', 'b', 'r', 'r', 'b', 'o', 'r', 'r', 'v', 'o', 'o', 'o', 'v', 'g', 'b', 'r', 'r', 'v', 'o', 'b', 'b', 'b', 'o',
  'o', 'o', 'b', 'r', 'r', 'o', 'v', 'o', 'v', 'v', 'b', 'r', 'o', 'v', 'o', 'v', 'r', 'r', 'b', 'o', 'o', 'o', 'r', 'o', 'o',
  'b', 'r', 'r', 'b', 'b', 'o', 'b', 'o', 'o', 'g', 'o', 'g', 'v', 'r', 'o', 'o', 'r', 'b', 'o', 'r', 'v', 'b', 'r', 'o', 'r',
  'o', 'v', 'r', 'b', 'o', 'o', 'o', 'r', 'o', 'b', 'o', 'r', 'v', 'r', 'v', 'r', 'o', 'b', 'b', 'b', 'o', 'o', 'b', 'v', 'o',
  'o', 'o', 'v', 'b', 'b', 'o', 'r', 'v', 'r', 'o', 'v', 'b', 'o', 'o', 'o', 'b', 'b', 'v', 'o', 'o', 'b', 'b', 'r', 'o', 'b',
  'r', 'v', 'v', 'o', 'v', 'r', 'b', 'g', 'r', 'o', 'b', 'r', 'b', 'r', 'o', 'b', 'o', 'b', 'r', 'b', 'v', 'o', 'r', 'v', 'r',
  'o', 'g', 'b', 'g', 'v', 'o', 'v', 'b', 'b', 'g', 'v', 'r', 'o', 'o', 'g', 'b', 'o', 'g', 'b', 'v', 'r', 'o', 'b', 'v', 'o',
  'o', 'g', 'g', 'b', 'o', 'o', 'o', 'o', 'o', 'o', 'o', 'r', 'o', 'r', 'g', 'g', 'r', 'b', 'r', 'b', 'b', 'r', 'o', 'v', 'v',
  'o', 'b', 'v', 'o', 'g', 'o', 'b', 'g', 'o', 'o', 'r', 'o', 'r', 'o', 'g', 'b', 'r', 'o', 'b', 'b', 'o', 'o', 'b', 'r', 'g',
  'r', 'g', 'o', 'o', 'b', 'r', 'r', 'o', 'r', 'r', 'o', 'r', 'o', 'g', 'b', 'r', 'r', 'r', 'v', 'r', 'b', 'r', 'b', 'r', 'r',
  'r', 'r', 'r', 'v', 'r', 'r', 'b', 'v', 'o', 'r', 'b', 'o', 'r', 'g', 'r', 'r', 'r', 'r', 'o', 'r', 'b', 'v', 'b', 'b', 'r',
  'b', 'o', 'g', 'o', 'v', 'b', 'o', 'o', 'o', 'o', 'o', 'g', 'g', 'b', 'o', 'o', 'o', 'r', 'b', 'o', 'g', 'r', 'o', 'r', 'o',
  'b', 'r', 'g', 'v', 'r', 'r', 'o', 'o', 'g', 'o', 'r', 'o', 'r', 'o', 'r', 'o', 'r', 'g', 'g', 'g', 'r', 'b', 'o', 'v', 'o',
  'g', 'g', 'o', 'o', 'g', 'b', 'b', 'o', 'b', 'b', 'g', 'v', 'r', 'b', 'o', 'b', 'g', 'r', 'b', 'v', 'o', 'r', 'g', 'b', 'r',
  'v', 'o', 'g', 'g', 'g', 'r', 'o', 'r', 'r', 'o', 'g', 'r', 'r', 'v', 'o', 'g', 'o', 'r', 'v', 'r', 'o', 'v', 'o', 'g', 'o',
  'o', 'b', 'v', 'o', 'b', 'v', 'b', 'v', 'v', 'b', 'b', 'v', 'g', 'b', 'o', 'g', 'o', 'o', 'b', 'b', 'b', 'o', 'b', 'g', 'b',
  'r', 'r', 'o', 'b', 'r', 'b', 'v', 'b', 'o', 'b', 'o', 'o', 'b', 'b', 'v', 'v', 'b', 'r', 'g', 'r', 'g', 'b', 'o', 'o', 'r',
  'g', 'g', 'b', 'r', 'o', 'o', 'v', 'v', 'g', 'b', 'b', 'b', 'r', 'o', 'b', 'o', 'v', 'b', 'g', 'b', 'o', 'o', 'b', 'g', 'r',
  'b', 'r', 'b', 'r', 'o', 'v', 'r', 'b', 'g', 'o', 'o', 'b', 'r', 'b', 'b', 'g', 'o', 'o', 'b', 'o', 'r', 'g', 'b', 'o', 'b',
  'r', 'r', 'v', 'b', 'r', 'g', 'v', 'b', 'o', 'o', 'b', 'r', 'o', 'r', 'g', 'o', 'o', 'r', 'o', 'o', 'v', 'r', 'o', 'b', 'b',
  'r', 'b', 'o', 'b', 'b', 'o', 'b', 'b', 'v', 'o', 'o', 'b', 'o', 'b', 'b', 'o', 'b', 'g', 'b', 'v', 'o', 'o', 'b', 'o', 'b',
  'b', 'o', 'r', 'o', 'g', 'r', 'b', 'g', 'o', 'o', 'o', 'o', 'b', 'b', 'b', 'b', 'b', 'g', 'o', 'b', 'b', 'o', 'r', 'g', 'g',
  'r', 'v', 'b', 'o', 'o', 'r', 'r', 'v', 'v', 'v', 'o', 'o', 'b', 'o', 'v', 'g', 'r', 'o', 'b', 'v', 'b', 'r', 'b', 'o', 'b',
  'v', 'v', 'g', 'o', 'b', 'b', 'v', 'o', 'b', 'v', 'r', 'v', 'b', 'b', 'r', 'r', 'g', 'b', 'o', 'o', 'g', 'v', 'b', 'o', 'o',
  'b', 'b', 'o', 'b', 'v', 'b', 'o', 'g', 'v', 'r', 'o', 'b', 'o', 'b', 'o', 'g', 'r', 'g', 'b', 'o', 'r', 'o', 'b', 'b', 'b',
  'b', 'r', 'o', 'b', 'r', 'b', 'b', 'b', 'o', 'o', 'g', 'r', 'b', 'r', 'g', 'o', 'b', 'r', 'o', 'r', 'b', 'g', 'b', 'v', 'v',
  'g', 'o', 'b', 'r', 'r', 'o', 'r', 'b', 'o', 'b', 'b', 'g', 'b', 'v', 'o', 'g', 'o', 'b', 'o', 'r', 'b', 'v', 'g', 'v', 'v',
  'b', 'b', 'b', 'v', 'o', 'r', 'g', 'r', 'r', 'o', 'r', 'b', 'o', 'r', 'o', 'b', 'b', 'o', 'b', 'o', 'r', 'b', 'b', 'b', 'o',
  'o', 'r', 'v', 'o', 'o', 'v', 'v', 'b', 'r', 'b', 'g', 'b', 'r', 'o', 'b', 'r', 'r', 'o', 'b', 'r', 'o', 'g', 'v', 'v', 'o',
  'o', 'r', 'r', 'o', 'b', 'o', 'o', 'b', 'r', 'r', 'b', 'r', 'r', 'g', 'r', 'g', 'v', 'v', 'r', 'r', 'v', 'b', 'v', 'r', 'o',
  'r', 'o', 'o', 'b', 'b', 'r', 'o', 'r', 'b', 'o', 'o', 'g', 'r', 'r', 'g', 'o', 'r', 'v', 'b', 'o', 'o', 'b', 'r', 'v', 'g',
  'b', 'o', 'b', 'b', 'v', 'b', 'g', 'v', 'v', 'b', 'r', 'v', 'o', 'o', 'o', 'b', 'o', 'o', 'v', 'r']

end Day02
