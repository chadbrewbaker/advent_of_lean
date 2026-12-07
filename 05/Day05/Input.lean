/-
Advent of Code 2026, Day 5: the input, kernel-checked.
AI-assisted (Claude), human review required.

05/input.txt is `[*8] [8] [oct] [/2] [*9] [1->9] [0->9] [bksp] [2]`; `05/run_day05.command` checks that
`render input` is that text.
-/
import Day05.Spec

namespace Day05

def input : List Button :=
  [.mul 8, .app ['8'], .oct, .div 2, .mul 9, .rep ['1'] ['9'], .rep ['0'] ['9'], .bksp, .app ['2']]

/-- A button as the input writes it. -/
def Button.render : Button → String
  | .app a => "[" ++ String.ofList a ++ "]"
  | .mul a => "[*" ++ toString a ++ "]"
  | .div a => "[/" ++ toString a ++ "]"
  | .rep a b => "[" ++ String.ofList a ++ "->" ++ String.ofList b ++ "]"
  | .oct => "[oct]"
  | .bksp => "[bksp]"

def render (bs : List Button) : String := " ".intercalate (bs.map Button.render)

theorem input_count : (reach input 3).length = 91 := by decide +kernel

theorem input_answer : answer input = 23672 := by decide +kernel

/-- Part 1: the sum of the distinct numbers reachable in at most three presses is 23672, for any
way of listing them without repeats. -/
theorem part1 (l : List Nat) (hl : l.Nodup) (hm : ∀ v, v ∈ l ↔ Reachable input 3 v) : l.sum = 23672 :=
  input_answer ▸ answer_spec input l hl hm

end Day05
