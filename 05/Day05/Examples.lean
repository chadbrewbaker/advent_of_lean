/-
Advent of Code 2026, Day 5: the puzzle's example, kernel-checked.
AI-assisted (Claude), human review required.
-/
import Day05.Spec

namespace Day05

/-- [9] [*9] [/2] [1->9] [oct] [bksp] -/
def ex : List Button := [.app ['9'], .mul 9, .div 2, .rep ['1'] ['9'], .oct, .bksp]

/-- The button behaviours the puzzle text shows. -/
theorem ex_buttons :
    press 3 (.app ['3']) = 33 ∧ press 0 (.app ['3']) = 3 ∧ press 0 (.mul 11) = 0 ∧ press 123 (.mul 11) = 1353 ∧
    press 118 (.div 7) = 16 ∧ press 16 (.div 7) = 2 ∧ press 101 (.rep ['1'] ['8']) = 808 ∧
    press 0 (.rep ['0'] ['8']) = 8 ∧ press 123 .oct = 173 ∧ press 173 .oct = 255 ∧ press 26 .bksp = 2 ∧
    press 2 .bksp = 0 ∧ press 0 .bksp = 0 := by decide

/-- Exactly the 22 numbers the puzzle lists. -/
def exList : List Nat := [0, 1, 2, 4, 5, 8, 9, 11, 13, 36, 40, 49, 81, 89, 99, 119, 121, 143, 729, 819, 891, 999]

theorem ex_reach_lists : (reach ex 3).length = 22 ∧ (reach ex 3).all (· ∈ exList) ∧ exList.all (· ∈ reach ex 3) := by
  decide +kernel

theorem ex_reach (v : Nat) : Reachable ex 3 v ↔ v ∈ exList := by
  rw [← mem_reach]
  obtain ⟨_, h1, h2⟩ := ex_reach_lists
  simp only [List.all_eq_true, decide_eq_true_eq] at h1 h2
  exact ⟨h1 v, h2 v⟩

theorem ex_answer : answer ex = 4268 := by decide +kernel

/-- A few of the puzzle's methods, run press by press. -/
theorem ex_methods : run [.app ['9'], .oct, .bksp] = 1 ∧ run [.app ['9'], .mul 9, .rep ['1'] ['9']] = 89 ∧
    run [.app ['9'], .oct, .app ['9']] = 119 ∧ run [.app ['9'], .app ['9'], .oct] = 143 := by decide

end Day05
