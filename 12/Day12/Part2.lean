/-
Day 12, part 2: the last star. AI-assisted (Claude), human review required.

Part 2 asks no new question. The receiving department has plenty of Christmas magic; you only have to
deliver everything else, that is, every other star of the calendar: both parts of days 1 to 11 and part 1
of day 12. So the spec is a checklist: the last star is earned when each of those 23 stars is present with
an answer.

`stars` records the answers as given in each day's README. Each day's own library proves (or its C program
computes) its answer; this file does not import them, so here the answers are data, and the theorem says
that the list is complete, not that its entries are right.
-/
namespace Day12

/-- One star: the day, the part (1 or 2), and its answer as text. -/
structure Star where
  day : Nat
  part : Nat
  answer : String
  deriving Repr, DecidableEq

/-- The stars to deliver before the last one: days 1-11 both parts, then day 12 part 1. -/
def needed : List (Nat × Nat) :=
  (List.range 11).flatMap (fun d => [(d + 1, 1), (d + 1, 2)]) ++ [(12, 1)]

/-- The last star is earned when every needed star is there, with an answer. -/
def Delivered (earned : List Star) : Prop :=
  ∀ p ∈ needed, ∃ s ∈ earned, s.day = p.1 ∧ s.part = p.2 ∧ s.answer ≠ ""

instance (earned : List Star) : Decidable (Delivered earned) := by
  unfold Delivered; exact inferInstance

theorem needed_length : needed.length = 23 := by decide

/-- The answers, as in each day's README (and `12/stars.txt`). -/
def stars : List Star := [
  ⟨1, 1, "51261734"⟩, ⟨1, 2, "317759715"⟩,
  ⟨2, 1, "3690"⟩, ⟨2, 2, "6115"⟩,
  ⟨3, 1, "314"⟩, ⟨3, 2, "1596"⟩,
  ⟨4, 1, "8001"⟩, ⟨4, 2, "1597"⟩,
  ⟨5, 1, "23672"⟩, ⟨5, 2, "40676585"⟩,
  ⟨6, 1, "943"⟩, ⟨6, 2, "43,58"⟩,
  ⟨7, 1, "17845,13930"⟩, ⟨7, 2, "11957,19491"⟩,
  ⟨8, 1, "dqgcpfcbfqgcbvdq"⟩, ⟨8, 2, "pfvdqgbcpfvdqqfb"⟩,
  ⟨9, 1, "7917554176"⟩, ⟨9, 2, "8650695882"⟩,
  ⟨10, 1, "37021630464"⟩, ⟨10, 2, "677055600"⟩,
  ⟨11, 1, "22731085"⟩, ⟨11, 2, "143417555920076"⟩,
  ⟨12, 1, "999931864271214"⟩]

/-- Part 2: every other star is delivered, so the last one is earned. -/
theorem part2 : Delivered stars := by decide +kernel

/-- And one fewer would not do: without day 12 part 1 the list is not complete. -/
theorem part2_needs_part1 : ¬ Delivered (stars.filter (fun s => !(s.day = 12 && s.part = 1))) := by
  decide +kernel

end Day12
