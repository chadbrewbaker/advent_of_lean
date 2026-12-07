/-
Advent of Code 2026, Day 7, part 1: a checkable certificate for the answer.
AI-assisted (Claude), human review required. Core Lean only; kernel-checked, standard axioms.

A certificate is a list of places `(name, p)`. Two Boolean checks make it pin every location:

* `sound`: each entry follows from one line of the instructions and the entries before it, so every entry
  is a true `Loc` (`sound_loc`).
* `closed`: every line whose inputs are in the certificate agrees with it: its subject is in the certificate,
  at the place the line gives. So anything `Loc` derives is already in the certificate (`closed_find`).

Together (`check_answer`): if the certificate places the SHOVEL at p, then `Answer ins p`. The C program
computes the same thing: lines applied forwards to a fixed point, then every line checked against it.
-/
import Day07.Spec

namespace Day07

/-- Places found, in the order they were found. -/
abbrev Cert := List (Nat × (Int × Int))

/-- The first place listed for n. -/
def find : Cert → Nat → Option (Int × Int)
  | [], _ => none
  | (m, p) :: c, n => if m = n then some p else find c n

theorem find_mem {n : Nat} {p : Int × Int} : ∀ {c : Cert}, find c n = some p → (n, p) ∈ c
  | [], h => by simp [find] at h
  | (m, q) :: c, h => by
      simp only [find] at h
      by_cases hm : m = n
      · rw [if_pos hm] at h
        cases h; subst hm; simp
      · rw [if_neg hm] at h
        exact List.mem_cons_of_mem _ (find_mem h)

/-- The line's rule gives place p, reading its inputs from c. -/
def holds (c : Cert) (p : Int × Int) : Rule → Bool
  | .pt x y => decide (p = (x, y))
  | .rel m dx dy => match find c m with
    | some q => decide (p = (q.1 + dx, q.2 + dy))
    | none => false
  | .mid a b => match find c a, find c b with
    | some qa, some qb => decide (2 * p.1 = qa.1 + qb.1) && decide (2 * p.2 = qa.2 + qb.2)
    | _, _ => false

theorem holds_loc {ins : Instrs} {c : Cert} {n : Nat} {p : Int × Int} {r : Rule}
    (hc : ∀ e ∈ c, Loc ins e.1 e.2) (hr : (n, r) ∈ ins) (h : holds c p r = true) : Loc ins n p := by
  cases r with
  | pt x y =>
    simp only [holds, decide_eq_true_eq] at h
    subst h; exact Loc.pt hr
  | rel m dx dy =>
    cases hq : find c m with
    | none => simp [holds, hq] at h
    | some q =>
      simp only [holds, hq, decide_eq_true_eq] at h
      subst h; exact Loc.rel hr (hc _ (find_mem hq))
  | mid a b =>
    cases ha : find c a with
    | none => simp [holds, ha] at h
    | some qa =>
      cases hb : find c b with
      | none => simp [holds, ha, hb] at h
      | some qb =>
        simp only [holds, ha, hb, Bool.and_eq_true, decide_eq_true_eq] at h
        exact Loc.mid hr (hc _ (find_mem ha)) (hc _ (find_mem hb)) h.1 h.2

/-- Some line for n gives p from the places in c. -/
def justified (ins : Instrs) (c : Cert) (n : Nat) (p : Int × Int) : Bool :=
  ins.any fun e => decide (e.1 = n) && holds c p e.2

/-- Each entry of the second list is justified by the entries before it (`known`, newest first). -/
def sound (ins : Instrs) : Cert → Cert → Bool
  | _, [] => true
  | known, (n, p) :: rest => justified ins known n p && sound ins ((n, p) :: known) rest

theorem sound_loc {ins : Instrs} : ∀ {known c : Cert}, sound ins known c = true →
    (∀ e ∈ known, Loc ins e.1 e.2) → ∀ e ∈ c, Loc ins e.1 e.2
  | _, [], _, _, e, he => by simp at he
  | known, (n, p) :: rest, h, hk, e, he => by
    simp only [sound, Bool.and_eq_true] at h
    have hnp : Loc ins n p := by
      have h1 := h.1
      simp only [justified, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨m, r⟩, hmem, hm, hh⟩ := h1
      have hm' : m = n := hm
      subst hm'
      exact holds_loc hk hmem hh
    have hall : ∀ e ∈ (n, p) :: known, Loc ins e.1 e.2 := by
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hnp
      · exact hk e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hnp
    · exact sound_loc h.2 hall e he

/-- The inputs of a rule are all in c. -/
def depsKnown (c : Cert) : Rule → Bool
  | .pt _ _ => true
  | .rel m _ _ => (find c m).isSome
  | .mid a b => (find c a).isSome && (find c b).isSome

/-- Every line whose inputs are in c has its subject in c, at the place the line gives. -/
def closed (ins : Instrs) (c : Cert) : Bool :=
  ins.all fun e => !depsKnown c e.2 || match find c e.1 with
    | some p => holds c p e.2
    | none => false

theorem closed_at {ins : Instrs} {c : Cert} {n : Nat} {r : Rule} (h : closed ins c = true)
    (hr : (n, r) ∈ ins) (hd : depsKnown c r = true) : ∃ p, find c n = some p ∧ holds c p r = true := by
  simp only [closed, List.all_eq_true] at h
  have h1 := h _ hr
  simp only [hd, Bool.not_true, Bool.false_or] at h1
  cases hf : find c n with
  | none => simp [hf] at h1
  | some p => simp only [hf] at h1; exact ⟨p, rfl, h1⟩

theorem closed_find {ins : Instrs} {c : Cert} (h : closed ins c = true) :
    ∀ {n : Nat} {p : Int × Int}, Loc ins n p → find c n = some p := by
  intro n p hl
  induction hl with
  | pt hr =>
    obtain ⟨q, hq, hh⟩ := closed_at h hr rfl
    simp only [holds, decide_eq_true_eq] at hh
    rw [hq, hh]
  | rel hr _ ih =>
    obtain ⟨q, hq, hh⟩ := closed_at h hr (by simp [depsKnown, ih])
    simp only [holds, ih, decide_eq_true_eq] at hh
    rw [hq, hh]
  | mid hr _ _ h1 h2 iha ihb =>
    obtain ⟨q, hq, hh⟩ := closed_at h hr (by simp [depsKnown, iha, ihb])
    simp only [holds, iha, ihb, Bool.and_eq_true, decide_eq_true_eq] at hh
    rw [hq]
    exact congrArg some (Prod.ext (by omega) (by omega))

/-- A sound, closed certificate that places the SHOVEL answers the puzzle. -/
theorem check_answer {ins : Instrs} {c : Cert} {p : Int × Int}
    (hs : sound ins [] c = true) (hc : closed ins c = true) (hf : find c shovel = some p) :
    Answer ins p := by
  have hp : Loc ins shovel p := sound_loc hs (by simp) _ (find_mem hf)
  refine ⟨hp, fun q hq => ?_⟩
  have h := closed_find hc hq
  rw [hf] at h
  exact (Option.some.inj h).symm

end Day07
