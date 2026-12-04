/-
Memory safety of emitted assembly: a small verified checker.
AI-assisted (Claude), human review required.

`asmsafe.py` (outside this repo: ~/agent/coreutils/smt_solvers/_incoming/asmsafe_day02) lifts a function's assembly (as the compiler emitted it) to the language
below: straight-line pieces between cut points (the entry, loop heads, the exit), each a list of
instructions over integer variables (the registers, plus a few ghost variables for the entry values
and for the lanes a mask register can select). It then infers, with no annotations, an invariant at
every cut point, and writes both out as Lean terms. This file proves, once, that if every piece's
verification condition holds then no run ever makes a memory access outside the allowed regions
(`sound`). The conditions are linear integer arithmetic, closed by `omega`
(`02/Day02/Safety/*.lean`, generated, one file per kernel).

Trusted: the lifting of each assembly instruction to these instructions (asmsafe.py). Not trusted:
the invariants, which the checker below re-verifies.

* `Lin`, `Cond`, `Ins`, `Seg`, `Prog` : the language. `check` instructions are obligations (no
  wraparound, value ranges, a callee's precondition); `access r a l` reads or writes bytes
  `[a, a + l)`, which must lie in region `r` (`l ≤ 0` means no access, for an empty mask).
* `Run`, `Wrong`, `Reach`, `Safe` : the semantics. A run goes wrong at an access outside its
  region or at a failed obligation; `Safe` says no reachable piece can go wrong.
* `wp_sound`, `sound` : the verification conditions imply `Safe`.
-/
namespace Day02.Safety

/-- Values of the variables. -/
abbrev State := Nat → Int

def State.set (s : State) (v : Nat) (x : Int) : State := fun w => if w = v then x else s w

/-- `c + Σ k · s v`. -/
structure Lin where
  c : Int
  ts : List (Int × Nat)
deriving DecidableEq

def Lin.eval (e : Lin) (s : State) : Int := e.c + (e.ts.map fun t => t.1 * s t.2).sum

inductive Rel | le | lt | eq | ne | dvd
deriving DecidableEq

/-- `a rel b`; for `dvd`, `b` is a constant `k` and the condition is `k ∣ a`. -/
structure Cond where
  rel : Rel
  a : Lin
  b : Lin
deriving DecidableEq

def Cond.eval (k : Cond) (s : State) : Prop :=
  match k.rel with
  | .le => k.a.eval s ≤ k.b.eval s
  | .lt => k.a.eval s < k.b.eval s
  | .eq => k.a.eval s = k.b.eval s
  | .ne => k.a.eval s ≠ k.b.eval s
  | .dvd => k.b.c ∣ k.a.eval s

def conds (ks : List Cond) (s : State) : Prop := ∀ k ∈ ks, k.eval s

inductive Ins
  | set (v : Nat) (e : Lin)
  | havoc (v : Nat)
  | assume (k : Cond)
  | check (k : Cond)
  | access (r : Nat) (a l : Lin)

/-- A region: bytes `[base, base + size)`. -/
structure Region where
  base : Lin
  size : Lin

def inRegion (R : List Region) (r : Nat) (a l : Int) (s : State) : Prop :=
  l ≤ 0 ∨ ∃ g ∈ R[r]?, g.base.eval s ≤ a ∧ a + l ≤ g.base.eval s + g.size.eval s

/-- A piece of code from cut point `src` to cut point `dst`. -/
structure Seg where
  src : Nat
  dst : Nat
  body : List Ins

structure Prog where
  regions : List Region
  pre : List Cond          -- the function's contract, at cut point 0
  segs : List Seg

/-! ### Semantics -/

inductive Run (R : List Region) : List Ins → State → State → Prop
  | nil (s) : Run R [] s s
  | set {v e t s s'} : Run R t (s.set v (e.eval s)) s' → Run R (.set v e :: t) s s'
  | havoc {v t s s'} (x : Int) : Run R t (s.set v x) s' → Run R (.havoc v :: t) s s'
  | assume {k t s s'} : k.eval s → Run R t s s' → Run R (.assume k :: t) s s'
  | check {k t s s'} : Run R t s s' → Run R (.check k :: t) s s'
  | access {r a l t s s'} : Run R t s s' → Run R (.access r a l :: t) s s'

inductive Wrong (R : List Region) : List Ins → State → Prop
  | set {v e t s} : Wrong R t (s.set v (e.eval s)) → Wrong R (.set v e :: t) s
  | havoc {v t s} (x : Int) : Wrong R t (s.set v x) → Wrong R (.havoc v :: t) s
  | assume {k t s} : k.eval s → Wrong R t s → Wrong R (.assume k :: t) s
  | checkFail {k t s} : ¬ k.eval s → Wrong R (.check k :: t) s
  | check {k t s} : Wrong R t s → Wrong R (.check k :: t) s
  | accessFail {r a l t s} : ¬ inRegion R r (a.eval s) (l.eval s) s → Wrong R (.access r a l :: t) s
  | access {r a l t s} : Wrong R t s → Wrong R (.access r a l :: t) s

/-- States that can be at a cut point. -/
inductive Reach (P : Prog) : Nat → State → Prop
  | entry {s} : conds P.pre s → Reach P 0 s
  | step {g s s'} : g ∈ P.segs → Reach P g.src s → Run P.regions g.body s s' → Reach P g.dst s'

def Safe (P : Prog) : Prop :=
  ∀ g ∈ P.segs, ∀ s, Reach P g.src s → ¬ Wrong P.regions g.body s

/-! ### Verification conditions -/

def wp (R : List Region) : List Ins → (State → Prop) → State → Prop
  | [], Q, s => Q s
  | .set v e :: t, Q, s => wp R t Q (s.set v (e.eval s))
  | .havoc v :: t, Q, s => ∀ x, wp R t Q (s.set v x)
  | .assume k :: t, Q, s => k.eval s → wp R t Q s
  | .check k :: t, Q, s => k.eval s ∧ wp R t Q s
  | .access r a l :: t, Q, s => inRegion R r (a.eval s) (l.eval s) s ∧ wp R t Q s

theorem wp_sound (R : List Region) : ∀ (b : List Ins) (Q : State → Prop) (s : State),
    wp R b Q s → (∀ s', Run R b s s' → Q s') ∧ ¬ Wrong R b s
  | [], Q, s, h => ⟨fun s' hr => by cases hr; exact h, fun hw => by cases hw⟩
  | .set v e :: t, Q, s, h => by
    have ih := wp_sound R t Q _ h
    exact ⟨fun s' hr => by cases hr with | set hr => exact ih.1 s' hr,
      fun hw => by cases hw with | set hw => exact ih.2 hw⟩
  | .havoc v :: t, Q, s, h => by
    refine ⟨fun s' hr => ?_, fun hw => ?_⟩
    · cases hr with | havoc x hr => exact (wp_sound R t Q _ (h x)).1 s' hr
    · cases hw with | havoc x hw => exact (wp_sound R t Q _ (h x)).2 hw
  | .assume k :: t, Q, s, h => by
    refine ⟨fun s' hr => ?_, fun hw => ?_⟩
    · cases hr with | assume hk hr => exact (wp_sound R t Q _ (h hk)).1 s' hr
    · cases hw with | assume hk hw => exact (wp_sound R t Q _ (h hk)).2 hw
  | .check k :: t, Q, s, h => by
    have ih := wp_sound R t Q _ h.2
    refine ⟨fun s' hr => ?_, fun hw => ?_⟩
    · cases hr with | check hr => exact ih.1 s' hr
    · cases hw with
      | checkFail hk => exact hk h.1
      | check hw => exact ih.2 hw
  | .access r a l :: t, Q, s, h => by
    have ih := wp_sound R t Q _ h.2
    refine ⟨fun s' hr => ?_, fun hw => ?_⟩
    · cases hr with | access hr => exact ih.1 s' hr
    · cases hw with
      | accessFail hk => exact hk h.1
      | access hw => exact ih.2 hw

/-- The invariant at a cut point, from the inferred list (missing cut points: no constraint). -/
def invAt (I : List (Nat × List Cond)) (c : Nat) (s : State) : Prop :=
  ∀ e ∈ I, e.1 = c → conds e.2 s

/-- What `asmsafe.py`'s certificate must satisfy: the contract gives the entry invariant, and each
piece keeps the invariants and makes only allowed accesses. -/
def Certified (P : Prog) (I : List (Nat × List Cond)) : Prop :=
  (∀ s, conds P.pre s → invAt I 0 s) ∧
  (∀ g ∈ P.segs, ∀ s, invAt I g.src s → wp P.regions g.body (invAt I g.dst) s)

theorem reach_inv (P : Prog) (I : List (Nat × List Cond)) (hc : Certified P I) :
    ∀ c s, Reach P c s → invAt I c s := by
  intro c s h
  induction h with
  | entry hp => exact hc.1 _ hp
  | step hg _ hr ih => exact (wp_sound _ _ _ _ (hc.2 _ hg _ ih)).1 _ hr

/-- The checker is sound: a certified program never accesses memory outside its regions. -/
theorem sound (P : Prog) (I : List (Nat × List Cond)) (hc : Certified P I) : Safe P := by
  intro g hg s hr
  exact (wp_sound _ _ _ _ (hc.2 g hg s (reach_inv P I hc _ _ hr))).2

/-! ### Helpers for the generated certificates

A piece's verification condition only needs the facts at its start that its proof uses, and it
only has to establish the facts listed for its end. These lemmas connect such a smaller condition
to the one `Certified` asks for. -/

theorem wp_mono (R : List Region) : ∀ (b : List Ins) {Q Q' : State → Prop},
    (∀ s, Q s → Q' s) → ∀ s, wp R b Q s → wp R b Q' s
  | [], _, _, hq, s, h => hq s h
  | .set _ _ :: t, _, _, hq, _, h => wp_mono R t hq _ h
  | .havoc _ :: t, _, _, hq, _, h => fun x => wp_mono R t hq _ (h x)
  | .assume _ :: t, _, _, hq, _, h => fun hk => wp_mono R t hq _ (h hk)
  | .check _ :: t, _, _, hq, _, h => ⟨h.1, wp_mono R t hq _ h.2⟩
  | .access _ _ _ :: t, _, _, hq, _, h => ⟨h.1, wp_mono R t hq _ h.2⟩

theorem conds_sublist {l₁ l₂ : List Cond} (hs : l₁.Sublist l₂) {s : State} (h : conds l₂ s) :
    conds l₁ s := fun k hk => h k (hs.subset hk)

theorem conds_of_invAt {I : List (Nat × List Cond)} {c : Nat} {l : List Cond} (hm : (c, l) ∈ I)
    {s : State} (h : invAt I c s) : conds l s := h _ hm rfl

theorem invAt_of_conds {I : List (Nat × List Cond)} {c : Nat} {l : List Cond}
    (hu : ∀ e ∈ I, e.1 = c → e.2 = l) {s : State} (h : conds l s) : invAt I c s :=
  fun e he hc => hu e he hc ▸ h

end Day02.Safety
