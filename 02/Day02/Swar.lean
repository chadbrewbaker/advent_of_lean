/-
Day 2: the arithmetic of the integer-register half of v4 (`02/perf/day02_fast.c`, `solve_v4`):
eight letters per 64-bit register. AI-assisted (Claude), human review required.

* `rotK k`        : the cycle numbered from color index (6 − k) % 6: `rotK 5` is `Fast.rot`
                    (orange first), `rotK 4` is `Fast3.rotY` (yellow first), `rotK 3` is green first.
                    `move_rotK` and `foldK_inv` give part 1 for every numbering at once, from any
                    start: distance + start + 6 · laps₀ = 6 · laps + rot(end).
* `distance_append`: the distance over l₁ ++ l₂ is the distance over l₁ plus the distance over l₂
                    from where l₁ ended, so v4 can count its two regions with different numberings.
* `swmap`         : the byte map (x + 23) &&& 0x6C found by `superopt/swar.py` (outside this repo): r o y g b v
                    become 8 4 0 108 104 12, below 128 and decreasing in the green-first numbering
                    (`swmap_ge_iff`).
* `pack`, `pack_sub`, `pack_digit`, `lap_bit` : eight bytes in a word (little-endian). If every
                    byte of A and B is below 128, (A + 0x80…80) − B has byte i equal to
                    a_i + 128 − b_i (no borrow crosses a byte), and its bit 7 is [b_i ≤ a_i]: one
                    add and one subtract compare all eight letters with their predecessors.
-/
import Day02.Fast3

namespace Day02

/-! ### Every numbering of the cycle -/

/-- Color index `a` numbered around the cycle from index (6 − k) % 6. -/
def rotK (k a : Nat) : Nat := (a + k) % 6 + 1

example : (List.range 6).map (rotK 5) = (List.range 6).map rotN := by decide
example : (List.range 6).map (rotK 4) = (List.range 6).map rotYN := by decide

theorem move_rotK (k : Nat) {a : Nat} (ha : a < 6) (c : Color) :
    (c.idx + 5 - a) % 6 + 1 + rotK k a = rotK k c.idx + 6 * (if rotK k c.idx ≤ rotK k a then 1 else 0) := by
  have := c.idx_lt
  unfold rotK
  split <;> omega

/-- Laps counted in the numbering `rotK k`, and where the robot is. -/
structure StK where
  prev : Nat
  laps : Nat

def StK.step (k : Nat) (s : StK) (c : Color) : StK :=
  ⟨rotK k c.idx, s.laps + (if rotK k c.idx ≤ s.prev then 1 else 0)⟩

theorem foldK_inv (k : Nat) : ∀ (prog : List Color) (a : Nat) (s : StK), a < 6 →
    s.prev = rotK k a →
    distance a prog + s.prev + 6 * s.laps =
      6 * (prog.foldl (StK.step k) s).laps + (prog.foldl (StK.step k) s).prev
  | [], _, _, _, _ => by simp only [List.foldl_nil, distance]; omega
  | c :: cs, a, s, ha, hp => by
    have ih := foldK_inv k cs c.idx (StK.step k s c) c.idx_lt rfl
    have hd := distance_cons ha c cs
    have hmv := move_rotK k ha c
    simp only [List.foldl_cons, StK.step] at ih ⊢
    rw [hd, hp]
    rw [hp] at ih
    omega

/-- The distance over two pieces. -/
theorem distance_append : ∀ (l₁ l₂ : List Color) (a : Nat), a < 6 →
    distance a (l₁ ++ l₂) = distance a l₁ + distance (lastIdx a l₁) l₂
  | [], _, _, _ => by simp [distance, lastIdx]
  | c :: cs, l₂, a, ha => by
    simp only [List.cons_append]
    rw [distance_cons ha, distance_cons ha, distance_append cs l₂ c.idx c.idx_lt]
    simp only [lastIdx]
    omega

theorem lastIdx_lt : ∀ (l : List Color) (a : Nat), a < 6 → lastIdx a l < 6
  | [], _, h => h
  | c :: cs, _, _ => lastIdx_lt cs c.idx c.idx_lt

/-- v4's two regions: the first counted green first from red, the rest yellow first from where
the first ended. -/
theorem answer_two_regions (l₁ l₂ : List Color) :
    answer (l₁ ++ l₂) + rotK 3 0 + rotK 4 (lastIdx 0 l₁) =
      (6 * (l₁.foldl (StK.step 3) ⟨rotK 3 0, 0⟩).laps + (l₁.foldl (StK.step 3) ⟨rotK 3 0, 0⟩).prev) +
      (6 * (l₂.foldl (StK.step 4) ⟨rotK 4 (lastIdx 0 l₁), 0⟩).laps +
        (l₂.foldl (StK.step 4) ⟨rotK 4 (lastIdx 0 l₁), 0⟩).prev) := by
  have h1 := foldK_inv 3 l₁ 0 ⟨rotK 3 0, 0⟩ (by decide) rfl
  have h2 := foldK_inv 4 l₂ (lastIdx 0 l₁) ⟨rotK 4 (lastIdx 0 l₁), 0⟩ (lastIdx_lt l₁ 0 (by decide)) rfl
  have hs := distance_append l₁ l₂ 0 (by decide)
  unfold answer
  simp only at h1 h2
  omega

/-! ### The byte map -/

/-- v4's byte map: add 23 (no letter overflows a byte), then and 0x6C. -/
def swmap (c : Color) : Nat := (c.byte + 23) &&& 108

example : [Color.r, .o, .y, .g, .b, .v].map swmap = [8, 4, 0, 108, 104, 12] := by decide

theorem swmap_lt (c : Color) : swmap c < 128 := by cases c <;> decide

theorem byte_add_no_carry (c : Color) : c.byte + 23 < 256 := by cases c <;> decide

/-- Larger value means earlier in the green-first numbering (g 1, b 2, v 3, r 4, o 5, y 6). -/
theorem swmap_ge_iff (c d : Color) : swmap d ≤ swmap c ↔ rotK 3 c.idx ≤ rotK 3 d.idx := by
  cases c <;> cases d <;> decide

/-! ### Eight bytes in a word -/

/-- Little-endian: the first byte is the lowest. -/
def pack : List Nat → Nat
  | [] => 0
  | d :: ds => d + 256 * pack ds

/-- The addition behind the no-borrow subtraction. -/
theorem pack_add : ∀ (as bs : List Nat), as.length = bs.length → (∀ b ∈ bs, b < 128) →
    pack (List.zipWith (fun a b => a + 128 - b) as bs) + pack bs =
      pack as + pack (List.replicate as.length 128)
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, hb => by
    have ih := pack_add as bs (by simpa using hl) (fun x hx => hb x (by simp [hx]))
    have h0 : b < 128 := hb b (by simp)
    simp only [List.zipWith_cons_cons, List.length_cons, List.replicate_succ, pack]
    omega
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- No borrow crosses a byte: with every byte of B below 128, (A + 0x80…80) − B is the word of the
bytes a_i + 128 − b_i. -/
theorem pack_sub (as bs : List Nat) (hl : as.length = bs.length) (hb : ∀ b ∈ bs, b < 128) :
    pack as + pack (List.replicate as.length 128) - pack bs =
      pack (List.zipWith (fun a b => a + 128 - b) as bs) := by
  have := pack_add as bs hl hb
  omega

/-- Byte i of a word whose bytes are all below 256. -/
theorem pack_digit : ∀ (ds : List Nat) (i : Nat), (∀ d ∈ ds, d < 256) →
    pack ds / 256 ^ i % 256 = ds.getD i 0
  | [], i, _ => by simp [pack]
  | d :: ds, 0, h => by
    have := h d (by simp)
    simp only [pack, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
    omega
  | d :: ds, i + 1, h => by
    have hd := h d (by simp)
    have ih := pack_digit ds i (fun x hx => h x (by simp [hx]))
    simp only [pack, List.getD_cons_succ]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ i) 256, ← Nat.div_div_eq_div_mul]
    rw [show (d + 256 * pack ds) / 256 = pack ds by omega]
    exact ih

/-- Bit 7 of a byte a + 128 − b (a, b below 128) is the lap bit [b ≤ a]. -/
theorem lap_bit (a b : Nat) (ha : a < 128) (hb : b < 128) :
    (a + 128 - b) / 128 % 2 = if b ≤ a then 1 else 0 := by
  split <;> omega

/-- The bytes a_i + 128 − b_i are below 256. -/
theorem zipWith_lt (as bs : List Nat) (ha : ∀ a ∈ as, a < 128) :
    ∀ d ∈ List.zipWith (fun a b => a + 128 - b) as bs, d < 256 := by
  intro d hd
  rw [List.mem_iff_getElem] at hd
  obtain ⟨i, hi, rfl⟩ := hd
  simp only [List.getElem_zipWith]
  have hi' : i < as.length := by simp [List.length_zipWith] at hi; omega
  have := ha (as[i]'hi') (List.getElem_mem _)
  omega

end Day02
