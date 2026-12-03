/-
Day 1, trick 6: packed keys and the compare-exchange insert used by `day01_tricks.c`
(`ins_top`, `ins_bot`, `select3`, `scan_packed`). AI-assisted (Claude), human review required.

* `topKey c v = c·1024 + (1023 − v)`: one number whose order is "larger count first, then smaller
  ID" (`topKey_lt_iff`), the tie rule of `ins` in `Day01.Fast` and in the C reference; the ID and
  the count decode back (`topKey_id`, `topKey_count`).
* `botKey`: `(c − 1)·1024 + v` for a present ID, a key above every present key for an absent one;
  equal to what the C code computes with 32-bit wrap-around (`botKey_wrap`), ordered "smaller
  count first, then smaller ID" (`botKey_lt_iff`), absent keys ≥ 2²² (`botKey_absent`,
  `botKey_present`).
* `net` (three compare-exchanges, 8 instructions in C) equals `insK`, the strict-comparison
  insert, on any sorted triple (`net_eq_insK`), and keeps the triple sorted (`net_sorted`);
  `netMin` / `insKMin` are the same for the bottom three.
-/
namespace Day01.Pack

/-! ### Keys -/

def topKey (c v : Nat) : Nat := c * 1024 + (1023 - v)

theorem topKey_lt_iff {c₁ v₁ c₂ v₂ : Nat} (h₁ : v₁ < 1024) (h₂ : v₂ < 1024) :
    topKey c₂ v₂ < topKey c₁ v₁ ↔ c₂ < c₁ ∨ (c₂ = c₁ ∧ v₁ < v₂) := by
  unfold topKey; omega

theorem topKey_id {c v : Nat} (h : v < 1024) : 1023 - topKey c v % 1024 = v := by
  unfold topKey; omega

theorem topKey_count {c v : Nat} (h : v < 1024) : topKey c v / 1024 = c := by
  unfold topKey; omega

/-- distinct (count, ID) pairs have distinct keys, so "keys below g" excludes exactly the taken ones -/
theorem topKey_inj {c₁ v₁ c₂ v₂ : Nat} (h₁ : v₁ < 1024) (h₂ : v₂ < 1024)
    (h : topKey c₁ v₁ = topKey c₂ v₂) : c₁ = c₂ ∧ v₁ = v₂ := by
  unfold topKey at h; omega

/-- the C computation `(c << 10) + 1023 - v` in 32 bits does not wrap for counts below 2²² -/
theorem topKey_fits {c v : Nat} (hc : c < 2 ^ 22) (h : v < 1024) : topKey c v < 2 ^ 32 := by
  unfold topKey; omega

def botKey (c v : Nat) : Nat := if c = 0 then 2 ^ 32 - 1024 + v else (c - 1) * 1024 + v

theorem botKey_wrap {c v : Nat} (hc : c < 4096) (h : v < 1024) :
    (c * 1024 + v + (2 ^ 32 - 1024)) % 2 ^ 32 = botKey c v := by
  unfold botKey; split <;> omega

theorem botKey_present {c v : Nat} (hc0 : c ≠ 0) (hc : c ≤ 4096) (h : v < 1024) :
    botKey c v < 2 ^ 22 := by
  unfold botKey; simp [hc0]; omega

theorem botKey_absent {v : Nat} : 2 ^ 22 ≤ botKey 0 v := by
  unfold botKey; simp; omega

theorem botKey_lt_iff {c₁ v₁ c₂ v₂ : Nat} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (h₁ : v₁ < 1024) (h₂ : v₂ < 1024) :
    botKey c₁ v₁ < botKey c₂ v₂ ↔ c₁ < c₂ ∨ (c₁ = c₂ ∧ v₁ < v₂) := by
  unfold botKey; simp [hc₁, hc₂]; omega

theorem botKey_id {c v : Nat} (hc0 : c ≠ 0) (h : v < 1024) : botKey c v % 1024 = v := by
  unfold botKey; simp [hc0]; omega

/-! ### The insert -/

/-- the strict-comparison insert of `ins`, on keys: slots `a ≥ b ≥ c` -/
def insK (a b c x : Nat) : Nat × Nat × Nat :=
  if x > a then (x, a, b) else if x > b then (a, x, b) else if x > c then (a, b, x) else (a, b, c)

/-- `ins_top` in `day01_tricks.c`: three compare-exchanges -/
def net (a b c x : Nat) : Nat × Nat × Nat :=
  (max x a, max (min x a) b, max (min (min x a) b) c)

theorem net_eq_insK (a b c x : Nat) (hab : b ≤ a) (hbc : c ≤ b) : net a b c x = insK a b c x := by
  unfold net insK
  rcases Nat.lt_or_ge a x with h1 | h1
  · have e1 : max x a = x := by omega
    have e2 : min x a = a := by omega
    have e3 : max a b = a := by omega
    have e4 : min a b = b := by omega
    have e5 : max b c = b := by omega
    simp [h1, e1, e2, e3, e4, e5]
  · rcases Nat.lt_or_ge b x with h2 | h2
    · have e1 : max x a = a := by omega
      have e2 : min x a = x := by omega
      have e3 : max x b = x := by omega
      have e4 : min x b = b := by omega
      have e5 : max b c = b := by omega
      simp [Nat.not_lt.mpr h1, h2, e1, e2, e3, e4, e5]
    · rcases Nat.lt_or_ge c x with h3 | h3
      · have e1 : max x a = a := by omega
        have e2 : min x a = x := by omega
        have e3 : max x b = b := by omega
        have e4 : min x b = x := by omega
        have e5 : max x c = x := by omega
        simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, h3, e1, e2, e3, e4, e5]
      · have e1 : max x a = a := by omega
        have e2 : min x a = x := by omega
        have e3 : max x b = b := by omega
        have e4 : min x b = x := by omega
        have e5 : max x c = c := by omega
        simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, Nat.not_lt.mpr h3, e1, e2, e3, e4, e5]

theorem net_sorted (a b c x : Nat) (hab : b ≤ a) (hbc : c ≤ b) :
    (net a b c x).2.1 ≤ (net a b c x).1 ∧ (net a b c x).2.2 ≤ (net a b c x).2.1 := by
  unfold net; simp only; omega

/-- the bottom three: slots `a ≤ b ≤ c`, smallest keys kept -/
def insKMin (a b c x : Nat) : Nat × Nat × Nat :=
  if x < a then (x, a, b) else if x < b then (a, x, b) else if x < c then (a, b, x) else (a, b, c)

/-- `ins_bot` in `day01_tricks.c` -/
def netMin (a b c x : Nat) : Nat × Nat × Nat :=
  (min x a, min (max x a) b, min (max (max x a) b) c)

theorem netMin_eq_insKMin (a b c x : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    netMin a b c x = insKMin a b c x := by
  unfold netMin insKMin
  rcases Nat.lt_or_ge x a with h1 | h1
  · have e1 : min x a = x := by omega
    have e2 : max x a = a := by omega
    have e3 : min a b = a := by omega
    have e4 : max a b = b := by omega
    have e5 : min b c = b := by omega
    simp [h1, e1, e2, e3, e4, e5]
  · rcases Nat.lt_or_ge x b with h2 | h2
    · have e1 : min x a = a := by omega
      have e2 : max x a = x := by omega
      have e3 : min x b = x := by omega
      have e4 : max x b = b := by omega
      have e5 : min b c = b := by omega
      simp [Nat.not_lt.mpr h1, h2, e1, e2, e3, e4, e5]
    · rcases Nat.lt_or_ge x c with h3 | h3
      · have e1 : min x a = a := by omega
        have e2 : max x a = x := by omega
        have e3 : min x b = b := by omega
        have e4 : max x b = x := by omega
        have e5 : min x c = x := by omega
        simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, h3, e1, e2, e3, e4, e5]
      · have e1 : min x a = a := by omega
        have e2 : max x a = x := by omega
        have e3 : min x b = b := by omega
        have e4 : max x b = x := by omega
        have e5 : min x c = c := by omega
        simp [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, Nat.not_lt.mpr h3, e1, e2, e3, e4, e5]

end Day01.Pack
