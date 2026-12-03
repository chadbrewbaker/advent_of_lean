/-
Day 1, runs 6–8: facts behind the candidate-block selection of `day01_tricks.c` (v35–v50).
AI-assisted (Claude), human review required. Kernel-checked, standard axioms only.

* Overflow tests for byte counters
  - `sum_mod_eq`   (v35–v49): the window holds c mod 256; its total equals the number of
                    records exactly when every count is below 256.
  - `bias_check`   (v50): counters start at 255, so they hold s = (c − 1) mod 256. With σ the
                    signed value of a byte, Σ σ(s) = R − N − 256·K (`bias_sum`), K counting the
                    counters at 129 or more; so Σ σ(s) = R − N exactly when every count is ≤ 128.
  - `sgn8_biased_small`, `biased_present`, `biased_lt_absent`: below 129 the signed byte is
                    c − 1 (signed max = max count − 1, absent = −1 is the least), and the unsigned
                    byte is c − 1 for present IDs and 255 for absent ones (unsigned min = min
                    present count − 1, absent the largest).
* Candidate blocks
  - `top3_in_top3_blocks`: if three other blocks beat an ID's block in the C order
                    (max count, then earlier block), three IDs in those blocks beat the ID in the
                    key order (count, then earlier ID). So the 3 best keys lie in the 3 best
                    blocks, and the selection only needs those 96 candidates.
  - `candTop_order`, `candBot16_split`, `candBot_order`, `candBias_split`: the 16-bit
                    candidate keys (c << 7) | (127 − pos) and their bottom forms order and decode
                    as intended; `pos_order`: with the 3 blocks in increasing order, positions
                    32·j + lane order like IDs; `sort3_perm`: the branch-free sort.
* Merge networks (v48–v50)
  - `mergeTop_ge3`: for sorted triples a, b the merge
                    c1 = max(a1,b1), c2 = max(a2,b2,min(a1,b1)), c3 = max(a3,b3,min(a1,b2),min(a2,b1))
                    has, at every threshold t, min(#a≥t + #b≥t, 3) entries ≥ t.
  - `Rep x X`      : x lists the 3 largest elements of the list X (padding 0; keys are ≥ 1),
                    in the sense of `rep_spec`: t ≤ x_k ⇔ X has at least k elements ≥ t.
  - `rep_merge`    : merging representations of X and Y represents X ++ Y. Corollaries:
                    `tree4`, `tree12` (lane-wise trees) and `lanes8` (the rotate-by-4/2/1
                    schedule across lanes: lane 0 ends with all 8 lanes).
  - `RepB`, `repB_merge`, `lanes8B`: the same for the bottom merge (min and max swapped,
                    padding M = 0xFFFF above every key).

The correspondence with the C code is by construction (vector lanes = the list elements), backed
by the self-tests in `day01_tricks.c` (random, large, and counts at the 128/256 boundaries).
-/
import Day01.Blocked

namespace Day01.Cand
open Day01.Blocked

/-! ### Overflow test, unbiased byte counters (v35–v49) -/

theorem sum_mod_le : ∀ cs : List Nat, (cs.map (· % 256)).sum ≤ cs.sum
  | [] => by simp
  | c :: cs => by
    have := sum_mod_le cs
    have : c % 256 ≤ c := Nat.mod_le c 256
    simp only [List.map_cons, List.sum_cons]
    omega

theorem sum_mod_eq : ∀ cs : List Nat, (cs.map (· % 256)).sum = cs.sum ↔ ∀ c ∈ cs, c < 256
  | [] => by simp
  | c :: cs => by
    have ih := sum_mod_eq cs
    have hle := sum_mod_le cs
    have hc : c % 256 ≤ c := Nat.mod_le c 256
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons]
    constructor
    · intro h
      have h2 : (cs.map (· % 256)).sum = cs.sum := by omega
      exact ⟨by omega, ih.mp h2⟩
    · rintro ⟨h1, h2⟩
      have := ih.mpr h2
      have : c % 256 = c := Nat.mod_eq_of_lt h1
      omega

/-! ### Biased byte counters (v50) -/

/-- the signed value of a byte -/
def sgn8 (s : Nat) : Int := if s < 128 then (s : Int) else (s : Int) - 256

/-- the byte a counter holds after `c` increments when it starts at 255 -/
def biased (c : Nat) : Nat := (c + 255) % 256

theorem sgn8_biased (c : Nat) :
    sgn8 (biased c) = (c : Int) - 1 - 256 * (((c + 127) / 256 : Nat) : Int) := by
  unfold sgn8 biased
  split <;> omega

theorem bias_sum : ∀ cs : List Nat,
    (cs.map (fun c => sgn8 (biased c))).sum
      = (cs.sum : Int) - cs.length - 256 * (((cs.map (fun c => (c + 127) / 256)).sum : Nat) : Int)
  | [] => by simp
  | c :: cs => by
    have ih := bias_sum cs
    have hc := sgn8_biased c
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem bias_zero : ∀ l : List Nat,
    (l.map (fun c => (c + 127) / 256)).sum = 0 ↔ ∀ c ∈ l, c ≤ 128
  | [] => by simp
  | c :: l => by
    have ih := bias_zero l
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons]
    constructor
    · intro h; exact ⟨by omega, ih.mp (by omega)⟩
    · rintro ⟨h1, h2⟩; have := ih.mpr h2; omega

/-- v50's overflow test: the signed total of the biased window is R − N (R = Σ counts, N = number
of counters) exactly when no count exceeds 128. -/
theorem bias_check (cs : List Nat) :
    (cs.map (fun c => sgn8 (biased c))).sum = (cs.sum : Int) - cs.length ↔ ∀ c ∈ cs, c ≤ 128 := by
  rw [bias_sum]
  constructor
  · intro h; exact (bias_zero cs).mp (by omega)
  · intro h; have := (bias_zero cs).mpr h; omega

theorem sgn8_biased_small {c : Nat} (h : c ≤ 128) : sgn8 (biased c) = (c : Int) - 1 := by
  rw [sgn8_biased]; omega

theorem biased_present {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 128) : biased c = c - 1 := by
  unfold biased; omega

theorem biased_absent : biased 0 = 255 := by decide

theorem biased_lt_absent {c : Nat} (h1 : 1 ≤ c) (h2 : c ≤ 128) : biased c < biased 0 := by
  unfold biased; omega

/-- below 129 the signed biased byte orders like the count (signed max = max count − 1) -/
theorem sgn8_biased_mono {a b : Nat} (ha : a ≤ 128) (hb : b ≤ 128) :
    sgn8 (biased a) ≤ sgn8 (biased b) ↔ a ≤ b := by
  rw [sgn8_biased_small ha, sgn8_biased_small hb]; omega

/-! ### The best keys lie in the best blocks -/

/-- one block that beats `v`'s block in the C order holds an ID that beats `v` -/
theorem beats_one (h : Nat → Nat) {v b : Nat} (hv : v < 1024) (hb : b < 32)
    (hlt : bkey h (v / 32) < bkey h b) :
    ∃ w, w / 32 = b ∧ h v * 1024 + (1023 - v) < h w * 1024 + (1023 - w) := by
  obtain ⟨w, hw, ew⟩ := lmax_attained h (block b) (block_ne_nil b)
  have hwb : w / 32 = b := mem_block.mp hw
  have hvle : h v ≤ lmax h (block (v / 32)) := le_lmax h _ v (mem_block.mpr rfl)
  refine ⟨w, hwb, ?_⟩
  simp only [bkey] at hlt
  have : v / 32 < 32 := by omega
  omega

/-- If three other blocks beat ID `v`'s block in the order the C code ranks blocks (largest count
first, then earlier block), then three distinct IDs beat `v` in the key order (larger count
first, then earlier ID). Contrapositive: each of the three best keys lies in one of the three
best blocks, so the selection rescans only those 96 IDs. -/
theorem top3_in_top3_blocks (h : Nat → Nat) {v b1 b2 b3 : Nat} (hv : v < 1024)
    (hb1 : b1 < 32) (hb2 : b2 < 32) (hb3 : b3 < 32)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (l1 : bkey h (v / 32) < bkey h b1) (l2 : bkey h (v / 32) < bkey h b2)
    (l3 : bkey h (v / 32) < bkey h b3) :
    ∃ w1 w2 w3, w1 / 32 = b1 ∧ w2 / 32 = b2 ∧ w3 / 32 = b3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      h v * 1024 + (1023 - v) < h w1 * 1024 + (1023 - w1) ∧
      h v * 1024 + (1023 - v) < h w2 * 1024 + (1023 - w2) ∧
      h v * 1024 + (1023 - v) < h w3 * 1024 + (1023 - w3) := by
  obtain ⟨w1, e1, k1⟩ := beats_one h hv hb1 l1
  obtain ⟨w2, e2, k2⟩ := beats_one h hv hb2 l2
  obtain ⟨w3, e3, k3⟩ := beats_one h hv hb3 l3
  refine ⟨w1, w2, w3, e1, e2, e3, ?_, ?_, ?_, k1, k2, k3⟩ <;> intro e <;> subst e <;> omega

/-! ### Candidate keys -/

/-- top keys (c << 7) | (127 − pos): larger count first, then earlier position -/
theorem candTop_order {c d p q : Nat} (hp : p < 128) (hq : q < 128) :
    c * 128 + (127 - p) < d * 128 + (127 - q) ↔ c < d ∨ (c = d ∧ q < p) := by omega

theorem candTop_decode {c p : Nat} (hp : p < 128) : 127 - (c * 128 + (127 - p)) % 128 = p := by omega

theorem candTop_fits {c p : Nat} (hc : c < 256) (hp : p < 128) : c * 128 + (127 - p) < 65536 := by
  omega

/-- v35–v49 bottom keys (c << 7) + pos − 128 (mod 2¹⁶): absent IDs land at 65408 + pos, present
ones (count up to 511) at (c − 1)·128 + pos, below 65408 -/
theorem candBot16_split {c p : Nat} (hp : p < 128) (hc : c < 512) :
    (c * 128 + p + 65408) % 65536 = if c = 0 then 65408 + p else (c - 1) * 128 + p := by
  split <;> omega

/-- v50 bottom keys from the biased byte s: (s << 7) + pos, ordered by s then position -/
theorem candBot_order {s s' p q : Nat} (hp : p < 128) (hq : q < 128) :
    s * 128 + p < s' * 128 + q ↔ s < s' ∨ (s = s' ∧ p < q) := by omega

/-- v50: present IDs (count 1..128, so s = c − 1 ≤ 127) give keys below 32640, absent ones
(s = 255) give keys at or above it -/
theorem candBias_split {c p : Nat} (hp : p < 128) (hc : c ≤ 128) :
    (biased c * 128 + p < 32640 ↔ 1 ≤ c) := by
  unfold biased; omega

/-- with the three candidate blocks in increasing order, positions 32·j + lane order like IDs -/
theorem pos_order (b : Nat → Nat) (h01 : b 0 < b 1) (h12 : b 1 < b 2) {j k l m : Nat}
    (hj : j < 3) (hk : k < 3) (hl : l < 32) (hm : m < 32) :
    b j * 32 + l < b k * 32 + m ↔ j * 32 + l < k * 32 + m := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> omega

/-- `sort3_bf`: lo = min, hi = max, mid = sum − lo − hi is a sorted permutation -/
theorem sort3_perm (a b c : Nat) :
    let lo := min (min a b) c; let hi := max (max a b) c; let mid := a + b + c - lo - hi
    lo ≤ mid ∧ mid ≤ hi ∧
      ((lo = a ∧ mid = b ∧ hi = c) ∨ (lo = a ∧ mid = c ∧ hi = b) ∨ (lo = b ∧ mid = a ∧ hi = c) ∨
       (lo = b ∧ mid = c ∧ hi = a) ∨ (lo = c ∧ mid = a ∧ hi = b) ∨ (lo = c ∧ mid = b ∧ hi = a)) := by
  intro lo hi mid
  simp only [lo, hi, mid]
  omega

/-! ### Merge networks -/

/-- 1 if t ≤ x, else 0 (written so that `omega` reads it) -/
def ind (t x : Nat) : Nat := min 1 (x + 1 - t)

theorem ind_eq (t x : Nat) : ind t x = if t ≤ x then 1 else 0 := by
  unfold ind; split <;> omega
theorem ind_max (t x y : Nat) : ind t (max x y) = max (ind t x) (ind t y) := by unfold ind; omega
theorem ind_min (t x y : Nat) : ind t (min x y) = min (ind t x) (ind t y) := by unfold ind; omega
theorem ind_le (t x : Nat) : ind t x ≤ 1 := by unfold ind; omega
theorem ind_mono (t : Nat) {x y : Nat} (h : x ≤ y) : ind t x ≤ ind t y := by unfold ind; omega

/-- the merge identity on components: at each threshold the merged triple has
min(#a≥t + #b≥t, 3) entries ≥ t -/
theorem merge_ge3 (a1 a2 a3 b1 b2 b3 t : Nat) (h1 : a2 ≤ a1) (h2 : a3 ≤ a2) (h3 : b2 ≤ b1)
    (h4 : b3 ≤ b2) :
    ind t (max a1 b1) + ind t (max (max a2 b2) (min a1 b1)) +
      ind t (max (max a3 b3) (max (min a1 b2) (min a2 b1)))
    = min (ind t a1 + ind t a2 + ind t a3 + (ind t b1 + ind t b2 + ind t b3)) 3 := by
  simp only [ind_max, ind_min]
  have := ind_le t a1; have := ind_le t a2; have := ind_le t a3
  have := ind_le t b1; have := ind_le t b2; have := ind_le t b3
  have := ind_mono t h1; have := ind_mono t h2; have := ind_mono t h3; have := ind_mono t h4
  generalize ind t a1 = x1 at *; generalize ind t a2 = x2 at *; generalize ind t a3 = x3 at *
  generalize ind t b1 = y1 at *; generalize ind t b2 = y2 at *; generalize ind t b3 = y3 at *
  omega

abbrev Tri := Nat × Nat × Nat

/-- entries of a triple that are ≥ t -/
def ge3 (x : Tri) (t : Nat) : Nat := ind t x.1 + ind t x.2.1 + ind t x.2.2

def Desc (x : Tri) : Prop := x.2.1 ≤ x.1 ∧ x.2.2 ≤ x.2.1

/-- top 3 of the union of two sorted triples: c_k = max over i + j = k of min(a_i, b_j) -/
def mergeTop (a b : Tri) : Tri :=
  (max a.1 b.1, max (max a.2.1 b.2.1) (min a.1 b.1),
   max (max a.2.2 b.2.2) (max (min a.1 b.2.1) (min a.2.1 b.1)))

theorem mergeTop_desc {a b : Tri} (ha : Desc a) (hb : Desc b) : Desc (mergeTop a b) := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp only [Desc, mergeTop] at *
  omega

theorem mergeTop_ge3 {a b : Tri} (ha : Desc a) (hb : Desc b) (t : Nat) :
    ge3 (mergeTop a b) t = min (ge3 a t + ge3 b t) 3 := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  exact merge_ge3 a1 a2 a3 b1 b2 b3 t ha.1 ha.2 hb.1 hb.2

/-- elements of a list that are ≥ t -/
def geL (X : List Nat) (t : Nat) : Nat := (X.map (ind t)).sum

theorem geL_append (X Y : List Nat) (t : Nat) : geL (X ++ Y) t = geL X t + geL Y t := by
  simp [geL, List.sum_append]

/-- `x` lists the three largest elements of `X`, padded with 0 (keys are ≥ 1) -/
def Rep (x : Tri) (X : List Nat) : Prop := Desc x ∧ ∀ t, 1 ≤ t → ge3 x t = min (geL X t) 3

/-- what `Rep` means: x_k is the k-th largest element of X (0 if X has fewer than k) -/
theorem rep_spec {x : Tri} {X : List Nat} (h : Rep x X) {t : Nat} (ht : 1 ≤ t) :
    (t ≤ x.1 ↔ 1 ≤ geL X t) ∧ (t ≤ x.2.1 ↔ 2 ≤ geL X t) ∧ (t ≤ x.2.2 ↔ 3 ≤ geL X t) := by
  obtain ⟨⟨d1, d2⟩, hg⟩ := h
  have e := hg t ht
  simp only [ge3, ind] at e
  omega

theorem rep_one (x : Nat) : Rep (x, 0, 0) [x] := by
  refine ⟨⟨Nat.zero_le _, Nat.le_refl _⟩, fun t ht => ?_⟩
  simp only [ge3, geL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ind]
  omega

/-- level 1 of the lane-wise trees: (max, min, pad) -/
theorem rep_pair (x y : Nat) : Rep (max x y, min x y, 0) [x, y] := by
  refine ⟨⟨by simp only; omega, Nat.zero_le _⟩, fun t ht => ?_⟩
  simp only [ge3, geL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ind_max,
    ind_min]
  have := ind_le t x; have := ind_le t y
  have : ind t 0 = 0 := by unfold ind; omega
  omega

theorem rep_merge {a b : Tri} {X Y : List Nat} (ha : Rep a X) (hb : Rep b Y) :
    Rep (mergeTop a b) (X ++ Y) := by
  refine ⟨mergeTop_desc ha.1 hb.1, fun t ht => ?_⟩
  rw [mergeTop_ge3 ha.1 hb.1, ha.2 t ht, hb.2 t ht, geL_append]
  omega

/-- `tree4_top`: pairs, then one merge -/
theorem tree4 (x0 x1 x2 x3 : Nat) :
    Rep (mergeTop (max x0 x1, min x0 x1, 0) (max x2 x3, min x2 x3, 0)) [x0, x1, x2, x3] :=
  rep_merge (rep_pair x0 x1) (rep_pair x2 x3)

/-- stage 2: three `tree4`s merged (12 vectors, lane-wise) -/
theorem tree12 {t0 t1 t2 : Tri} {X0 X1 X2 : List Nat} (h0 : Rep t0 X0) (h1 : Rep t1 X1)
    (h2 : Rep t2 X2) : Rep (mergeTop (mergeTop t0 t1) t2) (X0 ++ X1 ++ X2) :=
  rep_merge (rep_merge h0 h1) h2

/-- `lanes_top`: rotate by 4 lanes and merge, by 2, by 1. Lane 0 merges (0,4), then with lane 2's
(2,6), then with lane 1's ((1,5),(3,7)): it ends with all eight lanes. -/
theorem lanes8 {x : Nat → Tri} {X : Nat → List Nat} (h : ∀ j, Rep (x j) (X j)) :
    Rep (mergeTop (mergeTop (mergeTop (x 0) (x 4)) (mergeTop (x 2) (x 6)))
                  (mergeTop (mergeTop (x 1) (x 5)) (mergeTop (x 3) (x 7))))
        (X 0 ++ X 4 ++ (X 2 ++ X 6) ++ (X 1 ++ X 5 ++ (X 3 ++ X 7))) :=
  rep_merge (rep_merge (rep_merge (h 0) (h 4)) (rep_merge (h 2) (h 6)))
            (rep_merge (rep_merge (h 1) (h 5)) (rep_merge (h 3) (h 7)))

/-! #### Bottom side: min and max swapped, padding `M` (0xFFFF; all keys are below it) -/

/-- 1 if x ≤ t, else 0 -/
def indB (t x : Nat) : Nat := min 1 (t + 1 - x)

theorem indB_max (t x y : Nat) : indB t (max x y) = min (indB t x) (indB t y) := by
  unfold indB; omega
theorem indB_min (t x y : Nat) : indB t (min x y) = max (indB t x) (indB t y) := by
  unfold indB; omega
theorem indB_le (t x : Nat) : indB t x ≤ 1 := by unfold indB; omega
theorem indB_anti (t : Nat) {x y : Nat} (h : x ≤ y) : indB t y ≤ indB t x := by unfold indB; omega

theorem merge_le3 (a1 a2 a3 b1 b2 b3 t : Nat) (h1 : a1 ≤ a2) (h2 : a2 ≤ a3) (h3 : b1 ≤ b2)
    (h4 : b2 ≤ b3) :
    indB t (min a1 b1) + indB t (min (min a2 b2) (max a1 b1)) +
      indB t (min (min a3 b3) (min (max a1 b2) (max a2 b1)))
    = min (indB t a1 + indB t a2 + indB t a3 + (indB t b1 + indB t b2 + indB t b3)) 3 := by
  simp only [indB_max, indB_min]
  have := indB_le t a1; have := indB_le t a2; have := indB_le t a3
  have := indB_le t b1; have := indB_le t b2; have := indB_le t b3
  have := indB_anti t h1; have := indB_anti t h2; have := indB_anti t h3; have := indB_anti t h4
  generalize indB t a1 = x1 at *; generalize indB t a2 = x2 at *; generalize indB t a3 = x3 at *
  generalize indB t b1 = y1 at *; generalize indB t b2 = y2 at *; generalize indB t b3 = y3 at *
  omega

def le3 (x : Tri) (t : Nat) : Nat := indB t x.1 + indB t x.2.1 + indB t x.2.2
def Asc (x : Tri) : Prop := x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2

def mergeBot (a b : Tri) : Tri :=
  (min a.1 b.1, min (min a.2.1 b.2.1) (max a.1 b.1),
   min (min a.2.2 b.2.2) (min (max a.1 b.2.1) (max a.2.1 b.1)))

theorem mergeBot_asc {a b : Tri} (ha : Asc a) (hb : Asc b) : Asc (mergeBot a b) := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  simp only [Asc, mergeBot] at *
  omega

theorem mergeBot_le3 {a b : Tri} (ha : Asc a) (hb : Asc b) (t : Nat) :
    le3 (mergeBot a b) t = min (le3 a t + le3 b t) 3 := by
  obtain ⟨a1, a2, a3⟩ := a; obtain ⟨b1, b2, b3⟩ := b
  exact merge_le3 a1 a2 a3 b1 b2 b3 t ha.1 ha.2 hb.1 hb.2

def leL (X : List Nat) (t : Nat) : Nat := (X.map (indB t)).sum

theorem leL_append (X Y : List Nat) (t : Nat) : leL (X ++ Y) t = leL X t + leL Y t := by
  simp [leL, List.sum_append]

/-- `x` lists the three smallest elements of `X`, padded with `M` (keys are below `M`) -/
def RepB (M : Nat) (x : Tri) (X : List Nat) : Prop :=
  Asc x ∧ ∀ t, t < M → le3 x t = min (leL X t) 3

theorem repB_spec {M : Nat} {x : Tri} {X : List Nat} (h : RepB M x X) {t : Nat} (ht : t < M) :
    (x.1 ≤ t ↔ 1 ≤ leL X t) ∧ (x.2.1 ≤ t ↔ 2 ≤ leL X t) ∧ (x.2.2 ≤ t ↔ 3 ≤ leL X t) := by
  obtain ⟨⟨d1, d2⟩, hg⟩ := h
  have e := hg t ht
  simp only [le3, indB] at e
  omega

theorem repB_pair (M x y : Nat) (hx : x ≤ M) (hy : y ≤ M) : RepB M (min x y, max x y, M) [x, y] := by
  refine ⟨⟨by simp only; omega, by simp only; omega⟩, fun t ht => ?_⟩
  simp only [le3, leL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, indB_max,
    indB_min]
  have := indB_le t x; have := indB_le t y
  have : indB t M = 0 := by unfold indB; omega
  omega

theorem repB_merge {M : Nat} {a b : Tri} {X Y : List Nat} (ha : RepB M a X) (hb : RepB M b Y) :
    RepB M (mergeBot a b) (X ++ Y) := by
  refine ⟨mergeBot_asc ha.1 hb.1, fun t ht => ?_⟩
  rw [mergeBot_le3 ha.1 hb.1, ha.2 t ht, hb.2 t ht, leL_append]
  omega

theorem lanes8B {M : Nat} {x : Nat → Tri} {X : Nat → List Nat} (h : ∀ j, RepB M (x j) (X j)) :
    RepB M (mergeBot (mergeBot (mergeBot (x 0) (x 4)) (mergeBot (x 2) (x 6)))
                     (mergeBot (mergeBot (x 1) (x 5)) (mergeBot (x 3) (x 7))))
        (X 0 ++ X 4 ++ (X 2 ++ X 6) ++ (X 1 ++ X 5 ++ (X 3 ++ X 7))) :=
  repB_merge (repB_merge (repB_merge (h 0) (h 4)) (repB_merge (h 2) (h 6)))
             (repB_merge (repB_merge (h 1) (h 5)) (repB_merge (h 3) (h 7)))

end Day01.Cand
