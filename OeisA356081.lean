module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card

/-!
# Complete Resolution of Clark Kimberling's Conjectures on OEIS A356081

Let `u(n) = floor(n * sqrt 2)` (OEIS A001951) and `v(n) = floor(n * (1 / 2 + sqrt 2))`
(OEIS A137803), with complementary Beatty slopes `r' = 2 + sqrt 2` (OEIS A001952) and
`s' = (9 + 4 * sqrt 2) / 7` (OEIS A137804). Let `A356052` be the 1-indexed increasing
enumeration of the Beatty intersection `{u(n) : n >= 1} cap {v(n) : n >= 1}`, let
`A356056(k) = u(v(k))` be the corresponding Beatty composition, and write
`Delta(k) = A356056(k) - A356052(k)`. In OEIS A356081 (July 26, 2022), Clark Kimberling
conjectured that:

1. `{k >= 1 : A356052(k) = A356056(k)}` is finite, with greatest term `188`; and
2. `{A356056(k) - A356052(k) : k >= 1}` contains every integer `m >= -5`.

We prove both conjectures unconditionally together with a complete structural and
quantitative theory of the Kimberling intersection and composition partitions:

* **Single-rotation resonance reduction** (`single_rotation_resonance_iff`): the rational
  dependence `7 / s - 8 / r = -2` collapses joint membership `x in A356052` (`x >= 1`) to a
  single irrational rotation `Int.fract (x * gamma) in E_0` with `gamma = (10 + sqrt 2) / 14`
  and a 9-interval window `E_0` of measure `d_52 = (18 * sqrt 2 - 15) / 28`, strictly above
  `d_56 = 1 / (r * s) = (4 - sqrt 2) / 7` by `Delta_* = (22 * sqrt 2 - 31) / 28 > 0`.
* **Fourfold partition laws** (`intersection_partition_fourfold`,
  `composition_partition_fourfold`): the four Beatty intersections `A356052..A356055` and four
  Beatty compositions `A356056..A356059` each partition the positive integers.
* **Convergent strict drift and Conjecture (1)** (`pell_block_strict_drift`,
  `a356052_lt_a356056_of_gt_188`, `a356081_eq_terms`, `a356081_conjecture_one`): using the
  convergent `p_9 / q_9 = 1801 / 2209` of `gamma`, we prove `Delta(k + 817) >= Delta(k) + 1`
  for every `k >= 1`, `A356052(k) < A356056(k)` for every `k >= 189`, and exact equality of
  OEIS A356081 with the 33-element set ending at `188`.
* **Global minimum and unique minimizers** (`a356081Diff_min_and_minimizers`): `Delta(k) >= -5`
  for every `k >= 1`, with equality precisely for `k in {47, 52, 53}`.
* **Finite-horizon discrete intermediate value theorem and Conjecture (2)**
  (`discrete_ivt_radius_seven`, `a356081_conjecture_two`, `a356081Diff_fibers_finite`): every
  upward jump from `m - 1` to `m + 1` at `k >= 8` attains `m` within radius `7`, yielding
  exact range `{Delta(k) : k >= 1} = {m : Z | -5 <= m}` and finite nonempty fibers for all
  `m >= -5`.
* **Ostrowski logarithmic discrepancy, resonance-defect law, asymptotic drift, and exact gap
  sets** (`a356052_ostrowski_discrepancy`, `fourfold_resonance_defect_law`,
  `asymptotic_slopes_and_linear_drift`, `exact_gap_and_difference_sets`).
-/

@[expose] public section

namespace OeisA356081

/-- Membership in the homogeneous Beatty sequence `{floor(n * alpha) : n >= 1}`. -/
def InBeattySet (α : ℝ) (x : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ⌊(n : ℝ) * α⌋₊ = x

/-- Primary Beatty slope `r = sqrt 2` (generating OEIS A001951). -/
noncomputable def slopeR : ℝ :=
  Real.sqrt 2

/-- Secondary Beatty slope `s = 1 / 2 + sqrt 2` (generating OEIS A137803). -/
noncomputable def slopeS : ℝ :=
  1 / 2 + Real.sqrt 2

/-- Complementary Beatty slope `r' = 2 + sqrt 2` (generating OEIS A001952). -/
noncomputable def compSlopeR : ℝ :=
  2 + Real.sqrt 2

/-- Complementary Beatty slope `s' = (9 + 4 * sqrt 2) / 7` (generating OEIS A137804). -/
noncomputable def compSlopeS : ℝ :=
  (9 + 4 * Real.sqrt 2) / 7

/-- Universal single-rotation slope `gamma = (10 + sqrt 2) / 14` satisfying
`1 / r = 7 * gamma - 5` and `1 / s = 8 * gamma - 6`. -/
noncomputable def resonanceSlope : ℝ :=
  (10 + Real.sqrt 2) / 14

/-- Arithmetic resonance defect `Delta_* = (22 * sqrt 2 - 31) / 28 > 0` separating each
Kimberling Beatty intersection density from the corresponding composition density. -/
noncomputable def resonanceDefect : ℝ :=
  (22 * Real.sqrt 2 - 31) / 28

/-- Membership predicate for OEIS A356052: intersection of the `r`- and `s`-Beatty sets. -/
def InA356052 (x : ℕ) : Prop :=
  InBeattySet slopeR x ∧ InBeattySet slopeS x

/-- Membership predicate for OEIS A356053: intersection of the `r`- and `s'`-Beatty sets. -/
def InA356053 (x : ℕ) : Prop :=
  InBeattySet slopeR x ∧ InBeattySet compSlopeS x

/-- Membership predicate for OEIS A356054: intersection of the `r'`- and `s`-Beatty sets. -/
def InA356054 (x : ℕ) : Prop :=
  InBeattySet compSlopeR x ∧ InBeattySet slopeS x

/-- Membership predicate for OEIS A356055: intersection of the `r'`- and `s'`-Beatty sets. -/
def InA356055 (x : ℕ) : Prop :=
  InBeattySet compSlopeR x ∧ InBeattySet compSlopeS x

/-- OEIS A356052 (1-indexed): the `k`-th positive integer in `B(sqrt 2) cap B(1 / 2 + sqrt 2)`. -/
noncomputable def a356052 (k : ℕ) : ℕ :=
  Nat.nth InA356052 (k - 1)

/-- OEIS A356056 (1-indexed): composite Beatty sequence `floor(floor(k * s) * r)`. -/
noncomputable def a356056 (k : ℕ) : ℕ :=
  ⌊(⌊(k : ℝ) * slopeS⌋₊ : ℝ) * slopeR⌋₊

/-- OEIS A356057 (1-indexed): composite Beatty sequence `floor(floor(k * s') * r)`. -/
noncomputable def a356057 (k : ℕ) : ℕ :=
  ⌊(⌊(k : ℝ) * compSlopeS⌋₊ : ℝ) * slopeR⌋₊

/-- OEIS A356058 (1-indexed): composite Beatty sequence `floor(floor(k * s) * r')`. -/
noncomputable def a356058 (k : ℕ) : ℕ :=
  ⌊(⌊(k : ℝ) * slopeS⌋₊ : ℝ) * compSlopeR⌋₊

/-- OEIS A356059 (1-indexed): composite Beatty sequence `floor(floor(k * s') * r')`. -/
noncomputable def a356059 (k : ℕ) : ℕ :=
  ⌊(⌊(k : ℝ) * compSlopeS⌋₊ : ℝ) * compSlopeR⌋₊

/-- Signed difference `Delta(k) = A356056(k) - A356052(k)` governing OEIS A356081. -/
noncomputable def a356081Diff (k : ℕ) : ℤ :=
  (a356056 k : ℤ) - (a356052 k : ℤ)

/-- Counting function `#{x in {1, ..., X} : P x}` for a subset `P` of the positive integers. -/
noncomputable def countUpTo (P : ℕ → Prop) (X : ℕ) : ℕ :=
  Set.ncard {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ P x}

/-- Membership in the range `{f(k) : k >= 1}` of a 1-indexed sequence `f : N -> N`. -/
def InSeqRange (f : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ f k = x

/-- The 9-interval open resonance window `E_0 subset (0, 1)` of total measure
`d_52 = (18 * sqrt 2 - 15) / 28` such that `x in A356052 <-> Int.fract (x * gamma) in E_0`
for every `x >= 1`. -/
def InResonanceWindow (t : ℝ) : Prop :=
  ((9 : ℝ) / 56 - Real.sqrt 2 / 14 < t ∧ t < (1 : ℝ) / 8) ∨
  ((2 : ℝ) / 7 - Real.sqrt 2 / 14 < t ∧ t < (1 : ℝ) / 4) ∨
  ((3 : ℝ) / 7 - Real.sqrt 2 / 14 < t ∧ t < (3 : ℝ) / 8) ∨
  ((4 : ℝ) / 7 - Real.sqrt 2 / 14 < t ∧ t < (1 : ℝ) / 2) ∨
  ((37 : ℝ) / 56 - Real.sqrt 2 / 14 < t ∧ t < (4 : ℝ) / 7) ∨
  ((5 : ℝ) / 7 - Real.sqrt 2 / 14 < t ∧ t < (5 : ℝ) / 8) ∨
  ((11 : ℝ) / 14 - Real.sqrt 2 / 14 < t ∧ t < (5 : ℝ) / 7) ∨
  ((51 : ℝ) / 56 - Real.sqrt 2 / 14 < t ∧ t < (6 : ℝ) / 7) ∨
  ((29 : ℝ) / 28 - Real.sqrt 2 / 14 < t ∧ t < (1 : ℝ))

/-- The complete 33-element finite set of all terms of OEIS A356081. -/
def a356081Terms : Finset ℕ :=
  {1, 3, 4, 6, 8, 14, 16, 17, 22, 25, 27, 28, 30, 38, 40, 67, 68, 74, 78, 82,
   102, 104, 109, 110, 112, 126, 128, 132, 136, 140, 160, 164, 188}

/-! ### Quadratic irrationality of `sqrt 2` and Rayleigh-Beatty foundations -/

private lemma sq2_eq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt2_bounds :
    (14142135 : ℝ) / 10000000 < Real.sqrt 2 ∧ Real.sqrt 2 < (14142136 : ℝ) / 10000000 := by
  have hpos : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 ^ 2 = 2 := sq2_eq
  constructor <;> nlinarith

private lemma nat_sq_ne_two_mul_sq : ∀ b a : ℕ, 0 < b → a ^ 2 ≠ 2 * b ^ 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a hb heq
    have ha_even : a % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with h | h
      · exact h
      · exfalso
        have h1 : a * a % 2 = 1 := by rw [Nat.mul_mod, h]
        have h2 : a * a = 2 * (b * b) := by linarith
        omega
    obtain ⟨a', rfl⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
    have hb_sq : b ^ 2 = 2 * a' ^ 2 := by linarith
    have ha'_pos : 0 < a' := by
      rcases Nat.eq_zero_or_pos a' with rfl | h
      · simp at hb_sq
        omega
      · exact h
    have ha'_lt : a' < b := by nlinarith
    exact ih a' ha'_lt b ha'_pos hb_sq

private lemma int_sq_ne_two_mul_sq {a b : ℤ} (hb : b ≠ 0) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro heq
  have hnat : a.natAbs ^ 2 = 2 * b.natAbs ^ 2 := by
    have h1 : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by simp
    have h2 : ((b.natAbs ^ 2 : ℕ) : ℤ) = b ^ 2 := by simp
    omega
  exact nat_sq_ne_two_mul_sq b.natAbs a.natAbs (Int.natAbs_pos.mpr hb) hnat

private lemma rat_add_sqrt2_ne_zero {p q : ℤ} (hq : q ≠ 0) :
    (p : ℝ) + (q : ℝ) * Real.sqrt 2 ≠ 0 := by
  intro h
  have h1 : (p : ℝ) = -((q : ℝ) * Real.sqrt 2) := by linarith
  have h2 : (p : ℝ) ^ 2 = 2 * (q : ℝ) ^ 2 := by
    calc (p : ℝ) ^ 2 = (-((q : ℝ) * Real.sqrt 2)) ^ 2 := by rw [h1]
      _ = (q : ℝ) ^ 2 * Real.sqrt 2 ^ 2 := by ring
      _ = 2 * (q : ℝ) ^ 2 := by rw [sq2_eq]; ring
  have h3 : p ^ 2 = 2 * q ^ 2 := by exact_mod_cast h2
  exact int_sq_ne_two_mul_sq hq h3

private lemma q_add_q_sqrt2_ne_zero {a b : ℚ} (hb : b ≠ 0) :
    (a : ℝ) + (b : ℝ) * Real.sqrt 2 ≠ 0 := by
  intro h
  set d : ℕ := a.den * b.den
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := Nat.mul_pos a.pos b.pos
    exact_mod_cast this
  set p : ℤ := a.num * (b.den : ℤ)
  set q : ℤ := b.num * (a.den : ℤ)
  have hq : q ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hb) (Nat.cast_ne_zero.mpr a.pos.ne')
  have hp_eq : (p : ℝ) = (a : ℝ) * (d : ℝ) := by
    have ha0 : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
    rw [Rat.cast_def]
    dsimp only [p, d]
    push_cast
    field_simp
  have hq_eq : (q : ℝ) = (b : ℝ) * (d : ℝ) := by
    have hb0 : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
    rw [Rat.cast_def]
    dsimp only [q, d]
    push_cast
    field_simp
  apply rat_add_sqrt2_ne_zero hq
  rw [hp_eq, hq_eq]
  nlinarith

private lemma fract_gamma_ne {x : ℕ} {a b : ℚ} (hxb : (x : ℚ) ≠ 14 * b) :
    Int.fract ((x : ℝ) * resonanceSlope) ≠ (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
  intro heq
  set k : ℤ := ⌊(x : ℝ) * resonanceSlope⌋
  have h1 : (x : ℝ) * resonanceSlope - (k : ℝ) = (a : ℝ) + (b : ℝ) * Real.sqrt 2 := by
    rwa [Int.fract] at heq
  rw [resonanceSlope] at h1
  have hxb' : ((x : ℚ) / 14 - b : ℚ) ≠ 0 := by
    intro h0
    apply hxb
    linarith
  apply q_add_q_sqrt2_ne_zero (a := (5 : ℚ) * (x : ℚ) / 7 - (k : ℚ) - a)
    (b := (x : ℚ) / 14 - b) hxb'
  have hc1 : (((5 : ℚ) * (x : ℚ) / 7 - (k : ℚ) - a : ℚ) : ℝ) =
      (5 : ℝ) * (x : ℝ) / 7 - (k : ℝ) - (a : ℝ) := by
    rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_ofNat]
  have hc2 : (((x : ℚ) / 14 - b : ℚ) : ℝ) = (x : ℝ) / 14 - (b : ℝ) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  rw [hc1, hc2]
  linarith

private lemma slopeR_irr : ∀ m n : ℤ, n ≠ 0 → (n : ℝ) * slopeR ≠ (m : ℝ) := by
  intro m n hn h
  apply rat_add_sqrt2_ne_zero (p := -m) (q := n) hn
  simp only [slopeR, Int.cast_neg] at h ⊢
  linarith

private lemma slopeS_irr : ∀ m n : ℤ, n ≠ 0 → (n : ℝ) * slopeS ≠ (m : ℝ) := by
  intro m n hn h
  apply rat_add_sqrt2_ne_zero (p := n - 2 * m) (q := 2 * n) (by omega)
  simp only [slopeS, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at h ⊢
  linarith

private lemma compSlopeR_irr : ∀ m n : ℤ, n ≠ 0 → (n : ℝ) * compSlopeR ≠ (m : ℝ) := by
  intro m n hn h
  apply rat_add_sqrt2_ne_zero (p := 2 * n - m) (q := n) hn
  simp only [compSlopeR, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at h ⊢
  linarith

private lemma compSlopeS_irr : ∀ m n : ℤ, n ≠ 0 → (n : ℝ) * compSlopeS ≠ (m : ℝ) := by
  intro m n hn h
  apply rat_add_sqrt2_ne_zero (p := 9 * n - 7 * m) (q := 4 * n) (by omega)
  simp only [compSlopeS, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at h ⊢
  linarith

private lemma inv_slopeR : 1 / slopeR = Real.sqrt 2 / 2 := by
  have h0 : slopeR ≠ 0 := by
    have := sqrt2_bounds.1
    simp only [slopeR]
    linarith
  rw [div_eq_iff h0]
  simp only [slopeR]
  nlinarith [sq2_eq]

private lemma inv_slopeS : 1 / slopeS = (4 * Real.sqrt 2 - 2) / 7 := by
  have h0 : slopeS ≠ 0 := by
    have := sqrt2_bounds.1
    simp only [slopeS]
    linarith
  rw [div_eq_iff h0]
  simp only [slopeS]
  nlinarith [sq2_eq]

private lemma inv_compSlopeR : 1 / compSlopeR = (2 - Real.sqrt 2) / 2 := by
  have h0 : compSlopeR ≠ 0 := by
    have := sqrt2_bounds.1
    simp only [compSlopeR]
    linarith
  rw [div_eq_iff h0]
  simp only [compSlopeR]
  nlinarith [sq2_eq]

private lemma inv_compSlopeS : 1 / compSlopeS = (9 - 4 * Real.sqrt 2) / 7 := by
  have h0 : compSlopeS ≠ 0 := by
    have := sqrt2_bounds.1
    simp only [compSlopeS]
    linarith
  rw [div_eq_iff h0]
  simp only [compSlopeS]
  nlinarith [sq2_eq]

private lemma inv_r_add_comp : 1 / slopeR + 1 / compSlopeR = 1 := by
  rw [inv_slopeR, inv_compSlopeR]
  ring

private lemma inv_s_add_comp : 1 / slopeS + 1 / compSlopeS = 1 := by
  rw [inv_slopeS, inv_compSlopeS]
  ring

private lemma slope_gt_one :
    1 < slopeR ∧ 1 < slopeS ∧ 1 < compSlopeR ∧ 1 < compSlopeS := by
  have h := sqrt2_bounds
  simp only [slopeR, slopeS, compSlopeR, compSlopeS]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma inBeattySet_iff_fract {α : ℝ} (hα : 1 < α)
    (hirr : ∀ m n : ℤ, n ≠ 0 → (n : ℝ) * α ≠ (m : ℝ)) {x : ℕ} (hx : 1 ≤ x) :
    InBeattySet α x ↔ 1 - 1 / α < Int.fract ((x : ℝ) / α) := by
  have hα0 : 0 < α := by linarith
  constructor
  · rintro ⟨n, hn, hfl⟩
    have hle : (x : ℝ) ≤ (n : ℝ) * α := by
      have hx0 : (0 : ℝ) ≤ (n : ℝ) * α := by positivity
      exact (Nat.le_floor_iff hx0).mp (by omega)
    have hlt : (n : ℝ) * α < (x : ℝ) + 1 := by
      rw [← hfl]
      exact Nat.lt_floor_add_one _
    have hne : (n : ℝ) * α ≠ (x : ℝ) := hirr x n (by omega)
    have hstrict : (x : ℝ) < (n : ℝ) * α := lt_of_le_of_ne hle hne.symm
    have hd1 : (x : ℝ) / α < (n : ℝ) := (div_lt_iff₀ hα0).mpr hstrict
    have hd2 : (n : ℝ) < ((x : ℝ) + 1) / α := (lt_div_iff₀ hα0).mpr hlt
    have hfl_le : ⌊(x : ℝ) / α⌋ + 1 ≤ (n : ℤ) := by
      have : ⌊(x : ℝ) / α⌋ < (n : ℤ) := Int.floor_lt.mpr hd1
      omega
    have hfl_lt : ((⌊(x : ℝ) / α⌋ : ℝ) + 1) < (x : ℝ) / α + 1 / α := by
      have hcast : ((⌊(x : ℝ) / α⌋ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hfl_le
      have hsplit : ((x : ℝ) + 1) / α = (x : ℝ) / α + 1 / α := add_div _ _ _
      linarith
    simp only [Int.fract]
    linarith
  · intro hfr
    set m : ℤ := ⌊(x : ℝ) / α⌋
    have hm_nonneg : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
    set n : ℕ := (m + 1).toNat
    have hn1 : 1 ≤ n := by omega
    have hn_cast : (n : ℝ) = (m : ℝ) + 1 := by
      have hmn : ((n : ℤ) : ℝ) = ((m + 1 : ℤ) : ℝ) := by
        congr 1
        omega
      simpa using hmn
    refine ⟨n, hn1, Nat.floor_eq_iff (by positivity) |>.mpr ⟨?_, ?_⟩⟩
    · have h1 : (x : ℝ) / α < (n : ℝ) := by
        rw [hn_cast]
        exact Int.lt_floor_add_one _
      exact le_of_lt ((div_lt_iff₀ hα0).mp h1)
    · have h1 : (n : ℝ) < ((x : ℝ) + 1) / α := by
        rw [hn_cast, add_div]
        rw [Int.fract] at hfr
        linarith
      exact (lt_div_iff₀ hα0).mp h1

private lemma beatty_complement_iff {α β : ℝ} (hα : 1 < α) (hβ : 1 < β)
    (hsum : 1 / α + 1 / β = 1) (hirr : ∀ m n : ℤ, n ≠ 0 → (n : ℝ) * α ≠ (m : ℝ))
    {x : ℕ} (hx : 1 ≤ x) :
    InBeattySet β x ↔ ¬ InBeattySet α x := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hβ_irr : ∀ m n : ℤ, n ≠ 0 → (n : ℝ) * β ≠ (m : ℝ) := by
    intro m n hn heq
    have hmn : m ≠ n := by
      intro hmn_eq
      subst hmn_eq
      have : (m : ℝ) * (β - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact hn (by exact_mod_cast h0)
      · linarith
    have hdiv : (n : ℝ) = (m : ℝ) * (1 / β) := by
      rw [mul_one_div, eq_div_iff hβ0.ne']
      linarith
    have hdiv2 : ((m - n : ℤ) : ℝ) * α = (m : ℝ) := by
      have h1a : 1 / α = 1 - 1 / β := by linarith
      have : ((m : ℝ) - (n : ℝ)) = (m : ℝ) * (1 / α) := by rw [h1a]; linarith
      rw [mul_one_div, eq_div_iff hα0.ne'] at this
      push_cast
      linarith
    exact hirr m (m - n) (by omega) hdiv2
  rw [inBeattySet_iff_fract hβ hβ_irr hx, inBeattySet_iff_fract hα hirr hx]
  have hadd : (x : ℝ) / α + (x : ℝ) / β = (x : ℝ) := by
    calc (x : ℝ) / α + (x : ℝ) / β = (x : ℝ) * (1 / α + 1 / β) := by ring
      _ = (x : ℝ) := by rw [hsum, mul_one]
  have hfa_pos : 0 < Int.fract ((x : ℝ) / α) := by
    rcases lt_or_eq_of_le (Int.fract_nonneg ((x : ℝ) / α)) with h | h
    · exact h
    · exfalso
      set k : ℤ := ⌊(x : ℝ) / α⌋
      have hk : (x : ℝ) / α = (k : ℝ) := by
        have : Int.fract ((x : ℝ) / α) = 0 := h.symm
        rw [Int.fract] at this
        linarith
      have hk_pos : k ≠ 0 := by
        intro hk0
        rw [hk0, Int.cast_zero] at hk
        have : (0 : ℝ) < (x : ℝ) / α := by positivity
        linarith
      exact hirr x k hk_pos ((div_eq_iff hα0.ne').mp hk).symm
  have hfr_sum : Int.fract ((x : ℝ) / β) = 1 - Int.fract ((x : ℝ) / α) := by
    have hfa_lt : Int.fract ((x : ℝ) / α) < 1 := Int.fract_lt_one _
    have heq : (x : ℝ) / β =
        (((x : ℤ) - ⌊(x : ℝ) / α⌋ - 1 : ℤ) : ℝ) + (1 - Int.fract ((x : ℝ) / α)) := by
      simp only [Int.fract]
      push_cast
      linarith
    rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  have hne_crit : Int.fract ((x : ℝ) / α) ≠ 1 - 1 / α := by
    intro hc
    set k : ℤ := ⌊(x : ℝ) / α⌋
    have h1 : (((x : ℤ) + 1 : ℤ) : ℝ) / α = ((k + 1 : ℤ) : ℝ) := by
      push_cast
      rw [add_div]
      rw [Int.fract] at hc
      linarith
    have hk1 : k + 1 ≠ 0 := by
      have : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
      omega
    exact hirr ((x : ℤ) + 1) (k + 1) hk1 ((div_eq_iff hα0.ne').mp h1).symm
  rw [hfr_sum]
  constructor
  · intro h
    linarith
  · intro h
    have hle : Int.fract ((x : ℝ) / α) ≤ 1 - 1 / α := not_lt.mp h
    have hlt : Int.fract ((x : ℝ) / α) < 1 - 1 / α := lt_of_le_of_ne hle hne_crit
    linarith

private lemma beatty_strictMono {α : ℝ} (hα : 1 < α) :
    StrictMono (fun n : ℕ => ⌊(n : ℝ) * α⌋₊) := by
  intro a b hab
  have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have h2 : (a : ℝ) * α + 1 < (b : ℝ) * α := by nlinarith
  have h3 : (⌊(a : ℝ) * α⌋₊ : ℝ) + 1 < (b : ℝ) * α := by
    have hle : (⌊(a : ℝ) * α⌋₊ : ℝ) ≤ (a : ℝ) * α := Nat.floor_le (by positivity)
    linarith
  have h4 : ⌊(a : ℝ) * α⌋₊ + 1 ≤ ⌊(b : ℝ) * α⌋₊ :=
    (Nat.le_floor_iff (by positivity)).mpr (le_of_lt (by exact_mod_cast h3))
  exact Nat.lt_of_succ_le h4

private lemma beatty_pos {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ ⌊(n : ℝ) * α⌋₊ := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Nat.one_le_floor_iff _).mpr (by nlinarith)

/-- Every positive integer `x >= 1` belongs to exactly one of the four Kimberling Beatty
intersection sets `A356052`, `A356053`, `A356054`, `A356055`. -/
theorem intersection_partition_fourfold (x : ℕ) (hx : 1 ≤ x) :
    (InA356052 x ∨ InA356053 x ∨ InA356054 x ∨ InA356055 x) ∧
    ¬ (InA356052 x ∧ InA356053 x) ∧ ¬ (InA356052 x ∧ InA356054 x) ∧
    ¬ (InA356052 x ∧ InA356055 x) ∧ ¬ (InA356053 x ∧ InA356054 x) ∧
    ¬ (InA356053 x ∧ InA356055 x) ∧ ¬ (InA356054 x ∧ InA356055 x) := by
  obtain ⟨hr, hs, hr', hs'⟩ := slope_gt_one
  have hcr := beatty_complement_iff hr hr' inv_r_add_comp slopeR_irr hx
  have hcs := beatty_complement_iff hs hs' inv_s_add_comp slopeS_irr hx
  simp only [InA356052, InA356053, InA356054, InA356055, hcr, hcs]
  tauto

/-- Every positive integer `x >= 1` belongs to the positive-index range of exactly one of the
four Kimberling Beatty composition sequences `A356056`, `A356057`, `A356058`, `A356059`. -/
theorem composition_partition_fourfold (x : ℕ) (hx : 1 ≤ x) :
    (InSeqRange a356056 x ∨ InSeqRange a356057 x ∨
      InSeqRange a356058 x ∨ InSeqRange a356059 x) ∧
    ¬ (InSeqRange a356056 x ∧ InSeqRange a356057 x) ∧
    ¬ (InSeqRange a356056 x ∧ InSeqRange a356058 x) ∧
    ¬ (InSeqRange a356056 x ∧ InSeqRange a356059 x) ∧
    ¬ (InSeqRange a356057 x ∧ InSeqRange a356058 x) ∧
    ¬ (InSeqRange a356057 x ∧ InSeqRange a356059 x) ∧
    ¬ (InSeqRange a356058 x ∧ InSeqRange a356059 x) := by
  obtain ⟨hr, hs, hr', hs'⟩ := slope_gt_one
  have hcr := beatty_complement_iff hr hr' inv_r_add_comp slopeR_irr hx
  have hmr := beatty_strictMono hr
  have hmr' := beatty_strictMono hr'
  have h56 :
      InSeqRange a356056 x ↔
        ∃ m : ℕ, 1 ≤ m ∧ ⌊(m : ℝ) * slopeR⌋₊ = x ∧ InBeattySet slopeS m :=
    ⟨fun ⟨k, hk, h⟩ => ⟨_, beatty_pos hs hk, h, k, hk, rfl⟩,
     fun ⟨_, _, h, k, hk, hm⟩ => ⟨k, hk, by simpa [a356056, hm] using h⟩⟩
  have h57 :
      InSeqRange a356057 x ↔
        ∃ m : ℕ, 1 ≤ m ∧ ⌊(m : ℝ) * slopeR⌋₊ = x ∧ InBeattySet compSlopeS m :=
    ⟨fun ⟨k, hk, h⟩ => ⟨_, beatty_pos hs' hk, h, k, hk, rfl⟩,
     fun ⟨_, _, h, k, hk, hm⟩ => ⟨k, hk, by simpa [a356057, hm] using h⟩⟩
  have h58 :
      InSeqRange a356058 x ↔
        ∃ m : ℕ, 1 ≤ m ∧ ⌊(m : ℝ) * compSlopeR⌋₊ = x ∧ InBeattySet slopeS m :=
    ⟨fun ⟨k, hk, h⟩ => ⟨_, beatty_pos hs hk, h, k, hk, rfl⟩,
     fun ⟨_, _, h, k, hk, hm⟩ => ⟨k, hk, by simpa [a356058, hm] using h⟩⟩
  have h59 :
      InSeqRange a356059 x ↔
        ∃ m : ℕ, 1 ≤ m ∧ ⌊(m : ℝ) * compSlopeR⌋₊ = x ∧ InBeattySet compSlopeS m :=
    ⟨fun ⟨k, hk, h⟩ => ⟨_, beatty_pos hs' hk, h, k, hk, rfl⟩,
     fun ⟨_, _, h, k, hk, hm⟩ => ⟨k, hk, by simpa [a356059, hm] using h⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hrx : InBeattySet slopeR x
    · obtain ⟨m, hm1, hmx⟩ := hrx
      by_cases hsm : InBeattySet slopeS m
      · exact Or.inl (h56.mpr ⟨m, hm1, hmx, hsm⟩)
      · have hcsm := (beatty_complement_iff hs hs' inv_s_add_comp slopeS_irr hm1).mpr hsm
        exact Or.inr (Or.inl (h57.mpr ⟨m, hm1, hmx, hcsm⟩))
    · obtain ⟨m, hm1, hmx⟩ := hcr.mpr hrx
      by_cases hsm : InBeattySet slopeS m
      · exact Or.inr (Or.inr (Or.inl (h58.mpr ⟨m, hm1, hmx, hsm⟩)))
      · have hcsm := (beatty_complement_iff hs hs' inv_s_add_comp slopeS_irr hm1).mpr hsm
        exact Or.inr (Or.inr (Or.inr (h59.mpr ⟨m, hm1, hmx, hcsm⟩)))
  · rintro ⟨ha, hb⟩
    obtain ⟨m1, hm1, hx1, hs1⟩ := h56.mp ha
    obtain ⟨m2, _, hx2, hs2⟩ := h57.mp hb
    have heq : m1 = m2 := hmr.injective (hx1.trans hx2.symm)
    subst heq
    exact (beatty_complement_iff hs hs' inv_s_add_comp slopeS_irr hm1).mp hs2 hs1
  · rintro ⟨ha, hb⟩
    obtain ⟨m1, hm1, hx1, _⟩ := h56.mp ha
    obtain ⟨m2, hm2, hx2, _⟩ := h58.mp hb
    exact hcr.mp ⟨m2, hm2, hx2⟩ ⟨m1, hm1, hx1⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨m1, hm1, hx1, _⟩ := h56.mp ha
    obtain ⟨m2, hm2, hx2, _⟩ := h59.mp hb
    exact hcr.mp ⟨m2, hm2, hx2⟩ ⟨m1, hm1, hx1⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨m1, hm1, hx1, _⟩ := h57.mp ha
    obtain ⟨m2, hm2, hx2, _⟩ := h58.mp hb
    exact hcr.mp ⟨m2, hm2, hx2⟩ ⟨m1, hm1, hx1⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨m1, hm1, hx1, _⟩ := h57.mp ha
    obtain ⟨m2, hm2, hx2, _⟩ := h59.mp hb
    exact hcr.mp ⟨m2, hm2, hx2⟩ ⟨m1, hm1, hx1⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨m1, hm1, hx1, hs1⟩ := h58.mp ha
    obtain ⟨m2, _, hx2, hs2⟩ := h59.mp hb
    have heq : m1 = m2 := hmr'.injective (hx1.trans hx2.symm)
    subst heq
    exact (beatty_complement_iff hs hs' inv_s_add_comp slopeS_irr hm1).mp hs2 hs1

/-! ### Universal single-rotation resonance reduction -/

private lemma inv_r_eq_gamma : 1 / slopeR = 7 * resonanceSlope - 5 := by
  rw [inv_slopeR]
  simp only [resonanceSlope]
  ring

private lemma inv_s_eq_gamma : 1 / slopeS = 8 * resonanceSlope - 6 := by
  rw [inv_slopeS]
  simp only [resonanceSlope]
  ring

private lemma fract_nat_mul_fract (m : ℕ) (z : ℝ) :
    Int.fract ((m : ℝ) * Int.fract z) = Int.fract ((m : ℝ) * z) := by
  have h : (m : ℝ) * z = (((m : ℤ) * ⌊z⌋ : ℤ) : ℝ) + (m : ℝ) * Int.fract z := by
    simp only [Int.fract]
    push_cast
    ring
  rw [h, Int.fract_intCast_add]

private lemma fract_div_r_eq (x : ℕ) :
    Int.fract ((x : ℝ) / slopeR) = Int.fract (7 * Int.fract ((x : ℝ) * resonanceSlope)) := by
  have h7 : (7 : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
  rw [h7, fract_nat_mul_fract 7]
  have h : (x : ℝ) / slopeR =
      ((-5 * (x : ℤ) : ℤ) : ℝ) + ((7 : ℕ) : ℝ) * ((x : ℝ) * resonanceSlope) := by
    rw [div_eq_mul_one_div, inv_r_eq_gamma]
    push_cast
    ring
  rw [h, Int.fract_intCast_add]

private lemma fract_div_s_eq (x : ℕ) :
    Int.fract ((x : ℝ) / slopeS) = Int.fract (8 * Int.fract ((x : ℝ) * resonanceSlope)) := by
  have h8 : (8 : ℝ) = ((8 : ℕ) : ℝ) := by norm_num
  rw [h8, fract_nat_mul_fract 8]
  have h : (x : ℝ) / slopeS =
      ((-6 * (x : ℤ) : ℤ) : ℝ) + ((8 : ℕ) : ℝ) * ((x : ℝ) * resonanceSlope) := by
    rw [div_eq_mul_one_div, inv_s_eq_gamma]
    push_cast
    ring
  rw [h, Int.fract_intCast_add]

private lemma fract_eq_sub_int {z : ℝ} (k : ℤ) (h1 : (k : ℝ) ≤ z) (h2 : z < (k : ℝ) + 1) :
    Int.fract z = z - (k : ℝ) := by
  have hfl : ⌊z⌋ = k := Int.floor_eq_iff.mpr ⟨h1, h2⟩
  simp [Int.fract, hfl]

private lemma joint_fract_imp_window {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (ha : 1 - 1 / slopeR < Int.fract (7 * t)) (hb : 1 - 1 / slopeS < Int.fract (8 * t)) :
    InResonanceWindow t := by
  rw [inv_slopeR] at ha
  rw [inv_slopeS] at hb
  have hs2 := sqrt2_bounds
  rcases lt_or_ge t (1 / 8) with h1 | h1
  · rw [fract_eq_sub_int 0 (by norm_num; linarith) (by norm_num; linarith)] at hb
    exact Or.inl ⟨by norm_num at hb; linarith, h1⟩
  rcases lt_or_ge t (1 / 7) with h2 | h2
  · rw [fract_eq_sub_int 1 (by norm_num; linarith) (by norm_num; linarith)] at hb
    norm_num at hb; linarith
  rcases lt_or_ge t (1 / 4) with h3 | h3
  · rw [fract_eq_sub_int 1 (by norm_num; linarith) (by norm_num; linarith)] at ha
    exact Or.inr (Or.inl ⟨by norm_num at ha; linarith, h3⟩)
  rcases lt_or_ge t (2 / 7) with h4 | h4
  · rw [fract_eq_sub_int 2 (by norm_num; linarith) (by norm_num; linarith)] at hb
    norm_num at hb; linarith
  rcases lt_or_ge t (3 / 8) with h5 | h5
  · rw [fract_eq_sub_int 2 (by norm_num; linarith) (by norm_num; linarith)] at ha
    exact Or.inr (Or.inr (Or.inl ⟨by norm_num at ha; linarith, h5⟩))
  rcases lt_or_ge t (3 / 7) with h6 | h6
  · rw [fract_eq_sub_int 3 (by norm_num; linarith) (by norm_num; linarith)] at hb
    norm_num at hb; linarith
  rcases lt_or_ge t (1 / 2) with h7 | h7
  · rw [fract_eq_sub_int 3 (by norm_num; linarith) (by norm_num; linarith)] at ha
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num at ha; linarith, h7⟩)))
  rcases lt_or_ge t (4 / 7) with h8 | h8
  · rw [fract_eq_sub_int 4 (by norm_num; linarith) (by norm_num; linarith)] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num at hb; linarith, h8⟩))))
  rcases lt_or_ge t (5 / 8) with h9 | h9
  · rw [fract_eq_sub_int 4 (by norm_num; linarith) (by norm_num; linarith)] at ha
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num at ha; linarith, h9⟩)))))
  rcases lt_or_ge t (5 / 7) with h10 | h10
  · rw [fract_eq_sub_int 5 (by norm_num; linarith) (by norm_num; linarith)] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨by norm_num at hb; linarith, h10⟩))))))
  rcases lt_or_ge t (3 / 4) with h11 | h11
  · rw [fract_eq_sub_int 5 (by norm_num; linarith) (by norm_num; linarith)] at ha
    norm_num at ha; linarith
  rcases lt_or_ge t (6 / 7) with h12 | h12
  · rw [fract_eq_sub_int 6 (by norm_num; linarith) (by norm_num; linarith)] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨by norm_num at hb; linarith, h12⟩)))))))
  rcases lt_or_ge t (7 / 8) with h13 | h13
  · rw [fract_eq_sub_int 6 (by norm_num; linarith) (by norm_num; linarith)] at ha
    norm_num at ha; linarith
  · rw [fract_eq_sub_int 7 (by norm_num; linarith) (by norm_num; linarith)] at hb
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨by norm_num at hb; linarith, ht1⟩)))))))

private lemma window_imp_joint_fract {t : ℝ} (hw : InResonanceWindow t) :
    1 - 1 / slopeR < Int.fract (7 * t) ∧ 1 - 1 / slopeS < Int.fract (8 * t) := by
  rw [inv_slopeR, inv_slopeS]
  have hs2 := sqrt2_bounds
  rcases hw with h | h | h | h | h | h | h | h | h
  · rw [fract_eq_sub_int 0 (by norm_num; linarith) (by norm_num; linarith),
        fract_eq_sub_int 0 (by norm_num; linarith) (by norm_num; linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rw [fract_eq_sub_int 1 (by norm_num; linarith) (by norm_num; linarith),
        fract_eq_sub_int 1 (by norm_num; linarith) (by norm_num; linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rw [fract_eq_sub_int 2 (by norm_num; linarith) (by norm_num; linarith),
        fract_eq_sub_int 2 (by norm_num; linarith) (by norm_num; linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rw [fract_eq_sub_int 3 (by norm_num; linarith) (by norm_num; linarith),
        fract_eq_sub_int 3 (by norm_num; linarith) (by norm_num; linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rw [fract_eq_sub_int 3 (by norm_num; linarith) (by norm_num; linarith),
        fract_eq_sub_int 4 (by norm_num; linarith) (by norm_num; linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rw [fract_eq_sub_int 4 (by norm_num; linarith) (by norm_num; linarith),
        fract_eq_sub_int 4 (by norm_num; linarith) (by norm_num; linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rw [fract_eq_sub_int 4 (by norm_num; linarith) (by norm_num; linarith),
        fract_eq_sub_int 5 (by norm_num; linarith) (by norm_num; linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rw [fract_eq_sub_int 5 (by norm_num; linarith) (by norm_num; linarith),
        fract_eq_sub_int 6 (by norm_num; linarith) (by norm_num; linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rw [fract_eq_sub_int 6 (by norm_num; linarith) (by norm_num; linarith),
        fract_eq_sub_int 7 (by norm_num; linarith) (by norm_num; linarith)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩

private lemma joint_fract_iff_window {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - 1 / slopeR < Int.fract (7 * t) ∧ 1 - 1 / slopeS < Int.fract (8 * t)) ↔
      InResonanceWindow t :=
  ⟨fun ⟨ha, hb⟩ => joint_fract_imp_window ht0 ht1 ha hb, window_imp_joint_fract⟩

/-- Universal single-rotation resonance reduction: for every positive integer `x >= 1`,
`x` belongs to the Beatty intersection `A356052` if and only if `Int.fract (x * gamma)` lies
in the 9-interval open window `InResonanceWindow`, where `gamma = (10 + sqrt 2) / 14`. -/
theorem single_rotation_resonance_iff (x : ℕ) (hx : 1 ≤ x) :
    InA356052 x ↔ InResonanceWindow (Int.fract ((x : ℝ) * resonanceSlope)) := by
  obtain ⟨hr, hs, _, _⟩ := slope_gt_one
  simp only [InA356052, inBeattySet_iff_fract hr slopeR_irr hx,
    inBeattySet_iff_fract hs slopeS_irr hx, fract_div_r_eq, fract_div_s_eq]
  exact joint_fract_iff_window (Int.fract_nonneg _) (Int.fract_lt_one _)

private noncomputable def winL : ℕ → ℝ
  | 0 => (9 : ℝ) / 56 - Real.sqrt 2 / 14
  | 1 => (2 : ℝ) / 7 - Real.sqrt 2 / 14
  | 2 => (3 : ℝ) / 7 - Real.sqrt 2 / 14
  | 3 => (4 : ℝ) / 7 - Real.sqrt 2 / 14
  | 4 => (37 : ℝ) / 56 - Real.sqrt 2 / 14
  | 5 => (5 : ℝ) / 7 - Real.sqrt 2 / 14
  | 6 => (11 : ℝ) / 14 - Real.sqrt 2 / 14
  | 7 => (51 : ℝ) / 56 - Real.sqrt 2 / 14
  | _ => (29 : ℝ) / 28 - Real.sqrt 2 / 14

private noncomputable def winR : ℕ → ℝ
  | 0 => (1 : ℝ) / 8
  | 1 => (1 : ℝ) / 4
  | 2 => (3 : ℝ) / 8
  | 3 => (1 : ℝ) / 2
  | 4 => (4 : ℝ) / 7
  | 5 => (5 : ℝ) / 8
  | 6 => (5 : ℝ) / 7
  | 7 => (6 : ℝ) / 7
  | _ => (1 : ℝ)

private lemma win_bounds_all {i : ℕ} (hi : i < 9) :
    0 < winL i ∧ winL i < winR i ∧ winR i ≤ 1 := by
  have h := sqrt2_bounds
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [winL, winR] <;> exact ⟨by linarith, by linarith, by linarith⟩

private lemma win_mono_sep {i j : ℕ} (hij : i < j) (hj : j < 9) : winR i ≤ winL j := by
  have h := sqrt2_bounds
  have hstep : ∀ k : ℕ, k < 8 → winR k ≤ winL (k + 1) := by
    intro k hk
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [winL, winR] <;> linarith
  induction hij with
  | refl => exact hstep i (by omega)
  | @step m _ ih =>
    have h1 := ih (by omega)
    have h2 := (win_bounds_all (i := m) (by omega)).2.1
    have h3 := hstep m (by omega)
    linarith

private lemma win_disjoint {i j : ℕ} (hi9 : i < 9) (hj9 : j < 9) (hij : i ≠ j) {t : ℝ}
    (hi : winL i < t ∧ t < winR i) (hj : winL j < t ∧ t < winR j) : False := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [win_mono_sep hlt hj9]
  · linarith [win_mono_sep hgt hi9]

private lemma inResonanceWindow_iff_fin (t : ℝ) :
    InResonanceWindow t ↔ ∃ i : ℕ, i < 9 ∧ winL i < t ∧ t < winR i := by
  constructor
  · rintro (h | h | h | h | h | h | h | h | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
    · exact ⟨4, by omega, h⟩
    · exact ⟨5, by omega, h⟩
    · exact ⟨6, by omega, h⟩
    · exact ⟨7, by omega, h⟩
    · exact ⟨8, by omega, h⟩
  · rintro ⟨i, hi9, hi⟩
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi)))))))

private lemma win_measure_sum :
    ∑ i ∈ Finset.range 9, (winR i - winL i) = (18 * Real.sqrt 2 - 15) / 28 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, winL, winR]
  ring

/-! ### Continued-fraction convergents of `gamma`, Pell block drift, and Ostrowski discrepancy -/

private def convP : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | m + 3 => 2 * convP (m + 2) + convP (m + 1)

private def convQ : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 5
  | m + 3 => 2 * convQ (m + 2) + convQ (m + 1)

private lemma convQ_pos : ∀ m : ℕ, 1 ≤ convQ m
  | 0 => by simp [convQ]
  | 1 => by simp [convQ]
  | 2 => by simp [convQ]
  | m + 3 => by
    have h := convQ_pos (m + 2)
    simp only [convQ]
    omega

private lemma convQ_ge_pow : ∀ m : ℕ, 1 ≤ m → 2 ^ (m - 1) ≤ convQ m
  | 0, h => by omega
  | 1, _ => by simp [convQ]
  | 2, _ => by simp [convQ]
  | m + 3, _ => by
    have h1 : 2 ^ (m + 1) ≤ convQ (m + 2) := convQ_ge_pow (m + 2) (by omega)
    have h2 := convQ_pos (m + 1)
    change 2 ^ (m + 2) ≤ 2 * convQ (m + 2) + convQ (m + 1)
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    rw [hpow]
    omega

private lemma convQ_mono : ∀ m : ℕ, 1 ≤ m → convQ m < convQ (m + 1)
  | 0, h => by omega
  | 1, _ => by simp [convQ]
  | m + 2, _ => by
    have h1 := convQ_pos (m + 2)
    have h2 := convQ_pos (m + 1)
    simp only [convQ]
    omega

private lemma conv_det : ∀ m : ℕ,
    (convP (m + 1) : ℤ) * (convQ m : ℤ) - (convP m : ℤ) * (convQ (m + 1) : ℤ) = (-1 : ℤ) ^ m
  | 0 => by simp [convP, convQ]
  | 1 => by simp [convP, convQ]
  | m + 2 => by
    have ih := conv_det (m + 1)
    simp only [convP, convQ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    calc (2 * (convP (m + 2) : ℤ) + convP (m + 1)) * convQ (m + 2) -
          convP (m + 2) * (2 * convQ (m + 2) + convQ (m + 1))
        = -((convP (m + 2) : ℤ) * convQ (m + 1) - convP (m + 1) * convQ (m + 2)) := by ring
      _ = -((-1 : ℤ) ^ (m + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (m + 2) := by ring

private lemma conv_coprime (m : ℕ) : Nat.Coprime (convP m) (convQ m) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (convP m) (convQ m)
  have hgp : (g : ℤ) ∣ (convP m : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hgq : (g : ℤ) ∣ (convQ m : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hdvd : (g : ℤ) ∣ (-1 : ℤ) ^ m := by
    rw [← conv_det m]
    exact dvd_sub (dvd_mul_of_dvd_right hgq _) (dvd_mul_of_dvd_left hgp _)
  have hdvd1 : (g : ℤ) ∣ 1 := by
    rcases neg_one_pow_eq_or ℤ m with h | h
    · rwa [h] at hdvd
    · rw [h] at hdvd
      exact dvd_neg.mp hdvd
  have hle : (g : ℤ) ≤ 1 := Int.le_of_dvd (by omega) hdvd1
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right _ (convQ_pos m)
  omega

private def convA (m : ℕ) : ℤ :=
  14 * (convP m : ℤ) - 10 * (convQ m : ℤ)

private lemma convA_rec (m : ℕ) :
    convA (m + 3) = 2 * convA (m + 2) + convA (m + 1) := by
  simp only [convA, convP, convQ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma conv_pell_pair : ∀ m : ℕ, 1 ≤ m →
    convA m ^ 2 - 2 * (convQ m : ℤ) ^ 2 = (-1 : ℤ) ^ (m - 1) * 14 ∧
    convA (m + 1) * convA m - 2 * (convQ (m + 1) : ℤ) * (convQ m : ℤ) =
      (-1 : ℤ) ^ (m - 1) * 14
  | 0, h => by omega
  | 1, _ => by dsimp only [convA, convP, convQ]; norm_num
  | 2, _ => by dsimp only [convA, convP, convQ]; norm_num
  | m + 3, _ => by
    obtain ⟨h1, h2⟩ := conv_pell_pair (m + 2) (by omega)
    obtain ⟨h0, h2'⟩ := conv_pell_pair (m + 1) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega] at h1 h2
    rw [show m + 1 - 1 = m by omega] at h0 h2'
    rw [show m + 3 - 1 = m + 2 by omega]
    have hpow1 : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ (m + 2)) := by ring
    have hpow0 : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m + 2) := by ring
    have h3 : convA (m + 3) ^ 2 - 2 * (convQ (m + 3) : ℤ) ^ 2 = (-1 : ℤ) ^ (m + 2) * 14 := by
      have hs : convA (m + 3) ^ 2 - 2 * (convQ (m + 3) : ℤ) ^ 2 =
          4 * (convA (m + 2) ^ 2 - 2 * (convQ (m + 2) : ℤ) ^ 2) +
          4 * (convA (m + 2) * convA (m + 1) - 2 * (convQ (m + 2) : ℤ) * convQ (m + 1)) +
          (convA (m + 1) ^ 2 - 2 * (convQ (m + 1) : ℤ) ^ 2) := by
        rw [convA_rec]
        simp only [convQ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hs, h1, h2', h0, hpow0, hpow1]
      ring
    refine ⟨h3, ?_⟩
    have hstep : convA (m + 4) * convA (m + 3) - 2 * (convQ (m + 4) : ℤ) * convQ (m + 3) =
        2 * (convA (m + 3) ^ 2 - 2 * (convQ (m + 3) : ℤ) ^ 2) +
        (convA (m + 3) * convA (m + 2) - 2 * (convQ (m + 3) : ℤ) * convQ (m + 2)) := by
      rw [convA_rec (m + 1)]
      simp only [convQ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hstep, h3, h2, hpow1]
    ring

private lemma convA_pos : ∀ m : ℕ, 1 ≤ m → 0 < convA m
  | 0, h => by omega
  | 1, _ => by dsimp only [convA, convP, convQ]; norm_num
  | 2, _ => by dsimp only [convA, convP, convQ]; norm_num
  | m + 3, _ => by
    have h1 := convA_pos (m + 2) (by omega)
    have h2 := convA_pos (m + 1) (by omega)
    rw [convA_rec]
    omega

private lemma conv_approx_err {m : ℕ} (hm : 3 ≤ m) :
    (convQ m : ℝ) * |(convQ m : ℝ) * resonanceSlope - (convP m : ℝ)| < (71 : ℝ) / 200 := by
  have hpell := (conv_pell_pair m (by omega)).1
  have hqm : 27 ≤ convQ m ∨ m = 3 := by
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact Or.inr rfl
    · left
      have hm4 : 4 ≤ m := hlt
      rcases eq_or_lt_of_le hm4 with rfl | _
      · simp [convQ]
      · have h4 : convQ 4 = 27 := by simp [convQ]
        have hmono : ∀ a b, 1 ≤ a → a ≤ b → convQ a ≤ convQ b := by
          intro a b ha hab
          induction hab with
          | refl => exact le_rfl
          | @step c hac ih =>
            exact le_of_lt (lt_of_le_of_lt ih (convQ_mono c (le_trans ha hac)))
        have := hmono 4 m (by omega) (by omega)
        omega
  have hdiff : ((convA m : ℝ) - Real.sqrt 2 * (convQ m : ℝ)) *
      ((convA m : ℝ) + Real.sqrt 2 * (convQ m : ℝ)) =
      (convA m : ℝ) ^ 2 - 2 * (convQ m : ℝ) ^ 2 := by
    nlinarith [sq2_eq]
  have habs_sq : |(convA m : ℝ) ^ 2 - 2 * (convQ m : ℝ) ^ 2| = 14 := by
    have hcast : (convA m : ℝ) ^ 2 - 2 * (convQ m : ℝ) ^ 2 = ((-1 : ℝ) ^ (m - 1)) * 14 := by
      exact_mod_cast hpell
    rw [hcast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    norm_num
  have hApos : (0 : ℝ) < (convA m : ℝ) := by exact_mod_cast convA_pos m (by omega)
  have hQpos : (0 : ℝ) < (convQ m : ℝ) := by exact_mod_cast convQ_pos m
  have hsum_pos : 0 < (convA m : ℝ) + Real.sqrt 2 * (convQ m : ℝ) := by
    have := sqrt2_bounds.1
    nlinarith
  have hrel : (convQ m : ℝ) * resonanceSlope - (convP m : ℝ) =
      -(((convA m : ℝ) - Real.sqrt 2 * (convQ m : ℝ)) / 14) := by
    simp only [convA, resonanceSlope, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]
    ring
  have habs_prod : |(convA m : ℝ) - Real.sqrt 2 * (convQ m : ℝ)| *
      ((convA m : ℝ) + Real.sqrt 2 * (convQ m : ℝ)) = 14 := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff, habs_sq]
  have htarget : 200 * (convQ m : ℝ) < 71 * ((convA m : ℝ) + Real.sqrt 2 * (convQ m : ℝ)) := by
    have hs2 := sqrt2_bounds
    rcases hqm with hq27 | rfl
    · have hq27r : (27 : ℝ) ≤ (convQ m : ℝ) := by exact_mod_cast hq27
      have hA_sq : 2 * (convQ m : ℝ) ^ 2 - 14 ≤ (convA m : ℝ) ^ 2 := by
        have := (abs_le.mp (le_of_eq habs_sq)).1
        linarith
      have hA_lb : (1407 : ℝ) / 1000 * (convQ m : ℝ) < (convA m : ℝ) := by
        have hsq_cmp : ((1407 : ℝ) / 1000 * (convQ m : ℝ)) ^ 2 < (convA m : ℝ) ^ 2 := by
          nlinarith
        by_contra hle
        have hnn : 0 ≤ (1407 : ℝ) / 1000 * (convQ m : ℝ) := by positivity
        nlinarith
      have hsq_lb : (14142135 : ℝ) / 10000000 * (convQ m : ℝ) <
          Real.sqrt 2 * (convQ m : ℝ) := mul_lt_mul_of_pos_right hs2.1 hQpos
      linarith
    · dsimp only [convA, convP, convQ]
      norm_num
      linarith
  rw [hrel, abs_neg, abs_div, show |(14 : ℝ)| = 14 by norm_num, ← mul_div_assoc,
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 14)]
  nlinarith

private lemma conv9_vals :
    convP 9 = 1801 ∧ convQ 9 = 2209 ∧
      (convQ 9 : ℝ) * resonanceSlope < (convP 9 : ℝ) := by
  have hp : convP 9 = 1801 := by simp [convP]
  have hq : convQ 9 = 2209 := by simp [convQ]
  refine ⟨hp, hq, ?_⟩
  rw [hp, hq]
  simp only [resonanceSlope]
  have h := sqrt2_bounds.2
  have h1 : (2209 : ℝ) * Real.sqrt 2 < 3124 := by
    have : Real.sqrt 2 ^ 2 = 2 := sq2_eq
    have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  linarith

private lemma mod_mul_surj {p q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q) (m : ℤ) :
    ∃ t : ℕ, t < q ∧ (q : ℤ) ∣ ((t : ℤ) * (p : ℤ) - m) := by
  let f : ℕ → ℕ := fun t => (t * p) % q
  have hinj : Set.InjOn f (Finset.range q) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have hmod : a * p ≡ b * p [MOD q] := hab
    have hdvd : q ∣ (if a ≤ b then b - a else a - b) * p := by
      rcases le_or_gt a b with h | h
      · simp only [h, ↓reduceIte]
        have : a * p ≤ b * p := Nat.mul_le_mul_right p h
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' this).mp hmod
      · simp only [not_le.mpr h, ↓reduceIte]
        have : b * p ≤ a * p := Nat.mul_le_mul_right p (le_of_lt h)
        rw [Nat.sub_mul]
        exact (Nat.modEq_iff_dvd' this).mp hmod.symm
    have hdvd2 : q ∣ (if a ≤ b then b - a else a - b) := hcop.symm.dvd_of_dvd_mul_right hdvd
    rcases le_or_gt a b with h | h
    · simp only [h, ↓reduceIte] at hdvd2
      rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd2
        omega
    · simp only [not_le.mpr h, ↓reduceIte] at hdvd2
      have := Nat.le_of_dvd (by omega) hdvd2
      omega
  have himg_sub : (Finset.range q).image f ⊆ Finset.range q := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have himg_eq : (Finset.range q).image f = Finset.range q :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hinj])
  set r : ℕ := (m % (q : ℤ)).toNat
  have hr_lt : r < q := by
    have h1 : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (by omega)
    have h2 : m % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos m (by omega)
    omega
  have hr_mem : r ∈ (Finset.range q).image f := by
    rw [himg_eq]
    exact Finset.mem_range.mpr hr_lt
  obtain ⟨t, ht, hft⟩ := Finset.mem_image.mp hr_mem
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  have h1 : ((t : ℤ) * (p : ℤ)) % (q : ℤ) = (r : ℤ) := by
    have hnat : ((t * p) % q : ℕ) = r := hft
    have hcast : (((t * p) % q : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast hnat
    simpa [Int.natCast_emod] using hcast
  have h2 : m % (q : ℤ) = (r : ℤ) := by
    have hnn : 0 ≤ m % (q : ℤ) := Int.emod_nonneg m (by omega)
    omega
  exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1, h2, sub_self, Int.zero_emod])

private lemma interval_grid_lower {p q c : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    {ε L R : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hR : R ≤ 1)
    (herr : (q : ℝ) * |(q : ℝ) * resonanceSlope - (p : ℝ)| < ε)
    (hwidth : (c : ℝ) + ε < (q : ℝ) * (R - L)) (z₀ : ℝ) :
    c ≤ ((Finset.range q).filter (fun t : ℕ =>
      L < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
        Int.fract (z₀ + (t : ℝ) * resonanceSlope) < R)).card := by
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · exact Nat.zero_le _
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hc_le_q : c ≤ q := by
    have : (c : ℝ) < (q : ℝ) := by nlinarith
    exact_mod_cast le_of_lt this
  set δ : ℝ := resonanceSlope - (p : ℝ) / (q : ℝ)
  have hδ_abs : (q : ℝ) * |δ| < ε / (q : ℝ) := by
    have h1 : (q : ℝ) * δ = (q : ℝ) * resonanceSlope - (p : ℝ) := by
      dsimp only [δ]
      field_simp
    have h2 : (q : ℝ) * |(q : ℝ) * δ| < ε := by rwa [h1]
    rw [abs_mul, abs_of_pos hq0] at h2
    rw [lt_div_iff₀ hq0]
    nlinarith
  set a : ℝ := if δ < 0 then (q : ℝ) * L + ε else (q : ℝ) * L
  set m₀ : ℤ := ⌊a - (q : ℝ) * z₀⌋ + 1
  set S : Finset ℕ := (Finset.range q).filter (fun t : ℕ =>
    L < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
      Int.fract (z₀ + (t : ℝ) * resonanceSlope) < R)
  have hex : ∀ j : ℕ, j < c →
      ∃ t ∈ S, (q : ℤ) ∣ ((t : ℤ) * (p : ℤ) - (m₀ + (j : ℤ))) := by
    intro j hj
    obtain ⟨t, ht_lt, hdvd⟩ := mod_mul_surj hq hcop (m₀ + (j : ℤ))
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, ?_⟩, hdvd⟩
    obtain ⟨u, hu⟩ := hdvd
    have htp : (t : ℝ) * (p : ℝ) = (m₀ : ℝ) + (j : ℝ) + (q : ℝ) * (u : ℝ) := by
      have hi : (t : ℤ) * (p : ℤ) = m₀ + (j : ℤ) + (q : ℤ) * u := by linarith
      exact_mod_cast hi
    set w : ℝ := z₀ + ((m₀ : ℝ) + (j : ℝ)) / (q : ℝ) + (t : ℝ) * δ
    have hdecomp : z₀ + (t : ℝ) * resonanceSlope = (u : ℝ) + w := by
      dsimp only [w, δ]
      field_simp
      linarith
    have hm0_gt : a - (q : ℝ) * z₀ < (m₀ : ℝ) := by
      dsimp only [m₀]
      push_cast
      exact Int.lt_floor_add_one _
    have hm0_le : (m₀ : ℝ) ≤ a - (q : ℝ) * z₀ + 1 := by
      dsimp only [m₀]
      push_cast
      linarith [Int.floor_le (a - (q : ℝ) * z₀)]
    have hj_le : (j : ℝ) ≤ (c : ℝ) - 1 := by
      have hc1 : (j : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (show j + 1 ≤ c by omega)
      linarith
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have ht_lt_r : (t : ℝ) < (q : ℝ) := by exact_mod_cast ht_lt
    have htδ : |(t : ℝ) * δ| < ε / (q : ℝ) := by
      rw [abs_mul, abs_of_nonneg ht_nn]
      have : (t : ℝ) * |δ| ≤ (q : ℝ) * |δ| :=
        mul_le_mul_of_nonneg_right (le_of_lt ht_lt_r) (abs_nonneg δ)
      linarith
    have hwL : L < w := by
      by_cases hneg : δ < 0
      · have ha : a = (q : ℝ) * L + ε := if_pos hneg
        have htd_gt : -(ε / (q : ℝ)) < (t : ℝ) * δ := (abs_lt.mp htδ).1
        have h2 : L + ε / (q : ℝ) < z₀ + ((m₀ : ℝ) + (j : ℝ)) / (q : ℝ) := by
          field_simp
          linarith
        dsimp only [w]
        linarith
      · have ha : a = (q : ℝ) * L := if_neg hneg
        have htd_nn : 0 ≤ (t : ℝ) * δ := mul_nonneg ht_nn (not_lt.mp hneg)
        have h2 : L < z₀ + ((m₀ : ℝ) + (j : ℝ)) / (q : ℝ) := by
          field_simp
          linarith
        dsimp only [w]
        linarith
    have hwR : w < R := by
      by_cases hneg : δ < 0
      · have ha : a = (q : ℝ) * L + ε := if_pos hneg
        have htd_le : (t : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn (le_of_lt hneg)
        have h2 : z₀ + ((m₀ : ℝ) + (j : ℝ)) / (q : ℝ) < R := by
          field_simp
          linarith
        dsimp only [w]
        linarith
      · have ha : a = (q : ℝ) * L := if_neg hneg
        have htd_lt : (t : ℝ) * δ < ε / (q : ℝ) := (abs_lt.mp htδ).2
        have h2 : z₀ + ((m₀ : ℝ) + (j : ℝ)) / (q : ℝ) < R - ε / (q : ℝ) := by
          field_simp
          linarith
        dsimp only [w]
        linarith
    have hfr : Int.fract (z₀ + (t : ℝ) * resonanceSlope) = w := by
      rw [hdecomp, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr]
    exact ⟨hwL, hwR⟩
  let g : ℕ → ℕ := fun t => (((t : ℤ) * (p : ℤ) - m₀) % (q : ℤ)).toNat
  have hsub : Finset.range c ⊆ S.image g := by
    intro j hj
    have hjc : j < c := Finset.mem_range.mp hj
    obtain ⟨t, htS, hdvd⟩ := hex j hjc
    refine Finset.mem_image.mpr ⟨t, htS, ?_⟩
    have hmod : ((t : ℤ) * (p : ℤ) - m₀) % (q : ℤ) = (j : ℤ) % (q : ℤ) := by
      obtain ⟨u, hu⟩ := hdvd
      have : (t : ℤ) * (p : ℤ) - m₀ = (j : ℤ) + u * (q : ℤ) := by linarith
      rw [this, Int.add_mul_emod_self_right]
    have hjq : (j : ℤ) % (q : ℤ) = (j : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    dsimp only [g]
    rw [hmod, hjq]
    omega
  calc c = (Finset.range c).card := (Finset.card_range c).symm
    _ ≤ (S.image g).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le

private lemma interval_grid_upper {p q c : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    {ε L R : ℝ} (_hε : 0 < ε) (_hL : 0 ≤ L) (_hR : R ≤ 1)
    (herr : (q : ℝ) * |(q : ℝ) * resonanceSlope - (p : ℝ)| < ε)
    (hwidth : (q : ℝ) * (R - L) + ε ≤ (c : ℝ)) (z₀ : ℝ) :
    ((Finset.range q).filter (fun t : ℕ =>
      L < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
        Int.fract (z₀ + (t : ℝ) * resonanceSlope) < R)).card ≤ c := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set δ : ℝ := resonanceSlope - (p : ℝ) / (q : ℝ)
  have hδ_abs : (q : ℝ) * |δ| < ε / (q : ℝ) := by
    have h1 : (q : ℝ) * δ = (q : ℝ) * resonanceSlope - (p : ℝ) := by
      dsimp only [δ]
      field_simp
    have h2 : (q : ℝ) * |(q : ℝ) * δ| < ε := by rwa [h1]
    rw [abs_mul, abs_of_pos hq0] at h2
    rw [lt_div_iff₀ hq0]
    nlinarith
  set S : Finset ℕ := (Finset.range q).filter (fun t : ℕ =>
    L < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
      Int.fract (z₀ + (t : ℝ) * resonanceSlope) < R)
  set a : ℝ := if δ < 0 then (q : ℝ) * L else (q : ℝ) * L - ε
  set m₀ : ℤ := ⌊a - (q : ℝ) * z₀⌋ + 1
  let M : ℕ → ℤ := fun t => (t : ℤ) * (p : ℤ) - (q : ℤ) * ⌊z₀ + (t : ℝ) * resonanceSlope⌋
  have hM_in : ∀ t ∈ S, m₀ ≤ M t ∧ M t < m₀ + (c : ℤ) := by
    intro t ht
    obtain ⟨htr, htL, htR⟩ := Finset.mem_filter.mp ht
    have ht_lt : t < q := Finset.mem_range.mp htr
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have ht_lt_r : (t : ℝ) < (q : ℝ) := by exact_mod_cast ht_lt
    have htδ : |(t : ℝ) * δ| < ε / (q : ℝ) := by
      rw [abs_mul, abs_of_nonneg ht_nn]
      have : (t : ℝ) * |δ| ≤ (q : ℝ) * |δ| :=
        mul_le_mul_of_nonneg_right (le_of_lt ht_lt_r) (abs_nonneg δ)
      linarith
    have hM_eq : (M t : ℝ) = (q : ℝ) * (Int.fract (z₀ + (t : ℝ) * resonanceSlope) -
        (t : ℝ) * δ - z₀) := by
      dsimp only [M, δ]
      rw [Int.fract]
      push_cast
      field_simp
      ring
    have hgt : a - (q : ℝ) * z₀ < (M t : ℝ) := by
      rw [hM_eq]
      by_cases hneg : δ < 0
      · have ha : a = (q : ℝ) * L := if_pos hneg
        have htd : (t : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn (le_of_lt hneg)
        nlinarith
      · have ha : a = (q : ℝ) * L - ε := if_neg hneg
        have htd : (t : ℝ) * δ < ε / (q : ℝ) := (abs_lt.mp htδ).2
        have hq_td : (q : ℝ) * ((t : ℝ) * δ) < ε := by
          have := (lt_div_iff₀ hq0).mp htd
          linarith
        nlinarith
    have hlt : (M t : ℝ) < a - (q : ℝ) * z₀ + (c : ℝ) := by
      rw [hM_eq]
      by_cases hneg : δ < 0
      · have ha : a = (q : ℝ) * L := if_pos hneg
        have htd : -(ε / (q : ℝ)) < (t : ℝ) * δ := (abs_lt.mp htδ).1
        have hq_td : -ε < (q : ℝ) * ((t : ℝ) * δ) := by
          have hm := mul_lt_mul_of_pos_right htd hq0
          rw [neg_mul, div_mul_cancel₀ _ hq0.ne'] at hm
          linarith
        nlinarith
      · have ha : a = (q : ℝ) * L - ε := if_neg hneg
        have htd : 0 ≤ (t : ℝ) * δ := mul_nonneg ht_nn (not_lt.mp hneg)
        nlinarith
    have hm0_le : m₀ ≤ M t := by
      have : ⌊a - (q : ℝ) * z₀⌋ < M t := Int.floor_lt.mpr hgt
      omega
    have hm0_ge : a - (q : ℝ) * z₀ ≤ (m₀ : ℝ) := by
      dsimp only [m₀]
      push_cast
      exact le_of_lt (Int.lt_floor_add_one _)
    have hMt_lt : (M t : ℝ) < (m₀ : ℝ) + (c : ℝ) := by linarith
    have hMt_lt_z : M t < m₀ + (c : ℤ) := by exact_mod_cast hMt_lt
    exact ⟨hm0_le, hMt_lt_z⟩
  have hM_inj : Set.InjOn (fun t : ℕ => (M t - m₀).toNat) S := by
    intro t1 ht1 t2 ht2 heq
    have h1 := hM_in t1 ht1
    have h2 := hM_in t2 ht2
    have heq_n : (M t1 - m₀).toNat = (M t2 - m₀).toNat := heq
    have hMeq : M t1 = M t2 := by omega
    have hdvd_z : (q : ℤ) ∣ ((t1 : ℤ) - (t2 : ℤ)) * (p : ℤ) := by
      refine ⟨⌊z₀ + (t1 : ℝ) * resonanceSlope⌋ - ⌊z₀ + (t2 : ℝ) * resonanceSlope⌋, ?_⟩
      dsimp only [M] at hMeq
      linarith
    have ht1q : t1 < q := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
    have ht2q : t2 < q := Finset.mem_range.mp (Finset.mem_filter.mp ht2).1
    rcases le_or_gt t1 t2 with hle | hgt'
    · have hdvd_n : q ∣ (t2 - t1) * p := by
        have : (q : ℤ) ∣ (((t2 - t1) * p : ℕ) : ℤ) := by
          obtain ⟨u, hu⟩ := hdvd_z
          refine ⟨-u, ?_⟩
          push_cast [hle]
          linarith
        exact Int.natCast_dvd_natCast.mp this
      have hd2 : q ∣ (t2 - t1) := hcop.symm.dvd_of_dvd_mul_right hdvd_n
      rcases Nat.eq_zero_or_pos (t2 - t1) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hd2; omega
    · have hdvd_n : q ∣ (t1 - t2) * p := by
        have : (q : ℤ) ∣ (((t1 - t2) * p : ℕ) : ℤ) := by
          obtain ⟨u, hu⟩ := hdvd_z
          refine ⟨u, ?_⟩
          push_cast [le_of_lt hgt']
          linarith
        exact Int.natCast_dvd_natCast.mp this
      have hd2 : q ∣ (t1 - t2) := hcop.symm.dvd_of_dvd_mul_right hdvd_n
      have := Nat.le_of_dvd (by omega) hd2
      omega
  have himg_sub : S.image (fun t : ℕ => (M t - m₀).toNat) ⊆ Finset.range c := by
    intro y hy
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hy
    have h := hM_in t htS
    exact Finset.mem_range.mpr (by omega)
  calc S.card = (S.image (fun t : ℕ => (M t - m₀).toNat)).card :=
        (Finset.card_image_of_injOn hM_inj).symm
    _ ≤ (Finset.range c).card := Finset.card_le_card himg_sub
    _ = c := Finset.card_range c

open scoped Classical in
private lemma window_card_eq_sum (q : ℕ) (z₀ : ℝ) :
    ((Finset.range q).filter (fun t : ℕ =>
      InResonanceWindow (Int.fract (z₀ + (t : ℝ) * resonanceSlope)))).card =
    ∑ i ∈ Finset.range 9, ((Finset.range q).filter (fun t : ℕ =>
      winL i < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
        Int.fract (z₀ + (t : ℝ) * resonanceSlope) < winR i)).card := by
  let S : ℕ → Finset ℕ := fun i => (Finset.range q).filter (fun t : ℕ =>
    winL i < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
      Int.fract (z₀ + (t : ℝ) * resonanceSlope) < winR i)
  have hpw : ∀ i ∈ Finset.range 9, ∀ j ∈ Finset.range 9, i ≠ j → Disjoint (S i) (S j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro t hti htj
    exact win_disjoint (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
      (Finset.mem_filter.mp hti).2 (Finset.mem_filter.mp htj).2
  have hunion : (Finset.range 9).biUnion S =
      (Finset.range q).filter (fun t : ℕ =>
        InResonanceWindow (Int.fract (z₀ + (t : ℝ) * resonanceSlope))) := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_range, S, Finset.mem_filter]
    rw [inResonanceWindow_iff_fin]
    exact ⟨fun ⟨i, hi, h1, h2⟩ => ⟨h1, i, hi, h2⟩,
      fun ⟨h1, i, hi, h2⟩ => ⟨i, hi, h1, h2⟩⟩
  rw [← hunion, Finset.card_biUnion (fun i hi j hj hij => hpw i hi j hj hij)]

private lemma block_2209_ge_817 (x₀ : ℕ) :
    817 ≤ Set.ncard {x : ℕ | x₀ + 1 ≤ x ∧ x ≤ x₀ + 2209 ∧ InA356052 x} := by
  classical
  obtain ⟨hp9, hq9, _⟩ := conv9_vals
  have herr9 := conv_approx_err (m := 9) (by omega)
  have hcop9 := conv_coprime 9
  rw [hp9, hq9] at herr9 hcop9
  set z₀ : ℝ := ((x₀ + 1 : ℕ) : ℝ) * resonanceSlope
  let lo : ℕ → ℕ
    | 0 => 143 | 1 => 143 | 2 => 104 | 3 => 65 | 4 => 25
    | 5 => 25 | 6 => 65 | 7 => 104 | _ => 143
  have hper : ∀ i ∈ Finset.range 9, lo i ≤ ((Finset.range 2209).filter (fun t : ℕ =>
      winL i < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
        Int.fract (z₀ + (t : ℝ) * resonanceSlope) < winR i)).card := by
    intro i hi
    have hi9 : i < 9 := Finset.mem_range.mp hi
    obtain ⟨hL0, _, hR1⟩ := win_bounds_all hi9
    apply interval_grid_lower (p := 1801) (q := 2209) (ε := (71 : ℝ) / 200)
      (by omega) hcop9 (by norm_num) (le_of_lt hL0) hR1 herr9
    have hs2 := sqrt2_bounds.1
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [lo, winL, winR] <;> push_cast <;> linarith
  have hsum : 817 ≤ ((Finset.range 2209).filter (fun t : ℕ =>
      InResonanceWindow (Int.fract (z₀ + (t : ℝ) * resonanceSlope)))).card := by
    rw [window_card_eq_sum]
    have h1 : ∑ i ∈ Finset.range 9, lo i = 817 := by
      simp [Finset.sum_range_succ, lo]
    rw [← h1]
    exact Finset.sum_le_sum hper
  set F : Finset ℕ := (Finset.range 2209).filter (fun t : ℕ =>
    InResonanceWindow (Int.fract (z₀ + (t : ℝ) * resonanceSlope)))
  set T : Set ℕ := {x : ℕ | x₀ + 1 ≤ x ∧ x ≤ x₀ + 2209 ∧ InA356052 x}
  have hT_fin : T.Finite :=
    (Set.finite_Icc (x₀ + 1) (x₀ + 2209)).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
  have himg : ((F.image (fun t : ℕ => x₀ + 1 + t)) : Set ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, F, Finset.mem_filter,
      Finset.mem_range] at hx
    obtain ⟨t, ⟨ht, hwin⟩, rfl⟩ := hx
    refine ⟨by omega, by omega, (single_rotation_resonance_iff _ (by omega)).mpr ?_⟩
    have : ((x₀ + 1 + t : ℕ) : ℝ) * resonanceSlope = z₀ + (t : ℝ) * resonanceSlope := by
      dsimp only [z₀]
      push_cast
      ring
    rwa [this]
  have hinj : Set.InjOn (fun t : ℕ => x₀ + 1 + t) F :=
    fun _ _ _ _ h => by dsimp only at h; omega
  calc 817 ≤ F.card := hsum
    _ = (F.image (fun t : ℕ => x₀ + 1 + t)).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((F.image (fun t : ℕ => x₀ + 1 + t)) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ T.ncard := Set.ncard_le_ncard himg hT_fin

private lemma inA356052_infinite : {x : ℕ | InA356052 x}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  have hcard := block_2209_ge_817 n
  have hne : {x : ℕ | n + 1 ≤ x ∧ x ≤ n + 2209 ∧ InA356052 x}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨x, hx1, _, hx52⟩ := hne
  exact ⟨x, hx52, by omega⟩

private lemma not_inA356052_zero : ¬ InA356052 0 := by
  rintro ⟨⟨n, hn, hfl⟩, _⟩
  have := beatty_pos slope_gt_one.1 hn
  omega

private lemma countUpTo_a356052_eq (k : ℕ) (hk : 1 ≤ k) :
    countUpTo InA356052 (a356052 k) = k := by
  classical
  have hset : {x : ℕ | 1 ≤ x ∧ x ≤ a356052 k ∧ InA356052 x} =
      (Nat.nth InA356052) '' (Set.Iio k) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨_, hxle, hx52⟩
      have hcnt_lt : Nat.count InA356052 x < k := by
        rcases eq_or_lt_of_le hxle with rfl | hlt
        · simp only [a356052, Nat.count_nth_of_infinite inA356052_infinite]
          omega
        · have h1 : Nat.count InA356052 x < Nat.count InA356052 (a356052 k) :=
            Nat.count_strict_mono hx52 hlt
          rw [a356052, Nat.count_nth_of_infinite inA356052_infinite] at h1
          omega
      exact ⟨Nat.count InA356052 x, hcnt_lt, Nat.nth_count hx52⟩
    · rintro ⟨i, hi, rfl⟩
      have hmi : InA356052 (Nat.nth InA356052 i) := Nat.nth_mem_of_infinite inA356052_infinite i
      have hpos : 1 ≤ Nat.nth InA356052 i := by
        rcases Nat.eq_zero_or_pos (Nat.nth InA356052 i) with h0 | hp
        · exfalso; rw [h0] at hmi; exact not_inA356052_zero hmi
        · exact hp
      have hle : Nat.nth InA356052 i ≤ a356052 k :=
        (Nat.nth_le_nth inA356052_infinite).mpr (by omega)
      exact ⟨hpos, hle, hmi⟩
  have hinj : Set.InjOn (Nat.nth InA356052) (Set.Iio k) :=
    fun _ _ _ _ h => (Nat.nth_injective inA356052_infinite) h
  rw [countUpTo, hset, hinj.ncard_image]
  have hfin : Set.Iio k = ((Finset.range k) : Set ℕ) := by ext m; simp
  rw [hfin, Set.ncard_coe_finset, Finset.card_range]

private lemma a356052_le_iff_count {k X : ℕ} (hk : 1 ≤ k) :
    a356052 k ≤ X ↔ k ≤ countUpTo InA356052 X := by
  constructor
  · intro hle
    rw [← countUpTo_a356052_eq k hk]
    have hsub : {x : ℕ | 1 ≤ x ∧ x ≤ a356052 k ∧ InA356052 x} ⊆
        {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ InA356052 x} :=
      fun x hx => ⟨hx.1, le_trans hx.2.1 hle, hx.2.2⟩
    exact Set.ncard_le_ncard hsub
      ((Set.finite_Icc 1 X).subset (fun x hx => ⟨hx.1, hx.2.1⟩))
  · intro hle
    by_contra hgt
    have hlt : X < a356052 k := by omega
    have hmem : InA356052 (a356052 k) := Nat.nth_mem_of_infinite inA356052_infinite (k - 1)
    have hpos : 1 ≤ a356052 k := by
      rcases Nat.eq_zero_or_pos (a356052 k) with h0 | hp
      · rw [h0] at hmem; exact absurd hmem not_inA356052_zero
      · exact hp
    have hssub : {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ InA356052 x} ⊂
        {x : ℕ | 1 ≤ x ∧ x ≤ a356052 k ∧ InA356052 x} := by
      refine Set.ssubset_iff_subset_ne.mpr
        ⟨fun x ⟨hx1, hxX, hxP⟩ => ⟨hx1, by omega, hxP⟩, ?_⟩
      intro heq
      have hbad : a356052 k ∈ {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ InA356052 x} := by
        rw [heq]; exact ⟨hpos, le_rfl, hmem⟩
      exact absurd hbad.2.1 (by omega)
    have hfin : {x : ℕ | 1 ≤ x ∧ x ≤ a356052 k ∧ InA356052 x}.Finite :=
      (Set.finite_Icc 1 (a356052 k)).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
    have hclt : countUpTo InA356052 X < countUpTo InA356052 (a356052 k) :=
      Set.ncard_lt_ncard hssub hfin
    rw [countUpTo_a356052_eq k hk] at hclt
    omega

private lemma a356052_strictMono_on {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    a356052 j < a356052 k :=
  (Nat.nth_lt_nth inA356052_infinite).mpr (by omega)

private lemma a356052_mono_on {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    a356052 j ≤ a356052 k :=
  (Nat.nth_le_nth inA356052_infinite).mpr (by omega)

private lemma a356052_mem {k : ℕ} (_hk : 1 ≤ k) :
    1 ≤ a356052 k ∧ InA356052 (a356052 k) := by
  have hm : InA356052 (a356052 k) := Nat.nth_mem_of_infinite inA356052_infinite (k - 1)
  refine ⟨?_, hm⟩
  rcases Nat.eq_zero_or_pos (a356052 k) with h0 | hp
  · exfalso; rw [h0] at hm; exact not_inA356052_zero hm
  · exact hp

private lemma countUpTo_split (P : ℕ → Prop) (A B : ℕ) :
    countUpTo P (A + B) = countUpTo P A +
      Set.ncard {x : ℕ | A + 1 ≤ x ∧ x ≤ A + B ∧ P x} := by
  set S1 : Set ℕ := {x : ℕ | 1 ≤ x ∧ x ≤ A ∧ P x}
  set S2 : Set ℕ := {x : ℕ | A + 1 ≤ x ∧ x ≤ A + B ∧ P x}
  have hf1 : S1.Finite := (Set.finite_Icc 1 A).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
  have hf2 : S2.Finite := (Set.finite_Icc (A + 1) (A + B)).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
  have hdisj : Disjoint S1 S2 :=
    Set.disjoint_left.mpr (fun _ ⟨_, h1b, _⟩ ⟨h2a, _, _⟩ => by omega)
  have hunion : {x : ℕ | 1 ≤ x ∧ x ≤ A + B ∧ P x} = S1 ∪ S2 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, S1, S2]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_or_gt x A with h | h
      · exact Or.inl ⟨h1, h, h3⟩
      · exact Or.inr ⟨by omega, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, by omega, h3⟩
  rw [countUpTo, hunion, Set.ncard_union_eq hdisj hf1 hf2]
  rfl

private lemma a356052_add_817_le (k : ℕ) (hk : 1 ≤ k) :
    a356052 (k + 817) ≤ a356052 k + 2209 := by
  rw [a356052_le_iff_count (by omega), countUpTo_split, countUpTo_a356052_eq k hk]
  have h := block_2209_ge_817 (a356052 k)
  omega

private lemma a356056_add_817_ge (k : ℕ) :
    a356056 k + 2210 ≤ a356056 (k + 817) := by
  have hs_pos : 0 ≤ slopeS := le_of_lt (lt_trans zero_lt_one slope_gt_one.2.1)
  have hr_pos : 0 ≤ slopeR := le_of_lt (lt_trans zero_lt_one slope_gt_one.1)
  have h817s : (1563 : ℝ) ≤ (817 : ℝ) * slopeS := by
    simp only [slopeS]
    have h1 : (2309 : ℝ) < 2 * 817 * Real.sqrt 2 := by
      have := sq2_eq
      have := Real.sqrt_nonneg 2
      nlinarith
    linarith
  have hv : ⌊(k : ℝ) * slopeS⌋₊ + 1563 ≤ ⌊((k + 817 : ℕ) : ℝ) * slopeS⌋₊ := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    have hfk : (⌊(k : ℝ) * slopeS⌋₊ : ℝ) ≤ (k : ℝ) * slopeS := Nat.floor_le (by positivity)
    linarith
  have h1563r : (2210 : ℝ) ≤ (1563 : ℝ) * slopeR := by
    simp only [slopeR]
    have := sq2_eq
    have := Real.sqrt_nonneg 2
    nlinarith
  simp only [a356056]
  apply (Nat.le_floor_iff (by positivity)).mpr
  push_cast
  have hfv : (⌊(k : ℝ) * slopeS⌋₊ : ℝ) + 1563 ≤ (⌊((k + 817 : ℕ) : ℝ) * slopeS⌋₊ : ℝ) := by
    exact_mod_cast hv
  have hfu : (⌊(⌊(k : ℝ) * slopeS⌋₊ : ℝ) * slopeR⌋₊ : ℝ) ≤
      (⌊(k : ℝ) * slopeS⌋₊ : ℝ) * slopeR := Nat.floor_le (by positivity)
  have hmul : ((⌊(k : ℝ) * slopeS⌋₊ : ℝ) + 1563) * slopeR ≤
      (⌊((k : ℝ) + 817) * slopeS⌋₊ : ℝ) * slopeR := by
    have hfv' : (⌊(k : ℝ) * slopeS⌋₊ : ℝ) + 1563 ≤ (⌊((k : ℝ) + 817) * slopeS⌋₊ : ℝ) := by
      simpa [Nat.cast_add] using hfv
    exact mul_le_mul_of_nonneg_right hfv' hr_pos
  linarith

/-- Convergent-block strict upward drift: across every span of `817` indices (corresponding to
the convergent `p_9 / q_9 = 1801 / 2209` of `gamma`), `Delta(k) = A356056(k) - A356052(k)`
increases by at least `1`. -/
theorem pell_block_strict_drift (k : ℕ) (hk : 1 ≤ k) :
    a356081Diff k + 1 ≤ a356081Diff (k + 817) := by
  have h52 := a356052_add_817_le k hk
  have h56 := a356056_add_817_ge k
  simp only [a356081Diff]
  omega

private lemma block_convQ_discrepancy (m x₀ : ℕ) (hm : 1 ≤ m) :
    |(Set.ncard {x : ℕ | x₀ + 1 ≤ x ∧ x ≤ x₀ + convQ m ∧ InA356052 x} : ℝ) -
      (18 * Real.sqrt 2 - 15) / 28 * (convQ m : ℝ)| ≤ 13 := by
  classical
  have hs2 := sqrt2_bounds
  set T : Set ℕ := {x : ℕ | x₀ + 1 ≤ x ∧ x ≤ x₀ + convQ m ∧ InA356052 x}
  have hT_le : T.ncard ≤ convQ m := by
    have hsub : T ⊆ Set.Icc (x₀ + 1) (x₀ + convQ m) := fun x hx => ⟨hx.1, hx.2.1⟩
    calc T.ncard ≤ (Set.Icc (x₀ + 1) (x₀ + convQ m)).ncard :=
          Set.ncard_le_ncard hsub (Set.finite_Icc _ _)
      _ = ((Finset.Icc (x₀ + 1) (x₀ + convQ m)) : Set ℕ).ncard := by rw [Finset.coe_Icc]
      _ = (Finset.Icc (x₀ + 1) (x₀ + convQ m)).card := Set.ncard_coe_finset _
      _ = convQ m := by rw [Nat.card_Icc]; omega
  rcases lt_or_ge m 3 with hm3 | hm3
  · have hq_le : convQ m ≤ 5 := by
      have : m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl <;> simp [convQ]
    have h1 : (0 : ℝ) ≤ (T.ncard : ℝ) := Nat.cast_nonneg _
    have h2 : (T.ncard : ℝ) ≤ (convQ m : ℝ) := by exact_mod_cast hT_le
    have h3 : (convQ m : ℝ) ≤ 5 := by exact_mod_cast hq_le
    rw [abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  · set z₀ : ℝ := ((x₀ + 1 : ℕ) : ℝ) * resonanceSlope
    set q := convQ m
    set p := convP m
    have hq1 : 1 ≤ q := convQ_pos m
    have hcop : Nat.Coprime p q := conv_coprime m
    have herr := conv_approx_err hm3
    have hcard_eq : T.ncard = ((Finset.range q).filter (fun t : ℕ =>
        InResonanceWindow (Int.fract (z₀ + (t : ℝ) * resonanceSlope)))).card := by
      set F : Finset ℕ := (Finset.range q).filter (fun t : ℕ =>
        InResonanceWindow (Int.fract (z₀ + (t : ℝ) * resonanceSlope)))
      have hT_eq : T = ((F.image (fun t : ℕ => x₀ + 1 + t)) : Set ℕ) := by
        ext x
        simp only [T, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
          F, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨x - (x₀ + 1), ⟨by omega, ?_⟩, by omega⟩
          have hw := (single_rotation_resonance_iff x (by omega)).mp h3
          have heq : (x : ℝ) * resonanceSlope =
              z₀ + ((x - (x₀ + 1) : ℕ) : ℝ) * resonanceSlope := by
            have hnx : x = x₀ + 1 + (x - (x₀ + 1)) := by omega
            conv_lhs => rw [hnx]
            dsimp only [z₀]
            push_cast
            ring
          rwa [← heq]
        · rintro ⟨t, ⟨ht, hw⟩, rfl⟩
          refine ⟨by omega, by omega, (single_rotation_resonance_iff _ (by omega)).mpr ?_⟩
          have heq : ((x₀ + 1 + t : ℕ) : ℝ) * resonanceSlope = z₀ + (t : ℝ) * resonanceSlope := by
            dsimp only [z₀]; push_cast; ring
          rwa [heq]
      rw [hT_eq, Set.ncard_coe_finset,
        Finset.card_image_of_injOn (fun a _ b _ h => by omega)]
    rw [hcard_eq, window_card_eq_sum]
    have hper : ∀ i ∈ Finset.range 9,
        |(((Finset.range q).filter (fun t : ℕ =>
          winL i < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
            Int.fract (z₀ + (t : ℝ) * resonanceSlope) < winR i)).card : ℝ) -
          (q : ℝ) * (winR i - winL i)| ≤ (136 : ℝ) / 100 := by
      intro i hi
      obtain ⟨hL0, hLR, hR1⟩ := win_bounds_all (Finset.mem_range.mp hi)
      set ci := ((Finset.range q).filter (fun t : ℕ =>
        winL i < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
          Int.fract (z₀ + (t : ℝ) * resonanceSlope) < winR i)).card
      set W : ℝ := (q : ℝ) * (winR i - winL i)
      have hW_nn : 0 ≤ W := by positivity
      rw [abs_le]
      constructor
      · by_cases hsmall : W < (36 : ℝ) / 100
        · have : (0 : ℝ) ≤ (ci : ℝ) := Nat.cast_nonneg _
          linarith
        · set c_lo : ℕ := ⌊W - (36 : ℝ) / 100⌋₊
          have hclo_lt : (c_lo : ℝ) + (71 : ℝ) / 200 < W := by
            have hfl : (c_lo : ℝ) ≤ W - (36 : ℝ) / 100 :=
              Nat.floor_le (show 0 ≤ W - (36 : ℝ) / 100 by linarith)
            linarith
          have hclo_gt : W - (136 : ℝ) / 100 < (c_lo : ℝ) := by
            have hfl : W - (36 : ℝ) / 100 < (c_lo : ℝ) + 1 :=
              Nat.lt_floor_add_one (W - (36 : ℝ) / 100)
            linarith
          have hge : c_lo ≤ ci :=
            interval_grid_lower hq1 hcop (by norm_num) (le_of_lt hL0) hR1 herr hclo_lt z₀
          have hge_r : (c_lo : ℝ) ≤ (ci : ℝ) := by exact_mod_cast hge
          linarith
      · set c_hi : ℕ := ⌊W + (71 : ℝ) / 200⌋₊ + 1
        have hchi_ge : W + (71 : ℝ) / 200 ≤ (c_hi : ℝ) := by
          dsimp only [c_hi]
          push_cast
          exact le_of_lt (Nat.lt_floor_add_one _)
        have hchi_le : (c_hi : ℝ) ≤ W + (271 : ℝ) / 200 := by
          dsimp only [c_hi]
          push_cast
          have := Nat.floor_le (show 0 ≤ W + (71 : ℝ) / 200 by linarith)
          linarith
        have hle : ci ≤ c_hi :=
          interval_grid_upper hq1 hcop (by norm_num) (le_of_lt hL0) hR1 herr hchi_ge z₀
        have hle_r : (ci : ℝ) ≤ (c_hi : ℝ) := by exact_mod_cast hle
        linarith
    have hsum_eq : (18 * Real.sqrt 2 - 15) / 28 * (q : ℝ) =
        ∑ i ∈ Finset.range 9, (q : ℝ) * (winR i - winL i) := by
      rw [← Finset.mul_sum, win_measure_sum, mul_comm]
    rw [Nat.cast_sum, hsum_eq, ← Finset.sum_sub_distrib]
    calc |∑ i ∈ Finset.range 9, ((((Finset.range q).filter (fun t : ℕ =>
          winL i < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
            Int.fract (z₀ + (t : ℝ) * resonanceSlope) < winR i)).card : ℝ) -
          (q : ℝ) * (winR i - winL i))|
        ≤ ∑ i ∈ Finset.range 9, |(((Finset.range q).filter (fun t : ℕ =>
          winL i < Int.fract (z₀ + (t : ℝ) * resonanceSlope) ∧
            Int.fract (z₀ + (t : ℝ) * resonanceSlope) < winR i)).card : ℝ) -
          (q : ℝ) * (winR i - winL i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range 9, ((136 : ℝ) / 100) := Finset.sum_le_sum hper
      _ = 9 * ((136 : ℝ) / 100) := by simp
      _ ≤ 13 := by norm_num

private lemma ostrowski_level_bound : ∀ M X : ℕ, X < convQ (M + 1) →
    |(countUpTo InA356052 X : ℝ) - (18 * Real.sqrt 2 - 15) / 28 * (X : ℝ)| ≤
      26 * ((M - 1 : ℕ) : ℝ) + 4 := by
  intro M
  induction M with
  | zero =>
    intro X hX
    have hX0 : X = 0 := by simp [convQ] at hX; omega
    subst hX0
    have h0 : countUpTo InA356052 0 = 0 := by
      have hemp : {x : ℕ | 1 ≤ x ∧ x ≤ 0 ∧ InA356052 x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩
        omega
      rw [countUpTo, hemp, Set.ncard_empty]
    simp [h0]
  | succ M ih =>
    intro X hX
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · have hX5 : X < 5 := by simpa [convQ] using hX
      have hle : countUpTo InA356052 X ≤ X := by
        have hsub : {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ InA356052 x} ⊆ Set.Icc 1 X :=
          fun x hx => ⟨hx.1, hx.2.1⟩
        calc countUpTo InA356052 X ≤ (Set.Icc 1 X).ncard :=
              Set.ncard_le_ncard hsub (Set.finite_Icc 1 X)
          _ = ((Finset.Icc 1 X) : Set ℕ).ncard := by rw [Finset.coe_Icc]
          _ = (Finset.Icc 1 X).card := Set.ncard_coe_finset _
          _ = X := by simp
      have h1 : (0 : ℝ) ≤ (countUpTo InA356052 X : ℝ) := Nat.cast_nonneg _
      have h2 : (countUpTo InA356052 X : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
      have h3 : (X : ℝ) ≤ 4 := by exact_mod_cast (show X ≤ 4 by omega)
      have hs2 := sqrt2_bounds
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_add]
      rw [abs_le]
      exact ⟨by nlinarith, by nlinarith⟩
    · set q := convQ (M + 1)
      have hq_next : convQ (M + 2) < 3 * q := by
        obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
        have hlt : convQ (m + 1) < convQ (m + 2) := convQ_mono (m + 1) (by omega)
        change 2 * convQ (m + 2) + convQ (m + 1) < 3 * convQ (m + 2)
        omega
      let c := X / q
      let r := X % q
      have hc_le : c ≤ 2 := by
        have hq1 := convQ_pos (M + 1)
        have hdiv : X = q * c + r := (Nat.div_add_mod X q).symm
        nlinarith
      have hr_lt : r < q := Nat.mod_lt X (convQ_pos (M + 1))
      have hX_eq : X = r + c * q := by
        have hdiv : q * c + r = X := Nat.div_add_mod X q
        have hcomm : q * c = c * q := Nat.mul_comm q c
        omega
      have hih := ih r hr_lt
      have hstep : ∀ a : ℕ,
          |(countUpTo InA356052 (a + q) : ℝ) -
            (18 * Real.sqrt 2 - 15) / 28 * ((a + q : ℕ) : ℝ)| ≤
          |(countUpTo InA356052 a : ℝ) - (18 * Real.sqrt 2 - 15) / 28 * (a : ℝ)| + 13 := by
        intro a
        rw [countUpTo_split]
        push_cast
        set u := (countUpTo InA356052 a : ℝ) - (18 * Real.sqrt 2 - 15) / 28 * (a : ℝ)
        set v := (Set.ncard {x : ℕ | a + 1 ≤ x ∧ x ≤ a + q ∧ InA356052 x} : ℝ) -
          (18 * Real.sqrt 2 - 15) / 28 * (q : ℝ)
        have hv : |v| ≤ 13 := block_convQ_discrepancy (M + 1) a (by omega)
        have heq : (countUpTo InA356052 a : ℝ) +
            (Set.ncard {x : ℕ | a + 1 ≤ x ∧ x ≤ a + q ∧ InA356052 x} : ℝ) -
            (18 * Real.sqrt 2 - 15) / 28 * ((a : ℝ) + (q : ℝ)) = u + v := by ring
        rw [heq]
        exact le_trans (abs_add_le u v) (by linarith)
      have hM_cast : ((M : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
        have : M = (M - 1) + 1 := by omega
        conv_lhs => rw [this]
        push_cast
        ring
      simp only [Nat.add_sub_cancel]
      rw [hM_cast, hX_eq]
      rcases le_or_gt c 1 with hc01 | hc2'
      · rcases Nat.eq_zero_or_pos c with hc0 | hc1'
        · rw [hc0, zero_mul, add_zero]
          linarith
        · have hc1 : c = 1 := le_antisymm hc01 hc1'
          rw [hc1, one_mul]
          linarith [hstep r]
      · have hc2 : c = 2 := le_antisymm hc_le hc2'
        rw [hc2, show r + 2 * q = (r + q) + q by ring]
        linarith [hstep (r + q), hstep r]

/-- Explicit Ostrowski logarithmic discrepancy bound for OEIS A356052: for every `X >= 1`,
the counting function `countUpTo InA356052 X` lies within `26 * log_2(X) + 30` of
`((18 * sqrt 2 - 15) / 28) * X`. -/
theorem a356052_ostrowski_discrepancy (X : ℕ) (hX : 1 ≤ X) :
    |(countUpTo InA356052 X : ℝ) - (18 * Real.sqrt 2 - 15) / 28 * (X : ℝ)| ≤
      26 * (Nat.log 2 X : ℝ) + 30 := by
  set L := Nat.log 2 X
  have hX_lt : X < 2 ^ (L + 1) :=
    (Nat.log_lt_iff_lt_pow (by omega) (Nat.pos_iff_ne_zero.mp hX)).mp (Nat.lt_succ_self L)
  have hq_ge : 2 ^ (L + 1) ≤ convQ (L + 2) := convQ_ge_pow (L + 2) (by omega)
  have hbound := ostrowski_level_bound (L + 1) X (lt_of_lt_of_le hX_lt hq_ge)
  simp only [Nat.add_sub_cancel] at hbound
  linarith

/-! ### Fourfold Kimberling partition resonance law and exact asymptotic drift -/

private lemma countUpTo_beatty_approx {α : ℝ} (hα : 1 < α)
    (hirr : ∀ m n : ℤ, n ≠ 0 → (n : ℝ) * α ≠ (m : ℝ)) (X : ℕ) :
    |(countUpTo (InBeattySet α) X : ℝ) - 1 / α * (X : ℝ)| ≤ 1 := by
  have hα0 : 0 < α := by linarith
  set N := ⌊((X + 1 : ℕ) : ℝ) / α⌋₊
  have hset : {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ InBeattySet α x} =
      (fun n : ℕ => ⌊(n : ℝ) * α⌋₊) '' Set.Icc 1 N := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨_, hxX, n, hn1, rfl⟩
      refine ⟨n, ⟨hn1, ?_⟩, rfl⟩
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hα0]
      have h1 : (⌊(n : ℝ) * α⌋₊ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hxX
      have h2 : (n : ℝ) * α < (⌊(n : ℝ) * α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast
      linarith
    · rintro ⟨n, ⟨hn1, hnN⟩, rfl⟩
      refine ⟨beatty_pos hα hn1, ?_, n, hn1, rfl⟩
      have hn_le : (n : ℝ) ≤ ((X + 1 : ℕ) : ℝ) / α :=
        le_trans (by exact_mod_cast hnN) (Nat.floor_le (by positivity))
      have hmul : (n : ℝ) * α ≤ ((X + 1 : ℕ) : ℝ) := (le_div_iff₀ hα0).mp hn_le
      have hne : (n : ℝ) * α ≠ ((X + 1 : ℕ) : ℝ) := by
        simpa using hirr (X + 1) n (by omega)
      have hlt : ⌊(n : ℝ) * α⌋₊ < X + 1 :=
        (Nat.floor_lt (by positivity)).mpr (lt_of_le_of_ne hmul hne)
      omega
  have hcard : countUpTo (InBeattySet α) X = N := by
    have hinj : Set.InjOn (fun n : ℕ => ⌊(n : ℝ) * α⌋₊) (Set.Icc 1 N) :=
      fun _ _ _ _ h => (beatty_strictMono hα).injective h
    rw [countUpTo, hset, hinj.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  rw [hcard]
  have h1 : (N : ℝ) ≤ ((X + 1 : ℕ) : ℝ) / α := Nat.floor_le (by positivity)
  have h2 : ((X + 1 : ℕ) : ℝ) / α < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : 1 / α < 1 := (div_lt_one hα0).mpr hα
  have h4 : 0 < 1 / α := by positivity
  have h5 : ((X + 1 : ℕ) : ℝ) / α = 1 / α * (X : ℝ) + 1 / α := by push_cast; ring
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma countUpTo_comp_approx {α β : ℝ} (hα : 1 < α) (hβ : 1 < β) (X : ℕ) :
    |(countUpTo (InSeqRange (fun k : ℕ => ⌊(⌊(k : ℝ) * β⌋₊ : ℝ) * α⌋₊)) X : ℝ) -
      1 / (α * β) * (X : ℝ)| ≤ 2 := by
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  let f : ℕ → ℕ := fun k => ⌊(⌊(k : ℝ) * β⌋₊ : ℝ) * α⌋₊
  have hf_mono : StrictMono f := (beatty_strictMono hα).comp (beatty_strictMono hβ)
  set S : Set ℕ := {k : ℕ | 1 ≤ k ∧ f k ≤ X}
  have hS_sub : S ⊆ Set.Icc 1 (X + 1) := by
    intro k ⟨hk1, hfk⟩
    refine ⟨hk1, ?_⟩
    have h1 : (⌊(k : ℝ) * β⌋₊ : ℝ) * α < (X : ℝ) + 1 := by
      have : (f k : ℝ) ≤ (X : ℝ) := by exact_mod_cast hfk
      linarith [Nat.lt_floor_add_one ((⌊(k : ℝ) * β⌋₊ : ℝ) * α)]
    have h2 : (k : ℝ) * β - 1 < (⌊(k : ℝ) * β⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((k : ℝ) * β)]
    have h3 : (k : ℝ) < (X : ℝ) + 2 := by nlinarith
    have h4 : k < X + 2 := by exact_mod_cast h3
    omega
  have hset : {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ InSeqRange f x} = f '' S := by
    ext x
    simp only [Set.mem_ofPred_eq, InSeqRange, Set.mem_image, S]
    constructor
    · rintro ⟨_, hxX, k, hk1, rfl⟩
      exact ⟨k, ⟨hk1, hxX⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hfk⟩, rfl⟩
      exact ⟨beatty_pos hα (beatty_pos hβ hk1), hfk, k, hk1, rfl⟩
  have hcard_eq : countUpTo (InSeqRange f) X = S.ncard := by
    have hinj : Set.InjOn f S := fun _ _ _ _ h => hf_mono.injective h
    rw [countUpTo, hset, hinj.ncard_image]
  set K_lo : ℕ := ⌊(X : ℝ) / (α * β)⌋₊
  have hlo : K_lo ≤ S.ncard := by
    have hsub : ((Finset.Icc 1 K_lo) : Set ℕ) ⊆ S := by
      intro k hk
      simp only [Finset.coe_Icc, Set.mem_Icc] at hk
      refine ⟨hk.1, ?_⟩
      have hk_r : (k : ℝ) ≤ (X : ℝ) / (α * β) :=
        le_trans (by exact_mod_cast hk.2) (Nat.floor_le (by positivity))
      have hkb : (k : ℝ) * β ≤ (X : ℝ) / α := by
        rw [le_div_iff₀ hα0]
        have := (le_div_iff₀ (mul_pos hα0 hβ0)).mp hk_r
        linarith
      have hfl1 : (⌊(k : ℝ) * β⌋₊ : ℝ) ≤ (X : ℝ) / α :=
        le_trans (Nat.floor_le (by positivity)) hkb
      have hmul : (⌊(k : ℝ) * β⌋₊ : ℝ) * α ≤ (X : ℝ) := (le_div_iff₀ hα0).mp hfl1
      have : f k ≤ ⌊(X : ℝ)⌋₊ := Nat.floor_mono hmul
      simpa using this
    calc K_lo = (Finset.Icc 1 K_lo).card := by simp
      _ = ((Finset.Icc 1 K_lo) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ S.ncard := Set.ncard_le_ncard hsub ((Set.finite_Icc 1 (X + 1)).subset hS_sub)
  set K_hi : ℕ := ⌊((X : ℝ) + 1 + α) / (α * β)⌋₊
  have hhi : S.ncard ≤ K_hi := by
    have hsub : S ⊆ ((Finset.Icc 1 K_hi) : Set ℕ) := by
      intro k ⟨hk1, hfk⟩
      simp only [Finset.coe_Icc, Set.mem_Icc]
      refine ⟨hk1, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
      rw [le_div_iff₀ (mul_pos hα0 hβ0)]
      have h1 : (⌊(k : ℝ) * β⌋₊ : ℝ) * α < (X : ℝ) + 1 := by
        have : (f k : ℝ) ≤ (X : ℝ) := by exact_mod_cast hfk
        linarith [Nat.lt_floor_add_one ((⌊(k : ℝ) * β⌋₊ : ℝ) * α)]
      have h2 : (k : ℝ) * β < (⌊(k : ℝ) * β⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      nlinarith
    calc S.ncard ≤ ((Finset.Icc 1 K_hi) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc 1 K_hi).card := Set.ncard_coe_finset _
      _ = K_hi := by simp
  rw [hcard_eq]
  have h1 : (X : ℝ) / (α * β) - 1 < (K_lo : ℝ) := by
    linarith [Nat.lt_floor_add_one ((X : ℝ) / (α * β))]
  have h2 : (K_hi : ℝ) ≤ ((X : ℝ) + 1 + α) / (α * β) := Nat.floor_le (by positivity)
  have h3 : (K_lo : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hlo
  have h4 : (S.ncard : ℝ) ≤ (K_hi : ℝ) := by exact_mod_cast hhi
  have h5 : (1 + α) / (α * β) ≤ 2 := by
    rw [div_le_iff₀ (mul_pos hα0 hβ0)]
    nlinarith
  have h6 : (X : ℝ) / (α * β) = 1 / (α * β) * (X : ℝ) := by ring
  have h7 : ((X : ℝ) + 1 + α) / (α * β) = 1 / (α * β) * (X : ℝ) + (1 + α) / (α * β) := by ring
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma countUpTo_disjoint_add {P Q : ℕ → Prop}
    (hdisj : ∀ x, 1 ≤ x → ¬ (P x ∧ Q x)) (X : ℕ) :
    countUpTo (fun x => P x ∨ Q x) X = countUpTo P X + countUpTo Q X := by
  set SP : Set ℕ := {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ P x}
  set SQ : Set ℕ := {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ Q x}
  have hfP : SP.Finite := (Set.finite_Icc 1 X).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
  have hfQ : SQ.Finite := (Set.finite_Icc 1 X).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
  have hd : Disjoint SP SQ :=
    Set.disjoint_left.mpr (fun x hp hq => hdisj x hp.1 ⟨hp.2.2, hq.2.2⟩)
  have hu : {x : ℕ | 1 ≤ x ∧ x ≤ X ∧ (P x ∨ Q x)} = SP ∪ SQ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, SP, SQ]; tauto
  rw [countUpTo, hu, Set.ncard_union_eq hd hfP hfQ]
  rfl

private lemma countUpTo_congr {P Q : ℕ → Prop} (h : ∀ x, 1 ≤ x → (P x ↔ Q x)) (X : ℕ) :
    countUpTo P X = countUpTo Q X := by
  simp only [countUpTo]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (h x h1).mp h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (h x h1).mpr h3⟩⟩

private lemma tendsto_of_log_discrepancy {f : ℕ → ℕ} {d A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ X : ℕ, 1 ≤ X → |(f X : ℝ) - d * (X : ℝ)| ≤ A * (Nat.log 2 X : ℝ) + B) :
    Filter.Tendsto (fun X : ℕ => (f X : ℝ) / (X : ℝ)) Filter.atTop (nhds d) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * (A + B + 1) / ε < (2 ^ M : ℝ) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * (A + B + 1) / ε)
    refine ⟨K, lt_of_lt_of_le hK ?_⟩
    have : K ≤ 2 ^ K := le_of_lt (Nat.lt_two_pow_self)
    exact_mod_cast this
  refine ⟨2 ^ (2 * M + 4), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (Nat.one_le_two_pow) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  rw [Real.dist_eq, show (f X : ℝ) / (X : ℝ) - d = ((f X : ℝ) - d * (X : ℝ)) / (X : ℝ) by
    field_simp, abs_div, abs_of_pos hXpos, div_lt_iff₀ hXpos]
  set L := Nat.log 2 X
  have hL_ge : 2 * M + 4 ≤ L := Nat.le_log_of_pow_le (by omega) hX
  have hpow_le : 2 ^ L ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hhalf_le : L ≤ 2 ^ (L / 2 + 1) := by
    have hall : ∀ n : ℕ, n ≤ 2 ^ (n / 2 + 1) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        rcases lt_or_ge n 2 with hn2 | hn2
        · have h1 : 2 ≤ 2 ^ (n / 2 + 1) :=
            Nat.le_self_pow (by omega) 2
          omega
        · have hih := ihn (n - 2) (by omega)
          have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
          have hpos : 1 ≤ 2 ^ ((n - 2) / 2 + 1) := Nat.one_le_two_pow
          rw [hdiv, pow_succ]
          omega
    exact hall L
  have hprod : 2 ^ M * (L + 1) ≤ 2 ^ L := by
    have h1 : L + 1 ≤ 2 ^ (L / 2 + 2) := by
      have hp : 2 ^ (L / 2 + 2) = 2 * 2 ^ (L / 2 + 1) := by ring
      have hpos : 1 ≤ 2 ^ (L / 2 + 1) := Nat.one_le_two_pow
      rw [hp]
      omega
    have h2 : M + (L / 2 + 2) ≤ L := by omega
    calc 2 ^ M * (L + 1) ≤ 2 ^ M * 2 ^ (L / 2 + 2) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (M + (L / 2 + 2)) := (pow_add 2 M _).symm
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) h2
  have hprod_r : (2 ^ M : ℝ) * ((L : ℝ) + 1) ≤ (X : ℝ) := by
    have h1 : ((2 ^ M * (L + 1) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans hprod hpow_le
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using h1
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hnum : A * (L : ℝ) + B ≤ (A + B + 1) * ((L : ℝ) + 1) := by nlinarith
  have hεM : 2 * (A + B + 1) < ε * (2 ^ M : ℝ) := by
    linarith [(div_lt_iff₀ hε).mp hM]
  calc |(f X : ℝ) - d * (X : ℝ)| ≤ A * (L : ℝ) + B := hbound X hX1
    _ ≤ (A + B + 1) * ((L : ℝ) + 1) := hnum
    _ < ε * (2 ^ M : ℝ) * ((L : ℝ) + 1) := by nlinarith
    _ ≤ ε * (X : ℝ) := by nlinarith

/-- Fourfold Kimberling partition resonance-defect law: the resonance defect
`Delta_* = (22 * sqrt 2 - 31) / 28` is strictly positive, and the four intersection sequences
`A356052..A356055` and four composition sequences `A356056..A356059` have exact closed-form
asymptotic densities in `Q(sqrt 2)` differing pairwise by `(+Delta_*, -Delta_*, -Delta_*,
+Delta_*)`. -/
theorem fourfold_resonance_defect_law :
    0 < resonanceDefect ∧
    Filter.Tendsto (fun X : ℕ => (countUpTo InA356052 X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((18 * Real.sqrt 2 - 15) / 28)) ∧
    Filter.Tendsto (fun X : ℕ => (countUpTo InA356053 X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((15 - 4 * Real.sqrt 2) / 28)) ∧
    Filter.Tendsto (fun X : ℕ => (countUpTo InA356054 X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((7 - 2 * Real.sqrt 2) / 28)) ∧
    Filter.Tendsto (fun X : ℕ => (countUpTo InA356055 X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((21 - 12 * Real.sqrt 2) / 28)) ∧
    Filter.Tendsto (fun X : ℕ => (countUpTo (InSeqRange a356056) X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((4 - Real.sqrt 2) / 7)) ∧
    Filter.Tendsto (fun X : ℕ => (countUpTo (InSeqRange a356057) X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((9 * Real.sqrt 2 - 8) / 14)) ∧
    Filter.Tendsto (fun X : ℕ => (countUpTo (InSeqRange a356058) X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((5 * Real.sqrt 2 - 6) / 7)) ∧
    Filter.Tendsto (fun X : ℕ => (countUpTo (InSeqRange a356059) X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((26 - 17 * Real.sqrt 2) / 14)) ∧
    (18 * Real.sqrt 2 - 15) / 28 - (4 - Real.sqrt 2) / 7 = resonanceDefect ∧
    (15 - 4 * Real.sqrt 2) / 28 - (9 * Real.sqrt 2 - 8) / 14 = -resonanceDefect ∧
    (7 - 2 * Real.sqrt 2) / 28 - (5 * Real.sqrt 2 - 6) / 7 = -resonanceDefect ∧
    (21 - 12 * Real.sqrt 2) / 28 - (26 - 17 * Real.sqrt 2) / 14 = resonanceDefect := by
  obtain ⟨hr, hs, hr', hs'⟩ := slope_gt_one
  have hdef_pos : 0 < resonanceDefect := by
    simp only [resonanceDefect]
    have h1 : (31 : ℝ) < 22 * Real.sqrt 2 := by
      nlinarith [sq2_eq, Real.sqrt_nonneg 2]
    linarith
  have h52 := tendsto_of_log_discrepancy (by norm_num) (by norm_num) a356052_ostrowski_discrepancy
  have h53 : Filter.Tendsto (fun X : ℕ => (countUpTo InA356053 X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((15 - 4 * Real.sqrt 2) / 28)) := by
    apply tendsto_of_log_discrepancy (A := 26) (B := 31) (by norm_num) (by norm_num)
    intro X hX
    have hsum : countUpTo (InBeattySet slopeR) X =
        countUpTo InA356052 X + countUpTo InA356053 X := by
      rw [← countUpTo_disjoint_add (fun x hx h => (intersection_partition_fourfold x hx).2.1 h)]
      apply countUpTo_congr
      intro x hx
      have hcs := beatty_complement_iff hs hs' inv_s_add_comp slopeS_irr hx
      simp only [InA356052, InA356053, hcs]
      tauto
    have hbR := countUpTo_beatty_approx hr slopeR_irr X
    rw [inv_slopeR] at hbR
    have hb52 := a356052_ostrowski_discrepancy X hX
    have hcast : (countUpTo InA356053 X : ℝ) =
        (countUpTo (InBeattySet slopeR) X : ℝ) - (countUpTo InA356052 X : ℝ) := by
      have : (countUpTo (InBeattySet slopeR) X : ℝ) =
          (countUpTo InA356052 X : ℝ) + (countUpTo InA356053 X : ℝ) := by exact_mod_cast hsum
      linarith
    rw [hcast, abs_le]
    rw [abs_le] at hbR hb52
    exact ⟨by linarith, by linarith⟩
  have h54 : Filter.Tendsto (fun X : ℕ => (countUpTo InA356054 X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((7 - 2 * Real.sqrt 2) / 28)) := by
    apply tendsto_of_log_discrepancy (A := 26) (B := 31) (by norm_num) (by norm_num)
    intro X hX
    have hsum : countUpTo (InBeattySet slopeS) X =
        countUpTo InA356052 X + countUpTo InA356054 X := by
      rw [← countUpTo_disjoint_add (fun x hx h => (intersection_partition_fourfold x hx).2.2.1 h)]
      apply countUpTo_congr
      intro x hx
      have hcr := beatty_complement_iff hr hr' inv_r_add_comp slopeR_irr hx
      simp only [InA356052, InA356054, hcr]
      tauto
    have hbS := countUpTo_beatty_approx hs slopeS_irr X
    rw [inv_slopeS] at hbS
    have hb52 := a356052_ostrowski_discrepancy X hX
    have hcast : (countUpTo InA356054 X : ℝ) =
        (countUpTo (InBeattySet slopeS) X : ℝ) - (countUpTo InA356052 X : ℝ) := by
      have : (countUpTo (InBeattySet slopeS) X : ℝ) =
          (countUpTo InA356052 X : ℝ) + (countUpTo InA356054 X : ℝ) := by exact_mod_cast hsum
      linarith
    rw [hcast, abs_le]
    rw [abs_le] at hbS hb52
    exact ⟨by linarith, by linarith⟩
  have h55 : Filter.Tendsto (fun X : ℕ => (countUpTo InA356055 X : ℝ) / (X : ℝ))
      Filter.atTop (nhds ((21 - 12 * Real.sqrt 2) / 28)) := by
    apply tendsto_of_log_discrepancy (A := 26) (B := 32) (by norm_num) (by norm_num)
    intro X hX
    have hsum1 : countUpTo (InBeattySet compSlopeR) X =
        countUpTo InA356054 X + countUpTo InA356055 X := by
      rw [← countUpTo_disjoint_add
        (fun x hx h => (intersection_partition_fourfold x hx).2.2.2.2.2.2 h)]
      apply countUpTo_congr
      intro x hx
      have hcs := beatty_complement_iff hs hs' inv_s_add_comp slopeS_irr hx
      simp only [InA356054, InA356055, hcs]
      tauto
    have hsum2 : countUpTo (InBeattySet slopeS) X =
        countUpTo InA356052 X + countUpTo InA356054 X := by
      rw [← countUpTo_disjoint_add (fun x hx h => (intersection_partition_fourfold x hx).2.2.1 h)]
      apply countUpTo_congr
      intro x hx
      have hcr := beatty_complement_iff hr hr' inv_r_add_comp slopeR_irr hx
      simp only [InA356052, InA356054, hcr]
      tauto
    have hbR' := countUpTo_beatty_approx hr' compSlopeR_irr X
    rw [inv_compSlopeR] at hbR'
    have hbS := countUpTo_beatty_approx hs slopeS_irr X
    rw [inv_slopeS] at hbS
    have hb52 := a356052_ostrowski_discrepancy X hX
    have hcast : (countUpTo InA356055 X : ℝ) = (countUpTo (InBeattySet compSlopeR) X : ℝ) -
        (countUpTo (InBeattySet slopeS) X : ℝ) + (countUpTo InA356052 X : ℝ) := by
      have c1 : (countUpTo (InBeattySet compSlopeR) X : ℝ) =
          (countUpTo InA356054 X : ℝ) + (countUpTo InA356055 X : ℝ) := by exact_mod_cast hsum1
      have c2 : (countUpTo (InBeattySet slopeS) X : ℝ) =
          (countUpTo InA356052 X : ℝ) + (countUpTo InA356054 X : ℝ) := by exact_mod_cast hsum2
      linarith
    rw [hcast, abs_le]
    rw [abs_le] at hbR' hbS hb52
    exact ⟨by linarith, by linarith⟩
  have hd56 : 1 / (slopeR * slopeS) = (4 - Real.sqrt 2) / 7 := by
    rw [← one_div_mul_one_div, inv_slopeR, inv_slopeS]
    nlinarith [sq2_eq]
  have hd57 : 1 / (slopeR * compSlopeS) = (9 * Real.sqrt 2 - 8) / 14 := by
    rw [← one_div_mul_one_div, inv_slopeR, inv_compSlopeS]
    nlinarith [sq2_eq]
  have hd58 : 1 / (compSlopeR * slopeS) = (5 * Real.sqrt 2 - 6) / 7 := by
    rw [← one_div_mul_one_div, inv_compSlopeR, inv_slopeS]
    nlinarith [sq2_eq]
  have hd59 : 1 / (compSlopeR * compSlopeS) = (26 - 17 * Real.sqrt 2) / 14 := by
    rw [← one_div_mul_one_div, inv_compSlopeR, inv_compSlopeS]
    nlinarith [sq2_eq]
  have h56 := tendsto_of_log_discrepancy (A := 0) (B := 2) (by norm_num) (by norm_num)
    (fun X _ => by simpa [zero_mul, zero_add, hd56, a356056] using countUpTo_comp_approx hr hs X)
  have h57 := tendsto_of_log_discrepancy (A := 0) (B := 2) (by norm_num) (by norm_num)
    (fun X _ => by simpa [zero_mul, zero_add, hd57, a356057] using countUpTo_comp_approx hr hs' X)
  have h58 := tendsto_of_log_discrepancy (A := 0) (B := 2) (by norm_num) (by norm_num)
    (fun X _ => by simpa [zero_mul, zero_add, hd58, a356058] using countUpTo_comp_approx hr' hs X)
  have h59 := tendsto_of_log_discrepancy (A := 0) (B := 2) (by norm_num) (by norm_num)
    (fun X _ => by simpa [zero_mul, zero_add, hd59, a356059] using countUpTo_comp_approx hr' hs' X)
  refine ⟨hdef_pos, h52, h53, h54, h55, h56, h57, h58, h59, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [resonanceDefect]; ring)

/-! ### Bounded gaps, Beatty composition windows, and radius-7 discrete IVT -/

private lemma fract_add_gamma_mem {x d : ℕ} (m : ℤ) (idx : ℕ) (hidx : idx < 9)
    (hL : winL idx <
      Int.fract ((x : ℝ) * resonanceSlope) + (d : ℝ) * ((10 + Real.sqrt 2) / 14) - (m : ℝ))
    (hR : Int.fract ((x : ℝ) * resonanceSlope) +
      (d : ℝ) * ((10 + Real.sqrt 2) / 14) - (m : ℝ) < winR idx)
    (hx : 1 ≤ x + d) :
    InA356052 (x + d) := by
  rw [single_rotation_resonance_iff (x + d) hx, inResonanceWindow_iff_fin]
  refine ⟨idx, hidx, ?_⟩
  obtain ⟨hL0, _, hR1⟩ := win_bounds_all hidx
  set w := Int.fract ((x : ℝ) * resonanceSlope) + (d : ℝ) * resonanceSlope - (m : ℝ)
  have hw_L : winL idx < w := hL
  have hw_R : w < winR idx := hR
  have heq : ((x + d : ℕ) : ℝ) * resonanceSlope =
      ((⌊(x : ℝ) * resonanceSlope⌋ + m : ℤ) : ℝ) + w := by
    simp only [w, Int.fract]
    push_cast
    ring
  rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact ⟨hw_L, hw_R⟩

private def zNonnegB : ℤ → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

private lemma zNonnegB_iff (z : ℤ) : zNonnegB z = true ↔ 0 ≤ z := by
  cases z <;> simp [zNonnegB]

private def q56Ok (p q : ℤ) : Bool :=
  zNonnegB (2500000 * p + q * (if zNonnegB q then 14142135 else 14142136))

private lemma q56_nonneg {p q : ℤ} (h : q56Ok p q = true) :
    0 ≤ (p : ℝ) / 56 + (q : ℝ) / 14 * Real.sqrt 2 := by
  have hs2 := sqrt2_bounds
  dsimp only [q56Ok] at h
  by_cases hq : zNonnegB q = true
  · rw [if_pos hq, zNonnegB_iff] at h
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (zNonnegB_iff q).mp hq
    have hr : (0 : ℝ) ≤ 2500000 * (p : ℝ) + (q : ℝ) * 14142135 := by exact_mod_cast h
    have hm : (q : ℝ) * ((14142135 : ℝ) / 10000000) ≤ (q : ℝ) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hs2.1) hq0
    linarith
  · rw [if_neg hq, zNonnegB_iff] at h
    have hq0 : (q : ℝ) ≤ 0 := by
      have hn : ¬ (0 ≤ q) := fun h0 => hq ((zNonnegB_iff q).mpr h0)
      exact_mod_cast le_of_lt (not_le.mp hn)
    have hr : (0 : ℝ) ≤ 2500000 * (p : ℝ) + (q : ℝ) * 14142136 := by exact_mod_cast h
    have hm : (q : ℝ) * ((14142136 : ℝ) / 10000000) ≤ (q : ℝ) * Real.sqrt 2 :=
      mul_le_mul_of_nonpos_left (le_of_lt hs2.2) hq0
    linarith

private noncomputable def q56Val (a b : ℤ) : ℝ :=
  (a : ℝ) / 56 + (b : ℝ) / 14 * Real.sqrt 2

private def winLA : ℕ → ℤ
  | 0 => 9 | 1 => 16 | 2 => 24 | 3 => 32 | 4 => 37
  | 5 => 40 | 6 => 44 | 7 => 51 | _ => 58

private def winRA : ℕ → ℤ
  | 0 => 7 | 1 => 14 | 2 => 21 | 3 => 28 | 4 => 32
  | 5 => 35 | 6 => 40 | 7 => 48 | _ => 56

private lemma winL_eq_q56 {i : ℕ} (hi : i < 9) : winL i = q56Val (winLA i) (-1) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [winL, winLA, q56Val]; push_cast; ring)

private lemma winR_eq_q56 {i : ℕ} (hi : i < 9) : winR i = q56Val (winRA i) 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [winR, winRA, q56Val]; push_cast; ring)

private def coverOkB (aL bL aR bR : ℤ) (d : ℕ) (m : ℤ) (idx : ℕ) : Bool :=
  Nat.ble 1 d && Nat.ble d 4 && Nat.ble (idx + 1) 9 &&
    q56Ok (aL + 40 * (d : ℤ) - 56 * m - winLA idx) (bL + (d : ℤ) + 1) &&
    q56Ok (winRA idx - aR - 40 * (d : ℤ) + 56 * m) (-bR - (d : ℤ))

private lemma cover_step_strict {x : ℕ} {aL bL aR bR : ℤ} (d : ℕ) (m : ℤ) (idx : ℕ)
    (hL : q56Val aL bL < Int.fract ((x : ℝ) * resonanceSlope))
    (hR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val aR bR)
    (hB : coverOkB aL bL aR bR d m idx = true) :
    ∃ d' : ℕ, 1 ≤ d' ∧ d' ≤ 4 ∧ InA356052 (x + d') := by
  simp only [coverOkB, Bool.and_eq_true, Nat.ble_eq] at hB
  rcases hB with ⟨⟨⟨⟨hd1, hd4⟩, hidx⟩, hokL⟩, hokR⟩
  have h1 := q56_nonneg hokL
  have h2 := q56_nonneg hokR
  refine ⟨d, hd1, hd4, fract_add_gamma_mem m idx hidx ?_ ?_ (by omega)⟩
  · rw [winL_eq_q56 hidx]; dsimp only [q56Val] at hL ⊢; push_cast at h1 ⊢; linarith
  · rw [winR_eq_q56 hidx]; dsimp only [q56Val] at hR ⊢; push_cast at h2 ⊢; linarith

private def q56Pos (p q : ℤ) : Bool :=
  zNonnegB (2500000 * p + q * (if zNonnegB q then 14142135 else 14142136) - 1)

private lemma q56_pos {p q : ℤ} (h : q56Pos p q = true) :
    0 < (p : ℝ) / 56 + (q : ℝ) / 14 * Real.sqrt 2 := by
  have hs2 := sqrt2_bounds
  dsimp only [q56Pos] at h
  by_cases hq : zNonnegB q = true
  · rw [if_pos hq, zNonnegB_iff] at h
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (zNonnegB_iff q).mp hq
    have hr : (1 : ℝ) ≤ 2500000 * (p : ℝ) + (q : ℝ) * 14142135 := by
      have : (1 : ℤ) ≤ 2500000 * p + q * 14142135 := by omega
      exact_mod_cast this
    have hm : (q : ℝ) * ((14142135 : ℝ) / 10000000) ≤ (q : ℝ) * Real.sqrt 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hs2.1) hq0
    linarith
  · rw [if_neg hq, zNonnegB_iff] at h
    have hq0 : (q : ℝ) ≤ 0 := by
      have hn : ¬ (0 ≤ q) := fun h0 => hq ((zNonnegB_iff q).mpr h0)
      exact_mod_cast le_of_lt (not_le.mp hn)
    have hr : (1 : ℝ) ≤ 2500000 * (p : ℝ) + (q : ℝ) * 14142136 := by
      have : (1 : ℤ) ≤ 2500000 * p + q * 14142136 := by omega
      exact_mod_cast this
    have hm : (q : ℝ) * ((14142136 : ℝ) / 10000000) ≤ (q : ℝ) * Real.sqrt 2 :=
      mul_le_mul_of_nonpos_left (le_of_lt hs2.2) hq0
    linarith

private lemma cover_step_nonstrict {x : ℕ} {aL bL aR bR : ℤ} (d : ℕ) (m : ℤ) (idx : ℕ)
    (hL : q56Val aL bL ≤ Int.fract ((x : ℝ) * resonanceSlope))
    (hR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val aR bR)
    (hB : (Nat.ble 1 d && Nat.ble d 4 && Nat.ble (idx + 1) 9 &&
      q56Pos (aL + 40 * (d : ℤ) - 56 * m - winLA idx) (bL + (d : ℤ) + 1) &&
      q56Ok (winRA idx - aR - 40 * (d : ℤ) + 56 * m) (-bR - (d : ℤ))) = true) :
    ∃ d' : ℕ, 1 ≤ d' ∧ d' ≤ 4 ∧ InA356052 (x + d') := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at hB
  rcases hB with ⟨⟨⟨⟨hd1, hd4⟩, hidx⟩, hokL⟩, hokR⟩
  have h1 := q56_pos hokL
  have h2 := q56_nonneg hokR
  refine ⟨d, hd1, hd4, fract_add_gamma_mem m idx hidx ?_ ?_ (by omega)⟩
  · rw [winL_eq_q56 hidx]; dsimp only [q56Val] at hL ⊢; push_cast at h1 ⊢; linarith
  · rw [winR_eq_q56 hidx]; dsimp only [q56Val] at hR ⊢; push_cast at h2 ⊢; linarith

private lemma exists_inA356052_within_four_lo (x : ℕ) (hx : 1 ≤ x)
    (ht0 : q56Val 0 0 < Int.fract ((x : ℝ) * resonanceSlope))
    (ht_mid : Int.fract ((x : ℝ) * resonanceSlope) < q56Val 39 (-2)) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ InA356052 (x + d) := by
  set t : ℝ := Int.fract ((x : ℝ) * resonanceSlope)
  rcases lt_or_ge t (q56Val 8 (-1)) with hlt0 | hge0
  · exact cover_step_strict 1 0 7 ht0 hlt0 rfl
  rcases lt_or_ge t (q56Val 20 (-3)) with hlt1 | hge1
  · exact cover_step_nonstrict 3 2 3 hge0 hlt1 rfl
  have hne2 : t ≠ q56Val 20 (-3) := by
    have hq : (x : ℚ) ≠ 14 * (-3 / 14 : ℚ) := by
      have hx1 : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      linarith only [hx1]
    have hf := fract_gamma_ne (x := x) (a := (20 / 56 : ℚ)) (b := (-3 / 14 : ℚ)) hq
    have hc : (((20 / 56 : ℚ)) : ℝ) + (((-3 / 14 : ℚ)) : ℝ) * Real.sqrt 2 =
        q56Val 20 (-3) := by
      dsimp only [q56Val]; norm_num
    rwa [hc] at hf
  have hgt2 : q56Val 20 (-3) < t :=
    lt_of_le_of_ne hge1 hne2.symm
  rcases lt_or_ge t (q56Val 16 (-2)) with hlt2 | hge2
  · exact cover_step_strict 2 1 6 hgt2 hlt2 rfl
  rcases lt_or_ge t (q56Val 29 (-4)) with hlt3 | hge3
  · exact cover_step_nonstrict 4 3 2 hge2 hlt3 rfl
  have hne4 : t ≠ q56Val 29 (-4) := by
    have hq : (x : ℚ) ≠ 14 * (-4 / 14 : ℚ) := by
      have hx1 : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      linarith only [hx1]
    have hf := fract_gamma_ne (x := x) (a := (29 / 56 : ℚ)) (b := (-4 / 14 : ℚ)) hq
    have hc : (((29 / 56 : ℚ)) : ℝ) + (((-4 / 14 : ℚ)) : ℝ) * Real.sqrt 2 =
        q56Val 29 (-4) := by
      dsimp only [q56Val]; norm_num
    rwa [hc] at hf
  have hgt4 : q56Val 29 (-4) < t :=
    lt_of_le_of_ne hge3 hne4.symm
  rcases lt_or_ge t (q56Val 24 (-3)) with hlt4 | hge4
  · exact cover_step_strict 3 2 4 hgt4 hlt4 rfl
  rcases lt_or_ge t (q56Val 16 (-1)) with hlt5 | hge5
  · exact cover_step_nonstrict 1 0 8 hge4 hlt5 rfl
  rcases lt_or_ge t (q56Val 24 (-2)) with hlt6 | hge6
  · exact cover_step_nonstrict 2 1 7 hge5 hlt6 rfl
  rcases lt_or_ge t (q56Val 36 (-4)) with hlt7 | hge7
  · exact cover_step_nonstrict 4 3 3 hge6 hlt7 rfl
  have hne8 : t ≠ q56Val 36 (-4) := by
    have hq : (x : ℚ) ≠ 14 * (-4 / 14 : ℚ) := by
      have hx1 : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      linarith only [hx1]
    have hf := fract_gamma_ne (x := x) (a := (36 / 56 : ℚ)) (b := (-4 / 14 : ℚ)) hq
    have hc : (((36 / 56 : ℚ)) : ℝ) + (((-4 / 14 : ℚ)) : ℝ) * Real.sqrt 2 =
        q56Val 36 (-4) := by
      dsimp only [q56Val]; norm_num
    rwa [hc] at hf
  have hgt8 : q56Val 36 (-4) < t :=
    lt_of_le_of_ne hge7 hne8.symm
  rcases lt_or_ge t (q56Val 32 (-3)) with hlt8 | hge8
  · exact cover_step_strict 3 2 6 hgt8 hlt8 rfl
  rcases lt_or_ge t (q56Val 23 (-1)) with hlt9 | hge9
  · exact cover_step_nonstrict 1 1 0 hge8 hlt9 rfl
  rcases lt_or_ge t (q56Val 32 (-2)) with hlt10 | hge10
  · exact cover_step_nonstrict 2 1 8 hge9 hlt10 rfl
  rcases lt_or_ge t (q56Val 40 (-3)) with hlt11 | hge11
  · exact cover_step_nonstrict 3 2 7 hge10 hlt11 rfl
  rcases lt_or_ge t (q56Val 30 (-1)) with hlt12 | hge12
  · exact cover_step_nonstrict 1 1 1 hge11 hlt12 rfl
  exact cover_step_nonstrict 2 2 0 hge12 ht_mid rfl

private lemma exists_inA356052_within_four_hi (x : ℕ) (hx : 1 ≤ x)
    (hge_init : q56Val 39 (-2) ≤ Int.fract ((x : ℝ) * resonanceSlope))
    (ht1 : Int.fract ((x : ℝ) * resonanceSlope) < q56Val 56 0) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ InA356052 (x + d) := by
  set t : ℝ := Int.fract ((x : ℝ) * resonanceSlope)
  rcases lt_or_ge t (q56Val 48 (-3)) with hlt0 | hge0
  · exact cover_step_nonstrict 3 2 8 hge_init hlt0 rfl
  rcases lt_or_ge t (q56Val 56 (-4)) with hlt1 | hge1
  · exact cover_step_nonstrict 4 3 7 hge0 hlt1 rfl
  rcases lt_or_ge t (q56Val 46 (-2)) with hlt2 | hge2
  · exact cover_step_nonstrict 2 2 1 hge1 hlt2 rfl
  rcases lt_or_ge t (q56Val 55 (-3)) with hlt3 | hge3
  · exact cover_step_nonstrict 3 3 0 hge2 hlt3 rfl
  rcases lt_or_ge t (q56Val 64 (-4)) with hlt4 | hge4
  · exact cover_step_nonstrict 4 3 8 hge3 hlt4 rfl
  rcases lt_or_ge t (q56Val 53 (-2)) with hlt5 | hge5
  · exact cover_step_nonstrict 2 2 2 hge4 hlt5 rfl
  rcases lt_or_ge t (q56Val 62 (-3)) with hlt6 | hge6
  · exact cover_step_nonstrict 3 3 1 hge5 hlt6 rfl
  rcases lt_or_ge t (q56Val 71 (-4)) with hlt7 | hge7
  · exact cover_step_nonstrict 4 4 0 hge6 hlt7 rfl
  rcases lt_or_ge t (q56Val 60 (-2)) with hlt8 | hge8
  · exact cover_step_nonstrict 2 2 3 hge7 hlt8 rfl
  have hne9 : t ≠ q56Val 60 (-2) := by
    have hq : (x : ℚ) ≠ 14 * (-2 / 14 : ℚ) := by
      have hx1 : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      linarith only [hx1]
    have hf := fract_gamma_ne (x := x) (a := (60 / 56 : ℚ)) (b := (-2 / 14 : ℚ)) hq
    have hc : (((60 / 56 : ℚ)) : ℝ) + (((-2 / 14 : ℚ)) : ℝ) * Real.sqrt 2 =
        q56Val 60 (-2) := by
      dsimp only [q56Val]; norm_num
    rwa [hc] at hf
  have hgt9 : q56Val 60 (-2) < t :=
    lt_of_le_of_ne hge8 hne9.symm
  rcases lt_or_ge t (q56Val 56 (-1)) with hlt9 | hge9
  · exact cover_step_strict 1 1 6 hgt9 hlt9 rfl
  rcases lt_or_ge t (q56Val 69 (-3)) with hlt10 | hge10
  · exact cover_step_nonstrict 3 3 2 hge9 hlt10 rfl
  rcases lt_or_ge t (q56Val 78 (-4)) with hlt11 | hge11
  · exact cover_step_nonstrict 4 4 1 hge10 hlt11 rfl
  rcases lt_or_ge t (q56Val 67 (-2)) with hlt12 | hge12
  · exact cover_step_nonstrict 2 2 5 hge11 hlt12 rfl
  have hne13 : t ≠ q56Val 67 (-2) := by
    have hq : (x : ℚ) ≠ 14 * (-2 / 14 : ℚ) := by
      have hx1 : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      linarith only [hx1]
    have hf := fract_gamma_ne (x := x) (a := (67 / 56 : ℚ)) (b := (-2 / 14 : ℚ)) hq
    have hc : (((67 / 56 : ℚ)) : ℝ) + (((-2 / 14 : ℚ)) : ℝ) * Real.sqrt 2 =
        q56Val 67 (-2) := by
      dsimp only [q56Val]; norm_num
    rwa [hc] at hf
  have hgt13 : q56Val 67 (-2) < t :=
    lt_of_le_of_ne hge12 hne13.symm
  exact cover_step_strict 1 1 7 hgt13 ht1 rfl

private lemma exists_inA356052_within_four (x : ℕ) (hx : 1 ≤ x) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 4 ∧ InA356052 (x + d) := by
  have ht0 : q56Val 0 0 < Int.fract ((x : ℝ) * resonanceSlope) := by
    have h0 : q56Val 0 0 = 0 := by simp [q56Val]
    rw [h0]
    rcases lt_or_eq_of_le (Int.fract_nonneg ((x : ℝ) * resonanceSlope)) with h | h
    · exact h
    · exfalso
      apply fract_gamma_ne (x := x) (a := 0) (b := 0)
        (by exact_mod_cast (show x ≠ 0 by omega))
      simpa using h.symm
  have ht1 : Int.fract ((x : ℝ) * resonanceSlope) < q56Val 56 0 := by
    have h1 : q56Val 56 0 = 1 := by dsimp only [q56Val]; norm_num
    rw [h1]
    exact Int.fract_lt_one _
  rcases lt_or_ge (Int.fract ((x : ℝ) * resonanceSlope))
      (q56Val 39 (-2)) with hlo | hhi
  · exact exists_inA356052_within_four_lo x hx ht0 hlo
  · exact exists_inA356052_within_four_hi x hx hhi ht1

private lemma a356052_gap_bounds (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ a356052 (k + 1) - a356052 k ∧ a356052 (k + 1) - a356052 k ≤ 4 := by
  have hlt : a356052 k < a356052 (k + 1) := a356052_strictMono_on hk (by omega)
  obtain ⟨hx1, _⟩ := a356052_mem hk
  obtain ⟨d, hd1, hd4, hmem⟩ := exists_inA356052_within_four (a356052 k) hx1
  have hle : a356052 (k + 1) ≤ a356052 k + d := by
    rw [a356052_le_iff_count (by omega), countUpTo_split, countUpTo_a356052_eq k hk]
    have hne : {x : ℕ | a356052 k + 1 ≤ x ∧ x ≤ a356052 k + d ∧ InA356052 x}.Nonempty :=
      ⟨a356052 k + d, by omega, le_rfl, hmem⟩
    have hfin : {x : ℕ | a356052 k + 1 ≤ x ∧ x ≤ a356052 k + d ∧ InA356052 x}.Finite :=
      (Set.finite_Icc _ _).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
    have hpos : 0 < Set.ncard {x : ℕ | a356052 k + 1 ≤ x ∧ x ≤ a356052 k + d ∧ InA356052 x} :=
      Set.ncard_pos hfin |>.mpr hne
    omega
  omega

private lemma a356052_one : a356052 1 = 1 := by
  have h1 : InA356052 1 := by
    rw [single_rotation_resonance_iff 1 (by omega)]
    have hs2 := sqrt2_bounds
    have hfr : Int.fract ((1 : ℝ) * resonanceSlope) = (10 + Real.sqrt 2) / 14 := by
      rw [one_mul, resonanceSlope]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [Nat.cast_one, hfr]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, by linarith⟩)))))))
  apply le_antisymm
  · rw [a356052_le_iff_count (by omega)]
    have hne : {x : ℕ | 1 ≤ x ∧ x ≤ 1 ∧ InA356052 x}.Nonempty := ⟨1, le_rfl, le_rfl, h1⟩
    have hfin : {x : ℕ | 1 ≤ x ∧ x ≤ 1 ∧ InA356052 x}.Finite :=
      (Set.finite_Icc 1 1).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
    exact Set.ncard_pos hfin |>.mpr hne
  · exact (a356052_mem (by omega)).1

private lemma a356052_le_four_mul (k : ℕ) (hk : 1 ≤ k) : a356052 k ≤ 4 * k := by
  induction hk with
  | refl => rw [a356052_one]; omega
  | @step m hm ih =>
    have hg := (a356052_gap_bounds m hm).2
    change a356052 (m + 1) ≤ 4 * (m + 1)
    omega

private lemma a356056_approx (k : ℕ) :
    |(a356056 k : ℝ) - (2 + Real.sqrt 2 / 2) * (k : ℝ)| ≤ 3 := by
  have hs2 := sqrt2_bounds
  have hrs : slopeS * slopeR = 2 + Real.sqrt 2 / 2 := by
    simp only [slopeR, slopeS]
    nlinarith [sq2_eq]
  have hv1 : (⌊(k : ℝ) * slopeS⌋₊ : ℝ) ≤ (k : ℝ) * slopeS :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) (by simp only [slopeS]; linarith))
  have hv2 : (k : ℝ) * slopeS - 1 < (⌊(k : ℝ) * slopeS⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((k : ℝ) * slopeS)]
  have hu1 : (a356056 k : ℝ) ≤ (⌊(k : ℝ) * slopeS⌋₊ : ℝ) * slopeR :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by simp only [slopeR]; linarith))
  have hu2 : (⌊(k : ℝ) * slopeS⌋₊ : ℝ) * slopeR - 1 < (a356056 k : ℝ) := by
    simp only [a356056]
    linarith [Nat.lt_floor_add_one ((⌊(k : ℝ) * slopeS⌋₊ : ℝ) * slopeR)]
  have hprod : (k : ℝ) * slopeS * slopeR = (2 + Real.sqrt 2 / 2) * (k : ℝ) := by
    rw [mul_assoc, hrs, mul_comm]
  have hr_pos : 0 < slopeR := by dsimp only [slopeR]; linarith
  have hr_lt2 : slopeR < 2 := by dsimp only [slopeR]; linarith
  have hm1 : (⌊(k : ℝ) * slopeS⌋₊ : ℝ) * slopeR ≤ (k : ℝ) * slopeS * slopeR :=
    mul_le_mul_of_nonneg_right hv1 (le_of_lt hr_pos)
  have hm2 : ((k : ℝ) * slopeS - 1) * slopeR < (⌊(k : ℝ) * slopeS⌋₊ : ℝ) * slopeR :=
    mul_lt_mul_of_pos_right hv2 hr_pos
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Exact asymptotic slopes and logarithmic-remainder linear drift law for `A356052(k)`,
`A356056(k)`, and `Delta(k) = A356056(k) - A356052(k)`. -/
theorem asymptotic_slopes_and_linear_drift :
    0 < (284 - 195 * Real.sqrt 2) / 282 ∧
    (∀ k : ℕ, 1 ≤ k →
      |(a356052 k : ℝ) - (140 + 168 * Real.sqrt 2) / 141 * (k : ℝ)| ≤
        70 * (Nat.log 2 k : ℝ) + 220) ∧
    (∀ k : ℕ, 1 ≤ k →
      |(a356081Diff k : ℝ) - (284 - 195 * Real.sqrt 2) / 282 * (k : ℝ)| ≤
        70 * (Nat.log 2 k : ℝ) + 223) ∧
    Filter.Tendsto (fun k : ℕ => (a356052 k : ℝ) / (k : ℝ))
      Filter.atTop (nhds ((140 + 168 * Real.sqrt 2) / 141)) ∧
    Filter.Tendsto (fun k : ℕ => (a356056 k : ℝ) / (k : ℝ))
      Filter.atTop (nhds (2 + Real.sqrt 2 / 2)) ∧
    Filter.Tendsto (fun k : ℕ => (a356081Diff k : ℝ) / (k : ℝ))
      Filter.atTop (nhds ((284 - 195 * Real.sqrt 2) / 282)) := by
  have hs2 := sqrt2_bounds
  have hpos : 0 < (284 - 195 * Real.sqrt 2) / 282 := by linarith
  have hrec : (18 * Real.sqrt 2 - 15) / 28 * ((140 + 168 * Real.sqrt 2) / 141) = 1 := by
    nlinarith [sq2_eq]
  have h52_rem : ∀ k : ℕ, 1 ≤ k →
      |(a356052 k : ℝ) - (140 + 168 * Real.sqrt 2) / 141 * (k : ℝ)| ≤
        70 * (Nat.log 2 k : ℝ) + 220 := by
    intro k hk
    obtain ⟨hx1, _⟩ := a356052_mem hk
    have hd := a356052_ostrowski_discrepancy (a356052 k) hx1
    rw [countUpTo_a356052_eq k hk] at hd
    have hlog : Nat.log 2 (a356052 k) ≤ Nat.log 2 k + 2 := by
      have h1 : a356052 k ≤ 4 * k := a356052_le_four_mul k hk
      have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by omega) k
      have h3 : a356052 k < 2 ^ (Nat.log 2 k + 3) := by
        have hp : 2 ^ (Nat.log 2 k + 3) = 4 * 2 ^ (Nat.log 2 k + 1) := by ring
        omega
      have hlt' := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr h3
      omega
    have hlog_r : (Nat.log 2 (a356052 k) : ℝ) ≤ (Nat.log 2 k : ℝ) + 2 := by exact_mod_cast hlog
    have hnn : (0 : ℝ) ≤ (Nat.log 2 k : ℝ) := Nat.cast_nonneg _
    have hid : (a356052 k : ℝ) - (140 + 168 * Real.sqrt 2) / 141 * (k : ℝ) =
        -((140 + 168 * Real.sqrt 2) / 141) *
          ((k : ℝ) - (18 * Real.sqrt 2 - 15) / 28 * (a356052 k : ℝ)) := by
      calc (a356052 k : ℝ) - (140 + 168 * Real.sqrt 2) / 141 * (k : ℝ)
          = (18 * Real.sqrt 2 - 15) / 28 * ((140 + 168 * Real.sqrt 2) / 141) * (a356052 k : ℝ) -
              (140 + 168 * Real.sqrt 2) / 141 * (k : ℝ) := by rw [hrec, one_mul]
        _ = -((140 + 168 * Real.sqrt 2) / 141) *
              ((k : ℝ) - (18 * Real.sqrt 2 - 15) / 28 * (a356052 k : ℝ)) := by ring
    have hslope_ub : (140 + 168 * Real.sqrt 2) / 141 < (268 : ℝ) / 100 := by linarith
    have hslope_nn : 0 < (140 + 168 * Real.sqrt 2) / 141 := by linarith
    rw [hid, abs_mul, abs_neg, abs_of_pos hslope_nn]
    nlinarith
  have hdiff_rem : ∀ k : ℕ, 1 ≤ k →
      |(a356081Diff k : ℝ) - (284 - 195 * Real.sqrt 2) / 282 * (k : ℝ)| ≤
        70 * (Nat.log 2 k : ℝ) + 223 := by
    intro k hk
    have h1 := h52_rem k hk
    have h2 := a356056_approx k
    have hcast : (a356081Diff k : ℝ) = (a356056 k : ℝ) - (a356052 k : ℝ) := by
      simp [a356081Diff]
    rw [hcast, abs_le]
    rw [abs_le] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have ht52 := tendsto_of_log_discrepancy (by norm_num) (by norm_num) h52_rem
  have ht56 := tendsto_of_log_discrepancy (A := 0) (B := 3) (by norm_num) (by norm_num)
    (fun k _ => by simpa using a356056_approx k)
  have htdiff : Filter.Tendsto (fun k : ℕ => (a356081Diff k : ℝ) / (k : ℝ))
      Filter.atTop (nhds ((284 - 195 * Real.sqrt 2) / 282)) := by
    have hsub := ht56.sub ht52
    have hlim : (2 + Real.sqrt 2 / 2) - (140 + 168 * Real.sqrt 2) / 141 =
        (284 - 195 * Real.sqrt 2) / 282 := by ring
    rw [hlim] at hsub
    refine hsub.congr (fun k => ?_)
    simp [a356081Diff, sub_div]
  exact ⟨hpos, h52_rem, hdiff_rem, ht52, ht56, htdiff⟩

private lemma a356056_window_bound (k D vLo vHi lo hi : ℕ)
    (hvLo : (vLo : ℝ) ≤ (D : ℝ) * slopeS)
    (hvHi : (D : ℝ) * slopeS < (vHi : ℝ))
    (hlo : (lo : ℝ) ≤ (vLo : ℝ) * slopeR)
    (hhi : (vHi : ℝ) * slopeR < (hi : ℝ)) :
    a356056 k + lo ≤ a356056 (k + D) ∧ a356056 (k + D) ≤ a356056 k + hi := by
  have hs0 : 0 ≤ slopeS := le_of_lt (lt_trans zero_lt_one slope_gt_one.2.1)
  have hr0 : 0 ≤ slopeR := le_of_lt (lt_trans zero_lt_one slope_gt_one.1)
  set vk := ⌊(k : ℝ) * slopeS⌋₊
  set vkD := ⌊((k + D : ℕ) : ℝ) * slopeS⌋₊
  have hvk_le : (vk : ℝ) ≤ (k : ℝ) * slopeS := Nat.floor_le (by positivity)
  have hvk_gt : (k : ℝ) * slopeS - 1 < (vk : ℝ) := by
    linarith [Nat.lt_floor_add_one ((k : ℝ) * slopeS)]
  have hdv_lo : vk + vLo ≤ vkD := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    push_cast
    linarith
  have hdv_hi : vkD ≤ vk + vHi := by
    have hlt : vkD < vk + vHi + 1 := by
      apply (Nat.floor_lt (by positivity)).mpr
      push_cast
      linarith
    omega
  constructor
  · dsimp only [a356056]
    apply (Nat.le_floor_iff (by positivity)).mpr
    have h1 : (vk : ℝ) + (vLo : ℝ) ≤ (vkD : ℝ) := by exact_mod_cast hdv_lo
    have hm1 : ((vk : ℝ) + (vLo : ℝ)) * slopeR ≤ (vkD : ℝ) * slopeR :=
      mul_le_mul_of_nonneg_right h1 hr0
    have h2 : (⌊(vk : ℝ) * slopeR⌋₊ : ℝ) ≤ (vk : ℝ) * slopeR := Nat.floor_le (by positivity)
    change ((⌊(vk : ℝ) * slopeR⌋₊ + lo : ℕ) : ℝ) ≤ (vkD : ℝ) * slopeR
    rw [Nat.cast_add]
    linarith
  · have hlt : a356056 (k + D) < a356056 k + hi + 1 := by
      dsimp only [a356056]
      apply (Nat.floor_lt (by positivity)).mpr
      have h1 : (vkD : ℝ) ≤ (vk : ℝ) + (vHi : ℝ) := by exact_mod_cast hdv_hi
      have hm1 : (vkD : ℝ) * slopeR ≤ ((vk : ℝ) + (vHi : ℝ)) * slopeR :=
        mul_le_mul_of_nonneg_right h1 hr0
      have h2 : (vk : ℝ) * slopeR - 1 < (⌊(vk : ℝ) * slopeR⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((vk : ℝ) * slopeR)]
      change (vkD : ℝ) * slopeR < ((⌊(vk : ℝ) * slopeR⌋₊ + hi + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith
    omega

private lemma a356056_win1 (k : ℕ) :
    a356056 k + 1 ≤ a356056 (k + 1) ∧ a356056 (k + 1) ≤ a356056 k + 3 := by
  have h := sqrt2_bounds
  exact a356056_window_bound k 1 1 2 1 3
    (by simp [slopeS]; linarith) (by simp [slopeS]; linarith)
    (by simp [slopeR]) (by simp [slopeR]; linarith)

private lemma a356056_win2 (k : ℕ) :
    a356056 k + 4 ≤ a356056 (k + 2) ∧ a356056 (k + 2) ≤ a356056 k + 6 := by
  have h := sqrt2_bounds
  exact a356056_window_bound k 2 3 4 4 6
    (by simp [slopeS]; linarith) (by simp [slopeS]; linarith)
    (by simp [slopeR]; linarith) (by simp [slopeR]; linarith)

private lemma a356056_win3 (k : ℕ) :
    a356056 k + 7 ≤ a356056 (k + 3) ∧ a356056 (k + 3) ≤ a356056 k + 9 := by
  have h := sqrt2_bounds
  exact a356056_window_bound k 3 5 6 7 9
    (by simp [slopeS]; linarith) (by simp [slopeS]; linarith)
    (by simp [slopeR]; linarith) (by simp [slopeR]; linarith)

private lemma a356056_win6 (k : ℕ) :
    a356056 k + 15 ≤ a356056 (k + 6) ∧ a356056 (k + 6) ≤ a356056 k + 17 := by
  have h := sqrt2_bounds
  exact a356056_window_bound k 6 11 12 15 17
    (by simp [slopeS]; linarith) (by simp [slopeS]; linarith)
    (by simp [slopeR]; linarith) (by simp [slopeR]; linarith)

private lemma a356056_mono {j k : ℕ} (hjk : j ≤ k) : a356056 j ≤ a356056 k := by
  induction hjk with
  | refl => exact le_rfl
  | @step m _ ih =>
    change a356056 j ≤ a356056 (m + 1)
    have h1 := (a356056_win1 m).1
    omega

private lemma a356081Diff_step_bounds (k : ℕ) (hk : 1 ≤ k) :
    (-3 : ℤ) ≤ a356081Diff (k + 1) - a356081Diff k ∧
      a356081Diff (k + 1) - a356081Diff k ≤ 2 := by
  have h52 := a356052_gap_bounds k hk
  have h56 := a356056_win1 k
  simp only [a356081Diff]
  omega

private lemma gap1_window_four {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hw0 : InResonanceWindow t) (hw1 : InResonanceWindow (Int.fract (t + resonanceSlope))) :
    ((9 : ℝ) / 28 - Real.sqrt 2 / 7 < t ∧ t < (1 : ℝ) / 8) ∨
    ((25 : ℝ) / 56 - Real.sqrt 2 / 7 < t ∧ t < (1 : ℝ) / 4) ∨
    ((4 : ℝ) / 7 - Real.sqrt 2 / 7 < t ∧ t < (3 : ℝ) / 8) ∨
    ((67 : ℝ) / 56 - Real.sqrt 2 / 7 < t ∧ t < (1 : ℝ)) := by
  have hs2 := sqrt2_bounds
  rcases lt_or_ge (t + resonanceSlope) 1 with hlow | hhigh
  · have hfr : Int.fract (t + resonanceSlope) = t + (10 + Real.sqrt 2) / 14 := by
      rw [resonanceSlope] at hlow ⊢
      exact Int.fract_eq_self.mpr ⟨by linarith, hlow⟩
    rw [hfr] at hw1
    rw [resonanceSlope] at hlow
    have ht_ub : t < (1 : ℝ) / 4 := by linarith
    rcases hw0 with h | h | h | h | h | h | h | h | h
    · refine Or.inl ⟨?_, h.2⟩
      rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith
    · exfalso
      rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · have hfr : Int.fract (t + resonanceSlope) = t + (10 + Real.sqrt 2) / 14 - 1 := by
      rw [resonanceSlope] at hhigh ⊢
      have hf := fract_eq_sub_int (z := t + (10 + Real.sqrt 2) / 14) 1
        (by rw [Int.cast_one]; exact hhigh) (by rw [Int.cast_one]; linarith)
      rwa [Int.cast_one] at hf
    rw [hfr] at hw1
    rw [resonanceSlope] at hhigh
    rcases hw0 with h | h | h | h | h | h | h | h | h
    · linarith
    · refine Or.inr (Or.inl ⟨?_, h.2⟩)
      rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith
    · refine Or.inr (Or.inr (Or.inl ⟨?_, h.2⟩))
      rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith
    · exfalso; rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith
    · exfalso; rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith
    · exfalso; rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith
    · exfalso; rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith
    · exfalso; rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith
    · refine Or.inr (Or.inr (Or.inr ⟨?_, h.2⟩))
      rcases hw1 with g | g | g | g | g | g | g | g | g <;> linarith

private lemma gap1_fract_six_cells {x : ℕ} (hx : 1 ≤ x)
    (h0 : InA356052 x) (h1 : InA356052 (x + 1)) :
    let t := Int.fract ((x : ℝ) * resonanceSlope)
    ((9 : ℝ) / 28 - Real.sqrt 2 / 7 < t ∧ t < (1 : ℝ) / 8) ∨
    ((25 : ℝ) / 56 - Real.sqrt 2 / 7 < t ∧ t < (1 : ℝ) / 4) ∨
    ((4 : ℝ) / 7 - Real.sqrt 2 / 7 < t ∧ t < (-8 : ℝ) / 7 + 15 / 14 * Real.sqrt 2) ∨
    ((-8 : ℝ) / 7 + 15 / 14 * Real.sqrt 2 < t ∧ t < (3 : ℝ) / 8) ∨
    ((67 : ℝ) / 56 - Real.sqrt 2 / 7 < t ∧ t < (19 : ℝ) / 7 - 17 / 14 * Real.sqrt 2) ∨
    ((19 : ℝ) / 7 - 17 / 14 * Real.sqrt 2 < t ∧ t < (1 : ℝ)) := by
  set t := Int.fract ((x : ℝ) * resonanceSlope)
  have hw0 : InResonanceWindow t := (single_rotation_resonance_iff x hx).mp h0
  have hw1 := (single_rotation_resonance_iff (x + 1) (by omega)).mp h1
  have ht_shift : Int.fract (((x + 1 : ℕ) : ℝ) * resonanceSlope) =
      Int.fract (t + resonanceSlope) := by
    have : ((x + 1 : ℕ) : ℝ) * resonanceSlope =
        (⌊(x : ℝ) * resonanceSlope⌋ : ℝ) + (t + resonanceSlope) := by
      simp only [t, Int.fract]; push_cast; ring
    rw [this, Int.fract_intCast_add]
  rw [ht_shift] at hw1
  have hne_c1 : t ≠ (-8 : ℝ) / 7 + 15 / 14 * Real.sqrt 2 := by
    by_cases hx15 : x = 15
    · subst hx15
      intro heq
      set k : ℤ := ⌊((15 : ℕ) : ℝ) * resonanceSlope⌋
      have h1 : ((15 : ℕ) : ℝ) * resonanceSlope - (k : ℝ) =
          (-8 : ℝ) / 7 + 15 / 14 * Real.sqrt 2 := by
        dsimp only [t] at heq
        rwa [Int.fract] at heq
      rw [Nat.cast_ofNat, resonanceSlope] at h1
      have h2 : (83 : ℝ) = 7 * (k : ℝ) := by linarith
      have h3 : (83 : ℤ) = 7 * k := by exact_mod_cast h2
      omega
    · have hf := fract_gamma_ne (x := x) (a := (-8 / 7 : ℚ)) (b := (15 / 14 : ℚ)) (by
        intro hq
        have : (x : ℚ) = 15 := by linarith
        exact hx15 (by exact_mod_cast this))
      have hcast : (((-8 / 7 : ℚ) : ℝ)) + (((15 / 14 : ℚ) : ℝ)) * Real.sqrt 2 =
          (-8 : ℝ) / 7 + 15 / 14 * Real.sqrt 2 := by norm_num
      rwa [hcast] at hf
  have hne_c2 : t ≠ (19 : ℝ) / 7 - 17 / 14 * Real.sqrt 2 := by
    have hf := fract_gamma_ne (x := x) (a := (19 / 7 : ℚ)) (b := (-17 / 14 : ℚ)) (by
      have hx1 : (1 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
      linarith)
    have hcast : (((19 / 7 : ℚ) : ℝ)) + (((-17 / 14 : ℚ) : ℝ)) * Real.sqrt 2 =
        (19 : ℝ) / 7 - 17 / 14 * Real.sqrt 2 := by norm_num; ring
    rwa [hcast] at hf
  have hfour := gap1_window_four (Int.fract_nonneg _) (Int.fract_lt_one _) hw0 hw1
  rcases hfour with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases lt_trichotomy t ((-8 : ℝ) / 7 + 15 / 14 * Real.sqrt 2) with hlt | heq | hgt
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, hlt⟩))
    · exact absurd heq hne_c1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hgt, h.2⟩)))
  · rcases lt_trichotomy t ((19 : ℝ) / 7 - 17 / 14 * Real.sqrt 2) with hlt | heq | hgt
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, hlt⟩))))
    · exact absurd heq hne_c2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hgt, h.2⟩))))

private lemma shift_inA356052_pos {x : ℕ} {s m : ℤ} (idx : ℕ) (hidx : idx < 9)
    (hxs : 1 ≤ (x : ℤ) + s)
    (hL : winL idx < Int.fract ((x : ℝ) * resonanceSlope) + (s : ℝ) * resonanceSlope - (m : ℝ))
    (hR : Int.fract ((x : ℝ) * resonanceSlope) + (s : ℝ) * resonanceSlope - (m : ℝ) < winR idx) :
    InA356052 ((x : ℤ) + s).toNat := by
  set y : ℕ := ((x : ℤ) + s).toNat
  have hy1 : 1 ≤ y := by omega
  have hy_cast : (y : ℝ) = (x : ℝ) + (s : ℝ) := by
    have : (y : ℤ) = (x : ℤ) + s := by omega
    exact_mod_cast this
  rw [single_rotation_resonance_iff y hy1, inResonanceWindow_iff_fin]
  obtain ⟨hL0, _, hR1⟩ := win_bounds_all hidx
  set w := Int.fract ((x : ℝ) * resonanceSlope) + (s : ℝ) * resonanceSlope - (m : ℝ)
  have heq : (y : ℝ) * resonanceSlope = ((⌊(x : ℝ) * resonanceSlope⌋ + m : ℤ) : ℝ) + w := by
    rw [hy_cast]
    simp only [w, Int.fract]
    push_cast
    ring
  refine ⟨idx, hidx, ?_⟩
  rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact ⟨hL, hR⟩

private noncomputable def gapL : ℕ → ℝ
  | 0 => 0
  | 1 => (1 : ℝ) / 8
  | 2 => (1 : ℝ) / 4
  | 3 => (3 : ℝ) / 8
  | 4 => (1 : ℝ) / 2
  | 5 => (4 : ℝ) / 7
  | 6 => (5 : ℝ) / 8
  | 7 => (5 : ℝ) / 7
  | _ => (6 : ℝ) / 7

private lemma gapL_nonneg {g : ℕ} (hg : g < 9) : 0 ≤ gapL g := by
  have hc : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [gapL] <;> norm_num

private lemma not_inResonanceWindow_of_gap {g : ℕ} (hg : g < 9) {w : ℝ}
    (hL : gapL g ≤ w) (hR : w ≤ winL g) : ¬ InResonanceWindow w := by
  rw [inResonanceWindow_iff_fin]
  rintro ⟨i, hi9, hi1, hi2⟩
  rcases lt_or_ge i g with hlt | hge
  · have hsep : winR i ≤ gapL g := by
      have hpred : winR (g - 1) = gapL g := by
        have hc : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [winR, gapL]
      rcases eq_or_lt_of_le (show i ≤ g - 1 by omega) with rfl | hlt2
      · linarith
      · have h1 := win_mono_sep hlt2 (show g - 1 < 9 by omega)
        have h2 := (win_bounds_all (i := g - 1) (by omega)).2.1
        linarith
    linarith
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · have h1 := win_mono_sep hgt hi9
      have h2 := (win_bounds_all hg).2.1
      linarith

private lemma shift_inA356052_pos' {x y : ℕ} (s m : ℤ) (idx : ℕ) (hidx : idx < 9)
    (hy : 1 ≤ y ∧ (y : ℤ) = (x : ℤ) + s)
    (hL : winL idx <
      Int.fract ((x : ℝ) * resonanceSlope) + (s : ℝ) * ((10 + Real.sqrt 2) / 14) - (m : ℝ))
    (hR : Int.fract ((x : ℝ) * resonanceSlope) +
      (s : ℝ) * ((10 + Real.sqrt 2) / 14) - (m : ℝ) < winR idx) :
    InA356052 y := by
  have h := shift_inA356052_pos (x := x) (s := s) (m := m) idx hidx (by omega) hL hR
  rwa [show ((x : ℤ) + s).toNat = y by omega] at h

private lemma shift_inA356052_neg {x y : ℕ} (s m : ℤ) (g : ℕ) (hg : g < 9)
    (hy : 1 ≤ y ∧ (y : ℤ) = (x : ℤ) + s)
    (hL : gapL g ≤
      Int.fract ((x : ℝ) * resonanceSlope) + (s : ℝ) * ((10 + Real.sqrt 2) / 14) - (m : ℝ))
    (hR : Int.fract ((x : ℝ) * resonanceSlope) +
      (s : ℝ) * ((10 + Real.sqrt 2) / 14) - (m : ℝ) ≤ winL g) :
    ¬ InA356052 y := by
  have hg0 : 0 ≤ gapL g := gapL_nonneg hg
  have hg1 : winL g < 1 := by
    have := win_bounds_all hg
    linarith
  have hy_cast : (y : ℝ) = (x : ℝ) + (s : ℝ) := by exact_mod_cast hy.2
  rw [single_rotation_resonance_iff y hy.1]
  set w := Int.fract ((x : ℝ) * resonanceSlope) + (s : ℝ) * resonanceSlope - (m : ℝ)
  have hw_L : gapL g ≤ w := hL
  have hw_R : w ≤ winL g := hR
  have heq : (y : ℝ) * resonanceSlope = ((⌊(x : ℝ) * resonanceSlope⌋ + m : ℤ) : ℝ) + w := by
    rw [hy_cast]; simp only [w, Int.fract]; push_cast; ring
  rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact not_inResonanceWindow_of_gap hg hw_L hw_R

private lemma a356052_step_of_no_between {j a b : ℕ} (hj : 1 ≤ j) (hab : a < b)
    (ha : a356052 j = a) (hb : InA356052 b)
    (hno : ∀ y : ℕ, a < y → y < b → ¬ InA356052 y) :
    a356052 (j + 1) = b := by
  have hset : {x : ℕ | a + 1 ≤ x ∧ x ≤ b ∧ InA356052 x} = {b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · rfl
      · exact absurd h3 (hno x (by omega) hlt)
    · rintro rfl
      exact ⟨by omega, le_rfl, hb⟩
  apply le_antisymm
  · rw [a356052_le_iff_count (by omega)]
    have hsp := countUpTo_split InA356052 a (b - a)
    rw [show a + (b - a) = b by omega, ← ha, countUpTo_a356052_eq j hj] at hsp
    rw [hsp, ha, hset, Set.ncard_singleton]
  · by_contra hlt
    have h1 : a < a356052 (j + 1) := by rw [← ha]; exact a356052_strictMono_on hj (by omega)
    have h2 : a356052 (j + 1) < b := by omega
    exact hno (a356052 (j + 1)) h1 h2 (a356052_mem (by omega)).2

private lemma a356052_prev_of_no_between {j a b : ℕ} (hj : 2 ≤ j) (_ha1 : 1 ≤ a) (_hab : a < b)
    (hb : a356052 j = b) (ha : InA356052 a)
    (hno : ∀ y : ℕ, a < y → y < b → ¬ InA356052 y) :
    a356052 (j - 1) = a := by
  rcases lt_trichotomy (a356052 (j - 1)) a with hlt | heq | hgt
  · have hc1 : countUpTo InA356052 (a356052 (j - 1)) = j - 1 :=
      countUpTo_a356052_eq (j - 1) (by omega)
    have hc2 : j ≤ countUpTo InA356052 a := by
      have hsp := countUpTo_split InA356052 (a356052 (j - 1)) (a - a356052 (j - 1))
      rw [show a356052 (j - 1) + (a - a356052 (j - 1)) = a by omega, hc1] at hsp
      have hne : {x : ℕ | a356052 (j - 1) + 1 ≤ x ∧ x ≤ a ∧ InA356052 x}.Nonempty :=
        ⟨a, by omega, le_rfl, ha⟩
      have hfin : {x : ℕ | a356052 (j - 1) + 1 ≤ x ∧ x ≤ a ∧ InA356052 x}.Finite :=
        (Set.finite_Icc _ _).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
      have hpos := Set.ncard_pos hfin |>.mpr hne
      omega
    have hle_a := (a356052_le_iff_count (by omega)).mpr hc2
    omega
  · exact heq
  · have hlt_b : a356052 (j - 1) < b := by
      rw [← hb]; exact a356052_strictMono_on (by omega) (by omega)
    exact absurd (a356052_mem (by omega)).2 (hno _ hgt hlt_b)

private def gapLA : ℕ → ℤ
  | 0 => 0 | 1 => 7 | 2 => 14 | 3 => 21 | 4 => 28
  | 5 => 32 | 6 => 35 | 7 => 40 | _ => 48

private lemma gapL_eq_q56 {g : ℕ} (hg : g < 9) : gapL g = q56Val (gapLA g) 0 := by
  rcases (by omega : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [gapL, gapLA, q56Val]; push_cast; ring)

private def shiftPosOkB (aL bL aR bR s m : ℤ) (idx : ℕ) : Bool :=
  Nat.ble (idx + 1) 9 &&
    q56Ok (aL + 40 * s - 56 * m - winLA idx) (bL + s + 1) &&
    q56Ok (winRA idx - aR - 40 * s + 56 * m) (-bR - s)

private def shiftNegOkB (aL bL aR bR s m : ℤ) (g : ℕ) : Bool :=
  Nat.ble (g + 1) 9 &&
    q56Ok (aL + 40 * s - 56 * m - gapLA g) (bL + s) &&
    q56Ok (winLA g - aR - 40 * s + 56 * m) (-1 - bR - s)

private lemma shiftPosFast {x y : ℕ} {aL bL aR bR : ℤ}
    (hcL : q56Val aL bL < Int.fract ((x : ℝ) * resonanceSlope))
    (hcR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val aR bR)
    (s m : ℤ) (idx : ℕ) (hy : 1 ≤ y ∧ (y : ℤ) = (x : ℤ) + s)
    (hB : shiftPosOkB aL bL aR bR s m idx = true) : InA356052 y := by
  simp only [shiftPosOkB, Bool.and_eq_true, Nat.ble_eq] at hB
  rcases hB with ⟨⟨hidx, hokL⟩, hokR⟩
  have h1 := q56_nonneg hokL
  have h2 := q56_nonneg hokR
  refine shift_inA356052_pos' (x := x) s m idx hidx hy ?_ ?_
  · rw [winL_eq_q56 hidx]; dsimp only [q56Val] at hcL ⊢; push_cast at h1 ⊢; linarith
  · rw [winR_eq_q56 hidx]; dsimp only [q56Val] at hcR ⊢; push_cast at h2 ⊢; linarith

private lemma shiftNegFast {x y : ℕ} {aL bL aR bR : ℤ}
    (hcL : q56Val aL bL < Int.fract ((x : ℝ) * resonanceSlope))
    (hcR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val aR bR)
    (s m : ℤ) (g : ℕ) (hy : 1 ≤ y ∧ (y : ℤ) = (x : ℤ) + s)
    (hB : shiftNegOkB aL bL aR bR s m g = true) : ¬ InA356052 y := by
  simp only [shiftNegOkB, Bool.and_eq_true, Nat.ble_eq] at hB
  rcases hB with ⟨⟨hg, hokL⟩, hokR⟩
  have h1 := q56_nonneg hokL
  have h2 := q56_nonneg hokR
  refine shift_inA356052_neg (x := x) s m g hg hy ?_ ?_
  · rw [gapL_eq_q56 hg]; dsimp only [q56Val] at hcL ⊢; push_cast at h1 ⊢; linarith
  · rw [winL_eq_q56 hg]; dsimp only [q56Val] at hcR ⊢; push_cast at h2 ⊢; linarith

private lemma step_gap1 {j j' a b : ℕ} (hj : 1 ≤ j) (hjj : j + 1 = j') (hab : a + 1 = b)
    (ha : a356052 j = a) (hb : InA356052 b) : a356052 j' = b :=
  hjj ▸ a356052_step_of_no_between hj (by omega) ha hb (fun _ h1 h2 => by omega)

private lemma step_gap2 {j j' a m1 b : ℕ} (hj : 1 ≤ j) (hjj : j + 1 = j')
    (hab : m1 = a + 1 ∧ b = a + 2) (ha : a356052 j = a) (hb : InA356052 b)
    (hm1 : ¬ InA356052 m1) : a356052 j' = b :=
  hjj ▸ a356052_step_of_no_between hj (by omega) ha hb
    (fun y h1 h2 => by rwa [show y = m1 by omega])

private lemma step_gap4 {j j' a m1 m2 m3 b : ℕ} (hj : 1 ≤ j) (hjj : j + 1 = j')
    (hab : m1 = a + 1 ∧ m2 = a + 2 ∧ m3 = a + 3 ∧ b = a + 4)
    (ha : a356052 j = a) (hb : InA356052 b)
    (hm1 : ¬ InA356052 m1) (hm2 : ¬ InA356052 m2) (hm3 : ¬ InA356052 m3) :
    a356052 j' = b :=
  hjj ▸ a356052_step_of_no_between hj (by omega) ha hb (fun y h1 h2 => by
    rcases (by omega : y = m1 ∨ y = m2 ∨ y = m3) with rfl | rfl | rfl
    · exact hm1
    · exact hm2
    · exact hm3)

private lemma prev_gap2 {j j' a m1 b : ℕ} (hj : 2 ≤ j) (hjj : j - 1 = j') (ha1 : 1 ≤ a)
    (hab : m1 = a + 1 ∧ b = a + 2) (hb : a356052 j = b) (ha : InA356052 a)
    (hm1 : ¬ InA356052 m1) : a356052 j' = a :=
  hjj ▸ a356052_prev_of_no_between hj ha1 (by omega) hb ha
    (fun y h1 h2 => by rwa [show y = m1 by omega])

private lemma prev_gap4 {j j' a m1 m2 m3 b : ℕ} (hj : 2 ≤ j) (hjj : j - 1 = j') (ha1 : 1 ≤ a)
    (hab : m1 = a + 1 ∧ m2 = a + 2 ∧ m3 = a + 3 ∧ b = a + 4)
    (hb : a356052 j = b) (ha : InA356052 a)
    (hm1 : ¬ InA356052 m1) (hm2 : ¬ InA356052 m2) (hm3 : ¬ InA356052 m3) :
    a356052 j' = a :=
  hjj ▸ a356052_prev_of_no_between hj ha1 (by omega) hb ha (fun y h1 h2 => by
    rcases (by omega : y = m1 ∨ y = m2 ∨ y = m3) with rfl | rfl | rfl
    · exact hm1
    · exact hm2
    · exact hm3)

private lemma cell0_offsets {k x : ℕ} (hk : 8 ≤ k) (hx : 19 ≤ x)
    (hxk : a356052 (k - 1) = x)
    (hcL' : (9 : ℝ) / 28 - Real.sqrt 2 / 7 < Int.fract ((x : ℝ) * resonanceSlope))
    (hcR' : Int.fract ((x : ℝ) * resonanceSlope) < (1 / 8 : ℝ)) :
    a356052 (k - 7) = x - 16 ∧
    a356052 (k - 6) = x - 14 ∧
    a356052 (k - 5) = x - 12 ∧
    a356052 (k - 4) = x - 10 ∧
    a356052 (k - 3) = x - 6 ∧
    a356052 (k - 2) = x - 2 ∧
    a356052 (k) = x + 1 ∧
    a356052 (k + 1) = x + 3 ∧
    a356052 (k + 2) = x + 5 ∧
    a356052 (k + 3) = x + 7 ∧
    a356052 (k + 4) = x + 11 ∧
    a356052 (k + 5) = x + 15 ∧
    a356052 (k + 6) = x + 17 := by
  have hcL : q56Val 18 (-2) < Int.fract ((x : ℝ) * resonanceSlope) := by
    convert hcL' using 1; dsimp only [q56Val]; ring
  have hcR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val 7 0 := by
    convert hcR' using 1; dsimp only [q56Val]; ring
  have hm16 : InA356052 (x - 16) :=
    shiftPosFast hcL hcR (-16) (-13) 0 (by clear * - hx; omega) rfl
  have hm15 : ¬ InA356052 (x - 15) :=
    shiftNegFast hcL hcR (-15) (-13) 8 (by clear * - hx; omega) rfl
  have hm14 : InA356052 (x - 14) :=
    shiftPosFast hcL hcR (-14) (-12) 6 (by clear * - hx; omega) rfl
  have hm13 : ¬ InA356052 (x - 13) :=
    shiftNegFast hcL hcR (-13) (-11) 4 (by clear * - hx; omega) rfl
  have hm12 : InA356052 (x - 12) :=
    shiftPosFast hcL hcR (-12) (-10) 2 (by clear * - hx; omega) rfl
  have hm11 : ¬ InA356052 (x - 11) :=
    shiftNegFast hcL hcR (-11) (-9) 1 (by clear * - hx; omega) rfl
  have hm10 : InA356052 (x - 10) :=
    shiftPosFast hcL hcR (-10) (-9) 8 (by clear * - hx; omega) rfl
  have hm9 : ¬ InA356052 (x - 9) :=
    shiftNegFast hcL hcR (-9) (-8) 7 (by clear * - hx; omega) rfl
  have hm8 : ¬ InA356052 (x - 8) :=
    shiftNegFast hcL hcR (-8) (-7) 5 (by clear * - hx; omega) rfl
  have hm7 : ¬ InA356052 (x - 7) :=
    shiftNegFast hcL hcR (-7) (-6) 3 (by clear * - hx; omega) rfl
  have hm6 : InA356052 (x - 6) :=
    shiftPosFast hcL hcR (-6) (-5) 1 (by clear * - hx; omega) rfl
  have hm5 : ¬ InA356052 (x - 5) :=
    shiftNegFast hcL hcR (-5) (-4) 0 (by clear * - hx; omega) rfl
  have hm4 : ¬ InA356052 (x - 4) :=
    shiftNegFast hcL hcR (-4) (-4) 8 (by clear * - hx; omega) rfl
  have hm3 : ¬ InA356052 (x - 3) :=
    shiftNegFast hcL hcR (-3) (-3) 6 (by clear * - hx; omega) rfl
  have hm2 : InA356052 (x - 2) :=
    shiftPosFast hcL hcR (-2) (-2) 3 (by clear * - hx; omega) rfl
  have hm1 : ¬ InA356052 (x - 1) :=
    shiftNegFast hcL hcR (-1) (-1) 2 (by clear * - hx; omega) rfl
  have hp1 : InA356052 (x + 1) :=
    shiftPosFast hcL hcR (1) (0) 8 (by clear * - hx; omega) rfl
  have hp2 : ¬ InA356052 (x + 2) :=
    shiftNegFast hcL hcR (2) (1) 7 (by clear * - hx; omega) rfl
  have hp3 : InA356052 (x + 3) :=
    shiftPosFast hcL hcR (3) (2) 4 (by clear * - hx; omega) rfl
  have hp4 : ¬ InA356052 (x + 4) :=
    shiftNegFast hcL hcR (4) (3) 3 (by clear * - hx; omega) rfl
  have hp5 : InA356052 (x + 5) :=
    shiftPosFast hcL hcR (5) (4) 1 (by clear * - hx; omega) rfl
  have hp6 : ¬ InA356052 (x + 6) :=
    shiftNegFast hcL hcR (6) (5) 0 (by clear * - hx; omega) rfl
  have hp7 : InA356052 (x + 7) :=
    shiftPosFast hcL hcR (7) (5) 7 (by clear * - hx; omega) rfl
  have hp8 : ¬ InA356052 (x + 8) :=
    shiftNegFast hcL hcR (8) (6) 6 (by clear * - hx; omega) rfl
  have hp9 : ¬ InA356052 (x + 9) :=
    shiftNegFast hcL hcR (9) (7) 3 (by clear * - hx; omega) rfl
  have hp10 : ¬ InA356052 (x + 10) :=
    shiftNegFast hcL hcR (10) (8) 2 (by clear * - hx; omega) rfl
  have hp11 : InA356052 (x + 11) :=
    shiftPosFast hcL hcR (11) (9) 0 (by clear * - hx; omega) rfl
  have hp12 : ¬ InA356052 (x + 12) :=
    shiftNegFast hcL hcR (12) (9) 8 (by clear * - hx; omega) rfl
  have hp13 : ¬ InA356052 (x + 13) :=
    shiftNegFast hcL hcR (13) (10) 7 (by clear * - hx; omega) rfl
  have hp14 : ¬ InA356052 (x + 14) :=
    shiftNegFast hcL hcR (14) (11) 4 (by clear * - hx; omega) rfl
  have hp15 : InA356052 (x + 15) :=
    shiftPosFast hcL hcR (15) (12) 2 (by clear * - hx; omega) rfl
  have hp16 : ¬ InA356052 (x + 16) :=
    shiftNegFast hcL hcR (16) (13) 1 (by clear * - hx; omega) rfl
  have hp17 : InA356052 (x + 17) :=
    shiftPosFast hcL hcR (17) (13) 8 (by clear * - hx; omega) rfl
  have hf0 : a356052 (k) = x + 1 :=
    step_gap1 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hxk hp1
  have hf1 : a356052 (k + 1) = x + 3 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf0 hp3 hp2
  have hf2 : a356052 (k + 2) = x + 5 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf1 hp5 hp4
  have hf3 : a356052 (k + 3) = x + 7 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf2 hp7 hp6
  have hf4 : a356052 (k + 4) = x + 11 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf3 hp11 hp8 hp9 hp10
  have hf5 : a356052 (k + 5) = x + 15 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf4 hp15 hp12 hp13 hp14
  have hf6 : a356052 (k + 6) = x + 17 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf5 hp17 hp16
  have hb0 : a356052 (k - 2) = x - 2 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hxk hm2 hm1
  have hb1 : a356052 (k - 3) = x - 6 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb0 hm6 hm5 hm4 hm3
  have hb2 : a356052 (k - 4) = x - 10 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb1 hm10 hm9 hm8 hm7
  have hb3 : a356052 (k - 5) = x - 12 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb2 hm12 hm11
  have hb4 : a356052 (k - 6) = x - 14 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb3 hm14 hm13
  have hb5 : a356052 (k - 7) = x - 16 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb4 hm16 hm15
  exact ⟨hb5, hb4, hb3, hb2, hb1, hb0, hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩

private lemma cell1_offsets {k x : ℕ} (hk : 8 ≤ k) (hx : 19 ≤ x)
    (hxk : a356052 (k - 1) = x)
    (hcL' : (25 : ℝ) / 56 - Real.sqrt 2 / 7 < Int.fract ((x : ℝ) * resonanceSlope))
    (hcR' : Int.fract ((x : ℝ) * resonanceSlope) < (1 / 4 : ℝ)) :
    a356052 (k - 7) = x - 16 ∧
    a356052 (k - 6) = x - 14 ∧
    a356052 (k - 5) = x - 10 ∧
    a356052 (k - 4) = x - 6 ∧
    a356052 (k - 3) = x - 4 ∧
    a356052 (k - 2) = x - 2 ∧
    a356052 (k) = x + 1 ∧
    a356052 (k + 1) = x + 3 ∧
    a356052 (k + 2) = x + 7 ∧
    a356052 (k + 3) = x + 11 ∧
    a356052 (k + 4) = x + 13 ∧
    a356052 (k + 5) = x + 15 ∧
    a356052 (k + 6) = x + 17 := by
  have hcL : q56Val 25 (-2) < Int.fract ((x : ℝ) * resonanceSlope) := by
    convert hcL' using 1; dsimp only [q56Val]; ring
  have hcR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val 14 0 := by
    convert hcR' using 1; dsimp only [q56Val]; ring
  have hm16 : InA356052 (x - 16) :=
    shiftPosFast hcL hcR (-16) (-13) 1 (by clear * - hx; omega) rfl
  have hm15 : ¬ InA356052 (x - 15) :=
    shiftNegFast hcL hcR (-15) (-12) 0 (by clear * - hx; omega) rfl
  have hm14 : InA356052 (x - 14) :=
    shiftPosFast hcL hcR (-14) (-12) 7 (by clear * - hx; omega) rfl
  have hm13 : ¬ InA356052 (x - 13) :=
    shiftNegFast hcL hcR (-13) (-11) 6 (by clear * - hx; omega) rfl
  have hm12 : ¬ InA356052 (x - 12) :=
    shiftNegFast hcL hcR (-12) (-10) 3 (by clear * - hx; omega) rfl
  have hm11 : ¬ InA356052 (x - 11) :=
    shiftNegFast hcL hcR (-11) (-9) 2 (by clear * - hx; omega) rfl
  have hm10 : InA356052 (x - 10) :=
    shiftPosFast hcL hcR (-10) (-8) 0 (by clear * - hx; omega) rfl
  have hm9 : ¬ InA356052 (x - 9) :=
    shiftNegFast hcL hcR (-9) (-8) 8 (by clear * - hx; omega) rfl
  have hm8 : ¬ InA356052 (x - 8) :=
    shiftNegFast hcL hcR (-8) (-7) 7 (by clear * - hx; omega) rfl
  have hm7 : ¬ InA356052 (x - 7) :=
    shiftNegFast hcL hcR (-7) (-6) 4 (by clear * - hx; omega) rfl
  have hm6 : InA356052 (x - 6) :=
    shiftPosFast hcL hcR (-6) (-5) 2 (by clear * - hx; omega) rfl
  have hm5 : ¬ InA356052 (x - 5) :=
    shiftNegFast hcL hcR (-5) (-4) 1 (by clear * - hx; omega) rfl
  have hm4 : InA356052 (x - 4) :=
    shiftPosFast hcL hcR (-4) (-4) 8 (by clear * - hx; omega) rfl
  have hm3 : ¬ InA356052 (x - 3) :=
    shiftNegFast hcL hcR (-3) (-3) 7 (by clear * - hx; omega) rfl
  have hm2 : InA356052 (x - 2) :=
    shiftPosFast hcL hcR (-2) (-2) 5 (by clear * - hx; omega) rfl
  have hm1 : ¬ InA356052 (x - 1) :=
    shiftNegFast hcL hcR (-1) (-1) 3 (by clear * - hx; omega) rfl
  have hp1 : InA356052 (x + 1) :=
    shiftPosFast hcL hcR (1) (1) 0 (by clear * - hx; omega) rfl
  have hp2 : ¬ InA356052 (x + 2) :=
    shiftNegFast hcL hcR (2) (1) 8 (by clear * - hx; omega) rfl
  have hp3 : InA356052 (x + 3) :=
    shiftPosFast hcL hcR (3) (2) 6 (by clear * - hx; omega) rfl
  have hp4 : ¬ InA356052 (x + 4) :=
    shiftNegFast hcL hcR (4) (3) 4 (by clear * - hx; omega) rfl
  have hp5 : ¬ InA356052 (x + 5) :=
    shiftNegFast hcL hcR (5) (4) 2 (by clear * - hx; omega) rfl
  have hp6 : ¬ InA356052 (x + 6) :=
    shiftNegFast hcL hcR (6) (5) 1 (by clear * - hx; omega) rfl
  have hp7 : InA356052 (x + 7) :=
    shiftPosFast hcL hcR (7) (5) 8 (by clear * - hx; omega) rfl
  have hp8 : ¬ InA356052 (x + 8) :=
    shiftNegFast hcL hcR (8) (6) 7 (by clear * - hx; omega) rfl
  have hp9 : ¬ InA356052 (x + 9) :=
    shiftNegFast hcL hcR (9) (7) 5 (by clear * - hx; omega) rfl
  have hp10 : ¬ InA356052 (x + 10) :=
    shiftNegFast hcL hcR (10) (8) 3 (by clear * - hx; omega) rfl
  have hp11 : InA356052 (x + 11) :=
    shiftPosFast hcL hcR (11) (9) 1 (by clear * - hx; omega) rfl
  have hp12 : ¬ InA356052 (x + 12) :=
    shiftNegFast hcL hcR (12) (10) 0 (by clear * - hx; omega) rfl
  have hp13 : InA356052 (x + 13) :=
    shiftPosFast hcL hcR (13) (10) 7 (by clear * - hx; omega) rfl
  have hp14 : ¬ InA356052 (x + 14) :=
    shiftNegFast hcL hcR (14) (11) 6 (by clear * - hx; omega) rfl
  have hp15 : InA356052 (x + 15) :=
    shiftPosFast hcL hcR (15) (12) 3 (by clear * - hx; omega) rfl
  have hp16 : ¬ InA356052 (x + 16) :=
    shiftNegFast hcL hcR (16) (13) 2 (by clear * - hx; omega) rfl
  have hp17 : InA356052 (x + 17) :=
    shiftPosFast hcL hcR (17) (14) 0 (by clear * - hx; omega) rfl
  have hf0 : a356052 (k) = x + 1 :=
    step_gap1 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hxk hp1
  have hf1 : a356052 (k + 1) = x + 3 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf0 hp3 hp2
  have hf2 : a356052 (k + 2) = x + 7 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf1 hp7 hp4 hp5 hp6
  have hf3 : a356052 (k + 3) = x + 11 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf2 hp11 hp8 hp9 hp10
  have hf4 : a356052 (k + 4) = x + 13 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf3 hp13 hp12
  have hf5 : a356052 (k + 5) = x + 15 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf4 hp15 hp14
  have hf6 : a356052 (k + 6) = x + 17 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf5 hp17 hp16
  have hb0 : a356052 (k - 2) = x - 2 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hxk hm2 hm1
  have hb1 : a356052 (k - 3) = x - 4 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb0 hm4 hm3
  have hb2 : a356052 (k - 4) = x - 6 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb1 hm6 hm5
  have hb3 : a356052 (k - 5) = x - 10 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb2 hm10 hm9 hm8 hm7
  have hb4 : a356052 (k - 6) = x - 14 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb3 hm14 hm13 hm12 hm11
  have hb5 : a356052 (k - 7) = x - 16 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb4 hm16 hm15
  exact ⟨hb5, hb4, hb3, hb2, hb1, hb0, hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩

private lemma cell2_offsets {k x : ℕ} (hk : 8 ≤ k) (hx : 19 ≤ x)
    (hxk : a356052 (k - 1) = x)
    (hcL' : (4 : ℝ) / 7 - Real.sqrt 2 / 7 < Int.fract ((x : ℝ) * resonanceSlope))
    (hcR' : Int.fract ((x : ℝ) * resonanceSlope) < (-8 : ℝ) / 7 + 15 / 14 * Real.sqrt 2) :
    a356052 (k - 7) = x - 18 ∧
    a356052 (k - 6) = x - 14 ∧
    a356052 (k - 5) = x - 10 ∧
    a356052 (k - 4) = x - 8 ∧
    a356052 (k - 3) = x - 6 ∧
    a356052 (k - 2) = x - 4 ∧
    a356052 (k) = x + 1 ∧
    a356052 (k + 1) = x + 3 ∧
    a356052 (k + 2) = x + 7 ∧
    a356052 (k + 3) = x + 9 ∧
    a356052 (k + 4) = x + 11 ∧
    a356052 (k + 5) = x + 13 ∧
    a356052 (k + 6) = x + 17 := by
  have hcL : q56Val 32 (-2) < Int.fract ((x : ℝ) * resonanceSlope) := by
    convert hcL' using 1; dsimp only [q56Val]; ring
  have hcR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val (-64) 15 := by
    convert hcR' using 1; dsimp only [q56Val]; ring
  have hm18 : InA356052 (x - 18) :=
    shiftPosFast hcL hcR (-18) (-15) 6 (by clear * - hx; omega) rfl
  have hm17 : ¬ InA356052 (x - 17) :=
    shiftNegFast hcL hcR (-17) (-14) 4 (by clear * - hx; omega) rfl
  have hm16 : ¬ InA356052 (x - 16) :=
    shiftNegFast hcL hcR (-16) (-13) 2 (by clear * - hx; omega) rfl
  have hm15 : ¬ InA356052 (x - 15) :=
    shiftNegFast hcL hcR (-15) (-12) 1 (by clear * - hx; omega) rfl
  have hm14 : InA356052 (x - 14) :=
    shiftPosFast hcL hcR (-14) (-12) 8 (by clear * - hx; omega) rfl
  have hm13 : ¬ InA356052 (x - 13) :=
    shiftNegFast hcL hcR (-13) (-11) 7 (by clear * - hx; omega) rfl
  have hm12 : ¬ InA356052 (x - 12) :=
    shiftNegFast hcL hcR (-12) (-10) 5 (by clear * - hx; omega) rfl
  have hm11 : ¬ InA356052 (x - 11) :=
    shiftNegFast hcL hcR (-11) (-9) 3 (by clear * - hx; omega) rfl
  have hm10 : InA356052 (x - 10) :=
    shiftPosFast hcL hcR (-10) (-8) 1 (by clear * - hx; omega) rfl
  have hm9 : ¬ InA356052 (x - 9) :=
    shiftNegFast hcL hcR (-9) (-7) 0 (by clear * - hx; omega) rfl
  have hm8 : InA356052 (x - 8) :=
    shiftPosFast hcL hcR (-8) (-7) 7 (by clear * - hx; omega) rfl
  have hm7 : ¬ InA356052 (x - 7) :=
    shiftNegFast hcL hcR (-7) (-6) 6 (by clear * - hx; omega) rfl
  have hm6 : InA356052 (x - 6) :=
    shiftPosFast hcL hcR (-6) (-5) 3 (by clear * - hx; omega) rfl
  have hm5 : ¬ InA356052 (x - 5) :=
    shiftNegFast hcL hcR (-5) (-4) 2 (by clear * - hx; omega) rfl
  have hm4 : InA356052 (x - 4) :=
    shiftPosFast hcL hcR (-4) (-3) 0 (by clear * - hx; omega) rfl
  have hm3 : ¬ InA356052 (x - 3) :=
    shiftNegFast hcL hcR (-3) (-3) 8 (by clear * - hx; omega) rfl
  have hm2 : ¬ InA356052 (x - 2) :=
    shiftNegFast hcL hcR (-2) (-2) 7 (by clear * - hx; omega) rfl
  have hm1 : ¬ InA356052 (x - 1) :=
    shiftNegFast hcL hcR (-1) (-1) 4 (by clear * - hx; omega) rfl
  have hp1 : InA356052 (x + 1) :=
    shiftPosFast hcL hcR (1) (1) 1 (by clear * - hx; omega) rfl
  have hp2 : ¬ InA356052 (x + 2) :=
    shiftNegFast hcL hcR (2) (2) 0 (by clear * - hx; omega) rfl
  have hp3 : InA356052 (x + 3) :=
    shiftPosFast hcL hcR (3) (2) 7 (by clear * - hx; omega) rfl
  have hp4 : ¬ InA356052 (x + 4) :=
    shiftNegFast hcL hcR (4) (3) 6 (by clear * - hx; omega) rfl
  have hp5 : ¬ InA356052 (x + 5) :=
    shiftNegFast hcL hcR (5) (4) 3 (by clear * - hx; omega) rfl
  have hp6 : ¬ InA356052 (x + 6) :=
    shiftNegFast hcL hcR (6) (5) 2 (by clear * - hx; omega) rfl
  have hp7 : InA356052 (x + 7) :=
    shiftPosFast hcL hcR (7) (6) 0 (by clear * - hx; omega) rfl
  have hp8 : ¬ InA356052 (x + 8) :=
    shiftNegFast hcL hcR (8) (6) 8 (by clear * - hx; omega) rfl
  have hp9 : InA356052 (x + 9) :=
    shiftPosFast hcL hcR (9) (7) 6 (by clear * - hx; omega) rfl
  have hp10 : ¬ InA356052 (x + 10) :=
    shiftNegFast hcL hcR (10) (8) 4 (by clear * - hx; omega) rfl
  have hp11 : InA356052 (x + 11) :=
    shiftPosFast hcL hcR (11) (9) 2 (by clear * - hx; omega) rfl
  have hp12 : ¬ InA356052 (x + 12) :=
    shiftNegFast hcL hcR (12) (10) 1 (by clear * - hx; omega) rfl
  have hp13 : InA356052 (x + 13) :=
    shiftPosFast hcL hcR (13) (10) 8 (by clear * - hx; omega) rfl
  have hp14 : ¬ InA356052 (x + 14) :=
    shiftNegFast hcL hcR (14) (11) 7 (by clear * - hx; omega) rfl
  have hp15 : ¬ InA356052 (x + 15) :=
    shiftNegFast hcL hcR (15) (12) 5 (by clear * - hx; omega) rfl
  have hp16 : ¬ InA356052 (x + 16) :=
    shiftNegFast hcL hcR (16) (13) 3 (by clear * - hx; omega) rfl
  have hp17 : InA356052 (x + 17) :=
    shiftPosFast hcL hcR (17) (14) 1 (by clear * - hx; omega) rfl
  have hf0 : a356052 (k) = x + 1 :=
    step_gap1 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hxk hp1
  have hf1 : a356052 (k + 1) = x + 3 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf0 hp3 hp2
  have hf2 : a356052 (k + 2) = x + 7 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf1 hp7 hp4 hp5 hp6
  have hf3 : a356052 (k + 3) = x + 9 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf2 hp9 hp8
  have hf4 : a356052 (k + 4) = x + 11 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf3 hp11 hp10
  have hf5 : a356052 (k + 5) = x + 13 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf4 hp13 hp12
  have hf6 : a356052 (k + 6) = x + 17 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf5 hp17 hp14 hp15 hp16
  have hb0 : a356052 (k - 2) = x - 4 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hxk hm4 hm3 hm2 hm1
  have hb1 : a356052 (k - 3) = x - 6 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb0 hm6 hm5
  have hb2 : a356052 (k - 4) = x - 8 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb1 hm8 hm7
  have hb3 : a356052 (k - 5) = x - 10 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb2 hm10 hm9
  have hb4 : a356052 (k - 6) = x - 14 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb3 hm14 hm13 hm12 hm11
  have hb5 : a356052 (k - 7) = x - 18 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb4 hm18 hm17 hm16 hm15
  exact ⟨hb5, hb4, hb3, hb2, hb1, hb0, hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩

private lemma cell3_offsets {k x : ℕ} (hk : 8 ≤ k) (hx : 19 ≤ x)
    (hxk : a356052 (k - 1) = x)
    (hcL' : (-8 : ℝ) / 7 + 15 / 14 * Real.sqrt 2 < Int.fract ((x : ℝ) * resonanceSlope))
    (hcR' : Int.fract ((x : ℝ) * resonanceSlope) < (3 / 8 : ℝ)) :
    a356052 (k - 7) = x - 16 ∧
    a356052 (k - 6) = x - 14 ∧
    a356052 (k - 5) = x - 10 ∧
    a356052 (k - 4) = x - 8 ∧
    a356052 (k - 3) = x - 6 ∧
    a356052 (k - 2) = x - 4 ∧
    a356052 (k) = x + 1 ∧
    a356052 (k + 1) = x + 3 ∧
    a356052 (k + 2) = x + 7 ∧
    a356052 (k + 3) = x + 9 ∧
    a356052 (k + 4) = x + 11 ∧
    a356052 (k + 5) = x + 13 ∧
    a356052 (k + 6) = x + 17 := by
  have hcL : q56Val (-64) 15 < Int.fract ((x : ℝ) * resonanceSlope) := by
    convert hcL' using 1; dsimp only [q56Val]; ring
  have hcR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val 21 0 := by
    convert hcR' using 1; dsimp only [q56Val]; ring
  have hm16 : InA356052 (x - 16) :=
    shiftPosFast hcL hcR (-16) (-13) 2 (by clear * - hx; omega) rfl
  have hm15 : ¬ InA356052 (x - 15) :=
    shiftNegFast hcL hcR (-15) (-12) 1 (by clear * - hx; omega) rfl
  have hm14 : InA356052 (x - 14) :=
    shiftPosFast hcL hcR (-14) (-12) 8 (by clear * - hx; omega) rfl
  have hm13 : ¬ InA356052 (x - 13) :=
    shiftNegFast hcL hcR (-13) (-11) 7 (by clear * - hx; omega) rfl
  have hm12 : ¬ InA356052 (x - 12) :=
    shiftNegFast hcL hcR (-12) (-10) 5 (by clear * - hx; omega) rfl
  have hm11 : ¬ InA356052 (x - 11) :=
    shiftNegFast hcL hcR (-11) (-9) 3 (by clear * - hx; omega) rfl
  have hm10 : InA356052 (x - 10) :=
    shiftPosFast hcL hcR (-10) (-8) 1 (by clear * - hx; omega) rfl
  have hm9 : ¬ InA356052 (x - 9) :=
    shiftNegFast hcL hcR (-9) (-7) 0 (by clear * - hx; omega) rfl
  have hm8 : InA356052 (x - 8) :=
    shiftPosFast hcL hcR (-8) (-7) 7 (by clear * - hx; omega) rfl
  have hm7 : ¬ InA356052 (x - 7) :=
    shiftNegFast hcL hcR (-7) (-6) 6 (by clear * - hx; omega) rfl
  have hm6 : InA356052 (x - 6) :=
    shiftPosFast hcL hcR (-6) (-5) 3 (by clear * - hx; omega) rfl
  have hm5 : ¬ InA356052 (x - 5) :=
    shiftNegFast hcL hcR (-5) (-4) 2 (by clear * - hx; omega) rfl
  have hm4 : InA356052 (x - 4) :=
    shiftPosFast hcL hcR (-4) (-3) 0 (by clear * - hx; omega) rfl
  have hm3 : ¬ InA356052 (x - 3) :=
    shiftNegFast hcL hcR (-3) (-3) 8 (by clear * - hx; omega) rfl
  have hm2 : ¬ InA356052 (x - 2) :=
    shiftNegFast hcL hcR (-2) (-2) 7 (by clear * - hx; omega) rfl
  have hm1 : ¬ InA356052 (x - 1) :=
    shiftNegFast hcL hcR (-1) (-1) 4 (by clear * - hx; omega) rfl
  have hp1 : InA356052 (x + 1) :=
    shiftPosFast hcL hcR (1) (1) 1 (by clear * - hx; omega) rfl
  have hp2 : ¬ InA356052 (x + 2) :=
    shiftNegFast hcL hcR (2) (2) 0 (by clear * - hx; omega) rfl
  have hp3 : InA356052 (x + 3) :=
    shiftPosFast hcL hcR (3) (2) 7 (by clear * - hx; omega) rfl
  have hp4 : ¬ InA356052 (x + 4) :=
    shiftNegFast hcL hcR (4) (3) 6 (by clear * - hx; omega) rfl
  have hp5 : ¬ InA356052 (x + 5) :=
    shiftNegFast hcL hcR (5) (4) 3 (by clear * - hx; omega) rfl
  have hp6 : ¬ InA356052 (x + 6) :=
    shiftNegFast hcL hcR (6) (5) 2 (by clear * - hx; omega) rfl
  have hp7 : InA356052 (x + 7) :=
    shiftPosFast hcL hcR (7) (6) 0 (by clear * - hx; omega) rfl
  have hp8 : ¬ InA356052 (x + 8) :=
    shiftNegFast hcL hcR (8) (6) 8 (by clear * - hx; omega) rfl
  have hp9 : InA356052 (x + 9) :=
    shiftPosFast hcL hcR (9) (7) 6 (by clear * - hx; omega) rfl
  have hp10 : ¬ InA356052 (x + 10) :=
    shiftNegFast hcL hcR (10) (8) 4 (by clear * - hx; omega) rfl
  have hp11 : InA356052 (x + 11) :=
    shiftPosFast hcL hcR (11) (9) 2 (by clear * - hx; omega) rfl
  have hp12 : ¬ InA356052 (x + 12) :=
    shiftNegFast hcL hcR (12) (10) 1 (by clear * - hx; omega) rfl
  have hp13 : InA356052 (x + 13) :=
    shiftPosFast hcL hcR (13) (10) 8 (by clear * - hx; omega) rfl
  have hp14 : ¬ InA356052 (x + 14) :=
    shiftNegFast hcL hcR (14) (11) 7 (by clear * - hx; omega) rfl
  have hp15 : ¬ InA356052 (x + 15) :=
    shiftNegFast hcL hcR (15) (12) 5 (by clear * - hx; omega) rfl
  have hp16 : ¬ InA356052 (x + 16) :=
    shiftNegFast hcL hcR (16) (13) 3 (by clear * - hx; omega) rfl
  have hp17 : InA356052 (x + 17) :=
    shiftPosFast hcL hcR (17) (14) 1 (by clear * - hx; omega) rfl
  have hf0 : a356052 (k) = x + 1 :=
    step_gap1 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hxk hp1
  have hf1 : a356052 (k + 1) = x + 3 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf0 hp3 hp2
  have hf2 : a356052 (k + 2) = x + 7 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf1 hp7 hp4 hp5 hp6
  have hf3 : a356052 (k + 3) = x + 9 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf2 hp9 hp8
  have hf4 : a356052 (k + 4) = x + 11 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf3 hp11 hp10
  have hf5 : a356052 (k + 5) = x + 13 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf4 hp13 hp12
  have hf6 : a356052 (k + 6) = x + 17 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf5 hp17 hp14 hp15 hp16
  have hb0 : a356052 (k - 2) = x - 4 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hxk hm4 hm3 hm2 hm1
  have hb1 : a356052 (k - 3) = x - 6 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb0 hm6 hm5
  have hb2 : a356052 (k - 4) = x - 8 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb1 hm8 hm7
  have hb3 : a356052 (k - 5) = x - 10 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb2 hm10 hm9
  have hb4 : a356052 (k - 6) = x - 14 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb3 hm14 hm13 hm12 hm11
  have hb5 : a356052 (k - 7) = x - 16 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb4 hm16 hm15
  exact ⟨hb5, hb4, hb3, hb2, hb1, hb0, hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩

private lemma cell4_offsets {k x : ℕ} (hk : 8 ≤ k) (hx : 19 ≤ x)
    (hxk : a356052 (k - 1) = x)
    (hcL' : (67 : ℝ) / 56 - Real.sqrt 2 / 7 < Int.fract ((x : ℝ) * resonanceSlope))
    (hcR' : Int.fract ((x : ℝ) * resonanceSlope) < (19 : ℝ) / 7 - 17 / 14 * Real.sqrt 2) :
    a356052 (k - 7) = x - 16 ∧
    a356052 (k - 6) = x - 12 ∧
    a356052 (k - 5) = x - 10 ∧
    a356052 (k - 4) = x - 8 ∧
    a356052 (k - 3) = x - 6 ∧
    a356052 (k - 2) = x - 2 ∧
    a356052 (k) = x + 1 ∧
    a356052 (k + 1) = x + 5 ∧
    a356052 (k + 2) = x + 7 ∧
    a356052 (k + 3) = x + 9 ∧
    a356052 (k + 4) = x + 11 ∧
    a356052 (k + 5) = x + 15 ∧
    a356052 (k + 6) = x + 17 := by
  have hcL : q56Val 67 (-2) < Int.fract ((x : ℝ) * resonanceSlope) := by
    convert hcL' using 1; dsimp only [q56Val]; ring
  have hcR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val 152 (-17) := by
    convert hcR' using 1; dsimp only [q56Val]; ring
  have hm16 : InA356052 (x - 16) :=
    shiftPosFast hcL hcR (-16) (-13) 8 (by clear * - hx; omega) rfl
  have hm15 : ¬ InA356052 (x - 15) :=
    shiftNegFast hcL hcR (-15) (-12) 7 (by clear * - hx; omega) rfl
  have hm14 : ¬ InA356052 (x - 14) :=
    shiftNegFast hcL hcR (-14) (-11) 5 (by clear * - hx; omega) rfl
  have hm13 : ¬ InA356052 (x - 13) :=
    shiftNegFast hcL hcR (-13) (-10) 3 (by clear * - hx; omega) rfl
  have hm12 : InA356052 (x - 12) :=
    shiftPosFast hcL hcR (-12) (-9) 1 (by clear * - hx; omega) rfl
  have hm11 : ¬ InA356052 (x - 11) :=
    shiftNegFast hcL hcR (-11) (-8) 0 (by clear * - hx; omega) rfl
  have hm10 : InA356052 (x - 10) :=
    shiftPosFast hcL hcR (-10) (-8) 7 (by clear * - hx; omega) rfl
  have hm9 : ¬ InA356052 (x - 9) :=
    shiftNegFast hcL hcR (-9) (-7) 6 (by clear * - hx; omega) rfl
  have hm8 : InA356052 (x - 8) :=
    shiftPosFast hcL hcR (-8) (-6) 3 (by clear * - hx; omega) rfl
  have hm7 : ¬ InA356052 (x - 7) :=
    shiftNegFast hcL hcR (-7) (-5) 2 (by clear * - hx; omega) rfl
  have hm6 : InA356052 (x - 6) :=
    shiftPosFast hcL hcR (-6) (-4) 0 (by clear * - hx; omega) rfl
  have hm5 : ¬ InA356052 (x - 5) :=
    shiftNegFast hcL hcR (-5) (-4) 8 (by clear * - hx; omega) rfl
  have hm4 : ¬ InA356052 (x - 4) :=
    shiftNegFast hcL hcR (-4) (-3) 7 (by clear * - hx; omega) rfl
  have hm3 : ¬ InA356052 (x - 3) :=
    shiftNegFast hcL hcR (-3) (-2) 4 (by clear * - hx; omega) rfl
  have hm2 : InA356052 (x - 2) :=
    shiftPosFast hcL hcR (-2) (-1) 2 (by clear * - hx; omega) rfl
  have hm1 : ¬ InA356052 (x - 1) :=
    shiftNegFast hcL hcR (-1) (0) 1 (by clear * - hx; omega) rfl
  have hp1 : InA356052 (x + 1) :=
    shiftPosFast hcL hcR (1) (1) 7 (by clear * - hx; omega) rfl
  have hp2 : ¬ InA356052 (x + 2) :=
    shiftNegFast hcL hcR (2) (2) 6 (by clear * - hx; omega) rfl
  have hp3 : ¬ InA356052 (x + 3) :=
    shiftNegFast hcL hcR (3) (3) 3 (by clear * - hx; omega) rfl
  have hp4 : ¬ InA356052 (x + 4) :=
    shiftNegFast hcL hcR (4) (4) 2 (by clear * - hx; omega) rfl
  have hp5 : InA356052 (x + 5) :=
    shiftPosFast hcL hcR (5) (5) 0 (by clear * - hx; omega) rfl
  have hp6 : ¬ InA356052 (x + 6) :=
    shiftNegFast hcL hcR (6) (5) 8 (by clear * - hx; omega) rfl
  have hp7 : InA356052 (x + 7) :=
    shiftPosFast hcL hcR (7) (6) 6 (by clear * - hx; omega) rfl
  have hp8 : ¬ InA356052 (x + 8) :=
    shiftNegFast hcL hcR (8) (7) 4 (by clear * - hx; omega) rfl
  have hp9 : InA356052 (x + 9) :=
    shiftPosFast hcL hcR (9) (8) 2 (by clear * - hx; omega) rfl
  have hp10 : ¬ InA356052 (x + 10) :=
    shiftNegFast hcL hcR (10) (9) 1 (by clear * - hx; omega) rfl
  have hp11 : InA356052 (x + 11) :=
    shiftPosFast hcL hcR (11) (9) 8 (by clear * - hx; omega) rfl
  have hp12 : ¬ InA356052 (x + 12) :=
    shiftNegFast hcL hcR (12) (10) 7 (by clear * - hx; omega) rfl
  have hp13 : ¬ InA356052 (x + 13) :=
    shiftNegFast hcL hcR (13) (11) 5 (by clear * - hx; omega) rfl
  have hp14 : ¬ InA356052 (x + 14) :=
    shiftNegFast hcL hcR (14) (12) 3 (by clear * - hx; omega) rfl
  have hp15 : InA356052 (x + 15) :=
    shiftPosFast hcL hcR (15) (13) 1 (by clear * - hx; omega) rfl
  have hp16 : ¬ InA356052 (x + 16) :=
    shiftNegFast hcL hcR (16) (14) 0 (by clear * - hx; omega) rfl
  have hp17 : InA356052 (x + 17) :=
    shiftPosFast hcL hcR (17) (14) 7 (by clear * - hx; omega) rfl
  have hf0 : a356052 (k) = x + 1 :=
    step_gap1 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hxk hp1
  have hf1 : a356052 (k + 1) = x + 5 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf0 hp5 hp2 hp3 hp4
  have hf2 : a356052 (k + 2) = x + 7 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf1 hp7 hp6
  have hf3 : a356052 (k + 3) = x + 9 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf2 hp9 hp8
  have hf4 : a356052 (k + 4) = x + 11 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf3 hp11 hp10
  have hf5 : a356052 (k + 5) = x + 15 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf4 hp15 hp12 hp13 hp14
  have hf6 : a356052 (k + 6) = x + 17 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf5 hp17 hp16
  have hb0 : a356052 (k - 2) = x - 2 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hxk hm2 hm1
  have hb1 : a356052 (k - 3) = x - 6 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb0 hm6 hm5 hm4 hm3
  have hb2 : a356052 (k - 4) = x - 8 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb1 hm8 hm7
  have hb3 : a356052 (k - 5) = x - 10 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb2 hm10 hm9
  have hb4 : a356052 (k - 6) = x - 12 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb3 hm12 hm11
  have hb5 : a356052 (k - 7) = x - 16 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb4 hm16 hm15 hm14 hm13
  exact ⟨hb5, hb4, hb3, hb2, hb1, hb0, hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩

private lemma cell5_offsets {k x : ℕ} (hk : 8 ≤ k) (hx : 19 ≤ x)
    (hxk : a356052 (k - 1) = x)
    (hcL' : (19 : ℝ) / 7 - 17 / 14 * Real.sqrt 2 < Int.fract ((x : ℝ) * resonanceSlope))
    (hcR' : Int.fract ((x : ℝ) * resonanceSlope) < (1 : ℝ)) :
    a356052 (k - 7) = x - 16 ∧
    a356052 (k - 6) = x - 12 ∧
    a356052 (k - 5) = x - 10 ∧
    a356052 (k - 4) = x - 8 ∧
    a356052 (k - 3) = x - 6 ∧
    a356052 (k - 2) = x - 2 ∧
    a356052 (k) = x + 1 ∧
    a356052 (k + 1) = x + 5 ∧
    a356052 (k + 2) = x + 7 ∧
    a356052 (k + 3) = x + 9 ∧
    a356052 (k + 4) = x + 11 ∧
    a356052 (k + 5) = x + 15 ∧
    a356052 (k + 6) = x + 19 := by
  have hcL : q56Val 152 (-17) < Int.fract ((x : ℝ) * resonanceSlope) := by
    convert hcL' using 1; dsimp only [q56Val]; ring
  have hcR : Int.fract ((x : ℝ) * resonanceSlope) < q56Val 56 0 := by
    convert hcR' using 1; dsimp only [q56Val]; ring
  have hm16 : InA356052 (x - 16) :=
    shiftPosFast hcL hcR (-16) (-13) 8 (by clear * - hx; omega) rfl
  have hm15 : ¬ InA356052 (x - 15) :=
    shiftNegFast hcL hcR (-15) (-12) 7 (by clear * - hx; omega) rfl
  have hm14 : ¬ InA356052 (x - 14) :=
    shiftNegFast hcL hcR (-14) (-11) 5 (by clear * - hx; omega) rfl
  have hm13 : ¬ InA356052 (x - 13) :=
    shiftNegFast hcL hcR (-13) (-10) 3 (by clear * - hx; omega) rfl
  have hm12 : InA356052 (x - 12) :=
    shiftPosFast hcL hcR (-12) (-9) 1 (by clear * - hx; omega) rfl
  have hm11 : ¬ InA356052 (x - 11) :=
    shiftNegFast hcL hcR (-11) (-8) 0 (by clear * - hx; omega) rfl
  have hm10 : InA356052 (x - 10) :=
    shiftPosFast hcL hcR (-10) (-8) 7 (by clear * - hx; omega) rfl
  have hm9 : ¬ InA356052 (x - 9) :=
    shiftNegFast hcL hcR (-9) (-7) 6 (by clear * - hx; omega) rfl
  have hm8 : InA356052 (x - 8) :=
    shiftPosFast hcL hcR (-8) (-6) 3 (by clear * - hx; omega) rfl
  have hm7 : ¬ InA356052 (x - 7) :=
    shiftNegFast hcL hcR (-7) (-5) 2 (by clear * - hx; omega) rfl
  have hm6 : InA356052 (x - 6) :=
    shiftPosFast hcL hcR (-6) (-4) 0 (by clear * - hx; omega) rfl
  have hm5 : ¬ InA356052 (x - 5) :=
    shiftNegFast hcL hcR (-5) (-4) 8 (by clear * - hx; omega) rfl
  have hm4 : ¬ InA356052 (x - 4) :=
    shiftNegFast hcL hcR (-4) (-3) 7 (by clear * - hx; omega) rfl
  have hm3 : ¬ InA356052 (x - 3) :=
    shiftNegFast hcL hcR (-3) (-2) 4 (by clear * - hx; omega) rfl
  have hm2 : InA356052 (x - 2) :=
    shiftPosFast hcL hcR (-2) (-1) 2 (by clear * - hx; omega) rfl
  have hm1 : ¬ InA356052 (x - 1) :=
    shiftNegFast hcL hcR (-1) (0) 1 (by clear * - hx; omega) rfl
  have hp1 : InA356052 (x + 1) :=
    shiftPosFast hcL hcR (1) (1) 7 (by clear * - hx; omega) rfl
  have hp2 : ¬ InA356052 (x + 2) :=
    shiftNegFast hcL hcR (2) (2) 6 (by clear * - hx; omega) rfl
  have hp3 : ¬ InA356052 (x + 3) :=
    shiftNegFast hcL hcR (3) (3) 3 (by clear * - hx; omega) rfl
  have hp4 : ¬ InA356052 (x + 4) :=
    shiftNegFast hcL hcR (4) (4) 2 (by clear * - hx; omega) rfl
  have hp5 : InA356052 (x + 5) :=
    shiftPosFast hcL hcR (5) (5) 0 (by clear * - hx; omega) rfl
  have hp6 : ¬ InA356052 (x + 6) :=
    shiftNegFast hcL hcR (6) (5) 8 (by clear * - hx; omega) rfl
  have hp7 : InA356052 (x + 7) :=
    shiftPosFast hcL hcR (7) (6) 6 (by clear * - hx; omega) rfl
  have hp8 : ¬ InA356052 (x + 8) :=
    shiftNegFast hcL hcR (8) (7) 4 (by clear * - hx; omega) rfl
  have hp9 : InA356052 (x + 9) :=
    shiftPosFast hcL hcR (9) (8) 2 (by clear * - hx; omega) rfl
  have hp10 : ¬ InA356052 (x + 10) :=
    shiftNegFast hcL hcR (10) (9) 1 (by clear * - hx; omega) rfl
  have hp11 : InA356052 (x + 11) :=
    shiftPosFast hcL hcR (11) (9) 8 (by clear * - hx; omega) rfl
  have hp12 : ¬ InA356052 (x + 12) :=
    shiftNegFast hcL hcR (12) (10) 7 (by clear * - hx; omega) rfl
  have hp13 : ¬ InA356052 (x + 13) :=
    shiftNegFast hcL hcR (13) (11) 5 (by clear * - hx; omega) rfl
  have hp14 : ¬ InA356052 (x + 14) :=
    shiftNegFast hcL hcR (14) (12) 3 (by clear * - hx; omega) rfl
  have hp15 : InA356052 (x + 15) :=
    shiftPosFast hcL hcR (15) (13) 1 (by clear * - hx; omega) rfl
  have hp16 : ¬ InA356052 (x + 16) :=
    shiftNegFast hcL hcR (16) (14) 0 (by clear * - hx; omega) rfl
  have hp17 : ¬ InA356052 (x + 17) :=
    shiftNegFast hcL hcR (17) (14) 8 (by clear * - hx; omega) rfl
  have hp18 : ¬ InA356052 (x + 18) :=
    shiftNegFast hcL hcR (18) (15) 6 (by clear * - hx; omega) rfl
  have hp19 : InA356052 (x + 19) :=
    shiftPosFast hcL hcR (19) (16) 3 (by clear * - hx; omega) rfl
  have hf0 : a356052 (k) = x + 1 :=
    step_gap1 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hxk hp1
  have hf1 : a356052 (k + 1) = x + 5 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf0 hp5 hp2 hp3 hp4
  have hf2 : a356052 (k + 2) = x + 7 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf1 hp7 hp6
  have hf3 : a356052 (k + 3) = x + 9 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf2 hp9 hp8
  have hf4 : a356052 (k + 4) = x + 11 :=
    step_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf3 hp11 hp10
  have hf5 : a356052 (k + 5) = x + 15 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf4 hp15 hp12 hp13 hp14
  have hf6 : a356052 (k + 6) = x + 19 :=
    step_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) hf5 hp19 hp16 hp17 hp18
  have hb0 : a356052 (k - 2) = x - 2 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hxk hm2 hm1
  have hb1 : a356052 (k - 3) = x - 6 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb0 hm6 hm5 hm4 hm3
  have hb2 : a356052 (k - 4) = x - 8 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb1 hm8 hm7
  have hb3 : a356052 (k - 5) = x - 10 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb2 hm10 hm9
  have hb4 : a356052 (k - 6) = x - 12 :=
    prev_gap2 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb3 hm12 hm11
  have hb5 : a356052 (k - 7) = x - 16 :=
    prev_gap4 (by clear * - hk; omega) (by clear * - hk; omega)
      (by clear * - hx; omega) (by clear * - hx; omega) hb4 hm16 hm15 hm14 hm13
  exact ⟨hb5, hb4, hb3, hb2, hb1, hb0, hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩

private def missFloorOkB (x k g : ℕ) : Bool :=
  Nat.ble 1 x && Nat.ble (g + 1) 9 &&
    q56Ok (40 * (x : ℤ) - 56 * (k : ℤ) - gapLA g) (x : ℤ) &&
    q56Ok (winLA g - 40 * (x : ℤ) + 56 * (k : ℤ)) (-1 - (x : ℤ))

private lemma not_in52_fast (x k g : ℕ) (hB : missFloorOkB x k g = true) : ¬ InA356052 x := by
  simp only [missFloorOkB, Bool.and_eq_true, Nat.ble_eq] at hB
  rcases hB with ⟨⟨⟨hx, hg⟩, hL⟩, hR⟩
  have h1 := q56_nonneg hL
  have h2 := q56_nonneg hR
  have hg0 : 0 ≤ gapL g := gapL_nonneg hg
  have hg1 : winL g < 1 := by linarith [(win_bounds_all hg).2.1, (win_bounds_all hg).2.2]
  have hgl : gapL g ≤ (x : ℝ) * resonanceSlope - ((k : ℤ) : ℝ) := by
    rw [gapL_eq_q56 hg, resonanceSlope]; dsimp only [q56Val]; push_cast at h1 ⊢; linarith
  have hgr : (x : ℝ) * resonanceSlope - ((k : ℤ) : ℝ) ≤ winL g := by
    rw [winL_eq_q56 hg, resonanceSlope]; dsimp only [q56Val]; push_cast at h2 ⊢; linarith
  intro h52
  have hw := (single_rotation_resonance_iff x hx).mp h52
  rw [fract_eq_sub_int (k : ℤ) (by linarith) (by linarith)] at hw
  exact not_inResonanceWindow_of_gap hg hgl hgr hw

private lemma a356052_seven_ge_19 : 19 ≤ a356052 7 := by
  by_contra hlt
  have hc : 7 ≤ countUpTo InA356052 18 := (a356052_le_iff_count (by omega)).mp (by omega)
  have hsub : {x : ℕ | 1 ≤ x ∧ x ≤ 18 ∧ InA356052 x} ⊆
      (({1, 5, 7, 9, 11, 15} : Finset ℕ) : Set ℕ) := by
    intro x ⟨hx1, hx18, h52⟩
    rcases (by omega : x = 1 ∨ x = 5 ∨ x = 7 ∨ x = 9 ∨ x = 11 ∨ x = 15 ∨
        x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 10 ∨ x = 12 ∨ x = 13 ∨
        x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 18) with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact absurd h52 (not_in52_fast 2 1 6 rfl)
    · exact absurd h52 (not_in52_fast 3 2 3 rfl)
    · exact absurd h52 (not_in52_fast 4 3 2 rfl)
    · exact absurd h52 (not_in52_fast 6 4 8 rfl)
    · exact absurd h52 (not_in52_fast 8 6 4 rfl)
    · exact absurd h52 (not_in52_fast 10 8 1 rfl)
    · exact absurd h52 (not_in52_fast 12 9 7 rfl)
    · exact absurd h52 (not_in52_fast 13 10 5 rfl)
    · exact absurd h52 (not_in52_fast 14 11 3 rfl)
    · exact absurd h52 (not_in52_fast 16 13 0 rfl)
    · exact absurd h52 (not_in52_fast 17 13 8 rfl)
    · exact absurd h52 (not_in52_fast 18 14 6 rfl)
  have hle6 : countUpTo InA356052 18 ≤ 6 := by
    calc countUpTo InA356052 18
        ≤ (({1, 5, 7, 9, 11, 15} : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ({1, 5, 7, 9, 11, 15} : Finset ℕ).card := Set.ncard_coe_finset _
      _ ≤ 6 := by simp
  omega

private lemma ivt_omega_core (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 : ℕ)
    (s0 s1 s2 s3 s4 s5 s8 s9 s10 s11 s12 s13 : ℤ)
    (hg0 : u7 = u6 + 3)
    (hw1 : (u0 + 1 ≤ u1 ∧ u1 ≤ u0 + 3) ∧ (u1 + 1 ≤ u2 ∧ u2 ≤ u1 + 3) ∧
      (u2 + 1 ≤ u3 ∧ u3 ≤ u2 + 3) ∧ (u3 + 1 ≤ u4 ∧ u4 ≤ u3 + 3) ∧
      (u4 + 1 ≤ u5 ∧ u5 ≤ u4 + 3) ∧ (u5 + 1 ≤ u6 ∧ u6 ≤ u5 + 3) ∧
      (u7 + 1 ≤ u8 ∧ u8 ≤ u7 + 3) ∧ (u8 + 1 ≤ u9 ∧ u9 ≤ u8 + 3) ∧
      (u9 + 1 ≤ u10 ∧ u10 ≤ u9 + 3) ∧ (u10 + 1 ≤ u11 ∧ u11 ≤ u10 + 3) ∧
      (u11 + 1 ≤ u12 ∧ u12 ≤ u11 + 3) ∧ (u12 + 1 ≤ u13 ∧ u13 ≤ u12 + 3))
    (hw2 : (u0 + 4 ≤ u2 ∧ u2 ≤ u0 + 6) ∧ (u1 + 4 ≤ u3 ∧ u3 ≤ u1 + 6) ∧
      (u2 + 4 ≤ u4 ∧ u4 ≤ u2 + 6) ∧ (u3 + 4 ≤ u5 ∧ u5 ≤ u3 + 6) ∧
      (u4 + 4 ≤ u6 ∧ u6 ≤ u4 + 6) ∧ (u5 + 4 ≤ u7 ∧ u7 ≤ u5 + 6) ∧
      (u6 + 4 ≤ u8 ∧ u8 ≤ u6 + 6) ∧ (u7 + 4 ≤ u9 ∧ u9 ≤ u7 + 6) ∧
      (u8 + 4 ≤ u10 ∧ u10 ≤ u8 + 6) ∧ (u9 + 4 ≤ u11 ∧ u11 ≤ u9 + 6) ∧
      (u10 + 4 ≤ u12 ∧ u12 ≤ u10 + 6) ∧ (u11 + 4 ≤ u13 ∧ u13 ≤ u11 + 6))
    (hw3 : (u0 + 7 ≤ u3 ∧ u3 ≤ u0 + 9) ∧ (u1 + 7 ≤ u4 ∧ u4 ≤ u1 + 9) ∧
      (u2 + 7 ≤ u5 ∧ u5 ≤ u2 + 9) ∧ (u3 + 7 ≤ u6 ∧ u6 ≤ u3 + 9) ∧
      (u4 + 7 ≤ u7 ∧ u7 ≤ u4 + 9) ∧ (u5 + 7 ≤ u8 ∧ u8 ≤ u5 + 9) ∧
      (u6 + 7 ≤ u9 ∧ u9 ≤ u6 + 9) ∧ (u7 + 7 ≤ u10 ∧ u10 ≤ u7 + 9) ∧
      (u8 + 7 ≤ u11 ∧ u11 ≤ u8 + 9) ∧ (u9 + 7 ≤ u12 ∧ u12 ≤ u9 + 9) ∧
      (u10 + 7 ≤ u13 ∧ u13 ≤ u10 + 9))
    (hw6 : (u0 + 15 ≤ u6 ∧ u6 ≤ u0 + 17) ∧ (u1 + 15 ≤ u7 ∧ u7 ≤ u1 + 17) ∧
      (u2 + 15 ≤ u8 ∧ u8 ≤ u2 + 17) ∧ (u3 + 15 ≤ u9 ∧ u9 ≤ u3 + 17) ∧
      (u4 + 15 ≤ u10 ∧ u10 ≤ u4 + 17) ∧ (u5 + 15 ≤ u11 ∧ u11 ≤ u5 + 17) ∧
      (u6 + 15 ≤ u12 ∧ u12 ≤ u6 + 17) ∧ (u7 + 15 ≤ u13 ∧ u13 ≤ u7 + 17))
    (hpat :
      (s0 = -16 ∧ s1 = -14 ∧ s2 = -12 ∧ s3 = -10 ∧ s4 = -6 ∧ s5 = -2 ∧
        s8 = 3 ∧ s9 = 5 ∧ s10 = 7 ∧ s11 = 11 ∧ s12 = 15 ∧ s13 = 17) ∨
      (s0 = -16 ∧ s1 = -14 ∧ s2 = -10 ∧ s3 = -6 ∧ s4 = -4 ∧ s5 = -2 ∧
        s8 = 3 ∧ s9 = 7 ∧ s10 = 11 ∧ s11 = 13 ∧ s12 = 15 ∧ s13 = 17) ∨
      (s0 = -18 ∧ s1 = -14 ∧ s2 = -10 ∧ s3 = -8 ∧ s4 = -6 ∧ s5 = -4 ∧
        s8 = 3 ∧ s9 = 7 ∧ s10 = 9 ∧ s11 = 11 ∧ s12 = 13 ∧ s13 = 17) ∨
      (s0 = -16 ∧ s1 = -14 ∧ s2 = -10 ∧ s3 = -8 ∧ s4 = -6 ∧ s5 = -4 ∧
        s8 = 3 ∧ s9 = 7 ∧ s10 = 9 ∧ s11 = 11 ∧ s12 = 13 ∧ s13 = 17) ∨
      (s0 = -16 ∧ s1 = -12 ∧ s2 = -10 ∧ s3 = -8 ∧ s4 = -6 ∧ s5 = -2 ∧
        s8 = 5 ∧ s9 = 7 ∧ s10 = 9 ∧ s11 = 11 ∧ s12 = 15 ∧ s13 = 17) ∨
      (s0 = -16 ∧ s1 = -12 ∧ s2 = -10 ∧ s3 = -8 ∧ s4 = -6 ∧ s5 = -2 ∧
        s8 = 5 ∧ s9 = 7 ∧ s10 = 9 ∧ s11 = 11 ∧ s12 = 15 ∧ s13 = 19)) :
    ((u0 : ℤ) - (u6 : ℤ) - s0 = 1) ∨ ((u1 : ℤ) - (u6 : ℤ) - s1 = 1) ∨
    ((u2 : ℤ) - (u6 : ℤ) - s2 = 1) ∨ ((u3 : ℤ) - (u6 : ℤ) - s3 = 1) ∨
    ((u4 : ℤ) - (u6 : ℤ) - s4 = 1) ∨ ((u5 : ℤ) - (u6 : ℤ) - s5 = 1) ∨
    ((u8 : ℤ) - (u6 : ℤ) - s8 = 1) ∨ ((u9 : ℤ) - (u6 : ℤ) - s9 = 1) ∨
    ((u10 : ℤ) - (u6 : ℤ) - s10 = 1) ∨ ((u11 : ℤ) - (u6 : ℤ) - s11 = 1) ∨
    ((u12 : ℤ) - (u6 : ℤ) - s12 = 1) ∨ ((u13 : ℤ) - (u6 : ℤ) - s13 = 1) := by
  rcases hpat with hp | hp | hp | hp | hp | hp <;> omega

private lemma ivt_finish {k : ℕ} {m : ℤ}
    (hprev : a356081Diff (k - 1) = m - 1)
    {s0 s1 s2 s3 s4 s5 s8 s9 s10 s11 s12 s13 : ℤ}
    (hoff : (a356052 (k - 7) : ℤ) = (a356052 (k - 1) : ℤ) + s0 ∧
      (a356052 (k - 6) : ℤ) = (a356052 (k - 1) : ℤ) + s1 ∧
      (a356052 (k - 5) : ℤ) = (a356052 (k - 1) : ℤ) + s2 ∧
      (a356052 (k - 4) : ℤ) = (a356052 (k - 1) : ℤ) + s3 ∧
      (a356052 (k - 3) : ℤ) = (a356052 (k - 1) : ℤ) + s4 ∧
      (a356052 (k - 2) : ℤ) = (a356052 (k - 1) : ℤ) + s5 ∧
      (a356052 (k + 1) : ℤ) = (a356052 (k - 1) : ℤ) + s8 ∧
      (a356052 (k + 2) : ℤ) = (a356052 (k - 1) : ℤ) + s9 ∧
      (a356052 (k + 3) : ℤ) = (a356052 (k - 1) : ℤ) + s10 ∧
      (a356052 (k + 4) : ℤ) = (a356052 (k - 1) : ℤ) + s11 ∧
      (a356052 (k + 5) : ℤ) = (a356052 (k - 1) : ℤ) + s12 ∧
      (a356052 (k + 6) : ℤ) = (a356052 (k - 1) : ℤ) + s13)
    (hcore :
      ((a356056 (k - 7) : ℤ) - (a356056 (k - 1) : ℤ) - s0 = 1) ∨
      ((a356056 (k - 6) : ℤ) - (a356056 (k - 1) : ℤ) - s1 = 1) ∨
      ((a356056 (k - 5) : ℤ) - (a356056 (k - 1) : ℤ) - s2 = 1) ∨
      ((a356056 (k - 4) : ℤ) - (a356056 (k - 1) : ℤ) - s3 = 1) ∨
      ((a356056 (k - 3) : ℤ) - (a356056 (k - 1) : ℤ) - s4 = 1) ∨
      ((a356056 (k - 2) : ℤ) - (a356056 (k - 1) : ℤ) - s5 = 1) ∨
      ((a356056 (k + 1) : ℤ) - (a356056 (k - 1) : ℤ) - s8 = 1) ∨
      ((a356056 (k + 2) : ℤ) - (a356056 (k - 1) : ℤ) - s9 = 1) ∨
      ((a356056 (k + 3) : ℤ) - (a356056 (k - 1) : ℤ) - s10 = 1) ∨
      ((a356056 (k + 4) : ℤ) - (a356056 (k - 1) : ℤ) - s11 = 1) ∨
      ((a356056 (k + 5) : ℤ) - (a356056 (k - 1) : ℤ) - s12 = 1) ∨
      ((a356056 (k + 6) : ℤ) - (a356056 (k - 1) : ℤ) - s13 = 1)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 7 ∧ (a356081Diff (k - j) = m ∨ a356081Diff (k + j) = m) := by
  have eq_m : ∀ {j : ℕ} {s : ℤ}, (a356052 j : ℤ) = (a356052 (k - 1) : ℤ) + s →
      (a356056 j : ℤ) - (a356056 (k - 1) : ℤ) - s = 1 → a356081Diff j = m := by
    intro j s he hh
    rw [a356081Diff] at hprev ⊢
    rw [he]
    linarith only [hprev, hh]
  have wl : ∀ {j : ℕ} {s : ℤ}, (Nat.ble 1 j && Nat.ble j 7) = true →
      (a356052 (k - j) : ℤ) = (a356052 (k - 1) : ℤ) + s →
      (a356056 (k - j) : ℤ) - (a356056 (k - 1) : ℤ) - s = 1 →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ 7 ∧ (a356081Diff (k - i) = m ∨ a356081Diff (k + i) = m) := by
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact fun ⟨h1, h2⟩ he hh => ⟨_, h1, h2, Or.inl (eq_m he hh)⟩
  have wr : ∀ {j : ℕ} {s : ℤ}, (Nat.ble 1 j && Nat.ble j 7) = true →
      (a356052 (k + j) : ℤ) = (a356052 (k - 1) : ℤ) + s →
      (a356056 (k + j) : ℤ) - (a356056 (k - 1) : ℤ) - s = 1 →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ 7 ∧ (a356081Diff (k - i) = m ∨ a356081Diff (k + i) = m) := by
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact fun ⟨h1, h2⟩ he hh => ⟨_, h1, h2, Or.inr (eq_m he hh)⟩
  rcases hoff with ⟨e0, e1, e2, e3, e4, e5, e8, e9, e10, e11, e12, e13⟩
  rcases hcore with h | h | h | h | h | h | h | h | h | h | h | h
  · exact wl rfl e0 h
  · exact wl rfl e1 h
  · exact wl rfl e2 h
  · exact wl rfl e3 h
  · exact wl rfl e4 h
  · exact wl rfl e5 h
  · exact wr rfl e8 h
  · exact wr rfl e9 h
  · exact wr rfl e10 h
  · exact wr rfl e11 h
  · exact wr rfl e12 h
  · exact wr rfl e13 h

private lemma ivt_apply_wins (k : ℕ) (hk : 8 ≤ k) (hg56 : a356056 k = a356056 (k - 1) + 3)
    (s0 s1 s2 s3 s4 s5 s8 s9 s10 s11 s12 s13 : ℤ)
    (hcases :
      (s0 = -16 ∧ s1 = -14 ∧ s2 = -12 ∧ s3 = -10 ∧ s4 = -6 ∧ s5 = -2 ∧
        s8 = 3 ∧ s9 = 5 ∧ s10 = 7 ∧ s11 = 11 ∧ s12 = 15 ∧ s13 = 17) ∨
      (s0 = -16 ∧ s1 = -14 ∧ s2 = -10 ∧ s3 = -6 ∧ s4 = -4 ∧ s5 = -2 ∧
        s8 = 3 ∧ s9 = 7 ∧ s10 = 11 ∧ s11 = 13 ∧ s12 = 15 ∧ s13 = 17) ∨
      (s0 = -18 ∧ s1 = -14 ∧ s2 = -10 ∧ s3 = -8 ∧ s4 = -6 ∧ s5 = -4 ∧
        s8 = 3 ∧ s9 = 7 ∧ s10 = 9 ∧ s11 = 11 ∧ s12 = 13 ∧ s13 = 17) ∨
      (s0 = -16 ∧ s1 = -14 ∧ s2 = -10 ∧ s3 = -8 ∧ s4 = -6 ∧ s5 = -4 ∧
        s8 = 3 ∧ s9 = 7 ∧ s10 = 9 ∧ s11 = 11 ∧ s12 = 13 ∧ s13 = 17) ∨
      (s0 = -16 ∧ s1 = -12 ∧ s2 = -10 ∧ s3 = -8 ∧ s4 = -6 ∧ s5 = -2 ∧
        s8 = 5 ∧ s9 = 7 ∧ s10 = 9 ∧ s11 = 11 ∧ s12 = 15 ∧ s13 = 17) ∨
      (s0 = -16 ∧ s1 = -12 ∧ s2 = -10 ∧ s3 = -8 ∧ s4 = -6 ∧ s5 = -2 ∧
        s8 = 5 ∧ s9 = 7 ∧ s10 = 9 ∧ s11 = 11 ∧ s12 = 15 ∧ s13 = 19)) :
    ((a356056 (k - 7) : ℤ) - (a356056 (k - 1) : ℤ) - s0 = 1) ∨
    ((a356056 (k - 6) : ℤ) - (a356056 (k - 1) : ℤ) - s1 = 1) ∨
    ((a356056 (k - 5) : ℤ) - (a356056 (k - 1) : ℤ) - s2 = 1) ∨
    ((a356056 (k - 4) : ℤ) - (a356056 (k - 1) : ℤ) - s3 = 1) ∨
    ((a356056 (k - 3) : ℤ) - (a356056 (k - 1) : ℤ) - s4 = 1) ∨
    ((a356056 (k - 2) : ℤ) - (a356056 (k - 1) : ℤ) - s5 = 1) ∨
    ((a356056 (k + 1) : ℤ) - (a356056 (k - 1) : ℤ) - s8 = 1) ∨
    ((a356056 (k + 2) : ℤ) - (a356056 (k - 1) : ℤ) - s9 = 1) ∨
    ((a356056 (k + 3) : ℤ) - (a356056 (k - 1) : ℤ) - s10 = 1) ∨
    ((a356056 (k + 4) : ℤ) - (a356056 (k - 1) : ℤ) - s11 = 1) ∨
    ((a356056 (k + 5) : ℤ) - (a356056 (k - 1) : ℤ) - s12 = 1) ∨
    ((a356056 (k + 6) : ℤ) - (a356056 (k - 1) : ℤ) - s13 = 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 7 := ⟨k - 7, by omega⟩
  rw [show n + 7 - 1 = n + 6 by omega] at hg56 ⊢
  rw [Nat.add_sub_cancel, show n + 7 - 6 = n + 1 by omega,
    show n + 7 - 5 = n + 2 by omega, show n + 7 - 4 = n + 3 by omega,
    show n + 7 - 3 = n + 4 by omega, show n + 7 - 2 = n + 5 by omega]
  exact ivt_omega_core
    (a356056 n) (a356056 (n + 1)) (a356056 (n + 2)) (a356056 (n + 3))
    (a356056 (n + 4)) (a356056 (n + 5)) (a356056 (n + 6)) (a356056 (n + 7))
    (a356056 (n + 8)) (a356056 (n + 9)) (a356056 (n + 10)) (a356056 (n + 11))
    (a356056 (n + 12)) (a356056 (n + 13))
    s0 s1 s2 s3 s4 s5 s8 s9 s10 s11 s12 s13 hg56
    ⟨a356056_win1 n, a356056_win1 (n + 1), a356056_win1 (n + 2), a356056_win1 (n + 3),
     a356056_win1 (n + 4), a356056_win1 (n + 5), a356056_win1 (n + 7), a356056_win1 (n + 8),
     a356056_win1 (n + 9), a356056_win1 (n + 10), a356056_win1 (n + 11), a356056_win1 (n + 12)⟩
    ⟨a356056_win2 n, a356056_win2 (n + 1), a356056_win2 (n + 2), a356056_win2 (n + 3),
     a356056_win2 (n + 4), a356056_win2 (n + 5), a356056_win2 (n + 6), a356056_win2 (n + 7),
     a356056_win2 (n + 8), a356056_win2 (n + 9), a356056_win2 (n + 10), a356056_win2 (n + 11)⟩
    ⟨a356056_win3 n, a356056_win3 (n + 1), a356056_win3 (n + 2), a356056_win3 (n + 3),
     a356056_win3 (n + 4), a356056_win3 (n + 5), a356056_win3 (n + 6), a356056_win3 (n + 7),
     a356056_win3 (n + 8), a356056_win3 (n + 9), a356056_win3 (n + 10)⟩
    ⟨a356056_win6 n, a356056_win6 (n + 1), a356056_win6 (n + 2), a356056_win6 (n + 3),
     a356056_win6 (n + 4), a356056_win6 (n + 5), a356056_win6 (n + 6), a356056_win6 (n + 7)⟩
    hcases

/-- Universal radius-7 discrete intermediate value theorem for `Delta(k) = A356056(k) - A356052(k)`:
whenever `k >= 8` satisfies `Delta(k - 1) = m - 1` and `Delta(k) = m + 1`, some index within
distance `7` of `k` attains the skipped integer `m`. -/
theorem discrete_ivt_radius_seven (k : ℕ) (m : ℤ) (hk : 8 ≤ k)
    (hprev : a356081Diff (k - 1) = m - 1) (hcur : a356081Diff k = m + 1) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 7 ∧ (a356081Diff (k - j) = m ∨ a356081Diff (k + j) = m) := by
  have hg52_bd := a356052_gap_bounds (k - 1) (by omega)
  have hg56_bd := a356056_win1 (k - 1)
  rw [show k - 1 + 1 = k by omega] at hg52_bd hg56_bd
  have hdiff2 : a356081Diff k - a356081Diff (k - 1) = 2 := by omega
  have hg52 : a356052 k = a356052 (k - 1) + 1 := by
    simp only [a356081Diff] at hdiff2; omega
  have hg56 : a356056 k = a356056 (k - 1) + 3 := by
    simp only [a356081Diff] at hdiff2; omega
  set x := a356052 (k - 1)
  have hx19 : 19 ≤ x := le_trans a356052_seven_ge_19 (a356052_mono_on (by omega) (by omega))
  have hmem0 : InA356052 x := (a356052_mem (by omega)).2
  have hmem1 : InA356052 (x + 1) := by rw [← hg52]; exact (a356052_mem (by omega)).2
  have hsub_z : ∀ {a d : ℕ}, Nat.ble d 18 = true → a = x - d → (a : ℤ) = (x : ℤ) + -(d : ℤ) := by
    intro a d hd ha; simp only [Nat.ble_eq] at hd; omega
  have hadd_z : ∀ {a d : ℕ}, a = x + d → (a : ℤ) = (x : ℤ) + (d : ℤ) := fun ha => by omega
  have hpack : ∀ {d0 d1 d2 d3 d4 d5 p8 p9 p10 p11 p12 p13 : ℕ},
      (Nat.ble d0 18 && Nat.ble d1 18 && Nat.ble d2 18 &&
        Nat.ble d3 18 && Nat.ble d4 18 && Nat.ble d5 18) = true →
      (a356052 (k - 7) = x - d0 ∧ a356052 (k - 6) = x - d1 ∧ a356052 (k - 5) = x - d2 ∧
       a356052 (k - 4) = x - d3 ∧ a356052 (k - 3) = x - d4 ∧ a356052 (k - 2) = x - d5 ∧
       a356052 k = x + 1 ∧ a356052 (k + 1) = x + p8 ∧ a356052 (k + 2) = x + p9 ∧
       a356052 (k + 3) = x + p10 ∧ a356052 (k + 4) = x + p11 ∧ a356052 (k + 5) = x + p12 ∧
       a356052 (k + 6) = x + p13) →
      (a356052 (k - 7) : ℤ) = (x : ℤ) + -(d0 : ℤ) ∧
      (a356052 (k - 6) : ℤ) = (x : ℤ) + -(d1 : ℤ) ∧
      (a356052 (k - 5) : ℤ) = (x : ℤ) + -(d2 : ℤ) ∧
      (a356052 (k - 4) : ℤ) = (x : ℤ) + -(d3 : ℤ) ∧
      (a356052 (k - 3) : ℤ) = (x : ℤ) + -(d4 : ℤ) ∧
      (a356052 (k - 2) : ℤ) = (x : ℤ) + -(d5 : ℤ) ∧
      (a356052 (k + 1) : ℤ) = (x : ℤ) + (p8 : ℤ) ∧
      (a356052 (k + 2) : ℤ) = (x : ℤ) + (p9 : ℤ) ∧
      (a356052 (k + 3) : ℤ) = (x : ℤ) + (p10 : ℤ) ∧
      (a356052 (k + 4) : ℤ) = (x : ℤ) + (p11 : ℤ) ∧
      (a356052 (k + 5) : ℤ) = (x : ℤ) + (p12 : ℤ) ∧
      (a356052 (k + 6) : ℤ) = (x : ℤ) + (p13 : ℤ) := by
    simp only [Bool.and_eq_true]
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩
      ⟨e0, e1, e2, e3, e4, e5, _, e8, e9, e10, e11, e12, e13⟩
    exact ⟨hsub_z b0 e0, hsub_z b1 e1, hsub_z b2 e2, hsub_z b3 e3, hsub_z b4 e4, hsub_z b5 e5,
      hadd_z e8, hadd_z e9, hadd_z e10, hadd_z e11, hadd_z e12, hadd_z e13⟩
  have rt : ∀ {s0 s1 s2 s3 s4 s5 s8 s9 s10 s11 s12 s13 : ℤ},
      s0 = s0 ∧ s1 = s1 ∧ s2 = s2 ∧ s3 = s3 ∧ s4 = s4 ∧ s5 = s5 ∧
      s8 = s8 ∧ s9 = s9 ∧ s10 = s10 ∧ s11 = s11 ∧ s12 = s12 ∧ s13 = s13 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases gap1_fract_six_cells (by omega) hmem0 hmem1 with hc | hc | hc | hc | hc | hc
  · exact ivt_finish hprev (hpack rfl (cell0_offsets hk hx19 rfl hc.1 hc.2))
      (ivt_apply_wins k hk hg56 (-16) (-14) (-12) (-10) (-6) (-2) 3 5 7 11 15 17 (Or.inl rt))
  · exact ivt_finish hprev (hpack rfl (cell1_offsets hk hx19 rfl hc.1 hc.2))
      (ivt_apply_wins k hk hg56 (-16) (-14) (-10) (-6) (-4) (-2) 3 7 11 13 15 17
        (Or.inr (Or.inl rt)))
  · exact ivt_finish hprev (hpack rfl (cell2_offsets hk hx19 rfl hc.1 hc.2))
      (ivt_apply_wins k hk hg56 (-18) (-14) (-10) (-8) (-6) (-4) 3 7 9 11 13 17
        (Or.inr (Or.inr (Or.inl rt))))
  · exact ivt_finish hprev (hpack rfl (cell3_offsets hk hx19 rfl hc.1 hc.2))
      (ivt_apply_wins k hk hg56 (-16) (-14) (-10) (-8) (-6) (-4) 3 7 9 11 13 17
        (Or.inr (Or.inr (Or.inr (Or.inl rt)))))
  · exact ivt_finish hprev (hpack rfl (cell4_offsets hk hx19 rfl hc.1 hc.2))
      (ivt_apply_wins k hk hg56 (-16) (-12) (-10) (-8) (-6) (-2) 5 7 9 11 15 17
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rt))))))
  · exact ivt_finish hprev (hpack rfl (cell5_offsets hk hx19 rfl hc.1 hc.2))
      (ivt_apply_wins k hk hg56 (-16) (-12) (-10) (-8) (-6) (-2) 5 7 9 11 15 19
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rt))))))

/-! ### Pure integer quadratic certificates for finite-index verification -/

private lemma sq_le_imp_le {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt
  have h1 : b < a := not_le.mp hlt
  have h2 : (a - b) * (a + b) > 0 := mul_pos (by linarith) (by linarith)
  linarith

private lemma sq_lt_imp_lt {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  by_contra hle
  have h1 : b ≤ a := not_lt.mp hle
  have h2 : 0 ≤ (a - b) * (a + b) := mul_nonneg (by linarith) (by linarith)
  linarith

private lemma inA356052_of_cert (x nr ns : ℕ)
    (h : 1 ≤ nr ∧ x ^ 2 ≤ 2 * nr ^ 2 ∧ 2 * nr ^ 2 < (x + 1) ^ 2 ∧
      1 ≤ ns ∧ ns ≤ 2 * x ∧ (2 * x - ns) ^ 2 ≤ 8 * ns ^ 2 ∧
      8 * ns ^ 2 < (2 * x + 2 - ns) ^ 2) :
    InA356052 x := by
  obtain ⟨hnr1, hr1, hr2, hns1, hnsx, hs1, hs2⟩ := h
  have hsq : Real.sqrt 2 ^ 2 = 2 := sq2_eq
  have hnn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hxnn : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hnrnn : (0 : ℝ) ≤ (nr : ℝ) := Nat.cast_nonneg nr
  have hnsnn : (0 : ℝ) ≤ (ns : ℝ) := Nat.cast_nonneg ns
  constructor
  · refine ⟨nr, hnr1, (Nat.floor_eq_iff (by simp only [slopeR]; positivity)).mpr ⟨?_, ?_⟩⟩
    · have h1 : (x : ℝ) ^ 2 ≤ ((nr : ℝ) * Real.sqrt 2) ^ 2 := by
        have hc : (x : ℝ) ^ 2 ≤ 2 * (nr : ℝ) ^ 2 := by exact_mod_cast hr1
        nlinarith
      exact sq_le_imp_le hxnn (by positivity) h1
    · have h2 : ((nr : ℝ) * Real.sqrt 2) ^ 2 < ((x : ℝ) + 1) ^ 2 := by
        have hc : 2 * (nr : ℝ) ^ 2 < ((x : ℝ) + 1) ^ 2 := by exact_mod_cast hr2
        nlinarith
      exact sq_lt_imp_lt (by positivity) (by positivity) h2
  · refine ⟨ns, hns1, (Nat.floor_eq_iff (by simp only [slopeS]; positivity)).mpr ⟨?_, ?_⟩⟩
    · have hnsx_r : (ns : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hnsx
      have h1 : (2 * (x : ℝ) - (ns : ℝ)) ^ 2 ≤ (2 * (ns : ℝ) * Real.sqrt 2) ^ 2 := by
        have hc : (((2 * x - ns : ℕ) : ℝ)) ^ 2 ≤ 8 * (ns : ℝ) ^ 2 := by exact_mod_cast hs1
        rw [Nat.cast_sub hnsx, Nat.cast_mul, Nat.cast_ofNat] at hc
        nlinarith
      have hle := sq_le_imp_le (by linarith) (by positivity) h1
      dsimp only [slopeS]
      linarith
    · have hle2 : ns ≤ 2 * x + 2 := by omega
      have hnsx_r : (ns : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hnsx
      have h2 : (2 * (ns : ℝ) * Real.sqrt 2) ^ 2 < (2 * (x : ℝ) + 2 - (ns : ℝ)) ^ 2 := by
        have hc : 8 * (ns : ℝ) ^ 2 < (((2 * x + 2 - ns : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hs2
        rw [Nat.cast_sub hle2] at hc
        push_cast at hc
        nlinarith
      have hlt := sq_lt_imp_lt (by positivity) (by linarith) h2
      dsimp only [slopeS]
      linarith

private lemma not_inA356052_of_no_r (x nr : ℕ)
    (h : 2 * nr ^ 2 < x ^ 2 ∧ (x + 1) ^ 2 ≤ 2 * (nr + 1) ^ 2) :
    ¬ InA356052 x := by
  rintro ⟨⟨n, _, hfl⟩, _⟩
  have hsq : Real.sqrt 2 ^ 2 = 2 := sq2_eq
  have hnn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : (x : ℝ) ≤ (n : ℝ) * Real.sqrt 2 := by
    simpa [slopeR] using
      (Nat.le_floor_iff (by simp only [slopeR]; positivity)).mp (le_of_eq hfl.symm)
  have h2 : (n : ℝ) * Real.sqrt 2 < (x : ℝ) + 1 := by
    rw [← hfl]; simpa [slopeR] using Nat.lt_floor_add_one ((n : ℝ) * slopeR)
  have hx2 : x ^ 2 ≤ 2 * n ^ 2 := by
    have : (x : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    exact_mod_cast this
  have hx2' : 2 * n ^ 2 < (x + 1) ^ 2 := by
    have : 2 * (n : ℝ) ^ 2 < ((x : ℝ) + 1) ^ 2 := by nlinarith
    exact_mod_cast this
  have hgt : nr < n := by nlinarith [h.1]
  have hlt : n < nr + 1 := by nlinarith [h.2]
  omega

private lemma not_inA356052_of_no_s (x ns : ℕ)
    (h : ns + 1 ≤ 2 * x + 2 ∧ ns ≤ 2 * x ∧ 8 * ns ^ 2 < (2 * x - ns) ^ 2 ∧
      (2 * x + 2 - (ns + 1)) ^ 2 ≤ 8 * (ns + 1) ^ 2) :
    ¬ InA356052 x := by
  obtain ⟨hle1, hle0, hs1, hs2⟩ := h
  rintro ⟨_, ⟨n, _, hfl⟩⟩
  have hsq : Real.sqrt 2 ^ 2 = 2 := sq2_eq
  have hnn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : (x : ℝ) ≤ (n : ℝ) * (1 / 2 + Real.sqrt 2) := by
    simpa [slopeS] using
      (Nat.le_floor_iff (by simp only [slopeS]; positivity)).mp (le_of_eq hfl.symm)
  have h2 : (n : ℝ) * (1 / 2 + Real.sqrt 2) < (x : ℝ) + 1 := by
    rw [← hfl]; simpa [slopeS] using Nat.lt_floor_add_one ((n : ℝ) * slopeS)
  have hgt : ns < n := by
    by_contra hle
    have hnr : (n : ℝ) ≤ (ns : ℝ) := by exact_mod_cast (show n ≤ ns by omega)
    have hns_nn : (0 : ℝ) ≤ (ns : ℝ) := Nat.cast_nonneg ns
    have hle0_r : (ns : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hle0
    have hc : (2 * (ns : ℝ) * Real.sqrt 2) ^ 2 < (2 * (x : ℝ) - (ns : ℝ)) ^ 2 := by
      have h' : 8 * (ns : ℝ) ^ 2 < (((2 * x - ns : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hs1
      rw [Nat.cast_sub hle0, Nat.cast_mul, Nat.cast_ofNat] at h'
      nlinarith
    have hlt' := sq_lt_imp_lt (by positivity) (by linarith) hc
    have hmul : (n : ℝ) * (1 / 2 + Real.sqrt 2) ≤ (ns : ℝ) * (1 / 2 + Real.sqrt 2) :=
      mul_le_mul_of_nonneg_right hnr (by positivity)
    linarith
  have hlt : n < ns + 1 := by
    by_contra hge
    have hnr : (ns : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ns + 1 ≤ n by omega)
    have hns_nn : (0 : ℝ) ≤ (ns : ℝ) := Nat.cast_nonneg ns
    have hle1_r : (ns : ℝ) + 1 ≤ 2 * (x : ℝ) + 2 := by exact_mod_cast hle1
    have hc : (2 * (x : ℝ) + 2 - ((ns : ℝ) + 1)) ^ 2 ≤
        (2 * ((ns : ℝ) + 1) * Real.sqrt 2) ^ 2 := by
      have h' : (((2 * x + 2 - (ns + 1) : ℕ) : ℝ)) ^ 2 ≤ 8 * (((ns + 1 : ℕ) : ℝ)) ^ 2 := by
        exact_mod_cast hs2
      rw [Nat.cast_sub hle1] at h'
      push_cast at h'
      nlinarith
    have hle' := sq_le_imp_le (by linarith) (by positivity) hc
    have hmul : ((ns : ℝ) + 1) * (1 / 2 + Real.sqrt 2) ≤ (n : ℝ) * (1 / 2 + Real.sqrt 2) :=
      mul_le_mul_of_nonneg_right hnr (by positivity)
    linarith
  omega

private lemma a356056_of_cert (k vk uk : ℕ)
    (h : k ≤ 2 * vk ∧ (2 * vk - k) ^ 2 ≤ 8 * k ^ 2 ∧ 8 * k ^ 2 < (2 * vk + 2 - k) ^ 2 ∧
      uk ^ 2 ≤ 2 * vk ^ 2 ∧ 2 * vk ^ 2 < (uk + 1) ^ 2) :
    a356056 k = uk := by
  obtain ⟨hkv, hv1, hv2, hu1, hu2⟩ := h
  have hsq : Real.sqrt 2 ^ 2 = 2 := sq2_eq
  have hnn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hknn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hvnn : (0 : ℝ) ≤ (vk : ℝ) := Nat.cast_nonneg vk
  have hunn : (0 : ℝ) ≤ (uk : ℝ) := Nat.cast_nonneg uk
  have hvk : ⌊(k : ℝ) * slopeS⌋₊ = vk := by
    refine (Nat.floor_eq_iff (by simp only [slopeS]; positivity)).mpr ⟨?_, ?_⟩
    · have hkv_r : (k : ℝ) ≤ 2 * (vk : ℝ) := by exact_mod_cast hkv
      have h1 : (2 * (vk : ℝ) - (k : ℝ)) ^ 2 ≤ (2 * (k : ℝ) * Real.sqrt 2) ^ 2 := by
        have hc : (((2 * vk - k : ℕ) : ℝ)) ^ 2 ≤ 8 * (k : ℝ) ^ 2 := by exact_mod_cast hv1
        rw [Nat.cast_sub hkv, Nat.cast_mul, Nat.cast_ofNat] at hc
        nlinarith
      have hle := sq_le_imp_le (by linarith) (by positivity) h1
      dsimp only [slopeS]; linarith
    · have hle2 : k ≤ 2 * vk + 2 := by omega
      have hkv_r : (k : ℝ) ≤ 2 * (vk : ℝ) := by exact_mod_cast hkv
      have h2 : (2 * (k : ℝ) * Real.sqrt 2) ^ 2 < (2 * (vk : ℝ) + 2 - (k : ℝ)) ^ 2 := by
        have hc : 8 * (k : ℝ) ^ 2 < (((2 * vk + 2 - k : ℕ) : ℝ)) ^ 2 := by exact_mod_cast hv2
        rw [Nat.cast_sub hle2] at hc; push_cast at hc; nlinarith
      have hlt := sq_lt_imp_lt (by positivity) (by linarith) h2
      dsimp only [slopeS]; linarith
  simp only [a356056, hvk]
  refine (Nat.floor_eq_iff (by simp only [slopeR]; positivity)).mpr ⟨?_, ?_⟩
  · have h1 : (uk : ℝ) ^ 2 ≤ ((vk : ℝ) * Real.sqrt 2) ^ 2 := by
      have hc : (uk : ℝ) ^ 2 ≤ 2 * (vk : ℝ) ^ 2 := by exact_mod_cast hu1
      nlinarith
    exact sq_le_imp_le hunn (by positivity) h1
  · have h2 : ((vk : ℝ) * Real.sqrt 2) ^ 2 < ((uk : ℝ) + 1) ^ 2 := by
      have hc : 2 * (vk : ℝ) ^ 2 < ((uk : ℝ) + 1) ^ 2 := by exact_mod_cast hu2
      nlinarith
    exact sq_lt_imp_lt (by positivity) (by positivity) h2

private lemma count_step_hit {X c : ℕ} (hc : countUpTo InA356052 X = c)
    (hhit : InA356052 (X + 1)) :
    countUpTo InA356052 (X + 1) = c + 1 ∧ a356052 (c + 1) = X + 1 := by
  have hsp := countUpTo_split InA356052 X 1
  have hset : {x : ℕ | X + 1 ≤ x ∧ x ≤ X + 1 ∧ InA356052 x} = {X + 1} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2, _⟩ => by omega, fun h => by subst h; exact ⟨le_rfl, le_rfl, hhit⟩⟩
  rw [hc, hset, Set.ncard_singleton] at hsp
  refine ⟨hsp, le_antisymm ?_ ?_⟩
  · exact (a356052_le_iff_count (by omega)).mpr (by omega)
  · by_contra hlt
    have hle : a356052 (c + 1) ≤ X := by omega
    have := (a356052_le_iff_count (by omega)).mp hle
    omega

private lemma count_step_miss {X c : ℕ} (hc : countUpTo InA356052 X = c)
    (hmiss : ¬ InA356052 (X + 1)) :
    countUpTo InA356052 (X + 1) = c := by
  have hsp := countUpTo_split InA356052 X 1
  have hset : {x : ℕ | X + 1 ≤ x ∧ x ≤ X + 1 ∧ InA356052 x} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, h3⟩
    have : x = X + 1 := by omega
    subst this; exact hmiss h3
  rw [hc, hset, Set.ncard_empty] at hsp
  exact hsp

private lemma count_lb_step {X Y c : ℕ} (hXY : X < Y) (hc : c ≤ countUpTo InA356052 X)
    (hhit : InA356052 Y) :
    c + 1 ≤ countUpTo InA356052 Y := by
  have hsp := countUpTo_split InA356052 X (Y - X)
  rw [show X + (Y - X) = Y by omega] at hsp
  have hne : {x : ℕ | X + 1 ≤ x ∧ x ≤ Y ∧ InA356052 x}.Nonempty := ⟨Y, by omega, le_rfl, hhit⟩
  have hfin : {x : ℕ | X + 1 ≤ x ∧ x ≤ Y ∧ InA356052 x}.Finite :=
    (Set.finite_Icc _ _).subset (fun x hx => ⟨hx.1, hx.2.1⟩)
  have hpos := Set.ncard_pos hfin |>.mpr hne
  omega

private lemma count_zero_52 : countUpTo InA356052 0 = 0 := by
  have hemp : {x : ℕ | 1 ≤ x ∧ x ≤ 0 ∧ InA356052 x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, _⟩
    omega
  rw [countUpTo, hemp, Set.ncard_empty]

private def hitCertB (x nr ns : ℕ) : Bool :=
  Nat.ble 1 nr && Nat.ble (x * x) (2 * (nr * nr)) &&
    Nat.ble (2 * (nr * nr) + 1) ((x + 1) * (x + 1)) &&
    Nat.ble 1 ns && Nat.ble ns (2 * x) &&
    Nat.ble ((2 * x - ns) * (2 * x - ns)) (8 * (ns * ns)) &&
    Nat.ble (8 * (ns * ns) + 1) ((2 * x + 2 - ns) * (2 * x + 2 - ns))

private def noRCertB (x nr : ℕ) : Bool :=
  Nat.ble (2 * (nr * nr) + 1) (x * x) &&
    Nat.ble ((x + 1) * (x + 1)) (2 * ((nr + 1) * (nr + 1)))

private def noSCertB (x ns : ℕ) : Bool :=
  Nat.ble (ns + 1) (2 * x + 2) && Nat.ble ns (2 * x) &&
    Nat.ble (8 * (ns * ns) + 1) ((2 * x - ns) * (2 * x - ns)) &&
    Nat.ble ((2 * x + 2 - (ns + 1)) * (2 * x + 2 - (ns + 1))) (8 * ((ns + 1) * (ns + 1)))

private def compCertB (k vk uk : ℕ) : Bool :=
  Nat.ble k (2 * vk) && Nat.ble ((2 * vk - k) * (2 * vk - k)) (8 * (k * k)) &&
    Nat.ble (8 * (k * k) + 1) ((2 * vk + 2 - k) * (2 * vk + 2 - k)) &&
    Nat.ble (uk * uk) (2 * (vk * vk)) &&
    Nat.ble (2 * (vk * vk) + 1) ((uk + 1) * (uk + 1))

private lemma a356056_certB (k vk uk : ℕ) (h : compCertB k vk uk = true) :
    a356056 k = uk := by
  simp only [compCertB, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact a356056_of_cert k vk uk
    ⟨h1, by rw [sq, sq]; exact h2, by rw [sq, sq]; omega,
     by rw [sq, sq]; exact h4, by rw [sq, sq]; omega⟩

private lemma stepHit {X c : ℕ} (hc : countUpTo InA356052 X = c) (nr ns : ℕ)
    (h : hitCertB (X + 1) nr ns = true) :
    countUpTo InA356052 (X + 1) = c + 1 ∧ a356052 (c + 1) = X + 1 := by
  simp only [hitCertB, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact count_step_hit hc (inA356052_of_cert (X + 1) nr ns
    ⟨h1, by rw [sq, sq]; exact h2, by rw [sq, sq]; omega, h4, h5,
     by rw [sq, sq]; exact h6, by rw [sq, sq]; omega⟩)

private lemma stepNoR {X c : ℕ} (hc : countUpTo InA356052 X = c) (nr : ℕ)
    (h : noRCertB (X + 1) nr = true) :
    countUpTo InA356052 (X + 1) = c := by
  simp only [noRCertB, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨h1, h2⟩
  exact count_step_miss hc (not_inA356052_of_no_r (X + 1) nr
    ⟨by rw [sq, sq]; omega, by rw [sq, sq]; exact h2⟩)

private lemma stepNoS {X c : ℕ} (hc : countUpTo InA356052 X = c) (ns : ℕ)
    (h : noSCertB (X + 1) ns = true) :
    countUpTo InA356052 (X + 1) = c := by
  simp only [noSCertB, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact count_step_miss hc (not_inA356052_of_no_s (X + 1) ns
    ⟨h1, h2, by rw [sq, sq]; omega, by rw [sq, sq]; exact h4⟩)

private lemma stepLb {X c : ℕ} (hc : c ≤ countUpTo InA356052 X) (Y nr ns : ℕ)
    (hXY : Nat.ble (X + 1) Y = true) (h : hitCertB Y nr ns = true) :
    c + 1 ≤ countUpTo InA356052 Y := by
  simp only [Nat.ble_eq] at hXY
  simp only [hitCertB, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact count_lb_step hXY hc (inA356052_of_cert Y nr ns
    ⟨h1, by rw [sq, sq]; exact h2, by rw [sq, sq]; omega, h4, h5,
     by rw [sq, sq]; exact h6, by rw [sq, sq]; omega⟩)

private lemma exact_chunk_0 :
    countUpTo InA356052 30 = 12 ∧
    a356052 1 = 1 ∧
    a356052 2 = 5 ∧
    a356052 3 = 7 ∧
    a356052 4 = 9 ∧
    a356052 5 = 11 ∧
    a356052 6 = 15 ∧
    a356052 7 = 19 ∧
    a356052 8 = 21 ∧
    a356052 9 = 22 ∧
    a356052 10 = 24 ∧
    a356052 11 = 26 ∧
    a356052 12 = 28 := by
  have hstart : countUpTo InA356052 0 = 0 := count_zero_52
  have p1 := stepHit hstart 1 1 rfl; have s1 := p1.1
  have s2 := stepNoS s1 1 rfl
  have s3 := stepNoR s2 2 rfl
  have s4 := stepNoS s3 2 rfl
  have p5 := stepHit s4 4 3 rfl; have s5 := p5.1
  have s6 := stepNoR s5 4 rfl
  have p7 := stepHit s6 5 4 rfl; have s7 := p7.1
  have s8 := stepNoS s7 4 rfl
  have p9 := stepHit s8 7 5 rfl; have s9 := p9.1
  have s10 := stepNoR s9 7 rfl
  have p11 := stepHit s10 8 6 rfl; have s11 := p11.1
  have s12 := stepNoS s11 6 rfl
  have s13 := stepNoR s12 9 rfl
  have s14 := stepNoS s13 7 rfl
  have p15 := stepHit s14 11 8 rfl; have s15 := p15.1
  have s16 := stepNoS s15 8 rfl
  have s17 := stepNoR s16 12 rfl
  have s18 := stepNoS s17 9 rfl
  have p19 := stepHit s18 14 10 rfl; have s19 := p19.1
  have s20 := stepNoR s19 14 rfl
  have p21 := stepHit s20 15 11 rfl; have s21 := p21.1
  have p22 := stepHit s21 16 12 rfl; have s22 := p22.1
  have s23 := stepNoR s22 16 rfl
  have p24 := stepHit s23 17 13 rfl; have s24 := p24.1
  have s25 := stepNoS s24 13 rfl
  have p26 := stepHit s25 19 14 rfl; have s26 := p26.1
  have s27 := stepNoR s26 19 rfl
  have p28 := stepHit s27 20 15 rfl; have s28 := p28.1
  have s29 := stepNoS s28 15 rfl
  have s30 := stepNoR s29 21 rfl
  exact ⟨s30, p1.2, p5.2, p7.2, p9.2, p11.2, p15.2, p19.2, p21.2, p22.2, p24.2, p26.2, p28.2⟩

private lemma exact_chunk_1 :
    countUpTo InA356052 60 = 22 ∧
    a356052 13 = 32 ∧
    a356052 14 = 36 ∧
    a356052 15 = 38 ∧
    a356052 16 = 42 ∧
    a356052 17 = 45 ∧
    a356052 18 = 49 ∧
    a356052 19 = 53 ∧
    a356052 20 = 55 ∧
    a356052 21 = 57 ∧
    a356052 22 = 59 := by
  have hstart : countUpTo InA356052 30 = 12 := exact_chunk_0.1
  have s31 := stepNoS hstart 16 rfl
  have p32 := stepHit s31 23 17 rfl; have s32 := p32.1
  have s33 := stepNoS s32 17 rfl
  have s34 := stepNoR s33 24 rfl
  have s35 := stepNoS s34 18 rfl
  have p36 := stepHit s35 26 19 rfl; have s36 := p36.1
  have s37 := stepNoR s36 26 rfl
  have p38 := stepHit s37 27 20 rfl; have s38 := p38.1
  have s39 := stepNoS s38 20 rfl
  have s40 := stepNoR s39 28 rfl
  have s41 := stepNoS s40 21 rfl
  have p42 := stepHit s41 30 22 rfl; have s42 := p42.1
  have s43 := stepNoS s42 22 rfl
  have s44 := stepNoR s43 31 rfl
  have p45 := stepHit s44 32 24 rfl; have s45 := p45.1
  have s46 := stepNoS s45 24 rfl
  have s47 := stepNoR s46 33 rfl
  have s48 := stepNoS s47 25 rfl
  have p49 := stepHit s48 35 26 rfl; have s49 := p49.1
  have s50 := stepNoS s49 26 rfl
  have s51 := stepNoR s50 36 rfl
  have s52 := stepNoS s51 27 rfl
  have p53 := stepHit s52 38 28 rfl; have s53 := p53.1
  have s54 := stepNoR s53 38 rfl
  have p55 := stepHit s54 39 29 rfl; have s55 := p55.1
  have s56 := stepNoS s55 29 rfl
  have p57 := stepHit s56 41 30 rfl; have s57 := p57.1
  have s58 := stepNoR s57 41 rfl
  have p59 := stepHit s58 42 31 rfl; have s59 := p59.1
  have s60 := stepNoS s59 31 rfl
  exact ⟨s60, p32.2, p36.2, p38.2, p42.2, p45.2, p49.2, p53.2, p55.2, p57.2, p59.2⟩

private lemma exact_chunk_2 :
    countUpTo InA356052 90 = 34 ∧
    a356052 23 = 63 ∧
    a356052 24 = 65 ∧
    a356052 25 = 66 ∧
    a356052 26 = 70 ∧
    a356052 27 = 72 ∧
    a356052 28 = 74 ∧
    a356052 29 = 76 ∧
    a356052 30 = 80 ∧
    a356052 31 = 82 ∧
    a356052 32 = 84 ∧
    a356052 33 = 86 ∧
    a356052 34 = 89 := by
  have hstart : countUpTo InA356052 60 = 22 := exact_chunk_1.1
  have s61 := stepNoR hstart 43 rfl
  have s62 := stepNoS s61 32 rfl
  have p63 := stepHit s62 45 33 rfl; have s63 := p63.1
  have s64 := stepNoR s63 45 rfl
  have p65 := stepHit s64 46 34 rfl; have s65 := p65.1
  have p66 := stepHit s65 47 35 rfl; have s66 := p66.1
  have s67 := stepNoS s66 35 rfl
  have s68 := stepNoR s67 48 rfl
  have s69 := stepNoS s68 36 rfl
  have p70 := stepHit s69 50 37 rfl; have s70 := p70.1
  have s71 := stepNoR s70 50 rfl
  have p72 := stepHit s71 51 38 rfl; have s72 := p72.1
  have s73 := stepNoS s72 38 rfl
  have p74 := stepHit s73 53 39 rfl; have s74 := p74.1
  have s75 := stepNoR s74 53 rfl
  have p76 := stepHit s75 54 40 rfl; have s76 := p76.1
  have s77 := stepNoS s76 40 rfl
  have s78 := stepNoR s77 55 rfl
  have s79 := stepNoS s78 41 rfl
  have p80 := stepHit s79 57 42 rfl; have s80 := p80.1
  have s81 := stepNoR s80 57 rfl
  have p82 := stepHit s81 58 43 rfl; have s82 := p82.1
  have s83 := stepNoS s82 43 rfl
  have p84 := stepHit s83 60 44 rfl; have s84 := p84.1
  have s85 := stepNoR s84 60 rfl
  have p86 := stepHit s85 61 45 rfl; have s86 := p86.1
  have s87 := stepNoS s86 45 rfl
  have s88 := stepNoR s87 62 rfl
  have p89 := stepHit s88 63 47 rfl; have s89 := p89.1
  have s90 := stepNoS s89 47 rfl
  exact ⟨s90, p63.2, p65.2, p66.2, p70.2, p72.2, p74.2, p76.2, p80.2, p82.2, p84.2, p86.2,
    p89.2⟩

private lemma exact_chunk_3 :
    countUpTo InA356052 120 = 44 ∧
    a356052 35 = 91 ∧
    a356052 36 = 93 ∧
    a356052 37 = 97 ∧
    a356052 38 = 101 ∧
    a356052 39 = 103 ∧
    a356052 40 = 107 ∧
    a356052 41 = 111 ∧
    a356052 42 = 114 ∧
    a356052 43 = 118 ∧
    a356052 44 = 120 := by
  have hstart : countUpTo InA356052 90 = 34 := exact_chunk_2.1
  have p91 := stepHit hstart 65 48 rfl; have s91 := p91.1
  have s92 := stepNoR s91 65 rfl
  have p93 := stepHit s92 66 49 rfl; have s93 := p93.1
  have s94 := stepNoS s93 49 rfl
  have s95 := stepNoR s94 67 rfl
  have s96 := stepNoS s95 50 rfl
  have p97 := stepHit s96 69 51 rfl; have s97 := p97.1
  have s98 := stepNoS s97 51 rfl
  have s99 := stepNoR s98 70 rfl
  have s100 := stepNoS s99 52 rfl
  have p101 := stepHit s100 72 53 rfl; have s101 := p101.1
  have s102 := stepNoR s101 72 rfl
  have p103 := stepHit s102 73 54 rfl; have s103 := p103.1
  have s104 := stepNoS s103 54 rfl
  have s105 := stepNoR s104 74 rfl
  have s106 := stepNoS s105 55 rfl
  have p107 := stepHit s106 76 56 rfl; have s107 := p107.1
  have s108 := stepNoS s107 56 rfl
  have s109 := stepNoR s108 77 rfl
  have s110 := stepNoS s109 57 rfl
  have p111 := stepHit s110 79 58 rfl; have s111 := p111.1
  have s112 := stepNoR s111 79 rfl
  have s113 := stepNoS s112 59 rfl
  have p114 := stepHit s113 81 60 rfl; have s114 := p114.1
  have s115 := stepNoS s114 60 rfl
  have s116 := stepNoR s115 82 rfl
  have s117 := stepNoS s116 61 rfl
  have p118 := stepHit s117 84 62 rfl; have s118 := p118.1
  have s119 := stepNoR s118 84 rfl
  have p120 := stepHit s119 85 63 rfl; have s120 := p120.1
  exact ⟨s120, p91.2, p93.2, p97.2, p101.2, p103.2, p107.2, p111.2, p114.2, p118.2, p120.2⟩

private lemma exact_chunk_4 :
    countUpTo InA356052 150 = 54 ∧
    a356052 45 = 124 ∧
    a356052 46 = 128 ∧
    a356052 47 = 130 ∧
    a356052 48 = 132 ∧
    a356052 49 = 135 ∧
    a356052 50 = 137 ∧
    a356052 51 = 141 ∧
    a356052 52 = 145 ∧
    a356052 53 = 147 ∧
    a356052 54 = 149 := by
  have hstart : countUpTo InA356052 120 = 44 := exact_chunk_3.1
  have s121 := stepNoS hstart 63 rfl
  have s122 := stepNoR s121 86 rfl
  have s123 := stepNoS s122 64 rfl
  have p124 := stepHit s123 88 65 rfl; have s124 := p124.1
  have s125 := stepNoS s124 65 rfl
  have s126 := stepNoR s125 89 rfl
  have s127 := stepNoS s126 66 rfl
  have p128 := stepHit s127 91 67 rfl; have s128 := p128.1
  have s129 := stepNoR s128 91 rfl
  have p130 := stepHit s129 92 68 rfl; have s130 := p130.1
  have s131 := stepNoS s130 68 rfl
  have p132 := stepHit s131 94 69 rfl; have s132 := p132.1
  have s133 := stepNoR s132 94 rfl
  have s134 := stepNoS s133 70 rfl
  have p135 := stepHit s134 96 71 rfl; have s135 := p135.1
  have s136 := stepNoR s135 96 rfl
  have p137 := stepHit s136 97 72 rfl; have s137 := p137.1
  have s138 := stepNoS s137 72 rfl
  have s139 := stepNoR s138 98 rfl
  have s140 := stepNoS s139 73 rfl
  have p141 := stepHit s140 100 74 rfl; have s141 := p141.1
  have s142 := stepNoS s141 74 rfl
  have s143 := stepNoR s142 101 rfl
  have s144 := stepNoS s143 75 rfl
  have p145 := stepHit s144 103 76 rfl; have s145 := p145.1
  have s146 := stepNoR s145 103 rfl
  have p147 := stepHit s146 104 77 rfl; have s147 := p147.1
  have s148 := stepNoS s147 77 rfl
  have p149 := stepHit s148 106 78 rfl; have s149 := p149.1
  have s150 := stepNoR s149 106 rfl
  exact ⟨s150, p124.2, p128.2, p130.2, p132.2, p135.2, p137.2, p141.2, p145.2, p147.2, p149.2⟩

private lemma exact_chunk_5 :
    countUpTo InA356052 180 = 66 ∧
    a356052 55 = 151 ∧
    a356052 56 = 155 ∧
    a356052 57 = 156 ∧
    a356052 58 = 158 ∧
    a356052 59 = 162 ∧
    a356052 60 = 164 ∧
    a356052 61 = 166 ∧
    a356052 62 = 168 ∧
    a356052 63 = 172 ∧
    a356052 64 = 176 ∧
    a356052 65 = 178 ∧
    a356052 66 = 179 := by
  have hstart : countUpTo InA356052 150 = 54 := exact_chunk_4.1
  have p151 := stepHit hstart 107 79 rfl; have s151 := p151.1
  have s152 := stepNoS s151 79 rfl
  have s153 := stepNoR s152 108 rfl
  have s154 := stepNoS s153 80 rfl
  have p155 := stepHit s154 110 81 rfl; have s155 := p155.1
  have p156 := stepHit s155 111 82 rfl; have s156 := p156.1
  have s157 := stepNoR s156 111 rfl
  have p158 := stepHit s157 112 83 rfl; have s158 := p158.1
  have s159 := stepNoS s158 83 rfl
  have s160 := stepNoR s159 113 rfl
  have s161 := stepNoS s160 84 rfl
  have p162 := stepHit s161 115 85 rfl; have s162 := p162.1
  have s163 := stepNoR s162 115 rfl
  have p164 := stepHit s163 116 86 rfl; have s164 := p164.1
  have s165 := stepNoS s164 86 rfl
  have p166 := stepHit s165 118 87 rfl; have s166 := p166.1
  have s167 := stepNoR s166 118 rfl
  have p168 := stepHit s167 119 88 rfl; have s168 := p168.1
  have s169 := stepNoS s168 88 rfl
  have s170 := stepNoR s169 120 rfl
  have s171 := stepNoS s170 89 rfl
  have p172 := stepHit s171 122 90 rfl; have s172 := p172.1
  have s173 := stepNoS s172 90 rfl
  have s174 := stepNoR s173 123 rfl
  have s175 := stepNoS s174 91 rfl
  have p176 := stepHit s175 125 92 rfl; have s176 := p176.1
  have s177 := stepNoR s176 125 rfl
  have p178 := stepHit s177 126 93 rfl; have s178 := p178.1
  have p179 := stepHit s178 127 94 rfl; have s179 := p179.1
  have s180 := stepNoR s179 127 rfl
  exact ⟨s180, p151.2, p155.2, p156.2, p158.2, p162.2, p164.2, p166.2, p168.2, p172.2, p176.2,
    p178.2, p179.2⟩

private lemma exact_chunk_6 :
    countUpTo InA356052 210 = 78 ∧
    a356052 67 = 181 ∧
    a356052 68 = 183 ∧
    a356052 69 = 185 ∧
    a356052 70 = 189 ∧
    a356052 71 = 193 ∧
    a356052 72 = 195 ∧
    a356052 73 = 197 ∧
    a356052 74 = 199 ∧
    a356052 75 = 200 ∧
    a356052 76 = 202 ∧
    a356052 77 = 206 ∧
    a356052 78 = 210 := by
  have hstart : countUpTo InA356052 180 = 66 := exact_chunk_5.1
  have p181 := stepHit hstart 128 95 rfl; have s181 := p181.1
  have s182 := stepNoS s181 95 rfl
  have p183 := stepHit s182 130 96 rfl; have s183 := p183.1
  have s184 := stepNoR s183 130 rfl
  have p185 := stepHit s184 131 97 rfl; have s185 := p185.1
  have s186 := stepNoS s185 97 rfl
  have s187 := stepNoR s186 132 rfl
  have s188 := stepNoS s187 98 rfl
  have p189 := stepHit s188 134 99 rfl; have s189 := p189.1
  have s190 := stepNoS s189 99 rfl
  have s191 := stepNoR s190 135 rfl
  have s192 := stepNoS s191 100 rfl
  have p193 := stepHit s192 137 101 rfl; have s193 := p193.1
  have s194 := stepNoR s193 137 rfl
  have p195 := stepHit s194 138 102 rfl; have s195 := p195.1
  have s196 := stepNoS s195 102 rfl
  have p197 := stepHit s196 140 103 rfl; have s197 := p197.1
  have s198 := stepNoR s197 140 rfl
  have p199 := stepHit s198 141 104 rfl; have s199 := p199.1
  have p200 := stepHit s199 142 105 rfl; have s200 := p200.1
  have s201 := stepNoR s200 142 rfl
  have p202 := stepHit s201 143 106 rfl; have s202 := p202.1
  have s203 := stepNoS s202 106 rfl
  have s204 := stepNoR s203 144 rfl
  have s205 := stepNoS s204 107 rfl
  have p206 := stepHit s205 146 108 rfl; have s206 := p206.1
  have s207 := stepNoS s206 108 rfl
  have s208 := stepNoR s207 147 rfl
  have s209 := stepNoS s208 109 rfl
  have p210 := stepHit s209 149 110 rfl; have s210 := p210.1
  exact ⟨s210, p181.2, p183.2, p185.2, p189.2, p193.2, p195.2, p197.2, p199.2, p200.2, p202.2,
    p206.2, p210.2⟩

private lemma exact_chunk_7 :
    countUpTo InA356052 240 = 90 ∧
    a356052 79 = 212 ∧
    a356052 80 = 214 ∧
    a356052 81 = 216 ∧
    a356052 82 = 220 ∧
    a356052 83 = 222 ∧
    a356052 84 = 223 ∧
    a356052 85 = 227 ∧
    a356052 86 = 229 ∧
    a356052 87 = 231 ∧
    a356052 88 = 233 ∧
    a356052 89 = 237 ∧
    a356052 90 = 239 := by
  have hstart : countUpTo InA356052 210 = 78 := exact_chunk_6.1
  have s211 := stepNoR hstart 149 rfl
  have p212 := stepHit s211 150 111 rfl; have s212 := p212.1
  have s213 := stepNoS s212 111 rfl
  have p214 := stepHit s213 152 112 rfl; have s214 := p214.1
  have s215 := stepNoR s214 152 rfl
  have p216 := stepHit s215 153 113 rfl; have s216 := p216.1
  have s217 := stepNoS s216 113 rfl
  have s218 := stepNoR s217 154 rfl
  have s219 := stepNoS s218 114 rfl
  have p220 := stepHit s219 156 115 rfl; have s220 := p220.1
  have s221 := stepNoR s220 156 rfl
  have p222 := stepHit s221 157 116 rfl; have s222 := p222.1
  have p223 := stepHit s222 158 117 rfl; have s223 := p223.1
  have s224 := stepNoS s223 117 rfl
  have s225 := stepNoR s224 159 rfl
  have s226 := stepNoS s225 118 rfl
  have p227 := stepHit s226 161 119 rfl; have s227 := p227.1
  have s228 := stepNoR s227 161 rfl
  have p229 := stepHit s228 162 120 rfl; have s229 := p229.1
  have s230 := stepNoS s229 120 rfl
  have p231 := stepHit s230 164 121 rfl; have s231 := p231.1
  have s232 := stepNoR s231 164 rfl
  have p233 := stepHit s232 165 122 rfl; have s233 := p233.1
  have s234 := stepNoS s233 122 rfl
  have s235 := stepNoR s234 166 rfl
  have s236 := stepNoS s235 123 rfl
  have p237 := stepHit s236 168 124 rfl; have s237 := p237.1
  have s238 := stepNoR s237 168 rfl
  have p239 := stepHit s238 169 125 rfl; have s239 := p239.1
  have s240 := stepNoS s239 125 rfl
  exact ⟨s240, p212.2, p214.2, p216.2, p220.2, p222.2, p223.2, p227.2, p229.2, p231.2, p233.2,
    p237.2, p239.2⟩

private lemma exact_chunk_8 :
    countUpTo InA356052 270 = 100 ∧
    a356052 91 = 241 ∧
    a356052 92 = 243 ∧
    a356052 93 = 246 ∧
    a356052 94 = 248 ∧
    a356052 95 = 250 ∧
    a356052 96 = 254 ∧
    a356052 97 = 258 ∧
    a356052 98 = 260 ∧
    a356052 99 = 264 ∧
    a356052 100 = 267 := by
  have hstart : countUpTo InA356052 240 = 90 := exact_chunk_7.1
  have p241 := stepHit hstart 171 126 rfl; have s241 := p241.1
  have s242 := stepNoR s241 171 rfl
  have p243 := stepHit s242 172 127 rfl; have s243 := p243.1
  have s244 := stepNoS s243 127 rfl
  have s245 := stepNoR s244 173 rfl
  have p246 := stepHit s245 174 129 rfl; have s246 := p246.1
  have s247 := stepNoS s246 129 rfl
  have p248 := stepHit s247 176 130 rfl; have s248 := p248.1
  have s249 := stepNoR s248 176 rfl
  have p250 := stepHit s249 177 131 rfl; have s250 := p250.1
  have s251 := stepNoS s250 131 rfl
  have s252 := stepNoR s251 178 rfl
  have s253 := stepNoS s252 132 rfl
  have p254 := stepHit s253 180 133 rfl; have s254 := p254.1
  have s255 := stepNoS s254 133 rfl
  have s256 := stepNoR s255 181 rfl
  have s257 := stepNoS s256 134 rfl
  have p258 := stepHit s257 183 135 rfl; have s258 := p258.1
  have s259 := stepNoR s258 183 rfl
  have p260 := stepHit s259 184 136 rfl; have s260 := p260.1
  have s261 := stepNoS s260 136 rfl
  have s262 := stepNoR s261 185 rfl
  have s263 := stepNoS s262 137 rfl
  have p264 := stepHit s263 187 138 rfl; have s264 := p264.1
  have s265 := stepNoS s264 138 rfl
  have s266 := stepNoR s265 188 rfl
  have p267 := stepHit s266 189 140 rfl; have s267 := p267.1
  have s268 := stepNoS s267 140 rfl
  have s269 := stepNoR s268 190 rfl
  have s270 := stepNoS s269 141 rfl
  exact ⟨s270, p241.2, p243.2, p246.2, p248.2, p250.2, p254.2, p258.2, p260.2, p264.2, p267.2⟩

private lemma exact_chunk_9 :
    countUpTo InA356052 300 = 111 ∧
    a356052 101 = 271 ∧
    a356052 102 = 275 ∧
    a356052 103 = 277 ∧
    a356052 104 = 281 ∧
    a356052 105 = 285 ∧
    a356052 106 = 287 ∧
    a356052 107 = 289 ∧
    a356052 108 = 292 ∧
    a356052 109 = 294 ∧
    a356052 110 = 296 ∧
    a356052 111 = 298 := by
  have hstart : countUpTo InA356052 270 = 100 := exact_chunk_8.1
  have p271 := stepHit hstart 192 142 rfl; have s271 := p271.1
  have s272 := stepNoS s271 142 rfl
  have s273 := stepNoR s272 193 rfl
  have s274 := stepNoS s273 143 rfl
  have p275 := stepHit s274 195 144 rfl; have s275 := p275.1
  have s276 := stepNoR s275 195 rfl
  have p277 := stepHit s276 196 145 rfl; have s277 := p277.1
  have s278 := stepNoS s277 145 rfl
  have s279 := stepNoR s278 197 rfl
  have s280 := stepNoS s279 146 rfl
  have p281 := stepHit s280 199 147 rfl; have s281 := p281.1
  have s282 := stepNoS s281 147 rfl
  have s283 := stepNoR s282 200 rfl
  have s284 := stepNoS s283 148 rfl
  have p285 := stepHit s284 202 149 rfl; have s285 := p285.1
  have s286 := stepNoR s285 202 rfl
  have p287 := stepHit s286 203 150 rfl; have s287 := p287.1
  have s288 := stepNoS s287 150 rfl
  have p289 := stepHit s288 205 151 rfl; have s289 := p289.1
  have s290 := stepNoR s289 205 rfl
  have s291 := stepNoS s290 152 rfl
  have p292 := stepHit s291 207 153 rfl; have s292 := p292.1
  have s293 := stepNoR s292 207 rfl
  have p294 := stepHit s293 208 154 rfl; have s294 := p294.1
  have s295 := stepNoS s294 154 rfl
  have p296 := stepHit s295 210 155 rfl; have s296 := p296.1
  have s297 := stepNoR s296 210 rfl
  have p298 := stepHit s297 211 156 rfl; have s298 := p298.1
  have s299 := stepNoS s298 156 rfl
  have s300 := stepNoR s299 212 rfl
  exact ⟨s300, p271.2, p275.2, p277.2, p281.2, p285.2, p287.2, p289.2, p292.2, p294.2, p296.2,
    p298.2⟩

private lemma exact_chunk_10 :
    countUpTo InA356052 330 = 123 ∧
    a356052 112 = 302 ∧
    a356052 113 = 304 ∧
    a356052 114 = 306 ∧
    a356052 115 = 308 ∧
    a356052 116 = 312 ∧
    a356052 117 = 313 ∧
    a356052 118 = 315 ∧
    a356052 119 = 319 ∧
    a356052 120 = 321 ∧
    a356052 121 = 323 ∧
    a356052 122 = 325 ∧
    a356052 123 = 329 := by
  have hstart : countUpTo InA356052 300 = 111 := exact_chunk_9.1
  have s301 := stepNoS hstart 157 rfl
  have p302 := stepHit s301 214 158 rfl; have s302 := p302.1
  have s303 := stepNoR s302 214 rfl
  have p304 := stepHit s303 215 159 rfl; have s304 := p304.1
  have s305 := stepNoS s304 159 rfl
  have p306 := stepHit s305 217 160 rfl; have s306 := p306.1
  have s307 := stepNoR s306 217 rfl
  have p308 := stepHit s307 218 161 rfl; have s308 := p308.1
  have s309 := stepNoS s308 161 rfl
  have s310 := stepNoR s309 219 rfl
  have s311 := stepNoS s310 162 rfl
  have p312 := stepHit s311 221 163 rfl; have s312 := p312.1
  have p313 := stepHit s312 222 164 rfl; have s313 := p313.1
  have s314 := stepNoR s313 222 rfl
  have p315 := stepHit s314 223 165 rfl; have s315 := p315.1
  have s316 := stepNoS s315 165 rfl
  have s317 := stepNoR s316 224 rfl
  have s318 := stepNoS s317 166 rfl
  have p319 := stepHit s318 226 167 rfl; have s319 := p319.1
  have s320 := stepNoR s319 226 rfl
  have p321 := stepHit s320 227 168 rfl; have s321 := p321.1
  have s322 := stepNoS s321 168 rfl
  have p323 := stepHit s322 229 169 rfl; have s323 := p323.1
  have s324 := stepNoR s323 229 rfl
  have p325 := stepHit s324 230 170 rfl; have s325 := p325.1
  have s326 := stepNoS s325 170 rfl
  have s327 := stepNoR s326 231 rfl
  have s328 := stepNoS s327 171 rfl
  have p329 := stepHit s328 233 172 rfl; have s329 := p329.1
  have s330 := stepNoS s329 172 rfl
  exact ⟨s330, p302.2, p304.2, p306.2, p308.2, p312.2, p313.2, p315.2, p319.2, p321.2, p323.2,
    p325.2, p329.2⟩

private lemma exact_chunk_11 :
    countUpTo InA356052 360 = 134 ∧
    a356052 124 = 333 ∧
    a356052 125 = 336 ∧
    a356052 126 = 340 ∧
    a356052 127 = 342 ∧
    a356052 128 = 346 ∧
    a356052 129 = 350 ∧
    a356052 130 = 352 ∧
    a356052 131 = 354 ∧
    a356052 132 = 356 ∧
    a356052 133 = 357 ∧
    a356052 134 = 359 := by
  have hstart : countUpTo InA356052 330 = 123 := exact_chunk_10.1
  have s331 := stepNoR hstart 234 rfl
  have s332 := stepNoS s331 173 rfl
  have p333 := stepHit s332 236 174 rfl; have s333 := p333.1
  have s334 := stepNoR s333 236 rfl
  have s335 := stepNoS s334 175 rfl
  have p336 := stepHit s335 238 176 rfl; have s336 := p336.1
  have s337 := stepNoS s336 176 rfl
  have s338 := stepNoR s337 239 rfl
  have s339 := stepNoS s338 177 rfl
  have p340 := stepHit s339 241 178 rfl; have s340 := p340.1
  have s341 := stepNoR s340 241 rfl
  have p342 := stepHit s341 242 179 rfl; have s342 := p342.1
  have s343 := stepNoS s342 179 rfl
  have s344 := stepNoR s343 243 rfl
  have s345 := stepNoS s344 180 rfl
  have p346 := stepHit s345 245 181 rfl; have s346 := p346.1
  have s347 := stepNoS s346 181 rfl
  have s348 := stepNoR s347 246 rfl
  have s349 := stepNoS s348 182 rfl
  have p350 := stepHit s349 248 183 rfl; have s350 := p350.1
  have s351 := stepNoR s350 248 rfl
  have p352 := stepHit s351 249 184 rfl; have s352 := p352.1
  have s353 := stepNoS s352 184 rfl
  have p354 := stepHit s353 251 185 rfl; have s354 := p354.1
  have s355 := stepNoR s354 251 rfl
  have p356 := stepHit s355 252 186 rfl; have s356 := p356.1
  have p357 := stepHit s356 253 187 rfl; have s357 := p357.1
  have s358 := stepNoR s357 253 rfl
  have p359 := stepHit s358 254 188 rfl; have s359 := p359.1
  have s360 := stepNoS s359 188 rfl
  exact ⟨s360, p333.2, p336.2, p340.2, p342.2, p346.2, p350.2, p352.2, p354.2, p356.2, p357.2,
    p359.2⟩

private lemma exact_chunk_12 :
    countUpTo InA356052 390 = 146 ∧
    a356052 135 = 363 ∧
    a356052 136 = 367 ∧
    a356052 137 = 369 ∧
    a356052 138 = 371 ∧
    a356052 139 = 373 ∧
    a356052 140 = 377 ∧
    a356052 141 = 379 ∧
    a356052 142 = 380 ∧
    a356052 143 = 384 ∧
    a356052 144 = 386 ∧
    a356052 145 = 388 ∧
    a356052 146 = 390 := by
  have hstart : countUpTo InA356052 360 = 134 := exact_chunk_11.1
  have s361 := stepNoR hstart 255 rfl
  have s362 := stepNoS s361 189 rfl
  have p363 := stepHit s362 257 190 rfl; have s363 := p363.1
  have s364 := stepNoS s363 190 rfl
  have s365 := stepNoR s364 258 rfl
  have s366 := stepNoS s365 191 rfl
  have p367 := stepHit s366 260 192 rfl; have s367 := p367.1
  have s368 := stepNoR s367 260 rfl
  have p369 := stepHit s368 261 193 rfl; have s369 := p369.1
  have s370 := stepNoS s369 193 rfl
  have p371 := stepHit s370 263 194 rfl; have s371 := p371.1
  have s372 := stepNoR s371 263 rfl
  have p373 := stepHit s372 264 195 rfl; have s373 := p373.1
  have s374 := stepNoS s373 195 rfl
  have s375 := stepNoR s374 265 rfl
  have s376 := stepNoS s375 196 rfl
  have p377 := stepHit s376 267 197 rfl; have s377 := p377.1
  have s378 := stepNoR s377 267 rfl
  have p379 := stepHit s378 268 198 rfl; have s379 := p379.1
  have p380 := stepHit s379 269 199 rfl; have s380 := p380.1
  have s381 := stepNoS s380 199 rfl
  have s382 := stepNoR s381 270 rfl
  have s383 := stepNoS s382 200 rfl
  have p384 := stepHit s383 272 201 rfl; have s384 := p384.1
  have s385 := stepNoR s384 272 rfl
  have p386 := stepHit s385 273 202 rfl; have s386 := p386.1
  have s387 := stepNoS s386 202 rfl
  have p388 := stepHit s387 275 203 rfl; have s388 := p388.1
  have s389 := stepNoR s388 275 rfl
  have p390 := stepHit s389 276 204 rfl; have s390 := p390.1
  exact ⟨s390, p363.2, p367.2, p369.2, p371.2, p373.2, p377.2, p379.2, p380.2, p384.2, p386.2,
    p388.2, p390.2⟩

private lemma exact_chunk_13 :
    countUpTo InA356052 420 = 156 ∧
    a356052 147 = 394 ∧
    a356052 148 = 398 ∧
    a356052 149 = 400 ∧
    a356052 150 = 401 ∧
    a356052 151 = 403 ∧
    a356052 152 = 405 ∧
    a356052 153 = 407 ∧
    a356052 154 = 411 ∧
    a356052 155 = 415 ∧
    a356052 156 = 417 := by
  have hstart : countUpTo InA356052 390 = 146 := exact_chunk_12.1
  have s391 := stepNoS hstart 204 rfl
  have s392 := stepNoR s391 277 rfl
  have s393 := stepNoS s392 205 rfl
  have p394 := stepHit s393 279 206 rfl; have s394 := p394.1
  have s395 := stepNoS s394 206 rfl
  have s396 := stepNoR s395 280 rfl
  have s397 := stepNoS s396 207 rfl
  have p398 := stepHit s397 282 208 rfl; have s398 := p398.1
  have s399 := stepNoR s398 282 rfl
  have p400 := stepHit s399 283 209 rfl; have s400 := p400.1
  have p401 := stepHit s400 284 210 rfl; have s401 := p401.1
  have s402 := stepNoR s401 284 rfl
  have p403 := stepHit s402 285 211 rfl; have s403 := p403.1
  have s404 := stepNoS s403 211 rfl
  have p405 := stepHit s404 287 212 rfl; have s405 := p405.1
  have s406 := stepNoR s405 287 rfl
  have p407 := stepHit s406 288 213 rfl; have s407 := p407.1
  have s408 := stepNoS s407 213 rfl
  have s409 := stepNoR s408 289 rfl
  have s410 := stepNoS s409 214 rfl
  have p411 := stepHit s410 291 215 rfl; have s411 := p411.1
  have s412 := stepNoS s411 215 rfl
  have s413 := stepNoR s412 292 rfl
  have s414 := stepNoS s413 216 rfl
  have p415 := stepHit s414 294 217 rfl; have s415 := p415.1
  have s416 := stepNoR s415 294 rfl
  have p417 := stepHit s416 295 218 rfl; have s417 := p417.1
  have s418 := stepNoS s417 218 rfl
  have s419 := stepNoR s418 296 rfl
  have s420 := stepNoS s419 219 rfl
  exact ⟨s420, p394.2, p398.2, p400.2, p401.2, p403.2, p405.2, p407.2, p411.2, p415.2, p417.2⟩

private lemma exact_chunk_14 :
    countUpTo InA356052 450 = 167 ∧
    a356052 157 = 421 ∧
    a356052 158 = 424 ∧
    a356052 159 = 428 ∧
    a356052 160 = 432 ∧
    a356052 161 = 434 ∧
    a356052 162 = 436 ∧
    a356052 163 = 438 ∧
    a356052 164 = 442 ∧
    a356052 165 = 444 ∧
    a356052 166 = 446 ∧
    a356052 167 = 449 := by
  have hstart : countUpTo InA356052 420 = 156 := exact_chunk_13.1
  have p421 := stepHit hstart 298 220 rfl; have s421 := p421.1
  have s422 := stepNoS s421 220 rfl
  have s423 := stepNoR s422 299 rfl
  have p424 := stepHit s423 300 222 rfl; have s424 := p424.1
  have s425 := stepNoS s424 222 rfl
  have s426 := stepNoR s425 301 rfl
  have s427 := stepNoS s426 223 rfl
  have p428 := stepHit s427 303 224 rfl; have s428 := p428.1
  have s429 := stepNoS s428 224 rfl
  have s430 := stepNoR s429 304 rfl
  have s431 := stepNoS s430 225 rfl
  have p432 := stepHit s431 306 226 rfl; have s432 := p432.1
  have s433 := stepNoR s432 306 rfl
  have p434 := stepHit s433 307 227 rfl; have s434 := p434.1
  have s435 := stepNoS s434 227 rfl
  have p436 := stepHit s435 309 228 rfl; have s436 := p436.1
  have s437 := stepNoR s436 309 rfl
  have p438 := stepHit s437 310 229 rfl; have s438 := p438.1
  have s439 := stepNoS s438 229 rfl
  have s440 := stepNoR s439 311 rfl
  have s441 := stepNoS s440 230 rfl
  have p442 := stepHit s441 313 231 rfl; have s442 := p442.1
  have s443 := stepNoR s442 313 rfl
  have p444 := stepHit s443 314 232 rfl; have s444 := p444.1
  have s445 := stepNoS s444 232 rfl
  have p446 := stepHit s445 316 233 rfl; have s446 := p446.1
  have s447 := stepNoR s446 316 rfl
  have s448 := stepNoS s447 234 rfl
  have p449 := stepHit s448 318 235 rfl; have s449 := p449.1
  have s450 := stepNoR s449 318 rfl
  exact ⟨s450, p421.2, p424.2, p428.2, p432.2, p434.2, p436.2, p438.2, p442.2, p444.2, p446.2,
    p449.2⟩

private lemma exact_chunk_15 :
    countUpTo InA356052 480 = 180 ∧
    a356052 168 = 451 ∧
    a356052 169 = 453 ∧
    a356052 170 = 455 ∧
    a356052 171 = 459 ∧
    a356052 172 = 461 ∧
    a356052 173 = 463 ∧
    a356052 174 = 465 ∧
    a356052 175 = 468 ∧
    a356052 176 = 470 ∧
    a356052 177 = 472 ∧
    a356052 178 = 476 ∧
    a356052 179 = 478 ∧
    a356052 180 = 480 := by
  have hstart : countUpTo InA356052 450 = 167 := exact_chunk_14.1
  have p451 := stepHit hstart 319 236 rfl; have s451 := p451.1
  have s452 := stepNoS s451 236 rfl
  have p453 := stepHit s452 321 237 rfl; have s453 := p453.1
  have s454 := stepNoR s453 321 rfl
  have p455 := stepHit s454 322 238 rfl; have s455 := p455.1
  have s456 := stepNoS s455 238 rfl
  have s457 := stepNoR s456 323 rfl
  have s458 := stepNoS s457 239 rfl
  have p459 := stepHit s458 325 240 rfl; have s459 := p459.1
  have s460 := stepNoR s459 325 rfl
  have p461 := stepHit s460 326 241 rfl; have s461 := p461.1
  have s462 := stepNoS s461 241 rfl
  have p463 := stepHit s462 328 242 rfl; have s463 := p463.1
  have s464 := stepNoR s463 328 rfl
  have p465 := stepHit s464 329 243 rfl; have s465 := p465.1
  have s466 := stepNoS s465 243 rfl
  have s467 := stepNoR s466 330 rfl
  have p468 := stepHit s467 331 245 rfl; have s468 := p468.1
  have s469 := stepNoS s468 245 rfl
  have p470 := stepHit s469 333 246 rfl; have s470 := p470.1
  have s471 := stepNoR s470 333 rfl
  have p472 := stepHit s471 334 247 rfl; have s472 := p472.1
  have s473 := stepNoS s472 247 rfl
  have s474 := stepNoR s473 335 rfl
  have s475 := stepNoS s474 248 rfl
  have p476 := stepHit s475 337 249 rfl; have s476 := p476.1
  have s477 := stepNoR s476 337 rfl
  have p478 := stepHit s477 338 250 rfl; have s478 := p478.1
  have s479 := stepNoS s478 250 rfl
  have p480 := stepHit s479 340 251 rfl; have s480 := p480.1
  exact ⟨s480, p451.2, p453.2, p455.2, p459.2, p461.2, p463.2, p465.2, p468.2, p470.2, p472.2,
    p476.2, p478.2, p480.2⟩

private lemma exact_chunk_16 :
    countUpTo InA356052 509 = 189 ∧
    a356052 181 = 482 ∧
    a356052 182 = 486 ∧
    a356052 183 = 490 ∧
    a356052 184 = 493 ∧
    a356052 185 = 497 ∧
    a356052 186 = 499 ∧
    a356052 187 = 503 ∧
    a356052 188 = 507 ∧
    a356052 189 = 509 := by
  have hstart : countUpTo InA356052 480 = 180 := exact_chunk_15.1
  have s481 := stepNoR hstart 340 rfl
  have p482 := stepHit s481 341 252 rfl; have s482 := p482.1
  have s483 := stepNoS s482 252 rfl
  have s484 := stepNoR s483 342 rfl
  have s485 := stepNoS s484 253 rfl
  have p486 := stepHit s485 344 254 rfl; have s486 := p486.1
  have s487 := stepNoS s486 254 rfl
  have s488 := stepNoR s487 345 rfl
  have s489 := stepNoS s488 255 rfl
  have p490 := stepHit s489 347 256 rfl; have s490 := p490.1
  have s491 := stepNoR s490 347 rfl
  have s492 := stepNoS s491 257 rfl
  have p493 := stepHit s492 349 258 rfl; have s493 := p493.1
  have s494 := stepNoS s493 258 rfl
  have s495 := stepNoR s494 350 rfl
  have s496 := stepNoS s495 259 rfl
  have p497 := stepHit s496 352 260 rfl; have s497 := p497.1
  have s498 := stepNoR s497 352 rfl
  have p499 := stepHit s498 353 261 rfl; have s499 := p499.1
  have s500 := stepNoS s499 261 rfl
  have s501 := stepNoR s500 354 rfl
  have s502 := stepNoS s501 262 rfl
  have p503 := stepHit s502 356 263 rfl; have s503 := p503.1
  have s504 := stepNoS s503 263 rfl
  have s505 := stepNoR s504 357 rfl
  have s506 := stepNoS s505 264 rfl
  have p507 := stepHit s506 359 265 rfl; have s507 := p507.1
  have s508 := stepNoR s507 359 rfl
  have p509 := stepHit s508 360 266 rfl; have s509 := p509.1
  exact ⟨s509, p482.2, p486.2, p490.2, p493.2, p497.2, p499.2, p503.2, p507.2, p509.2⟩

private lemma diff_check_row {k x u : ℕ} (h52 : a356052 k = x) (h56 : a356056 k = u) :
    a356081Diff k = (u : ℤ) - (x : ℤ) ∧ (a356052 k = a356056 k ↔ x = u) := by
  rw [a356081Diff, h52, h56]
  exact ⟨rfl, Iff.rfl⟩

private def inTermsB (k : ℕ) : Bool :=
  Nat.beq k 1 || Nat.beq k 3 || Nat.beq k 4 || Nat.beq k 6 || Nat.beq k 8 ||
    Nat.beq k 14 || Nat.beq k 16 || Nat.beq k 17 || Nat.beq k 22 || Nat.beq k 25 ||
    Nat.beq k 27 || Nat.beq k 28 || Nat.beq k 30 || Nat.beq k 38 || Nat.beq k 40 ||
    Nat.beq k 67 || Nat.beq k 68 || Nat.beq k 74 || Nat.beq k 78 || Nat.beq k 82 ||
    Nat.beq k 102 || Nat.beq k 104 || Nat.beq k 109 || Nat.beq k 110 || Nat.beq k 112 ||
    Nat.beq k 126 || Nat.beq k 128 || Nat.beq k 132 || Nat.beq k 136 || Nat.beq k 140 ||
    Nat.beq k 160 || Nat.beq k 164 || Nat.beq k 188

private lemma inTermsB_iff (k : ℕ) : inTermsB k = true ↔ k ∈ a356081Terms := by
  simp only [inTermsB, Bool.or_eq_true, Nat.beq_eq, a356081Terms, Finset.mem_insert,
    Finset.mem_singleton, or_assoc]

private def row188B (k x u : ℕ) : Bool :=
  (Nat.beq x u == inTermsB k) && Nat.ble x (u + 5) &&
    (Nat.beq (u + 5) x == (Nat.beq k 47 || Nat.beq k 52 || Nat.beq k 53))

private lemma row188_ok {k x u : ℕ} (h52 : a356052 k = x) (h56 : a356056 k = u)
    (h : row188B k x u = true) :
    (a356052 k = a356056 k ↔ k ∈ a356081Terms) ∧
    (-5 : ℤ) ≤ a356081Diff k ∧
    (a356081Diff k = -5 ↔ k = 47 ∨ k = 52 ∨ k = 53) := by
  simp only [row188B, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨heq, hmin⟩, hfive⟩
  rw [a356081Diff, h52, h56, ← inTermsB_iff k]
  refine ⟨?_, by omega, ?_⟩
  · rw [← heq, Nat.beq_eq]
  · have h1 : ((u : ℤ) - (x : ℤ) = -5) ↔ u + 5 = x := by omega
    rw [h1, ← Nat.beq_eq, hfive]
    simp only [Bool.or_eq_true, Nat.beq_eq, or_assoc]

private lemma base_188_part_0 (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 27) :
    (a356052 k = a356056 k ↔ k ∈ a356081Terms) ∧
    (-5 : ℤ) ≤ a356081Diff k ∧
    (a356081Diff k = -5 ↔ k = 47 ∨ k = 52 ∨ k = 53) := by
  have hk_cases :
      k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
      k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 := by
    omega
  rcases hk_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row188_ok exact_chunk_0.2.1
      (a356056_certB 1 1 1 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.1
      (a356056_certB 2 3 4 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.1
      (a356056_certB 3 5 7 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.2.1
      (a356056_certB 4 7 9 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.2.2.1
      (a356056_certB 5 9 12 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.2.2.2.1
      (a356056_certB 6 11 15 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.2.2.2.2.1
      (a356056_certB 7 13 18 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.2.2.2.2.2.1
      (a356056_certB 8 15 21 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 9 17 24 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 10 19 26 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 11 21 29 rfl) rfl
  · exact row188_ok exact_chunk_0.2.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 12 22 31 rfl) rfl
  · exact row188_ok exact_chunk_1.2.1
      (a356056_certB 13 24 33 rfl) rfl
  · exact row188_ok exact_chunk_1.2.2.1
      (a356056_certB 14 26 36 rfl) rfl
  · exact row188_ok exact_chunk_1.2.2.2.1
      (a356056_certB 15 28 39 rfl) rfl
  · exact row188_ok exact_chunk_1.2.2.2.2.1
      (a356056_certB 16 30 42 rfl) rfl
  · exact row188_ok exact_chunk_1.2.2.2.2.2.1
      (a356056_certB 17 32 45 rfl) rfl
  · exact row188_ok exact_chunk_1.2.2.2.2.2.2.1
      (a356056_certB 18 34 48 rfl) rfl
  · exact row188_ok exact_chunk_1.2.2.2.2.2.2.2.1
      (a356056_certB 19 36 50 rfl) rfl
  · exact row188_ok exact_chunk_1.2.2.2.2.2.2.2.2.1
      (a356056_certB 20 38 53 rfl) rfl
  · exact row188_ok exact_chunk_1.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 21 40 56 rfl) rfl
  · exact row188_ok exact_chunk_1.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 22 42 59 rfl) rfl
  · exact row188_ok exact_chunk_2.2.1
      (a356056_certB 23 44 62 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.1
      (a356056_certB 24 45 63 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.2.1
      (a356056_certB 25 47 66 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.2.2.1
      (a356056_certB 26 49 69 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.2.2.2.1
      (a356056_certB 27 51 72 rfl) rfl

private lemma base_188_part_1 (k : ℕ) (hlo : 28 ≤ k) (hhi : k ≤ 54) :
    (a356052 k = a356056 k ↔ k ∈ a356081Terms) ∧
    (-5 : ℤ) ≤ a356081Diff k ∧
    (a356081Diff k = -5 ↔ k = 47 ∨ k = 52 ∨ k = 53) := by
  have hk_cases :
      k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨
      k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 ∨
      k = 46 ∨ k = 47 ∨ k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 ∨ k = 52 ∨ k = 53 ∨ k = 54 := by
    omega
  rcases hk_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row188_ok exact_chunk_2.2.2.2.2.2.2.1
      (a356056_certB 28 53 74 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.2.2.2.2.2.1
      (a356056_certB 29 55 77 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.2.2.2.2.2.2.1
      (a356056_certB 30 57 80 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 31 59 83 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 32 61 86 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 33 63 89 rfl) rfl
  · exact row188_ok exact_chunk_2.2.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 34 65 91 rfl) rfl
  · exact row188_ok exact_chunk_3.2.1
      (a356056_certB 35 66 93 rfl) rfl
  · exact row188_ok exact_chunk_3.2.2.1
      (a356056_certB 36 68 96 rfl) rfl
  · exact row188_ok exact_chunk_3.2.2.2.1
      (a356056_certB 37 70 98 rfl) rfl
  · exact row188_ok exact_chunk_3.2.2.2.2.1
      (a356056_certB 38 72 101 rfl) rfl
  · exact row188_ok exact_chunk_3.2.2.2.2.2.1
      (a356056_certB 39 74 104 rfl) rfl
  · exact row188_ok exact_chunk_3.2.2.2.2.2.2.1
      (a356056_certB 40 76 107 rfl) rfl
  · exact row188_ok exact_chunk_3.2.2.2.2.2.2.2.1
      (a356056_certB 41 78 110 rfl) rfl
  · exact row188_ok exact_chunk_3.2.2.2.2.2.2.2.2.1
      (a356056_certB 42 80 113 rfl) rfl
  · exact row188_ok exact_chunk_3.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 43 82 115 rfl) rfl
  · exact row188_ok exact_chunk_3.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 44 84 118 rfl) rfl
  · exact row188_ok exact_chunk_4.2.1
      (a356056_certB 45 86 121 rfl) rfl
  · exact row188_ok exact_chunk_4.2.2.1
      (a356056_certB 46 88 124 rfl) rfl
  · exact row188_ok exact_chunk_4.2.2.2.1
      (a356056_certB 47 89 125 rfl) rfl
  · exact row188_ok exact_chunk_4.2.2.2.2.1
      (a356056_certB 48 91 128 rfl) rfl
  · exact row188_ok exact_chunk_4.2.2.2.2.2.1
      (a356056_certB 49 93 131 rfl) rfl
  · exact row188_ok exact_chunk_4.2.2.2.2.2.2.1
      (a356056_certB 50 95 134 rfl) rfl
  · exact row188_ok exact_chunk_4.2.2.2.2.2.2.2.1
      (a356056_certB 51 97 137 rfl) rfl
  · exact row188_ok exact_chunk_4.2.2.2.2.2.2.2.2.1
      (a356056_certB 52 99 140 rfl) rfl
  · exact row188_ok exact_chunk_4.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 53 101 142 rfl) rfl
  · exact row188_ok exact_chunk_4.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 54 103 145 rfl) rfl

private lemma base_188_part_2 (k : ℕ) (hlo : 55 ≤ k) (hhi : k ≤ 81) :
    (a356052 k = a356056 k ↔ k ∈ a356081Terms) ∧
    (-5 : ℤ) ≤ a356081Diff k ∧
    (a356081Diff k = -5 ↔ k = 47 ∨ k = 52 ∨ k = 53) := by
  have hk_cases :
      k = 55 ∨ k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 ∨ k = 60 ∨ k = 61 ∨ k = 62 ∨ k = 63 ∨
      k = 64 ∨ k = 65 ∨ k = 66 ∨ k = 67 ∨ k = 68 ∨ k = 69 ∨ k = 70 ∨ k = 71 ∨ k = 72 ∨
      k = 73 ∨ k = 74 ∨ k = 75 ∨ k = 76 ∨ k = 77 ∨ k = 78 ∨ k = 79 ∨ k = 80 ∨ k = 81 := by
    omega
  rcases hk_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row188_ok exact_chunk_5.2.1
      (a356056_certB 55 105 148 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.1
      (a356056_certB 56 107 151 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.1
      (a356056_certB 57 109 154 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.2.1
      (a356056_certB 58 111 156 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.2.2.1
      (a356056_certB 59 112 158 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.2.2.2.1
      (a356056_certB 60 114 161 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.2.2.2.2.1
      (a356056_certB 61 116 164 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.2.2.2.2.2.1
      (a356056_certB 62 118 166 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 63 120 169 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 64 122 172 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 65 124 175 rfl) rfl
  · exact row188_ok exact_chunk_5.2.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 66 126 178 rfl) rfl
  · exact row188_ok exact_chunk_6.2.1
      (a356056_certB 67 128 181 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.1
      (a356056_certB 68 130 183 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.1
      (a356056_certB 69 132 186 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.2.1
      (a356056_certB 70 133 188 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.2.2.1
      (a356056_certB 71 135 190 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.2.2.2.1
      (a356056_certB 72 137 193 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.2.2.2.2.1
      (a356056_certB 73 139 196 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.2.2.2.2.2.1
      (a356056_certB 74 141 199 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 75 143 202 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 76 145 205 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 77 147 207 rfl) rfl
  · exact row188_ok exact_chunk_6.2.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 78 149 210 rfl) rfl
  · exact row188_ok exact_chunk_7.2.1
      (a356056_certB 79 151 213 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.1
      (a356056_certB 80 153 216 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.2.1
      (a356056_certB 81 155 219 rfl) rfl

private lemma base_188_part_3 (k : ℕ) (hlo : 82 ≤ k) (hhi : k ≤ 108) :
    (a356052 k = a356056 k ↔ k ∈ a356081Terms) ∧
    (-5 : ℤ) ≤ a356081Diff k ∧
    (a356081Diff k = -5 ↔ k = 47 ∨ k = 52 ∨ k = 53) := by
  have hk_cases :
      k = 82 ∨ k = 83 ∨ k = 84 ∨ k = 85 ∨ k = 86 ∨ k = 87 ∨ k = 88 ∨ k = 89 ∨ k = 90 ∨
      k = 91 ∨ k = 92 ∨ k = 93 ∨ k = 94 ∨ k = 95 ∨ k = 96 ∨ k = 97 ∨ k = 98 ∨ k = 99 ∨
      k = 100 ∨ k = 101 ∨ k = 102 ∨ k = 103 ∨ k = 104 ∨ k = 105 ∨ k = 106 ∨ k = 107 ∨ k = 108 := by
    omega
  rcases hk_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row188_ok exact_chunk_7.2.2.2.2.1
      (a356056_certB 82 156 220 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.2.2.2.1
      (a356056_certB 83 158 223 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.2.2.2.2.1
      (a356056_certB 84 160 226 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.2.2.2.2.2.1
      (a356056_certB 85 162 229 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.2.2.2.2.2.2.1
      (a356056_certB 86 164 231 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 87 166 234 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 88 168 237 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 89 170 240 rfl) rfl
  · exact row188_ok exact_chunk_7.2.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 90 172 243 rfl) rfl
  · exact row188_ok exact_chunk_8.2.1
      (a356056_certB 91 174 246 rfl) rfl
  · exact row188_ok exact_chunk_8.2.2.1
      (a356056_certB 92 176 248 rfl) rfl
  · exact row188_ok exact_chunk_8.2.2.2.1
      (a356056_certB 93 178 251 rfl) rfl
  · exact row188_ok exact_chunk_8.2.2.2.2.1
      (a356056_certB 94 179 253 rfl) rfl
  · exact row188_ok exact_chunk_8.2.2.2.2.2.1
      (a356056_certB 95 181 255 rfl) rfl
  · exact row188_ok exact_chunk_8.2.2.2.2.2.2.1
      (a356056_certB 96 183 258 rfl) rfl
  · exact row188_ok exact_chunk_8.2.2.2.2.2.2.2.1
      (a356056_certB 97 185 261 rfl) rfl
  · exact row188_ok exact_chunk_8.2.2.2.2.2.2.2.2.1
      (a356056_certB 98 187 264 rfl) rfl
  · exact row188_ok exact_chunk_8.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 99 189 267 rfl) rfl
  · exact row188_ok exact_chunk_8.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 100 191 270 rfl) rfl
  · exact row188_ok exact_chunk_9.2.1
      (a356056_certB 101 193 272 rfl) rfl
  · exact row188_ok exact_chunk_9.2.2.1
      (a356056_certB 102 195 275 rfl) rfl
  · exact row188_ok exact_chunk_9.2.2.2.1
      (a356056_certB 103 197 278 rfl) rfl
  · exact row188_ok exact_chunk_9.2.2.2.2.1
      (a356056_certB 104 199 281 rfl) rfl
  · exact row188_ok exact_chunk_9.2.2.2.2.2.1
      (a356056_certB 105 200 282 rfl) rfl
  · exact row188_ok exact_chunk_9.2.2.2.2.2.2.1
      (a356056_certB 106 202 285 rfl) rfl
  · exact row188_ok exact_chunk_9.2.2.2.2.2.2.2.1
      (a356056_certB 107 204 288 rfl) rfl
  · exact row188_ok exact_chunk_9.2.2.2.2.2.2.2.2.1
      (a356056_certB 108 206 291 rfl) rfl

private lemma base_188_part_4 (k : ℕ) (hlo : 109 ≤ k) (hhi : k ≤ 135) :
    (a356052 k = a356056 k ↔ k ∈ a356081Terms) ∧
    (-5 : ℤ) ≤ a356081Diff k ∧
    (a356081Diff k = -5 ↔ k = 47 ∨ k = 52 ∨ k = 53) := by
  have hk_cases :
      k = 109 ∨ k = 110 ∨ k = 111 ∨ k = 112 ∨ k = 113 ∨ k = 114 ∨ k = 115 ∨ k = 116 ∨
      k = 117 ∨ k = 118 ∨ k = 119 ∨ k = 120 ∨ k = 121 ∨ k = 122 ∨ k = 123 ∨ k = 124 ∨
      k = 125 ∨ k = 126 ∨ k = 127 ∨ k = 128 ∨ k = 129 ∨ k = 130 ∨ k = 131 ∨ k = 132 ∨
      k = 133 ∨ k = 134 ∨ k = 135 := by
    omega
  rcases hk_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row188_ok exact_chunk_9.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 109 208 294 rfl) rfl
  · exact row188_ok exact_chunk_9.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 110 210 296 rfl) rfl
  · exact row188_ok exact_chunk_9.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 111 212 299 rfl) rfl
  · exact row188_ok exact_chunk_10.2.1
      (a356056_certB 112 214 302 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.1
      (a356056_certB 113 216 305 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.1
      (a356056_certB 114 218 308 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.2.1
      (a356056_certB 115 220 311 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.2.2.1
      (a356056_certB 116 222 313 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.2.2.2.1
      (a356056_certB 117 223 315 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.2.2.2.2.1
      (a356056_certB 118 225 318 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.2.2.2.2.2.1
      (a356056_certB 119 227 321 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 120 229 323 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 121 231 326 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 122 233 329 rfl) rfl
  · exact row188_ok exact_chunk_10.2.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 123 235 332 rfl) rfl
  · exact row188_ok exact_chunk_11.2.1
      (a356056_certB 124 237 335 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.1
      (a356056_certB 125 239 337 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.2.1
      (a356056_certB 126 241 340 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.2.2.1
      (a356056_certB 127 243 343 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.2.2.2.1
      (a356056_certB 128 245 346 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.2.2.2.2.1
      (a356056_certB 129 246 347 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.2.2.2.2.2.1
      (a356056_certB 130 248 350 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.2.2.2.2.2.2.1
      (a356056_certB 131 250 353 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 132 252 356 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 133 254 359 rfl) rfl
  · exact row188_ok exact_chunk_11.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 134 256 362 rfl) rfl
  · exact row188_ok exact_chunk_12.2.1
      (a356056_certB 135 258 364 rfl) rfl

private lemma base_188_part_5 (k : ℕ) (hlo : 136 ≤ k) (hhi : k ≤ 162) :
    (a356052 k = a356056 k ↔ k ∈ a356081Terms) ∧
    (-5 : ℤ) ≤ a356081Diff k ∧
    (a356081Diff k = -5 ↔ k = 47 ∨ k = 52 ∨ k = 53) := by
  have hk_cases :
      k = 136 ∨ k = 137 ∨ k = 138 ∨ k = 139 ∨ k = 140 ∨ k = 141 ∨ k = 142 ∨ k = 143 ∨
      k = 144 ∨ k = 145 ∨ k = 146 ∨ k = 147 ∨ k = 148 ∨ k = 149 ∨ k = 150 ∨ k = 151 ∨
      k = 152 ∨ k = 153 ∨ k = 154 ∨ k = 155 ∨ k = 156 ∨ k = 157 ∨ k = 158 ∨ k = 159 ∨
      k = 160 ∨ k = 161 ∨ k = 162 := by
    omega
  rcases hk_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row188_ok exact_chunk_12.2.2.1
      (a356056_certB 136 260 367 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.1
      (a356056_certB 137 262 370 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.2.1
      (a356056_certB 138 264 373 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.2.2.1
      (a356056_certB 139 266 376 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.2.2.2.1
      (a356056_certB 140 267 377 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.2.2.2.2.1
      (a356056_certB 141 269 380 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.2.2.2.2.2.1
      (a356056_certB 142 271 383 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 143 273 386 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 144 275 388 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 145 277 391 rfl) rfl
  · exact row188_ok exact_chunk_12.2.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 146 279 394 rfl) rfl
  · exact row188_ok exact_chunk_13.2.1
      (a356056_certB 147 281 397 rfl) rfl
  · exact row188_ok exact_chunk_13.2.2.1
      (a356056_certB 148 283 400 rfl) rfl
  · exact row188_ok exact_chunk_13.2.2.2.1
      (a356056_certB 149 285 403 rfl) rfl
  · exact row188_ok exact_chunk_13.2.2.2.2.1
      (a356056_certB 150 287 405 rfl) rfl
  · exact row188_ok exact_chunk_13.2.2.2.2.2.1
      (a356056_certB 151 289 408 rfl) rfl
  · exact row188_ok exact_chunk_13.2.2.2.2.2.2.1
      (a356056_certB 152 290 410 rfl) rfl
  · exact row188_ok exact_chunk_13.2.2.2.2.2.2.2.1
      (a356056_certB 153 292 412 rfl) rfl
  · exact row188_ok exact_chunk_13.2.2.2.2.2.2.2.2.1
      (a356056_certB 154 294 415 rfl) rfl
  · exact row188_ok exact_chunk_13.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 155 296 418 rfl) rfl
  · exact row188_ok exact_chunk_13.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 156 298 421 rfl) rfl
  · exact row188_ok exact_chunk_14.2.1
      (a356056_certB 157 300 424 rfl) rfl
  · exact row188_ok exact_chunk_14.2.2.1
      (a356056_certB 158 302 427 rfl) rfl
  · exact row188_ok exact_chunk_14.2.2.2.1
      (a356056_certB 159 304 429 rfl) rfl
  · exact row188_ok exact_chunk_14.2.2.2.2.1
      (a356056_certB 160 306 432 rfl) rfl
  · exact row188_ok exact_chunk_14.2.2.2.2.2.1
      (a356056_certB 161 308 435 rfl) rfl
  · exact row188_ok exact_chunk_14.2.2.2.2.2.2.1
      (a356056_certB 162 310 438 rfl) rfl

private lemma base_188_part_6 (k : ℕ) (hlo : 163 ≤ k) (hhi : k ≤ 188) :
    (a356052 k = a356056 k ↔ k ∈ a356081Terms) ∧
    (-5 : ℤ) ≤ a356081Diff k ∧
    (a356081Diff k = -5 ↔ k = 47 ∨ k = 52 ∨ k = 53) := by
  have hk_cases :
      k = 163 ∨ k = 164 ∨ k = 165 ∨ k = 166 ∨ k = 167 ∨ k = 168 ∨ k = 169 ∨ k = 170 ∨
      k = 171 ∨ k = 172 ∨ k = 173 ∨ k = 174 ∨ k = 175 ∨ k = 176 ∨ k = 177 ∨ k = 178 ∨
      k = 179 ∨ k = 180 ∨ k = 181 ∨ k = 182 ∨ k = 183 ∨ k = 184 ∨ k = 185 ∨ k = 186 ∨
      k = 187 ∨ k = 188 := by
    omega
  rcases hk_cases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row188_ok exact_chunk_14.2.2.2.2.2.2.2.1
      (a356056_certB 163 312 441 rfl) rfl
  · exact row188_ok exact_chunk_14.2.2.2.2.2.2.2.2.1
      (a356056_certB 164 313 442 rfl) rfl
  · exact row188_ok exact_chunk_14.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 165 315 445 rfl) rfl
  · exact row188_ok exact_chunk_14.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 166 317 448 rfl) rfl
  · exact row188_ok exact_chunk_14.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 167 319 451 rfl) rfl
  · exact row188_ok exact_chunk_15.2.1
      (a356056_certB 168 321 453 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.1
      (a356056_certB 169 323 456 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.1
      (a356056_certB 170 325 459 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.1
      (a356056_certB 171 327 462 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.2.1
      (a356056_certB 172 329 465 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.2.2.1
      (a356056_certB 173 331 468 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.2.2.2.1
      (a356056_certB 174 333 470 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.2.2.2.2.1
      (a356056_certB 175 334 472 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 176 336 475 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 177 338 478 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 178 340 480 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.2.2.2.2.2.2.2.2.1
      (a356056_certB 179 342 483 rfl) rfl
  · exact row188_ok exact_chunk_15.2.2.2.2.2.2.2.2.2.2.2.2.2
      (a356056_certB 180 344 486 rfl) rfl
  · exact row188_ok exact_chunk_16.2.1
      (a356056_certB 181 346 489 rfl) rfl
  · exact row188_ok exact_chunk_16.2.2.1
      (a356056_certB 182 348 492 rfl) rfl
  · exact row188_ok exact_chunk_16.2.2.2.1
      (a356056_certB 183 350 494 rfl) rfl
  · exact row188_ok exact_chunk_16.2.2.2.2.1
      (a356056_certB 184 352 497 rfl) rfl
  · exact row188_ok exact_chunk_16.2.2.2.2.2.1
      (a356056_certB 185 354 500 rfl) rfl
  · exact row188_ok exact_chunk_16.2.2.2.2.2.2.1
      (a356056_certB 186 356 503 rfl) rfl
  · exact row188_ok exact_chunk_16.2.2.2.2.2.2.2.1
      (a356056_certB 187 357 504 rfl) rfl
  · exact row188_ok exact_chunk_16.2.2.2.2.2.2.2.2.1
      (a356056_certB 188 359 507 rfl) rfl

private lemma count_lb_189 : 189 ≤ countUpTo InA356052 509 :=
  le_of_eq exact_chunk_16.1.symm

private lemma pos_chunk_0 :
    229 ≤ countUpTo InA356052 610 ∧
    a356052 190 ≤ 511 ∧
    a356052 192 ≤ 514 ∧
    a356052 194 ≤ 520 ∧
    a356052 196 ≤ 526 ∧
    a356052 198 ≤ 530 ∧
    a356052 200 ≤ 535 ∧
    a356052 202 ≤ 541 ∧
    a356052 205 ≤ 547 ∧
    a356052 207 ≤ 555 ∧
    a356052 210 ≤ 560 ∧
    a356052 213 ≤ 568 ∧
    a356052 216 ≤ 576 ∧
    a356052 219 ≤ 585 ∧
    a356052 222 ≤ 593 ∧
    a356052 225 ≤ 601 ∧
    a356052 228 ≤ 608 := by
  have c189 : 189 ≤ countUpTo InA356052 509 := count_lb_189
  have c190 := stepLb c189 511 362 267 rfl rfl
  have c191 := stepLb c190 513 363 268 rfl rfl
  have c192 := stepLb c191 514 364 269 rfl rfl
  have c193 := stepLb c192 516 365 270 rfl rfl
  have c194 := stepLb c193 520 368 272 rfl rfl
  have c195 := stepLb c194 524 371 274 rfl rfl
  have c196 := stepLb c195 526 372 275 rfl rfl
  have c197 := stepLb c196 528 374 276 rfl rfl
  have c198 := stepLb c197 530 375 277 rfl rfl
  have c199 := stepLb c198 534 378 279 rfl rfl
  have c200 := stepLb c199 535 379 280 rfl rfl
  have c201 := stepLb c200 537 380 281 rfl rfl
  have c202 := stepLb c201 541 383 283 rfl rfl
  have c203 := stepLb c202 543 384 284 rfl rfl
  have c204 := stepLb c203 545 386 285 rfl rfl
  have c205 := stepLb c204 547 387 286 rfl rfl
  have c206 := stepLb c205 551 390 288 rfl rfl
  have c207 := stepLb c206 555 393 290 rfl rfl
  have c208 := stepLb c207 557 394 291 rfl rfl
  have c209 := stepLb c208 558 395 292 rfl rfl
  have c210 := stepLb c209 560 396 293 rfl rfl
  have c211 := stepLb c210 562 398 294 rfl rfl
  have c212 := stepLb c211 564 399 295 rfl rfl
  have c213 := stepLb c212 568 402 297 rfl rfl
  have c214 := stepLb c213 572 405 299 rfl rfl
  have c215 := stepLb c214 574 406 300 rfl rfl
  have c216 := stepLb c215 576 408 301 rfl rfl
  have c217 := stepLb c216 578 409 302 rfl rfl
  have c218 := stepLb c217 581 411 304 rfl rfl
  have c219 := stepLb c218 585 414 306 rfl rfl
  have c220 := stepLb c219 589 417 308 rfl rfl
  have c221 := stepLb c220 591 418 309 rfl rfl
  have c222 := stepLb c221 593 420 310 rfl rfl
  have c223 := stepLb c222 595 421 311 rfl rfl
  have c224 := stepLb c223 599 424 313 rfl rfl
  have c225 := stepLb c224 601 425 314 rfl rfl
  have c226 := stepLb c225 602 426 315 rfl rfl
  have c227 := stepLb c226 606 429 317 rfl rfl
  have c228 := stepLb c227 608 430 318 rfl rfl
  have c229 := stepLb c228 610 432 319 rfl rfl
  exact ⟨c229,
    (a356052_le_iff_count (by omega)).mpr c190,
    (a356052_le_iff_count (by omega)).mpr c192,
    (a356052_le_iff_count (by omega)).mpr c194,
    (a356052_le_iff_count (by omega)).mpr c196,
    (a356052_le_iff_count (by omega)).mpr c198,
    (a356052_le_iff_count (by omega)).mpr c200,
    (a356052_le_iff_count (by omega)).mpr c202,
    (a356052_le_iff_count (by omega)).mpr c205,
    (a356052_le_iff_count (by omega)).mpr c207,
    (a356052_le_iff_count (by omega)).mpr c210,
    (a356052_le_iff_count (by omega)).mpr c213,
    (a356052_le_iff_count (by omega)).mpr c216,
    (a356052_le_iff_count (by omega)).mpr c219,
    (a356052_le_iff_count (by omega)).mpr c222,
    (a356052_le_iff_count (by omega)).mpr c225,
    (a356052_le_iff_count (by omega)).mpr c228⟩

private lemma pos_chunk_1 :
    269 ≤ countUpTo InA356052 717 ∧
    a356052 232 ≤ 618 ∧
    a356052 237 ≤ 629 ∧
    a356052 240 ≤ 639 ∧
    a356052 243 ≤ 650 ∧
    a356052 245 ≤ 656 ∧
    a356052 246 ≤ 660 ∧
    a356052 248 ≤ 666 ∧
    a356052 250 ≤ 671 ∧
    a356052 253 ≤ 677 ∧
    a356052 256 ≤ 685 ∧
    a356052 259 ≤ 692 ∧
    a356052 262 ≤ 700 ∧
    a356052 265 ≤ 708 ∧
    a356052 269 ≤ 717 := by
  have c229 : 229 ≤ countUpTo InA356052 610 := pos_chunk_0.1
  have c230 := stepLb c229 612 433 320 rfl rfl
  have c231 := stepLb c230 616 436 322 rfl rfl
  have c232 := stepLb c231 618 437 323 rfl rfl
  have c233 := stepLb c232 620 439 324 rfl rfl
  have c234 := stepLb c233 622 440 325 rfl rfl
  have c235 := stepLb c234 625 442 327 rfl rfl
  have c236 := stepLb c235 627 444 328 rfl rfl
  have c237 := stepLb c236 629 445 329 rfl rfl
  have c238 := stepLb c237 633 448 331 rfl rfl
  have c239 := stepLb c238 637 451 333 rfl rfl
  have c240 := stepLb c239 639 452 334 rfl rfl
  have c241 := stepLb c240 643 455 336 rfl rfl
  have c242 := stepLb c241 647 458 338 rfl rfl
  have c243 := stepLb c242 650 460 340 rfl rfl
  have c244 := stepLb c243 654 463 342 rfl rfl
  have c245 := stepLb c244 656 464 343 rfl rfl
  have c246 := stepLb c245 660 467 345 rfl rfl
  have c247 := stepLb c246 664 470 347 rfl rfl
  have c248 := stepLb c247 666 471 348 rfl rfl
  have c249 := stepLb c248 668 473 349 rfl rfl
  have c250 := stepLb c249 671 475 351 rfl rfl
  have c251 := stepLb c250 673 476 352 rfl rfl
  have c252 := stepLb c251 675 478 353 rfl rfl
  have c253 := stepLb c252 677 479 354 rfl rfl
  have c254 := stepLb c253 681 482 356 rfl rfl
  have c255 := stepLb c254 683 483 357 rfl rfl
  have c256 := stepLb c255 685 485 358 rfl rfl
  have c257 := stepLb c256 687 486 359 rfl rfl
  have c258 := stepLb c257 691 489 361 rfl rfl
  have c259 := stepLb c258 692 490 362 rfl rfl
  have c260 := stepLb c259 694 491 363 rfl rfl
  have c261 := stepLb c260 698 494 365 rfl rfl
  have c262 := stepLb c261 700 495 366 rfl rfl
  have c263 := stepLb c262 702 497 367 rfl rfl
  have c264 := stepLb c263 704 498 368 rfl rfl
  have c265 := stepLb c264 708 501 370 rfl rfl
  have c266 := stepLb c265 712 504 372 rfl rfl
  have c267 := stepLb c266 714 505 373 rfl rfl
  have c268 := stepLb c267 715 506 374 rfl rfl
  have c269 := stepLb c268 717 507 375 rfl rfl
  exact ⟨c269,
    (a356052_le_iff_count (by omega)).mpr c232,
    (a356052_le_iff_count (by omega)).mpr c237,
    (a356052_le_iff_count (by omega)).mpr c240,
    (a356052_le_iff_count (by omega)).mpr c243,
    (a356052_le_iff_count (by omega)).mpr c245,
    (a356052_le_iff_count (by omega)).mpr c246,
    (a356052_le_iff_count (by omega)).mpr c248,
    (a356052_le_iff_count (by omega)).mpr c250,
    (a356052_le_iff_count (by omega)).mpr c253,
    (a356052_le_iff_count (by omega)).mpr c256,
    (a356052_le_iff_count (by omega)).mpr c259,
    (a356052_le_iff_count (by omega)).mpr c262,
    (a356052_le_iff_count (by omega)).mpr c265,
    (a356052_le_iff_count (by omega)).mpr c269⟩

private lemma pos_chunk_2 :
    309 ≤ countUpTo InA356052 825 ∧
    a356052 272 ≤ 725 ∧
    a356052 277 ≤ 736 ∧
    a356052 282 ≤ 750 ∧
    a356052 287 ≤ 763 ∧
    a356052 292 ≤ 777 ∧
    a356052 298 ≤ 790 ∧
    a356052 303 ≤ 807 ∧
    a356052 306 ≤ 817 := by
  have c269 : 269 ≤ countUpTo InA356052 717 := pos_chunk_1.1
  have c270 := stepLb c269 719 509 376 rfl rfl
  have c271 := stepLb c270 721 510 377 rfl rfl
  have c272 := stepLb c271 725 513 379 rfl rfl
  have c273 := stepLb c272 729 516 381 rfl rfl
  have c274 := stepLb c273 731 517 382 rfl rfl
  have c275 := stepLb c274 733 519 383 rfl rfl
  have c276 := stepLb c275 735 520 384 rfl rfl
  have c277 := stepLb c276 736 521 385 rfl rfl
  have c278 := stepLb c277 738 522 386 rfl rfl
  have c279 := stepLb c278 742 525 388 rfl rfl
  have c280 := stepLb c279 746 528 390 rfl rfl
  have c281 := stepLb c280 748 529 391 rfl rfl
  have c282 := stepLb c281 750 531 392 rfl rfl
  have c283 := stepLb c282 752 532 393 rfl rfl
  have c284 := stepLb c283 756 535 395 rfl rfl
  have c285 := stepLb c284 758 536 396 rfl rfl
  have c286 := stepLb c285 759 537 397 rfl rfl
  have c287 := stepLb c286 763 540 399 rfl rfl
  have c288 := stepLb c287 765 541 400 rfl rfl
  have c289 := stepLb c288 767 543 401 rfl rfl
  have c290 := stepLb c289 769 544 402 rfl rfl
  have c291 := stepLb c290 773 547 404 rfl rfl
  have c292 := stepLb c291 777 550 406 rfl rfl
  have c293 := stepLb c292 779 551 407 rfl rfl
  have c294 := stepLb c293 780 552 408 rfl rfl
  have c295 := stepLb c294 782 553 409 rfl rfl
  have c296 := stepLb c295 784 555 410 rfl rfl
  have c297 := stepLb c296 786 556 411 rfl rfl
  have c298 := stepLb c297 790 559 413 rfl rfl
  have c299 := stepLb c298 794 562 415 rfl rfl
  have c300 := stepLb c299 796 563 416 rfl rfl
  have c301 := stepLb c300 800 566 418 rfl rfl
  have c302 := stepLb c301 803 568 420 rfl rfl
  have c303 := stepLb c302 807 571 422 rfl rfl
  have c304 := stepLb c303 811 574 424 rfl rfl
  have c305 := stepLb c304 813 575 425 rfl rfl
  have c306 := stepLb c305 817 578 427 rfl rfl
  have c307 := stepLb c306 821 581 429 rfl rfl
  have c308 := stepLb c307 823 582 430 rfl rfl
  have c309 := stepLb c308 825 584 431 rfl rfl
  exact ⟨c309,
    (a356052_le_iff_count (by omega)).mpr c272,
    (a356052_le_iff_count (by omega)).mpr c277,
    (a356052_le_iff_count (by omega)).mpr c282,
    (a356052_le_iff_count (by omega)).mpr c287,
    (a356052_le_iff_count (by omega)).mpr c292,
    (a356052_le_iff_count (by omega)).mpr c298,
    (a356052_le_iff_count (by omega)).mpr c303,
    (a356052_le_iff_count (by omega)).mpr c306⟩

private lemma pos_chunk_3 :
    349 ≤ countUpTo InA356052 930 ∧
    a356052 310 ≤ 828 ∧
    a356052 315 ≤ 840 ∧
    a356052 320 ≤ 851 ∧
    a356052 325 ≤ 865 ∧
    a356052 329 ≤ 878 ∧
    a356052 333 ≤ 890 ∧
    a356052 337 ≤ 899 ∧
    a356052 342 ≤ 913 ∧
    a356052 348 ≤ 926 := by
  have c309 : 309 ≤ countUpTo InA356052 825 := pos_chunk_2.1
  have c310 := stepLb c309 828 586 433 rfl rfl
  have c311 := stepLb c310 830 587 434 rfl rfl
  have c312 := stepLb c311 832 589 435 rfl rfl
  have c313 := stepLb c312 834 590 436 rfl rfl
  have c314 := stepLb c313 838 593 438 rfl rfl
  have c315 := stepLb c314 840 594 439 rfl rfl
  have c316 := stepLb c315 842 596 440 rfl rfl
  have c317 := stepLb c316 844 597 441 rfl rfl
  have c318 := stepLb c317 847 599 443 rfl rfl
  have c319 := stepLb c318 849 601 444 rfl rfl
  have c320 := stepLb c319 851 602 445 rfl rfl
  have c321 := stepLb c320 855 605 447 rfl rfl
  have c322 := stepLb c321 857 606 448 rfl rfl
  have c323 := stepLb c322 859 608 449 rfl rfl
  have c324 := stepLb c323 861 609 450 rfl rfl
  have c325 := stepLb c324 865 612 452 rfl rfl
  have c326 := stepLb c325 869 615 454 rfl rfl
  have c327 := stepLb c326 872 617 456 rfl rfl
  have c328 := stepLb c327 876 620 458 rfl rfl
  have c329 := stepLb c328 878 621 459 rfl rfl
  have c330 := stepLb c329 882 624 461 rfl rfl
  have c331 := stepLb c330 886 627 463 rfl rfl
  have c332 := stepLb c331 888 628 464 rfl rfl
  have c333 := stepLb c332 890 630 465 rfl rfl
  have c334 := stepLb c333 892 631 466 rfl rfl
  have c335 := stepLb c334 893 632 467 rfl rfl
  have c336 := stepLb c335 895 633 468 rfl rfl
  have c337 := stepLb c336 899 636 470 rfl rfl
  have c338 := stepLb c337 903 639 472 rfl rfl
  have c339 := stepLb c338 905 640 473 rfl rfl
  have c340 := stepLb c339 907 642 474 rfl rfl
  have c341 := stepLb c340 909 643 475 rfl rfl
  have c342 := stepLb c341 913 646 477 rfl rfl
  have c343 := stepLb c342 914 647 478 rfl rfl
  have c344 := stepLb c343 916 648 479 rfl rfl
  have c345 := stepLb c344 920 651 481 rfl rfl
  have c346 := stepLb c345 922 652 482 rfl rfl
  have c347 := stepLb c346 924 654 483 rfl rfl
  have c348 := stepLb c347 926 655 484 rfl rfl
  have c349 := stepLb c348 930 658 486 rfl rfl
  exact ⟨c349,
    (a356052_le_iff_count (by omega)).mpr c310,
    (a356052_le_iff_count (by omega)).mpr c315,
    (a356052_le_iff_count (by omega)).mpr c320,
    (a356052_le_iff_count (by omega)).mpr c325,
    (a356052_le_iff_count (by omega)).mpr c329,
    (a356052_le_iff_count (by omega)).mpr c333,
    (a356052_le_iff_count (by omega)).mpr c337,
    (a356052_le_iff_count (by omega)).mpr c342,
    (a356052_le_iff_count (by omega)).mpr c348⟩

private lemma pos_chunk_4 :
    389 ≤ countUpTo InA356052 1043 ∧
    a356052 355 ≤ 943 ∧
    a356052 360 ≤ 960 ∧
    a356052 365 ≤ 974 ∧
    a356052 370 ≤ 987 ∧
    a356052 376 ≤ 1001 ∧
    a356052 382 ≤ 1018 ∧
    a356052 387 ≤ 1035 := by
  have c349 : 349 ≤ countUpTo InA356052 930 := pos_chunk_3.1
  have c350 := stepLb c349 934 661 488 rfl rfl
  have c351 := stepLb c350 936 662 489 rfl rfl
  have c352 := stepLb c351 937 663 490 rfl rfl
  have c353 := stepLb c352 939 664 491 rfl rfl
  have c354 := stepLb c353 941 666 492 rfl rfl
  have c355 := stepLb c354 943 667 493 rfl rfl
  have c356 := stepLb c355 947 670 495 rfl rfl
  have c357 := stepLb c356 951 673 497 rfl rfl
  have c358 := stepLb c357 953 674 498 rfl rfl
  have c359 := stepLb c358 957 677 500 rfl rfl
  have c360 := stepLb c359 960 679 502 rfl rfl
  have c361 := stepLb c360 964 682 504 rfl rfl
  have c362 := stepLb c361 968 685 506 rfl rfl
  have c363 := stepLb c362 970 686 507 rfl rfl
  have c364 := stepLb c363 972 688 508 rfl rfl
  have c365 := stepLb c364 974 689 509 rfl rfl
  have c366 := stepLb c365 978 692 511 rfl rfl
  have c367 := stepLb c366 980 693 512 rfl rfl
  have c368 := stepLb c367 981 694 513 rfl rfl
  have c369 := stepLb c368 985 697 515 rfl rfl
  have c370 := stepLb c369 987 698 516 rfl rfl
  have c371 := stepLb c370 989 700 517 rfl rfl
  have c372 := stepLb c371 991 701 518 rfl rfl
  have c373 := stepLb c372 995 704 520 rfl rfl
  have c374 := stepLb c373 997 705 521 rfl rfl
  have c375 := stepLb c374 999 707 522 rfl rfl
  have c376 := stepLb c375 1001 708 523 rfl rfl
  have c377 := stepLb c376 1004 710 525 rfl rfl
  have c378 := stepLb c377 1006 712 526 rfl rfl
  have c379 := stepLb c378 1008 713 527 rfl rfl
  have c380 := stepLb c379 1012 716 529 rfl rfl
  have c381 := stepLb c380 1016 719 531 rfl rfl
  have c382 := stepLb c381 1018 720 532 rfl rfl
  have c383 := stepLb c382 1022 723 534 rfl rfl
  have c384 := stepLb c383 1026 726 536 rfl rfl
  have c385 := stepLb c384 1029 728 538 rfl rfl
  have c386 := stepLb c385 1033 731 540 rfl rfl
  have c387 := stepLb c386 1035 732 541 rfl rfl
  have c388 := stepLb c387 1039 735 543 rfl rfl
  have c389 := stepLb c388 1043 738 545 rfl rfl
  exact ⟨c389,
    (a356052_le_iff_count (by omega)).mpr c355,
    (a356052_le_iff_count (by omega)).mpr c360,
    (a356052_le_iff_count (by omega)).mpr c365,
    (a356052_le_iff_count (by omega)).mpr c370,
    (a356052_le_iff_count (by omega)).mpr c376,
    (a356052_le_iff_count (by omega)).mpr c382,
    (a356052_le_iff_count (by omega)).mpr c387⟩

private lemma pos_chunk_5 :
    429 ≤ countUpTo InA356052 1144 ∧
    a356052 391 ≤ 1047 ∧
    a356052 394 ≤ 1056 ∧
    a356052 398 ≤ 1066 ∧
    a356052 402 ≤ 1077 ∧
    a356052 406 ≤ 1087 ∧
    a356052 412 ≤ 1100 ∧
    a356052 418 ≤ 1115 ∧
    a356052 424 ≤ 1131 := by
  have c389 : 389 ≤ countUpTo InA356052 1043 := pos_chunk_4.1
  have c390 := stepLb c389 1045 739 546 rfl rfl
  have c391 := stepLb c390 1047 741 547 rfl rfl
  have c392 := stepLb c391 1050 743 549 rfl rfl
  have c393 := stepLb c392 1052 744 550 rfl rfl
  have c394 := stepLb c393 1056 747 552 rfl rfl
  have c395 := stepLb c394 1060 750 554 rfl rfl
  have c396 := stepLb c395 1062 751 555 rfl rfl
  have c397 := stepLb c396 1064 753 556 rfl rfl
  have c398 := stepLb c397 1066 754 557 rfl rfl
  have c399 := stepLb c398 1070 757 559 rfl rfl
  have c400 := stepLb c399 1071 758 560 rfl rfl
  have c401 := stepLb c400 1073 759 561 rfl rfl
  have c402 := stepLb c401 1077 762 563 rfl rfl
  have c403 := stepLb c402 1079 763 564 rfl rfl
  have c404 := stepLb c403 1081 765 565 rfl rfl
  have c405 := stepLb c404 1083 766 566 rfl rfl
  have c406 := stepLb c405 1087 769 568 rfl rfl
  have c407 := stepLb c406 1091 772 570 rfl rfl
  have c408 := stepLb c407 1093 773 571 rfl rfl
  have c409 := stepLb c408 1094 774 572 rfl rfl
  have c410 := stepLb c409 1096 775 573 rfl rfl
  have c411 := stepLb c410 1098 777 574 rfl rfl
  have c412 := stepLb c411 1100 778 575 rfl rfl
  have c413 := stepLb c412 1104 781 577 rfl rfl
  have c414 := stepLb c413 1108 784 579 rfl rfl
  have c415 := stepLb c414 1110 785 580 rfl rfl
  have c416 := stepLb c415 1112 787 581 rfl rfl
  have c417 := stepLb c416 1114 788 582 rfl rfl
  have c418 := stepLb c417 1115 789 583 rfl rfl
  have c419 := stepLb c418 1117 790 584 rfl rfl
  have c420 := stepLb c419 1121 793 586 rfl rfl
  have c421 := stepLb c420 1125 796 588 rfl rfl
  have c422 := stepLb c421 1127 797 589 rfl rfl
  have c423 := stepLb c422 1129 799 590 rfl rfl
  have c424 := stepLb c423 1131 800 591 rfl rfl
  have c425 := stepLb c424 1135 803 593 rfl rfl
  have c426 := stepLb c425 1137 804 594 rfl rfl
  have c427 := stepLb c426 1138 805 595 rfl rfl
  have c428 := stepLb c427 1142 808 597 rfl rfl
  have c429 := stepLb c428 1144 809 598 rfl rfl
  exact ⟨c429,
    (a356052_le_iff_count (by omega)).mpr c391,
    (a356052_le_iff_count (by omega)).mpr c394,
    (a356052_le_iff_count (by omega)).mpr c398,
    (a356052_le_iff_count (by omega)).mpr c402,
    (a356052_le_iff_count (by omega)).mpr c406,
    (a356052_le_iff_count (by omega)).mpr c412,
    (a356052_le_iff_count (by omega)).mpr c418,
    (a356052_le_iff_count (by omega)).mpr c424⟩

private lemma pos_chunk_6 :
    469 ≤ countUpTo InA356052 1257 ∧
    a356052 431 ≤ 1148 ∧
    a356052 437 ≤ 1165 ∧
    a356052 442 ≤ 1182 ∧
    a356052 446 ≤ 1196 ∧
    a356052 450 ≤ 1207 ∧
    a356052 455 ≤ 1219 ∧
    a356052 460 ≤ 1230 ∧
    a356052 465 ≤ 1244 ∧
    a356052 469 ≤ 1257 := by
  have c429 : 429 ≤ countUpTo InA356052 1144 := pos_chunk_5.1
  have c430 := stepLb c429 1146 811 599 rfl rfl
  have c431 := stepLb c430 1148 812 600 rfl rfl
  have c432 := stepLb c431 1152 815 602 rfl rfl
  have c433 := stepLb c432 1156 818 604 rfl rfl
  have c434 := stepLb c433 1158 819 605 rfl rfl
  have c435 := stepLb c434 1161 821 607 rfl rfl
  have c436 := stepLb c435 1163 823 608 rfl rfl
  have c437 := stepLb c436 1165 824 609 rfl rfl
  have c438 := stepLb c437 1169 827 611 rfl rfl
  have c439 := stepLb c438 1173 830 613 rfl rfl
  have c440 := stepLb c439 1175 831 614 rfl rfl
  have c441 := stepLb c440 1179 834 616 rfl rfl
  have c442 := stepLb c441 1182 836 618 rfl rfl
  have c443 := stepLb c442 1186 839 620 rfl rfl
  have c444 := stepLb c443 1190 842 622 rfl rfl
  have c445 := stepLb c444 1192 843 623 rfl rfl
  have c446 := stepLb c445 1196 846 625 rfl rfl
  have c447 := stepLb c446 1200 849 627 rfl rfl
  have c448 := stepLb c447 1202 850 628 rfl rfl
  have c449 := stepLb c448 1204 852 629 rfl rfl
  have c450 := stepLb c449 1207 854 631 rfl rfl
  have c451 := stepLb c450 1209 855 632 rfl rfl
  have c452 := stepLb c451 1211 857 633 rfl rfl
  have c453 := stepLb c452 1213 858 634 rfl rfl
  have c454 := stepLb c453 1217 861 636 rfl rfl
  have c455 := stepLb c454 1219 862 637 rfl rfl
  have c456 := stepLb c455 1221 864 638 rfl rfl
  have c457 := stepLb c456 1223 865 639 rfl rfl
  have c458 := stepLb c457 1227 868 641 rfl rfl
  have c459 := stepLb c458 1228 869 642 rfl rfl
  have c460 := stepLb c459 1230 870 643 rfl rfl
  have c461 := stepLb c460 1234 873 645 rfl rfl
  have c462 := stepLb c461 1236 874 646 rfl rfl
  have c463 := stepLb c462 1238 876 647 rfl rfl
  have c464 := stepLb c463 1240 877 648 rfl rfl
  have c465 := stepLb c464 1244 880 650 rfl rfl
  have c466 := stepLb c465 1248 883 652 rfl rfl
  have c467 := stepLb c466 1251 885 654 rfl rfl
  have c468 := stepLb c467 1255 888 656 rfl rfl
  have c469 := stepLb c468 1257 889 657 rfl rfl
  exact ⟨c469,
    (a356052_le_iff_count (by omega)).mpr c431,
    (a356052_le_iff_count (by omega)).mpr c437,
    (a356052_le_iff_count (by omega)).mpr c442,
    (a356052_le_iff_count (by omega)).mpr c446,
    (a356052_le_iff_count (by omega)).mpr c450,
    (a356052_le_iff_count (by omega)).mpr c455,
    (a356052_le_iff_count (by omega)).mpr c460,
    (a356052_le_iff_count (by omega)).mpr c465,
    (a356052_le_iff_count (by omega)).mpr c469⟩

private lemma pos_chunk_7 :
    509 ≤ countUpTo InA356052 1364 ∧
    a356052 473 ≤ 1269 ∧
    a356052 477 ≤ 1278 ∧
    a356052 481 ≤ 1288 ∧
    a356052 486 ≤ 1301 ∧
    a356052 492 ≤ 1316 ∧
    a356052 498 ≤ 1332 ∧
    a356052 503 ≤ 1349 ∧
    a356052 508 ≤ 1361 := by
  have c469 : 469 ≤ countUpTo InA356052 1257 := pos_chunk_6.1
  have c470 := stepLb c469 1261 892 659 rfl rfl
  have c471 := stepLb c470 1265 895 661 rfl rfl
  have c472 := stepLb c471 1267 896 662 rfl rfl
  have c473 := stepLb c472 1269 898 663 rfl rfl
  have c474 := stepLb c473 1271 899 664 rfl rfl
  have c475 := stepLb c474 1272 900 665 rfl rfl
  have c476 := stepLb c475 1274 901 666 rfl rfl
  have c477 := stepLb c476 1278 904 668 rfl rfl
  have c478 := stepLb c477 1282 907 670 rfl rfl
  have c479 := stepLb c478 1284 908 671 rfl rfl
  have c480 := stepLb c479 1286 910 672 rfl rfl
  have c481 := stepLb c480 1288 911 673 rfl rfl
  have c482 := stepLb c481 1292 914 675 rfl rfl
  have c483 := stepLb c482 1294 915 676 rfl rfl
  have c484 := stepLb c483 1295 916 677 rfl rfl
  have c485 := stepLb c484 1299 919 679 rfl rfl
  have c486 := stepLb c485 1301 920 680 rfl rfl
  have c487 := stepLb c486 1303 922 681 rfl rfl
  have c488 := stepLb c487 1305 923 682 rfl rfl
  have c489 := stepLb c488 1309 926 684 rfl rfl
  have c490 := stepLb c489 1313 929 686 rfl rfl
  have c491 := stepLb c490 1315 930 687 rfl rfl
  have c492 := stepLb c491 1316 931 688 rfl rfl
  have c493 := stepLb c492 1318 932 689 rfl rfl
  have c494 := stepLb c493 1320 934 690 rfl rfl
  have c495 := stepLb c494 1322 935 691 rfl rfl
  have c496 := stepLb c495 1326 938 693 rfl rfl
  have c497 := stepLb c496 1330 941 695 rfl rfl
  have c498 := stepLb c497 1332 942 696 rfl rfl
  have c499 := stepLb c498 1336 945 698 rfl rfl
  have c500 := stepLb c499 1339 947 700 rfl rfl
  have c501 := stepLb c500 1343 950 702 rfl rfl
  have c502 := stepLb c501 1347 953 704 rfl rfl
  have c503 := stepLb c502 1349 954 705 rfl rfl
  have c504 := stepLb c503 1351 956 706 rfl rfl
  have c505 := stepLb c504 1353 957 707 rfl rfl
  have c506 := stepLb c505 1357 960 709 rfl rfl
  have c507 := stepLb c506 1359 961 710 rfl rfl
  have c508 := stepLb c507 1361 963 711 rfl rfl
  have c509 := stepLb c508 1364 965 713 rfl rfl
  exact ⟨c509,
    (a356052_le_iff_count (by omega)).mpr c473,
    (a356052_le_iff_count (by omega)).mpr c477,
    (a356052_le_iff_count (by omega)).mpr c481,
    (a356052_le_iff_count (by omega)).mpr c486,
    (a356052_le_iff_count (by omega)).mpr c492,
    (a356052_le_iff_count (by omega)).mpr c498,
    (a356052_le_iff_count (by omega)).mpr c503,
    (a356052_le_iff_count (by omega)).mpr c508⟩

private lemma pos_chunk_8 :
    549 ≤ countUpTo InA356052 1470 ∧
    a356052 514 ≤ 1376 ∧
    a356052 520 ≤ 1391 ∧
    a356052 526 ≤ 1408 ∧
    a356052 531 ≤ 1424 ∧
    a356052 536 ≤ 1435 ∧
    a356052 542 ≤ 1450 ∧
    a356052 548 ≤ 1466 := by
  have c509 : 509 ≤ countUpTo InA356052 1364 := pos_chunk_7.1
  have c510 := stepLb c509 1366 966 714 rfl rfl
  have c511 := stepLb c510 1368 968 715 rfl rfl
  have c512 := stepLb c511 1370 969 716 rfl rfl
  have c513 := stepLb c512 1374 972 718 rfl rfl
  have c514 := stepLb c513 1376 973 719 rfl rfl
  have c515 := stepLb c514 1378 975 720 rfl rfl
  have c516 := stepLb c515 1380 976 721 rfl rfl
  have c517 := stepLb c516 1383 978 723 rfl rfl
  have c518 := stepLb c517 1385 980 724 rfl rfl
  have c519 := stepLb c518 1387 981 725 rfl rfl
  have c520 := stepLb c519 1391 984 727 rfl rfl
  have c521 := stepLb c520 1393 985 728 rfl rfl
  have c522 := stepLb c521 1395 987 729 rfl rfl
  have c523 := stepLb c522 1397 988 730 rfl rfl
  have c524 := stepLb c523 1401 991 732 rfl rfl
  have c525 := stepLb c524 1405 994 734 rfl rfl
  have c526 := stepLb c525 1408 996 736 rfl rfl
  have c527 := stepLb c526 1412 999 738 rfl rfl
  have c528 := stepLb c527 1414 1000 739 rfl rfl
  have c529 := stepLb c528 1418 1003 741 rfl rfl
  have c530 := stepLb c529 1422 1006 743 rfl rfl
  have c531 := stepLb c530 1424 1007 744 rfl rfl
  have c532 := stepLb c531 1426 1009 745 rfl rfl
  have c533 := stepLb c532 1428 1010 746 rfl rfl
  have c534 := stepLb c533 1429 1011 747 rfl rfl
  have c535 := stepLb c534 1431 1012 748 rfl rfl
  have c536 := stepLb c535 1435 1015 750 rfl rfl
  have c537 := stepLb c536 1439 1018 752 rfl rfl
  have c538 := stepLb c537 1441 1019 753 rfl rfl
  have c539 := stepLb c538 1443 1021 754 rfl rfl
  have c540 := stepLb c539 1445 1022 755 rfl rfl
  have c541 := stepLb c540 1449 1025 757 rfl rfl
  have c542 := stepLb c541 1450 1026 758 rfl rfl
  have c543 := stepLb c542 1452 1027 759 rfl rfl
  have c544 := stepLb c543 1456 1030 761 rfl rfl
  have c545 := stepLb c544 1458 1031 762 rfl rfl
  have c546 := stepLb c545 1460 1033 763 rfl rfl
  have c547 := stepLb c546 1462 1034 764 rfl rfl
  have c548 := stepLb c547 1466 1037 766 rfl rfl
  have c549 := stepLb c548 1470 1040 768 rfl rfl
  exact ⟨c549,
    (a356052_le_iff_count (by omega)).mpr c514,
    (a356052_le_iff_count (by omega)).mpr c520,
    (a356052_le_iff_count (by omega)).mpr c526,
    (a356052_le_iff_count (by omega)).mpr c531,
    (a356052_le_iff_count (by omega)).mpr c536,
    (a356052_le_iff_count (by omega)).mpr c542,
    (a356052_le_iff_count (by omega)).mpr c548⟩

private lemma pos_chunk_9 :
    589 ≤ countUpTo InA356052 1579 ∧
    a356052 555 ≤ 1483 ∧
    a356052 561 ≤ 1500 ∧
    a356052 568 ≤ 1517 ∧
    a356052 576 ≤ 1537 ∧
    a356052 583 ≤ 1558 ∧
    a356052 588 ≤ 1575 := by
  have c549 : 549 ≤ countUpTo InA356052 1470 := pos_chunk_8.1
  have c550 := stepLb c549 1472 1041 769 rfl rfl
  have c551 := stepLb c550 1473 1042 770 rfl rfl
  have c552 := stepLb c551 1475 1043 771 rfl rfl
  have c553 := stepLb c552 1477 1045 772 rfl rfl
  have c554 := stepLb c553 1479 1046 773 rfl rfl
  have c555 := stepLb c554 1483 1049 775 rfl rfl
  have c556 := stepLb c555 1487 1052 777 rfl rfl
  have c557 := stepLb c556 1489 1053 778 rfl rfl
  have c558 := stepLb c557 1491 1055 779 rfl rfl
  have c559 := stepLb c558 1493 1056 780 rfl rfl
  have c560 := stepLb c559 1496 1058 782 rfl rfl
  have c561 := stepLb c560 1500 1061 784 rfl rfl
  have c562 := stepLb c561 1504 1064 786 rfl rfl
  have c563 := stepLb c562 1506 1065 787 rfl rfl
  have c564 := stepLb c563 1508 1067 788 rfl rfl
  have c565 := stepLb c564 1510 1068 789 rfl rfl
  have c566 := stepLb c565 1514 1071 791 rfl rfl
  have c567 := stepLb c566 1516 1072 792 rfl rfl
  have c568 := stepLb c567 1517 1073 793 rfl rfl
  have c569 := stepLb c568 1521 1076 795 rfl rfl
  have c570 := stepLb c569 1523 1077 796 rfl rfl
  have c571 := stepLb c570 1525 1079 797 rfl rfl
  have c572 := stepLb c571 1527 1080 798 rfl rfl
  have c573 := stepLb c572 1531 1083 800 rfl rfl
  have c574 := stepLb c573 1533 1084 801 rfl rfl
  have c575 := stepLb c574 1535 1086 802 rfl rfl
  have c576 := stepLb c575 1537 1087 803 rfl rfl
  have c577 := stepLb c576 1540 1089 805 rfl rfl
  have c578 := stepLb c577 1542 1091 806 rfl rfl
  have c579 := stepLb c578 1544 1092 807 rfl rfl
  have c580 := stepLb c579 1548 1095 809 rfl rfl
  have c581 := stepLb c580 1552 1098 811 rfl rfl
  have c582 := stepLb c581 1554 1099 812 rfl rfl
  have c583 := stepLb c582 1558 1102 814 rfl rfl
  have c584 := stepLb c583 1561 1104 816 rfl rfl
  have c585 := stepLb c584 1565 1107 818 rfl rfl
  have c586 := stepLb c585 1569 1110 820 rfl rfl
  have c587 := stepLb c586 1571 1111 821 rfl rfl
  have c588 := stepLb c587 1575 1114 823 rfl rfl
  have c589 := stepLb c588 1579 1117 825 rfl rfl
  exact ⟨c589,
    (a356052_le_iff_count (by omega)).mpr c555,
    (a356052_le_iff_count (by omega)).mpr c561,
    (a356052_le_iff_count (by omega)).mpr c568,
    (a356052_le_iff_count (by omega)).mpr c576,
    (a356052_le_iff_count (by omega)).mpr c583,
    (a356052_le_iff_count (by omega)).mpr c588⟩

private lemma pos_chunk_10 :
    629 ≤ countUpTo InA356052 1680 ∧
    a356052 595 ≤ 1592 ∧
    a356052 602 ≤ 1609 ∧
    a356052 609 ≤ 1630 ∧
    a356052 616 ≤ 1648 ∧
    a356052 624 ≤ 1667 := by
  have c589 : 589 ≤ countUpTo InA356052 1579 := pos_chunk_9.1
  have c590 := stepLb c589 1581 1118 826 rfl rfl
  have c591 := stepLb c590 1583 1120 827 rfl rfl
  have c592 := stepLb c591 1586 1122 829 rfl rfl
  have c593 := stepLb c592 1588 1123 830 rfl rfl
  have c594 := stepLb c593 1590 1125 831 rfl rfl
  have c595 := stepLb c594 1592 1126 832 rfl rfl
  have c596 := stepLb c595 1596 1129 834 rfl rfl
  have c597 := stepLb c596 1598 1130 835 rfl rfl
  have c598 := stepLb c597 1600 1132 836 rfl rfl
  have c599 := stepLb c598 1602 1133 837 rfl rfl
  have c600 := stepLb c599 1606 1136 839 rfl rfl
  have c601 := stepLb c600 1607 1137 840 rfl rfl
  have c602 := stepLb c601 1609 1138 841 rfl rfl
  have c603 := stepLb c602 1613 1141 843 rfl rfl
  have c604 := stepLb c603 1615 1142 844 rfl rfl
  have c605 := stepLb c604 1617 1144 845 rfl rfl
  have c606 := stepLb c605 1619 1145 846 rfl rfl
  have c607 := stepLb c606 1623 1148 848 rfl rfl
  have c608 := stepLb c607 1627 1151 850 rfl rfl
  have c609 := stepLb c608 1630 1153 852 rfl rfl
  have c610 := stepLb c609 1632 1154 853 rfl rfl
  have c611 := stepLb c610 1634 1156 854 rfl rfl
  have c612 := stepLb c611 1636 1157 855 rfl rfl
  have c613 := stepLb c612 1640 1160 857 rfl rfl
  have c614 := stepLb c613 1644 1163 859 rfl rfl
  have c615 := stepLb c614 1646 1164 860 rfl rfl
  have c616 := stepLb c615 1648 1166 861 rfl rfl
  have c617 := stepLb c616 1650 1167 862 rfl rfl
  have c618 := stepLb c617 1651 1168 863 rfl rfl
  have c619 := stepLb c618 1653 1169 864 rfl rfl
  have c620 := stepLb c619 1657 1172 866 rfl rfl
  have c621 := stepLb c620 1661 1175 868 rfl rfl
  have c622 := stepLb c621 1663 1176 869 rfl rfl
  have c623 := stepLb c622 1665 1178 870 rfl rfl
  have c624 := stepLb c623 1667 1179 871 rfl rfl
  have c625 := stepLb c624 1671 1182 873 rfl rfl
  have c626 := stepLb c625 1673 1183 874 rfl rfl
  have c627 := stepLb c626 1674 1184 875 rfl rfl
  have c628 := stepLb c627 1678 1187 877 rfl rfl
  have c629 := stepLb c628 1680 1188 878 rfl rfl
  exact ⟨c629,
    (a356052_le_iff_count (by omega)).mpr c595,
    (a356052_le_iff_count (by omega)).mpr c602,
    (a356052_le_iff_count (by omega)).mpr c609,
    (a356052_le_iff_count (by omega)).mpr c616,
    (a356052_le_iff_count (by omega)).mpr c624⟩

private lemma pos_chunk_11 :
    669 ≤ countUpTo InA356052 1787 ∧
    a356052 632 ≤ 1688 ∧
    a356052 641 ≤ 1711 ∧
    a356052 648 ≤ 1732 ∧
    a356052 657 ≤ 1755 ∧
    a356052 666 ≤ 1776 := by
  have c629 : 629 ≤ countUpTo InA356052 1680 := pos_chunk_10.1
  have c630 := stepLb c629 1682 1190 879 rfl rfl
  have c631 := stepLb c630 1684 1191 880 rfl rfl
  have c632 := stepLb c631 1688 1194 882 rfl rfl
  have c633 := stepLb c632 1692 1197 884 rfl rfl
  have c634 := stepLb c633 1694 1198 885 rfl rfl
  have c635 := stepLb c634 1695 1199 886 rfl rfl
  have c636 := stepLb c635 1697 1200 887 rfl rfl
  have c637 := stepLb c636 1699 1202 888 rfl rfl
  have c638 := stepLb c637 1701 1203 889 rfl rfl
  have c639 := stepLb c638 1705 1206 891 rfl rfl
  have c640 := stepLb c639 1709 1209 893 rfl rfl
  have c641 := stepLb c640 1711 1210 894 rfl rfl
  have c642 := stepLb c641 1715 1213 896 rfl rfl
  have c643 := stepLb c642 1718 1215 898 rfl rfl
  have c644 := stepLb c643 1722 1218 900 rfl rfl
  have c645 := stepLb c644 1726 1221 902 rfl rfl
  have c646 := stepLb c645 1728 1222 903 rfl rfl
  have c647 := stepLb c646 1730 1224 904 rfl rfl
  have c648 := stepLb c647 1732 1225 905 rfl rfl
  have c649 := stepLb c648 1736 1228 907 rfl rfl
  have c650 := stepLb c649 1738 1229 908 rfl rfl
  have c651 := stepLb c650 1740 1231 909 rfl rfl
  have c652 := stepLb c651 1743 1233 911 rfl rfl
  have c653 := stepLb c652 1745 1234 912 rfl rfl
  have c654 := stepLb c653 1747 1236 913 rfl rfl
  have c655 := stepLb c654 1749 1237 914 rfl rfl
  have c656 := stepLb c655 1753 1240 916 rfl rfl
  have c657 := stepLb c656 1755 1241 917 rfl rfl
  have c658 := stepLb c657 1757 1243 918 rfl rfl
  have c659 := stepLb c658 1759 1244 919 rfl rfl
  have c660 := stepLb c659 1762 1246 921 rfl rfl
  have c661 := stepLb c660 1764 1248 922 rfl rfl
  have c662 := stepLb c661 1766 1249 923 rfl rfl
  have c663 := stepLb c662 1770 1252 925 rfl rfl
  have c664 := stepLb c663 1772 1253 926 rfl rfl
  have c665 := stepLb c664 1774 1255 927 rfl rfl
  have c666 := stepLb c665 1776 1256 928 rfl rfl
  have c667 := stepLb c666 1780 1259 930 rfl rfl
  have c668 := stepLb c667 1784 1262 932 rfl rfl
  have c669 := stepLb c668 1787 1264 934 rfl rfl
  exact ⟨c669,
    (a356052_le_iff_count (by omega)).mpr c632,
    (a356052_le_iff_count (by omega)).mpr c641,
    (a356052_le_iff_count (by omega)).mpr c648,
    (a356052_le_iff_count (by omega)).mpr c657,
    (a356052_le_iff_count (by omega)).mpr c666⟩

private lemma pos_chunk_12 :
    709 ≤ countUpTo InA356052 1895 ∧
    a356052 674 ≤ 1803 ∧
    a356052 683 ≤ 1824 ∧
    a356052 692 ≤ 1849 ∧
    a356052 701 ≤ 1872 := by
  have c669 : 669 ≤ countUpTo InA356052 1787 := pos_chunk_11.1
  have c670 := stepLb c669 1791 1267 936 rfl rfl
  have c671 := stepLb c670 1793 1268 937 rfl rfl
  have c672 := stepLb c671 1797 1271 939 rfl rfl
  have c673 := stepLb c672 1801 1274 941 rfl rfl
  have c674 := stepLb c673 1803 1275 942 rfl rfl
  have c675 := stepLb c674 1805 1277 943 rfl rfl
  have c676 := stepLb c675 1807 1278 944 rfl rfl
  have c677 := stepLb c676 1808 1279 945 rfl rfl
  have c678 := stepLb c677 1810 1280 946 rfl rfl
  have c679 := stepLb c678 1814 1283 948 rfl rfl
  have c680 := stepLb c679 1818 1286 950 rfl rfl
  have c681 := stepLb c680 1820 1287 951 rfl rfl
  have c682 := stepLb c681 1822 1289 952 rfl rfl
  have c683 := stepLb c682 1824 1290 953 rfl rfl
  have c684 := stepLb c683 1828 1293 955 rfl rfl
  have c685 := stepLb c684 1829 1294 956 rfl rfl
  have c686 := stepLb c685 1831 1295 957 rfl rfl
  have c687 := stepLb c686 1835 1298 959 rfl rfl
  have c688 := stepLb c687 1837 1299 960 rfl rfl
  have c689 := stepLb c688 1839 1301 961 rfl rfl
  have c690 := stepLb c689 1841 1302 962 rfl rfl
  have c691 := stepLb c690 1845 1305 964 rfl rfl
  have c692 := stepLb c691 1849 1308 966 rfl rfl
  have c693 := stepLb c692 1851 1309 967 rfl rfl
  have c694 := stepLb c693 1852 1310 968 rfl rfl
  have c695 := stepLb c694 1854 1311 969 rfl rfl
  have c696 := stepLb c695 1856 1313 970 rfl rfl
  have c697 := stepLb c696 1858 1314 971 rfl rfl
  have c698 := stepLb c697 1862 1317 973 rfl rfl
  have c699 := stepLb c698 1866 1320 975 rfl rfl
  have c700 := stepLb c699 1868 1321 976 rfl rfl
  have c701 := stepLb c700 1872 1324 978 rfl rfl
  have c702 := stepLb c701 1875 1326 980 rfl rfl
  have c703 := stepLb c702 1879 1329 982 rfl rfl
  have c704 := stepLb c703 1883 1332 984 rfl rfl
  have c705 := stepLb c704 1885 1333 985 rfl rfl
  have c706 := stepLb c705 1887 1335 986 rfl rfl
  have c707 := stepLb c706 1889 1336 987 rfl rfl
  have c708 := stepLb c707 1893 1339 989 rfl rfl
  have c709 := stepLb c708 1895 1340 990 rfl rfl
  exact ⟨c709,
    (a356052_le_iff_count (by omega)).mpr c674,
    (a356052_le_iff_count (by omega)).mpr c683,
    (a356052_le_iff_count (by omega)).mpr c692,
    (a356052_le_iff_count (by omega)).mpr c701⟩

private lemma pos_chunk_13 :
    749 ≤ countUpTo InA356052 2002 ∧
    a356052 710 ≤ 1896 ∧
    a356052 721 ≤ 1923 ∧
    a356052 729 ≤ 1950 ∧
    a356052 737 ≤ 1971 ∧
    a356052 746 ≤ 1994 := by
  have c709 : 709 ≤ countUpTo InA356052 1895 := pos_chunk_12.1
  have c710 := stepLb c709 1896 1341 991 rfl rfl
  have c711 := stepLb c710 1900 1344 993 rfl rfl
  have c712 := stepLb c711 1902 1345 994 rfl rfl
  have c713 := stepLb c712 1904 1347 995 rfl rfl
  have c714 := stepLb c713 1906 1348 996 rfl rfl
  have c715 := stepLb c714 1910 1351 998 rfl rfl
  have c716 := stepLb c715 1912 1352 999 rfl rfl
  have c717 := stepLb c716 1914 1354 1000 rfl rfl
  have c718 := stepLb c717 1916 1355 1001 rfl rfl
  have c719 := stepLb c718 1919 1357 1003 rfl rfl
  have c720 := stepLb c719 1921 1359 1004 rfl rfl
  have c721 := stepLb c720 1923 1360 1005 rfl rfl
  have c722 := stepLb c721 1927 1363 1007 rfl rfl
  have c723 := stepLb c722 1931 1366 1009 rfl rfl
  have c724 := stepLb c723 1933 1367 1010 rfl rfl
  have c725 := stepLb c724 1937 1370 1012 rfl rfl
  have c726 := stepLb c725 1941 1373 1014 rfl rfl
  have c727 := stepLb c726 1944 1375 1016 rfl rfl
  have c728 := stepLb c727 1948 1378 1018 rfl rfl
  have c729 := stepLb c728 1950 1379 1019 rfl rfl
  have c730 := stepLb c729 1954 1382 1021 rfl rfl
  have c731 := stepLb c730 1958 1385 1023 rfl rfl
  have c732 := stepLb c731 1960 1386 1024 rfl rfl
  have c733 := stepLb c732 1962 1388 1025 rfl rfl
  have c734 := stepLb c733 1965 1390 1027 rfl rfl
  have c735 := stepLb c734 1967 1391 1028 rfl rfl
  have c736 := stepLb c735 1969 1393 1029 rfl rfl
  have c737 := stepLb c736 1971 1394 1030 rfl rfl
  have c738 := stepLb c737 1975 1397 1032 rfl rfl
  have c739 := stepLb c738 1977 1398 1033 rfl rfl
  have c740 := stepLb c739 1979 1400 1034 rfl rfl
  have c741 := stepLb c740 1981 1401 1035 rfl rfl
  have c742 := stepLb c741 1985 1404 1037 rfl rfl
  have c743 := stepLb c742 1986 1405 1038 rfl rfl
  have c744 := stepLb c743 1988 1406 1039 rfl rfl
  have c745 := stepLb c744 1992 1409 1041 rfl rfl
  have c746 := stepLb c745 1994 1410 1042 rfl rfl
  have c747 := stepLb c746 1996 1412 1043 rfl rfl
  have c748 := stepLb c747 1998 1413 1044 rfl rfl
  have c749 := stepLb c748 2002 1416 1046 rfl rfl
  exact ⟨c749,
    (a356052_le_iff_count (by omega)).mpr c710,
    (a356052_le_iff_count (by omega)).mpr c721,
    (a356052_le_iff_count (by omega)).mpr c729,
    (a356052_le_iff_count (by omega)).mpr c737,
    (a356052_le_iff_count (by omega)).mpr c746⟩

private lemma pos_chunk_14 :
    789 ≤ countUpTo InA356052 2111 ∧
    a356052 756 ≤ 2019 ∧
    a356052 767 ≤ 2046 ∧
    a356052 778 ≤ 2076 ∧
    a356052 788 ≤ 2107 := by
  have c749 : 749 ≤ countUpTo InA356052 2002 := pos_chunk_13.1
  have c750 := stepLb c749 2006 1419 1048 rfl rfl
  have c751 := stepLb c750 2008 1420 1049 rfl rfl
  have c752 := stepLb c751 2009 1421 1050 rfl rfl
  have c753 := stepLb c752 2011 1422 1051 rfl rfl
  have c754 := stepLb c753 2013 1424 1052 rfl rfl
  have c755 := stepLb c754 2015 1425 1053 rfl rfl
  have c756 := stepLb c755 2019 1428 1055 rfl rfl
  have c757 := stepLb c756 2023 1431 1057 rfl rfl
  have c758 := stepLb c757 2025 1432 1058 rfl rfl
  have c759 := stepLb c758 2027 1434 1059 rfl rfl
  have c760 := stepLb c759 2029 1435 1060 rfl rfl
  have c761 := stepLb c760 2030 1436 1061 rfl rfl
  have c762 := stepLb c761 2032 1437 1062 rfl rfl
  have c763 := stepLb c762 2036 1440 1064 rfl rfl
  have c764 := stepLb c763 2040 1443 1066 rfl rfl
  have c765 := stepLb c764 2042 1444 1067 rfl rfl
  have c766 := stepLb c765 2044 1446 1068 rfl rfl
  have c767 := stepLb c766 2046 1447 1069 rfl rfl
  have c768 := stepLb c767 2050 1450 1071 rfl rfl
  have c769 := stepLb c768 2052 1451 1072 rfl rfl
  have c770 := stepLb c769 2053 1452 1073 rfl rfl
  have c771 := stepLb c770 2057 1455 1075 rfl rfl
  have c772 := stepLb c771 2059 1456 1076 rfl rfl
  have c773 := stepLb c772 2061 1458 1077 rfl rfl
  have c774 := stepLb c773 2063 1459 1078 rfl rfl
  have c775 := stepLb c774 2067 1462 1080 rfl rfl
  have c776 := stepLb c775 2071 1465 1082 rfl rfl
  have c777 := stepLb c776 2073 1466 1083 rfl rfl
  have c778 := stepLb c777 2076 1468 1085 rfl rfl
  have c779 := stepLb c778 2078 1470 1086 rfl rfl
  have c780 := stepLb c779 2080 1471 1087 rfl rfl
  have c781 := stepLb c780 2084 1474 1089 rfl rfl
  have c782 := stepLb c781 2088 1477 1091 rfl rfl
  have c783 := stepLb c782 2090 1478 1092 rfl rfl
  have c784 := stepLb c783 2094 1481 1094 rfl rfl
  have c785 := stepLb c784 2097 1483 1096 rfl rfl
  have c786 := stepLb c785 2101 1486 1098 rfl rfl
  have c787 := stepLb c786 2105 1489 1100 rfl rfl
  have c788 := stepLb c787 2107 1490 1101 rfl rfl
  have c789 := stepLb c788 2111 1493 1103 rfl rfl
  exact ⟨c789,
    (a356052_le_iff_count (by omega)).mpr c756,
    (a356052_le_iff_count (by omega)).mpr c767,
    (a356052_le_iff_count (by omega)).mpr c778,
    (a356052_le_iff_count (by omega)).mpr c788⟩

private lemma pos_chunk_15 :
    829 ≤ countUpTo InA356052 2216 ∧
    a356052 798 ≤ 2134 ∧
    a356052 808 ≤ 2159 ∧
    a356052 818 ≤ 2187 ∧
    a356052 828 ≤ 2214 := by
  have c789 : 789 ≤ countUpTo InA356052 2111 := pos_chunk_14.1
  have c790 := stepLb c789 2115 1496 1105 rfl rfl
  have c791 := stepLb c790 2117 1497 1106 rfl rfl
  have c792 := stepLb c791 2119 1499 1107 rfl rfl
  have c793 := stepLb c792 2122 1501 1109 rfl rfl
  have c794 := stepLb c793 2124 1502 1110 rfl rfl
  have c795 := stepLb c794 2126 1504 1111 rfl rfl
  have c796 := stepLb c795 2128 1505 1112 rfl rfl
  have c797 := stepLb c796 2132 1508 1114 rfl rfl
  have c798 := stepLb c797 2134 1509 1115 rfl rfl
  have c799 := stepLb c798 2136 1511 1116 rfl rfl
  have c800 := stepLb c799 2138 1512 1117 rfl rfl
  have c801 := stepLb c800 2142 1515 1119 rfl rfl
  have c802 := stepLb c801 2143 1516 1120 rfl rfl
  have c803 := stepLb c802 2145 1517 1121 rfl rfl
  have c804 := stepLb c803 2149 1520 1123 rfl rfl
  have c805 := stepLb c804 2151 1521 1124 rfl rfl
  have c806 := stepLb c805 2153 1523 1125 rfl rfl
  have c807 := stepLb c806 2155 1524 1126 rfl rfl
  have c808 := stepLb c807 2159 1527 1128 rfl rfl
  have c809 := stepLb c808 2163 1530 1130 rfl rfl
  have c810 := stepLb c809 2166 1532 1132 rfl rfl
  have c811 := stepLb c810 2170 1535 1134 rfl rfl
  have c812 := stepLb c811 2172 1536 1135 rfl rfl
  have c813 := stepLb c812 2176 1539 1137 rfl rfl
  have c814 := stepLb c813 2180 1542 1139 rfl rfl
  have c815 := stepLb c814 2182 1543 1140 rfl rfl
  have c816 := stepLb c815 2184 1545 1141 rfl rfl
  have c817 := stepLb c816 2186 1546 1142 rfl rfl
  have c818 := stepLb c817 2187 1547 1143 rfl rfl
  have c819 := stepLb c818 2189 1548 1144 rfl rfl
  have c820 := stepLb c819 2193 1551 1146 rfl rfl
  have c821 := stepLb c820 2197 1554 1148 rfl rfl
  have c822 := stepLb c821 2199 1555 1149 rfl rfl
  have c823 := stepLb c822 2201 1557 1150 rfl rfl
  have c824 := stepLb c823 2203 1558 1151 rfl rfl
  have c825 := stepLb c824 2207 1561 1153 rfl rfl
  have c826 := stepLb c825 2209 1562 1154 rfl rfl
  have c827 := stepLb c826 2210 1563 1155 rfl rfl
  have c828 := stepLb c827 2214 1566 1157 rfl rfl
  have c829 := stepLb c828 2216 1567 1158 rfl rfl
  exact ⟨c829,
    (a356052_le_iff_count (by omega)).mpr c798,
    (a356052_le_iff_count (by omega)).mpr c808,
    (a356052_le_iff_count (by omega)).mpr c818,
    (a356052_le_iff_count (by omega)).mpr c828⟩

private lemma pos_chunk_16 :
    869 ≤ countUpTo InA356052 2327 ∧
    a356052 839 ≤ 2241 ∧
    a356052 848 ≤ 2268 ∧
    a356052 859 ≤ 2295 ∧
    a356052 868 ≤ 2323 := by
  have c829 : 829 ≤ countUpTo InA356052 2216 := pos_chunk_15.1
  have c830 := stepLb c829 2218 1569 1159 rfl rfl
  have c831 := stepLb c830 2220 1570 1160 rfl rfl
  have c832 := stepLb c831 2224 1573 1162 rfl rfl
  have c833 := stepLb c832 2228 1576 1164 rfl rfl
  have c834 := stepLb c833 2230 1577 1165 rfl rfl
  have c835 := stepLb c834 2231 1578 1166 rfl rfl
  have c836 := stepLb c835 2233 1579 1167 rfl rfl
  have c837 := stepLb c836 2235 1581 1168 rfl rfl
  have c838 := stepLb c837 2237 1582 1169 rfl rfl
  have c839 := stepLb c838 2241 1585 1171 rfl rfl
  have c840 := stepLb c839 2245 1588 1173 rfl rfl
  have c841 := stepLb c840 2247 1589 1174 rfl rfl
  have c842 := stepLb c841 2251 1592 1176 rfl rfl
  have c843 := stepLb c842 2254 1594 1178 rfl rfl
  have c844 := stepLb c843 2258 1597 1180 rfl rfl
  have c845 := stepLb c844 2262 1600 1182 rfl rfl
  have c846 := stepLb c845 2264 1601 1183 rfl rfl
  have c847 := stepLb c846 2266 1603 1184 rfl rfl
  have c848 := stepLb c847 2268 1604 1185 rfl rfl
  have c849 := stepLb c848 2272 1607 1187 rfl rfl
  have c850 := stepLb c849 2274 1608 1188 rfl rfl
  have c851 := stepLb c850 2275 1609 1189 rfl rfl
  have c852 := stepLb c851 2279 1612 1191 rfl rfl
  have c853 := stepLb c852 2281 1613 1192 rfl rfl
  have c854 := stepLb c853 2283 1615 1193 rfl rfl
  have c855 := stepLb c854 2285 1616 1194 rfl rfl
  have c856 := stepLb c855 2289 1619 1196 rfl rfl
  have c857 := stepLb c856 2291 1620 1197 rfl rfl
  have c858 := stepLb c857 2293 1622 1198 rfl rfl
  have c859 := stepLb c858 2295 1623 1199 rfl rfl
  have c860 := stepLb c859 2298 1625 1201 rfl rfl
  have c861 := stepLb c860 2300 1627 1202 rfl rfl
  have c862 := stepLb c861 2302 1628 1203 rfl rfl
  have c863 := stepLb c862 2306 1631 1205 rfl rfl
  have c864 := stepLb c863 2310 1634 1207 rfl rfl
  have c865 := stepLb c864 2312 1635 1208 rfl rfl
  have c866 := stepLb c865 2316 1638 1210 rfl rfl
  have c867 := stepLb c866 2320 1641 1212 rfl rfl
  have c868 := stepLb c867 2323 1643 1214 rfl rfl
  have c869 := stepLb c868 2327 1646 1216 rfl rfl
  exact ⟨c869,
    (a356052_le_iff_count (by omega)).mpr c839,
    (a356052_le_iff_count (by omega)).mpr c848,
    (a356052_le_iff_count (by omega)).mpr c859,
    (a356052_le_iff_count (by omega)).mpr c868⟩

private lemma pos_chunk_17 :
    909 ≤ countUpTo InA356052 2431 ∧
    a356052 877 ≤ 2350 ∧
    a356052 886 ≤ 2373 ∧
    a356052 896 ≤ 2398 ∧
    a356052 907 ≤ 2425 := by
  have c869 : 869 ≤ countUpTo InA356052 2327 := pos_chunk_16.1
  have c870 := stepLb c869 2329 1647 1217 rfl rfl
  have c871 := stepLb c870 2333 1650 1219 rfl rfl
  have c872 := stepLb c871 2337 1653 1221 rfl rfl
  have c873 := stepLb c872 2339 1654 1222 rfl rfl
  have c874 := stepLb c873 2341 1656 1223 rfl rfl
  have c875 := stepLb c874 2344 1658 1225 rfl rfl
  have c876 := stepLb c875 2346 1659 1226 rfl rfl
  have c877 := stepLb c876 2350 1662 1228 rfl rfl
  have c878 := stepLb c877 2354 1665 1230 rfl rfl
  have c879 := stepLb c878 2356 1666 1231 rfl rfl
  have c880 := stepLb c879 2358 1668 1232 rfl rfl
  have c881 := stepLb c880 2360 1669 1233 rfl rfl
  have c882 := stepLb c881 2364 1672 1235 rfl rfl
  have c883 := stepLb c882 2365 1673 1236 rfl rfl
  have c884 := stepLb c883 2367 1674 1237 rfl rfl
  have c885 := stepLb c884 2371 1677 1239 rfl rfl
  have c886 := stepLb c885 2373 1678 1240 rfl rfl
  have c887 := stepLb c886 2375 1680 1241 rfl rfl
  have c888 := stepLb c887 2377 1681 1242 rfl rfl
  have c889 := stepLb c888 2381 1684 1244 rfl rfl
  have c890 := stepLb c889 2385 1687 1246 rfl rfl
  have c891 := stepLb c890 2387 1688 1247 rfl rfl
  have c892 := stepLb c891 2388 1689 1248 rfl rfl
  have c893 := stepLb c892 2390 1690 1249 rfl rfl
  have c894 := stepLb c893 2392 1692 1250 rfl rfl
  have c895 := stepLb c894 2394 1693 1251 rfl rfl
  have c896 := stepLb c895 2398 1696 1253 rfl rfl
  have c897 := stepLb c896 2402 1699 1255 rfl rfl
  have c898 := stepLb c897 2404 1700 1256 rfl rfl
  have c899 := stepLb c898 2406 1702 1257 rfl rfl
  have c900 := stepLb c899 2408 1703 1258 rfl rfl
  have c901 := stepLb c900 2409 1704 1259 rfl rfl
  have c902 := stepLb c901 2411 1705 1260 rfl rfl
  have c903 := stepLb c902 2415 1708 1262 rfl rfl
  have c904 := stepLb c903 2419 1711 1264 rfl rfl
  have c905 := stepLb c904 2421 1712 1265 rfl rfl
  have c906 := stepLb c905 2423 1714 1266 rfl rfl
  have c907 := stepLb c906 2425 1715 1267 rfl rfl
  have c908 := stepLb c907 2429 1718 1269 rfl rfl
  have c909 := stepLb c908 2431 1719 1270 rfl rfl
  exact ⟨c909,
    (a356052_le_iff_count (by omega)).mpr c877,
    (a356052_le_iff_count (by omega)).mpr c886,
    (a356052_le_iff_count (by omega)).mpr c896,
    (a356052_le_iff_count (by omega)).mpr c907⟩

private lemma pos_chunk_18 :
    949 ≤ countUpTo InA356052 2538 ∧
    a356052 919 ≤ 2455 ∧
    a356052 929 ≤ 2486 ∧
    a356052 940 ≤ 2515 := by
  have c909 : 909 ≤ countUpTo InA356052 2431 := pos_chunk_17.1
  have c910 := stepLb c909 2432 1720 1271 rfl rfl
  have c911 := stepLb c910 2436 1723 1273 rfl rfl
  have c912 := stepLb c911 2438 1724 1274 rfl rfl
  have c913 := stepLb c912 2440 1726 1275 rfl rfl
  have c914 := stepLb c913 2442 1727 1276 rfl rfl
  have c915 := stepLb c914 2446 1730 1278 rfl rfl
  have c916 := stepLb c915 2448 1731 1279 rfl rfl
  have c917 := stepLb c916 2450 1733 1280 rfl rfl
  have c918 := stepLb c917 2452 1734 1281 rfl rfl
  have c919 := stepLb c918 2455 1736 1283 rfl rfl
  have c920 := stepLb c919 2457 1738 1284 rfl rfl
  have c921 := stepLb c920 2459 1739 1285 rfl rfl
  have c922 := stepLb c921 2463 1742 1287 rfl rfl
  have c923 := stepLb c922 2467 1745 1289 rfl rfl
  have c924 := stepLb c923 2469 1746 1290 rfl rfl
  have c925 := stepLb c924 2473 1749 1292 rfl rfl
  have c926 := stepLb c925 2476 1751 1294 rfl rfl
  have c927 := stepLb c926 2480 1754 1296 rfl rfl
  have c928 := stepLb c927 2484 1757 1298 rfl rfl
  have c929 := stepLb c928 2486 1758 1299 rfl rfl
  have c930 := stepLb c929 2490 1761 1301 rfl rfl
  have c931 := stepLb c930 2494 1764 1303 rfl rfl
  have c932 := stepLb c931 2496 1765 1304 rfl rfl
  have c933 := stepLb c932 2498 1767 1305 rfl rfl
  have c934 := stepLb c933 2501 1769 1307 rfl rfl
  have c935 := stepLb c934 2503 1770 1308 rfl rfl
  have c936 := stepLb c935 2505 1772 1309 rfl rfl
  have c937 := stepLb c936 2507 1773 1310 rfl rfl
  have c938 := stepLb c937 2511 1776 1312 rfl rfl
  have c939 := stepLb c938 2513 1777 1313 rfl rfl
  have c940 := stepLb c939 2515 1779 1314 rfl rfl
  have c941 := stepLb c940 2517 1780 1315 rfl rfl
  have c942 := stepLb c941 2521 1783 1317 rfl rfl
  have c943 := stepLb c942 2522 1784 1318 rfl rfl
  have c944 := stepLb c943 2524 1785 1319 rfl rfl
  have c945 := stepLb c944 2528 1788 1321 rfl rfl
  have c946 := stepLb c945 2530 1789 1322 rfl rfl
  have c947 := stepLb c946 2532 1791 1323 rfl rfl
  have c948 := stepLb c947 2534 1792 1324 rfl rfl
  have c949 := stepLb c948 2538 1795 1326 rfl rfl
  exact ⟨c949,
    (a356052_le_iff_count (by omega)).mpr c919,
    (a356052_le_iff_count (by omega)).mpr c929,
    (a356052_le_iff_count (by omega)).mpr c940⟩

private lemma pos_chunk_19 :
    989 ≤ countUpTo InA356052 2647 ∧
    a356052 951 ≤ 2545 ∧
    a356052 961 ≤ 2572 ∧
    a356052 972 ≤ 2599 ∧
    a356052 983 ≤ 2630 := by
  have c949 : 949 ≤ countUpTo InA356052 2538 := pos_chunk_18.1
  have c950 := stepLb c949 2542 1798 1328 rfl rfl
  have c951 := stepLb c950 2545 1800 1330 rfl rfl
  have c952 := stepLb c951 2549 1803 1332 rfl rfl
  have c953 := stepLb c952 2551 1804 1333 rfl rfl
  have c954 := stepLb c953 2555 1807 1335 rfl rfl
  have c955 := stepLb c954 2559 1810 1337 rfl rfl
  have c956 := stepLb c955 2561 1811 1338 rfl rfl
  have c957 := stepLb c956 2563 1813 1339 rfl rfl
  have c958 := stepLb c957 2565 1814 1340 rfl rfl
  have c959 := stepLb c958 2566 1815 1341 rfl rfl
  have c960 := stepLb c959 2568 1816 1342 rfl rfl
  have c961 := stepLb c960 2572 1819 1344 rfl rfl
  have c962 := stepLb c961 2576 1822 1346 rfl rfl
  have c963 := stepLb c962 2578 1823 1347 rfl rfl
  have c964 := stepLb c963 2580 1825 1348 rfl rfl
  have c965 := stepLb c964 2582 1826 1349 rfl rfl
  have c966 := stepLb c965 2586 1829 1351 rfl rfl
  have c967 := stepLb c966 2588 1830 1352 rfl rfl
  have c968 := stepLb c967 2589 1831 1353 rfl rfl
  have c969 := stepLb c968 2593 1834 1355 rfl rfl
  have c970 := stepLb c969 2595 1835 1356 rfl rfl
  have c971 := stepLb c970 2597 1837 1357 rfl rfl
  have c972 := stepLb c971 2599 1838 1358 rfl rfl
  have c973 := stepLb c972 2603 1841 1360 rfl rfl
  have c974 := stepLb c973 2607 1844 1362 rfl rfl
  have c975 := stepLb c974 2609 1845 1363 rfl rfl
  have c976 := stepLb c975 2610 1846 1364 rfl rfl
  have c977 := stepLb c976 2612 1847 1365 rfl rfl
  have c978 := stepLb c977 2614 1849 1366 rfl rfl
  have c979 := stepLb c978 2616 1850 1367 rfl rfl
  have c980 := stepLb c979 2620 1853 1369 rfl rfl
  have c981 := stepLb c980 2624 1856 1371 rfl rfl
  have c982 := stepLb c981 2626 1857 1372 rfl rfl
  have c983 := stepLb c982 2630 1860 1374 rfl rfl
  have c984 := stepLb c983 2633 1862 1376 rfl rfl
  have c985 := stepLb c984 2637 1865 1378 rfl rfl
  have c986 := stepLb c985 2641 1868 1380 rfl rfl
  have c987 := stepLb c986 2643 1869 1381 rfl rfl
  have c988 := stepLb c987 2645 1871 1382 rfl rfl
  have c989 := stepLb c988 2647 1872 1383 rfl rfl
  exact ⟨c989,
    (a356052_le_iff_count (by omega)).mpr c951,
    (a356052_le_iff_count (by omega)).mpr c961,
    (a356052_le_iff_count (by omega)).mpr c972,
    (a356052_le_iff_count (by omega)).mpr c983⟩

private lemma pos_chunk_20 :
    1005 ≤ countUpTo InA356052 2687 ∧
    a356052 994 ≤ 2660 ∧
    a356052 1005 ≤ 2687 := by
  have c989 : 989 ≤ countUpTo InA356052 2647 := pos_chunk_19.1
  have c990 := stepLb c989 2651 1875 1385 rfl rfl
  have c991 := stepLb c990 2653 1876 1386 rfl rfl
  have c992 := stepLb c991 2655 1878 1387 rfl rfl
  have c993 := stepLb c992 2658 1880 1389 rfl rfl
  have c994 := stepLb c993 2660 1881 1390 rfl rfl
  have c995 := stepLb c994 2662 1883 1391 rfl rfl
  have c996 := stepLb c995 2664 1884 1392 rfl rfl
  have c997 := stepLb c996 2668 1887 1394 rfl rfl
  have c998 := stepLb c997 2670 1888 1395 rfl rfl
  have c999 := stepLb c998 2672 1890 1396 rfl rfl
  have c1000 := stepLb c999 2674 1891 1397 rfl rfl
  have c1001 := stepLb c1000 2677 1893 1399 rfl rfl
  have c1002 := stepLb c1001 2679 1895 1400 rfl rfl
  have c1003 := stepLb c1002 2681 1896 1401 rfl rfl
  have c1004 := stepLb c1003 2685 1899 1403 rfl rfl
  have c1005 := stepLb c1004 2687 1900 1404 rfl rfl
  exact ⟨c1005,
    (a356052_le_iff_count (by omega)).mpr c994,
    (a356052_le_iff_count (by omega)).mpr c1005⟩

private lemma sandwich_lt {k k1 k2 x2 u1 : ℕ} (hk1 : k1 ≤ k) (hk2 : k ≤ k2)
    (h1 : 1 ≤ k1) (h52 : a356052 k2 ≤ x2) (h56 : a356056 k1 = u1) (hlt : x2 < u1) :
    a356052 k < a356056 k := by
  have ha : a356052 k ≤ a356052 k2 := a356052_mono_on (by omega) hk2
  have hb : a356056 k1 ≤ a356056 k := a356056_mono hk1
  omega

private lemma pos_189_1005_part_0 (k : ℕ) (hlo : 189 ≤ k) (hhi : k ≤ 287) :
    a356052 k < a356056 k := by
  rcases le_or_gt k 189 with h0 | h0
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (le_of_eq exact_chunk_16.2.2.2.2.2.2.2.2.2)
      (a356056_certB 189 361 510 rfl) (by omega)
  rcases le_or_gt k 190 with h1 | h1
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.1)
      (a356056_certB 190 363 513 rfl) (by omega)
  rcases le_or_gt k 192 with h2 | h2
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.1)
      (a356056_certB 191 365 516 rfl) (by omega)
  rcases le_or_gt k 194 with h3 | h3
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.1)
      (a356056_certB 193 369 521 rfl) (by omega)
  rcases le_or_gt k 196 with h4 | h4
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.1)
      (a356056_certB 195 373 527 rfl) (by omega)
  rcases le_or_gt k 198 with h5 | h5
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.1)
      (a356056_certB 197 377 533 rfl) (by omega)
  rcases le_or_gt k 200 with h6 | h6
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.1)
      (a356056_certB 199 380 537 rfl) (by omega)
  rcases le_or_gt k 202 with h7 | h7
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.1)
      (a356056_certB 201 384 543 rfl) (by omega)
  rcases le_or_gt k 205 with h8 | h8
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.2.1)
      (a356056_certB 203 388 548 rfl) (by omega)
  rcases le_or_gt k 207 with h9 | h9
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 206 394 557 rfl) (by omega)
  rcases le_or_gt k 210 with h10 | h10
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 208 398 562 rfl) (by omega)
  rcases le_or_gt k 213 with h11 | h11
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 211 403 569 rfl) (by omega)
  rcases le_or_gt k 216 with h12 | h12
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 214 409 578 rfl) (by omega)
  rcases le_or_gt k 219 with h13 | h13
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 217 415 586 rfl) (by omega)
  rcases le_or_gt k 222 with h14 | h14
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 220 421 595 rfl) (by omega)
  rcases le_or_gt k 225 with h15 | h15
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 223 426 602 rfl) (by omega)
  rcases le_or_gt k 228 with h16 | h16
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (a356056_certB 226 432 610 rfl) (by omega)
  rcases le_or_gt k 232 with h17 | h17
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.1)
      (a356056_certB 229 438 619 rfl) (by omega)
  rcases le_or_gt k 237 with h18 | h18
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.1)
      (a356056_certB 233 446 630 rfl) (by omega)
  rcases le_or_gt k 240 with h19 | h19
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.1)
      (a356056_certB 238 455 643 rfl) (by omega)
  rcases le_or_gt k 243 with h20 | h20
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.1)
      (a356056_certB 241 461 651 rfl) (by omega)
  rcases le_or_gt k 245 with h21 | h21
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.1)
      (a356056_certB 244 467 660 rfl) (by omega)
  rcases le_or_gt k 246 with h22 | h22
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.2.1)
      (a356056_certB 246 470 664 rfl) (by omega)
  rcases le_or_gt k 248 with h23 | h23
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.2.2.1)
      (a356056_certB 247 472 667 rfl) (by omega)
  rcases le_or_gt k 250 with h24 | h24
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.2.2.2.1)
      (a356056_certB 249 476 673 rfl) (by omega)
  rcases le_or_gt k 253 with h25 | h25
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 251 480 678 rfl) (by omega)
  rcases le_or_gt k 256 with h26 | h26
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 254 486 687 rfl) (by omega)
  rcases le_or_gt k 259 with h27 | h27
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 257 491 694 rfl) (by omega)
  rcases le_or_gt k 262 with h28 | h28
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 260 497 702 rfl) (by omega)
  rcases le_or_gt k 265 with h29 | h29
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (a356056_certB 263 503 711 rfl) (by omega)
  rcases le_or_gt k 269 with h30 | h30
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (a356056_certB 266 509 719 rfl) (by omega)
  rcases le_or_gt k 272 with h31 | h31
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_2.2.1)
      (a356056_certB 270 516 729 rfl) (by omega)
  rcases le_or_gt k 277 with h32 | h32
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_2.2.2.1)
      (a356056_certB 273 522 738 rfl) (by omega)
  rcases le_or_gt k 282 with h33 | h33
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_2.2.2.2.1)
      (a356056_certB 278 532 752 rfl) (by omega)
  exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_2.2.2.2.2.1)
      (a356056_certB 283 541 765 rfl) (by omega)

private lemma pos_189_1005_part_1 (k : ℕ) (hlo : 288 ≤ k) (hhi : k ≤ 460) :
    a356052 k < a356056 k := by
  rcases le_or_gt k 292 with h0 | h0
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_2.2.2.2.2.2.1)
      (a356056_certB 288 551 779 rfl) (by omega)
  rcases le_or_gt k 298 with h1 | h1
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_2.2.2.2.2.2.2.1)
      (a356056_certB 293 560 791 rfl) (by omega)
  rcases le_or_gt k 303 with h2 | h2
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_2.2.2.2.2.2.2.2.1)
      (a356056_certB 299 572 808 rfl) (by omega)
  rcases le_or_gt k 306 with h3 | h3
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_2.2.2.2.2.2.2.2.2)
      (a356056_certB 304 581 821 rfl) (by omega)
  rcases le_or_gt k 310 with h4 | h4
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_3.2.1)
      (a356056_certB 307 587 830 rfl) (by omega)
  rcases le_or_gt k 315 with h5 | h5
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_3.2.2.1)
      (a356056_certB 311 595 841 rfl) (by omega)
  rcases le_or_gt k 320 with h6 | h6
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_3.2.2.2.1)
      (a356056_certB 316 604 854 rfl) (by omega)
  rcases le_or_gt k 325 with h7 | h7
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_3.2.2.2.2.1)
      (a356056_certB 321 614 868 rfl) (by omega)
  rcases le_or_gt k 329 with h8 | h8
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_3.2.2.2.2.2.1)
      (a356056_certB 326 624 882 rfl) (by omega)
  rcases le_or_gt k 333 with h9 | h9
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_3.2.2.2.2.2.2.1)
      (a356056_certB 330 631 892 rfl) (by omega)
  rcases le_or_gt k 337 with h10 | h10
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_3.2.2.2.2.2.2.2.1)
      (a356056_certB 334 639 903 rfl) (by omega)
  rcases le_or_gt k 342 with h11 | h11
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_3.2.2.2.2.2.2.2.2.1)
      (a356056_certB 338 647 914 rfl) (by omega)
  rcases le_or_gt k 348 with h12 | h12
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_3.2.2.2.2.2.2.2.2.2)
      (a356056_certB 343 656 927 rfl) (by omega)
  rcases le_or_gt k 355 with h13 | h13
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_4.2.1)
      (a356056_certB 349 668 944 rfl) (by omega)
  rcases le_or_gt k 360 with h14 | h14
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_4.2.2.1)
      (a356056_certB 356 681 963 rfl) (by omega)
  rcases le_or_gt k 365 with h15 | h15
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_4.2.2.2.1)
      (a356056_certB 361 691 977 rfl) (by omega)
  rcases le_or_gt k 370 with h16 | h16
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_4.2.2.2.2.1)
      (a356056_certB 366 700 989 rfl) (by omega)
  rcases le_or_gt k 376 with h17 | h17
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_4.2.2.2.2.2.1)
      (a356056_certB 371 710 1004 rfl) (by omega)
  rcases le_or_gt k 382 with h18 | h18
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_4.2.2.2.2.2.2.1)
      (a356056_certB 377 721 1019 rfl) (by omega)
  rcases le_or_gt k 387 with h19 | h19
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_4.2.2.2.2.2.2.2)
      (a356056_certB 383 733 1036 rfl) (by omega)
  rcases le_or_gt k 391 with h20 | h20
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_5.2.1)
      (a356056_certB 388 742 1049 rfl) (by omega)
  rcases le_or_gt k 394 with h21 | h21
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_5.2.2.1)
      (a356056_certB 392 750 1060 rfl) (by omega)
  rcases le_or_gt k 398 with h22 | h22
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_5.2.2.2.1)
      (a356056_certB 395 756 1069 rfl) (by omega)
  rcases le_or_gt k 402 with h23 | h23
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_5.2.2.2.2.1)
      (a356056_certB 399 763 1079 rfl) (by omega)
  rcases le_or_gt k 406 with h24 | h24
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_5.2.2.2.2.2.1)
      (a356056_certB 403 771 1090 rfl) (by omega)
  rcases le_or_gt k 412 with h25 | h25
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_5.2.2.2.2.2.2.1)
      (a356056_certB 407 779 1101 rfl) (by omega)
  rcases le_or_gt k 418 with h26 | h26
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_5.2.2.2.2.2.2.2.1)
      (a356056_certB 413 790 1117 rfl) (by omega)
  rcases le_or_gt k 424 with h27 | h27
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_5.2.2.2.2.2.2.2.2)
      (a356056_certB 419 802 1134 rfl) (by omega)
  rcases le_or_gt k 431 with h28 | h28
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_6.2.1)
      (a356056_certB 425 813 1149 rfl) (by omega)
  rcases le_or_gt k 437 with h29 | h29
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_6.2.2.1)
      (a356056_certB 432 826 1168 rfl) (by omega)
  rcases le_or_gt k 442 with h30 | h30
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_6.2.2.2.1)
      (a356056_certB 438 838 1185 rfl) (by omega)
  rcases le_or_gt k 446 with h31 | h31
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_6.2.2.2.2.1)
      (a356056_certB 443 847 1197 rfl) (by omega)
  rcases le_or_gt k 450 with h32 | h32
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_6.2.2.2.2.2.1)
      (a356056_certB 447 855 1209 rfl) (by omega)
  rcases le_or_gt k 455 with h33 | h33
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_6.2.2.2.2.2.2.1)
      (a356056_certB 451 863 1220 rfl) (by omega)
  exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_6.2.2.2.2.2.2.2.1)
      (a356056_certB 456 872 1233 rfl) (by omega)

private lemma pos_189_1005_part_2 (k : ℕ) (hlo : 461 ≤ k) (hhi : k ≤ 683) :
    a356052 k < a356056 k := by
  rcases le_or_gt k 465 with h0 | h0
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_6.2.2.2.2.2.2.2.2.1)
      (a356056_certB 461 882 1247 rfl) (by omega)
  rcases le_or_gt k 469 with h1 | h1
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_6.2.2.2.2.2.2.2.2.2)
      (a356056_certB 466 892 1261 rfl) (by omega)
  rcases le_or_gt k 473 with h2 | h2
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_7.2.1)
      (a356056_certB 470 899 1271 rfl) (by omega)
  rcases le_or_gt k 477 with h3 | h3
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_7.2.2.1)
      (a356056_certB 474 907 1282 rfl) (by omega)
  rcases le_or_gt k 481 with h4 | h4
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_7.2.2.2.1)
      (a356056_certB 478 914 1292 rfl) (by omega)
  rcases le_or_gt k 486 with h5 | h5
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_7.2.2.2.2.1)
      (a356056_certB 482 922 1303 rfl) (by omega)
  rcases le_or_gt k 492 with h6 | h6
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_7.2.2.2.2.2.1)
      (a356056_certB 487 932 1318 rfl) (by omega)
  rcases le_or_gt k 498 with h7 | h7
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_7.2.2.2.2.2.2.1)
      (a356056_certB 493 943 1333 rfl) (by omega)
  rcases le_or_gt k 503 with h8 | h8
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_7.2.2.2.2.2.2.2.1)
      (a356056_certB 499 955 1350 rfl) (by omega)
  rcases le_or_gt k 508 with h9 | h9
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_7.2.2.2.2.2.2.2.2)
      (a356056_certB 504 964 1363 rfl) (by omega)
  rcases le_or_gt k 514 with h10 | h10
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_8.2.1)
      (a356056_certB 509 974 1377 rfl) (by omega)
  rcases le_or_gt k 520 with h11 | h11
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_8.2.2.1)
      (a356056_certB 515 985 1393 rfl) (by omega)
  rcases le_or_gt k 526 with h12 | h12
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_8.2.2.2.1)
      (a356056_certB 521 997 1409 rfl) (by omega)
  rcases le_or_gt k 531 with h13 | h13
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_8.2.2.2.2.1)
      (a356056_certB 527 1008 1425 rfl) (by omega)
  rcases le_or_gt k 536 with h14 | h14
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_8.2.2.2.2.2.1)
      (a356056_certB 532 1018 1439 rfl) (by omega)
  rcases le_or_gt k 542 with h15 | h15
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_8.2.2.2.2.2.2.1)
      (a356056_certB 537 1027 1452 rfl) (by omega)
  rcases le_or_gt k 548 with h16 | h16
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_8.2.2.2.2.2.2.2)
      (a356056_certB 543 1039 1469 rfl) (by omega)
  rcases le_or_gt k 555 with h17 | h17
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_9.2.1)
      (a356056_certB 549 1050 1484 rfl) (by omega)
  rcases le_or_gt k 561 with h18 | h18
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_9.2.2.1)
      (a356056_certB 556 1064 1504 rfl) (by omega)
  rcases le_or_gt k 568 with h19 | h19
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_9.2.2.2.1)
      (a356056_certB 562 1075 1520 rfl) (by omega)
  rcases le_or_gt k 576 with h20 | h20
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_9.2.2.2.2.1)
      (a356056_certB 569 1089 1540 rfl) (by omega)
  rcases le_or_gt k 583 with h21 | h21
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_9.2.2.2.2.2.1)
      (a356056_certB 577 1104 1561 rfl) (by omega)
  rcases le_or_gt k 588 with h22 | h22
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_9.2.2.2.2.2.2)
      (a356056_certB 584 1117 1579 rfl) (by omega)
  rcases le_or_gt k 595 with h23 | h23
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_10.2.1)
      (a356056_certB 589 1127 1593 rfl) (by omega)
  rcases le_or_gt k 602 with h24 | h24
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_10.2.2.1)
      (a356056_certB 596 1140 1612 rfl) (by omega)
  rcases le_or_gt k 609 with h25 | h25
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_10.2.2.2.1)
      (a356056_certB 603 1154 1632 rfl) (by omega)
  rcases le_or_gt k 616 with h26 | h26
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_10.2.2.2.2.1)
      (a356056_certB 610 1167 1650 rfl) (by omega)
  rcases le_or_gt k 624 with h27 | h27
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_10.2.2.2.2.2)
      (a356056_certB 617 1181 1670 rfl) (by omega)
  rcases le_or_gt k 632 with h28 | h28
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_11.2.1)
      (a356056_certB 625 1196 1691 rfl) (by omega)
  rcases le_or_gt k 641 with h29 | h29
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_11.2.2.1)
      (a356056_certB 633 1211 1712 rfl) (by omega)
  rcases le_or_gt k 648 with h30 | h30
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_11.2.2.2.1)
      (a356056_certB 642 1228 1736 rfl) (by omega)
  rcases le_or_gt k 657 with h31 | h31
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_11.2.2.2.2.1)
      (a356056_certB 649 1242 1756 rfl) (by omega)
  rcases le_or_gt k 666 with h32 | h32
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_11.2.2.2.2.2)
      (a356056_certB 658 1259 1780 rfl) (by omega)
  rcases le_or_gt k 674 with h33 | h33
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_12.2.1)
      (a356056_certB 667 1276 1804 rfl) (by omega)
  exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_12.2.2.1)
      (a356056_certB 675 1292 1827 rfl) (by omega)

private lemma pos_189_1005_part_3 (k : ℕ) (hlo : 684 ≤ k) (hhi : k ≤ 1005) :
    a356052 k < a356056 k := by
  rcases le_or_gt k 692 with h0 | h0
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_12.2.2.2.1)
      (a356056_certB 684 1309 1851 rfl) (by omega)
  rcases le_or_gt k 701 with h1 | h1
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_12.2.2.2.2)
      (a356056_certB 693 1326 1875 rfl) (by omega)
  rcases le_or_gt k 710 with h2 | h2
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_13.2.1)
      (a356056_certB 702 1343 1899 rfl) (by omega)
  rcases le_or_gt k 721 with h3 | h3
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_13.2.2.1)
      (a356056_certB 711 1361 1924 rfl) (by omega)
  rcases le_or_gt k 729 with h4 | h4
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_13.2.2.2.1)
      (a356056_certB 722 1382 1954 rfl) (by omega)
  rcases le_or_gt k 737 with h5 | h5
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_13.2.2.2.2.1)
      (a356056_certB 730 1397 1975 rfl) (by omega)
  rcases le_or_gt k 746 with h6 | h6
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_13.2.2.2.2.2)
      (a356056_certB 738 1412 1996 rfl) (by omega)
  rcases le_or_gt k 756 with h7 | h7
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_14.2.1)
      (a356056_certB 747 1429 2020 rfl) (by omega)
  rcases le_or_gt k 767 with h8 | h8
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_14.2.2.1)
      (a356056_certB 757 1449 2049 rfl) (by omega)
  rcases le_or_gt k 778 with h9 | h9
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_14.2.2.2.1)
      (a356056_certB 768 1470 2078 rfl) (by omega)
  rcases le_or_gt k 788 with h10 | h10
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_14.2.2.2.2)
      (a356056_certB 779 1491 2108 rfl) (by omega)
  rcases le_or_gt k 798 with h11 | h11
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_15.2.1)
      (a356056_certB 789 1510 2135 rfl) (by omega)
  rcases le_or_gt k 808 with h12 | h12
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_15.2.2.1)
      (a356056_certB 799 1529 2162 rfl) (by omega)
  rcases le_or_gt k 818 with h13 | h13
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_15.2.2.2.1)
      (a356056_certB 809 1548 2189 rfl) (by omega)
  rcases le_or_gt k 828 with h14 | h14
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_15.2.2.2.2)
      (a356056_certB 819 1567 2216 rfl) (by omega)
  rcases le_or_gt k 839 with h15 | h15
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_16.2.1)
      (a356056_certB 829 1586 2242 rfl) (by omega)
  rcases le_or_gt k 848 with h16 | h16
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_16.2.2.1)
      (a356056_certB 840 1607 2272 rfl) (by omega)
  rcases le_or_gt k 859 with h17 | h17
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_16.2.2.2.1)
      (a356056_certB 849 1625 2298 rfl) (by omega)
  rcases le_or_gt k 868 with h18 | h18
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_16.2.2.2.2)
      (a356056_certB 860 1646 2327 rfl) (by omega)
  rcases le_or_gt k 877 with h19 | h19
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_17.2.1)
      (a356056_certB 869 1663 2351 rfl) (by omega)
  rcases le_or_gt k 886 with h20 | h20
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_17.2.2.1)
      (a356056_certB 878 1680 2375 rfl) (by omega)
  rcases le_or_gt k 896 with h21 | h21
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_17.2.2.2.1)
      (a356056_certB 887 1697 2399 rfl) (by omega)
  rcases le_or_gt k 907 with h22 | h22
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_17.2.2.2.2)
      (a356056_certB 897 1717 2428 rfl) (by omega)
  rcases le_or_gt k 919 with h23 | h23
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_18.2.1)
      (a356056_certB 908 1738 2457 rfl) (by omega)
  rcases le_or_gt k 929 with h24 | h24
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_18.2.2.1)
      (a356056_certB 920 1761 2490 rfl) (by omega)
  rcases le_or_gt k 940 with h25 | h25
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_18.2.2.2)
      (a356056_certB 930 1780 2517 rfl) (by omega)
  rcases le_or_gt k 951 with h26 | h26
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_19.2.1)
      (a356056_certB 941 1801 2546 rfl) (by omega)
  rcases le_or_gt k 961 with h27 | h27
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_19.2.2.1)
      (a356056_certB 952 1822 2576 rfl) (by omega)
  rcases le_or_gt k 972 with h28 | h28
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_19.2.2.2.1)
      (a356056_certB 962 1841 2603 rfl) (by omega)
  rcases le_or_gt k 983 with h29 | h29
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_19.2.2.2.2)
      (a356056_certB 973 1862 2633 rfl) (by omega)
  rcases le_or_gt k 994 with h30 | h30
  · exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_20.2.1)
      (a356056_certB 984 1883 2662 rfl) (by omega)
  exact sandwich_lt (by omega) (by omega) (by omega)
      (pos_chunk_20.2.2)
      (a356056_certB 995 1904 2692 rfl) (by omega)

/-! ### Complete proofs of Kimberling's Conjectures (1) and (2) and exact structural theorems -/

private lemma a356052_lt_a356056_base (k : ℕ) (hlo : 189 ≤ k) (hhi : k ≤ 1005) :
    a356052 k < a356056 k := by
  rcases le_or_gt k 287 with h0 | h0
  · exact pos_189_1005_part_0 k hlo h0
  rcases le_or_gt k 460 with h1 | h1
  · exact pos_189_1005_part_1 k (by omega) h1
  rcases le_or_gt k 683 with h2 | h2
  · exact pos_189_1005_part_2 k (by omega) h2
  exact pos_189_1005_part_3 k (by omega) hhi

private lemma base_188_all (k : ℕ) (hlo : 1 ≤ k) (hhi : k ≤ 188) :
    (a356052 k = a356056 k ↔ k ∈ a356081Terms) ∧
    (-5 : ℤ) ≤ a356081Diff k ∧
    (a356081Diff k = -5 ↔ k = 47 ∨ k = 52 ∨ k = 53) := by
  rcases le_or_gt k 27 with h | h
  · exact base_188_part_0 k hlo h
  rcases le_or_gt k 54 with h | h
  · exact base_188_part_1 k (by omega) h
  rcases le_or_gt k 81 with h | h
  · exact base_188_part_2 k (by omega) h
  rcases le_or_gt k 108 with h | h
  · exact base_188_part_3 k (by omega) h
  rcases le_or_gt k 135 with h | h
  · exact base_188_part_4 k (by omega) h
  rcases le_or_gt k 162 with h | h
  · exact base_188_part_5 k (by omega) h
  exact base_188_part_6 k (by omega) hhi

/-- Strict dominance beyond `188`: for every `k >= 189`, `A356052(k) < A356056(k)`. -/
theorem a356052_lt_a356056_of_gt_188 (k : ℕ) (hk : 189 ≤ k) :
    a356052 k < a356056 k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases le_or_gt k 1005 with hle | hgt
    · exact a356052_lt_a356056_base k hk hle
    · have hprev : a356052 (k - 817) < a356056 (k - 817) := ih (k - 817) (by omega) (by omega)
      have hdrift := pell_block_strict_drift (k - 817) (by omega)
      rw [show k - 817 + 817 = k by omega] at hdrift
      simp only [a356081Diff] at hdrift
      omega

/-- Exact 33-term classification of OEIS A356081: `{k >= 1 : A356052(k) = A356056(k)}` coincides
with the explicit 33-element finite set `a356081Terms`. -/
theorem a356081_eq_terms :
    {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} = (a356081Terms : Set ℕ) := by
  ext k
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [a356081Terms]
  rcases le_or_gt k 188 with hle | hgt
  · have h := (base_188_all k (by omega) hle).1
    exact ⟨fun ⟨_, heq⟩ => h.mp heq, fun hm => ⟨by omega, h.mpr hm⟩⟩
  · have hlt := a356052_lt_a356056_of_gt_188 k (by omega)
    have hnot : k ∉ a356081Terms := by
      simp only [a356081Terms, Finset.mem_insert, Finset.mem_singleton]
      omega
    exact ⟨fun ⟨_, heq⟩ => absurd heq (by omega), fun hm => absurd hm hnot⟩

/-- Complete resolution of Clark Kimberling's Conjecture (1) on OEIS A356081: the equality set
`{k >= 1 : A356052(k) = A356056(k)}` is finite, has greatest element `188`, and has exact
cardinality `33`. -/
theorem a356081_conjecture_one :
    Set.Finite {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} ∧
    IsGreatest {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} 188 ∧
    Set.ncard {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} = 33 := by
  rw [a356081_eq_terms]
  refine ⟨Finset.finite_toSet a356081Terms, ⟨?_, ?_⟩, ?_⟩
  · simp [a356081Terms]
  · intro k hk
    simp only [Finset.mem_coe, a356081Terms, Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  · rw [Set.ncard_coe_finset]
    simp [a356081Terms]

/-- Exact global minimum and unique minimizers of `Delta(k) = A356056(k) - A356052(k)`:
`Delta(k) >= -5` for every `k >= 1`, with equality precisely for `k in {47, 52, 53}`. -/
theorem a356081Diff_min_and_minimizers :
    (∀ k : ℕ, 1 ≤ k → (-5 : ℤ) ≤ a356081Diff k) ∧
    {k : ℕ | 1 ≤ k ∧ a356081Diff k = -5} = ({47, 52, 53} : Set ℕ) := by
  have hmin : ∀ k : ℕ, 1 ≤ k → (-5 : ℤ) ≤ a356081Diff k := by
    intro k hk
    rcases le_or_gt k 188 with hle | hgt
    · exact (base_188_all k hk hle).2.1
    · have hlt := a356052_lt_a356056_of_gt_188 k (by omega)
      simp only [a356081Diff]
      omega
  refine ⟨hmin, ?_⟩
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases eq_or_ne k 0 with rfl | hk0
  · omega
  rcases le_or_gt k 188 with hle | hgt
  · have h := (base_188_all k (by omega) hle).2.2
    exact ⟨fun ⟨_, he⟩ => h.mp he, fun hm => ⟨by omega, h.mpr hm⟩⟩
  · have hlt := a356052_lt_a356056_of_gt_188 k (by omega)
    have hpos : (0 : ℤ) < a356081Diff k := by simp only [a356081Diff]; omega
    omega

private lemma exists_diff_ge (m : ℤ) : ∃ k : ℕ, 8 ≤ k ∧ m ≤ a356081Diff k := by
  set steps : ℕ := (m + 10).toNat
  have hrec : ∀ n : ℕ, (n : ℤ) ≤ a356081Diff (189 + 817 * n) := by
    intro n
    induction n with
    | zero =>
      have := a356052_lt_a356056_of_gt_188 189 le_rfl
      simp only [mul_zero, add_zero, Nat.cast_zero, a356081Diff]
      omega
    | succ n ih =>
      have hd := pell_block_strict_drift (189 + 817 * n) (by omega)
      rw [show 189 + 817 * n + 817 = 189 + 817 * (n + 1) by ring] at hd
      push_cast
      omega
  refine ⟨189 + 817 * steps, by omega, ?_⟩
  have := hrec steps
  omega

/-- Strengthened resolution of Clark Kimberling's Conjecture (2) on OEIS A356081: the set of
values `{A356056(k) - A356052(k) : k >= 1}` is precisely `{m : Z | -5 <= m}`. -/
theorem a356081_conjecture_two :
    {m : ℤ | ∃ k : ℕ, 1 ≤ k ∧ a356081Diff k = m} = {m : ℤ | -5 ≤ m} := by
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact a356081Diff_min_and_minimizers.1 k hk
  · intro hm
    rcases le_or_gt m 1 with hsmall | hlarge
    · have hm_cases : m = -5 ∨ m = -4 ∨ m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨47, by omega, by have h := (diff_check_row exact_chunk_4.2.2.2.1
            (a356056_certB 47 89 125 rfl)).1; omega⟩
      · exact ⟨46, by omega, by have h := (diff_check_row exact_chunk_4.2.2.1
            (a356056_certB 46 88 124 rfl)).1; omega⟩
      · exact ⟨19, by omega, by have h := (diff_check_row exact_chunk_1.2.2.2.2.2.2.2.1
            (a356056_certB 19 36 50 rfl)).1; omega⟩
      · exact ⟨20, by omega, by have h := (diff_check_row exact_chunk_1.2.2.2.2.2.2.2.2.1
            (a356056_certB 20 38 53 rfl)).1; omega⟩
      · exact ⟨2, by omega, by have h := (diff_check_row exact_chunk_0.2.2.1
            (a356056_certB 2 3 4 rfl)).1; omega⟩
      · exact ⟨1, by omega, by have h := (diff_check_row exact_chunk_0.2.1
            (a356056_certB 1 1 1 rfl)).1; omega⟩
      · exact ⟨5, by omega, by have h := (diff_check_row exact_chunk_0.2.2.2.2.2.1
            (a356056_certB 5 9 12 rfl)).1; omega⟩
    · obtain ⟨K, _, hKm⟩ := exists_diff_ge m
      have hfirst : ∀ n : ℕ, n ≤ K → m ≤ a356081Diff n →
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ m ≤ a356081Diff k ∧
            ∀ j : ℕ, 1 ≤ j → j < k → a356081Diff j < m := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro _hnK hnm
          by_cases hall : ∀ j : ℕ, 1 ≤ j → j < n → a356081Diff j < m
          · have hn1 : 1 ≤ n := by
              rcases Nat.eq_zero_or_pos n with rfl | hp
              · exfalso
                have h0 : a356056 0 = 0 := by simp [a356056]
                have h02 : a356052 0 = 1 := a356052_one
                simp only [a356081Diff, h0, h02] at hnm
                omega
              · exact hp
            exact ⟨n, hn1, le_rfl, hnm, hall⟩
          · have hex : ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ m ≤ a356081Diff j := by
              by_contra hno
              apply hall
              intro j hj1 hjn
              by_contra hge
              exact hno ⟨j, hj1, hjn, by omega⟩
            obtain ⟨j, _, hjn, hjm⟩ := hex
            obtain ⟨k, hk1, hkj, hkm, hkmin⟩ := ih j hjn (by omega) hjm
            exact ⟨k, hk1, by omega, hkm, hkmin⟩
      obtain ⟨k, hk1, _, hkm, hkmin⟩ := hfirst K le_rfl hKm
      rcases eq_or_lt_of_le hkm with heq | hgt
      · exact ⟨k, hk1, heq.symm⟩
      · have hk8 : 8 ≤ k := by
          by_contra hlt8
          have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have h := (diff_check_row exact_chunk_0.2.1
            (a356056_certB 1 1 1 rfl)).1; omega
          · have h := (diff_check_row exact_chunk_0.2.2.1
            (a356056_certB 2 3 4 rfl)).1; omega
          · have h := (diff_check_row exact_chunk_0.2.2.2.1
            (a356056_certB 3 5 7 rfl)).1; omega
          · have h := (diff_check_row exact_chunk_0.2.2.2.2.1
            (a356056_certB 4 7 9 rfl)).1; omega
          · have h := (diff_check_row exact_chunk_0.2.2.2.2.2.1
            (a356056_certB 5 9 12 rfl)).1; omega
          · have h := (diff_check_row exact_chunk_0.2.2.2.2.2.2.1
            (a356056_certB 6 11 15 rfl)).1; omega
          · have h := (diff_check_row exact_chunk_0.2.2.2.2.2.2.2.1
            (a356056_certB 7 13 18 rfl)).1; omega
        have hprev_lt : a356081Diff (k - 1) < m := hkmin (k - 1) (by omega) (by omega)
        have hstep := (a356081Diff_step_bounds (k - 1) (by omega)).2
        rw [show k - 1 + 1 = k by omega] at hstep
        have hprev_eq : a356081Diff (k - 1) = m - 1 := by omega
        have hcur_eq : a356081Diff k = m + 1 := by omega
        obtain ⟨j, hj1, hj7, hjhit⟩ := discrete_ivt_radius_seven k m hk8 hprev_eq hcur_eq
        rcases hjhit with hleft | hright
        · exact ⟨k - j, by omega, hleft⟩
        · exact ⟨k + j, by omega, hright⟩

/-- Exact level-set finiteness and nonemptiness dichotomy: every integer fiber
`{k >= 1 : Delta(k) = m}` is finite, and it is nonempty if and only if `m >= -5`. -/
theorem a356081Diff_fibers_finite (m : ℤ) :
    Set.Finite {k : ℕ | 1 ≤ k ∧ a356081Diff k = m} ∧
    ({k : ℕ | 1 ≤ k ∧ a356081Diff k = m}.Nonempty ↔ -5 ≤ m) := by
  constructor
  · set q : ℕ := (m + 6).toNat
    have hsub : {k : ℕ | 1 ≤ k ∧ a356081Diff k = m} ⊆ Set.Icc 1 (817 * (q + 1)) := by
      intro k ⟨hk1, hkm⟩
      refine ⟨hk1, ?_⟩
      by_contra hgt
      have hprev : ∀ r s : ℕ, 1 ≤ s → a356081Diff s + (r : ℤ) ≤ a356081Diff (s + 817 * r) := by
        intro r
        induction r with
        | zero => intro s _; simp
        | succ t iht =>
          intro s hs
          have h1 := iht s hs
          have hdt := pell_block_strict_drift (s + 817 * t) (by omega)
          rw [show s + 817 * t + 817 = s + 817 * (t + 1) by ring] at hdt
          push_cast
          omega
      have hs1 : 1 ≤ k - 817 * (q + 1) := by omega
      have hmin := a356081Diff_min_and_minimizers.1 (k - 817 * (q + 1)) hs1
      have hup := hprev (q + 1) (k - 817 * (q + 1)) hs1
      rw [show k - 817 * (q + 1) + 817 * (q + 1) = k by omega] at hup
      push_cast at hup
      omega
    exact (Set.finite_Icc 1 (817 * (q + 1))).subset hsub
  · have h2 := Set.ext_iff.mp a356081_conjecture_two m
    simpa [Set.Nonempty] using h2

/-- Exact consecutive-gap sets of `A356052` and `A356056` and exact first-difference set of
`Delta(k) = A356056(k) - A356052(k)`. -/
theorem exact_gap_and_difference_sets :
    {g : ℕ | ∃ k : ℕ, 1 ≤ k ∧ a356052 (k + 1) - a356052 k = g} = ({1, 2, 3, 4} : Set ℕ) ∧
    {g : ℕ | ∃ k : ℕ, 1 ≤ k ∧ a356056 (k + 1) - a356056 k = g} = ({1, 2, 3} : Set ℕ) ∧
    {d : ℤ | ∃ k : ℕ, 1 ≤ k ∧ a356081Diff (k + 1) - a356081Diff k = d} =
      ({-3, -2, -1, 0, 1, 2} : Set ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have := a356052_gap_bounds k hk
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨8, by omega, ?_⟩
        rw [exact_chunk_0.2.2.2.2.2.2.2.2.1, show (8 : ℕ) + 1 = 9 from rfl,
          exact_chunk_0.2.2.2.2.2.2.2.2.2.1]
      · refine ⟨2, by omega, ?_⟩
        rw [exact_chunk_0.2.2.1, show (2 : ℕ) + 1 = 3 from rfl, exact_chunk_0.2.2.2.1]
      · refine ⟨16, by omega, ?_⟩
        rw [exact_chunk_1.2.2.2.2.1, show (16 : ℕ) + 1 = 17 from rfl, exact_chunk_1.2.2.2.2.2.1]
      · refine ⟨1, by omega, ?_⟩
        rw [exact_chunk_0.2.1, show (1 : ℕ) + 1 = 2 from rfl, exact_chunk_0.2.2.1]
  · ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, _, rfl⟩
      have := a356056_win1 k
      omega
    · rintro (rfl | rfl | rfl)
      · refine ⟨23, by omega, ?_⟩
        rw [a356056_certB 23 44 62 rfl,
          show (23 : ℕ) + 1 = 24 from rfl,
          a356056_certB 24 45 63 rfl]
      · refine ⟨3, by omega, ?_⟩
        rw [a356056_certB 3 5 7 rfl,
          show (3 : ℕ) + 1 = 4 from rfl,
          a356056_certB 4 7 9 rfl]
      · refine ⟨1, by omega, ?_⟩
        rw [a356056_certB 1 1 1 rfl,
          show (1 : ℕ) + 1 = 2 from rfl,
          a356056_certB 2 3 4 rfl]
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have := a356081Diff_step_bounds k hk
      omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · refine ⟨81, by omega, ?_⟩
        rw [(diff_check_row exact_chunk_7.2.2.2.1
            (a356056_certB 81 155 219 rfl)).1, show (81 : ℕ) + 1 = 82 from rfl,
          (diff_check_row exact_chunk_7.2.2.2.2.1
            (a356056_certB 82 156 220 rfl)).1]; norm_num
      · refine ⟨12, by omega, ?_⟩
        rw [(diff_check_row exact_chunk_0.2.2.2.2.2.2.2.2.2.2.2.2
            (a356056_certB 12 22 31 rfl)).1, show (12 : ℕ) + 1 = 13 from rfl,
          (diff_check_row exact_chunk_1.2.1
            (a356056_certB 13 24 33 rfl)).1]; norm_num
      · refine ⟨1, by omega, ?_⟩
        rw [(diff_check_row exact_chunk_0.2.1
            (a356056_certB 1 1 1 rfl)).1, show (1 : ℕ) + 1 = 2 from rfl,
          (diff_check_row exact_chunk_0.2.2.1
            (a356056_certB 2 3 4 rfl)).1]; norm_num
      · refine ⟨3, by omega, ?_⟩
        rw [(diff_check_row exact_chunk_0.2.2.2.1
            (a356056_certB 3 5 7 rfl)).1, show (3 : ℕ) + 1 = 4 from rfl,
          (diff_check_row exact_chunk_0.2.2.2.2.1
            (a356056_certB 4 7 9 rfl)).1]; norm_num
      · refine ⟨2, by omega, ?_⟩
        rw [(diff_check_row exact_chunk_0.2.2.1
            (a356056_certB 2 3 4 rfl)).1, show (2 : ℕ) + 1 = 3 from rfl,
          (diff_check_row exact_chunk_0.2.2.2.1
            (a356056_certB 3 5 7 rfl)).1]; norm_num
      · refine ⟨8, by omega, ?_⟩
        rw [(diff_check_row exact_chunk_0.2.2.2.2.2.2.2.2.1
            (a356056_certB 8 15 21 rfl)).1, show (8 : ℕ) + 1 = 9 from rfl,
          (diff_check_row exact_chunk_0.2.2.2.2.2.2.2.2.2.1
            (a356056_certB 9 17 24 rfl)).1]; norm_num

/-- Combined unconditional resolution of both conjectures of Clark Kimberling on OEIS A356081
(July 26, 2022): `(1)` `{k >= 1 : A356052(k) = A356056(k)}` is finite with greatest term `188`;
and `(2)` `{A356056(k) - A356052(k) : k >= 1}` contains every integer `m >= -5`. -/
theorem oeis_a356081 :
    (Set.Finite {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} ∧
      IsGreatest {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} 188) ∧
    ∀ m : ℤ, -5 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ (a356056 k : ℤ) - (a356052 k : ℤ) = m := by
  refine ⟨⟨a356081_conjecture_one.1, a356081_conjecture_one.2.1⟩, fun m hm => ?_⟩
  have hmem : m ∈ {z : ℤ | ∃ k : ℕ, 1 ≤ k ∧ a356081Diff k = z} := by
    rw [a356081_conjecture_two]
    exact hm
  exact hmem

end OeisA356081

end
