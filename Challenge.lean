module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card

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

theorem intersection_partition_fourfold (x : ℕ) (hx : 1 ≤ x) :
    (InA356052 x ∨ InA356053 x ∨ InA356054 x ∨ InA356055 x) ∧
    ¬ (InA356052 x ∧ InA356053 x) ∧ ¬ (InA356052 x ∧ InA356054 x) ∧
    ¬ (InA356052 x ∧ InA356055 x) ∧ ¬ (InA356053 x ∧ InA356054 x) ∧
    ¬ (InA356053 x ∧ InA356055 x) ∧ ¬ (InA356054 x ∧ InA356055 x) := by
  sorry

theorem composition_partition_fourfold (x : ℕ) (hx : 1 ≤ x) :
    (InSeqRange a356056 x ∨ InSeqRange a356057 x ∨
      InSeqRange a356058 x ∨ InSeqRange a356059 x) ∧
    ¬ (InSeqRange a356056 x ∧ InSeqRange a356057 x) ∧
    ¬ (InSeqRange a356056 x ∧ InSeqRange a356058 x) ∧
    ¬ (InSeqRange a356056 x ∧ InSeqRange a356059 x) ∧
    ¬ (InSeqRange a356057 x ∧ InSeqRange a356058 x) ∧
    ¬ (InSeqRange a356057 x ∧ InSeqRange a356059 x) ∧
    ¬ (InSeqRange a356058 x ∧ InSeqRange a356059 x) := by
  sorry

theorem single_rotation_resonance_iff (x : ℕ) (hx : 1 ≤ x) :
    InA356052 x ↔ InResonanceWindow (Int.fract ((x : ℝ) * resonanceSlope)) := by
  sorry

theorem pell_block_strict_drift (k : ℕ) (hk : 1 ≤ k) :
    a356081Diff k + 1 ≤ a356081Diff (k + 817) := by
  sorry

theorem a356052_ostrowski_discrepancy (X : ℕ) (hX : 1 ≤ X) :
    |(countUpTo InA356052 X : ℝ) - (18 * Real.sqrt 2 - 15) / 28 * (X : ℝ)| ≤
      26 * (Nat.log 2 X : ℝ) + 30 := by
  sorry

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
  sorry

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
  sorry

theorem discrete_ivt_radius_seven (k : ℕ) (m : ℤ) (hk : 8 ≤ k)
    (hprev : a356081Diff (k - 1) = m - 1) (hcur : a356081Diff k = m + 1) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 7 ∧ (a356081Diff (k - j) = m ∨ a356081Diff (k + j) = m) := by
  sorry

theorem a356052_lt_a356056_of_gt_188 (k : ℕ) (hk : 189 ≤ k) :
    a356052 k < a356056 k := by
  sorry

theorem a356081_eq_terms :
    {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} = (a356081Terms : Set ℕ) := by
  sorry

theorem a356081_conjecture_one :
    Set.Finite {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} ∧
    IsGreatest {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} 188 ∧
    Set.ncard {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} = 33 := by
  sorry

theorem a356081Diff_min_and_minimizers :
    (∀ k : ℕ, 1 ≤ k → (-5 : ℤ) ≤ a356081Diff k) ∧
    {k : ℕ | 1 ≤ k ∧ a356081Diff k = -5} = ({47, 52, 53} : Set ℕ) := by
  sorry

theorem a356081_conjecture_two :
    {m : ℤ | ∃ k : ℕ, 1 ≤ k ∧ a356081Diff k = m} = {m : ℤ | -5 ≤ m} := by
  sorry

theorem a356081Diff_fibers_finite (m : ℤ) :
    Set.Finite {k : ℕ | 1 ≤ k ∧ a356081Diff k = m} ∧
    ({k : ℕ | 1 ≤ k ∧ a356081Diff k = m}.Nonempty ↔ -5 ≤ m) := by
  sorry

theorem exact_gap_and_difference_sets :
    {g : ℕ | ∃ k : ℕ, 1 ≤ k ∧ a356052 (k + 1) - a356052 k = g} = ({1, 2, 3, 4} : Set ℕ) ∧
    {g : ℕ | ∃ k : ℕ, 1 ≤ k ∧ a356056 (k + 1) - a356056 k = g} = ({1, 2, 3} : Set ℕ) ∧
    {d : ℤ | ∃ k : ℕ, 1 ≤ k ∧ a356081Diff (k + 1) - a356081Diff k = d} =
      ({-3, -2, -1, 0, 1, 2} : Set ℤ) := by
  sorry

theorem oeis_a356081 :
    (Set.Finite {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} ∧
      IsGreatest {k : ℕ | 1 ≤ k ∧ a356052 k = a356056 k} 188) ∧
    ∀ m : ℤ, -5 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ (a356056 k : ℤ) - (a356052 k : ℤ) = m := by
  sorry

end OeisA356081

end
