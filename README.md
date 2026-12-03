# Complete Resolution of Clark Kimberling's Conjectures on OEIS A356081

Lean 4 and Mathlib (`v4.35.0-rc2`) formalization and companion AMS paper resolving both
conjectures posed by Clark Kimberling on [OEIS A356081](https://oeis.org/A356081) (July 26, 2022)
and establishing the resonance and discrepancy structure of the associated fourfold Beatty
partitions ([OEIS A356052](https://oeis.org/A356052) through A356059).

## Mathematical Summary

Let `r = sqrt 2` (`u(n) = floor(n * r)`, OEIS A001951), `s = 1/2 + sqrt 2` (`v(n) = floor(n * s)`,
OEIS A137803), `r' = 2 + sqrt 2` (OEIS A001952), and `s' = (9 + 4 * sqrt 2) / 7` (OEIS A137804).
Let `a_{52}(k)` (OEIS A356052) be the 1-indexed strictly increasing enumeration of the Beatty
intersection `{u(n) : n >= 1} cap {v(n) : n >= 1}`, let `a_{56}(k) = floor(floor(k * s) * r)`
(OEIS A356056) be the composite Beatty sequence, and put `Delta(k) = a_{56}(k) - a_{52}(k)`. We
prove unconditionally:

1. **Fourfold partitions and single-rotation resonance reduction**
   (`intersection_partition_fourfold`, `composition_partition_fourfold`,
   `single_rotation_resonance_iff`): OEIS A356052--A356055 and OEIS A356056--A356059 each partition
   the positive integers, and the rational relation `7/s - 8/r = -2` reduces `x in A356052`
   (`x >= 1`) to `{x * gamma} in E_0` for `gamma = (10 + sqrt 2) / 14 = [0; 1, 4, 2, 2, ...]` and
   an explicit nine-interval open window `E_0 subset (0, 1)` of Lebesgue measure
   `d_{52} = (18 * sqrt 2 - 15) / 28`, exceeding `d_{56} = (4 - sqrt 2) / 7` by the positive
   resonance defect `Delta_* = (22 * sqrt 2 - 31) / 28 > 0`.
2. **Uniform block drift, Conjecture (1), and unique global minimizers**
   (`pell_block_strict_drift`, `a356052_lt_a356056_of_gt_188`, `a356081_eq_terms`,
   `a356081_conjecture_one`, `a356081Diff_min_and_minimizers`): the convergent
   `p_9 / q_9 = 1801 / 2209` yields `Delta(k + 817) >= Delta(k) + 1` for every `k >= 1`; combined
   with pure integer quadratic certificates, `a_{52}(k) < a_{56}(k)` for all `k >= 189`, OEIS
   A356081 consists of exactly 33 terms with greatest element `188`, and `Delta(k) >= -5` for all
   `k >= 1` with equality solely for `k in {47, 52, 53}`.
3. **Sharp radius-7 discrete IVT, Conjecture (2), fiber finiteness, and difference sets**
   (`discrete_ivt_radius_seven`, `a356081_conjecture_two`, `a356081Diff_fibers_finite`,
   `exact_gap_and_difference_sets`, `oeis_a356081`): classifying the six continuum cells of the
   unit-gap locus `G_0` proves that every `+2` jump from `m - 1` to `m + 1` (`k >= 8`) recovers
   `m` within index distance `7`, giving `{Delta(k) : k >= 1} = {m in Z : m >= -5}`, finite fibers
   for every `m in Z`, and exact consecutive-difference sets `{1, 2, 3, 4}`, `{1, 2, 3}`, and
   `{-3, -2, -1, 0, 1, 2}`.
4. **Ostrowski logarithmic discrepancy, fourfold resonance law, and linear drift**
   (`a356052_ostrowski_discrepancy`, `fourfold_resonance_defect_law`,
   `asymptotic_slopes_and_linear_drift`): `|N_{52}(X) - d_{52} * X| <= 26 * floor(log_2 X) + 30`
   for all `X >= 1`, all eight natural densities in `Q(sqrt 2)` satisfy the pairwise defect
   pattern `(+Delta_*, -Delta_*, -Delta_*, +Delta_*)`, and
   `Delta(k) / k -> (284 - 195 * sqrt 2) / 282 > 0` with `O(log k)` remainder.

## Repository Layout

- `OeisA356081.lean` -- standalone formalization (7,628 lines, 4 Mathlib imports, 21 public
  definitions, 16 exported theorems, and 213 private helper declarations in namespace
  `OeisA356081`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- theorem-statement specification,
  solution re-export, and `comparator` configuration for all 16 exported theorems.
- `paper/oeis_a356081.tex`, `paper/oeis_a356081.pdf` -- companion 13-page AMS paper with
  line-indexed links to all public declarations and key intermediate lemmas.
- `formalization.yaml` -- `v0.4` formalization metadata and statement alignment table.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `docbuild/` -- Lake package and
  `doc-gen4` configuration pinned to `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2`.
- `scripts/`, `test/`, `.github/workflows/ci.yml` -- source hygiene checks, `formalization.yaml`
  validator and test suite, and continuous integration workflow.

## Exported Theorems

All public declarations reside in namespace `OeisA356081` (21 definitions at `#L55`--`#L147` and
16 theorems below):

| Theorem | Line | Summary |
| :--- | :--- | :--- |
| `intersection_partition_fourfold` | `#L463` | Fourfold partition of `N+` by OEIS A356052--A356055 |
| `composition_partition_fourfold` | `#L476` | Fourfold partition of `N+` by OEIS A356056--A356059 |
| `single_rotation_resonance_iff` | `#L689` | `x in A356052 <-> Int.fract (x * gamma) in E_0` (`x >= 1`) |
| `pell_block_strict_drift` | `#L1511` | `Delta(k + 817) >= Delta(k) + 1` for every `k >= 1` |
| `a356052_ostrowski_discrepancy` | `#L1725` | `|N_{52}(X) - d_{52} * X| <= 26 * Nat.log 2 X + 30` (`X >= 1`) |
| `fourfold_resonance_defect_law` | `#L1943` | Eight `Q(sqrt 2)` densities and `(+Delta_*, -Delta_*, -Delta_*, +Delta_*)` law |
| `asymptotic_slopes_and_linear_drift` | `#L2422` | `O(log k)` approximations and `Delta(k) / k -> (284 - 195 * sqrt 2) / 282` |
| `discrete_ivt_radius_seven` | `#L3905` | Sharp radius-7 discrete IVT across every `+2` jump (`k >= 8`) |
| `a356052_lt_a356056_of_gt_188` | `#L7328` | `a_{52}(k) < a_{56}(k)` for every `k >= 189` |
| `a356081_eq_terms` | `#L7342` | Exact 33-element classification `{k >= 1 : a_{52}(k) = a_{56}(k)} = a356081Terms` |
| `a356081_conjecture_one` | `#L7360` | Conjecture (1): finiteness, greatest term `188`, and cardinality `33` |
| `a356081Diff_min_and_minimizers` | `#L7375` | `Delta(k) >= -5` for `k >= 1`, with equality iff `k in {47, 52, 53}` |
| `a356081_conjecture_two` | `#L7417` | Strengthened Conjecture (2): `{Delta(k) : k >= 1} = {m in Z : -5 <= m}` |
| `a356081Diff_fibers_finite` | `#L7502` | Every fiber `{k >= 1 : Delta(k) = m}` is finite; nonempty iff `-5 <= m` |
| `exact_gap_and_difference_sets` | `#L7534` | Exact difference sets `{1, 2, 3, 4}`, `{1, 2, 3}`, `{-3, -2, -1, 0, 1, 2}` |
| `oeis_a356081` | `#L7616` | Combined resolution of Clark Kimberling's Conjectures (1) and (2) |

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py OeisA356081.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

All 16 exported theorems are proved over the four imports `Mathlib.Analysis.Real.Sqrt`,
`Mathlib.Data.Nat.Log`, `Mathlib.Data.Nat.Nth`, and `Mathlib.Data.Set.Card` without `sorry`,
`decide`, `native_decide`, heartbeat overrides, or custom axioms, depending strictly on
`[propext, Classical.choice, Quot.sound]`.

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
