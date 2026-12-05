/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jamal Rooin and Hossein Dehghan, "Some Monotonicity Properties of Convex Functions with
Applications", arXiv:1310.6698 (v1), https://arxiv.org/abs/1310.6698 (published DOI:
10.1007/s00009-014-0440-z). Original paper copyright (c) 2013 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1310_6698.AlzerBinomial
public import Papers.arxiv_1310_6698.Interlacing
public import Papers.arxiv_1310_6698.Means
public import Papers.arxiv_1310_6698.NormedSpaces
public import Papers.arxiv_1310_6698.PowerMeans
public import Papers.arxiv_1310_6698.RiemannConvergence
public import Papers.arxiv_1310_6698.Trigonometric

import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Some Monotonicity Properties of Convex Functions with Applications (`arXiv:1310.6698v1`)

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of Jamal Rooin and Hossein Dehghan,
*Some Monotonicity Properties of Convex Functions with Applications* (`arXiv:1310.6698v1`,
DOI: `10.1007/s00009-014-0440-z`).

Every definition, theorem, corollary, and remark of Sections 1--3 is formalized with zero custom
axioms or `megatheorem`s, and the closing conjecture of Section 3.3 is proved unconditionally for
all real $x > 2$.

## Main declarations

- **Interlacing-partition inequalities and Riemann-sum monotonicity**
  (`Papers.«arxiv-1310.6698».Interlacing`, `Papers.«arxiv-1310.6698».RiemannConvergence`):
  - `ConvexOn.unifNode`, `ConvexOn.upperRiemannAvg`, `ConvexOn.lowerRiemannAvg`,
    `ConvexOn.rightRiemannSum`, `ConvexOn.leftRiemannSum`, `ConvexOn.extPart`.
  - Theorem 2.1 (`ConvexOn.sum_interlaced_le_left`, `ConvexOn.sum_interlaced_le_right`,
    `StrictConvexOn.sum_interlaced_lt_left`, `StrictConvexOn.sum_interlaced_lt_right`) and
    Remark 2.2 (`ConvexOn.sum_interlaced_le_min`).
  - Corollary 2.3 (`ConvexOn.upperRiemannAvg_succ_le`, `ConvexOn.lowerRiemannAvg_le_succ`,
    `StrictConvexOn.upperRiemannAvg_succ_lt`, `StrictConvexOn.lowerRiemannAvg_lt_succ`).
  - Corollary 2.4 (`ConvexOn.tendsto_upperRiemannAvg`, `ConvexOn.tendsto_lowerRiemannAvg`,
    `ConvexOn.lowerRiemannAvg_le_integral_avg`, `ConvexOn.integral_avg_le_upperRiemannAvg`,
    `StrictConvexOn.lowerRiemannAvg_lt_integral_avg`,
    `StrictConvexOn.integral_avg_lt_upperRiemannAvg`).
  - Corollary 2.5 (`ConvexOn.logConvex_geomAvg_ratio_le_one`,
    `ConvexOn.logConvex_one_le_geomAvg_ratio`, `ConvexOn.logConvex_geomAvg_le_exp_integral`, and
    strict counterparts).
  - Corollary 2.6 and Remark 2.7 (`ConvexOn.rightRiemannSum_diff_bounds`,
    `ConvexOn.leftRiemannSum_diff_bounds`, strict and concave counterparts, and monotonicity of
    $S_n, T_n$).
- **Normed linear space applications** (`Papers.«arxiv-1310.6698».NormedSpaces`):
  - `NormedSpace.convexOn_segment_norm_rpow`, `NormedSpace.strictConvexOn_segment_norm_rpow`,
    `NormedSpace.segment_norm_rpow_ratio_le`, `NormedSpace.segment_norm_rpow_le_ratio`,
    `NormedSpace.segment_norm_rpow_integral_bounds`,
    `NormedSpace.segment_norm_rpow_hermiteHadamard`, and strict versions (Theorem 3.1).
- **Power, logarithmic, identric, and binomial inequalities**
  (`Papers.«arxiv-1310.6698».Means`, `Papers.«arxiv-1310.6698».PowerMeans`,
  `Papers.«arxiv-1310.6698».AlzerBinomial`):
  - `Real.identricMean`, `Real.pLogMean`, `Real.identricMean_eq_exp_integral_log`,
    `Real.pLogMean_rpow_eq_integral`, `Real.tendsto_pLogMean_zero`,
    `Real.tendsto_pLogMean_neg_one`.
  - Theorem 3.2 (`Real.powerSum_ratio_lt_of_gt_one`, `Real.powerSum_lt_ratio_of_gt_one`,
    `Real.powerSum_lt_pLogMean_of_gt_one`, `Real.pLogMean_lt_powerSum_of_gt_one`, and reversed
    counterparts for $0 < r < 1$ and $r < 0$).
  - Theorem 3.3 (`Real.prod_root_ratio_lt`, `Real.lt_prod_root_ratio`,
    `Real.prod_root_lt_identricMean`, `Real.identricMean_lt_prod_root`).
  - Remark 3.4 (`Real.alzer_bennett_refinement_gt_one`, `Real.alzer_bennett_refinement_lt_one`,
    `Real.factorial_root_ge_div_exp`, `Real.bennett_neg_rpow`, `Real.sum_rpow_bounds_gt_one`,
    `Real.sum_rpow_bounds_lt_one`, `Real.sum_rpow_le_of_neg`,
    `Real.tendsto_powerSum_zero_recovers_prod_root`, `Real.minc_sathre_alzer_refinement`).
  - Theorem 3.5 (`Real.kyFan_prod_ratio_lt_one`, `Real.kyFan_one_lt_prod_ratio`,
    `Real.kyFan_identricMean_bounds`, `Real.centralBinom_root_mono`,
    `Real.tendsto_centralBinom_root`, `Real.rooin_hassani_identricMean_bounds`).
- **Trigonometric estimations and proof of the closing conjecture**
  (`Papers.«arxiv-1310.6698».Trigonometric`):
  - Theorem 3.6 (`Real.cot_gt_of_le_pi_div_two`, `Real.cot_lt_of_le_pi_div_two`,
    `Real.sin_div_gt_of_le_pi_div_two`, `Real.sin_div_lt_of_le_pi_div_two`,
    `Real.cot_pi_div_two_mul_bounds`).
  - Remark 3.7 (`Real.tan_pi_div_two_mul_ratio_bounds`, `Real.tan_pi_div_two_mul_bounds`,
    `Real.tan_pi_div_nat_bounds`, `Real.cos_pi_div_nat_bounds`, `Real.sin_pi_div_nat_bounds`,
    `Real.tan_pi_div_nat_isBigO`, `Real.cos_pi_div_nat_isBigO`, `Real.sin_pi_div_nat_isBigO`).
  - Closing Conjecture resolved affirmatively (`Real.tan_pi_div_two_mul_real_bounds`,
    `Real.tan_pi_div_real_bounds`, `Real.cos_pi_div_real_bounds`, `Real.sin_pi_div_real_bounds`).

## Source correspondence

Read against `fivemonotonicity.tex` (`arXiv:1310.6698v1`):

- Section 1 (lines 103--205): `Papers.«arxiv-1310.6698».Interlacing`
- Section 2 (lines 206--355): `Papers.«arxiv-1310.6698».Interlacing`,
  `Papers.«arxiv-1310.6698».RiemannConvergence`
- Section 3.1 (lines 360--393): `Papers.«arxiv-1310.6698».NormedSpaces`
- Section 3.2 (lines 398--588): `Papers.«arxiv-1310.6698».Means`,
  `Papers.«arxiv-1310.6698».PowerMeans`, `Papers.«arxiv-1310.6698».AlzerBinomial`
- Section 3.3 (lines 591--678): `Papers.«arxiv-1310.6698».Trigonometric`

## Formalization notes

None.
-/

public section

namespace NormedSpace

/-- On the strictly convex space `EuclideanSpace ℝ (Fin 2)` with standard basis vectors `e₀, e₁`
and parameters `p = 2, n = 2`, `e₀` and `e₁` are linearly independent and both strict segment-norm
discrete-ratio and integral bounds hold simultaneously. -/
theorem euclideanPlane_segment_norm_strict_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    LinearIndependent ℝ ![e₀, e₁] ∧
      (((2 : ℝ) * ∑ i ∈ Finset.Icc 1 1, ‖((2 - i : ℕ) : ℝ) • e₀ + (i : ℝ) • e₁‖ ^ (2 : ℝ)) /
          (((2 : ℝ) - 1) *
            ∑ i ∈ Finset.Icc 1 2, ‖((3 - i : ℕ) : ℝ) • e₀ + (i : ℝ) • e₁‖ ^ (2 : ℝ))) ^
          (1 / (2 : ℝ)) <
        (2 : ℝ) / 3 ∧
      (∑ i ∈ Finset.Icc 1 1, ‖((2 - i : ℕ) : ℝ) • e₀ + (i : ℝ) • e₁‖ ^ (2 : ℝ)) /
          ((2 : ℝ) ^ (2 : ℝ) * ((2 : ℝ) - 1)) <
        ∫ t in (0 : ℝ)..1, ‖(1 - t) • e₀ + t • e₁‖ ^ (2 : ℝ) := by
  intro e₀ e₁
  have hind : LinearIndependent ℝ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hc
    fin_cases i <;> simpa [e₀, e₁, Fin.sum_univ_two] using h0
  refine ⟨hind, ?_, ?_⟩
  · have h := Papers.arxiv_1310_6698.segment_norm_rpow_ratio_lt
      hind (p := 2) (by norm_num) (n := 2) le_rfl
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using h
  · exact (Papers.arxiv_1310_6698.segment_norm_rpow_integral_strict_bounds
      hind (p := 2) (by norm_num) (m := 2) (n := 2) le_rfl (by omega)).1

end NormedSpace

end
