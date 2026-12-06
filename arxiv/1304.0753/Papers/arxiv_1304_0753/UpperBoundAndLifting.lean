module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacopo D'Aurizio, "A generalization of the Shafer-Fink inequality", arXiv:1304.0753v1 (April 2013;
manuscript dated 02-03-2013), https://arxiv.org/abs/1304.0753. Original paper copyright (c) 2013
Jacopo D'Aurizio, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Sharpened Arctangent Upper Bound, Half-Angle Lifting, and Lagrange Approximation

This module formalizes the cosine Weierstrass/log-series upper bound for `Real.arctan`, the
half-angle lifting principles on intervals, the analysis of the supremum lifting error on bounded
intervals, and the quadratic Lagrange interpolation approximation lifted to `[0, ∞)`.

## Main declarations

* `Papers.arxiv_1304_0753.four_pow_sub_one_mul_zeta_sub_one_le_two`,
  `Papers.arxiv_1304_0753.tendsto_weierstrass_cos_div_prod`,
  `Papers.arxiv_1304_0753.cos_div_one_sub_ge_cos_half`,
  `Papers.arxiv_1304_0753.arctan_lt_pi_mul_div_four_div_pi_add`:
  even-zeta coefficient bound from `π^2 < 10`, Weierstrass product and log-series inequality
  `cos (φ / 2) ≤ cos φ / (1 - 4 φ^2 / π^2)` on `[0, π / 2)`, and the sharp upper bound
  `arctan x < π * x / (4 / π + √2 * √(1 + x^2 + x * √(1 + x^2)))` for `0 < x`.
* `Papers.arxiv_1304_0753.halfAngle`, `Papers.arxiv_1304_0753.halfAngle_def`,
  `Papers.arxiv_1304_0753.liftArctan`, `Papers.arxiv_1304_0753.liftArctan_def`,
  `Papers.arxiv_1304_0753.arctan_two_mul_halfAngle_eq`,
  `Papers.arxiv_1304_0753.arctan_lift_bounds`,
  `Papers.arxiv_1304_0753.div_three_add_sq_le_arctan_of_mem_Icc`,
  `Papers.arxiv_1304_0753.shaferFink_of_mem_Ioi`:
  the half-angle substitution `u / (1 + √(1 + u^2))`, double-angle arctangent identity on `ℝ`,
  two-sided lifting from `[0, 1]` to `(0, ∞)`, and the `[0, 1]` rational bounds yielding the
  Shafer–Fink inequality.
* `Papers.arxiv_1304_0753.halfAngle_image_Ioi`, `Papers.arxiv_1304_0753.halfAngle_image_Ioo`,
  `Papers.arxiv_1304_0753.halfAngle_image_Ioo_inv`,
  `Papers.arxiv_1304_0753.bddAbove_liftArctan_sub_arctan_Ioi_iff`,
  `Papers.arxiv_1304_0753.bddAbove_liftArctan_sub_arctan_Ioi_of_Ioi`,
  `Papers.arxiv_1304_0753.sSup_liftArctan_sub_arctan_Ioi`,
  `Papers.arxiv_1304_0753.sSup_liftArctan_sub_arctan_Ioo`,
  `Papers.arxiv_1304_0753.sSup_liftArctan_sub_arctan_Ioo_inv`,
  `Papers.arxiv_1304_0753.exists_counterexample_lemma2_Ioo`:
  image characterizations of `halfAngle`, boundedness preservation, `sSup` lifting identities on
  `(0, ∞)` and `(0, t)`, and a continuous bounded-error counterexample to the literal `(0, t)`
  vs `(0, 2t/(1-t^2))` endpoint placement.
* `Papers.arxiv_1304_0753.lagrangeApprox`, `Papers.arxiv_1304_0753.lagrangeApprox_def`,
  `Papers.arxiv_1304_0753.lagrangeApprox_eq`, `Papers.arxiv_1304_0753.lagrangeApprox_zero`,
  `Papers.arxiv_1304_0753.lagrangeApprox_sqrt_two_sub_one`,
  `Papers.arxiv_1304_0753.lagrangeApprox_one`,
  `Papers.arxiv_1304_0753.abs_lagrangeApprox_sub_arctan_lt`,
  `Papers.arxiv_1304_0753.two_mul_lagrangeApprox_halfAngle_eq`,
  `Papers.arxiv_1304_0753.lagrange_lift_abs_sub_lt`:
  the quadratic Lagrange interpolant at `0`, `√2 - 1`, `1`, its uniform error bound `< 1 / 230` on
  `[0, 1]`, and the lifted global uniform bound `< 1 / 115` on `[0, ∞)`.

## Source correspondence

All references are to `main.tex` (`arXiv:1304.0753v1`, April 2013; manuscript dated `02-03-2013`,
lines 151–226):
- Theorem 4 (lines 154–185): `arctan_lt_pi_mul_div_four_div_pi_add` and supporting lemmas
  `four_pow_sub_one_mul_zeta_sub_one_le_two`, `tendsto_weierstrass_cos_div_prod`,
  `cos_div_one_sub_ge_cos_half`.
- Lemma 1 (lines 188–200) and Shafer–Fink application (lines 201–204): `halfAngle`,
  `liftArctan`, `arctan_two_mul_halfAngle_eq`, `arctan_lift_bounds`,
  `div_three_add_sq_le_arctan_of_mem_Icc`, `shaferFink_of_mem_Ioi`.
- Lemma 2 (lines 206–213): `halfAngle_image_Ioi`, `sSup_liftArctan_sub_arctan_Ioi`,
  `sSup_liftArctan_sub_arctan_Ioo`, `sSup_liftArctan_sub_arctan_Ioo_inv`,
  `exists_counterexample_lemma2_Ioo` (see `README.md`, `## Formalization Notes`, for the
  finite-interval endpoint discrepancy and Theorem 4 proof indexing note).
- Lagrange interpolation and Theorem 5 (lines 217–226): `lagrangeApprox`,
  `abs_lagrangeApprox_sub_arctan_lt`, `two_mul_lagrangeApprox_halfAngle_eq`,
  `lagrange_lift_abs_sub_lt`.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_1304_0753

/-! ### Weierstrass cosine bound and sharpened arctangent upper bound -/

private lemma hasSum_zeta_shift {m : ℕ} (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (2 * m))⁻¹)
      ((4 : ℝ) ^ m * |(bernoulli (2 * m) : ℝ)| * π ^ (2 * m) /
        (2 * ((2 * m).factorial : ℝ))) := by
  have hz := hasSum_zeta_nat (by omega : m ≠ 0)
  have hshift := (hasSum_nat_add_iff' 1).mpr hz
  have hm0 : 2 * m ≠ 0 := by omega
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ (2 * m) = 0 := by simp [hm0]
  rw [Finset.sum_range_one, h0, sub_zero] at hshift
  refine hshift.congr_fun ?_ |>.trans_eq ?_
  · intro k; push_cast; rw [one_div]
  · have h2pow : (2 : ℝ) ^ (2 * m - 1) = (4 : ℝ) ^ m / 2 := by
      have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
      rw [← h4, eq_div_iff (two_ne_zero' ℝ), ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
    have hfac : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
    rw [Real.abs_bernoulli_two_mul m hm, h2pow]
    field_simp [hfac]

private lemma four_pow_sub_one_mul_zeta_sub_one_le_rhs {m : ℕ} (hm : 1 ≤ m) :
    ((4 : ℝ) ^ m - 1) * ((∑' k : ℕ, ((k + 1 : ℝ) ^ (2 * m))⁻¹) - 1) ≤
      3 * (π ^ 2 / 6) - 3 := by
  have hz := hasSum_zeta_shift hm
  have hodd := Real.hasSum_inv_odd_pow m hm
  set Z : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (2 * m))⁻¹
  have hZ : Z = (4 : ℝ) ^ m * |(bernoulli (2 * m) : ℝ)| * π ^ (2 * m) /
      (2 * ((2 * m).factorial : ℝ)) := hz.tsum_eq
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have hodd_Z : HasSum (fun k : ℕ ↦ (4 : ℝ) ^ m * ((2 * k + 1 : ℝ) ^ (2 * m))⁻¹)
      (((4 : ℝ) ^ m - 1) * Z) := by
    convert hodd.mul_left ((4 : ℝ) ^ m) using 1
    rw [hZ]
    have hfac : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
    field_simp [h4pos.ne', hfac]
  have hshift := (hasSum_nat_add_iff' 1).mpr hodd_Z
  rw [Finset.sum_range_one] at hshift
  have hzero : (4 : ℝ) ^ m * ((2 * (0 : ℕ) + 1 : ℝ) ^ (2 * m))⁻¹ = (4 : ℝ) ^ m := by simp
  rw [hzero] at hshift
  have hseries : HasSum (fun k : ℕ ↦ (4 / (2 * (k : ℝ) + 3) ^ 2) ^ m)
      (((4 : ℝ) ^ m - 1) * Z - (4 : ℝ) ^ m) := by
    refine hshift.congr_fun fun k ↦ ?_
    have hbase : (4 : ℝ) ^ m * ((2 * ((k + 1 : ℕ) : ℝ) + 1) ^ (2 * m))⁻¹ =
        (4 / (2 * (k : ℝ) + 3) ^ 2) ^ m := by
      push_cast
      rw [div_pow, ← pow_mul, mul_comm 2 m, pow_mul, div_eq_mul_inv]
      congr 2; ring
    exact hbase.symm
  have hsq : HasSum (fun k : ℕ ↦ 4 / (2 * (k : ℝ) + 3) ^ 2) (4 * (π ^ 2 / 8 - 1)) := by
    have hs := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_inv_odd_sq.mul_left 4)
    rw [Finset.sum_range_one] at hs
    refine hs.congr_fun ?_ |>.trans_eq ?_
    · intro k; push_cast; rw [div_eq_mul_inv]; congr 2; ring
    · norm_num; ring
  have hle : ((4 : ℝ) ^ m - 1) * Z - (4 : ℝ) ^ m ≤ 4 * (π ^ 2 / 8 - 1) := by
    refine hasSum_le (fun k ↦ ?_) hseries hsq
    have hden : (9 : ℝ) ≤ (2 * (k : ℝ) + 3) ^ 2 := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hle1 : 4 / (2 * (k : ℝ) + 3) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    rw [hm1, pow_succ]
    calc
      (4 / (2 * (k : ℝ) + 3) ^ 2) ^ (m - 1) * (4 / (2 * (k : ℝ) + 3) ^ 2)
        ≤ 1 * (4 / (2 * (k : ℝ) + 3) ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hle1) (by positivity)
      _ = 4 / (2 * (k : ℝ) + 3) ^ 2 := one_mul _
  linarith

/-- For every `m ≥ 1`, `(4 ^ m - 1) * (∑' k : ℕ, ((k + 1 : ℝ) ^ (2 * m))⁻¹ - 1) ≤ 2`, deduced
from the `m = 1` bound `3 * (π ^ 2 / 6) - 3 < 2` using `π ^ 2 < 10`. -/
theorem four_pow_sub_one_mul_zeta_sub_one_le_two {m : ℕ} (hm : 1 ≤ m) :
    ((4 : ℝ) ^ m - 1) * ((∑' k : ℕ, ((k + 1 : ℝ) ^ (2 * m))⁻¹) - 1) ≤ 2 := by
  have hpi_sq : π ^ 2 < 10 := by
    have h := Real.pi_lt_d2
    have hp : 0 < π := Real.pi_pos
    nlinarith
  have hrhs : 3 * (π ^ 2 / 6) - 3 < 2 := by linarith
  exact (four_pow_sub_one_mul_zeta_sub_one_le_rhs hm).trans hrhs.le

/-- Weierstrass infinite product representation of `cos φ / (1 - 4 * φ ^ 2 / π ^ 2)` obtained by
canceling the `k = 0` factor `1 - 4 * φ ^ 2 / π ^ 2`. -/
theorem tendsto_weierstrass_cos_div_prod {φ : ℝ} (hφ : 1 - 4 * φ ^ 2 / π ^ 2 ≠ 0) :
    Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 - 4 * φ ^ 2 / ((2 * (k : ℝ) + 3) * π) ^ 2))
      atTop (𝓝 (Real.cos φ / (1 - 4 * φ ^ 2 / π ^ 2))) := by
  have hshift := (tendsto_add_atTop_iff_nat 1).mpr (Real.tendsto_weierstrass_cos_prod φ)
  have hdiv := hshift.div_const (1 - 4 * φ ^ 2 / π ^ 2)
  refine hdiv.congr fun n ↦ ?_
  rw [Finset.prod_range_succ']
  have h0 : 1 - (2 * φ / ((2 * ((0 : ℕ) : ℝ) + 1) * π)) ^ 2 = 1 - 4 * φ ^ 2 / π ^ 2 := by
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]; ring
  rw [h0, mul_div_cancel_right₀ _ hφ]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  push_cast
  rw [div_pow, mul_pow]
  congr 1
  have hden : (2 * (k : ℝ) + 3) * π = (2 * ((k : ℝ) + 1) + 1) * π := by ring
  rw [hden, mul_pow]
  ring

private lemma logCosCoeff_sub_le_div_four_pow {m : ℕ} (hm : 1 ≤ m) :
    Real.logCosCoeff m - (4 / π ^ 2) ^ m / (m : ℝ) ≤ Real.logCosCoeff m / (4 : ℝ) ^ m := by
  set Z : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ (2 * m))⁻¹
  have hZ : Z = (4 : ℝ) ^ m * |(bernoulli (2 * m) : ℝ)| * π ^ (2 * m) /
      (2 * ((2 * m).factorial : ℝ)) := (hasSum_zeta_shift hm).tsum_eq
  have hlog_eq : Real.logCosCoeff m * ((m : ℝ) * π ^ (2 * m)) = ((4 : ℝ) ^ m - 1) * Z := by
    rw [Real.logCosCoeff_eq_four_pow hm, hZ]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hfac_ne : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hm_ne, hfac_ne]
  have hbound := four_pow_sub_one_mul_zeta_sub_one_le_two hm
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h4ge : (4 : ℝ) ≤ (4 : ℝ) ^ m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hm
  have h4sub_nonneg : (0 : ℝ) ≤ (4 : ℝ) ^ m - 1 := by linarith
  have hmul : ((4 : ℝ) ^ m - 1) * Z ≤ (4 : ℝ) ^ m + 1 := by linarith
  have hsq_le : ((4 : ℝ) ^ m - 1) ^ 2 * Z ≤ (4 : ℝ) ^ (2 * m) := by
    calc
      ((4 : ℝ) ^ m - 1) ^ 2 * Z = ((4 : ℝ) ^ m - 1) * (((4 : ℝ) ^ m - 1) * Z) := by ring
      _ ≤ ((4 : ℝ) ^ m - 1) * ((4 : ℝ) ^ m + 1) :=
        mul_le_mul_of_nonneg_left hmul h4sub_nonneg
      _ = (4 : ℝ) ^ (2 * m) - 1 := by rw [two_mul, pow_add]; ring
      _ ≤ (4 : ℝ) ^ (2 * m) := by linarith
  have hclear : (4 : ℝ) ^ m * (((4 : ℝ) ^ m - 1) * Z - (4 : ℝ) ^ m) ≤
      ((4 : ℝ) ^ m - 1) * Z := by
    have hid : (4 : ℝ) ^ m * (((4 : ℝ) ^ m - 1) * Z - (4 : ℝ) ^ m) - ((4 : ℝ) ^ m - 1) * Z =
        ((4 : ℝ) ^ m - 1) ^ 2 * Z - (4 : ℝ) ^ (2 * m) := by
      rw [two_mul, pow_add]; ring
    linarith
  have hm_pi_pos : 0 < (m : ℝ) * π ^ (2 * m) := by positivity [Real.pi_pos]
  rw [← mul_le_mul_iff_left₀ hm_pi_pos, sub_mul]
  have hterm : (4 / π ^ 2) ^ m / (m : ℝ) * ((m : ℝ) * π ^ (2 * m)) = (4 : ℝ) ^ m := by
    rw [div_pow, ← pow_mul, mul_comm 2 m, pow_mul]
    have hmp : (m : ℝ) ≠ 0 := by positivity
    have hpp : (π ^ m) ^ 2 ≠ 0 := by positivity [Real.pi_pos]
    field_simp [hmp, hpp]
  have hrhs : Real.logCosCoeff m / (4 : ℝ) ^ m * ((m : ℝ) * π ^ (2 * m)) =
      ((4 : ℝ) ^ m - 1) * Z / (4 : ℝ) ^ m := by
    rw [div_mul_eq_mul_div, hlog_eq]
  rw [hlog_eq, hterm, hrhs, le_div_iff₀ h4pos]
  linarith

/-- Cosine quotient bound from the logarithmic series: for `φ ∈ [0, π / 2)`,
`cos (φ / 2) ≤ cos φ / (1 - 4 * φ ^ 2 / π ^ 2)`. -/
theorem cos_div_one_sub_ge_cos_half {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ < π / 2) :
    Real.cos (φ / 2) ≤ Real.cos φ / (1 - 4 * φ ^ 2 / π ^ 2) := by
  have habs_phi : |φ| < π / 2 := abs_lt.mpr ⟨by linarith [Real.pi_pos], hφ1⟩
  have habs_half : |φ / 2| < π / 2 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [Real.pi_pos]
  have hcos_phi_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp habs_phi)
  have hcos_half_pos : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo (abs_lt.mp habs_half)
  have hr_lt : 4 * φ ^ 2 / π ^ 2 < 1 := by
    have hq : 2 * φ / π < 1 := (div_lt_one Real.pi_pos).mpr (by linarith)
    have hq0 : 0 ≤ 2 * φ / π := by positivity [Real.pi_pos]
    have hsq : (2 * φ / π) ^ 2 < 1 := by nlinarith
    have hsq' : 4 * φ ^ 2 / π ^ 2 = (2 * φ / π) ^ 2 := by ring
    linarith
  have hden_pos : 0 < 1 - 4 * φ ^ 2 / π ^ 2 := sub_pos.mpr hr_lt
  have hlog_cos := Real.hasSum_neg_log_cos habs_phi
  have hlog_half : HasSum (fun m : ℕ ↦ Real.logCosCoeff (m + 1) / (4 : ℝ) ^ (m + 1) *
      φ ^ (2 * (m + 1))) (-Real.log (Real.cos (φ / 2))) := by
    refine (Real.hasSum_neg_log_cos habs_half).congr_fun fun m ↦ ?_
    rw [div_pow, show (2 : ℝ) ^ (2 * (m + 1)) = (4 : ℝ) ^ (m + 1) by rw [pow_mul]; norm_num]
    ring
  have hlog_den : HasSum (fun m : ℕ ↦ (4 / π ^ 2) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) *
      φ ^ (2 * (m + 1))) (-Real.log (1 - 4 * φ ^ 2 / π ^ 2)) := by
    have habs_r : |4 * φ ^ 2 / π ^ 2| < 1 := by
      rw [abs_of_nonneg (by positivity [Real.pi_pos])]
      exact hr_lt
    refine (Real.hasSum_pow_div_log_of_abs_lt_one habs_r).congr_fun fun m ↦ ?_
    rw [mul_div_assoc, mul_pow, div_pow, ← pow_mul, mul_comm 2 (m + 1)]
    push_cast
    rw [show (m + 1) * 2 = 2 * (m + 1) by ring]
    ring
  have hsub := hlog_cos.sub hlog_den
  have hsum_le : -Real.log (Real.cos φ) - (-Real.log (1 - 4 * φ ^ 2 / π ^ 2)) ≤
      -Real.log (Real.cos (φ / 2)) := by
    refine hasSum_le (fun m ↦ ?_) hsub hlog_half
    have hcoeff := logCosCoeff_sub_le_div_four_pow (Nat.succ_pos m)
    have hpow : 0 ≤ φ ^ (2 * (m + 1)) := by rw [pow_mul]; positivity
    calc
      Real.logCosCoeff (m + 1) * φ ^ (2 * (m + 1)) -
          (4 / π ^ 2) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) * φ ^ (2 * (m + 1))
        = (Real.logCosCoeff (m + 1) - (4 / π ^ 2) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) *
            φ ^ (2 * (m + 1)) := by ring
      _ ≤ Real.logCosCoeff (m + 1) / (4 : ℝ) ^ (m + 1) * φ ^ (2 * (m + 1)) :=
        mul_le_mul_of_nonneg_right hcoeff hpow
  have hlog_div : Real.log (Real.cos (φ / 2)) ≤
      Real.log (Real.cos φ / (1 - 4 * φ ^ 2 / π ^ 2)) := by
    rw [Real.log_div hcos_phi_pos.ne' hden_pos.ne']
    linarith
  exact (Real.log_le_log_iff hcos_half_pos (div_pos hcos_phi_pos hden_pos)).mp hlog_div

/-- **Theorem 4** (`main.tex:154-158`, sharpened upper bound for `Real.arctan`): for every `x > 0`,
`arctan x < π * x / (4 / π + √2 * √(1 + x ^ 2 + x * √(1 + x ^ 2)))`. -/
theorem arctan_lt_pi_mul_div_four_div_pi_add {x : ℝ} (hx : 0 < x) :
    Real.arctan x < π * x / (4 / π + √2 * √(1 + x ^ 2 + x * √(1 + x ^ 2))) := by
  set θ : ℝ := Real.arctan x
  set φ : ℝ := π / 2 - θ
  have hθ0 : 0 < θ := Real.arctan_pos.mpr hx
  have hθ1 : θ < π / 2 := Real.arctan_lt_pi_div_two x
  have hφ0 : 0 < φ := sub_pos.mpr hθ1
  have hφ1 : φ < π / 2 := sub_lt_self _ hθ0
  have hφ_half_pos : 0 < φ / 2 := half_pos hφ0
  have hcos_half_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_lt : Real.sin (φ / 2) < φ / 2 := Real.sin_lt hφ_half_pos
  have hpi_pos : 0 < π := Real.pi_pos
  have h1sub_pos : 0 < 1 - 2 * φ / π := by
    rw [sub_pos, div_lt_one hpi_pos]; linarith
  have h1add_pos : 0 < 1 + 2 * φ / π := by positivity
  have hcos_div := cos_div_one_sub_ge_cos_half hφ0.le hφ1
  have hfactor : 1 - 4 * φ ^ 2 / π ^ 2 = (1 - 2 * φ / π) * (1 + 2 * φ / π) := by ring
  rw [hfactor, ← div_div, le_div_iff₀ h1add_pos] at hcos_div
  have hstrict : Real.cos (φ / 2) * (4 / π * Real.sin (φ / 2) + 1) <
      Real.cos φ / (1 - 2 * φ / π) := by
    have hmul_sin : 4 / π * Real.sin (φ / 2) + 1 < 1 + 2 * φ / π := by
      have h1 : 4 / π * Real.sin (φ / 2) < 4 / π * (φ / 2) :=
        mul_lt_mul_of_pos_left hsin_lt (by positivity)
      have h2 : 4 / π * (φ / 2) = 2 * φ / π := by ring
      linarith
    exact (mul_lt_mul_of_pos_left hmul_sin hcos_half_pos).trans_le hcos_div
  have hsin_phi : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa [two_mul, add_halves] using Real.sin_two_mul (φ / 2)
  have hden_trig_pos : 0 < 4 / π * Real.sin φ + 2 * Real.cos (φ / 2) := by
    have hsin_nonneg : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ0.le (by linarith)
    positivity
  have htrig_id : 4 / π * Real.sin φ + 2 * Real.cos (φ / 2) =
      2 * (Real.cos (φ / 2) * (4 / π * Real.sin (φ / 2) + 1)) := by
    rw [hsin_phi]; ring
  have htheta_phi : θ < π * Real.cos φ / (4 / π * Real.sin φ + 2 * Real.cos (φ / 2)) := by
    have h1 : Real.cos (φ / 2) * (4 / π * Real.sin (φ / 2) + 1) * (1 - 2 * φ / π) <
        Real.cos φ := (lt_div_iff₀ h1sub_pos).mp hstrict
    have h2 : (π / 2 - φ) * (4 / π * Real.sin φ + 2 * Real.cos (φ / 2)) < π * Real.cos φ := by
      rw [htrig_id]
      have h3 : (π / 2 - φ) * 2 = π * (1 - 2 * φ / π) := by
        field_simp [hpi_pos.ne']
      calc
        (π / 2 - φ) * (2 * (Real.cos (φ / 2) * (4 / π * Real.sin (φ / 2) + 1)))
          = π * (Real.cos (φ / 2) * (4 / π * Real.sin (φ / 2) + 1) * (1 - 2 * φ / π)) := by
            rw [← mul_assoc, h3]; ring
        _ < π * Real.cos φ := mul_lt_mul_of_pos_left h1 hpi_pos
    rw [show π / 2 - φ = θ by simp only [φ]; ring] at h2
    exact (lt_div_iff₀ hden_trig_pos).mpr h2
  have hcos_phi : Real.cos φ = x / √(1 + x ^ 2) := by
    dsimp only [φ, θ]; rw [Real.cos_pi_div_two_sub, Real.sin_arctan]
  have hsin_phi_eq : Real.sin φ = 1 / √(1 + x ^ 2) := by
    dsimp only [φ, θ]; rw [Real.sin_pi_div_two_sub, Real.cos_arctan]
  have hcos_half_sq : (2 * Real.cos (φ / 2)) ^ 2 = 2 + 2 * x / √(1 + x ^ 2) := by
    have hcos_dbl : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
      simpa [two_mul, add_halves] using Real.cos_two_mul (φ / 2)
    rw [hcos_phi] at hcos_dbl
    calc
      (2 * Real.cos (φ / 2)) ^ 2 = 2 * (2 * Real.cos (φ / 2) ^ 2 - 1) + 2 := by ring
      _ = 2 * (x / √(1 + x ^ 2)) + 2 := by rw [hcos_dbl]
      _ = 2 + 2 * x / √(1 + x ^ 2) := by ring
  have hcos_half_sqrt : 2 * Real.cos (φ / 2) = √(2 + 2 * x / √(1 + x ^ 2)) := by
    rw [← hcos_half_sq, Real.sqrt_sq (by positivity)]
  have hs_pos : 0 < √(1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnum_eq : π * Real.cos φ * √(1 + x ^ 2) = π * x := by
    rw [hcos_phi]; field_simp [hs_pos.ne']
  have hden_eq : (4 / π * Real.sin φ + 2 * Real.cos (φ / 2)) * √(1 + x ^ 2) =
      4 / π + √2 * √(1 + x ^ 2 + x * √(1 + x ^ 2)) := by
    rw [hsin_phi_eq, hcos_half_sqrt, add_mul]
    have hfst : 4 / π * (1 / √(1 + x ^ 2)) * √(1 + x ^ 2) = 4 / π := by
      field_simp [hs_pos.ne']
    have hsnd : √(2 + 2 * x / √(1 + x ^ 2)) * √(1 + x ^ 2) =
        √2 * √(1 + x ^ 2 + x * √(1 + x ^ 2)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by norm_num)]
      congr 1
      have hs2 : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
      field_simp [hs_pos.ne']
      calc
        (1 + x ^ 2) * (√(1 + x ^ 2) + x)
          = (1 + x ^ 2) * √(1 + x ^ 2) + x * (1 + x ^ 2) := by ring
        _ = (1 + x ^ 2) * √(1 + x ^ 2) + x * (√(1 + x ^ 2) * √(1 + x ^ 2)) := by rw [hs2]
        _ = √(1 + x ^ 2) * (1 + x ^ 2 + x * √(1 + x ^ 2)) := by ring
    rw [hfst, hsnd]
  have hfrac_eq : π * Real.cos φ / (4 / π * Real.sin φ + 2 * Real.cos (φ / 2)) =
      π * x / (4 / π + √2 * √(1 + x ^ 2 + x * √(1 + x ^ 2))) := by
    rw [← mul_div_mul_right _ _ hs_pos.ne', hnum_eq, hden_eq]
  rwa [← hfrac_eq]

/-! ### Half-angle substitution and lifting bounds -/

/-- Half-angle substitution `u ↦ u / (1 + √(1 + u ^ 2))`, satisfying
`tan (θ / 2) = halfAngle (tan θ)` for `θ ∈ (-π / 2, π / 2)`. -/
@[expose] noncomputable def halfAngle (u : ℝ) : ℝ :=
  u / (1 + √(1 + u ^ 2))

/-- Definitional unfolding of `Papers.arxiv_1304_0753.halfAngle`. -/
theorem halfAngle_def (u : ℝ) : halfAngle u = u / (1 + √(1 + u ^ 2)) :=
  rfl

/-- Half-angle lift of an arctangent approximation `f`, defined by
`liftArctan f u = 2 * f (halfAngle u)`. -/
@[expose] noncomputable def liftArctan (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  2 * f (halfAngle u)

/-- Definitional unfolding of `Papers.arxiv_1304_0753.liftArctan`. -/
theorem liftArctan_def (f : ℝ → ℝ) (u : ℝ) : liftArctan f u = 2 * f (halfAngle u) :=
  rfl

@[simp, grind =]
theorem halfAngle_zero : halfAngle 0 = 0 := by
  simp [halfAngle_def]

@[simp, grind =]
theorem halfAngle_neg (u : ℝ) : halfAngle (-u) = -halfAngle u := by
  simp [halfAngle_def, neg_div]

private lemma one_add_sqrt_pos (u : ℝ) : 0 < 1 + √(1 + u ^ 2) := by
  positivity

@[simp, grind =]
theorem halfAngle_pos_iff {u : ℝ} : 0 < halfAngle u ↔ 0 < u := by
  rw [halfAngle_def, div_pos_iff_of_pos_right (one_add_sqrt_pos u)]

@[simp, grind =]
theorem halfAngle_nonneg_iff {u : ℝ} : 0 ≤ halfAngle u ↔ 0 ≤ u := by
  rw [halfAngle_def, div_nonneg_iff]
  have hden := one_add_sqrt_pos u
  constructor
  · rintro (⟨hu, _⟩ | ⟨_, hbad⟩)
    · exact hu
    · linarith
  · intro hu
    exact Or.inl ⟨hu, hden.le⟩

/-- For every `u : ℝ`, `|halfAngle u| < 1`. -/
theorem abs_halfAngle_lt_one (u : ℝ) : |halfAngle u| < 1 := by
  have hden : 0 < 1 + √(1 + u ^ 2) := one_add_sqrt_pos u
  rw [halfAngle_def, abs_div, abs_of_pos hden, div_lt_one hden]
  have hu : |u| ≤ √(1 + u ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  linarith

/-- For `0 < u`, `halfAngle u ∈ (0, 1)`. -/
theorem halfAngle_mem_Ioo {u : ℝ} (hu : 0 < u) : halfAngle u ∈ Ioo (0 : ℝ) 1 :=
  ⟨halfAngle_pos_iff.mpr hu, (abs_lt.mp (abs_halfAngle_lt_one u)).2⟩

/-- For `0 ≤ u`, `halfAngle u ∈ [0, 1]`. -/
theorem halfAngle_mem_Icc {u : ℝ} (hu : 0 ≤ u) : halfAngle u ∈ Icc (0 : ℝ) 1 :=
  ⟨halfAngle_nonneg_iff.mpr hu, (abs_lt.mp (abs_halfAngle_lt_one u)).2.le⟩

/-- Algebraic inverse identity `2 * halfAngle u / (1 - halfAngle u ^ 2) = u` for all `u : ℝ`. -/
theorem two_mul_halfAngle_div_one_sub_sq (u : ℝ) :
    2 * halfAngle u / (1 - halfAngle u ^ 2) = u := by
  rw [halfAngle_def]
  set s : ℝ := √(1 + u ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hden : 1 + s ≠ 0 := by positivity
  have hs2 : s ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hsub : (1 + s) ^ 2 - u ^ 2 = 2 * (1 + s) := by
    calc
      (1 + s) ^ 2 - u ^ 2 = 1 + 2 * s + s ^ 2 - u ^ 2 := by ring
      _ = 1 + 2 * s + (1 + u ^ 2) - u ^ 2 := by rw [hs2]
      _ = 2 * (1 + s) := by ring
  have h1sub : 1 - (u / (1 + s)) ^ 2 = 2 / (1 + s) := by
    rw [div_pow, one_sub_div (pow_ne_zero 2 hden), hsub]
    field_simp [hden]
  rw [h1sub]
  field_simp [hden]

/-- Inverse identity `halfAngle (2 * t / (1 - t ^ 2)) = t` for `|t| < 1`. -/
theorem halfAngle_two_mul_div_one_sub_sq {t : ℝ} (ht : |t| < 1) :
    halfAngle (2 * t / (1 - t ^ 2)) = t := by
  have ht2 : t ^ 2 < 1 := by simpa [sq_abs] using pow_lt_pow_left₀ ht (abs_nonneg t) two_ne_zero
  have hden_pos : 0 < 1 - t ^ 2 := sub_pos.mpr ht2
  have hsq : 1 + (2 * t / (1 - t ^ 2)) ^ 2 = ((1 + t ^ 2) / (1 - t ^ 2)) ^ 2 := by
    field_simp [hden_pos.ne']; ring
  have hsqrt : √(1 + (2 * t / (1 - t ^ 2)) ^ 2) = (1 + t ^ 2) / (1 - t ^ 2) := by
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [halfAngle_def, hsqrt]
  have h1add : 1 + (1 + t ^ 2) / (1 - t ^ 2) = 2 / (1 - t ^ 2) := by
    field_simp [hden_pos.ne']; ring
  rw [h1add]
  field_simp [hden_pos.ne']

/-- Exact half-angle arctangent identity `arctan t = 2 * arctan (halfAngle t)` valid on all of
`ℝ`. -/
theorem arctan_two_mul_halfAngle_eq (t : ℝ) :
    Real.arctan t = 2 * Real.arctan (halfAngle t) := by
  have habs := abs_lt.mp (abs_halfAngle_lt_one t)
  rw [Real.two_mul_arctan habs.1 habs.2, two_mul_halfAngle_div_one_sub_sq t]

/-- Strict monotonicity of `halfAngle` on `ℝ`. -/
theorem halfAngle_strictMono : StrictMono halfAngle := by
  intro a b hab
  have h1 : Real.arctan a < Real.arctan b := Real.arctan_strictMono hab
  rw [arctan_two_mul_halfAngle_eq a, arctan_two_mul_halfAngle_eq b] at h1
  exact Real.arctan_lt_arctan_iff.mp (by linarith)

/-- **Lemma 1** (`main.tex:188-194`): lifting two-sided bounds on `Real.arctan` from `[0, 1]` to
`(0, ∞)`. -/
theorem arctan_lift_bounds {f g : ℝ → ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, f u ≤ Real.arctan u ∧ Real.arctan u ≤ g u)
    {x : ℝ} (hx : 0 < x) :
    2 * f (halfAngle x) ≤ Real.arctan x ∧ Real.arctan x ≤ 2 * g (halfAngle x) := by
  obtain ⟨hl, hr⟩ := h (halfAngle x) (halfAngle_mem_Icc hx.le)
  rw [arctan_two_mul_halfAngle_eq x]
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of `u ↦ (3 + u ^ 2) * Real.arctan u / u` on `(0, 1]`. -/
theorem strictMonoOn_three_add_sq_mul_arctan_div :
    StrictMonoOn (fun u : ℝ ↦ (3 + u ^ 2) * Real.arctan u / u) (Ioc (0 : ℝ) 1) := by
  let N : ℝ → ℝ := fun u ↦ (u ^ 4 - 2 * u ^ 2 - 3) * Real.arctan u + u ^ 3 + 3 * u
  have hN_deriv : ∀ u : ℝ, HasDerivAt N
      (4 * u * (u - (1 - u ^ 2) * Real.arctan u)) u := by
    intro u
    have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 4 - 2 * s ^ 2 - 3) (4 * u ^ 3 - 4 * u) u :=
      (((hasDerivAt_pow 4 u).fun_sub ((hasDerivAt_pow 2 u).const_mul 2)).sub_const 3).congr_deriv
        (by norm_num; ring)
    have harctan : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := Real.hasDerivAt_arctan u
    have hmul := hpoly.fun_mul harctan
    have hpow3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * u ^ 2) u :=
      (hasDerivAt_pow 3 u).congr_deriv (by norm_num)
    have hlin3 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 u := by
      simpa using (hasDerivAt_id u).const_mul 3
    refine ((hmul.fun_add hpow3).fun_add hlin3).congr_deriv ?_
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    have hid : (u ^ 4 - 2 * u ^ 2 - 3) * (1 / (1 + u ^ 2)) + (3 * u ^ 2 + 3) =
        4 * u ^ 2 := by
      field_simp [h1u]; ring
    calc
      (4 * u ^ 3 - 4 * u) * Real.arctan u +
          (u ^ 4 - 2 * u ^ 2 - 3) * (1 / (1 + u ^ 2)) + 3 * u ^ 2 + 3
        = (4 * u ^ 3 - 4 * u) * Real.arctan u + 4 * u ^ 2 := by linarith [hid]
      _ = 4 * u * (u - (1 - u ^ 2) * Real.arctan u) := by ring
  have hN_pos : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < N u := by
    have hN_mono : MonotoneOn N (Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · exact fun u _ ↦ (hN_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        rw [(hN_deriv u).deriv]
        have harc : Real.arctan u ≤ u := Real.arctan_le_self hu.1.le
        have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hle1 : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
        have hbound : (1 - u ^ 2) * Real.arctan u ≤ u :=
          (mul_le_mul_of_nonneg_left harc h1u).trans (mul_le_of_le_one_left hu.1.le hle1)
        exact mul_nonneg (by linarith [hu.1]) (sub_nonneg.mpr hbound)
    intro u hu
    have hN0 : N 0 = 0 := by simp [N]
    have hstrict : 0 < N u := by
      by_contra hle
      push Not at hle
      have hle' : N u ≤ 0 := hle
      have h0u : 0 ≤ N u := hN0 ▸ hN_mono ⟨le_rfl, zero_le_one⟩
        (Ioc_subset_Icc_self hu) hu.1.le
      have hNu0 : N u = 0 := le_antisymm hle' h0u
      have hconst : ∀ v ∈ Icc (0 : ℝ) u, N v = 0 := by
        intro v hv
        have h1 : 0 ≤ N v := hN0 ▸ hN_mono ⟨le_rfl, zero_le_one⟩
          ⟨hv.1, hv.2.trans hu.2⟩ hv.1
        have h2 : N v ≤ 0 := hNu0 ▸ hN_mono ⟨hv.1, hv.2.trans hu.2⟩ (Ioc_subset_Icc_self hu) hv.2
        exact le_antisymm h2 h1
      have hd0 : deriv N (u / 2) = 0 := by
        have hsub : Ioo (0 : ℝ) u ⊆ Icc (0 : ℝ) u := Ioo_subset_Icc_self
        have hev : N =ᶠ[𝓝 (u / 2)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨half_pos hu.1, half_lt_self hu.1⟩] with v hv
          exact hconst v (hsub hv)
        simpa using hev.deriv_eq
      rw [(hN_deriv (u / 2)).deriv] at hd0
      have hu2 : 0 < u / 2 := half_pos hu.1
      have harc : Real.arctan (u / 2) < u / 2 := Real.arctan_lt_self hu2
      have h1u : 0 ≤ 1 - (u / 2) ^ 2 := by nlinarith [hu.1, hu.2]
      have h1u_le : 1 - (u / 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u / 2)]
      have hlt : (1 - (u / 2) ^ 2) * Real.arctan (u / 2) < u / 2 :=
        calc
          (1 - (u / 2) ^ 2) * Real.arctan (u / 2)
            ≤ 1 * Real.arctan (u / 2) :=
              mul_le_mul_of_nonneg_right h1u_le (Real.arctan_nonneg.mpr hu2.le)
          _ < u / 2 := by linarith [harc]
      have hpos : 0 < 4 * (u / 2) * (u / 2 - (1 - (u / 2) ^ 2) * Real.arctan (u / 2)) :=
        mul_pos (by linarith) (sub_pos.mpr hlt)
      linarith
    exact hstrict
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id (fun u hu ↦ hu.1.ne')
    exact Continuous.continuousOn (by fun_prop)
  · intro u hu
    rw [interior_Ioc] at hu
    have hu0 : u ≠ 0 := hu.1.ne'
    have hnum : HasDerivAt (fun s : ℝ ↦ (3 + s ^ 2) * Real.arctan s)
        (2 * u * Real.arctan u + (3 + u ^ 2) / (1 + u ^ 2)) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 3 + s ^ 2) (2 * u) u :=
        ((hasDerivAt_pow 2 u).const_add 3).congr_deriv (by norm_num)
      exact (h1.fun_mul (Real.hasDerivAt_arctan u)).congr_deriv (by ring)
    have hdiv : HasDerivAt (fun y : ℝ ↦ (3 + y ^ 2) * Real.arctan y / y)
        (((2 * u * Real.arctan u + (3 + u ^ 2) / (1 + u ^ 2)) * u -
          (3 + u ^ 2) * Real.arctan u * 1) / u ^ 2) u :=
      hnum.fun_div (hasDerivAt_id u) hu0
    rw [hdiv.deriv]
    have h1u : 1 + u ^ 2 ≠ 0 := by positivity
    have hder : ((2 * u * Real.arctan u + (3 + u ^ 2) / (1 + u ^ 2)) * u -
        (3 + u ^ 2) * Real.arctan u * 1) / u ^ 2 = N u / (u ^ 2 * (1 + u ^ 2)) := by
      simp only [N]
      field_simp [hu0, h1u]
      ring
    rw [hder]
    exact div_pos (hN_pos u (Ioo_subset_Ioc_self hu)) (by positivity)

/-- Rational lower and upper bounds on `[0, 1]`:
`3 * u / (3 + u ^ 2) ≤ Real.arctan u ≤ π * u / (3 + u ^ 2)`. -/
theorem div_three_add_sq_le_arctan_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    3 * u / (3 + u ^ 2) ≤ Real.arctan u ∧ Real.arctan u ≤ π * u / (3 + u ^ 2) := by
  have hden_pos : 0 < 3 + u ^ 2 := by positivity
  constructor
  · have haux : ∀ t : ℝ, 0 ≤ t → t / (1 + t ^ 2) ≤ Real.arctan t := by
      let k : ℝ → ℝ := fun t ↦ Real.arctan t - t / (1 + t ^ 2)
      have hk_deriv : ∀ t : ℝ, HasDerivAt k (2 * t ^ 2 / (1 + t ^ 2) ^ 2) t := by
        intro t
        have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t :=
          ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num)
        have h1 : HasDerivAt (fun s : ℝ ↦ s / (1 + s ^ 2))
            ((1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
          (hasDerivAt_id t).fun_div hden (by positivity)
        refine ((Real.hasDerivAt_arctan t).sub h1).congr_deriv ?_
        have h1t : 1 + t ^ 2 ≠ 0 := by positivity
        field_simp [h1t]; ring
      have hk_mono : MonotoneOn k (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact Continuous.continuousOn (Real.continuous_arctan.sub
            (continuous_id.div (continuous_const.add (continuous_pow 2))
              (fun s ↦ (by positivity : (0 : ℝ) < 1 + s ^ 2).ne')))
        · exact fun t _ ↦ (hk_deriv t).differentiableAt.differentiableWithinAt
        · intro t _
          rw [(hk_deriv t).deriv]
          positivity
      intro t ht
      have hk0 : k 0 = 0 := by simp [k]
      have hkt := hk_mono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
      rw [hk0] at hkt
      exact sub_nonneg.mp hkt
    let m : ℝ → ℝ := fun t ↦ (3 + t ^ 2) * Real.arctan t - 3 * t
    have hm_deriv : ∀ t : ℝ, HasDerivAt m (2 * t * (Real.arctan t - t / (1 + t ^ 2))) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ 3 + s ^ 2) (2 * t) t :=
        ((hasDerivAt_pow 2 t).const_add 3).congr_deriv (by norm_num)
      have h2 := (h1.fun_mul (Real.hasDerivAt_arctan t)).fun_sub ((hasDerivAt_id t).const_mul 3)
      refine h2.congr_deriv ?_
      have h1t : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp [h1t]; ring
    have hm_mono : MonotoneOn m (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact Continuous.continuousOn (by fun_prop)
      · exact fun t _ ↦ (hm_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := ht
        rw [(hm_deriv t).deriv]
        exact mul_nonneg (by linarith) (sub_nonneg.mpr (haux t ht0.le))
    have hm0 : m 0 = 0 := by simp [m]
    have hmu := hm_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu.1 hu.1
    rw [hm0] at hmu
    exact (div_le_iff₀ hden_pos).mpr (by linarith [sub_nonneg.mp hmu])
  · rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simp
    · have hle := strictMonoOn_three_add_sq_mul_arctan_div.monotoneOn
        ⟨hu_pos, hu.2⟩ (right_mem_Ioc.mpr zero_lt_one) hu.2
      have h1 : (3 + (1 : ℝ) ^ 2) * Real.arctan 1 / 1 = π := by
        rw [Real.arctan_one]; ring
      rw [h1, div_le_iff₀ hu_pos] at hle
      exact (le_div_iff₀ hden_pos).mpr (by linarith)

/-- Shafer–Fink double inequality on `(0, ∞)` obtained by applying half-angle lifting to
`div_three_add_sq_le_arctan_of_mem_Icc`. -/
theorem shaferFink_of_mem_Ioi {x : ℝ} (hx : 0 < x) :
    3 * x / (1 + 2 * √(1 + x ^ 2)) ≤ Real.arctan x ∧
      Real.arctan x ≤ π * x / (1 + 2 * √(1 + x ^ 2)) := by
  have h := arctan_lift_bounds (fun _ hu ↦ div_three_add_sq_le_arctan_of_mem_Icc hu) hx
  set s : ℝ := √(1 + x ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have h1s : 1 + s ≠ 0 := by positivity
  have h2s : 1 + 2 * s ≠ 0 := by positivity
  have hid : ∀ c : ℝ, 2 * (c * halfAngle x / (3 + halfAngle x ^ 2)) =
      c * x / (1 + 2 * √(1 + x ^ 2)) := by
    intro c
    rw [halfAngle_def]
    dsimp only [s] at hs2 h1s h2s
    have hpoly : 3 * (1 + √(1 + x ^ 2)) ^ 2 + x ^ 2 =
        2 * (1 + √(1 + x ^ 2)) * (1 + 2 * √(1 + x ^ 2)) := by
      calc
        3 * (1 + √(1 + x ^ 2)) ^ 2 + x ^ 2
          = 3 + 6 * √(1 + x ^ 2) + 3 * √(1 + x ^ 2) ^ 2 + x ^ 2 := by ring
        _ = 3 + 6 * √(1 + x ^ 2) + 3 * (1 + x ^ 2) + x ^ 2 := by rw [hs2]
        _ = 2 * (1 + 3 * √(1 + x ^ 2) + 2 * (1 + x ^ 2)) := by ring
        _ = 2 * (1 + 3 * √(1 + x ^ 2) + 2 * √(1 + x ^ 2) ^ 2) := by rw [hs2]
        _ = 2 * (1 + √(1 + x ^ 2)) * (1 + 2 * √(1 + x ^ 2)) := by ring
    have h3 : 3 + (x / (1 + √(1 + x ^ 2))) ^ 2 =
        (2 * (1 + √(1 + x ^ 2)) * (1 + 2 * √(1 + x ^ 2))) / (1 + √(1 + x ^ 2)) ^ 2 := by
      rw [div_pow, add_div' _ _ _ (pow_ne_zero 2 h1s), hpoly]
    rw [h3]
    field_simp [h1s, h2s]
  rw [hid 3, hid π] at h
  exact h

/-! ### Supremum error lifting and interval-endpoint discrepancy -/

/-- Image of `(0, ∞)` under `halfAngle` is `(0, 1)`. -/
theorem halfAngle_image_Ioi : halfAngle '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact halfAngle_mem_Ioo hu
  · intro ht
    refine ⟨2 * t / (1 - t ^ 2), ?_, halfAngle_two_mul_div_one_sub_sq ?_⟩
    · have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      exact div_pos (mul_pos two_pos ht.1) ht2
    · rw [abs_of_pos ht.1]; exact ht.2

/-- Image of `(0, t)` under `halfAngle` for `0 < t` is `(0, halfAngle t)`. -/
theorem halfAngle_image_Ioo {t : ℝ} (ht : 0 < t) :
    halfAngle '' Ioo (0 : ℝ) t = Ioo (0 : ℝ) (halfAngle t) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨halfAngle_pos_iff.mpr hu.1, halfAngle_strictMono hu.2⟩
  · intro hy
    have hy_lt1 : y < 1 := hy.2.trans (halfAngle_mem_Ioo ht).2
    have hy_abs : |y| < 1 := by rw [abs_of_pos hy.1]; exact hy_lt1
    have hu_pos : 0 < 2 * y / (1 - y ^ 2) :=
      div_pos (mul_pos two_pos hy.1) (by nlinarith [hy.1, hy_lt1])
    refine ⟨2 * y / (1 - y ^ 2), ⟨hu_pos, ?_⟩, halfAngle_two_mul_div_one_sub_sq hy_abs⟩
    rw [← halfAngle_strictMono.lt_iff_lt, halfAngle_two_mul_div_one_sub_sq hy_abs]
    exact hy.2

/-- Image of `(0, 2 * t / (1 - t ^ 2))` under `halfAngle` for `t ∈ (0, 1)` is `(0, t)`. -/
theorem halfAngle_image_Ioo_inv {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    halfAngle '' Ioo (0 : ℝ) (2 * t / (1 - t ^ 2)) = Ioo (0 : ℝ) t := by
  have ht_pos : 0 < 2 * t / (1 - t ^ 2) :=
    div_pos (mul_pos two_pos ht.1) (by nlinarith [ht.1, ht.2])
  rw [halfAngle_image_Ioo ht_pos, halfAngle_two_mul_div_one_sub_sq]
  rw [abs_of_pos ht.1]; exact ht.2

private lemma bddAbove_two_mul_image_iff (A : Set ℝ) :
    BddAbove ((fun y : ℝ ↦ 2 * y) '' A) ↔ BddAbove A := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M / 2, fun x hx ↦ ?_⟩
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr (hM ⟨x, hx, rfl⟩)
  · rintro ⟨M, hM⟩
    refine ⟨2 * M, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (hM hx) (by norm_num)

private lemma sSup_two_mul_image (A : Set ℝ) :
    sSup ((fun y : ℝ ↦ 2 * y) '' A) = 2 * sSup A := by
  by_cases hne : A.Nonempty
  · by_cases hbdd : BddAbove A
    · refine le_antisymm ?_ ?_
      · refine csSup_le (hne.image _) ?_
        rintro y ⟨x, hx, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) (by norm_num)
      · rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
        refine csSup_le hne fun x hx ↦ ?_
        rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
        exact le_csSup ((bddAbove_two_mul_image_iff A).mpr hbdd) ⟨x, hx, rfl⟩
    · have hnb : ¬BddAbove ((fun y : ℝ ↦ 2 * y) '' A) := by
        rwa [bddAbove_two_mul_image_iff]
      rw [Real.sSup_of_not_bddAbove hnb, Real.sSup_of_not_bddAbove hbdd, mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

private lemma image_liftArctan_sub_arctan (f : ℝ → ℝ) (S : Set ℝ) :
    (fun u ↦ |liftArctan f u - Real.arctan u|) '' S =
      (fun y : ℝ ↦ 2 * y) '' ((fun v ↦ |f v - Real.arctan v|) '' (halfAngle '' S)) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨|f (halfAngle u) - Real.arctan (halfAngle u)|, ⟨halfAngle u, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
    dsimp only
    rw [liftArctan_def, arctan_two_mul_halfAngle_eq u, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rintro ⟨_, ⟨v, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    dsimp only
    rw [liftArctan_def, arctan_two_mul_halfAngle_eq u, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Boundedness equivalence for the lifted error on `(0, ∞)` and the original error on `(0, 1)`. -/
theorem bddAbove_liftArctan_sub_arctan_Ioi_iff (f : ℝ → ℝ) :
    BddAbove ((fun u ↦ |liftArctan f u - Real.arctan u|) '' Ioi (0 : ℝ)) ↔
      BddAbove ((fun u ↦ |f u - Real.arctan u|) '' Ioo (0 : ℝ) 1) := by
  rw [image_liftArctan_sub_arctan, halfAngle_image_Ioi, bddAbove_two_mul_image_iff]

/-- If `u ↦ |f u - Real.arctan u|` is bounded above on `(0, ∞)`, then the lifted error
`u ↦ |liftArctan f u - Real.arctan u|` is bounded above on `(0, ∞)`. -/
theorem bddAbove_liftArctan_sub_arctan_Ioi_of_Ioi {f : ℝ → ℝ}
    (hf : BddAbove ((fun u ↦ |f u - Real.arctan u|) '' Ioi (0 : ℝ))) :
    BddAbove ((fun u ↦ |liftArctan f u - Real.arctan u|) '' Ioi (0 : ℝ)) :=
  (bddAbove_liftArctan_sub_arctan_Ioi_iff f).mpr (hf.mono (image_mono Ioo_subset_Ioi_self))

/-- **Lemma 2** (`main.tex:206-213`, global supremum error lifting identity on `(0, ∞)`):
`sSup ((fun u ↦ |liftArctan f u - Real.arctan u|) '' Ioi 0) =`
`2 * sSup ((fun u ↦ |f u - Real.arctan u|) '' Ioo 0 1)`. -/
theorem sSup_liftArctan_sub_arctan_Ioi (f : ℝ → ℝ) :
    sSup ((fun u ↦ |liftArctan f u - Real.arctan u|) '' Ioi (0 : ℝ)) =
      2 * sSup ((fun u ↦ |f u - Real.arctan u|) '' Ioo (0 : ℝ) 1) := by
  rw [image_liftArctan_sub_arctan, halfAngle_image_Ioi, sSup_two_mul_image]

/-- **Lemma 2** (`main.tex:206-213`, corrected finite-interval supremum error lifting identity,
forward endpoint): for `t > 0`, `sSup ((fun u ↦ |liftArctan f u - Real.arctan u|) '' Ioo 0 t) =`
`2 * sSup ((fun u ↦ |f u - Real.arctan u|) '' Ioo 0 (halfAngle t))`. -/
theorem sSup_liftArctan_sub_arctan_Ioo {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    sSup ((fun u ↦ |liftArctan f u - Real.arctan u|) '' Ioo (0 : ℝ) t) =
      2 * sSup ((fun u ↦ |f u - Real.arctan u|) '' Ioo (0 : ℝ) (halfAngle t)) := by
  rw [image_liftArctan_sub_arctan, halfAngle_image_Ioo ht, sSup_two_mul_image]

/-- **Lemma 2** (`main.tex:206-213`, corrected finite-interval supremum error lifting identity,
inverse endpoint): for `t ∈ (0, 1)`,
`sSup ((fun u ↦ |liftArctan f u - Real.arctan u|) '' Ioo 0 (2 * t / (1 - t ^ 2))) =`
`2 * sSup ((fun u ↦ |f u - Real.arctan u|) '' Ioo 0 t)`. -/
theorem sSup_liftArctan_sub_arctan_Ioo_inv {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sSup ((fun u ↦ |liftArctan f u - Real.arctan u|) '' Ioo (0 : ℝ) (2 * t / (1 - t ^ 2))) =
      2 * sSup ((fun u ↦ |f u - Real.arctan u|) '' Ioo (0 : ℝ) t) := by
  rw [image_liftArctan_sub_arctan, halfAngle_image_Ioo_inv ht, sSup_two_mul_image]

/-- Counterexample refuting the literal swapped-endpoint finite-interval claim: taking the
continuous bounded-error function `f u = Real.arctan u + min u 1` (with `‖f - arctan‖_{(0, ∞)} = 1`)
and `t = 1 / 2 ∈ (0, 1)`, the left supremum on `(0, 1 / 2)` is at most `1 / 2`, whereas the right
supremum `2 * ‖f - arctan‖_{(0, 4 / 3)}` equals `2`. -/
theorem exists_counterexample_lemma2_Ioo :
    ∃ (f : ℝ → ℝ) (t : ℝ),
      Continuous f ∧
      BddAbove ((fun u ↦ |f u - Real.arctan u|) '' Ioi (0 : ℝ)) ∧
      t ∈ Ioo (0 : ℝ) 1 ∧
      sSup ((fun u ↦ |liftArctan f u - Real.arctan u|) '' Ioo (0 : ℝ) t) ≠
        2 * sSup ((fun u ↦ |f u - Real.arctan u|) '' Ioo (0 : ℝ) (2 * t / (1 - t ^ 2))) := by
  refine ⟨fun u ↦ Real.arctan u + min u 1, 1 / 2, ?_, ?_, ⟨by norm_num, by norm_num⟩, ?_⟩
  · exact Real.continuous_arctan.add (continuous_id.min continuous_const)
  · refine ⟨1, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hnn : 0 ≤ min u 1 := le_min hu.le (by norm_num)
    simp [abs_of_nonneg hnn]
  · have hhalf_lt : halfAngle (1 / 2) < 1 / 4 := by
      rw [halfAngle_def]
      have hsqrt : 1 < √(1 + (1 / 2 : ℝ) ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hden : 2 < 1 + √(1 + (1 / 2 : ℝ) ^ 2) := by linarith
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hL_le : sSup ((fun u ↦ |liftArctan (fun u ↦ Real.arctan u + min u 1) u -
        Real.arctan u|) '' Ioo (0 : ℝ) (1 / 2)) ≤ 1 / 2 := by
      rw [sSup_liftArctan_sub_arctan_Ioo (by norm_num)]
      have hinner : sSup ((fun u ↦ |Real.arctan u + min u 1 - Real.arctan u|) ''
          Ioo (0 : ℝ) (halfAngle (1 / 2))) ≤ 1 / 4 := by
        refine Real.sSup_le ?_ (by norm_num)
        rintro _ ⟨u, hu, rfl⟩
        have hnn : 0 ≤ min u 1 := le_min hu.1.le (by norm_num)
        dsimp only
        rw [add_sub_cancel_left, abs_of_nonneg hnn]
        exact (min_le_left u 1).trans (hu.2.le.trans hhalf_lt.le)
      linarith
    have hR_eq : sSup ((fun u ↦ |Real.arctan u + min u 1 - Real.arctan u|) ''
        Ioo (0 : ℝ) (2 * (1 / 2) / (1 - (1 / 2 : ℝ) ^ 2))) = 1 := by
      have hval : 2 * (1 / 2 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2) = 4 / 3 := by norm_num
      rw [hval]
      refine le_antisymm ?_ ?_
      · refine Real.sSup_le ?_ (by norm_num)
        rintro _ ⟨u, hu, rfl⟩
        have hnn : 0 ≤ min u 1 := le_min hu.1.le (by norm_num)
        dsimp only
        rw [add_sub_cancel_left, abs_of_nonneg hnn]
        exact min_le_right u 1
      · have hbdd : BddAbove ((fun u ↦ |Real.arctan u + min u 1 - Real.arctan u|) ''
            Ioo (0 : ℝ) (4 / 3)) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨u, hu, rfl⟩
          have hnn : 0 ≤ min u 1 := le_min hu.1.le (by norm_num)
          dsimp only
          rw [add_sub_cancel_left, abs_of_nonneg hnn]
          exact min_le_right u 1
        refine le_csSup hbdd ⟨7 / 6, ⟨by norm_num, by norm_num⟩, ?_⟩
        norm_num
    linarith

/-! ### Quadratic Lagrange interpolation and global lifted approximation -/

/-- Quadratic Lagrange interpolation polynomial for `Real.arctan` at nodes `0`, `√2 - 1`, and `1`:
`(π / 4) * (x * (x - √2 + 1) / (2 - √2)) + (π / 8) * (x * (x - 1) / ((√2 - 1) * (√2 - 2)))`. -/
@[expose] noncomputable def lagrangeApprox (x : ℝ) : ℝ :=
  (π / 4) * (x * (x - √2 + 1) / (2 - √2)) +
    (π / 8) * (x * (x - 1) / ((√2 - 1) * (√2 - 2)))

/-- Definitional unfolding of `Papers.arxiv_1304_0753.lagrangeApprox`. -/
theorem lagrangeApprox_def (x : ℝ) :
    lagrangeApprox x =
      (π / 4) * (x * (x - √2 + 1) / (2 - √2)) +
        (π / 8) * (x * (x - 1) / ((√2 - 1) * (√2 - 2))) :=
  rfl

private lemma sqrt_two_sub_one_ne_zero : √2 - 1 ≠ 0 := by
  have h : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private lemma two_sub_sqrt_two_ne_zero : 2 - √2 ≠ 0 := by
  have h : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

private lemma sqrt_two_sub_two_ne_zero : √2 - 2 ≠ 0 := by
  have h : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Simplified algebraic form of `lagrangeApprox`:
`lagrangeApprox x = (π / 16) * x * (4 + √2 - √2 * x)`. -/
theorem lagrangeApprox_eq (x : ℝ) :
    lagrangeApprox x = (π / 16) * x * (4 + √2 - √2 * x) := by
  rw [lagrangeApprox_def]
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv1 : (2 - √2)⁻¹ = (2 + √2) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    have hmul : (2 - √2) * ((2 + √2) / 2) = (4 - √2 ^ 2) / 2 := by ring
    rw [hmul, hs2]; norm_num
  have hinv2 : ((√2 - 1) * (√2 - 2))⁻¹ = -(4 + 3 * √2) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      (√2 - 1) * (√2 - 2) * (-(4 + 3 * √2) / 2)
        = (-3 * (√2 ^ 2 * √2) + 5 * √2 ^ 2 + 6 * √2 - 8) / 2 := by ring
      _ = (-3 * (2 * √2) + 5 * 2 + 6 * √2 - 8) / 2 := by rw [hs2]
      _ = 1 := by ring
  rw [show x * (x - √2 + 1) / (2 - √2) = x * (x - √2 + 1) * (2 - √2)⁻¹ from div_eq_mul_inv _ _,
    show x * (x - 1) / ((√2 - 1) * (√2 - 2)) =
      x * (x - 1) * ((√2 - 1) * (√2 - 2))⁻¹ from div_eq_mul_inv _ _,
    hinv1, hinv2]
  calc
    π / 4 * (x * (x - √2 + 1) * ((2 + √2) / 2)) +
        π / 8 * (x * (x - 1) * (-(4 + 3 * √2) / 2))
      = π / 16 * x * (2 * (x - √2 + 1) * (2 + √2) - (x - 1) * (4 + 3 * √2)) := by ring
    _ = π / 16 * x * (8 - √2 * x + √2 - 2 * √2 ^ 2) := by ring
    _ = π / 16 * x * (4 + √2 - √2 * x) := by rw [hs2]; ring

@[simp, grind =]
theorem lagrangeApprox_zero : lagrangeApprox 0 = 0 := by
  simp [lagrangeApprox_def]

/-- Exact node value `lagrangeApprox (√2 - 1) = π / 8`. -/
theorem lagrangeApprox_sqrt_two_sub_one : lagrangeApprox (√2 - 1) = π / 8 := by
  rw [lagrangeApprox_def]
  have h1 : √2 - 1 - √2 + 1 = 0 := by ring
  have hden : (√2 - 1) * (√2 - 2) ≠ 0 :=
    mul_ne_zero sqrt_two_sub_one_ne_zero sqrt_two_sub_two_ne_zero
  rw [h1, mul_zero, zero_div, mul_zero, zero_add]
  have h2 : (√2 - 1) * (√2 - 1 - 1) = (√2 - 1) * (√2 - 2) := by ring
  rw [h2, div_self hden, mul_one]

@[simp, grind =]
theorem lagrangeApprox_one : lagrangeApprox 1 = π / 4 := by
  rw [lagrangeApprox_def]
  have hden : 2 - √2 ≠ 0 := two_sub_sqrt_two_ne_zero
  have h1 : 1 * (1 - √2 + 1) = 2 - √2 := by ring
  rw [sub_self, mul_zero, zero_div, mul_zero, add_zero, h1, div_self hden, mul_one]

/-- Exact value `Real.arctan (√2 - 1) = π / 8`. -/
theorem arctan_sqrt_two_sub_one : Real.arctan (√2 - 1) = π / 8 := by
  have h1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hmul := Real.two_mul_arctan (x := √2 - 1) (by linarith) (by linarith)
  have hid : 2 * (√2 - 1) / (1 - (√2 - 1) ^ 2) = 1 := by
    have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden : 1 - (√2 - 1) ^ 2 = 2 * √2 - 2 := by linarith
    rw [hden]
    have hne : 2 * √2 - 2 ≠ 0 := by linarith
    field_simp [hne]
  rw [hid, Real.arctan_one] at hmul
  linarith

private lemma odd_arctan_taylor_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1) ≤
      Real.arctan x := by
  let S : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1)
  have hS_deriv : ∀ t : ℝ, HasDerivAt S
      (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * t ^ (2 * k)) t := by
    intro t
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow := (hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)
    have hdiv := hpow.div_const (2 * (k : ℝ) + 1)
    refine hdiv.congr_deriv ?_
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hk]
  have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.arctan s - S s)
      (t ^ (4 * m) / (1 + t ^ 2)) t := by
    intro t
    refine ((Real.hasDerivAt_arctan t).sub (hS_deriv t)).congr_deriv ?_
    have hgeom : (1 + t ^ 2) * ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * t ^ (2 * k) =
        1 - t ^ (4 * m) := by
      have hterm : ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * t ^ (2 * k) =
          ∑ k ∈ Finset.range (2 * m), (-(t ^ 2)) ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_mul, ← mul_pow, neg_one_mul]
      rw [hterm, show 1 + t ^ 2 = 1 - -(t ^ 2) by ring, mul_comm, geom_sum_mul_neg]
      have heven : (-(t ^ 2)) ^ (2 * m) = t ^ (4 * m) := by
        rw [neg_pow, Even.neg_one_pow (even_two_mul m), one_mul, ← pow_mul,
          show 2 * (2 * m) = 4 * m by ring]
      rw [heven]
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [h1t]
    linarith
  have hmono : MonotoneOn (fun s ↦ Real.arctan s - S s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun t _ ↦ (hdiff_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hdiff_deriv t).deriv]
      positivity
  have h0 : Real.arctan 0 - S 0 = 0 := by simp [S]
  have h := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp only at h
  rw [h0] at h
  exact sub_nonneg.mp h

private lemma arctan_le_even_taylor (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤
      ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1) := by
  let S : ℝ → ℝ := fun t ↦
    ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1)
  have hS_deriv : ∀ t : ℝ, HasDerivAt S
      (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) t := by
    intro t
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hpow := (hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)
    have hdiv := hpow.div_const (2 * (k : ℝ) + 1)
    refine hdiv.congr_deriv ?_
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hk]
  have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ S s - Real.arctan s)
      (t ^ (4 * m + 2) / (1 + t ^ 2)) t := by
    intro t
    refine ((hS_deriv t).sub (Real.hasDerivAt_arctan t)).congr_deriv ?_
    have hgeom : (1 + t ^ 2) * ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * t ^ (2 * k) =
        1 + t ^ (4 * m + 2) := by
      have hterm : ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * t ^ (2 * k) =
          ∑ k ∈ Finset.range (2 * m + 1), (-(t ^ 2)) ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_mul, ← mul_pow, neg_one_mul]
      rw [hterm, show 1 + t ^ 2 = 1 - -(t ^ 2) by ring, mul_comm, geom_sum_mul_neg]
      have hodd : (-(t ^ 2)) ^ (2 * m + 1) = -(t ^ (4 * m + 2)) := by
        rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, ← pow_mul]
        ring
      rw [hodd]; ring
    have h1t : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [h1t]
    linarith
  have hmono : MonotoneOn (fun s ↦ S s - Real.arctan s) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun t _ ↦ (hdiff_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hdiff_deriv t).deriv]
      positivity
  have h0 : S 0 - Real.arctan 0 = 0 := by simp [S]
  have h := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp only at h
  rw [h0] at h
  exact sub_nonneg.mp h

private lemma arctan_ge_poly3 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 ≤ Real.arctan x := by
  have h := odd_arctan_taylor_le 1 hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

private lemma arctan_le_poly5 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 := by
  have h := arctan_le_even_taylor 1 hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

private lemma arctan_ge_poly7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 ≤ Real.arctan x := by
  have h := odd_arctan_taylor_le 2 hx
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

private lemma bernstein_endpoints_pos (n : ℕ) {u v c0 cn : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v) (h0 : 0 < c0) (hn : 0 < cn) :
    0 < c0 * u ^ n + cn * v ^ n := by
  rcases lt_or_eq_of_le hu with hu_pos | hu_zero
  · have hpow : 0 < c0 * u ^ n := by positivity
    have hnonneg : 0 ≤ cn * v ^ n := by positivity
    linarith
  · have hv_pos : 0 < v := by linarith
    have hpow : 0 < cn * v ^ n := by positivity
    have hnonneg : 0 ≤ c0 * u ^ n := by positivity
    linarith

private lemma bernstein5_pos {a b x : ℝ} (c0 c1 c2 c3 c4 c5 : ℝ)
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3) (h4 : 0 < c4) (h5 : 0 < c5) :
    0 < c0 * (b - x) ^ 5 + c1 * (b - x) ^ 4 * (x - a) + c2 * (b - x) ^ 3 * (x - a) ^ 2 +
      c3 * (b - x) ^ 2 * (x - a) ^ 3 + c4 * (b - x) * (x - a) ^ 4 + c5 * (x - a) ^ 5 := by
  have hmain := bernstein_endpoints_pos 5 (sub_nonneg.mpr hxb) (sub_nonneg.mpr hax)
    (by linarith) h0 h5
  have hmid : 0 ≤ c1 * (b - x) ^ 4 * (x - a) + c2 * (b - x) ^ 3 * (x - a) ^ 2 +
      c3 * (b - x) ^ 2 * (x - a) ^ 3 + c4 * (b - x) * (x - a) ^ 4 := by
    have hu : 0 ≤ b - x := sub_nonneg.mpr hxb
    have hv : 0 ≤ x - a := sub_nonneg.mpr hax
    positivity
  linarith

private lemma bernstein6_pos {a b x : ℝ} (c0 c1 c2 c3 c4 c5 c6 : ℝ)
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3)
    (h4 : 0 < c4) (h5 : 0 < c5) (h6 : 0 < c6) :
    0 < c0 * (b - x) ^ 6 + c1 * (b - x) ^ 5 * (x - a) + c2 * (b - x) ^ 4 * (x - a) ^ 2 +
      c3 * (b - x) ^ 3 * (x - a) ^ 3 + c4 * (b - x) ^ 2 * (x - a) ^ 4 +
      c5 * (b - x) * (x - a) ^ 5 + c6 * (x - a) ^ 6 := by
  have hmain := bernstein_endpoints_pos 6 (sub_nonneg.mpr hxb) (sub_nonneg.mpr hax)
    (by linarith) h0 h6
  have hmid : 0 ≤ c1 * (b - x) ^ 5 * (x - a) + c2 * (b - x) ^ 4 * (x - a) ^ 2 +
      c3 * (b - x) ^ 3 * (x - a) ^ 3 + c4 * (b - x) ^ 2 * (x - a) ^ 4 +
      c5 * (b - x) * (x - a) ^ 5 := by
    have hu : 0 ≤ b - x := sub_nonneg.mpr hxb
    have hv : 0 ≤ x - a := sub_nonneg.mpr hax
    positivity
  linarith

private lemma bernstein7_pos {a b x : ℝ} (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ)
    (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (h0 : 0 < c0) (h1 : 0 < c1) (h2 : 0 < c2) (h3 : 0 < c3)
    (h4 : 0 < c4) (h5 : 0 < c5) (h6 : 0 < c6) (h7 : 0 < c7) :
    0 < c0 * (b - x) ^ 7 + c1 * (b - x) ^ 6 * (x - a) + c2 * (b - x) ^ 5 * (x - a) ^ 2 +
      c3 * (b - x) ^ 4 * (x - a) ^ 3 + c4 * (b - x) ^ 3 * (x - a) ^ 4 +
      c5 * (b - x) ^ 2 * (x - a) ^ 5 + c6 * (b - x) * (x - a) ^ 6 + c7 * (x - a) ^ 7 := by
  have hmain := bernstein_endpoints_pos 7 (sub_nonneg.mpr hxb) (sub_nonneg.mpr hax)
    (by linarith) h0 h7
  have hmid : 0 ≤ c1 * (b - x) ^ 6 * (x - a) + c2 * (b - x) ^ 5 * (x - a) ^ 2 +
      c3 * (b - x) ^ 4 * (x - a) ^ 3 + c4 * (b - x) ^ 3 * (x - a) ^ 4 +
      c5 * (b - x) ^ 2 * (x - a) ^ 5 + c6 * (b - x) * (x - a) ^ 6 := by
    have hu : 0 ≤ b - x := sub_nonneg.mpr hxb
    have hv : 0 ≤ x - a := sub_nonneg.mpr hax
    positivity
  linarith

private lemma pi_lt_31416 : π < 31416 / 10000 := by
  have h := Real.pi_lt_d4; norm_num at h ⊢; exact h

private lemma pi_gt_31415 : (31415 / 10000 : ℝ) < π := by
  have h := Real.pi_gt_d4; norm_num at h ⊢; exact h

private lemma sqrt_two_lt_approx : √2 < 141422 / 100000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt_two_gt_approx : (141421 / 100000 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma lagrangeApprox_upper_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    lagrangeApprox x - Real.arctan x < 1 / 230 := by
  have hp_le : lagrangeApprox x ≤
      (31416 / 10000 / 16) * (4 * x + (141422 / 100000) * x * (1 - x)) := by
    rw [lagrangeApprox_eq]
    have hx1' : 0 ≤ x * (1 - x) := by nlinarith
    rw [show (π / 16) * x * (4 + √2 - √2 * x) = (π / 16) * (4 * x + √2 * (x * (1 - x))) by ring]
    have hinner : 4 * x + √2 * (x * (1 - x)) ≤ 4 * x + (141422 / 100000) * (x * (1 - x)) :=
      add_le_add_right (mul_le_mul_of_nonneg_right sqrt_two_lt_approx.le hx1') _
    calc
      (π / 16) * (4 * x + √2 * (x * (1 - x)))
        ≤ (31416 / 10000 / 16) * (4 * x + √2 * (x * (1 - x))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right pi_lt_31416.le (by norm_num))
            (by positivity)
      _ ≤ (31416 / 10000 / 16) * (4 * x + (141422 / 100000) * (x * (1 - x))) :=
          mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ = (31416 / 10000 / 16) * (4 * x + (141422 / 100000) * x * (1 - x)) := by ring
  have h7 := arctan_ge_poly7 hx0
  suffices hpoly : 0 < 1 / 230 - ((31416 / 10000 / 16) *
      (4 * x + (141422 / 100000) * x * (1 - x)) -
      (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7)) by linarith
  rcases le_or_gt x (1 / 8) with hle1 | hgt1
  · have hbern := bernstein7_pos (a := (0 : ℝ)) (b := 1 / 8) (x := x)
      (1 / 230) (4149111769 / 184000000000) (71144053143 / 1472000000000)
      (48521112061 / 883200000000) (3113485921 / 88320000000) (3683855793 / 294400000000)
      (9826324451 / 4416000000000) (309298957127 / 1978368000000000) (by norm_num) hx0 hle1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hid : (1 / 8 - 0 : ℝ) ^ 7 * (1 / 230 - ((31416 / 10000 / 16) *
        (4 * x + (141422 / 100000) * x * (1 - x)) -
        (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7))) =
        (1 / 230) * (1 / 8 - x) ^ 7 + (4149111769 / 184000000000) * (1 / 8 - x) ^ 6 * (x - 0) +
        (71144053143 / 1472000000000) * (1 / 8 - x) ^ 5 * (x - 0) ^ 2 +
        (48521112061 / 883200000000) * (1 / 8 - x) ^ 4 * (x - 0) ^ 3 +
        (3113485921 / 88320000000) * (1 / 8 - x) ^ 3 * (x - 0) ^ 4 +
        (3683855793 / 294400000000) * (1 / 8 - x) ^ 2 * (x - 0) ^ 5 +
        (9826324451 / 4416000000000) * (1 / 8 - x) * (x - 0) ^ 6 +
        (309298957127 / 1978368000000000) * (x - 0) ^ 7 := by ring
    rw [← hid] at hbern; exact pos_of_mul_pos_right hbern (by norm_num)
  · rcases le_or_gt x (1 / 6) with hle2 | hgt2
    · have hbern := bernstein7_pos (a := (1 / 8 : ℝ)) (b := 1 / 6) (x := x)
        (309298957127 / 1978368000000000) (50692588637 / 70656000000000)
        (13706738111 / 10598400000000) (27531871849 / 23846400000000)
        (13423638131 / 23846400000000) (77127268829 / 357696000000000)
        (3508287163 / 33534000000000) (8319529069 / 281685600000000) (by norm_num) hgt1.le hle2
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hid : (1 / 6 - 1 / 8 : ℝ) ^ 7 * (1 / 230 - ((31416 / 10000 / 16) *
          (4 * x + (141422 / 100000) * x * (1 - x)) -
          (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7))) =
          (309298957127 / 1978368000000000) * (1 / 6 - x) ^ 7 +
          (50692588637 / 70656000000000) * (1 / 6 - x) ^ 6 * (x - 1 / 8) +
          (13706738111 / 10598400000000) * (1 / 6 - x) ^ 5 * (x - 1 / 8) ^ 2 +
          (27531871849 / 23846400000000) * (1 / 6 - x) ^ 4 * (x - 1 / 8) ^ 3 +
          (13423638131 / 23846400000000) * (1 / 6 - x) ^ 3 * (x - 1 / 8) ^ 4 +
          (77127268829 / 357696000000000) * (1 / 6 - x) ^ 2 * (x - 1 / 8) ^ 5 +
          (3508287163 / 33534000000000) * (1 / 6 - x) * (x - 1 / 8) ^ 6 +
          (8319529069 / 281685600000000) * (x - 1 / 8) ^ 7 := by ring
      rw [← hid] at hbern; exact pos_of_mul_pos_right hbern (by norm_num)
    · rcases le_or_gt x (1 / 4) with hle3 | hgt3
      · have hbern := bernstein7_pos (a := (1 / 6 : ℝ)) (b := 1 / 4) (x := x)
          (8319529069 / 281685600000000) (27564496693 / 67068000000000)
          (239503445321 / 89424000000000) (5363643347 / 662400000000)
          (7630439407 / 596160000000) (915182033 / 82800000000)
          (2740548017 / 552000000000) (14075667269 / 15456000000000) (by norm_num) hgt2.le hle3
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have hid : (1 / 4 - 1 / 6 : ℝ) ^ 7 * (1 / 230 - ((31416 / 10000 / 16) *
            (4 * x + (141422 / 100000) * x * (1 - x)) -
            (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7))) =
            (8319529069 / 281685600000000) * (1 / 4 - x) ^ 7 +
            (27564496693 / 67068000000000) * (1 / 4 - x) ^ 6 * (x - 1 / 6) +
            (239503445321 / 89424000000000) * (1 / 4 - x) ^ 5 * (x - 1 / 6) ^ 2 +
            (5363643347 / 662400000000) * (1 / 4 - x) ^ 4 * (x - 1 / 6) ^ 3 +
            (7630439407 / 596160000000) * (1 / 4 - x) ^ 3 * (x - 1 / 6) ^ 4 +
            (915182033 / 82800000000) * (1 / 4 - x) ^ 2 * (x - 1 / 6) ^ 5 +
            (2740548017 / 552000000000) * (1 / 4 - x) * (x - 1 / 6) ^ 6 +
            (14075667269 / 15456000000000) * (x - 1 / 6) ^ 7 := by ring
        rw [← hid] at hbern; exact pos_of_mul_pos_right hbern (by norm_num)
      · have hbern := bernstein7_pos (a := (1 / 4 : ℝ)) (b := 1 / 2) (x := x)
          (14075667269 / 15456000000000) (2927011609 / 276000000000)
          (552072333 / 11500000000) (4021084247 / 36800000000)
          (10150242763 / 73600000000) (36153826827 / 368000000000)
          (10210122149 / 276000000000) (11001897149 / 1932000000000) (by norm_num) hgt3.le hx1
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num)
        have hid : (1 / 2 - 1 / 4 : ℝ) ^ 7 * (1 / 230 - ((31416 / 10000 / 16) *
            (4 * x + (141422 / 100000) * x * (1 - x)) -
            (x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7))) =
            (14075667269 / 15456000000000) * (1 / 2 - x) ^ 7 +
            (2927011609 / 276000000000) * (1 / 2 - x) ^ 6 * (x - 1 / 4) +
            (552072333 / 11500000000) * (1 / 2 - x) ^ 5 * (x - 1 / 4) ^ 2 +
            (4021084247 / 36800000000) * (1 / 2 - x) ^ 4 * (x - 1 / 4) ^ 3 +
            (10150242763 / 73600000000) * (1 / 2 - x) ^ 3 * (x - 1 / 4) ^ 4 +
            (36153826827 / 368000000000) * (1 / 2 - x) ^ 2 * (x - 1 / 4) ^ 5 +
            (10210122149 / 276000000000) * (1 / 2 - x) * (x - 1 / 4) ^ 6 +
            (11001897149 / 1932000000000) * (x - 1 / 4) ^ 7 := by ring
        rw [← hid] at hbern; exact pos_of_mul_pos_right hbern (by norm_num)

private lemma lagrangeApprox_lower_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.arctan x - lagrangeApprox x < 1 / 230 := by
  have hp_ge : (31415 / 10000 / 16 : ℝ) *
      (4 * x + (141421 / 100000) * x * (1 - x)) ≤ lagrangeApprox x := by
    rw [lagrangeApprox_eq]
    have hx1' : 0 ≤ x * (1 - x) := by nlinarith
    rw [show (π / 16) * x * (4 + √2 - √2 * x) = (π / 16) * (4 * x + √2 * (x * (1 - x))) by ring]
    have hinner : 4 * x + (141421 / 100000) * (x * (1 - x)) ≤ 4 * x + √2 * (x * (1 - x)) :=
      add_le_add_right (mul_le_mul_of_nonneg_right sqrt_two_gt_approx.le hx1') _
    calc
      (31415 / 10000 / 16 : ℝ) * (4 * x + (141421 / 100000) * x * (1 - x))
        = (31415 / 10000 / 16) * (4 * x + (141421 / 100000) * (x * (1 - x))) := by ring
      _ ≤ (31415 / 10000 / 16) * (4 * x + √2 * (x * (1 - x))) :=
          mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ ≤ (π / 16) * (4 * x + √2 * (x * (1 - x))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right pi_gt_31415.le (by norm_num))
            (by positivity)
  have h5 := arctan_le_poly5 hx0
  suffices hpoly : 0 < 1 / 230 - ((x - x ^ 3 / 3 + x ^ 5 / 5) -
      (31415 / 10000 / 16) * (4 * x + (141421 / 100000) * x * (1 - x))) by linarith
  have hbern := bernstein5_pos (a := (0 : ℝ)) (b := 1 / 2) (x := x)
    (1 / 230) (7840207289 / 147200000000) (29485051023 / 294400000000)
    (58317996803 / 883200000000) (4047101867 / 176640000000) (1651421867 / 883200000000)
    (by norm_num) hx0 hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hid : (1 / 2 - 0 : ℝ) ^ 5 * (1 / 230 - ((x - x ^ 3 / 3 + x ^ 5 / 5) -
      (31415 / 10000 / 16) * (4 * x + (141421 / 100000) * x * (1 - x)))) =
      (1 / 230) * (1 / 2 - x) ^ 5 + (7840207289 / 147200000000) * (1 / 2 - x) ^ 4 * (x - 0) +
      (29485051023 / 294400000000) * (1 / 2 - x) ^ 3 * (x - 0) ^ 2 +
      (58317996803 / 883200000000) * (1 / 2 - x) ^ 2 * (x - 0) ^ 3 +
      (4047101867 / 176640000000) * (1 / 2 - x) * (x - 0) ^ 4 +
      (1651421867 / 883200000000) * (x - 0) ^ 5 := by ring
  rw [← hid] at hbern; exact pos_of_mul_pos_right hbern (by norm_num)

private lemma arctan_eq_pi_div_four_sub {x : ℝ} (hx0 : 0 ≤ x) :
    Real.arctan x = π / 4 - Real.arctan ((1 - x) / (1 + x)) := by
  have h1x : 0 < 1 + x := by linarith
  have hmul : x * ((1 - x) / (1 + x)) < 1 := by
    rw [← sub_pos]
    have hid : 1 - x * ((1 - x) / (1 + x)) = (1 + x ^ 2) / (1 + x) := by
      field_simp [h1x.ne']; ring
    rw [hid]
    positivity
  have hadd := Real.arctan_add hmul
  have hfrac : (x + (1 - x) / (1 + x)) / (1 - x * ((1 - x) / (1 + x))) = 1 := by
    have hnum : x + (1 - x) / (1 + x) = (1 + x ^ 2) / (1 + x) := by field_simp [h1x.ne']; ring
    have hden : 1 - x * ((1 - x) / (1 + x)) = (1 + x ^ 2) / (1 + x) := by
      field_simp [h1x.ne']; ring
    rw [hnum, hden, div_self (by positivity)]
  rw [hfrac, Real.arctan_one] at hadd
  linarith

private lemma lagrangeApprox_abs_sub_upper_half {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    |lagrangeApprox x - Real.arctan x| < 1 / 230 := by
  set y : ℝ := (1 - x) / (1 + x)
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx1) (by linarith)
  have hy1 : y ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1y_pos : 0 < 1 + y := by linarith
  have hx_eq : x = (1 - y) / (1 + y) := by
    have h1x : 1 + x ≠ 0 := by linarith
    simp only [y]; field_simp [h1x]; ring
  have harctan_eq : Real.arctan x = π / 4 - Real.arctan y :=
    arctan_eq_pi_div_four_sub (by linarith)
  have h3 : y - y ^ 3 / 3 ≤ Real.arctan y := arctan_ge_poly3 hy0
  have h5 : Real.arctan y ≤ y - y ^ 3 / 3 + 1 / 1215 := by
    have h5' := arctan_le_poly5 hy0
    have hy5 : y ^ 5 / 5 ≤ 1 / 1215 := by
      have hpow : y ^ 5 ≤ (1 / 3 : ℝ) ^ 5 := pow_le_pow_left₀ hy0 hy1 5
      linarith
    linarith
  have hp_form : lagrangeApprox x = (π / 16) * (4 * x + √2 * (x * (1 - x))) := by
    rw [lagrangeApprox_eq]; ring
  have hxy_nn : 0 ≤ x * (1 - x) := by nlinarith
  have hx_nn : 0 ≤ x := by linarith
  have hinner_hi : 4 * x + √2 * (x * (1 - x)) ≤
      (4 * (1 - y ^ 2) + 141422 / 100000 * (2 * y * (1 - y))) / (1 + y) ^ 2 := by
    have hstep : 4 * x + √2 * (x * (1 - x)) ≤ 4 * x + (141422 / 100000) * (x * (1 - x)) := by
      gcongr; exact sqrt_two_lt_approx.le
    refine hstep.trans_eq ?_
    rw [hx_eq]; field_simp [h1y_pos.ne']; ring
  have hinner_lo : (4 * (1 - y ^ 2) + 141421 / 100000 * (2 * y * (1 - y))) / (1 + y) ^ 2 ≤
      4 * x + √2 * (x * (1 - x)) := by
    have hstep : 4 * x + (141421 / 100000) * (x * (1 - x)) ≤ 4 * x + √2 * (x * (1 - x)) := by
      gcongr; exact sqrt_two_gt_approx.le
    refine Eq.trans_le ?_ hstep
    rw [hx_eq]; field_simp [h1y_pos.ne']; ring
  have hp_hi : lagrangeApprox x ≤ (31416 / 10000 / 16) *
      ((4 * (1 - y ^ 2) + 141422 / 100000 * (2 * y * (1 - y))) / (1 + y) ^ 2) := by
    rw [hp_form]
    calc
      (π / 16) * (4 * x + √2 * (x * (1 - x)))
        ≤ (31416 / 10000 / 16) * (4 * x + √2 * (x * (1 - x))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right pi_lt_31416.le (by norm_num))
            (by positivity)
      _ ≤ (31416 / 10000 / 16) *
            ((4 * (1 - y ^ 2) + 141422 / 100000 * (2 * y * (1 - y))) / (1 + y) ^ 2) :=
          mul_le_mul_of_nonneg_left hinner_hi (by norm_num)
  have hp_lo : (31415 / 10000 / 16) *
      ((4 * (1 - y ^ 2) + 141421 / 100000 * (2 * y * (1 - y))) / (1 + y) ^ 2) ≤
      lagrangeApprox x := by
    rw [hp_form]
    have h00 : 0 ≤ 4 * (1 - y ^ 2) := by nlinarith [hy0, hy1]
    have h01 : 0 ≤ 2 * y * (1 - y) := by nlinarith [hy0, hy1]
    calc
      (31415 / 10000 / 16) *
          ((4 * (1 - y ^ 2) + 141421 / 100000 * (2 * y * (1 - y))) / (1 + y) ^ 2)
        ≤ (31415 / 10000 / 16) * (4 * x + √2 * (x * (1 - x))) :=
          mul_le_mul_of_nonneg_left hinner_lo (by norm_num)
      _ ≤ (π / 16) * (4 * x + √2 * (x * (1 - x))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right pi_gt_31415.le (by norm_num))
            (by positivity)
  have hub : lagrangeApprox x - Real.arctan x < 1 / 230 := by
    have hbern := bernstein6_pos (a := (0 : ℝ)) (b := 1 / 3) (x := y)
      (782411 / 223560000) (82839415789 / 2794500000000) (188833117367 / 1676700000000)
      (15403939090663 / 75451500000000) (4544187386143 / 25150500000000)
      (959138219069 / 12575250000000) (129477059867 / 9431437500000)
      (by norm_num) hy0 hy1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hid : (1 / 3 - 0 : ℝ) ^ 6 * ((1 + y) ^ 3 *
        (1 / 230 - 1 / 1215 + 31415 / 10000 / 4 - y + y ^ 3 / 3) -
        (31416 / 10000 / 16) * (4 * (1 - y ^ 2) + 141422 / 100000 * (2 * y * (1 - y))) *
          (1 + y)) =
        (782411 / 223560000) * (1 / 3 - y) ^ 6 +
        (82839415789 / 2794500000000) * (1 / 3 - y) ^ 5 * (y - 0) +
        (188833117367 / 1676700000000) * (1 / 3 - y) ^ 4 * (y - 0) ^ 2 +
        (15403939090663 / 75451500000000) * (1 / 3 - y) ^ 3 * (y - 0) ^ 3 +
        (4544187386143 / 25150500000000) * (1 / 3 - y) ^ 2 * (y - 0) ^ 4 +
        (959138219069 / 12575250000000) * (1 / 3 - y) * (y - 0) ^ 5 +
        (129477059867 / 9431437500000) * (y - 0) ^ 6 := by ring
    rw [← hid] at hbern
    have hnum_pos : 0 < (1 + y) ^ 3 * ((1 / 230 - 1 / 1215 + 31415 / 10000 / 4 - y + y ^ 3 / 3) -
        (31416 / 10000 / 16) * ((4 * (1 - y ^ 2) + 141422 / 100000 * (2 * y * (1 - y))) /
          (1 + y) ^ 2)) := by
      have heq : (1 + y) ^ 3 * ((1 / 230 - 1 / 1215 + 31415 / 10000 / 4 - y + y ^ 3 / 3) -
          (31416 / 10000 / 16) * ((4 * (1 - y ^ 2) + 141422 / 100000 * (2 * y * (1 - y))) /
            (1 + y) ^ 2)) =
          (1 + y) ^ 3 * (1 / 230 - 1 / 1215 + 31415 / 10000 / 4 - y + y ^ 3 / 3) -
          (31416 / 10000 / 16) * (4 * (1 - y ^ 2) + 141422 / 100000 * (2 * y * (1 - y))) *
            (1 + y) := by field_simp [h1y_pos.ne']
      rw [heq]; exact pos_of_mul_pos_right hbern (by norm_num)
    have hdiv_pos := pos_of_mul_pos_right hnum_pos (by positivity)
    linarith [pi_gt_31415]
  have hlb : Real.arctan x - lagrangeApprox x < 1 / 230 := by
    have hbern := bernstein6_pos (a := (0 : ℝ)) (b := 1 / 3) (x := y)
      (3977 / 920000) (2773687289 / 110400000000) (3079909867 / 66240000000)
      (123354426163 / 2980800000000) (31366994143 / 993600000000)
      (94681337621 / 4471200000000) (48665830409 / 10060200000000)
      (by norm_num) hy0 hy1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hid : (1 / 3 - 0 : ℝ) ^ 6 * ((1 + y) ^ 3 *
        (1 / 230 - 31416 / 10000 / 4 + y - y ^ 3 / 3) +
        (31415 / 10000 / 16) * (4 * (1 - y ^ 2) + 141421 / 100000 * (2 * y * (1 - y))) *
          (1 + y)) =
        (3977 / 920000) * (1 / 3 - y) ^ 6 +
        (2773687289 / 110400000000) * (1 / 3 - y) ^ 5 * (y - 0) +
        (3079909867 / 66240000000) * (1 / 3 - y) ^ 4 * (y - 0) ^ 2 +
        (123354426163 / 2980800000000) * (1 / 3 - y) ^ 3 * (y - 0) ^ 3 +
        (31366994143 / 993600000000) * (1 / 3 - y) ^ 2 * (y - 0) ^ 4 +
        (94681337621 / 4471200000000) * (1 / 3 - y) * (y - 0) ^ 5 +
        (48665830409 / 10060200000000) * (y - 0) ^ 6 := by ring
    rw [← hid] at hbern
    have hnum_pos : 0 < (1 + y) ^ 3 * ((1 / 230 - 31416 / 10000 / 4 + y - y ^ 3 / 3) +
        (31415 / 10000 / 16) * ((4 * (1 - y ^ 2) + 141421 / 100000 * (2 * y * (1 - y))) /
          (1 + y) ^ 2)) := by
      have heq : (1 + y) ^ 3 * ((1 / 230 - 31416 / 10000 / 4 + y - y ^ 3 / 3) +
          (31415 / 10000 / 16) * ((4 * (1 - y ^ 2) + 141421 / 100000 * (2 * y * (1 - y))) /
            (1 + y) ^ 2)) =
          (1 + y) ^ 3 * (1 / 230 - 31416 / 10000 / 4 + y - y ^ 3 / 3) +
          (31415 / 10000 / 16) * (4 * (1 - y ^ 2) + 141421 / 100000 * (2 * y * (1 - y))) *
            (1 + y) := by field_simp [h1y_pos.ne']
      rw [heq]; exact pos_of_mul_pos_right hbern (by norm_num)
    have hdiv_pos := pos_of_mul_pos_right hnum_pos (by positivity)
    linarith [pi_lt_31416]
  exact abs_lt.mpr ⟨by linarith, hub⟩

/-- Uniform error bound on `[0, 1]` for the quadratic Lagrange interpolant:
`|lagrangeApprox x - Real.arctan x| < 1 / 230` for all `x ∈ [0, 1]`. -/
theorem abs_lagrangeApprox_sub_arctan_lt {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |lagrangeApprox x - Real.arctan x| < 1 / 230 := by
  rcases le_or_gt x (1 / 2) with hx_half | hx_half
  · exact abs_lt.mpr ⟨by linarith [lagrangeApprox_lower_half hx.1 hx_half],
      lagrangeApprox_upper_half hx.1 hx_half⟩
  · exact lagrangeApprox_abs_sub_upper_half hx_half.le hx.2

/-- Algebraic expansion of the lifted quadratic Lagrange interpolant:
`2 * lagrangeApprox (halfAngle x) =`
`π * x * ((4 + √2) * (1 + √(1 + x ^ 2)) - √2 * x) / (8 * (1 + √(1 + x ^ 2)) ^ 2)`. -/
theorem two_mul_lagrangeApprox_halfAngle_eq (x : ℝ) :
    2 * lagrangeApprox (halfAngle x) =
      π * x * ((4 + √2) * (1 + √(1 + x ^ 2)) - √2 * x) / (8 * (1 + √(1 + x ^ 2)) ^ 2) := by
  rw [lagrangeApprox_eq, halfAngle_def]
  have hden : 1 + √(1 + x ^ 2) ≠ 0 := (one_add_sqrt_pos x).ne'
  field_simp [hden]
  ring

/-- **Theorem 5** (`main.tex:222-226`, global uniform Lagrange approximation on `[0, ∞)`): for every
`x ≥ 0`, `|Real.arctan x - π * x * ((4 + √2) * (1 + √(1 + x ^ 2)) - √2 * x) /`
`(8 * (1 + √(1 + x ^ 2)) ^ 2)| < 1 / 115`. -/
theorem lagrange_lift_abs_sub_lt {x : ℝ} (hx : 0 ≤ x) :
    |Real.arctan x -
      π * x * ((4 + √2) * (1 + √(1 + x ^ 2)) - √2 * x) / (8 * (1 + √(1 + x ^ 2)) ^ 2)| <
      1 / 115 := by
  rw [← two_mul_lagrangeApprox_halfAngle_eq x, arctan_two_mul_halfAngle_eq x, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
  have h := abs_lagrangeApprox_sub_arctan_lt (halfAngle_mem_Icc hx)
  linarith

end Papers.arxiv_1304_0753
