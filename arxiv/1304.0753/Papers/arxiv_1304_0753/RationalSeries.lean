module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacopo D'Aurizio, "A generalization of the Shafer-Fink inequality", arXiv:1304.0753v1 (April 2013;
manuscript dated 02-03-2013), https://arxiv.org/abs/1304.0753. Original paper copyright (c) 2013
Jacopo D'Aurizio, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rational Series Around `x = 1`, Machin-Type Formulas, and `s_n`, `t_n`, `w_n` Approximations

Formalization of the rational arctangent series around `x = 1`, its Machin-type and parametric
specializations, and the alternating rational approximants `s_n`, `t_n`, and `w_n` from
`main.tex` (lines 268–302, `arXiv:1304.0753`).

## Main declarations

* `Papers.arxiv_1304_0753.arctanAboutOneTerm`, `Papers.arxiv_1304_0753.arctanAboutOneTerm_def`,
  `Papers.arxiv_1304_0753.arctanAboutOneTerm_one`: series term around `x = 1`.
* `Papers.arxiv_1304_0753.pi_div_four_sub_arctan_sub_sum_eq_integral`,
  `Papers.arxiv_1304_0753.hasSum_arctan_about_one`,
  `Papers.arxiv_1304_0753.arctan_eq_pi_div_four_sub_tsum`:
  integral remainder and `HasSum` expansion on `(1 - √2, 1 + √2)`.
* `Papers.arxiv_1304_0753.hasSum_arctan_inv_five`,
  `Papers.arxiv_1304_0753.arctan_inv_five_eq_tsum`,
  `Papers.arxiv_1304_0753.hasSum_arctan_inv_239`,
  `Papers.arxiv_1304_0753.arctan_inv_239_eq_tsum`,
  `Papers.arxiv_1304_0753.pi_eq_eight_mul_tsum_sub_tsum`,
  `Papers.arxiv_1304_0753.pi_div_four_ne_four_mul_arctan_inv_five_add_arctan_inv_239`,
  `Papers.arxiv_1304_0753.pi_ne_eight_mul_tsum_add_tsum`: Machin specializations, repaired `π`
  series, and disproofs of the literal `+` signs in `arXiv:1304.0753`.
* `Papers.arxiv_1304_0753.hasSum_arctan_one_div_two_mul_sub_one`,
  `Papers.arxiv_1304_0753.arctan_one_div_two_mul_sub_one_eq_tsum`,
  `Papers.arxiv_1304_0753.hasSum_arctan_one_div`, `Papers.arxiv_1304_0753.arctan_one_div_eq_tsum`,
  `Papers.arxiv_1304_0753.hasSum_arctan_Icc`, `Papers.arxiv_1304_0753.arctan_eq_tsum_Icc`:
  parametric specializations for `1 / (2z - 1)` (`1 ≤ z`), `1 / t` (`1 ≤ t`), and `u ∈ [0, 1]`.
* `Papers.arxiv_1304_0753.sApprox`, `Papers.arxiv_1304_0753.sApprox_def`,
  `Papers.arxiv_1304_0753.sApprox_zero`,
  `Papers.arxiv_1304_0753.sApprox_eq_sum_arctanAboutOneTerm`,
  `Papers.arxiv_1304_0753.tApprox`, `Papers.arxiv_1304_0753.tApprox_def`,
  `Papers.arxiv_1304_0753.tApprox_one`,
  `Papers.arxiv_1304_0753.tApprox_eq_pi_div_four_sub_sum`,
  `Papers.arxiv_1304_0753.wApprox`, `Papers.arxiv_1304_0753.wApprox_def`,
  `Papers.arxiv_1304_0753.wApprox_zero`, `Papers.arxiv_1304_0753.wApprox_one`: rational
  approximants `s_n`, `t_n`, `w_n` and their API.
* `Papers.arxiv_1304_0753.arctan_sub_sApprox_eq_integral`,
  `Papers.arxiv_1304_0753.arctan_le_sApprox_of_even`,
  `Papers.arxiv_1304_0753.arctan_lt_sApprox_of_even`,
  `Papers.arxiv_1304_0753.sApprox_le_arctan_of_odd`,
  `Papers.arxiv_1304_0753.sApprox_lt_arctan_of_odd`,
  `Papers.arxiv_1304_0753.abs_arctan_sub_sApprox_le_pow_add_four`,
  `Papers.arxiv_1304_0753.abs_arctan_sub_sApprox_le`: integral remainder, alternating parity, and
  error bounds for `s_n` on `[0, 1]`.
* `Papers.arxiv_1304_0753.arctan_sub_tApprox_eq_integral`,
  `Papers.arxiv_1304_0753.tApprox_le_arctan_of_even`,
  `Papers.arxiv_1304_0753.tApprox_lt_arctan_of_even`,
  `Papers.arxiv_1304_0753.arctan_le_tApprox_of_odd`,
  `Papers.arxiv_1304_0753.arctan_lt_tApprox_of_odd`,
  `Papers.arxiv_1304_0753.abs_arctan_sub_tApprox_le_pow_add_four`,
  `Papers.arxiv_1304_0753.abs_arctan_sub_tApprox_le`: repaired opposite-parity bounds and error
  bounds for `t_n` on `[0, 1]`.
* `Papers.arxiv_1304_0753.tApprox_zero_half_lt_arctan_half`,
  `Papers.arxiv_1304_0753.not_forall_arctan_le_tApprox_zero`,
  `Papers.arxiv_1304_0753.wApprox_zero_inv_hundred_lt_arctan`,
  `Papers.arxiv_1304_0753.arctan_half_lt_wApprox_zero_half`,
  `Papers.arxiv_1304_0753.not_convex_comb_upper_or_lower_bound`: disproofs of the same-parity and
  convex-combination bound claims for `t_n` and `w_n`.
* `Papers.arxiv_1304_0753.abs_wApprox_sub_arctan_le`,
  `Papers.arxiv_1304_0753.abs_two_mul_wApprox_lift_sub_arctan_le`,
  `Papers.arxiv_1304_0753.one_div_twenty_pow_lt_abs_wApprox_lift_one`,
  `Papers.arxiv_1304_0753.one_lt_abs_two_mul_wApprox_lift_neg`,
  `Papers.arxiv_1304_0753.two_mul_wApprox_lift_sign_change`: uniform `1 / 20 ^ n` error bounds
  for `w_n` on `[0, 1]` and its angle-bisection lift on `[0, ∞)`, with counterexamples for the
  omitted factor `2` and negative arguments.

## Source correspondence

* `main.tex` (lines 268–302, `arXiv:1304.0753v1`, April 2013; manuscript dated `02-03-2013`):
  - Line 269: `arctanAboutOneTerm`, `hasSum_arctan_about_one`, `arctan_eq_pi_div_four_sub_tsum`.
  - Lines 271 & 273: `hasSum_arctan_inv_five`, `arctan_inv_five_eq_tsum`,
    `hasSum_arctan_inv_239`, `arctan_inv_239_eq_tsum`.
  - Lines 275 & 277–280: `pi_eq_eight_mul_tsum_sub_tsum`,
    `pi_div_four_ne_four_mul_arctan_inv_five_add_arctan_inv_239`, `pi_ne_eight_mul_tsum_add_tsum`.
  - Lines 282, 284, 286: `hasSum_arctan_one_div_two_mul_sub_one`, `hasSum_arctan_one_div`,
    `hasSum_arctan_Icc`.
  - Lines 288–291: `sApprox`, `arctan_sub_sApprox_eq_integral`, `arctan_le_sApprox_of_even`,
    `sApprox_le_arctan_of_odd`, `abs_arctan_sub_sApprox_le_pow_add_four`,
    `abs_arctan_sub_sApprox_le`.
  - Lines 292–295: `tApprox`, `arctan_sub_tApprox_eq_integral`, `tApprox_le_arctan_of_even`,
    `arctan_le_tApprox_of_odd`, `abs_arctan_sub_tApprox_le_pow_add_four`,
    `abs_arctan_sub_tApprox_le`, `not_forall_arctan_le_tApprox_zero`,
    `not_convex_comb_upper_or_lower_bound`.
  - Lines 296–302: `wApprox`, `abs_wApprox_sub_arctan_le`,
    `abs_two_mul_wApprox_lift_sub_arctan_le`, `one_div_twenty_pow_lt_abs_wApprox_lift_one`,
    `one_lt_abs_two_mul_wApprox_lift_neg`, `two_mul_wApprox_lift_sign_change`.
  See `README.md` (`## Formalization Notes`) for Machin sign, `t_n` parity, convex-combination, and
  lifting-domain discrepancies with compiling counterexamples.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_1304_0753

/-! ### Series expansion around `x = 1` and integral remainder -/

/-- The `j`-th term of the rational power series expansion of `π / 4 - Real.arctan x` around
`x = 1`. -/
@[expose] noncomputable def arctanAboutOneTerm (x : ℝ) (j : ℕ) : ℝ :=
  (-(1 - x) ^ 4 / 4) ^ j *
    ((1 - x) / (2 * (4 * j + 1)) + (1 - x) ^ 2 / (2 * (4 * j + 2)) +
      (1 - x) ^ 3 / (4 * (4 * j + 3)))

/-- Definitional unfolding of `Papers.arxiv_1304_0753.arctanAboutOneTerm`. -/
theorem arctanAboutOneTerm_def (x : ℝ) (j : ℕ) :
    arctanAboutOneTerm x j =
      (-(1 - x) ^ 4 / 4) ^ j *
        ((1 - x) / (2 * (4 * j + 1)) + (1 - x) ^ 2 / (2 * (4 * j + 2)) +
          (1 - x) ^ 3 / (4 * (4 * j + 3))) :=
  rfl

/-- At `x = 1`, every term of `arctanAboutOneTerm` vanishes. -/
@[simp, grind =]
theorem arctanAboutOneTerm_one (j : ℕ) : arctanAboutOneTerm 1 j = 0 := by
  simp [arctanAboutOneTerm]

private lemma one_div_one_add_one_sub_sq (t : ℝ) :
    1 / (1 + (1 - t) ^ 2) = (1 / 2 + t / 2 + t ^ 2 / 4) / (1 + t ^ 4 / 4) := by
  have h1 : 0 < 1 + (1 - t) ^ 2 := by positivity
  have h2 : 0 < 1 + t ^ 4 / 4 := by positivity
  field_simp
  ring

private lemma one_div_one_add_one_sub_sq_sub_sum (N : ℕ) (t : ℝ) :
    1 / (1 + (1 - t) ^ 2) -
        ∑ j ∈ Finset.range N, (-(t ^ 4 / 4)) ^ j * (1 / 2 + t / 2 + t ^ 2 / 4) =
      (-1 : ℝ) ^ N * ((t ^ 4 / 4) ^ N / (1 + (1 - t) ^ 2)) := by
  have hgeom :
      (∑ j ∈ Finset.range N, (-(t ^ 4 / 4)) ^ j) * (1 + t ^ 4 / 4) =
        1 - (-(t ^ 4 / 4)) ^ N := by
    have h := geom_sum_mul (-(t ^ 4 / 4)) N
    linarith
  have hden : 0 < 1 + t ^ 4 / 4 := by positivity
  have hden2 : 0 < 1 + (1 - t) ^ 2 := by positivity
  rw [← Finset.sum_mul]
  have hsum :
      ∑ j ∈ Finset.range N, (-(t ^ 4 / 4)) ^ j =
        (1 - (-(t ^ 4 / 4)) ^ N) / (1 + t ^ 4 / 4) :=
    eq_div_of_mul_eq hden.ne' hgeom
  rw [hsum, one_div_one_add_one_sub_sq t]
  rw [show (-(t ^ 4 / 4)) ^ N = (-1 : ℝ) ^ N * (t ^ 4 / 4) ^ N by rw [neg_eq_neg_one_mul, mul_pow]]
  have hid : (1 + (1 - t) ^ 2) * (1 / 2 + t / 2 + t ^ 2 / 4) = 1 + t ^ 4 / 4 := by ring
  field_simp
  linear_combination ((-1 : ℝ) ^ N * (t ^ 4 / 4) ^ N) * hid

private lemma integral_term_eq_arctanAboutOneTerm (x : ℝ) (j : ℕ) :
    ∫ t in (0 : ℝ)..(1 - x), (-(t ^ 4 / 4)) ^ j * (1 / 2 + t / 2 + t ^ 2 / 4) =
      arctanAboutOneTerm x j := by
  have hfun :
      (fun t : ℝ ↦ (-(t ^ 4 / 4)) ^ j * (1 / 2 + t / 2 + t ^ 2 / 4)) =
        fun t : ℝ ↦ (-1 / 4 : ℝ) ^ j *
          (1 / 2 * t ^ (4 * j) + 1 / 2 * t ^ (4 * j + 1) + 1 / 4 * t ^ (4 * j + 2)) := by
    ext t
    rw [show -(t ^ 4 / 4) = (-1 / 4 : ℝ) * t ^ 4 by ring, mul_pow, ← pow_mul, mul_comm 4 j]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hi0 : IntervalIntegrable (fun t : ℝ ↦ 1 / 2 * t ^ (4 * j)) volume 0 (1 - x) :=
    (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 (1 - x)
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ 1 / 2 * t ^ (4 * j + 1)) volume 0 (1 - x) :=
    (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 (1 - x)
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ 1 / 4 * t ^ (4 * j + 2)) volume 0 (1 - x) :=
    (continuous_const.mul (continuous_pow _)).intervalIntegrable 0 (1 - x)
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
  rw [arctanAboutOneTerm_def, show -(1 - x) ^ 4 / 4 = (-1 / 4 : ℝ) * (1 - x) ^ 4 by ring, mul_pow]
  have hpow1 : (1 - x) ^ (4 * j + 1) = ((1 - x) ^ 4) ^ j * (1 - x) := by
    rw [pow_add, pow_one, ← pow_mul, mul_comm 4 j]
  have hpow2 : (1 - x) ^ (4 * j + 2) = ((1 - x) ^ 4) ^ j * (1 - x) ^ 2 := by
    rw [pow_add, ← pow_mul, mul_comm 4 j]
  have hpow3 : (1 - x) ^ (4 * j + 3) = ((1 - x) ^ 4) ^ j * (1 - x) ^ 3 := by
    rw [pow_add, ← pow_mul, mul_comm 4 j]
  rw [hpow1, hpow2, hpow3]
  have hj1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 4 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hj3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

private lemma integral_one_div_one_add_one_sub_sq (x : ℝ) :
    ∫ t in (0 : ℝ)..(1 - x), 1 / (1 + (1 - t) ^ 2) = π / 4 - Real.arctan x := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ 1 / (1 + s ^ 2)) 1]
  norm_num [integral_one_div_one_add_sq]

/-- Exact integral remainder for the `N`-th partial sum of the series around `x = 1`. -/
theorem pi_div_four_sub_arctan_sub_sum_eq_integral (x : ℝ) (N : ℕ) :
    π / 4 - Real.arctan x - ∑ j ∈ Finset.range N, arctanAboutOneTerm x j =
      (-1 : ℝ) ^ N * ∫ t in (0 : ℝ)..(1 - x), (t ^ 4 / 4) ^ N / (1 + (1 - t) ^ 2) := by
  have hint_main :
      IntervalIntegrable (fun t : ℝ ↦ 1 / (1 + (1 - t) ^ 2)) volume 0 (1 - x) :=
    (continuous_const.div (by fun_prop) fun t ↦ by positivity).intervalIntegrable 0 (1 - x)
  have hint_term : ∀ j ∈ Finset.range N,
      IntervalIntegrable (fun t : ℝ ↦ (-(t ^ 4 / 4)) ^ j * (1 / 2 + t / 2 + t ^ 2 / 4))
        volume 0 (1 - x) := fun j _ ↦
    ((continuous_pow 4 |>.div_const 4 |>.neg.pow j).mul (by fun_prop)).intervalIntegrable 0 (1 - x)
  have hsum_int :
      ∑ j ∈ Finset.range N, arctanAboutOneTerm x j =
        ∫ t in (0 : ℝ)..(1 - x),
          ∑ j ∈ Finset.range N, (-(t ^ 4 / 4)) ^ j * (1 / 2 + t / 2 + t ^ 2 / 4) := by
    rw [intervalIntegral.integral_finsetSum hint_term]
    exact Finset.sum_congr rfl fun j _ ↦ (integral_term_eq_arctanAboutOneTerm x j).symm
  have hsub := intervalIntegral.integral_sub hint_main (IntervalIntegrable.sum _ hint_term)
  simp only [Finset.sum_apply] at hsub
  rw [← integral_one_div_one_add_one_sub_sq x, hsum_int, ← hsub]
  have hcongr :
      (fun t : ℝ ↦ 1 / (1 + (1 - t) ^ 2) -
          ∑ j ∈ Finset.range N, (-(t ^ 4 / 4)) ^ j * (1 / 2 + t / 2 + t ^ 2 / 4)) =
        fun t : ℝ ↦ (-1 : ℝ) ^ N * ((t ^ 4 / 4) ^ N / (1 + (1 - t) ^ 2)) :=
    funext (one_div_one_add_one_sub_sq_sub_sum N)
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- The series expansion of `π / 4 - Real.arctan x` around `x = 1` holds for all
`x ∈ (1 - √2, 1 + √2)`. -/
theorem hasSum_arctan_about_one {x : ℝ} (hx1 : 1 - √2 < x) (hx2 : x < 1 + √2) :
    HasSum (arctanAboutOneTerm x) (π / 4 - Real.arctan x) := by
  set r : ℝ := (1 - x) ^ 4 / 4
  have habs : |1 - x| < √2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsq : (1 - x) ^ 2 < 2 := by
    have h := sq_lt_sq' (a := |1 - x|) (b := √2) (by linarith [abs_nonneg (1 - x)]) habs
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using h
  have hpow4 : (1 - x) ^ 4 < 4 := by
    have hnn : 0 ≤ (1 - x) ^ 2 := sq_nonneg _
    nlinarith
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by simp only [r]; linarith
  set C : ℝ := |1 - x| / 2 + (1 - x) ^ 2 / 2 + |1 - x| ^ 3 / 4
  have hnorm_sum : Summable (fun j : ℕ ↦ ‖arctanAboutOneTerm x j‖) := by
    refine ((summable_geometric_of_lt_one hr0 hr1).mul_left C).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    rw [Real.norm_eq_abs, arctanAboutOneTerm_def, abs_mul, abs_pow, abs_div, abs_neg, abs_pow,
      show |(4 : ℝ)| = 4 by norm_num]
    have hpow_abs : |1 - x| ^ 4 = (1 - x) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [hpow_abs, mul_comm C _]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 j)
    have hj1 : (1 : ℝ) ≤ 4 * (j : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    have hj2 : (1 : ℝ) ≤ 4 * (j : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    have hj3 : (1 : ℝ) ≤ 4 * (j : ℝ) + 3 := by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    have ht1 : |(1 - x) / (2 * (4 * (j : ℝ) + 1))| ≤ |1 - x| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < 4 * (j : ℝ) + 1)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
    have ht2 : |(1 - x) ^ 2 / (2 * (4 * (j : ℝ) + 2))| ≤ (1 - x) ^ 2 / 2 := by
      rw [abs_div, abs_sq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < 4 * (j : ℝ) + 2)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have ht3 : |(1 - x) ^ 3 / (4 * (4 * (j : ℝ) + 3))| ≤ |1 - x| ^ 3 / 4 := by
      rw [abs_div, abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
        abs_of_pos (by positivity : (0 : ℝ) < 4 * (j : ℝ) + 3)]
      exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) 3) (by positivity) (by nlinarith)
    calc
      |(1 - x) / (2 * (4 * (j : ℝ) + 1)) + (1 - x) ^ 2 / (2 * (4 * (j : ℝ) + 2)) +
          (1 - x) ^ 3 / (4 * (4 * (j : ℝ) + 3))|
          ≤ |(1 - x) / (2 * (4 * (j : ℝ) + 1)) + (1 - x) ^ 2 / (2 * (4 * (j : ℝ) + 2))| +
              |(1 - x) ^ 3 / (4 * (4 * (j : ℝ) + 3))| := abs_add_le _ _
      _ ≤ |(1 - x) / (2 * (4 * (j : ℝ) + 1))| + |(1 - x) ^ 2 / (2 * (4 * (j : ℝ) + 2))| +
            |(1 - x) ^ 3 / (4 * (4 * (j : ℝ) + 3))| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |1 - x| / 2 + (1 - x) ^ 2 / 2 + |1 - x| ^ 3 / 4 :=
          add_le_add (add_le_add ht1 ht2) ht3
  have hsumm : Summable (arctanAboutOneTerm x) := hnorm_sum.of_norm
  rw [hsumm.hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ N : ℕ,
      ‖(∑ j ∈ Finset.range N, arctanAboutOneTerm x j) - (π / 4 - Real.arctan x)‖ ≤
        |1 - x| * r ^ N := by
    intro N
    rw [norm_sub_rev, Real.norm_eq_abs, pi_div_four_sub_arctan_sub_sum_eq_integral, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Real.norm_eq_abs]
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) (1 - x),
        ‖(t ^ 4 / 4) ^ N / (1 + (1 - t) ^ 2)‖ ≤ r ^ N := by
      intro t ht
      have ht_uicc : t ∈ Set.uIcc (0 : ℝ) (1 - x) := Set.uIoc_subset_uIcc ht
      have htabs : |t| ≤ |1 - x| := by
        rcases le_total 0 (1 - x) with hle | hle
        · rw [Set.uIcc_of_le hle] at ht_uicc
          rw [abs_of_nonneg ht_uicc.1, abs_of_nonneg hle]
          exact ht_uicc.2
        · rw [Set.uIcc_of_ge hle] at ht_uicc
          rw [abs_of_nonpos ht_uicc.2, abs_of_nonpos hle]
          exact neg_le_neg ht_uicc.1
      have ht4 : t ^ 4 ≤ (1 - x) ^ 4 := by
        have hsqt : t ^ 2 ≤ (1 - x) ^ 2 := by
          simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg t]) htabs
        nlinarith [sq_nonneg t, sq_nonneg (1 - x)]
      have htr : (t ^ 4 / 4) ^ N ≤ r ^ N :=
        pow_le_pow_left₀ (by positivity) (by simp only [r]; linarith) N
      have hden : (1 : ℝ) ≤ 1 + (1 - t) ^ 2 := by linarith [sq_nonneg (1 - t)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hden).trans htr
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa [mul_comm |1 - x|, sub_zero] using hni
  have hlim : Tendsto (fun N : ℕ ↦ |1 - x| * r ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul |1 - x|
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

/-- `tsum` form of `hasSum_arctan_about_one`: for `x ∈ (1 - √2, 1 + √2)`,
`Real.arctan x = π / 4 - ∑' j, arctanAboutOneTerm x j`. -/
theorem arctan_eq_pi_div_four_sub_tsum {x : ℝ} (hx1 : 1 - √2 < x) (hx2 : x < 1 + √2) :
    Real.arctan x = π / 4 - ∑' j : ℕ, arctanAboutOneTerm x j := by
  have hs := (hasSum_arctan_about_one hx1 hx2).tsum_eq
  linarith

/-! ### Machin-type specializations and parametric series -/

private lemma one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_le_two : √2 ≤ 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by norm_num)

private lemma pi_div_four_sub_arctan_eq_arctan_div {x : ℝ} (hx : -1 < x) :
    π / 4 - Real.arctan x = Real.arctan ((1 - x) / (1 + x)) := by
  have hmul : (1 : ℝ) * (-x) < 1 := by linarith
  have hadd := Real.arctan_add hmul
  rw [Real.arctan_one, Real.arctan_neg] at hadd
  simpa [sub_eq_add_neg] using hadd

private lemma one_sub_cayley {u : ℝ} (hu : u ≠ -1) :
    1 - (1 - u) / (1 + u) = 2 * u / (u + 1) := by
  have h1u : 1 + u ≠ 0 := fun h ↦ hu (by linarith)
  have hu1 : u + 1 ≠ 0 := fun h ↦ hu (by linarith)
  field_simp
  ring

private lemma pi_div_four_sub_arctan_cayley {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    π / 4 - Real.arctan ((1 - u) / (1 + u)) = Real.arctan u := by
  have h1u : 0 < 1 + u := by linarith [hu.1]
  have hx0 : 0 ≤ (1 - u) / (1 + u) := div_nonneg (by linarith [hu.2]) h1u.le
  rw [pi_div_four_sub_arctan_eq_arctan_div (by linarith)]
  have hden : 1 + (1 - u) / (1 + u) = 2 / (1 + u) := by
    field_simp
    ring
  rw [hden]
  congr 1
  field_simp
  ring

/-- Series expansion for `Real.arctan (1 / 5)` obtained by setting `x = 2 / 3`. -/
theorem hasSum_arctan_inv_five :
    HasSum
      (fun j : ℕ ↦
        (-1 / 324 : ℝ) ^ j *
          (1 / (6 * (4 * j + 1)) + 1 / (18 * (4 * j + 2)) + 1 / (108 * (4 * j + 3))))
      (Real.arctan (1 / 5)) := by
  have h1 : 1 - √2 < (2 / 3 : ℝ) := by linarith [one_lt_sqrt_two]
  have h2 : (2 / 3 : ℝ) < 1 + √2 := by linarith [one_lt_sqrt_two]
  have hs := hasSum_arctan_about_one h1 h2
  have hval : π / 4 - Real.arctan (2 / 3) = Real.arctan (1 / 5) := by
    rw [pi_div_four_sub_arctan_eq_arctan_div (by norm_num)]
    norm_num
  rw [hval] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [arctanAboutOneTerm_def]
  have hj1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 4 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hj3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- `tsum` form of `hasSum_arctan_inv_five`. -/
theorem arctan_inv_five_eq_tsum :
    Real.arctan (1 / 5) =
      ∑' j : ℕ,
        (-1 / 324 : ℝ) ^ j *
          (1 / (6 * (4 * j + 1)) + 1 / (18 * (4 * j + 2)) + 1 / (108 * (4 * j + 3))) :=
  hasSum_arctan_inv_five.tsum_eq.symm

/-- Series expansion for `Real.arctan (1 / 239)` obtained by setting `x = 119 / 120`. -/
theorem hasSum_arctan_inv_239 :
    HasSum
      (fun j : ℕ ↦
        (-1 / 829440000 : ℝ) ^ j *
          (1 / (240 * (4 * j + 1)) + 1 / (28800 * (4 * j + 2)) + 1 / (6912000 * (4 * j + 3))))
      (Real.arctan (1 / 239)) := by
  have h1 : 1 - √2 < (119 / 120 : ℝ) := by linarith [one_lt_sqrt_two]
  have h2 : (119 / 120 : ℝ) < 1 + √2 := by linarith [one_lt_sqrt_two]
  have hs := hasSum_arctan_about_one h1 h2
  have hval : π / 4 - Real.arctan (119 / 120) = Real.arctan (1 / 239) := by
    rw [pi_div_four_sub_arctan_eq_arctan_div (by norm_num)]
    norm_num
  rw [hval] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [arctanAboutOneTerm_def]
  have hj1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 4 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hj3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- `tsum` form of `hasSum_arctan_inv_239`. -/
theorem arctan_inv_239_eq_tsum :
    Real.arctan (1 / 239) =
      ∑' j : ℕ,
        (-1 / 829440000 : ℝ) ^ j *
          (1 / (240 * (4 * j + 1)) + 1 / (28800 * (4 * j + 2)) + 1 / (6912000 * (4 * j + 3))) :=
  hasSum_arctan_inv_239.tsum_eq.symm

private lemma four_mul_arctan_inv_239_eq_tsum :
    4 * Real.arctan (1 / 239) =
      ∑' j : ℕ,
        (-1 / 829440000 : ℝ) ^ j *
          (1 / (60 * (4 * j + 1)) + 1 / (7200 * (4 * j + 2)) + 1 / (1728000 * (4 * j + 3))) := by
  rw [arctan_inv_239_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hj1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 4 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hj3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- Repaired Machin series for `π` (with subtraction rather than addition). -/
theorem pi_eq_eight_mul_tsum_sub_tsum :
    π =
      8 *
          (∑' j : ℕ,
            (-1 / 324 : ℝ) ^ j *
              (1 / (3 * (4 * j + 1)) + 1 / (9 * (4 * j + 2)) + 1 / (54 * (4 * j + 3)))) -
        ∑' j : ℕ,
          (-1 / 829440000 : ℝ) ^ j *
            (1 / (60 * (4 * j + 1)) + 1 / (7200 * (4 * j + 2)) + 1 / (1728000 * (4 * j + 3))) := by
  have hmachin : 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = π / 4 := by
    simpa [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hs5 :
      2 * Real.arctan (1 / 5) =
        ∑' j : ℕ,
          (-1 / 324 : ℝ) ^ j *
            (1 / (3 * (4 * j + 1)) + 1 / (9 * (4 * j + 2)) + 1 / (54 * (4 * j + 3))) := by
    rw [arctan_inv_five_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    have hj1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : 4 * (j : ℝ) + 2 ≠ 0 := by positivity
    have hj3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  linarith [four_mul_arctan_inv_239_eq_tsum]

/-- Refutation of the sign-flipped Machin identity:
`π / 4 ≠ 4 * Real.arctan (1 / 5) + Real.arctan (1 / 239)`. -/
theorem pi_div_four_ne_four_mul_arctan_inv_five_add_arctan_inv_239 :
    π / 4 ≠ 4 * Real.arctan (1 / 5) + Real.arctan (1 / 239) := by
  have hmachin : 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = π / 4 := by
    simpa [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have hpos : 0 < Real.arctan (1 / 239) := Real.arctan_pos.mpr (by norm_num)
  linarith

/-- Refutation of the sign-flipped Machin series sum for `π`. -/
theorem pi_ne_eight_mul_tsum_add_tsum :
    π ≠
      8 *
          (∑' j : ℕ,
            (-1 / 324 : ℝ) ^ j *
              (1 / (3 * (4 * j + 1)) + 1 / (9 * (4 * j + 2)) + 1 / (54 * (4 * j + 3)))) +
        ∑' j : ℕ,
          (-1 / 829440000 : ℝ) ^ j *
            (1 / (60 * (4 * j + 1)) + 1 / (7200 * (4 * j + 2)) + 1 / (1728000 * (4 * j + 3))) := by
  have hpos : 0 < Real.arctan (1 / 239) := Real.arctan_pos.mpr (by norm_num)
  linarith [pi_eq_eight_mul_tsum_sub_tsum, four_mul_arctan_inv_239_eq_tsum]

/-- Parametric series expansion for `Real.arctan (1 / (2 * z - 1))` valid for all `1 ≤ z`. -/
theorem hasSum_arctan_one_div_two_mul_sub_one {z : ℝ} (hz : 1 ≤ z) :
    HasSum
      (fun j : ℕ ↦
        (-1 / (4 * z ^ 4)) ^ j *
          (1 / (2 * z * (4 * j + 1)) + 1 / (2 * z ^ 2 * (4 * j + 2)) +
            1 / (4 * z ^ 3 * (4 * j + 3))))
      (Real.arctan (1 / (2 * z - 1))) := by
  have hz_pos : 0 < z := by linarith
  have hx0 : 0 ≤ (z - 1) / z := div_nonneg (by linarith) hz_pos.le
  have hx1_lt : (z - 1) / z < 1 := (div_lt_one hz_pos).mpr (by linarith)
  have hlow : 1 - √2 < (z - 1) / z := by linarith [one_lt_sqrt_two]
  have hhigh : (z - 1) / z < 1 + √2 := by linarith [one_lt_sqrt_two]
  have hs := hasSum_arctan_about_one hlow hhigh
  have hval : π / 4 - Real.arctan ((z - 1) / z) = Real.arctan (1 / (2 * z - 1)) := by
    rw [pi_div_four_sub_arctan_eq_arctan_div (by linarith)]
    have hden : 1 + (z - 1) / z = (2 * z - 1) / z := by
      field_simp
      ring
    rw [hden]
    congr 1
    have h2z : 2 * z - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hval] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [arctanAboutOneTerm_def]
  have h1sub : 1 - (z - 1) / z = 1 / z := by field_simp; ring
  have hbase : -(1 / z) ^ 4 / 4 = -1 / (4 * z ^ 4) := by field_simp
  rw [h1sub, hbase]
  have hj1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 4 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hj3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  field_simp

/-- `tsum` form of `hasSum_arctan_one_div_two_mul_sub_one`. -/
theorem arctan_one_div_two_mul_sub_one_eq_tsum {z : ℝ} (hz : 1 ≤ z) :
    Real.arctan (1 / (2 * z - 1)) =
      ∑' j : ℕ,
        (-1 / (4 * z ^ 4)) ^ j *
          (1 / (2 * z * (4 * j + 1)) + 1 / (2 * z ^ 2 * (4 * j + 2)) +
            1 / (4 * z ^ 3 * (4 * j + 3))) :=
  (hasSum_arctan_one_div_two_mul_sub_one hz).tsum_eq.symm

/-- Parametric series expansion for `Real.arctan (1 / t)` valid for all `1 ≤ t`. -/
theorem hasSum_arctan_one_div {t : ℝ} (ht : 1 ≤ t) :
    HasSum
      (fun j : ℕ ↦
        (-4 / (t + 1) ^ 4) ^ j *
          (1 / ((t + 1) * (4 * j + 1)) + 2 / ((t + 1) ^ 2 * (4 * j + 2)) +
            2 / ((t + 1) ^ 3 * (4 * j + 3))))
      (Real.arctan (1 / t)) := by
  have hz : 1 ≤ (t + 1) / 2 := by linarith
  have hs := hasSum_arctan_one_div_two_mul_sub_one hz
  rw [show 2 * ((t + 1) / 2) - 1 = t by ring] at hs
  refine hs.congr_fun fun j ↦ ?_
  have ht1 : t + 1 ≠ 0 := by linarith
  have hbase : -1 / (4 * ((t + 1) / 2) ^ 4) = -4 / (t + 1) ^ 4 := by
    field_simp
    ring
  rw [hbase]
  have hj1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 4 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hj3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- `tsum` form of `hasSum_arctan_one_div`. -/
theorem arctan_one_div_eq_tsum {t : ℝ} (ht : 1 ≤ t) :
    Real.arctan (1 / t) =
      ∑' j : ℕ,
        (-4 / (t + 1) ^ 4) ^ j *
          (1 / ((t + 1) * (4 * j + 1)) + 2 / ((t + 1) ^ 2 * (4 * j + 2)) +
            2 / ((t + 1) ^ 3 * (4 * j + 3))) :=
  (hasSum_arctan_one_div ht).tsum_eq.symm

/-- Series expansion for `Real.arctan u` valid for all `u ∈ [0, 1]`. -/
theorem hasSum_arctan_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    HasSum
      (fun j : ℕ ↦
        (-4 * u ^ 4 / (u + 1) ^ 4) ^ j *
          (u / ((u + 1) * (4 * j + 1)) + 2 * u ^ 2 / ((u + 1) ^ 2 * (4 * j + 2)) +
            2 * u ^ 3 / ((u + 1) ^ 3 * (4 * j + 3))))
      (Real.arctan u) := by
  have hu1 : 0 < u + 1 := by linarith [hu.1]
  have hx0 : 0 ≤ (1 - u) / (1 + u) := div_nonneg (by linarith [hu.2]) (by linarith [hu.1])
  have hx1 : (1 - u) / (1 + u) ≤ 1 := (div_le_one (by linarith [hu.1])).mpr (by linarith [hu.1])
  have hlow : 1 - √2 < (1 - u) / (1 + u) := by linarith [one_lt_sqrt_two]
  have hhigh : (1 - u) / (1 + u) < 1 + √2 := by linarith [one_lt_sqrt_two]
  have hs := hasSum_arctan_about_one hlow hhigh
  rw [pi_div_four_sub_arctan_cayley hu] at hs
  refine hs.congr_fun fun j ↦ ?_
  rw [arctanAboutOneTerm_def, one_sub_cayley (by linarith [hu.1])]
  have hbase : -(2 * u / (u + 1)) ^ 4 / 4 = -4 * u ^ 4 / (u + 1) ^ 4 := by
    field_simp
    ring
  rw [hbase]
  have hj1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 4 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hj3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- `tsum` form of `hasSum_arctan_Icc`. -/
theorem arctan_eq_tsum_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.arctan u =
      ∑' j : ℕ,
        (-4 * u ^ 4 / (u + 1) ^ 4) ^ j *
          (u / ((u + 1) * (4 * j + 1)) + 2 * u ^ 2 / ((u + 1) ^ 2 * (4 * j + 2)) +
            2 * u ^ 3 / ((u + 1) ^ 3 * (4 * j + 3))) :=
  (hasSum_arctan_Icc hu).tsum_eq.symm

/-! ### Approximants `s_n`, `t_n`, and `w_n` -/

/-- The `(n + 1)`-term truncated rational series approximant `s_n(u)` for `Real.arctan u`. -/
@[expose] noncomputable def sApprox (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (-4 * u ^ 4 / (u + 1) ^ 4) ^ j *
      (u / ((u + 1) * (4 * j + 1)) + 2 * u ^ 2 / ((u + 1) ^ 2 * (4 * j + 2)) +
        2 * u ^ 3 / ((u + 1) ^ 3 * (4 * j + 3)))

/-- Definitional unfolding of `Papers.arxiv_1304_0753.sApprox`. -/
theorem sApprox_def (n : ℕ) (u : ℝ) :
    sApprox n u =
      ∑ j ∈ Finset.range (n + 1),
        (-4 * u ^ 4 / (u + 1) ^ 4) ^ j *
          (u / ((u + 1) * (4 * j + 1)) + 2 * u ^ 2 / ((u + 1) ^ 2 * (4 * j + 2)) +
            2 * u ^ 3 / ((u + 1) ^ 3 * (4 * j + 3))) :=
  rfl

/-- At `u = 0`, `sApprox n 0 = 0`. -/
@[simp, grind =]
theorem sApprox_zero (n : ℕ) : sApprox n 0 = 0 := by
  simp [sApprox]

/-- Relation between `sApprox n u` and the partial sums of `arctanAboutOneTerm` at
`(1 - u) / (1 + u)` for `u ≠ -1`. -/
theorem sApprox_eq_sum_arctanAboutOneTerm {u : ℝ} (hu : u ≠ -1) (n : ℕ) :
    sApprox n u = ∑ j ∈ Finset.range (n + 1), arctanAboutOneTerm ((1 - u) / (1 + u)) j := by
  rw [sApprox_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu1 : u + 1 ≠ 0 := fun h ↦ hu (by linarith)
  have hbase : -(2 * u / (u + 1)) ^ 4 / 4 = -4 * u ^ 4 / (u + 1) ^ 4 := by
    field_simp
    ring
  rw [arctanAboutOneTerm_def, one_sub_cayley hu, hbase]
  have hj1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : 4 * (j : ℝ) + 2 ≠ 0 := by positivity
  have hj3 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- The reflected rational approximant `t_n(u) = π / 4 - s_n((1 - u) / (1 + u))`. -/
@[expose] noncomputable def tApprox (n : ℕ) (u : ℝ) : ℝ :=
  π / 4 - sApprox n ((1 - u) / (1 + u))

/-- Definitional unfolding of `Papers.arxiv_1304_0753.tApprox`. -/
theorem tApprox_def (n : ℕ) (u : ℝ) :
    tApprox n u = π / 4 - sApprox n ((1 - u) / (1 + u)) :=
  rfl

/-- At `u = 1`, `tApprox n 1 = π / 4`. -/
@[simp, grind =]
theorem tApprox_one (n : ℕ) : tApprox n 1 = π / 4 := by
  simp [tApprox]

/-- Explicit series form of `tApprox n u` for `u ≠ -1`. -/
theorem tApprox_eq_pi_div_four_sub_sum {u : ℝ} (hu : u ≠ -1) (n : ℕ) :
    tApprox n u = π / 4 - ∑ j ∈ Finset.range (n + 1), arctanAboutOneTerm u j := by
  have h1u : 1 + u ≠ 0 := fun h ↦ hu (by linarith)
  have hu1 : u + 1 ≠ 0 := fun h ↦ hu (by linarith)
  have hv1 : (1 - u) / (1 + u) ≠ -1 := by
    intro h
    have hmul := (div_eq_iff h1u).mp h
    linarith
  have hden : 1 + (1 - u) / (1 + u) = 2 / (1 + u) := by
    field_simp
    ring
  have hinv : (1 - (1 - u) / (1 + u)) / (1 + (1 - u) / (1 + u)) = u := by
    rw [hden]
    field_simp
    ring
  rw [tApprox_def, sApprox_eq_sum_arctanAboutOneTerm hv1 n, hinv]

/-- The weighted blend `w_n(u)` of `t_n(u)` and `s_n(u)`. -/
@[expose] noncomputable def wApprox (n : ℕ) (u : ℝ) : ℝ :=
  (u ^ (4 * n + 4) * tApprox n u + (1 - u) ^ (4 * n + 4) * sApprox n u) /
    (u ^ (4 * n + 4) + (1 - u) ^ (4 * n + 4))

/-- Definitional unfolding of `Papers.arxiv_1304_0753.wApprox`. -/
theorem wApprox_def (n : ℕ) (u : ℝ) :
    wApprox n u =
      (u ^ (4 * n + 4) * tApprox n u + (1 - u) ^ (4 * n + 4) * sApprox n u) /
        (u ^ (4 * n + 4) + (1 - u) ^ (4 * n + 4)) :=
  rfl

/-- At `u = 0`, `wApprox n 0 = 0`. -/
@[simp, grind =]
theorem wApprox_zero (n : ℕ) : wApprox n 0 = 0 := by
  simp [wApprox]

/-- At `u = 1`, `wApprox n 1 = π / 4`. -/
@[simp, grind =]
theorem wApprox_one (n : ℕ) : wApprox n 1 = π / 4 := by
  simp [wApprox]

/-! ### Integral remainders, alternating parity, and error bounds for `s_n` and `t_n` -/

/-- Integral remainder formula for `s_n(u)` on `[0, 1]`. -/
theorem arctan_sub_sApprox_eq_integral {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Real.arctan u - sApprox n u =
      (-1 : ℝ) ^ (n + 1) *
        ∫ t in (0 : ℝ)..(2 * u / (u + 1)), (t ^ 4 / 4) ^ (n + 1) / (1 + (1 - t) ^ 2) := by
  have hu1 : u ≠ -1 := by linarith [hu.1]
  rw [sApprox_eq_sum_arctanAboutOneTerm hu1 n, ← pi_div_four_sub_arctan_cayley hu,
    pi_div_four_sub_arctan_sub_sum_eq_integral ((1 - u) / (1 + u)) (n + 1), one_sub_cayley hu1]

/-- Integral remainder formula for `t_n(u)` on `[0, 1]`. -/
theorem arctan_sub_tApprox_eq_integral {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Real.arctan u - tApprox n u =
      -((-1 : ℝ) ^ (n + 1)) *
        ∫ t in (0 : ℝ)..(1 - u), (t ^ 4 / 4) ^ (n + 1) / (1 + (1 - t) ^ 2) := by
  have hu1 : u ≠ -1 := by linarith [hu.1]
  rw [tApprox_eq_pi_div_four_sub_sum hu1 n]
  have hrem := pi_div_four_sub_arctan_sub_sum_eq_integral u (n + 1)
  linarith

private lemma integral_rem_nonneg (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ ∫ t in (0 : ℝ)..b, (t ^ 4 / 4) ^ (n + 1) / (1 + (1 - t) ^ 2) :=
  intervalIntegral.integral_nonneg hb fun _ _ ↦ by positivity

private lemma integral_rem_pos (n : ℕ) {b : ℝ} (hb : 0 < b) :
    0 < ∫ t in (0 : ℝ)..b, (t ^ 4 / 4) ^ (n + 1) / (1 + (1 - t) ^ 2) := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht ↦ ?_) hb
  · exact ((continuous_pow 4 |>.div_const 4 |>.pow (n + 1)).div
      (by fun_prop) fun _ ↦ by positivity).intervalIntegrable 0 b
  · have ht0 : 0 < t := ht.1
    positivity

private lemma integral_rem_le (n : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∫ t in (0 : ℝ)..b, (t ^ 4 / 4) ^ (n + 1) / (1 + (1 - t) ^ 2) ≤ (b / √2) ^ (4 * n + 4) := by
  have hcont_lhs :
      Continuous (fun t : ℝ ↦ (t ^ 4 / 4) ^ (n + 1) / (1 + (1 - t) ^ 2)) :=
    (continuous_pow 4 |>.div_const 4 |>.pow (n + 1)).div (by fun_prop) fun _ ↦ by positivity
  have hcont_rhs : Continuous (fun t : ℝ ↦ (1 / 4 : ℝ) ^ (n + 1) * t ^ (4 * n + 4)) :=
    continuous_const.mul (continuous_pow _)
  have hmono :
      ∫ t in (0 : ℝ)..b, (t ^ 4 / 4) ^ (n + 1) / (1 + (1 - t) ^ 2) ≤
        ∫ t in (0 : ℝ)..b, (1 / 4 : ℝ) ^ (n + 1) * t ^ (4 * n + 4) := by
    refine intervalIntegral.integral_mono_on hb0 (hcont_lhs.intervalIntegrable 0 b)
      (hcont_rhs.intervalIntegrable 0 b) fun t _ ↦ ?_
    have hden : (1 : ℝ) ≤ 1 + (1 - t) ^ 2 := by linarith [sq_nonneg (1 - t)]
    have hrew : (t ^ 4 / 4) ^ (n + 1) = (1 / 4 : ℝ) ^ (n + 1) * t ^ (4 * n + 4) := by
      rw [div_eq_mul_inv, mul_comm, mul_pow, ← pow_mul, show 4 * (n + 1) = 4 * n + 4 by ring,
        one_div]
    rw [← hrew]
    exact div_le_self (by positivity) hden
  have hpow_int :
      ∫ t in (0 : ℝ)..b, (1 / 4 : ℝ) ^ (n + 1) * t ^ (4 * n + 4) =
        (b / (4 * n + 5)) * (b / √2) ^ (4 * n + 4) := by
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hsqrt : (√2 : ℝ) ^ (4 * n + 4) = 4 ^ (n + 1) := by
      rw [show 4 * n + 4 = 2 * 2 * (n + 1) by ring, pow_mul, pow_mul,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [div_pow (1 : ℝ) 4, div_pow b √2, hsqrt,
      show 4 * n + 4 + 1 = (4 * n + 4) + 1 by ring, pow_succ]
    push_cast
    ring
  have hfac : b / (4 * (n : ℝ) + 5) ≤ 1 := by
    have hden : (1 : ℝ) ≤ 4 * (n : ℝ) + 5 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact (div_le_one (by positivity)).mpr (hb1.trans hden)
  calc
    ∫ t in (0 : ℝ)..b, (t ^ 4 / 4) ^ (n + 1) / (1 + (1 - t) ^ 2)
        ≤ (b / (4 * n + 5)) * (b / √2) ^ (4 * n + 4) := hmono.trans hpow_int.le
    _ ≤ 1 * (b / √2) ^ (4 * n + 4) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = (b / √2) ^ (4 * n + 4) := one_mul _

/-- For even `n` and `u ∈ [0, 1]`, `s_n(u)` is an upper bound for `Real.arctan u`. -/
theorem arctan_le_sApprox_of_even {n : ℕ} (hn : Even n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.arctan u ≤ sApprox n u := by
  have hb0 : 0 ≤ 2 * u / (u + 1) := div_nonneg (by linarith [hu.1]) (by linarith [hu.1])
  have hrem := arctan_sub_sApprox_eq_integral hu n
  rw [show (-1 : ℝ) ^ (n + 1) = -1 by rw [pow_succ, hn.neg_one_pow, one_mul]] at hrem
  linarith [integral_rem_nonneg n hb0]

/-- For even `n` and `u ∈ (0, 1]`, `Real.arctan u < s_n(u)`. -/
theorem arctan_lt_sApprox_of_even {n : ℕ} (hn : Even n) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    Real.arctan u < sApprox n u := by
  have hb0 : 0 < 2 * u / (u + 1) := div_pos (by linarith [hu.1]) (by linarith [hu.1])
  have hrem := arctan_sub_sApprox_eq_integral (Set.Ioc_subset_Icc_self hu) n
  rw [show (-1 : ℝ) ^ (n + 1) = -1 by rw [pow_succ, hn.neg_one_pow, one_mul]] at hrem
  linarith [integral_rem_pos n hb0]

/-- For odd `n` and `u ∈ [0, 1]`, `s_n(u)` is a lower bound for `Real.arctan u`. -/
theorem sApprox_le_arctan_of_odd {n : ℕ} (hn : Odd n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    sApprox n u ≤ Real.arctan u := by
  have hb0 : 0 ≤ 2 * u / (u + 1) := div_nonneg (by linarith [hu.1]) (by linarith [hu.1])
  have hrem := arctan_sub_sApprox_eq_integral hu n
  rw [show (-1 : ℝ) ^ (n + 1) = 1 by rw [pow_succ, hn.neg_one_pow]; ring] at hrem
  linarith [integral_rem_nonneg n hb0]

/-- For odd `n` and `u ∈ (0, 1]`, `s_n(u) < Real.arctan u`. -/
theorem sApprox_lt_arctan_of_odd {n : ℕ} (hn : Odd n) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    sApprox n u < Real.arctan u := by
  have hb0 : 0 < 2 * u / (u + 1) := div_pos (by linarith [hu.1]) (by linarith [hu.1])
  have hrem := arctan_sub_sApprox_eq_integral (Set.Ioc_subset_Icc_self hu) n
  rw [show (-1 : ℝ) ^ (n + 1) = 1 by rw [pow_succ, hn.neg_one_pow]; ring] at hrem
  linarith [integral_rem_pos n hb0]

/-- Sharp `4 * n + 4` error bound for `s_n(u)` on `[0, 1]`. -/
theorem abs_arctan_sub_sApprox_le_pow_add_four {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |Real.arctan u - sApprox n u| ≤ (√2 * u / (u + 1)) ^ (4 * n + 4) := by
  have hb0 : 0 ≤ 2 * u / (u + 1) := div_nonneg (by linarith [hu.1]) (by linarith [hu.1])
  have hb1 : 2 * u / (u + 1) ≤ 1 := (div_le_one (by linarith [hu.1])).mpr (by linarith [hu.2])
  have hrew : (2 * u / (u + 1)) / √2 = √2 * u / (u + 1) := by
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : (0 : ℝ) < u + 1 := by linarith [hu.1]
    have hs2 : √2 ≠ 0 := by positivity
    field_simp
    calc
      2 * u = (√2 * √2) * u := by rw [hsq]
      _ = u * √2 ^ 2 := by ring
  rw [arctan_sub_sApprox_eq_integral hu n, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (integral_rem_nonneg n hb0)]
  simpa [hrew] using integral_rem_le n hb0 hb1

/-- Error bound for `s_n(u)` on `[0, 1]`. -/
theorem abs_arctan_sub_sApprox_le {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |Real.arctan u - sApprox n u| ≤ (√2 * u / (u + 1)) ^ (4 * n) := by
  have h0 : 0 ≤ √2 * u / (u + 1) := by
    refine div_nonneg (mul_nonneg (by positivity) hu.1) (by linarith [hu.1])
  have h1 : √2 * u / (u + 1) ≤ 1 := by
    have hb1 : 2 * u / (u + 1) ≤ 1 := (div_le_one (by linarith [hu.1])).mpr (by linarith [hu.2])
    calc
      √2 * u / (u + 1) ≤ 2 * u / (u + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sqrt_two_le_two hu.1)
          (by linarith [hu.1])
      _ ≤ 1 := hb1
  exact (abs_arctan_sub_sApprox_le_pow_add_four hu).trans
    (pow_le_pow_of_le_one h0 h1 (by omega))

/-- Repaired parity for `t_n` (opposite to `s_n`): for even `n` and `u ∈ [0, 1]`,
`t_n(u) ≤ Real.arctan u`. -/
theorem tApprox_le_arctan_of_even {n : ℕ} (hn : Even n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    tApprox n u ≤ Real.arctan u := by
  have hb0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hrem := arctan_sub_tApprox_eq_integral hu n
  rw [show (-1 : ℝ) ^ (n + 1) = -1 by rw [pow_succ, hn.neg_one_pow, one_mul], neg_neg] at hrem
  linarith [integral_rem_nonneg n hb0]

/-- Strict opposite parity for `t_n`: for even `n` and `u ∈ [0, 1)`, `t_n(u) < Real.arctan u`. -/
theorem tApprox_lt_arctan_of_even {n : ℕ} (hn : Even n) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    tApprox n u < Real.arctan u := by
  have hb0 : 0 < 1 - u := by linarith [hu.2]
  have hrem := arctan_sub_tApprox_eq_integral (Set.Ico_subset_Icc_self hu) n
  rw [show (-1 : ℝ) ^ (n + 1) = -1 by rw [pow_succ, hn.neg_one_pow, one_mul], neg_neg] at hrem
  linarith [integral_rem_pos n hb0]

/-- Repaired parity for `t_n`: for odd `n` and `u ∈ [0, 1]`, `Real.arctan u ≤ t_n(u)`. -/
theorem arctan_le_tApprox_of_odd {n : ℕ} (hn : Odd n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.arctan u ≤ tApprox n u := by
  have hb0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hrem := arctan_sub_tApprox_eq_integral hu n
  rw [show (-1 : ℝ) ^ (n + 1) = 1 by rw [pow_succ, hn.neg_one_pow]; ring] at hrem
  linarith [integral_rem_nonneg n hb0]

/-- Strict opposite parity for `t_n`: for odd `n` and `u ∈ [0, 1)`, `Real.arctan u < t_n(u)`. -/
theorem arctan_lt_tApprox_of_odd {n : ℕ} (hn : Odd n) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    Real.arctan u < tApprox n u := by
  have hb0 : 0 < 1 - u := by linarith [hu.2]
  have hrem := arctan_sub_tApprox_eq_integral (Set.Ico_subset_Icc_self hu) n
  rw [show (-1 : ℝ) ^ (n + 1) = 1 by rw [pow_succ, hn.neg_one_pow]; ring] at hrem
  linarith [integral_rem_pos n hb0]

/-- Sharp `4 * n + 4` error bound for `t_n(u)` on `[0, 1]`. -/
theorem abs_arctan_sub_tApprox_le_pow_add_four {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |Real.arctan u - tApprox n u| ≤ ((1 - u) / √2) ^ (4 * n + 4) := by
  have hb0 : 0 ≤ 1 - u := by linarith [hu.2]
  have hb1 : 1 - u ≤ 1 := by linarith [hu.1]
  rw [arctan_sub_tApprox_eq_integral hu n, abs_mul, abs_neg, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (integral_rem_nonneg n hb0)]
  exact integral_rem_le n hb0 hb1

/-- Error bound for `t_n(u)` on `[0, 1]`. -/
theorem abs_arctan_sub_tApprox_le {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |Real.arctan u - tApprox n u| ≤ ((1 - u) / √2) ^ (4 * n) := by
  have h0 : 0 ≤ (1 - u) / √2 := div_nonneg (by linarith [hu.2]) (by positivity)
  have h1 : (1 - u) / √2 ≤ 1 := by
    have hs : 1 ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
    exact (div_le_one (by positivity)).mpr (by linarith [hu.1])
  exact (abs_arctan_sub_tApprox_le_pow_add_four hu).trans
    (pow_le_pow_of_le_one h0 h1 (by omega))

/-! ### Counterexamples to the `t_n` same-parity and `w_n` convex-combination claims -/

/-- Counterexample showing that while `sApprox 0` is an upper bound on `[0, 1]`,
`tApprox 0 (1 / 2) < Real.arctan (1 / 2)`. -/
theorem tApprox_zero_half_lt_arctan_half : tApprox 0 (1 / 2) < Real.arctan (1 / 2) :=
  tApprox_lt_arctan_of_even (by simp) ⟨by norm_num, by norm_num⟩

/-- Counterexample showing `tApprox 0` is not an upper bound for `Real.arctan` on `[0, 1]`,
refuting the same-parity equivalence between `s_n` and `t_n`. -/
theorem not_forall_arctan_le_tApprox_zero :
    ¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, Real.arctan u ≤ tApprox 0 u := by
  intro h
  have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩
  linarith [tApprox_zero_half_lt_arctan_half]

/-- Counterexample showing `wApprox 0` falls strictly below `Real.arctan` at `u = 1 / 100`. -/
theorem wApprox_zero_inv_hundred_lt_arctan : wApprox 0 (1 / 100) < Real.arctan (1 / 100) := by
  set u : ℝ := 1 / 100
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [u], by norm_num [u]⟩
  have hden : 0 < u ^ 4 + (1 - u) ^ 4 := by norm_num [u]
  have hs := arctan_sub_sApprox_eq_integral hu 0
  have ht := arctan_sub_tApprox_eq_integral hu 0
  simp only [zero_add, pow_one] at hs ht
  set Is : ℝ := ∫ t in (0 : ℝ)..(2 * u / (u + 1)), (t ^ 4 / 4) / (1 + (1 - t) ^ 2)
  set It : ℝ := ∫ t in (0 : ℝ)..(1 - u), (t ^ 4 / 4) / (1 + (1 - t) ^ 2)
  have hdiff :
      wApprox 0 u - Real.arctan u = ((1 - u) ^ 4 * Is - u ^ 4 * It) / (u ^ 4 + (1 - u) ^ 4) := by
    rw [wApprox_def]
    simp only [Nat.mul_zero, zero_add]
    have hst : (u ^ 4 * tApprox 0 u + (1 - u) ^ 4 * sApprox 0 u) / (u ^ 4 + (1 - u) ^ 4) -
        Real.arctan u =
        (u ^ 4 * (tApprox 0 u - Real.arctan u) + (1 - u) ^ 4 * (sApprox 0 u - Real.arctan u)) /
          (u ^ 4 + (1 - u) ^ 4) := by
      field_simp [hden.ne']
      ring
    rw [hst]
    have hs' : sApprox 0 u - Real.arctan u = Is := by linarith
    have ht' : tApprox 0 u - Real.arctan u = -It := by linarith
    rw [hs', ht']
    ring
  have hIs_le : Is ≤ (2 / 101 : ℝ) ^ 5 / 20 := by
    have hb : (2 * u / (u + 1) : ℝ) = 2 / 101 := by norm_num [u]
    have hcont1 : Continuous (fun t : ℝ ↦ (t ^ 4 / 4) / (1 + (1 - t) ^ 2)) :=
      (continuous_pow 4 |>.div_const 4).div (by fun_prop) fun _ ↦ by positivity
    have hcont2 : Continuous (fun t : ℝ ↦ t ^ 4 / 4) := continuous_pow 4 |>.div_const 4
    have hmono : Is ≤ ∫ t in (0 : ℝ)..(2 / 101), t ^ 4 / 4 := by
      rw [show Is = ∫ t in (0 : ℝ)..(2 / 101), (t ^ 4 / 4) / (1 + (1 - t) ^ 2) by simp [Is, hb]]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hcont1.intervalIntegrable 0 (2 / 101)) (hcont2.intervalIntegrable 0 (2 / 101))
        fun t _ ↦ ?_
      exact div_le_self (by positivity) (by linarith [sq_nonneg (1 - t)])
    have heval : ∫ t in (0 : ℝ)..(2 / 101), t ^ 4 / 4 = (2 / 101 : ℝ) ^ 5 / 20 := by
      rw [intervalIntegral.integral_div, integral_pow]
      norm_num
    linarith
  have hIt_ge : (99 / 100 : ℝ) ^ 5 / 40 ≤ It := by
    have hb : (1 - u : ℝ) = 99 / 100 := by norm_num [u]
    have hcont1 : Continuous (fun t : ℝ ↦ t ^ 4 / 8) := continuous_pow 4 |>.div_const 8
    have hcont2 : Continuous (fun t : ℝ ↦ (t ^ 4 / 4) / (1 + (1 - t) ^ 2)) :=
      (continuous_pow 4 |>.div_const 4).div (by fun_prop) fun _ ↦ by positivity
    have hmono : ∫ t in (0 : ℝ)..(99 / 100), t ^ 4 / 8 ≤ It := by
      rw [show It = ∫ t in (0 : ℝ)..(99 / 100), (t ^ 4 / 4) / (1 + (1 - t) ^ 2) by simp [It, hb]]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (hcont1.intervalIntegrable 0 (99 / 100)) (hcont2.intervalIntegrable 0 (99 / 100))
        fun t ht ↦ ?_
      have hden2 : 1 + (1 - t) ^ 2 ≤ 2 := by nlinarith [ht.1, ht.2]
      calc
        t ^ 4 / 8 = (t ^ 4 / 4) / 2 := by ring
        _ ≤ (t ^ 4 / 4) / (1 + (1 - t) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden2
    have heval : ∫ t in (0 : ℝ)..(99 / 100), t ^ 4 / 8 = (99 / 100 : ℝ) ^ 5 / 40 := by
      rw [intervalIntegral.integral_div, integral_pow]
      norm_num
    linarith
  have hnum_neg : (1 - u) ^ 4 * Is - u ^ 4 * It < 0 := by
    have hu4 : u ^ 4 = (1 / 100 : ℝ) ^ 4 := by norm_num [u]
    have h1u4 : (1 - u) ^ 4 = (99 / 100 : ℝ) ^ 4 := by norm_num [u]
    have h1_le : (1 - u) ^ 4 * Is ≤ (99 / 100 : ℝ) ^ 4 * ((2 / 101 : ℝ) ^ 5 / 20) := by
      rw [h1u4]
      exact mul_le_mul_of_nonneg_left hIs_le (by positivity)
    have h2_ge : (1 / 100 : ℝ) ^ 4 * ((99 / 100 : ℝ) ^ 5 / 40) ≤ u ^ 4 * It := by
      rw [hu4]
      exact mul_le_mul_of_nonneg_left hIt_ge (by positivity)
    calc
      (1 - u) ^ 4 * Is - u ^ 4 * It
          ≤ (99 / 100 : ℝ) ^ 4 * ((2 / 101 : ℝ) ^ 5 / 20) -
              (1 / 100 : ℝ) ^ 4 * ((99 / 100 : ℝ) ^ 5 / 40) := sub_le_sub h1_le h2_ge
      _ < 0 := by norm_num
  have hlt : wApprox 0 u - Real.arctan u < 0 := by
    rw [hdiff]
    exact div_neg_of_neg_of_pos hnum_neg hden
  linarith

/-- Counterexample showing `wApprox 0` exceeds `Real.arctan` strictly at `u = 1 / 2`. -/
theorem arctan_half_lt_wApprox_zero_half : Real.arctan (1 / 2) < wApprox 0 (1 / 2) := by
  have hu : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hs := arctan_sub_sApprox_eq_integral hu 0
  have ht := arctan_sub_tApprox_eq_integral hu 0
  simp only [zero_add, pow_one] at hs ht
  have hb1 : (2 * (1 / 2 : ℝ) / (1 / 2 + 1)) = 2 / 3 := by norm_num
  have hb2 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
  rw [hb1] at hs
  rw [hb2] at ht
  have hw : wApprox 0 (1 / 2) - Real.arctan (1 / 2) =
      ((sApprox 0 (1 / 2) - Real.arctan (1 / 2)) +
        (tApprox 0 (1 / 2) - Real.arctan (1 / 2))) / 2 := by
    rw [wApprox_def]
    simp only [Nat.mul_zero, zero_add]
    have hpow : (1 / 2 : ℝ) ^ 4 = (1 - 1 / 2 : ℝ) ^ 4 := by norm_num
    rw [← hpow]
    field_simp
    ring
  have hsub :
      (sApprox 0 (1 / 2) - Real.arctan (1 / 2)) + (tApprox 0 (1 / 2) - Real.arctan (1 / 2)) =
        ∫ t in (1 / 2 : ℝ)..(2 / 3), (t ^ 4 / 4) / (1 + (1 - t) ^ 2) := by
    have hs' : sApprox 0 (1 / 2) - Real.arctan (1 / 2) =
        ∫ t in (0 : ℝ)..(2 / 3), (t ^ 4 / 4) / (1 + (1 - t) ^ 2) := by linarith
    have ht' : tApprox 0 (1 / 2) - Real.arctan (1 / 2) =
        -∫ t in (0 : ℝ)..(1 / 2), (t ^ 4 / 4) / (1 + (1 - t) ^ 2) := by linarith
    have hcont : Continuous (fun t : ℝ ↦ (t ^ 4 / 4) / (1 + (1 - t) ^ 2)) :=
      (continuous_pow 4 |>.div_const 4).div (by fun_prop) fun _ ↦ by positivity
    rw [hs', ht', ← sub_eq_add_neg, sub_eq_iff_eq_add, add_comm,
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) (2 / 3))]
  have hpos : 0 < ∫ t in (1 / 2 : ℝ)..(2 / 3), (t ^ 4 / 4) / (1 + (1 - t) ^ 2) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht ↦ ?_) (by norm_num)
    · exact ((continuous_pow 4 |>.div_const 4).div (by fun_prop)
        fun _ ↦ by positivity).intervalIntegrable (1 / 2) (2 / 3)
    · have ht0 : 0 < t := lt_trans (by norm_num) ht.1
      positivity
  linarith

/-- Counterexample showing that `wApprox 0` is neither an upper bound nor a lower bound for
`Real.arctan` on `[0, 1]`. -/
theorem not_convex_comb_upper_or_lower_bound :
    (¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, Real.arctan u ≤ wApprox 0 u) ∧
      (¬ ∀ u ∈ Set.Icc (0 : ℝ) 1, wApprox 0 u ≤ Real.arctan u) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h (1 / 100) ⟨by norm_num, by norm_num⟩
    linarith [wApprox_zero_inv_hundred_lt_arctan]
  · have h2 := h (1 / 2) ⟨by norm_num, by norm_num⟩
    linarith [arctan_half_lt_wApprox_zero_half]

/-! ### Uniform `1 / 20 ^ n` error bounds and the angle-bisection lift -/

private lemma abs_wApprox_sub_arctan_le_tenth (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |wApprox n u - Real.arctan u| ≤ (1 / 10 : ℝ) * (1 / 20 ^ n) := by
  set p : ℝ := u ^ (4 * n + 4)
  set q : ℝ := (1 - u) ^ (4 * n + 4)
  have hp0 : 0 ≤ p := pow_nonneg hu.1 _
  have hq0 : 0 ≤ q := pow_nonneg (by linarith [hu.2]) _
  have hpq : 0 < p + q := by
    rcases le_total u (1 / 2) with hle | hge
    · have hqpos : 0 < q := pow_pos (by linarith) _
      linarith
    · have hppos : 0 < p := pow_pos (by linarith) _
      linarith
  have hdiff :
      |wApprox n u - Real.arctan u| ≤
        (q / (p + q)) * |Real.arctan u - sApprox n u| +
          (p / (p + q)) * |Real.arctan u - tApprox n u| := by
    have heq :
        wApprox n u - Real.arctan u =
          (q / (p + q)) * (sApprox n u - Real.arctan u) +
            (p / (p + q)) * (tApprox n u - Real.arctan u) := by
      rw [wApprox_def]
      change (p * tApprox n u + q * sApprox n u) / (p + q) - Real.arctan u = _
      field_simp [hpq.ne']
      ring
    rw [heq]
    calc
      |(q / (p + q)) * (sApprox n u - Real.arctan u) +
          (p / (p + q)) * (tApprox n u - Real.arctan u)|
          ≤ |(q / (p + q)) * (sApprox n u - Real.arctan u)| +
              |(p / (p + q)) * (tApprox n u - Real.arctan u)| := abs_add_le _ _
      _ = (q / (p + q)) * |Real.arctan u - sApprox n u| +
            (p / (p + q)) * |Real.arctan u - tApprox n u| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hq0 hpq.le),
            abs_of_nonneg (div_nonneg hp0 hpq.le), abs_sub_comm (sApprox n u),
            abs_sub_comm (tApprox n u)]
  have hsqrt4 : (√2 : ℝ) ^ (4 * n + 4) = 4 ^ (n + 1) := by
    rw [show 4 * n + 4 = 2 * 2 * (n + 1) by ring, pow_mul, pow_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hs_part : (q / (p + q)) * |Real.arctan u - sApprox n u| ≤ (4 / 81 : ℝ) ^ (n + 1) := by
    have hs_err : |Real.arctan u - sApprox n u| ≤ 4 ^ (n + 1) * (u / (u + 1)) ^ (4 * n + 4) := by
      refine (abs_arctan_sub_sApprox_le_pow_add_four hu).trans_eq ?_
      rw [mul_div_assoc, mul_pow, hsqrt4]
    calc
      (q / (p + q)) * |Real.arctan u - sApprox n u|
          ≤ (q / (p + q)) * (4 ^ (n + 1) * (u / (u + 1)) ^ (4 * n + 4)) :=
        mul_le_mul_of_nonneg_left hs_err (div_nonneg hq0 hpq.le)
      _ = 4 ^ (n + 1) * ((q / (p + q)) * (u / (u + 1)) ^ (4 * n + 4)) := by ring
      _ ≤ 4 ^ (n + 1) * (1 / 3 : ℝ) ^ (4 * n + 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total u (1 / 2) with hle | hge
          · have hqpq : q / (p + q) ≤ 1 := (div_le_one hpq).mpr (by linarith)
            have hu_le : u / (u + 1) ≤ 1 / 3 := by
              rw [div_le_div_iff₀ (by linarith [hu.1]) (by norm_num)]
              linarith
            calc
              (q / (p + q)) * (u / (u + 1)) ^ (4 * n + 4)
                  ≤ 1 * (u / (u + 1)) ^ (4 * n + 4) :=
                mul_le_mul_of_nonneg_right hqpq
                  (pow_nonneg (div_nonneg hu.1 (by linarith [hu.1])) _)
              _ ≤ (1 / 3 : ℝ) ^ (4 * n + 4) := by
                rw [one_mul]
                exact pow_le_pow_left₀ (div_nonneg hu.1 (by linarith [hu.1])) hu_le _
          · have hp_pos : 0 < p := pow_pos (by linarith) _
            have hu_pos : 0 < u := by linarith
            have hqpq : q / (p + q) ≤ q / p :=
              div_le_div_of_nonneg_left hq0 hp_pos (by linarith)
            have hcancel : (q / p) * (u / (u + 1)) ^ (4 * n + 4) =
                ((1 - u) / (u + 1)) ^ (4 * n + 4) := by
              simp only [p, q]
              rw [← div_pow, ← mul_pow, div_mul_div_cancel₀ hu_pos.ne']
            have h1u_le : (1 - u) / (u + 1) ≤ 1 / 3 := by
              rw [div_le_div_iff₀ (by linarith [hu.1]) (by norm_num)]
              linarith
            calc
              (q / (p + q)) * (u / (u + 1)) ^ (4 * n + 4)
                  ≤ (q / p) * (u / (u + 1)) ^ (4 * n + 4) :=
                mul_le_mul_of_nonneg_right hqpq
                  (pow_nonneg (div_nonneg hu.1 (by linarith [hu.1])) _)
              _ = ((1 - u) / (u + 1)) ^ (4 * n + 4) := hcancel
              _ ≤ (1 / 3 : ℝ) ^ (4 * n + 4) :=
                pow_le_pow_left₀ (div_nonneg (by linarith [hu.2]) (by linarith [hu.1])) h1u_le _
      _ = (4 / 81 : ℝ) ^ (n + 1) := by
          rw [show 4 * n + 4 = 4 * (n + 1) by ring, pow_mul, ← mul_pow]
          norm_num
  have ht_part : (p / (p + q)) * |Real.arctan u - tApprox n u| ≤ (1 / 64 : ℝ) ^ (n + 1) := by
    have ht_err : |Real.arctan u - tApprox n u| ≤ (1 / 4 : ℝ) ^ (n + 1) * q := by
      refine (abs_arctan_sub_tApprox_le_pow_add_four hu).trans_eq ?_
      rw [div_pow, hsqrt4, div_eq_mul_inv, mul_comm, ← inv_pow, ← one_div]
    calc
      (p / (p + q)) * |Real.arctan u - tApprox n u|
          ≤ (p / (p + q)) * ((1 / 4 : ℝ) ^ (n + 1) * q) :=
        mul_le_mul_of_nonneg_left ht_err (div_nonneg hp0 hpq.le)
      _ = (1 / 4 : ℝ) ^ (n + 1) * ((p / (p + q)) * q) := by ring
      _ ≤ (1 / 4 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (4 * n + 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total u (1 / 2) with hle | hge
          · have hq_pos : 0 < q := pow_pos (by linarith) _
            have hppq : p / (p + q) ≤ p / q :=
              div_le_div_of_nonneg_left hp0 hq_pos (by linarith)
            calc
              (p / (p + q)) * q ≤ (p / q) * q := mul_le_mul_of_nonneg_right hppq hq0
              _ = p := div_mul_cancel₀ _ hq_pos.ne'
              _ ≤ (1 / 2 : ℝ) ^ (4 * n + 4) := pow_le_pow_left₀ hu.1 hle _
          · have hppq : p / (p + q) ≤ 1 := (div_le_one hpq).mpr (by linarith)
            calc
              (p / (p + q)) * q ≤ 1 * q := mul_le_mul_of_nonneg_right hppq hq0
              _ = q := one_mul _
              _ ≤ (1 / 2 : ℝ) ^ (4 * n + 4) :=
                pow_le_pow_left₀ (by linarith [hu.2]) (by linarith) _
      _ = (1 / 64 : ℝ) ^ (n + 1) := by
          rw [show 4 * n + 4 = 4 * (n + 1) by ring, pow_mul, ← mul_pow]
          norm_num
  have h1 : (4 / 81 : ℝ) ^ (n + 1) ≤ (1 / 20 : ℝ) ^ (n + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (1 / 64 : ℝ) ^ (n + 1) ≤ (1 / 20 : ℝ) ^ (n + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc
    |wApprox n u - Real.arctan u|
        ≤ (4 / 81 : ℝ) ^ (n + 1) + (1 / 64 : ℝ) ^ (n + 1) :=
      hdiff.trans (add_le_add hs_part ht_part)
    _ ≤ (1 / 20 : ℝ) ^ (n + 1) + (1 / 20 : ℝ) ^ (n + 1) := add_le_add h1 h2
    _ = (1 / 10 : ℝ) * (1 / 20 ^ n) := by
        rw [pow_succ, one_div 20, one_div (20 ^ n), inv_pow]
        ring

/-- Uniform error bound for `w_n(u)` on `[0, 1]`. -/
theorem abs_wApprox_sub_arctan_le (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |wApprox n u - Real.arctan u| ≤ 1 / 20 ^ n := by
  have h := abs_wApprox_sub_arctan_le_tenth n hu
  have h20 : (0 : ℝ) ≤ 1 / 20 ^ n := by positivity
  linarith

private lemma two_mul_arctan_half_angle (x : ℝ) :
    2 * Real.arctan (x / (1 + √(1 + x ^ 2))) = Real.arctan x := by
  set s : ℝ := √(1 + x ^ 2)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
  have hsq : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 0 < 1 + s := by linarith
  have habs_lt : |x| < 1 + s := by
    have hx_lt : |x| < s := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
    linarith
  have hu1 : -1 < x / (1 + s) := by
    rw [lt_div_iff₀ hden]
    linarith [(abs_lt.mp habs_lt).1]
  have hu2 : x / (1 + s) < 1 := by
    rw [div_lt_one hden]
    linarith [(abs_lt.mp habs_lt).2]
  rw [Real.two_mul_arctan hu1 hu2]
  congr 1
  have hden2 : (1 + s) ^ 2 - x ^ 2 = 2 * (1 + s) := by linarith [hsq]
  have hden2_ne : (1 + s) ^ 2 - x ^ 2 ≠ 0 := by linarith
  have h1u : 1 - (x / (1 + s)) ^ 2 = ((1 + s) ^ 2 - x ^ 2) / (1 + s) ^ 2 := by
    field_simp
  rw [h1u, hden2]
  field_simp

/-- Repaired lifted approximation bound (with the factor `2` and domain `0 ≤ x`): for all `n : ℕ`
and `0 ≤ x`, `|2 * w_n(x / (1 + √(1 + x ^ 2))) - Real.arctan x| ≤ 1 / 20 ^ n`. -/
theorem abs_two_mul_wApprox_lift_sub_arctan_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |2 * wApprox n (x / (1 + √(1 + x ^ 2))) - Real.arctan x| ≤ 1 / 20 ^ n := by
  set u : ℝ := x / (1 + √(1 + x ^ 2))
  have hs1 : 1 ≤ √(1 + x ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
  have hx_le_s : x ≤ √(1 + x ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hx]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hx (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have h2u : 2 * Real.arctan u = Real.arctan x := two_mul_arctan_half_angle x
  have hsub :
      |2 * wApprox n u - Real.arctan x| = 2 * |wApprox n u - Real.arctan u| := by
    rw [← h2u, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hsub]
  have h10 := abs_wApprox_sub_arctan_le_tenth n hu_mem
  have h20 : (0 : ℝ) ≤ 1 / 20 ^ n := by positivity
  linarith

/-- Counterexample showing that omitting the factor `2` on the lifted `w_n` approximation violates
the `1 / 20 ^ n` error bound at `x = 1` for every `1 ≤ n`. -/
theorem one_div_twenty_pow_lt_abs_wApprox_lift_one {n : ℕ} (hn : 1 ≤ n) :
    1 / 20 ^ n < |wApprox n (1 / (1 + √(1 + 1 ^ 2))) - Real.arctan 1| := by
  set u : ℝ := 1 / (1 + √(1 + 1 ^ 2))
  have hs1 : 1 ≤ √(1 + (1 : ℝ) ^ 2) := Real.one_le_sqrt.mpr (by norm_num)
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have h2u : 2 * Real.arctan u = Real.arctan 1 := two_mul_arctan_half_angle 1
  have hu_err : |wApprox n u - Real.arctan u| ≤ 1 / 20 ^ n :=
    abs_wApprox_sub_arctan_le n hu_mem
  have hdiff_arc : Real.arctan 1 - Real.arctan u = π / 8 := by
    linarith [Real.arctan_one]
  have hrev :
      Real.arctan 1 - Real.arctan u - |wApprox n u - Real.arctan u| ≤
        |wApprox n u - Real.arctan 1| := by
    have htri := abs_add_le (Real.arctan 1 - wApprox n u) (wApprox n u - Real.arctan u)
    have hsum : (Real.arctan 1 - wApprox n u) + (wApprox n u - Real.arctan u) =
        Real.arctan 1 - Real.arctan u := by ring
    rw [hsum, abs_sub_comm (Real.arctan 1) (wApprox n u)] at htri
    rw [abs_of_pos (by linarith [Real.pi_pos])] at htri
    linarith
  have hpow20 : (20 : ℝ) ≤ 20 ^ n := by
    have h1 : (20 : ℕ) ^ 1 ≤ 20 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact_mod_cast (by simpa using h1 : 20 ≤ 20 ^ n)
  have h20_le : 1 / (20 ^ n : ℝ) ≤ 1 / 20 :=
    one_div_le_one_div_of_le (by norm_num) hpow20
  have hpi := Real.pi_gt_three
  linarith

/-- Counterexample showing that even with the factor `2` restored, extending the lifted `w_n`
approximation to negative `x` fails at `x = -24 / 7`. -/
theorem one_lt_abs_two_mul_wApprox_lift_neg :
    1 < |2 * wApprox 0 ((-24 / 7) / (1 + √(1 + (-24 / 7) ^ 2))) - Real.arctan (-24 / 7)| := by
  have hsqrt : √(1 + (-24 / 7 : ℝ) ^ 2) = 25 / 7 := by
    rw [show (1 : ℝ) + (-24 / 7 : ℝ) ^ 2 = (25 / 7 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hu_val : (-24 / 7 : ℝ) / (1 + √(1 + (-24 / 7 : ℝ) ^ 2)) = -3 / 4 := by
    rw [hsqrt]
    norm_num
  have hs_neg : sApprox 0 (-3 / 4) = -12 := by
    rw [sApprox_def, Finset.sum_range_one]
    norm_num
  have hs_seven : sApprox 0 7 = 1603 / 768 := by
    rw [sApprox_def, Finset.sum_range_one]
    norm_num
  have ht_neg : tApprox 0 (-3 / 4) = π / 4 - 1603 / 768 := by
    rw [tApprox_def, show (1 - (-3 / 4 : ℝ)) / (1 + (-3 / 4 : ℝ)) = 7 by norm_num, hs_seven]
  have hw_neg : wApprox 0 (-3 / 4) = (81 * (π / 4 - 1603 / 768) + 2401 * (-12)) / 2482 := by
    rw [wApprox_def, hs_neg, ht_neg]
    norm_num
    ring
  have hpi := Real.pi_lt_four
  have harc_lb : -(π / 2) < Real.arctan (-24 / 7) := Real.neg_pi_div_two_lt_arctan _
  have hw_lt : 2 * wApprox 0 (-3 / 4) - Real.arctan (-24 / 7) < -1 := by
    rw [hw_neg]
    linarith
  rw [hu_val, abs_of_neg (by linarith)]
  linarith

/-- Sign-change of the lifted `w_0` approximation on `[0, ∞)`, crossing `Real.arctan` between
`200 / 9999` and `4 / 3`. -/
theorem two_mul_wApprox_lift_sign_change :
    2 * wApprox 0 ((200 / 9999) / (1 + √(1 + (200 / 9999) ^ 2))) < Real.arctan (200 / 9999) ∧
      Real.arctan (4 / 3) < 2 * wApprox 0 ((4 / 3) / (1 + √(1 + (4 / 3) ^ 2))) := by
  have hs1 : √(1 + (200 / 9999 : ℝ) ^ 2) = 10001 / 9999 := by
    rw [show (1 : ℝ) + (200 / 9999 : ℝ) ^ 2 = (10001 / 9999 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hu1 : (200 / 9999 : ℝ) / (1 + √(1 + (200 / 9999 : ℝ) ^ 2)) = 1 / 100 := by
    rw [hs1]
    norm_num
  have hs2 : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
    rw [show (1 : ℝ) + (4 / 3 : ℝ) ^ 2 = (5 / 3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hu2 : (4 / 3 : ℝ) / (1 + √(1 + (4 / 3 : ℝ) ^ 2)) = 1 / 2 := by
    rw [hs2]
    norm_num
  have h1 : 2 * Real.arctan (1 / 100) = Real.arctan (200 / 9999) := by
    simpa [hu1] using two_mul_arctan_half_angle (200 / 9999)
  have h2 : 2 * Real.arctan (1 / 2) = Real.arctan (4 / 3) := by
    simpa [hu2] using two_mul_arctan_half_angle (4 / 3)
  rw [hu1, hu2]
  constructor
  · linarith [wApprox_zero_inv_hundred_lt_arctan]
  · linarith [arctan_half_lt_wApprox_zero_half]

end Papers.arxiv_1304_0753
