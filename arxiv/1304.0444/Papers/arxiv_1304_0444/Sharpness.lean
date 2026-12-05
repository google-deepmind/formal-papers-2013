module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisar. A. Rather, Suhail Gulzar, K. A.
   Thakur, "Zygmund-type inequalities for an operator preserving inequalities between
   polynomials", arXiv:1304.0444, https://arxiv.org/abs/1304.0444. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1304_0444.MainTheorems

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sharpness for Binomials and Intended-Domain Non-Vacuity

This module proves the sharpness equalities for every main inequality in
Nisar A. Rather, Suhail Gulzar, and K. A. Thakur, *"Zygmund-type inequalities for an operator
preserving inequalities between polynomials"* (`arXiv:1304.0444`), attained on the extremal
binomial family $P(z) = a z^n + b$ with $|a| = |b|$ for all $n \in \mathbb{N}$, together with a
concrete non-degenerate intended-domain verification showing that the hypotheses of the main
theorem are jointly satisfied with a genuine second-order Rahman operator and strictly positive
minimum-modulus gap.

## Main declarations

- `Papers.arxiv_1304_0444.circleHardyNorm_C_mul_X_pow_add_C`,
  `Papers.arxiv_1304_0444.circleHardyNorm_C_mul_X_add_C_eq_mul`,
  `Papers.arxiv_1304_0444.circleHardyNorm_binomial_eq`,
  `Papers.arxiv_1304_0444.circleMinModulus_binomial_eq_zero`,
  `Papers.arxiv_1304_0444.binomial_natDegree_le`,
  `Papers.arxiv_1304_0444.binomial_degree_eq`,
  `Papers.arxiv_1304_0444.binomial_zero_eval_ne_zero`,
  `Papers.arxiv_1304_0444.binomial_eval_ne_zero_of_norm_lt_one`.
- `Papers.arxiv_1304_0444.twoRadiusRahmanOp_add_gap_circleHardyNorm_eq_of_binomial`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_circleHardyNorm_eq_of_binomial`,
  `Papers.arxiv_1304_0444.twoRadius_circleHardyNorm_eq_of_binomial`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_sub_circleHardyNorm_eq_of_binomial`,
  `Papers.arxiv_1304_0444.rahmanOp_comp_scale_circleHardyNorm_eq_of_binomial`,
  `Papers.arxiv_1304_0444.rahmanOp_comp_scale_sub_circleHardyNorm_eq_of_binomial`,
  `Papers.arxiv_1304_0444.twoRadius_add_gap_circleHardyNorm_eq_of_binomial`.
- `Papers.arxiv_1304_0444.intendedDomain_secondOrder_witness`.

## Source correspondence

- `main.tex` (`arXiv:1304.0444`):
  - Section 1, sharpness assertions of Theorems `\label{t2}`,
    `\label{tb}` and Corollaries `\label{c1}`, `\label{c2}` for $P(z) = a z^n + b$ with
    $|a| = |b| \ne 0$: `twoRadiusRahmanOp_add_gap_circleHardyNorm_eq_of_binomial` through
    `twoRadius_add_gap_circleHardyNorm_eq_of_binomial`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Real Topology
open Polynomial

namespace Papers.arxiv_1304_0444

/-! ### Binomial Hardy-Norm and Minimum-Modulus Identities -/

private lemma integral_periodic_mul_nat {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π))
    (hf_cont : Continuous f) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * π), f ((n : ℝ) * θ) = ∫ θ in (0 : ℝ)..(2 * π), f θ := by
  have hmul : ∀ k : ℕ,
      ∫ u in (0 : ℝ)..((k : ℝ) * (2 * π)), f u =
        (k : ℝ) * ∫ u in (0 : ℝ)..(2 * π), f u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsucc : (((k + 1 : ℕ) : ℝ) * (2 * π)) = (k : ℝ) * (2 * π) + 2 * π := by
        push_cast; ring
      rw [hsucc, ← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 ((k : ℝ) * (2 * π)))
        (hf_cont.intervalIntegrable ((k : ℝ) * (2 * π)) ((k : ℝ) * (2 * π) + 2 * π)),
        ih, show ∫ u in ((k : ℝ) * (2 * π))..((k : ℝ) * (2 * π) + 2 * π), f u =
          ∫ u in (0 : ℝ)..(2 * π), f u by
            simpa only [zero_add] using hf.intervalIntegral_add_eq ((k : ℝ) * (2 * π)) 0]
      push_cast; ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp := intervalIntegral.integral_comp_mul_left f (a := (0 : ℝ)) (b := 2 * π) hn_ne
  rw [mul_zero, smul_eq_mul, hmul n, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul] at hcomp
  exact hcomp

/-- For every integer $n \ge 1$, complex constants $u, v$, and $0 \le q < \infty$,
$\|u z^n + v\|_q = \|u z + v\|_q$. -/
theorem circleHardyNorm_C_mul_X_pow_add_C {n : ℕ} (hn : 1 ≤ n) (u v : ℂ) {q : ℝ} (hq : 0 ≤ q) :
    (C u * X ^ n + C v).circleHardyNorm q = (C u * X + C v).circleHardyNorm q := by
  have hpos : ∀ t : ℝ, 0 < t →
      (C u * X ^ n + C v).circleLpNorm t = (C u * X + C v).circleLpNorm t := by
    intro t ht
    simp only [circleLpNorm_def, Real.circleAverage_def, smul_eq_mul]
    congr 2
    let f : ℝ → ℝ := fun γ ↦ ‖u * Complex.exp ((γ : ℂ) * Complex.I) + v‖ ^ t
    have hf_per : Function.Periodic f (2 * π) := fun γ ↦ by
      dsimp only [f]
      congr 2
      have hexp : Complex.exp (((γ + 2 * π : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((γ : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp]
    have hf_cont : Continuous f :=
      (Real.continuous_rpow_const ht.le).comp
        (((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).add continuous_const).norm)
    have hlhs : (fun θ : ℝ ↦ ‖(C u * X ^ n + C v).eval (circleMap 0 1 θ)‖ ^ t) =
        fun θ : ℝ ↦ f ((n : ℝ) * θ) := by
      ext θ
      dsimp only [f]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, circleMap, zero_add,
        Complex.ofReal_one, one_mul]
      rw [← Complex.exp_nat_mul]
      congr 4
      push_cast
      ring
    have hrhs : (fun θ : ℝ ↦ ‖(C u * X + C v).eval (circleMap 0 1 θ)‖ ^ t) = f := by
      ext θ
      simp [f, circleMap]
    rw [hlhs, hrhs]
    exact integral_periodic_mul_nat hf_per hf_cont hn
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · have h_ev : (fun t : ℝ ↦ (C u * X ^ n + C v).circleHardyNorm t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ (C u * X + C v).circleHardyNorm t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [circleHardyNorm_of_pos _ ht, circleHardyNorm_of_pos _ ht]
      exact hpos t ht
    exact tendsto_nhds_unique
      ((continuousWithinAt_circleHardyNorm_zero _).mono Set.Ioi_subset_Ici_self).tendsto
      ((((continuousWithinAt_circleHardyNorm_zero _).mono Set.Ioi_subset_Ici_self).tendsto).congr'
        h_ev.symm)
  · rw [circleHardyNorm_of_pos _ hq_pos, circleHardyNorm_of_pos _ hq_pos]
    exact hpos q hq_pos

/-- Phase-and-modulus scaling for linear polynomials when $|a| = |b|$:
$\|a u z + b v\|_q = |a| \|u z + v\|_q$ for all $0 \le q < \infty$. -/
theorem circleHardyNorm_C_mul_X_add_C_eq_mul {a b u v : ℂ} (hab : ‖a‖ = ‖b‖)
    {q : ℝ} (hq : 0 ≤ q) :
    (C (a * u) * X + C (b * v)).circleHardyNorm q = ‖a‖ * (C u * X + C v).circleHardyNorm q := by
  have hpos : ∀ t : ℝ, 0 < t →
      (C (a * u) * X + C (b * v)).circleLpNorm t = ‖a‖ * (C u * X + C v).circleLpNorm t := by
    intro t ht
    have hpi : 0 < 2 * π := Real.two_pi_pos
    have hint_eq :
        ∫ γ in (0 : ℝ)..(2 * π), ‖(C (a * u) * X + C (b * v)).eval (circleMap 0 1 γ)‖ ^ t =
          ‖a‖ ^ t * ∫ γ in (0 : ℝ)..(2 * π), ‖(C u * X + C v).eval (circleMap 0 1 γ)‖ ^ t := by
      have h1 : ∀ c₁ c₂ : ℂ,
          ∫ γ in (0 : ℝ)..(2 * π), ‖(C c₁ * X + C c₂).eval (circleMap 0 1 γ)‖ ^ t =
            ∫ γ in (0 : ℝ)..(2 * π), ‖c₁ * Complex.exp ((γ : ℂ) * Complex.I) + c₂‖ ^ t := by
        intro c₁ c₂
        refine intervalIntegral.integral_congr fun γ _ ↦ ?_
        simp [circleMap]
      rw [h1, h1, integral_rpow_norm_mul_exp_add (a * u) (b * v) t,
        integral_rpow_norm_mul_exp_add u v t, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun γ _ ↦ ?_
      rw [norm_mul, norm_mul, ← hab, ← Real.mul_rpow (norm_nonneg a) (norm_nonneg _)]
      congr 1
      have hfact : ((‖a‖ * ‖u‖ : ℝ) : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) +
            ((‖a‖ * ‖v‖ : ℝ) : ℂ) =
          (‖a‖ : ℂ) * ((‖u‖ : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (‖v‖ : ℂ)) := by
        push_cast; ring
      rw [hfact, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
    set I : ℝ := ∫ γ in (0 : ℝ)..(2 * π), ‖(C u * X + C v).eval (circleMap 0 1 γ)‖ ^ t
    have hint_nn : 0 ≤ (2 * π)⁻¹ * I :=
      mul_nonneg (inv_nonneg.mpr hpi.le)
        (intervalIntegral.integral_nonneg hpi.le fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) t)
    simp only [circleLpNorm_def, Real.circleAverage_def, smul_eq_mul, hint_eq]
    rw [mul_left_comm (2 * π)⁻¹ (‖a‖ ^ t) I,
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg a) t) hint_nn,
      ← Real.rpow_mul (norm_nonneg a), mul_inv_cancel₀ ht.ne', Real.rpow_one]
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · have h_ev : (fun t : ℝ ↦ (C (a * u) * X + C (b * v)).circleHardyNorm t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ ‖a‖ * (C u * X + C v).circleHardyNorm t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [circleHardyNorm_of_pos _ ht, circleHardyNorm_of_pos _ ht]
      exact hpos t ht
    exact tendsto_nhds_unique
      ((continuousWithinAt_circleHardyNorm_zero _).mono Set.Ioi_subset_Ici_self).tendsto
      ((tendsto_const_nhds.mul
        ((continuousWithinAt_circleHardyNorm_zero _).mono Set.Ioi_subset_Ici_self).tendsto).congr'
        h_ev.symm)
  · rw [circleHardyNorm_of_pos _ hq_pos, circleHardyNorm_of_pos _ hq_pos]
    exact hpos q hq_pos

/-- Binomial Hardy-norm identity for $n \ge 1$ and $|a| = |b|$:
$\|a u z^n + b v\|_q = |a| \|u z + v\|_q$ for all $0 \le q < \infty$. -/
theorem circleHardyNorm_binomial_eq {n : ℕ} (hn : 1 ≤ n) {a b u v : ℂ} (hab : ‖a‖ = ‖b‖)
    {q : ℝ} (hq : 0 ≤ q) :
    (C (a * u) * X ^ n + C (b * v)).circleHardyNorm q = ‖a‖ * (C u * X + C v).circleHardyNorm q :=
  (circleHardyNorm_C_mul_X_pow_add_C hn (a * u) (b * v) hq).trans
    (circleHardyNorm_C_mul_X_add_C_eq_mul hab hq)

/-- Every binomial $P(z) = a z^n + b$ with $n \ge 1$ and $|a| = |b|$ vanishes somewhere on the unit
circle, so `(C a * X ^ n + C b).circleMinModulus 1 = 0`. -/
theorem circleMinModulus_binomial_eq_zero {n : ℕ} (hn : 1 ≤ n) {a b : ℂ} (hab : ‖a‖ = ‖b‖) :
    (C a * X ^ n + C b).circleMinModulus 1 = 0 := by
  rw [circleMinModulus_C_mul_X_pow_add_C hn zero_le_one a b, hab, one_pow, mul_one,
    sub_self, abs_zero]

/-- Every binomial $P(z) = a z^n + b$ has `natDegree ≤ n`. -/
theorem binomial_natDegree_le (n : ℕ) (a b : ℂ) :
    (C a * X ^ n + C b).natDegree ≤ n :=
  (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le a (X ^ n)).trans (natDegree_X_pow_le n))
      ((natDegree_C b).trans_le (Nat.zero_le n)))

/-- Every binomial $P(z) = a z^n + b$ with $n \ge 1$ and $a \ne 0$ has degree exactly $n$. -/
theorem binomial_degree_eq {n : ℕ} (hn : 1 ≤ n) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    (C a * X ^ n + C b).degree = (n : WithBot ℕ) := by
  refine le_antisymm (natDegree_le_iff_degree_le.mp (binomial_natDegree_le n a b))
    (le_degree_of_ne_zero ?_)
  have hn0 : n ≠ 0 := by omega
  simp [coeff_C_mul, coeff_X_pow, coeff_C, hn0, ha]

/-- A constant binomial $P(z) = a z^0 + b$ with $a + b \ne 0$ never vanishes on $\mathbb{C}$. -/
theorem binomial_zero_eval_ne_zero {a b : ℂ} (hab : a + b ≠ 0) (z : ℂ) :
    (C a * X ^ 0 + C b).eval z ≠ 0 := by
  simpa using hab

/-- Every binomial $P(z) = a z^n + b$ with $n \ge 1$, $|a| = |b|$, and $a \ne 0$ has no zeros in
the open unit disk $\{|z| < 1\}$. -/
theorem binomial_eval_ne_zero_of_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {a b : ℂ} (hab : ‖a‖ = ‖b‖)
    (ha : a ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    (C a * X ^ n + C b).eval z ≠ 0 := by
  intro h0
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0
  have heq : a * z ^ n = -b := eq_neg_of_add_eq_zero_left h0
  have hnorm : ‖a‖ * ‖z‖ ^ n = ‖b‖ := by
    have := congrArg norm heq
    rwa [norm_mul, norm_pow, norm_neg] at this
  have hz_pow : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  nlinarith

/-! ### Sharpness Equalities for All Main Theorems and Corollaries -/

private lemma twoRadiusRahmanOp_binomial {n : ℕ} (B : RahmanOperator n) (R r : ℝ)
    (φ a b : ℂ) :
    twoRadiusRahmanOp B R r φ (C a * X ^ n + C b) =
      C (a * (((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2))) * X ^ n +
        C (b * ((1 + φ) * B.c₀)) := by
  rw [twoRadiusRahmanOp_add, ← smul_eq_C_mul a, twoRadiusRahmanOp_smul, twoRadiusRahmanOp_X_pow,
    ← mul_one (C b), ← smul_eq_C_mul b, twoRadiusRahmanOp_smul, twoRadiusRahmanOp_one]
  simp only [smul_eq_C_mul, ← mul_assoc, ← C_mul]

/-- Sharpness of the sharpened two-radius Rahman inequality: equality holds for every binomial
$P(z) = a z^n + b$ with $|a| = |b|$ for all $n \in \mathbb{N}$ and $0 \le q < \infty$. -/
theorem twoRadiusRahmanOp_add_gap_circleHardyNorm_eq_of_binomial {n : ℕ} (B : RahmanOperator n)
    (R r : ℝ) (α β δ a b : ℂ) (hab : ‖a‖ = ‖b‖) {q : ℝ} (hq : 0 ≤ q) :
    circleHardyNorm
        (twoRadiusRahmanOp B R r (phiParam n R r α β) (C a * X ^ n + C b) +
          C (δ * ((azizRatherGap B R r α β (C a * X ^ n + C b) / 2 : ℝ) : ℂ))) q =
      ((C (((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) *
            B.charPoly.eval ((n : ℂ) / 2)) * X +
          C ((1 + phiParam n R r α β) * B.c₀)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * (C a * X ^ n + C b).circleHardyNorm q := by
  have h1X_ne : ((1 : ℂ[X]) + X).circleHardyNorm q ≠ 0 := (circleHardyNorm_one_add_X_pos q).ne'
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hlam0 : B.charPoly.eval (((0 : ℕ) : ℂ) / 2) = B.c₀ := by simp [B.eval_charPoly]
    have hgap0 : azizRatherGap B R r α β (C a * X ^ 0 + C b) = 0 := by
      simp [azizRatherGap_def]
    have hP0 : C a * X ^ 0 + C b = C (a + b) := by simp [map_add]
    have hop0 : twoRadiusRahmanOp B R r (phiParam 0 R r α β) (C (a + b)) =
        C ((a + b) * ((1 + phiParam 0 R r α β) * B.c₀)) := by
      simpa only [pow_zero, mul_one, ← map_add, ← add_mul, hlam0] using
        twoRadiusRahmanOp_binomial B R r (phiParam 0 R r α β) a b
    have hrhs0 : C (((R : ℂ) ^ 0 + phiParam 0 R r α β * (r : ℂ) ^ 0) *
          B.charPoly.eval (((0 : ℕ) : ℂ) / 2)) * X + C ((1 + phiParam 0 R r α β) * B.c₀) =
        C ((1 + phiParam 0 R r α β) * B.c₀) * ((1 : ℂ[X]) + X) := by
      simp only [pow_zero, mul_one, hlam0, mul_add, add_comm]
    rw [hgap0, zero_div, Complex.ofReal_zero, mul_zero, map_zero, add_zero, hP0, hop0, hrhs0,
      circleHardyNorm_C, circleHardyNorm_C_mul, circleHardyNorm_C, norm_mul]
    field_simp [h1X_ne]
  · have hm0 : (C a * X ^ n + C b).circleMinModulus 1 = 0 :=
      circleMinModulus_binomial_eq_zero hn hab
    have hgap0 : azizRatherGap B R r α β (C a * X ^ n + C b) = 0 := by
      simp [azizRatherGap_def, hm0]
    have hP_norm : (C a * X ^ n + C b).circleHardyNorm q =
        ‖a‖ * ((1 : ℂ[X]) + X).circleHardyNorm q := by
      have h1 := circleHardyNorm_binomial_eq hn (u := 1) (v := 1) hab hq
      have h1X : (C (1 : ℂ) * X + C (1 : ℂ)) = (1 : ℂ[X]) + X := by simp [add_comm]
      simpa only [mul_one, h1X] using h1
    rw [hgap0, zero_div, Complex.ofReal_zero, mul_zero, map_zero, add_zero,
      twoRadiusRahmanOp_binomial, circleHardyNorm_binomial_eq hn hab hq, hP_norm]
    field_simp [h1X_ne]

/-- Sharpness of the two-radius Rahman inequality ($\delta = 0$) on $P(z) = a z^n + b$ with
$|a| = |b|$. -/
theorem twoRadiusRahmanOp_circleHardyNorm_eq_of_binomial {n : ℕ} (B : RahmanOperator n)
    (R r : ℝ) (α β a b : ℂ) (hab : ‖a‖ = ‖b‖) {q : ℝ} (hq : 0 ≤ q) :
    (twoRadiusRahmanOp B R r (phiParam n R r α β) (C a * X ^ n + C b)).circleHardyNorm q =
      ((C (((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) *
            B.charPoly.eval ((n : ℂ) / 2)) * X +
          C ((1 + phiParam n R r α β) * B.c₀)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * (C a * X ^ n + C b).circleHardyNorm q := by
  have h := twoRadiusRahmanOp_add_gap_circleHardyNorm_eq_of_binomial B R r α β 0 a b hab hq
  simpa only [zero_mul, map_zero, add_zero] using h

/-- Sharpness of the Aziz–Rather two-radius polynomial inequality ($\lambda_0 = 1, \lambda_1 =
\lambda_2 = 0, \delta = 0$) on $P(z) = a z^n + b$ with $|a| = |b|$. -/
theorem twoRadius_circleHardyNorm_eq_of_binomial (n : ℕ)
    (R r : ℝ) (α β a b : ℂ) (hab : ‖a‖ = ‖b‖) {q : ℝ} (hq : 0 ≤ q) :
    ((C a * X ^ n + C b).comp (C (R : ℂ) * X) +
        C (phiParam n R r α β) * (C a * X ^ n + C b).comp (C (r : ℂ) * X)).circleHardyNorm q =
      ((C ((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * X +
          C (1 + phiParam n R r α β)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * (C a * X ^ n + C b).circleHardyNorm q := by
  have h := twoRadiusRahmanOp_circleHardyNorm_eq_of_binomial (RahmanOperator.id n)
    R r α β a b hab hq
  have hev : (RahmanOperator.id n).charPoly.eval ((n : ℂ) / 2) = 1 := by
    simp [RahmanOperator.eval_charPoly]
  simpa only [twoRadiusRahmanOp_id, hev, RahmanOperator.id_c₀, mul_one] using h

/-- Sharpness of the two-radius difference inequality ($\beta = 0$) on $P(z) = a z^n + b$ with
$|a| = |b|$. -/
theorem twoRadiusRahmanOp_sub_circleHardyNorm_eq_of_binomial {n : ℕ} (B : RahmanOperator n)
    (R r : ℝ) (α a b : ℂ) (hab : ‖a‖ = ‖b‖) {q : ℝ} (hq : 0 ≤ q) :
    circleHardyNorm
        (B ((C a * X ^ n + C b).comp (C (R : ℂ) * X)) -
          C α * B ((C a * X ^ n + C b).comp (C (r : ℂ) * X))) q =
      ((C (((R : ℂ) ^ n - α * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2)) * X +
          C ((1 - α) * B.c₀)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * (C a * X ^ n + C b).circleHardyNorm q := by
  have h := twoRadiusRahmanOp_circleHardyNorm_eq_of_binomial B R r α 0 a b hab hq
  simpa only [twoRadiusRahmanOp_def, phiParam_zero, map_neg, neg_mul, ← sub_eq_add_neg] using h

/-- Sharpness of the single-radius Rahman inequality ($\alpha = 0, r = 1$) on $P(z) = a z^n + b$
with $|a| = |b|$. -/
theorem rahmanOp_comp_scale_circleHardyNorm_eq_of_binomial {n : ℕ} (B : RahmanOperator n)
    (R : ℝ) (a b : ℂ) (hab : ‖a‖ = ‖b‖) {q : ℝ} (hq : 0 ≤ q) :
    (B ((C a * X ^ n + C b).comp (C (R : ℂ) * X))).circleHardyNorm q =
      ((C ((R : ℂ) ^ n * B.charPoly.eval ((n : ℂ) / 2)) * X + C B.c₀).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * (C a * X ^ n + C b).circleHardyNorm q := by
  have h := twoRadiusRahmanOp_sub_circleHardyNorm_eq_of_binomial B R 1 0 a b hab hq
  simpa only [map_zero, zero_mul, sub_zero, one_mul] using h

/-- Sharpness of the unit-base difference Rahman inequality ($r = 1$) on $P(z) = a z^n + b$
with $|a| = |b|$. -/
theorem rahmanOp_comp_scale_sub_circleHardyNorm_eq_of_binomial {n : ℕ} (B : RahmanOperator n)
    (R : ℝ) (α a b : ℂ) (hab : ‖a‖ = ‖b‖) {q : ℝ} (hq : 0 ≤ q) :
    (B ((C a * X ^ n + C b).comp (C (R : ℂ) * X)) -
        C α * B (C a * X ^ n + C b)).circleHardyNorm q =
      ((C (((R : ℂ) ^ n - α) * B.charPoly.eval ((n : ℂ) / 2)) * X +
          C ((1 - α) * B.c₀)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * (C a * X ^ n + C b).circleHardyNorm q := by
  have h := twoRadiusRahmanOp_sub_circleHardyNorm_eq_of_binomial B R 1 α a b hab hq
  simpa only [Complex.ofReal_one, map_one, one_mul, comp_X, one_pow, mul_one] using h

/-- Sharpness of the sharpened two-radius polynomial inequality ($\lambda_0 = 1, \lambda_1 =
\lambda_2 = 0$) on $P(z) = a z^n + b$ with $|a| = |b|$. -/
theorem twoRadius_add_gap_circleHardyNorm_eq_of_binomial (n : ℕ)
    (R r : ℝ) (α β δ a b : ℂ) (hab : ‖a‖ = ‖b‖) {q : ℝ} (hq : 0 ≤ q) :
    circleHardyNorm
        ((C a * X ^ n + C b).comp (C (R : ℂ) * X) +
          C (phiParam n R r α β) * (C a * X ^ n + C b).comp (C (r : ℂ) * X) +
          C (δ * (((‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ -
            ‖1 + phiParam n R r α β‖) *
            (C a * X ^ n + C b).circleMinModulus 1 / 2 : ℝ) : ℂ))) q =
      ((C ((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * X +
          C (1 + phiParam n R r α β)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * (C a * X ^ n + C b).circleHardyNorm q := by
  have h := twoRadiusRahmanOp_add_gap_circleHardyNorm_eq_of_binomial (RahmanOperator.id n)
    R r α β δ a b hab hq
  have hev : (RahmanOperator.id n).charPoly.eval ((n : ℂ) / 2) = 1 := by
    simp [RahmanOperator.eval_charPoly]
  simpa only [twoRadiusRahmanOp_id, azizRatherGap_id, hev, RahmanOperator.id_c₀, mul_one] using h

/-! ### Intended-Domain Joint Non-Vacuity Verification -/

/-- Non-degenerate intended-domain witness verifying that all hypotheses of
`twoRadiusRahmanOp_add_gap_circleHardyNorm_le` are jointly satisfied by a genuine second-order
Rahman operator (`n = 2`, `RahmanOperator.ofHalfPlaneRoots` with `c₂ = 1`, `w₁ = -1`, `w₂ = -2`,
so `c₀ = 2`, `c₁ = 3/2`, `c₂ = 1`, `Λ₂ = 6`) and the quadratic polynomial `P = X ^ 2 + C 4` with
strictly positive minimum-modulus gap `azizRatherGap > 0`, `R = 3 > r = 2`, `α = 1/2`, `β = -1/2`,
and `δ = 1`. -/
theorem intendedDomain_secondOrder_witness {q : ℝ} (hq : 0 ≤ q) :
    let B : RahmanOperator 2 :=
      RahmanOperator.ofHalfPlaneRoots (n := 2) le_rfl 1 (-1) (-2) one_ne_zero
        (by simp; norm_num) (by simp; norm_num)
    let P : ℂ[X] := X ^ 2 + C 4
    let α : ℂ := 1 / 2
    let β : ℂ := -(1 / 2)
    (B.c₀ ≠ 0 ∧ B.c₁ ≠ 0 ∧ B.c₂ ≠ 0) ∧
      0 < azizRatherGap B 3 2 α β P ∧
      (twoRadiusRahmanOp B 3 2 (phiParam 2 3 2 α β) P +
          C ((1 : ℂ) * ((azizRatherGap B 3 2 α β P / 2 : ℝ) : ℂ))).circleHardyNorm q ≤
        ((C (((3 : ℂ) ^ 2 + phiParam 2 3 2 α β * (2 : ℂ) ^ 2) *
              B.charPoly.eval ((2 : ℂ) / 2)) * X +
            C ((1 + phiParam 2 3 2 α β) * B.c₀)).circleHardyNorm q /
          ((1 : ℂ[X]) + X).circleHardyNorm q) * P.circleHardyNorm q := by
  dsimp only
  let B : RahmanOperator 2 :=
    RahmanOperator.ofHalfPlaneRoots (n := 2) le_rfl 1 (-1) (-2) one_ne_zero
      (by simp; norm_num) (by simp; norm_num)
  let P : ℂ[X] := X ^ 2 + C 4
  let α : ℂ := 1 / 2
  let β : ℂ := -(1 / 2)
  have hB_coeffs : B.c₀ ≠ 0 ∧ B.c₁ ≠ 0 ∧ B.c₂ ≠ 0 :=
    RahmanOperator.ofHalfPlaneRoots_coeffs_ne_zero (n := 2) le_rfl
  have hP_deg : P.natDegree ≤ 2 := by
    dsimp only [P]
    compute_degree!
  have hP_nz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0 := by
    intro z hz h0
    simp only [P, eval_add, eval_pow, eval_X, eval_C] at h0
    have heq : z ^ 2 = -4 := eq_neg_of_add_eq_zero_left h0
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_neg, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)] at hnorm
    have hlt : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) hz (by norm_num)
    linarith
  have hα : ‖α‖ ≤ 1 := by
    dsimp only [α]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hβ : ‖β‖ ≤ 1 := by
    dsimp only [β]
    rw [norm_neg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hgap_pos : 0 < azizRatherGap B 3 2 α β P := by
    have hm_eq : P.circleMinModulus 1 = 3 := by
      have hmin := circleMinModulus_C_mul_X_pow_add_C (n := 2) (by omega) zero_le_one
        (1 : ℂ) (4 : ℂ)
      rw [C_1, one_mul] at hmin
      rw [show P = X ^ 2 + C 4 from rfl, hmin]
      norm_num
    have hphi : phiParam 2 3 2 α β = -(((41 / 36 : ℝ) : ℂ)) := by
      rw [phiParam_def]
      dsimp only [α, β]
      have hnormα : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
      rw [hnormα]
      push_cast
      ring
    have hc0 : B.c₀ = 2 := by
      simp only [B, RahmanOperator.ofHalfPlaneRoots_c₀]
      norm_num
    have hlam : B.charPoly.eval (((2 : ℕ) : ℂ) / 2) = 6 := by
      simp only [B, RahmanOperator.eval_charPoly, RahmanOperator.ofHalfPlaneRoots_c₀,
        RahmanOperator.ofHalfPlaneRoots_c₁, RahmanOperator.ofHalfPlaneRoots_c₂]
      norm_num
    rw [azizRatherGap_def, hm_eq, hphi, hlam, hc0]
    have h1 : (((3 : ℝ) : ℂ) ^ 2 + -((41 / 36 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) ^ 2) =
        ((40 / 9 : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : (1 : ℂ) + -((41 / 36 : ℝ) : ℂ) = -(((5 / 36 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [h1, h2, norm_neg, show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  exact ⟨hB_coeffs, hgap_pos, twoRadiusRahmanOp_add_gap_circleHardyNorm_le B hP_deg hP_nz hα hβ
    (δ := 1) (by simp) (by norm_num) (by norm_num) hq⟩

end Papers.arxiv_1304_0444

end
