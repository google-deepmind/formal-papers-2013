module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisar. A. Rather, Suhail Gulzar, K. A.
   Thakur, "Zygmund-type inequalities for an operator preserving inequalities between
   polynomials", arXiv:1304.0444, https://arxiv.org/abs/1304.0444. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.Arestov.CircleHardyNorm
public import Papers.arxiv_1304_0444.IntegralLemmas

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Main Zygmund–Rahman $L^p$ Inequalities ($0 \le p < \infty$)

This module formalizes all main inequalities and corollaries of Sections 1 and 3 of
Nisar A. Rather, Suhail Gulzar, and K. A. Thakur, *"Zygmund-type inequalities for an operator
preserving inequalities between polynomials"* (`arXiv:1304.0444`), for all $0 \le p < \infty$
(using `Polynomial.circleHardyNorm`, which agrees with the Mahler measure at $p = 0$ and the
circle $L^p$ norm for $p > 0$):

1. **General sharpened two-radius inequality (`twoRadiusRahmanOp_add_gap_circleHardyNorm_le`)**:
   incorporating the Aziz–Rather minimum-modulus shift $\delta \cdot \mathrm{azizRatherGap} / 2$
   for $|\delta| \le 1$, $|\alpha| \le 1$, $|\beta| \le 1$, $R > r \ge 1$, and $0 \le p < \infty$,
   for every `B : Polynomial.RahmanOperator n`.
2. **Two-radius Rahman inequality (`twoRadiusRahmanOp_circleHardyNorm_le`)**: the $\delta = 0$
   specialization.
3. **Aziz–Rather two-radius polynomial inequality (`twoRadius_circleHardyNorm_le`)**: the
   `RahmanOperator.id n` specialization ($\lambda_0 = 1, \lambda_1 = \lambda_2 = 0$).
4. **Two-radius difference inequality (`twoRadiusRahmanOp_sub_circleHardyNorm_le`)**: the
   $\beta = 0$ specialization $B[P \circ \sigma] - \alpha B[P \circ \rho]$.
5. **Single-radius and unit-base specializations (`rahmanOp_comp_scale_circleHardyNorm_le`,
   `rahmanOp_comp_scale_sub_circleHardyNorm_le`)**: the $\alpha = 0$ and $r = 1$ cases.
6. **Sharpened polynomial two-radius inequality (`twoRadius_add_gap_circleHardyNorm_le`)**: the
   `RahmanOperator.id n` specialization of the sharpened inequality.

## Main declarations

- `Papers.arxiv_1304_0444.integral_rpow_norm_mul_exp_add`,
  `Papers.arxiv_1304_0444.norm_real_mul_exp_add_comm`,
  `Papers.arxiv_1304_0444.integral_rpow_norm_add_mul_exp`,
  `Papers.arxiv_1304_0444.integral_rpow_norm_mul_exp_add_conj`.
- `Papers.arxiv_1304_0444.twoRadiusRahmanOp_add_gap_circleHardyNorm_le`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_circleHardyNorm_le`,
  `Papers.arxiv_1304_0444.twoRadius_circleHardyNorm_le`,
  `Papers.arxiv_1304_0444.twoRadiusRahmanOp_sub_circleHardyNorm_le`,
  `Papers.arxiv_1304_0444.rahmanOp_comp_scale_circleHardyNorm_le`,
  `Papers.arxiv_1304_0444.rahmanOp_comp_scale_sub_circleHardyNorm_le`,
  `Papers.arxiv_1304_0444.twoRadius_add_gap_circleHardyNorm_le`.

## Source correspondence

- `main.tex` (`arXiv:1304.0444`):
  - Section 1, Theorem `\label{t2}` and Section 3 proof:
    `twoRadiusRahmanOp_add_gap_circleHardyNorm_le`.
  - Section 1, Theorem `\label{t1}` and Remark 1.3 ($\delta = 0$):
    `twoRadiusRahmanOp_circleHardyNorm_le`.
  - Section 1, Remark 1.1 and `\eqref{5}` ($\lambda_1 = \lambda_2 = 0$):
    `twoRadius_circleHardyNorm_le`.
  - Section 1, Corollary `\label{c1}` (`\label{c1e}`, $\beta = 0$):
    `twoRadiusRahmanOp_sub_circleHardyNorm_le`.
  - Section 1, Theorem `\label{ta}` and Remark 1.2 ($\alpha = 0$):
    `rahmanOp_comp_scale_circleHardyNorm_le`.
  - Section 1, Theorem `\label{tb}` and Remark 1.2 ($r = 1$):
    `rahmanOp_comp_scale_sub_circleHardyNorm_le`.
  - Section 1, Corollary `\label{c2}` (`\label{c2e}`, $\lambda_1 = \lambda_2 = 0$):
    `twoRadius_add_gap_circleHardyNorm_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Real Topology
open Polynomial MeasureTheory

namespace Papers.arxiv_1304_0444

/-! ### Phase-Shift Symmetry and Fubini Circle-Integral Helpers -/

/-- Phase-shift invariance of the circle $L^q$ integral of $|u e^{i\gamma} + v|$:
$\int_0^{2\pi} |u e^{i\gamma} + v|^q \,d\gamma =
\int_0^{2\pi} ||u| e^{i\gamma} + |v||^q \,d\gamma$. -/
theorem integral_rpow_norm_mul_exp_add (u v : ℂ) (q : ℝ) :
    ∫ γ in (0 : ℝ)..(2 * π), ‖u * Complex.exp ((γ : ℂ) * Complex.I) + v‖ ^ q =
      ∫ γ in (0 : ℝ)..(2 * π),
        ‖(‖u‖ : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (‖v‖ : ℂ)‖ ^ q := by
  let α : ℝ := Complex.arg u
  let β : ℝ := Complex.arg v
  let f : ℝ → ℝ := fun t ↦ ‖(‖u‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) + (‖v‖ : ℂ)‖ ^ q
  have hf_per : Function.Periodic f (2 * π) := fun t ↦ by
    dsimp only [f]
    congr 2
    have hexp : Complex.exp (((t + 2 * π : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
  have hpoint : ∀ γ : ℝ,
      ‖u * Complex.exp ((γ : ℂ) * Complex.I) + v‖ ^ q = f (γ + (α - β)) := fun γ ↦ by
    dsimp only [f]
    congr 1
    have hu : (‖u‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) = u := Complex.norm_mul_exp_arg_mul_I u
    have hv : (‖v‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) = v := Complex.norm_mul_exp_arg_mul_I v
    have hfact : u * Complex.exp ((γ : ℂ) * Complex.I) + v =
        Complex.exp ((β : ℂ) * Complex.I) *
          ((‖u‖ : ℂ) * Complex.exp (((γ + (α - β) : ℝ) : ℂ) * Complex.I) + (‖v‖ : ℂ)) := by
      conv_lhs => rw [← hu, ← hv]
      have hexp1 : Complex.exp ((β : ℂ) * Complex.I) *
          Complex.exp (((γ + (α - β) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((γ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        (‖u‖ : ℂ) * Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((γ : ℂ) * Complex.I) +
            (‖v‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I)
            = (‖u‖ : ℂ) * (Complex.exp ((α : ℂ) * Complex.I) * Complex.exp ((γ : ℂ) * Complex.I)) +
                (‖v‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by ring
        _ = (‖u‖ : ℂ) * (Complex.exp ((β : ℂ) * Complex.I) *
                Complex.exp (((γ + (α - β) : ℝ) : ℂ) * Complex.I)) +
              (‖v‖ : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by rw [← hexp1]
        _ = Complex.exp ((β : ℂ) * Complex.I) *
              ((‖u‖ : ℂ) * Complex.exp (((γ + (α - β) : ℝ) : ℂ) * Complex.I) + (‖v‖ : ℂ)) := by
              ring
    rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_comp_add_right f (α - β), zero_add, add_comm (2 * π) (α - β)]
  simpa only [zero_add] using hf_per.intervalIntegral_add_eq (α - β) 0

/-- Symmetry of $|a e^{i\gamma} + b|$ in real arguments $a, b$:
$|a e^{i\gamma} + b| = |b e^{i\gamma} + a|$. -/
theorem norm_real_mul_exp_add_comm (a b γ : ℝ) :
    ‖(a : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (b : ℂ)‖ =
      ‖(b : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (a : ℂ)‖ := by
  have h : (a : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (b : ℂ) =
      Complex.exp ((γ : ℂ) * Complex.I) *
        starRingEnd ℂ ((b : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (a : ℂ)) := by
    simp only [map_add, map_mul, Complex.conj_ofReal]
    have hexp : Complex.exp ((γ : ℂ) * Complex.I) *
        starRingEnd ℂ (Complex.exp ((γ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
      simp
    calc
      (a : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (b : ℂ)
          = (a : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) +
              (b : ℂ) * (Complex.exp ((γ : ℂ) * Complex.I) *
                starRingEnd ℂ (Complex.exp ((γ : ℂ) * Complex.I))) := by rw [hexp, mul_one]
      _ = Complex.exp ((γ : ℂ) * Complex.I) *
            ((b : ℂ) * starRingEnd ℂ (Complex.exp ((γ : ℂ) * Complex.I)) + (a : ℂ)) := by ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]

/-- Phase-shift invariance with the rotation on the second term:
$\int_0^{2\pi} |u + e^{i\gamma} v|^q \,d\gamma =
\int_0^{2\pi} ||u| e^{i\gamma} + |v||^q \,d\gamma$. -/
theorem integral_rpow_norm_add_mul_exp (u v : ℂ) (q : ℝ) :
    ∫ γ in (0 : ℝ)..(2 * π), ‖u + Complex.exp ((γ : ℂ) * Complex.I) * v‖ ^ q =
      ∫ γ in (0 : ℝ)..(2 * π),
        ‖(‖u‖ : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (‖v‖ : ℂ)‖ ^ q := by
  have h1 : (fun γ : ℝ ↦ ‖u + Complex.exp ((γ : ℂ) * Complex.I) * v‖ ^ q) =
      fun γ : ℝ ↦ ‖v * Complex.exp ((γ : ℂ) * Complex.I) + u‖ ^ q := by
    ext γ; rw [add_comm, mul_comm]
  rw [h1, integral_rpow_norm_mul_exp_add v u q]
  refine intervalIntegral.integral_congr fun γ _ ↦ ?_
  rw [norm_real_mul_exp_add_comm ‖v‖ ‖u‖ γ]

/-- Conjugation invariance of the circle $L^q$ integral of $|u e^{i\gamma} + \overline{v}|$:
$\int_0^{2\pi} |u e^{i\gamma} + \overline{v}|^q \,d\gamma =
\int_0^{2\pi} |u e^{i\gamma} + v|^q \,d\gamma$. -/
theorem integral_rpow_norm_mul_exp_add_conj (u v : ℂ) (q : ℝ) :
    ∫ γ in (0 : ℝ)..(2 * π), ‖u * Complex.exp ((γ : ℂ) * Complex.I) + starRingEnd ℂ v‖ ^ q =
      ∫ γ in (0 : ℝ)..(2 * π), ‖u * Complex.exp ((γ : ℂ) * Complex.I) + v‖ ^ q := by
  rw [integral_rpow_norm_mul_exp_add u (starRingEnd ℂ v) q,
    integral_rpow_norm_mul_exp_add u v q, Complex.norm_conj]

private lemma mul_norm_one_add_exp_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (γ : ℝ) :
    b * ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ≤
      ‖(a : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (b : ℂ)‖ := by
  have hsq_diff :
      Complex.normSq ((a : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (b : ℂ)) -
        b ^ 2 * Complex.normSq ((1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)) =
        (a - b) * (a + b + 2 * b * Real.cos γ) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination (a ^ 2 - b ^ 2) * Real.cos_sq_add_sin_sq γ
  have hcos : -1 ≤ Real.cos γ := Real.neg_one_le_cos γ
  have hfac2 : 0 ≤ a + b + 2 * b * Real.cos γ := by nlinarith
  have hnn : 0 ≤ (a - b) * (a + b + 2 * b * Real.cos γ) :=
    mul_nonneg (sub_nonneg.mpr hba) hfac2
  have hsq : b ^ 2 * Complex.normSq ((1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)) ≤
      Complex.normSq ((a : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (b : ℂ)) := by
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
  have hsq2 : (b * ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖) ^ 2 ≤
      ‖(a : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (b : ℂ)‖ ^ 2 := by
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq2 (norm_nonneg _)).2

private lemma intervalIntegral_swap_two_pi {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    ∫ θ in (0 : ℝ)..(2 * π), ∫ γ in (0 : ℝ)..(2 * π), f θ γ =
      ∫ γ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..(2 * π), f θ γ := by
  have hpi : (0 : ℝ) ≤ 2 * π := Real.two_pi_pos.le
  simp_rw [intervalIntegral.integral_of_le hpi]
  have hint_icc : IntegrableOn (Function.uncurry f)
      (Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (0 : ℝ) (2 * π)) (volume.prod volume) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_ioc : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * π)))) := by
    rw [Measure.prod_restrict]
    exact hint_icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint_ioc

private lemma rpow_circleLpNorm_eq {q : ℝ} (hq : 0 < q) (Q : ℂ[X]) :
    (Q.circleLpNorm q) ^ q =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), ‖Q.eval (circleMap 0 1 θ)‖ ^ q := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), ‖Q.eval (circleMap 0 1 θ)‖ ^ q :=
    intervalIntegral.integral_nonneg hpi.le fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  rw [circleLpNorm_def, Real.circleAverage_def, smul_eq_mul,
    ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hpi.le) hint_nn),
    inv_mul_cancel₀ hq.ne', Real.rpow_one]

/-! ### Main Sharpened Two-Radius Rahman Inequality -/

private lemma twoRadiusRahmanOp_add_gap_circleLpNorm_le {n : ℕ} (B : RahmanOperator n)
    {P : ℂ[X]} (hP : P.natDegree ≤ n)
    (hP_nz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {α β δ : ℂ} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) (hδ : ‖δ‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R)
    {q : ℝ} (hq : 0 < q) :
    (twoRadiusRahmanOp B R r (phiParam n R r α β) P +
        C (δ * ((azizRatherGap B R r α β P / 2 : ℝ) : ℂ))).circleLpNorm q ≤
      ((C (((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) *
            B.charPoly.eval ((n : ℂ) / 2)) * X +
          C ((1 + phiParam n R r α β) * B.c₀)).circleLpNorm q /
        ((1 : ℂ[X]) + X).circleLpNorm q) * P.circleLpNorm q := by
  set φ : ℂ := phiParam n R r α β
  set Q : ℂ[X] := twoRadiusRahmanOp B R r φ P
  set Qstar : ℂ[X] := twoRadiusRahmanOp B R r φ (P.conjReverse n)
  set H : ℂ[X] := Qstar.conjReverse n
  set c : ℝ := azizRatherGap B R r α β P / 2
  set L : ℂ := ((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2)
  set M : ℂ := (1 + φ) * B.c₀
  have hc_nn : 0 ≤ c := div_nonneg (azizRatherGap_nonneg B hα hβ hr hrR.le P) (by norm_num)
  have hQstar_deg : Qstar.degree ≤ n := by
    dsimp only [Qstar]
    rw [twoRadiusRahmanOp_def]
    refine (degree_add_le _ _).trans (max_le ?_ ?_)
    · exact (B.degree_apply_le _).trans ((degree_comp_C_mul_X_le _ _).trans
        (degree_conjReverse_le n P))
    · exact (degree_C_mul_le φ _).trans
        ((B.degree_apply_le _).trans ((degree_comp_C_mul_X_le _ _).trans
          (degree_conjReverse_le n P)))
  have hQstar_gt : ∀ k > n, Qstar.coeff k = 0 := fun k hk ↦
    coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hQstar_deg (WithBot.coe_lt_coe.mpr hk))
  have hH_norm : ∀ θ : ℝ, ‖H.eval (circleMap 0 1 θ)‖ = ‖Qstar.eval (circleMap 0 1 θ)‖ := fun θ ↦ by
    have hz1 : ‖circleMap (0 : ℂ) 1 θ‖ = 1 := by rw [norm_circleMap_zero, abs_one]
    exact norm_eval_conjReverse_of_norm_eq_one hQstar_gt hz1
  have hgap_pt : ∀ θ : ℝ,
      ‖Q.eval (circleMap 0 1 θ)‖ + c ≤ ‖H.eval (circleMap 0 1 θ)‖ - c := fun θ ↦ by
    have hz1 : ‖circleMap (0 : ℂ) 1 θ‖ = 1 := by rw [norm_circleMap_zero, abs_one]
    have hpt := norm_eval_twoRadiusRahmanOp_le_conjReverse_sub_gap B hP hP_nz hα hβ hr
      hrR.le hz1.symm.le
    rw [hH_norm θ]
    dsimp only [Q, Qstar, c] at hpt ⊢
    linarith
  have hpi : 0 < 2 * π := Real.two_pi_pos
  -- Step 1: Pointwise lower and Aziz–Rather bounds integrated in `γ` for fixed `θ`.
  have hinner_le : ∀ θ : ℝ,
      (‖Q.eval (circleMap 0 1 θ)‖ + c) ^ q *
          ∫ γ in (0 : ℝ)..(2 * π), ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q ≤
        ∫ γ in (0 : ℝ)..(2 * π),
          ‖(symmTwoRadiusPoly B R r φ γ P).eval (circleMap 0 1 θ)‖ ^ q := by
    intro θ
    set A : ℝ := ‖H.eval (circleMap 0 1 θ)‖
    set B₀ : ℝ := ‖Q.eval (circleMap 0 1 θ)‖
    have hBC : B₀ + c ≤ A - c := hgap_pt θ
    have hBC_le_A : B₀ + c ≤ A := by linarith
    have hB_nn : 0 ≤ B₀ + c := add_nonneg (norm_nonneg _) hc_nn
    have hpt_γ : ∀ γ : ℝ,
        (B₀ + c) ^ q * ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q ≤
          ‖(A : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (B₀ : ℂ)‖ ^ q := fun γ ↦ by
      rw [← Real.mul_rpow hB_nn (norm_nonneg _)]
      refine Real.rpow_le_rpow (mul_nonneg hB_nn (norm_nonneg _)) ?_ hq.le
      exact (mul_norm_one_add_exp_le hB_nn hBC γ).trans (aziz_rather_norm_add_le hc_nn hBC_le_A γ)
    have hcont1 : Continuous fun γ : ℝ ↦
        (B₀ + c) ^ q * ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q :=
      continuous_const.mul ((Real.continuous_rpow_const hq.le).comp
        ((continuous_const.add (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).norm))
    have hcont2 : Continuous fun γ : ℝ ↦
        ‖(A : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (B₀ : ℂ)‖ ^ q :=
      (Real.continuous_rpow_const hq.le).comp
        (((continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).add continuous_const).norm)
    have hint1 : (B₀ + c) ^ q *
        ∫ γ in (0 : ℝ)..(2 * π), ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q ≤
        ∫ γ in (0 : ℝ)..(2 * π),
          ‖(A : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (B₀ : ℂ)‖ ^ q := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hpi.le
        (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun γ _ ↦ hpt_γ γ
    have hphase : ∫ γ in (0 : ℝ)..(2 * π),
        ‖(A : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) + (B₀ : ℂ)‖ ^ q =
        ∫ γ in (0 : ℝ)..(2 * π),
          ‖(symmTwoRadiusPoly B R r φ γ P).eval (circleMap 0 1 θ)‖ ^ q := by
      have hev : ∀ γ : ℝ,
          (symmTwoRadiusPoly B R r φ γ P).eval (circleMap 0 1 θ) =
            H.eval (circleMap 0 1 θ) +
              Complex.exp ((γ : ℂ) * Complex.I) * Q.eval (circleMap 0 1 θ) := fun γ ↦ by
        simp only [symmTwoRadiusPoly_def, eval_add, eval_mul, eval_C, Q, H, Qstar]
        ring
      simp_rw [hev]
      exact (integral_rpow_norm_add_mul_exp (H.eval (circleMap 0 1 θ))
        (Q.eval (circleMap 0 1 θ)) q).symm
    exact hint1.trans_eq hphase
  -- Step 2: Integrate in `θ`, swap integrals via Fubini, and apply Lemma `l6`.
  let F : ℝ → ℝ → ℝ := fun θ γ ↦
    ‖(symmTwoRadiusPoly B R r φ γ P).eval (circleMap 0 1 θ)‖ ^ q
  have hF_cont : Continuous (Function.uncurry F) := by
    have hF_eq : Function.uncurry F = fun p : ℝ × ℝ ↦
        ‖Complex.exp ((p.2 : ℂ) * Complex.I) * Q.eval (circleMap 0 1 p.1) +
          H.eval (circleMap 0 1 p.1)‖ ^ q := by
      ext ⟨θ, γ⟩
      simp only [Function.uncurry_apply_pair, F, symmTwoRadiusPoly_def, eval_add, eval_mul,
        eval_C, Q, H, Qstar]
    rw [hF_eq]
    refine (Real.continuous_rpow_const hq.le).comp (Continuous.norm ?_)
    have h1 : Continuous fun p : ℝ × ℝ ↦ Complex.exp ((p.2 : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const)
    have h2 : Continuous fun p : ℝ × ℝ ↦ Q.eval (circleMap 0 1 p.1) :=
      Q.continuous.comp ((continuous_circleMap 0 1).comp continuous_fst)
    have h3 : Continuous fun p : ℝ × ℝ ↦ H.eval (circleMap 0 1 p.1) :=
      H.continuous.comp ((continuous_circleMap 0 1).comp continuous_fst)
    exact (h1.mul h2).add h3
  have hF_int_θ : Continuous fun θ : ℝ ↦ ∫ γ in (0 : ℝ)..(2 * π), F θ γ := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 (2 * π)
  have hF_int_γ : Continuous fun γ : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * π), F θ γ := by
    have hF_swap : Continuous (Function.uncurry fun γ θ ↦ F θ γ) :=
      hF_cont.comp continuous_swap
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_swap 0 (2 * π)
  have hlhs_cont : Continuous fun θ : ℝ ↦
      (‖Q.eval (circleMap 0 1 θ)‖ + c) ^ q *
        ∫ γ in (0 : ℝ)..(2 * π), ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q :=
    ((Real.continuous_rpow_const hq.le).comp
      ((Q.continuous.comp (continuous_circleMap 0 1)).norm.add continuous_const)).mul
      continuous_const
  have hrhs_cont : Continuous fun γ : ℝ ↦
      ‖L * Complex.exp ((γ : ℂ) * Complex.I) + starRingEnd ℂ M‖ ^ q *
        ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖ ^ q :=
    ((Real.continuous_rpow_const hq.le).comp
      (((continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))).add continuous_const).norm)).mul
      continuous_const
  have hdouble :
      (∫ θ in (0 : ℝ)..(2 * π), (‖Q.eval (circleMap 0 1 θ)‖ + c) ^ q) *
          (∫ γ in (0 : ℝ)..(2 * π), ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q) ≤
        (∫ γ in (0 : ℝ)..(2 * π), ‖L * Complex.exp ((γ : ℂ) * Complex.I) + M‖ ^ q) *
          (∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖ ^ q) := by
    calc
      (∫ θ in (0 : ℝ)..(2 * π), (‖Q.eval (circleMap 0 1 θ)‖ + c) ^ q) *
          (∫ γ in (0 : ℝ)..(2 * π), ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q)
          = ∫ θ in (0 : ℝ)..(2 * π), (‖Q.eval (circleMap 0 1 θ)‖ + c) ^ q *
              (∫ γ in (0 : ℝ)..(2 * π), ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q) := by
              rw [intervalIntegral.integral_mul_const]
      _ ≤ ∫ θ in (0 : ℝ)..(2 * π), ∫ γ in (0 : ℝ)..(2 * π), F θ γ :=
            intervalIntegral.integral_mono_on hpi.le (hlhs_cont.intervalIntegrable _ _)
              (hF_int_θ.intervalIntegrable _ _) fun θ _ ↦ hinner_le θ
      _ = ∫ γ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..(2 * π), F θ γ :=
            intervalIntegral_swap_two_pi hF_cont
      _ ≤ ∫ γ in (0 : ℝ)..(2 * π),
            ‖L * Complex.exp ((γ : ℂ) * Complex.I) + starRingEnd ℂ M‖ ^ q *
              (∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖ ^ q) := by
            refine intervalIntegral.integral_mono_on hpi.le (hF_int_γ.intervalIntegrable _ _)
              (hrhs_cont.intervalIntegrable _ _) fun γ _ ↦ ?_
            have hconjM : starRingEnd ℂ M = (1 + starRingEnd ℂ φ) * starRingEnd ℂ B.c₀ := by
              simp [M]
            rw [hconjM]
            exact symmTwoRadiusPoly_rpow_integral_le B hP hα hβ hr hrR γ hq
      _ = (∫ γ in (0 : ℝ)..(2 * π),
              ‖L * Complex.exp ((γ : ℂ) * Complex.I) + starRingEnd ℂ M‖ ^ q) *
            (∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖ ^ q) := by
            rw [intervalIntegral.integral_mul_const]
      _ = (∫ γ in (0 : ℝ)..(2 * π), ‖L * Complex.exp ((γ : ℂ) * Complex.I) + M‖ ^ q) *
            (∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖ ^ q) := by
            rw [integral_rpow_norm_mul_exp_add_conj L M q]
  -- Step 3: Triangle inequality for `|δ| ≤ 1` and rewrite in terms of `circleLpNorm`.
  have htri_int :
      ∫ θ in (0 : ℝ)..(2 * π),
          ‖(Q + C (δ * (c : ℂ))).eval (circleMap 0 1 θ)‖ ^ q ≤
        ∫ θ in (0 : ℝ)..(2 * π), (‖Q.eval (circleMap 0 1 θ)‖ + c) ^ q := by
    have hc_lhs : Continuous fun θ : ℝ ↦
        ‖(Q + C (δ * (c : ℂ))).eval (circleMap 0 1 θ)‖ ^ q :=
      (Real.continuous_rpow_const hq.le).comp
        ((Q + C (δ * (c : ℂ))).continuous.norm.comp (continuous_circleMap 0 1))
    have hc_rhs : Continuous fun θ : ℝ ↦ (‖Q.eval (circleMap 0 1 θ)‖ + c) ^ q :=
      (Real.continuous_rpow_const hq.le).comp
        ((Q.continuous.norm.comp (continuous_circleMap 0 1)).add continuous_const)
    refine intervalIntegral.integral_mono_on hpi.le (hc_lhs.intervalIntegrable _ _)
      (hc_rhs.intervalIntegrable _ _) fun θ _ ↦ ?_
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq.le
    simp only [eval_add, eval_C]
    calc
      ‖Q.eval (circleMap 0 1 θ) + δ * (c : ℂ)‖
          ≤ ‖Q.eval (circleMap 0 1 θ)‖ + ‖δ * (c : ℂ)‖ := norm_add_le _ _
      _ = ‖Q.eval (circleMap 0 1 θ)‖ + ‖δ‖ * c := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
      _ ≤ ‖Q.eval (circleMap 0 1 θ)‖ + 1 * c := by gcongr
      _ = ‖Q.eval (circleMap 0 1 θ)‖ + c := by ring
  have hone_int_nn : 0 ≤ ∫ γ in (0 : ℝ)..(2 * π),
      ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q :=
    intervalIntegral.integral_nonneg hpi.le fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  have hmain_int :
      (∫ θ in (0 : ℝ)..(2 * π), ‖(Q + C (δ * (c : ℂ))).eval (circleMap 0 1 θ)‖ ^ q) *
          (∫ γ in (0 : ℝ)..(2 * π), ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q) ≤
        (∫ γ in (0 : ℝ)..(2 * π), ‖L * Complex.exp ((γ : ℂ) * Complex.I) + M‖ ^ q) *
          (∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖ ^ q) :=
    (mul_le_mul_of_nonneg_right htri_int hone_int_nn).trans hdouble
  -- Convert integrals back to `circleLpNorm ^ q`.
  have h1X_int : ∫ γ in (0 : ℝ)..(2 * π), ‖(1 : ℂ) + Complex.exp ((γ : ℂ) * Complex.I)‖ ^ q =
      (2 * π) * (((1 : ℂ[X]) + X).circleLpNorm q) ^ q := by
    rw [rpow_circleLpNorm_eq hq, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
    refine intervalIntegral.integral_congr fun γ _ ↦ ?_
    simp [circleMap]
  have hLM_int : ∫ γ in (0 : ℝ)..(2 * π), ‖L * Complex.exp ((γ : ℂ) * Complex.I) + M‖ ^ q =
      (2 * π) * ((C L * X + C M).circleLpNorm q) ^ q := by
    rw [rpow_circleLpNorm_eq hq, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
    refine intervalIntegral.integral_congr fun γ _ ↦ ?_
    simp [circleMap]
  have hQ_int : ∫ θ in (0 : ℝ)..(2 * π), ‖(Q + C (δ * (c : ℂ))).eval (circleMap 0 1 θ)‖ ^ q =
      (2 * π) * ((Q + C (δ * (c : ℂ))).circleLpNorm q) ^ q := by
    rw [rpow_circleLpNorm_eq hq, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
  have hP_int : ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (circleMap 0 1 θ)‖ ^ q =
      (2 * π) * (P.circleLpNorm q) ^ q := by
    rw [rpow_circleLpNorm_eq hq, ← mul_assoc, mul_inv_cancel₀ hpi.ne', one_mul]
  rw [hQ_int, h1X_int, hLM_int, hP_int] at hmain_int
  have hpi_sq_pos : 0 < (2 * π) * (2 * π) := mul_pos hpi hpi
  have hpow_le :
      ((Q + C (δ * (c : ℂ))).circleLpNorm q) ^ q * (((1 : ℂ[X]) + X).circleLpNorm q) ^ q ≤
        ((C L * X + C M).circleLpNorm q) ^ q * (P.circleLpNorm q) ^ q := by
    nlinarith
  have h1X_pos : 0 < ((1 : ℂ[X]) + X).circleLpNorm q := by
    simpa [circleHardyNorm_of_pos _ hq] using circleHardyNorm_one_add_X_pos q
  rw [← Real.mul_rpow (circleLpNorm_nonneg _ q) h1X_pos.le,
    ← Real.mul_rpow (circleLpNorm_nonneg _ q) (circleLpNorm_nonneg P q)] at hpow_le
  have hprod_le : (Q + C (δ * (c : ℂ))).circleLpNorm q * ((1 : ℂ[X]) + X).circleLpNorm q ≤
      (C L * X + C M).circleLpNorm q * P.circleLpNorm q := by
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg (circleLpNorm_nonneg _ q) h1X_pos.le) q)
      hpow_le (inv_nonneg.mpr hq.le)
    rw [← Real.rpow_mul (mul_nonneg (circleLpNorm_nonneg _ q) h1X_pos.le),
      ← Real.rpow_mul (mul_nonneg (circleLpNorm_nonneg _ q) (circleLpNorm_nonneg P q)),
      mul_inv_cancel₀ hq.ne', Real.rpow_one, Real.rpow_one] at h1
    exact h1
  rw [div_mul_eq_mul_div, le_div_iff₀ h1X_pos]
  exact hprod_le

/-- Sharpened two-radius Zygmund–Rahman $L^q$ inequality for all $0 \le q < \infty$:
if `B : Polynomial.RahmanOperator n` and $P \in \mathbb{C}[X]$ has degree at most $n$ with no
zeros in $\{|z| < 1\}$, then for all $|\alpha| \le 1$, $|\beta| \le 1$, $|\delta| \le 1$,
$R > r \ge 1$, and $0 \le q < \infty$,
$\bigl\|B[P \circ \sigma] + \phi_n B[P \circ \rho] + \delta \cdot
\frac{(|R^n + \phi_n r^n||\Lambda_n| - |1 + \phi_n||\lambda_0|) m(P, 1)}{2}\bigr\|_q \le
\frac{\|(R^n + \phi_n r^n)\Lambda_n z + (1 + \phi_n)\lambda_0\|_q}{\|1 + z\|_q} \|P\|_q$. -/
theorem twoRadiusRahmanOp_add_gap_circleHardyNorm_le {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) (hP_nz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {α β δ : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hδ : ‖δ‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R)
    {q : ℝ} (hq : 0 ≤ q) :
    (twoRadiusRahmanOp B R r (phiParam n R r α β) P +
        C (δ * ((azizRatherGap B R r α β P / 2 : ℝ) : ℂ))).circleHardyNorm q ≤
      ((C (((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) *
            B.charPoly.eval ((n : ℂ) / 2)) * X +
          C ((1 + phiParam n R r α β) * B.c₀)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * P.circleHardyNorm q := by
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · have h_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (twoRadiusRahmanOp B R r (phiParam n R r α β) P +
            C (δ * ((azizRatherGap B R r α β P / 2 : ℝ) : ℂ))).circleHardyNorm t ≤
          ((C (((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) *
                B.charPoly.eval ((n : ℂ) / 2)) * X +
              C ((1 + phiParam n R r α β) * B.c₀)).circleHardyNorm t /
            ((1 : ℂ[X]) + X).circleHardyNorm t) * P.circleHardyNorm t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [circleHardyNorm_of_pos _ ht]
      exact twoRadiusRahmanOp_add_gap_circleLpNorm_le B hP hP_nz hα hβ hδ hr hrR ht
    have h1X_ne : ((1 : ℂ[X]) + X).circleHardyNorm 0 ≠ 0 :=
      (circleHardyNorm_one_add_X_pos 0).ne'
    have hrhs_tend : Filter.Tendsto
        (fun t : ℝ ↦
          ((C (((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) *
                B.charPoly.eval ((n : ℂ) / 2)) * X +
              C ((1 + phiParam n R r α β) * B.c₀)).circleHardyNorm t /
            ((1 : ℂ[X]) + X).circleHardyNorm t) * P.circleHardyNorm t)
        (𝓝[>] (0 : ℝ))
        (𝓝 (((C (((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) *
                B.charPoly.eval ((n : ℂ) / 2)) * X +
              C ((1 + phiParam n R r α β) * B.c₀)).circleHardyNorm 0 /
            ((1 : ℂ[X]) + X).circleHardyNorm 0) * P.circleHardyNorm 0)) :=
      ((((continuousWithinAt_circleHardyNorm_zero _).mono Set.Ioi_subset_Ici_self).tendsto.div
        ((continuousWithinAt_circleHardyNorm_zero _).mono Set.Ioi_subset_Ici_self).tendsto
          h1X_ne).mul
        ((continuousWithinAt_circleHardyNorm_zero P).mono Set.Ioi_subset_Ici_self).tendsto)
    exact le_of_tendsto_of_tendsto
      ((continuousWithinAt_circleHardyNorm_zero _).mono Set.Ioi_subset_Ici_self).tendsto
      hrhs_tend h_ev
  · simp only [circleHardyNorm_of_pos _ hq_pos]
    exact twoRadiusRahmanOp_add_gap_circleLpNorm_le B hP hP_nz hα hβ hδ hr hrR hq_pos

/-! ### Main Consequences and Specializations -/

/-- Two-radius Zygmund–Rahman $L^q$ inequality for all $0 \le q < \infty$:
the $\delta = 0$ specialization of `twoRadiusRahmanOp_add_gap_circleHardyNorm_le`. -/
theorem twoRadiusRahmanOp_circleHardyNorm_le {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) (hP_nz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {α β : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R) {q : ℝ}
    (hq : 0 ≤ q) :
    (twoRadiusRahmanOp B R r (phiParam n R r α β) P).circleHardyNorm q ≤
      ((C (((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) *
            B.charPoly.eval ((n : ℂ) / 2)) * X +
          C ((1 + phiParam n R r α β) * B.c₀)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * P.circleHardyNorm q := by
  have h0 := twoRadiusRahmanOp_add_gap_circleHardyNorm_le B hP hP_nz hα hβ
    (δ := 0) (by simp) hr hrR hq
  simpa only [zero_mul, map_zero, add_zero] using h0

/-- Aziz–Rather two-radius polynomial inequality for all $0 \le q < \infty$:
obtained by taking `RahmanOperator.id n` ($\lambda_0 = 1, \lambda_1 = \lambda_2 = 0$) in
`twoRadiusRahmanOp_circleHardyNorm_le`. -/
theorem twoRadius_circleHardyNorm_le {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ n)
    (hP_nz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {α β : ℂ} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R) {q : ℝ} (hq : 0 ≤ q) :
    (P.comp (C (R : ℂ) * X) + C (phiParam n R r α β) * P.comp (C (r : ℂ) * X)).circleHardyNorm q ≤
      ((C ((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * X +
          C (1 + phiParam n R r α β)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * P.circleHardyNorm q := by
  have hid := twoRadiusRahmanOp_circleHardyNorm_le (RahmanOperator.id n) hP hP_nz hα hβ
    hr hrR hq
  have hev : (RahmanOperator.id n).charPoly.eval ((n : ℂ) / 2) = 1 := by
    simp [RahmanOperator.eval_charPoly]
  simpa only [twoRadiusRahmanOp_id, hev, RahmanOperator.id_c₀, mul_one] using hid

/-- Two-radius difference inequality for Rahman operators ($0 \le q < \infty$):
the $\beta = 0$ specialization of `twoRadiusRahmanOp_circleHardyNorm_le`. -/
theorem twoRadiusRahmanOp_sub_circleHardyNorm_le {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) (hP_nz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {α : ℂ}
    (hα : ‖α‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R) {q : ℝ} (hq : 0 ≤ q) :
    (B (P.comp (C (R : ℂ) * X)) - C α * B (P.comp (C (r : ℂ) * X))).circleHardyNorm q ≤
      ((C (((R : ℂ) ^ n - α * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2)) * X +
          C ((1 - α) * B.c₀)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * P.circleHardyNorm q := by
  have hb0 := twoRadiusRahmanOp_circleHardyNorm_le B hP hP_nz hα (β := 0) (by simp) hr hrR hq
  simpa only [twoRadiusRahmanOp_def, phiParam_zero, map_neg, neg_mul, ← sub_eq_add_neg] using hb0

/-- Single-radius Rahman operator inequality ($0 \le q < \infty$, $R > 1$):
obtained by taking $\alpha = 0$ and $r = 1$ in `twoRadiusRahmanOp_sub_circleHardyNorm_le`. -/
theorem rahmanOp_comp_scale_circleHardyNorm_le {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) (hP_nz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {R : ℝ} (hR : 1 < R)
    {q : ℝ} (hq : 0 ≤ q) :
    (B (P.comp (C (R : ℂ) * X))).circleHardyNorm q ≤
      ((C ((R : ℂ) ^ n * B.charPoly.eval ((n : ℂ) / 2)) * X + C B.c₀).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * P.circleHardyNorm q := by
  have ha0 := twoRadiusRahmanOp_sub_circleHardyNorm_le B hP hP_nz (α := 0) (by simp)
    (r := 1) le_rfl hR hq
  simpa only [map_zero, zero_mul, sub_zero, one_mul] using ha0

/-- Unit-base difference inequality for Rahman operators ($0 \le q < \infty$, $R > 1$,
$|\alpha| \le 1$): obtained by taking $r = 1$ in `twoRadiusRahmanOp_sub_circleHardyNorm_le`. -/
theorem rahmanOp_comp_scale_sub_circleHardyNorm_le {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) (hP_nz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {α : ℂ}
    (hα : ‖α‖ ≤ 1) {R : ℝ} (hR : 1 < R) {q : ℝ} (hq : 0 ≤ q) :
    (B (P.comp (C (R : ℂ) * X)) - C α * B P).circleHardyNorm q ≤
      ((C (((R : ℂ) ^ n - α) * B.charPoly.eval ((n : ℂ) / 2)) * X +
          C ((1 - α) * B.c₀)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * P.circleHardyNorm q := by
  have hr1 := twoRadiusRahmanOp_sub_circleHardyNorm_le B hP hP_nz hα (r := 1) le_rfl hR hq
  simpa only [Complex.ofReal_one, map_one, one_mul, comp_X, one_pow, mul_one] using hr1

/-- Sharpened two-radius polynomial inequality ($0 \le q < \infty$):
obtained by taking `RahmanOperator.id n` ($\lambda_0 = 1, \lambda_1 = \lambda_2 = 0$) in
`twoRadiusRahmanOp_add_gap_circleHardyNorm_le`. -/
theorem twoRadius_add_gap_circleHardyNorm_le {n : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ n)
    (hP_nz : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) {α β δ : ℂ} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) (hδ : ‖δ‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R)
    {q : ℝ} (hq : 0 ≤ q) :
    (P.comp (C (R : ℂ) * X) + C (phiParam n R r α β) * P.comp (C (r : ℂ) * X) +
        C (δ * (((‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ -
          ‖1 + phiParam n R r α β‖) * P.circleMinModulus 1 / 2 : ℝ) : ℂ))).circleHardyNorm q ≤
      ((C ((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * X +
          C (1 + phiParam n R r α β)).circleHardyNorm q /
        ((1 : ℂ[X]) + X).circleHardyNorm q) * P.circleHardyNorm q := by
  have hid := twoRadiusRahmanOp_add_gap_circleHardyNorm_le (RahmanOperator.id n) hP hP_nz
    hα hβ hδ hr hrR hq
  have hev : (RahmanOperator.id n).charPoly.eval ((n : ℂ) / 2) = 1 := by
    simp [RahmanOperator.eval_charPoly]
  simpa only [twoRadiusRahmanOp_id, azizRatherGap_id, hev, RahmanOperator.id_c₀, mul_one] using hid

end Papers.arxiv_1304_0444

end
