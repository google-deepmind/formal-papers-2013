/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Mushtaq A. Bhat, "Energy of
   signed digraphs", arXiv:1309.6266v1, https://arxiv.org/abs/1309.6266. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6266.CoulsonIntegral
public import Papers.arxiv_1309_6266.CycleBalance

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Second Coulson Formula and Uniform-Cycle Monotonicity

This module formalizes Corollary 3.5, Theorem 3.6, Definition 3.7, and Theorem 3.8 of
S. Pirzada and Mushtaq A. Bhat, *Energy of signed digraphs* (`arXiv:1309.6266v1`), under
standard Lean axioms.

## Main declarations

- **Corollary 3.5** (repaired modulus form & non-integrability witness): `coulsonLogNormIntegrand`,
  `SignedDigraph.integrable_coulsonLogNormIntegrand`, `SignedDigraph.coulson_log_norm_formula`,
  and `coulson_complex_log_not_integrable` (showing that the unamended complex-logarithm integrand
  fails to be Lebesgue integrable for `bfC_2`).
- **Theorem 3.6**: `SignedDigraph.IsUniformCycleLength`, `SignedDigraph.cStar`,
  `SignedDigraph.cStar_eq_pos_sub_neg`, and `SignedDigraph.charpoly_of_isUniformCycleLength`.
- **Definition 3.7**: `SignedDigraph.IsNonnegCStar`, `SignedDigraph.CStarLE`,
  `SignedDigraph.CStarLT`.
- **Theorem 3.8**: `SignedDigraph.coulson_log_cStar_formula` and
  `SignedDigraph.energy_lt_of_cStarLT`.

## Source correspondence

- Section 3 (Corollary 3.5, Theorem 3.6, Definition 3.7, Theorem 3.8) of `arXiv:1309.6266v1`.

## Formalization Notes

- In **Corollary 3.5** (and in the proof of **Theorem 3.8**), the paper states
  `E(S) = (1 / π) ∫_{-∞}^{∞} x^{-2} log(x^n φ_S(i / x)) dx` without taking the modulus
  `|x^n φ_S(i / x)|`. When `x^n φ_S(i / x)` is negative real on a neighborhood of `0` (e.g., for
  `bfC_2`, where `x^2 φ_{bfC_2}(i / x) = x^2 - 1 < 0` on `(-1, 1)`), the imaginary part of
  `x^{-2} log(x^n φ_S(i / x))` equals `π / x^2` on `(-1, 1) \ {0}` and is non-integrable
  (`coulson_complex_log_not_integrable`), and `log(i^n)` need not vanish when `n` is not divisible
  by `4`. Taking `Real.log ‖x^n φ_S(i / x)‖` makes Corollary 3.5 and Theorem 3.8 hold
  unconditionally.
-/

public section

open scoped Polynomial Real MeasureTheory

namespace Papers.arxiv_1309_6266

/-! ### 1. Second Coulson Log-Norm Formula (Corollary 3.5) and Complex-Log Note -/

section CoulsonLogNorm

/-- Repaired Coulson log-norm integrand `(1 / x^2) log |x^n φ_S(i / x)|` (**Corollary 3.5**). -/
@[expose] noncomputable def coulsonLogNormIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (x : ℝ) : ℝ :=
  (x ^ 2)⁻¹ * Real.log ‖(x : ℂ) ^ Fintype.card V *
    (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I / x)‖

theorem coulsonLogNormIntegrand_def {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (x : ℝ) :
    coulsonLogNormIntegrand S x =
      (x ^ 2)⁻¹ * Real.log ‖(x : ℂ) ^ Fintype.card V *
        (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I / x)‖ := by rfl

/-- Unamended complex-logarithm integrand `(1 / x^2) Complex.log (x^n φ_S(i / x))` from
the printed statement of **Corollary 3.5** (not integrable in general, e.g. for `bfC_2`). -/
@[expose] noncomputable def coulsonComplexLogIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (x : ℝ) : ℂ :=
  ((x : ℂ) ^ 2)⁻¹ * Complex.log ((x : ℂ) ^ Fintype.card V *
    (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I / x))

theorem coulsonComplexLogIntegrand_def {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (x : ℝ) :
    coulsonComplexLogIntegrand S x =
      ((x : ℂ) ^ 2)⁻¹ * Complex.log ((x : ℂ) ^ Fintype.card V *
        (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I / x)) := by rfl

private noncomputable def pairLogIntegrand (z : ℂ) (x : ℝ) : ℝ :=
  (x ^ 2)⁻¹ * Real.log ‖Complex.I - z * x‖ +
    (x ^ 2)⁻¹ * Real.log ‖Complex.I - starRingEnd ℂ z * x‖

private theorem pow_card_mul_prod_div (m : Multiset ℂ) {x : ℂ} (hx : x ≠ 0) :
    x ^ m.card * (m.map fun z ↦ Complex.I / x - z).prod =
      (m.map fun z ↦ Complex.I - z * x).prod := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    calc (x * x ^ t.card) * ((Complex.I / x - a) * (t.map fun z ↦ Complex.I / x - z).prod)
      _ = (x * (Complex.I / x - a)) *
            (x ^ t.card * (t.map fun z ↦ Complex.I / x - z).prod) := by ring
      _ = (Complex.I - a * x) * (t.map fun z ↦ Complex.I - z * x).prod := by
          rw [ih, mul_sub, mul_div_cancel₀ _ hx, mul_comm a x]

private theorem multiset_prod_norm {E : Type*} (m : Multiset E) (f : E → ℂ) :
    ‖(m.map f).prod‖ = (m.map fun e ↦ ‖f e‖).prod := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private theorem multiset_prod_ne_zero (m : Multiset ℂ) (g : ℂ → ℝ)
    (hg : ∀ z ∈ m, g z ≠ 0) : (m.map g).prod ≠ 0 := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_ne_zero (hg a (Multiset.mem_cons_self a t))
      (ih fun z hz ↦ hg z (Multiset.mem_cons_of_mem hz))

private theorem log_multiset_prod_of_ne_zero (m : Multiset ℂ) (g : ℂ → ℝ)
    (hg : ∀ z ∈ m, g z ≠ 0) :
    Real.log (m.map g).prod = (m.map fun z ↦ Real.log (g z)).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : g a ≠ 0 := hg a (Multiset.mem_cons_self a t)
    have ht : ∀ z ∈ t, g z ≠ 0 := fun z hz ↦ hg z (Multiset.mem_cons_of_mem hz)
    rw [Real.log_mul ha (multiset_prod_ne_zero t g ht), ih ht]

private theorem pairLogIntegrand_eq_of_re_ne_zero {z : ℂ} (_hz : z.re ≠ 0) (x : ℝ) :
    pairLogIntegrand z x =
      (2 * x ^ 2)⁻¹ * Real.log ((z.re ^ 2 * x ^ 2 + (1 - z.im * x) ^ 2) *
        (z.re ^ 2 * x ^ 2 + (1 + z.im * x) ^ 2)) := by
  let a := z.re
  let b := z.im
  have hp1 : 0 < a ^ 2 * x ^ 2 + (1 - b * x) ^ 2 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · positivity
  have hp2 : 0 < a ^ 2 * x ^ 2 + (1 + b * x) ^ 2 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · positivity
  have hn1 : ‖Complex.I - z * x‖ ^ 2 = a ^ 2 * x ^ 2 + (1 - b * x) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.I_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_sub, Complex.sub_im, Complex.I_im,
      Complex.mul_im, a, b]
    ring
  have hn2 : ‖Complex.I - starRingEnd ℂ z * x‖ ^ 2 = a ^ 2 * x ^ 2 + (1 + b * x) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.I_re, Complex.mul_re, Complex.conj_re, Complex.ofReal_re,
      Complex.conj_im, Complex.ofReal_im, mul_zero, sub_zero, zero_sub, Complex.sub_im,
      Complex.I_im, Complex.mul_im, a, b]
    ring
  have hlog1 : 2 * Real.log ‖Complex.I - z * x‖ = Real.log (a ^ 2 * x ^ 2 + (1 - b * x) ^ 2) := by
    rw [← hn1, Real.log_pow]; norm_num
  have hlog2 : 2 * Real.log ‖Complex.I - starRingEnd ℂ z * x‖ =
      Real.log (a ^ 2 * x ^ 2 + (1 + b * x) ^ 2) := by
    rw [← hn2, Real.log_pow]; norm_num
  have hsum : 2 * (Real.log ‖Complex.I - z * x‖ + Real.log ‖Complex.I - starRingEnd ℂ z * x‖) =
      Real.log ((a ^ 2 * x ^ 2 + (1 - b * x) ^ 2) * (a ^ 2 * x ^ 2 + (1 + b * x) ^ 2)) := by
    rw [mul_add, hlog1, hlog2, Real.log_mul hp1.ne' hp2.ne']
  dsimp [pairLogIntegrand]
  rw [← mul_add, ← hsum]
  change (x ^ 2)⁻¹ * _ = (2 * x ^ 2)⁻¹ * _
  ring

private theorem integrable_pairLogIntegrand_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    MeasureTheory.Integrable (pairLogIntegrand z) := by
  let a := z.re
  let b := z.im
  let Q : ℝ → ℝ := fun x ↦ (a ^ 2 * x ^ 2 + (1 - b * x) ^ 2) * (a ^ 2 * x ^ 2 + (1 + b * x) ^ 2)
  have hQ_pos : ∀ x : ℝ, 0 < Q x := fun x ↦ by
    dsimp [Q]
    have h1 : 0 < a ^ 2 * x ^ 2 + (1 - b * x) ^ 2 := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · positivity
    have h2 : 0 < a ^ 2 * x ^ 2 + (1 + b * x) ^ 2 := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · positivity
    exact mul_pos h1 h2
  have hQ_expand : ∀ x : ℝ, Q x =
      1 + (2 * (a ^ 2 - b ^ 2) * x ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * x ^ 4) := fun x ↦ by
    dsimp [Q]; ring
  have haes : MeasureTheory.AEStronglyMeasurable (pairLogIntegrand z) MeasureTheory.volume := by
    change MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ pairLogIntegrand z x) MeasureTheory.volume
    simp_rw [pairLogIntegrand_eq_of_re_ne_zero hz]
    fun_prop
  let c1 : ℝ := 2 * |a ^ 2 - b ^ 2| + (a ^ 2 + b ^ 2) ^ 2 + 1
  have hc1_pos : 0 < c1 := by positivity
  let δ : ℝ := min 1 ((2 * c1)⁻¹)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (inv_pos.mpr (by positivity))
  have h1 : MeasureTheory.IntegrableOn (pairLogIntegrand z) (Set.Ioc 0 δ) := by
    refine MeasureTheory.IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    refine MeasureTheory.Integrable.of_bound haes.restrict c1 ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [pairLogIntegrand_eq_of_re_ne_zero hz 0]
      norm_num
      positivity
    · have hx_le1 : x ≤ 1 := hx.2.trans (min_le_left _ _)
      have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith [hx.1]
      let u := 2 * (a ^ 2 - b ^ 2) * x ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * x ^ 4
      have hu_le : |u| ≤ c1 * x ^ 2 := by
        calc |u| ≤ |2 * (a ^ 2 - b ^ 2) * x ^ 2| + |(a ^ 2 + b ^ 2) ^ 2 * x ^ 4| :=
              abs_add_le _ _
          _ = 2 * |a ^ 2 - b ^ 2| * x ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * x ^ 2 * x ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (sq_nonneg x),
                abs_of_nonneg (by positivity : 0 ≤ (a ^ 2 + b ^ 2) ^ 2 * x ^ 4)]
              ring
          _ ≤ 2 * |a ^ 2 - b ^ 2| * x ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * 1 * x ^ 2 := by
              gcongr
          _ ≤ c1 * x ^ 2 := by dsimp [c1]; nlinarith [sq_nonneg x]
      have hu_half : |u| ≤ 1 / 2 := by
        have hx_le2 : x ≤ (2 * c1)⁻¹ := hx.2.trans (min_le_right _ _)
        have hcx : c1 * x ^ 2 ≤ 1 / 2 := by
          have : x ^ 2 ≤ x := by nlinarith [hx.1]
          have h1' : c1 * x ≤ c1 * (2 * c1)⁻¹ := by gcongr
          have h2' : c1 * (2 * c1)⁻¹ = 1 / 2 := by field_simp [hc1_pos.ne']
          nlinarith
        linarith
      have hlog := abs_log_one_add_le hu_half
      rw [pairLogIntegrand_eq_of_re_ne_zero hz x]
      change |((2 * x ^ 2)⁻¹ * Real.log (Q x))| ≤ c1
      rw [hQ_expand x, abs_mul, abs_inv, abs_of_nonneg (by positivity)]
      have h2x2_pos : 0 < 2 * x ^ 2 := by positivity
      calc (2 * x ^ 2)⁻¹ * |Real.log (1 + u)|
        _ ≤ (2 * x ^ 2)⁻¹ * (2 * |u|) := by gcongr
        _ ≤ (2 * x ^ 2)⁻¹ * (2 * (c1 * x ^ 2)) := by gcongr
        _ = c1 := by field_simp [hx0]
  have h2 : MeasureTheory.IntegrableOn (pairLogIntegrand z) (Set.Ioc δ 1) := by
    by_cases hδ1 : δ < 1
    · have hcont : ContinuousOn (pairLogIntegrand z) (Set.Icc δ 1) := by
        change ContinuousOn (fun x : ℝ ↦ pairLogIntegrand z x) (Set.Icc δ 1)
        simp_rw [pairLogIntegrand_eq_of_re_ne_zero hz]
        refine ContinuousOn.mul ?_ ?_
        · exact (continuousOn_const.mul (continuousOn_id.pow 2)).inv₀
            fun x hx ↦ by
              have hx' : x ∈ Set.Icc δ 1 := hx
              have hpos : 0 < x := lt_of_lt_of_le hδ_pos hx'.1
              exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hpos.ne')
        · exact Real.continuousOn_log.comp (by fun_prop : Continuous Q).continuousOn
            (fun x _ h0 ↦ (hQ_pos x).ne' (Set.mem_singleton_iff.mp h0))
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · have hδ_eq : δ = 1 := le_antisymm (min_le_left _ _) (not_lt.mp hδ1)
      have hsub : Set.Ioc δ 1 = ∅ := by rw [hδ_eq]; simp
      rw [hsub]
      exact MeasureTheory.integrableOn_empty
  have h3 : MeasureTheory.IntegrableOn (pairLogIntegrand z) (Set.Ioi 1) := by
    let M : ℝ := ((a ^ 2 + b ^ 2) ^ 2 + 2 * |a ^ 2 - b ^ 2| + 1) + 1
    have hM_pos : 1 ≤ M := by
      dsimp [M]; linarith [sq_nonneg (a ^ 2 + b ^ 2), abs_nonneg (a ^ 2 - b ^ 2)]
    let r : ℝ := a ^ 2 / (a ^ 2 + b ^ 2)
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero hz
    have hab_pos : 0 < a ^ 2 + b ^ 2 := by positivity
    have hr_pos : 0 < r := div_pos ha2_pos hab_pos
    let K : ℝ := max (5 * Real.sqrt M) (|Real.log (r ^ 2)| / 2 + 1)
    have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hdom : MeasureTheory.IntegrableOn (fun x : ℝ ↦ K * x ^ (-3 / 2 : ℝ)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num : (0 : ℝ) < 1)).const_mul K
    refine hdom.mono' haes.restrict ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hxpos : 0 < x := by linarith
    have hQ_lb : r ^ 2 ≤ Q x := by
      have hp1_lb : r ≤ a ^ 2 * x ^ 2 + (1 - b * x) ^ 2 := by
        rw [← sub_nonneg]
        have heq : a ^ 2 * x ^ 2 + (1 - b * x) ^ 2 - r =
            ((a ^ 2 + b ^ 2) * x - b) ^ 2 / (a ^ 2 + b ^ 2) := by
          dsimp [r]; field_simp [hab_pos.ne']; ring
        rw [heq]
        positivity
      have hp2_lb : r ≤ a ^ 2 * x ^ 2 + (1 + b * x) ^ 2 := by
        rw [← sub_nonneg]
        have heq : a ^ 2 * x ^ 2 + (1 + b * x) ^ 2 - r =
            ((a ^ 2 + b ^ 2) * x + b) ^ 2 / (a ^ 2 + b ^ 2) := by
          dsimp [r]; field_simp [hab_pos.ne']; ring
        rw [heq]
        positivity
      have := mul_le_mul hp1_lb hp2_lb hr_pos.le (by positivity)
      simpa [Q, sq] using this
    have hQ_ub : Q x ≤ M * x ^ 4 := by
      rw [hQ_expand x]
      have hx_sq1 : 1 ≤ x ^ 2 := by nlinarith
      have hx2 : x ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg x]
      have h1_le : 1 ≤ x ^ 4 := by nlinarith
      have hab_le : a ^ 2 - b ^ 2 ≤ |a ^ 2 - b ^ 2| := le_abs_self _
      have hx2_le_x4 : (a ^ 2 - b ^ 2) * x ^ 2 ≤ |a ^ 2 - b ^ 2| * x ^ 4 := by
        calc (a ^ 2 - b ^ 2) * x ^ 2 ≤ |a ^ 2 - b ^ 2| * x ^ 2 :=
              mul_le_mul_of_nonneg_right hab_le (sq_nonneg x)
          _ ≤ |a ^ 2 - b ^ 2| * x ^ 4 :=
              mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
      calc 1 + (2 * (a ^ 2 - b ^ 2) * x ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * x ^ 4)
        _ ≤ x ^ 4 + (2 * |a ^ 2 - b ^ 2| * x ^ 4 + (a ^ 2 + b ^ 2) ^ 2 * x ^ 4) := by linarith
        _ ≤ M * x ^ 4 := by dsimp [M]; nlinarith [pow_nonneg hxpos.le 4]
    have hlog_bd : |Real.log (Q x)| ≤ 2 * K * Real.sqrt x := by
      have hsqrt1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1.le
      have hsqrtM1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM_pos
      by_cases h1le : 1 ≤ Q x
      · have hlog1 : |Real.log (Q x)| ≤ Real.log (M * x ^ 4) := by
          rw [abs_of_nonneg (Real.log_nonneg h1le)]
          exact Real.log_le_log (hQ_pos x) hQ_ub
        have hMx : Real.log (M * x ^ 4) = Real.log M + 4 * Real.log x := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
        have hm1 : |Real.log M| ≤ 2 * Real.sqrt M := abs_log_le_two_sqrt hM_pos
        have hx_le : |Real.log x| ≤ 2 * Real.sqrt x := abs_log_le_two_sqrt hx1.le
        have h5le : 5 * Real.sqrt M ≤ K := le_max_left _ _
        calc |Real.log (Q x)| ≤ Real.log M + 4 * Real.log x := hlog1.trans_eq hMx
          _ ≤ 2 * Real.sqrt M + 4 * (2 * Real.sqrt x) := by
              linarith [le_abs_self (Real.log M), le_abs_self (Real.log x)]
          _ ≤ 2 * Real.sqrt M * Real.sqrt x + 8 * Real.sqrt M * Real.sqrt x := by nlinarith
          _ = 2 * (5 * Real.sqrt M) * Real.sqrt x := by ring
          _ ≤ 2 * K * Real.sqrt x := by gcongr
      · push Not at h1le
        have hneg : Real.log (Q x) < 0 := Real.log_neg (hQ_pos x) h1le
        have hlow : Real.log (r ^ 2) ≤ Real.log (Q x) := Real.log_le_log (by positivity) hQ_lb
        have hle1 : |Real.log (Q x)| ≤ |Real.log (r ^ 2)| := by
          rw [abs_of_neg hneg]
          linarith [neg_abs_le (Real.log (r ^ 2))]
        have hle2 : |Real.log (r ^ 2)| / 2 ≤ K := (le_add_of_nonneg_right zero_le_one).trans
          (le_max_right _ _)
        calc |Real.log (Q x)| ≤ |Real.log (r ^ 2)| := hle1
          _ ≤ 2 * K := by linarith
          _ ≤ 2 * K * Real.sqrt x := by nlinarith [hK_pos]
    have hpow_eq : x ^ (-3 / 2 : ℝ) = (x ^ 2)⁻¹ * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, show (-3 / 2 : ℝ) = -2 + 1 / 2 by norm_num,
        Real.rpow_add hxpos, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le,
        Real.rpow_natCast]
    rw [pairLogIntegrand_eq_of_re_ne_zero hz x, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (by positivity : 0 ≤ 2 * x ^ 2), hpow_eq]
    calc (2 * x ^ 2)⁻¹ * |Real.log (Q x)|
      _ ≤ (2 * x ^ 2)⁻¹ * (2 * K * Real.sqrt x) := by gcongr
      _ = K * ((x ^ 2)⁻¹ * Real.sqrt x) := by ring
  have hIoi : MeasureTheory.IntegrableOn (pairLogIntegrand z) (Set.Ioi 0) := by
    have h12 : Set.Ioc (0 : ℝ) δ ∪ Set.Ioc δ 1 = Set.Ioc 0 1 := by
      refine Set.Ioc_union_Ioc_eq_Ioc hδ_pos.le (min_le_left _ _)
    have h123 : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
    rw [← h123, ← h12]
    exact (h1.union h2).union h3
  have hIio : MeasureTheory.IntegrableOn (pairLogIntegrand z) (Set.Iio 0) := by
    have hmp := (MeasureTheory.Measure.measurePreserving_neg
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrableOn_comp_preimage
      ((Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding)
      (f := pairLogIntegrand z) (s := Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    rw [hpre] at hmp
    refine (hmp.mpr hIoi).congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    simp only [Function.comp_def, pairLogIntegrand_eq_of_re_ne_zero hz, neg_sq]
    congr 2; ring
  have hIic : MeasureTheory.IntegrableOn (pairLogIntegrand z) (Set.Iic 0) :=
    hIio.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm
  rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private theorem integral_pairLogIntegrand_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) :
    ∫ x : ℝ, pairLogIntegrand z x = 2 * (Real.pi * |z.re|) := by
  let a := z.re
  let b := z.im
  let c : ℝ := a ^ 2 + b ^ 2
  have ha_pos : 0 < |a| := abs_pos.mpr hz
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let P₁ : ℝ → ℝ := fun x ↦ a ^ 2 * x ^ 2 + (1 - b * x) ^ 2
  let P₂ : ℝ → ℝ := fun x ↦ a ^ 2 * x ^ 2 + (1 + b * x) ^ 2
  let Q : ℝ → ℝ := fun x ↦ P₁ x * P₂ x
  have hP₁_pos : ∀ x : ℝ, 0 < P₁ x := fun x ↦ by
    dsimp [P₁]
    by_cases hx0 : x = 0
    · simp [hx0]
    · positivity
  have hP₂_pos : ∀ x : ℝ, 0 < P₂ x := fun x ↦ by
    dsimp [P₂]
    by_cases hx0 : x = 0
    · simp [hx0]
    · positivity
  have hQ_pos : ∀ x : ℝ, 0 < Q x := fun x ↦ mul_pos (hP₁_pos x) (hP₂_pos x)
  let H : ℝ → ℝ := fun x ↦
    -Real.log (Q x) / (2 * x) + (b / 2) * (Real.log (P₁ x) - Real.log (P₂ x)) +
      |a| * (Real.arctan ((c * x - b) / |a|) + Real.arctan ((c * x + b) / |a|))
  have hH_deriv : ∀ x : ℝ, x ≠ 0 → HasDerivAt H (pairLogIntegrand z x) x := by
    intro x hx0
    have hdP₁ : HasDerivAt P₁ (2 * (c * x - b)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ a ^ 2 * t ^ 2) (a ^ 2 * (2 * x)) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_mul (a ^ 2)
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - b * t) (-b) x := by
        simpa using ((hasDerivAt_id x).const_mul b).const_sub 1
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - b * t) ^ 2) (2 * (1 - b * x) ^ 1 * (-b)) x :=
        hlin.pow 2
      convert h1.add h2 using 1
      dsimp [c]; ring
    have hdP₂ : HasDerivAt P₂ (2 * (c * x + b)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ a ^ 2 * t ^ 2) (a ^ 2 * (2 * x)) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_mul (a ^ 2)
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + b * t) b x := by
        simpa using ((hasDerivAt_id x).const_mul b).const_add 1
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 + b * t) ^ 2) (2 * (1 + b * x) ^ 1 * b) x :=
        hlin.pow 2
      convert h1.add h2 using 1
      dsimp [c]; ring
    have hdQ : HasDerivAt Q (2 * (c * x - b) * P₂ x + P₁ x * (2 * (c * x + b))) x :=
      hdP₁.mul hdP₂
    have hlogQ : HasDerivAt (fun t : ℝ ↦ -Real.log (Q t))
        (-((Q x)⁻¹ * (2 * (c * x - b) * P₂ x + P₁ x * (2 * (c * x + b))))) x :=
      ((Real.hasDerivAt_log (hQ_pos x).ne').comp x hdQ).neg
    have hdivQ := hlogQ.div (((hasDerivAt_id x).const_mul 2)) (by positivity : 2 * x ≠ 0)
    have hlog1 := (Real.hasDerivAt_log (hP₁_pos x).ne').comp x hdP₁
    have hlog2 := (Real.hasDerivAt_log (hP₂_pos x).ne').comp x hdP₂
    have hlog12 := (hlog1.sub hlog2).const_mul (b / 2)
    have hat1 : HasDerivAt (fun t : ℝ ↦ Real.arctan ((c * t - b) / |a|))
        ((1 + ((c * x - b) / |a|) ^ 2)⁻¹ * (c / |a|)) x :=
      (Real.hasDerivAt_arctan' _).comp x
        (by simpa using (((hasDerivAt_id x).const_mul c).sub_const b).div_const |a|)
    have hat2 : HasDerivAt (fun t : ℝ ↦ Real.arctan ((c * t + b) / |a|))
        ((1 + ((c * x + b) / |a|) ^ 2)⁻¹ * (c / |a|)) x :=
      (Real.hasDerivAt_arctan' _).comp x
        (by simpa using (((hasDerivAt_id x).const_mul c).add_const b).div_const |a|)
    have hat12 := (hat1.add hat2).const_mul |a|
    have htot := (hdivQ.add hlog12).add hat12
    refine htot.congr_deriv ?_
    rw [pairLogIntegrand_eq_of_re_ne_zero hz x]
    have hid1 : |a| ^ 2 + (c * x - b) ^ 2 = c * P₁ x := by
      dsimp [c, P₁]; rw [sq_abs]; ring
    have hid2 : |a| ^ 2 + (c * x + b) ^ 2 = c * P₂ x := by
      dsimp [c, P₂]; rw [sq_abs]; ring
    have hden1 : 1 + ((c * x - b) / |a|) ^ 2 = (c * P₁ x) / |a| ^ 2 := by
      rw [← hid1]; field_simp [ha_pos.ne']
    have hden2 : 1 + ((c * x + b) / |a|) ^ 2 = (c * P₂ x) / |a| ^ 2 := by
      rw [← hid2]; field_simp [ha_pos.ne']
    change _ = (2 * x ^ 2)⁻¹ * Real.log (Q x)
    rw [hden1, hden2]
    have hneP1 : P₁ x ≠ 0 := (hP₁_pos x).ne'
    have hneP2 : P₂ x ≠ 0 := (hP₂_pos x).ne'
    have hneQ : Q x ≠ 0 := (hQ_pos x).ne'
    dsimp [Q]
    field_simp [hx0, ha_pos.ne', hc_pos.ne', hneP1, hneP2, hneQ]
    dsimp [c, P₁, P₂]
    rw [sq_abs]
    ring
  have hQ_expand : ∀ x : ℝ, Q x =
      1 + (2 * (a ^ 2 - b ^ 2) * x ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * x ^ 4) := fun x ↦ by
    dsimp [Q, P₁, P₂]; ring
  have hlim_zero : Filter.Tendsto H (nhdsWithin 0 ({0}ᶜ : Set ℝ))
      (nhds (|a| * (Real.arctan (-b / |a|) + Real.arctan (b / |a|)))) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ -Real.log (Q x) / (2 * x))
        (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 0) := by
      let c1 : ℝ := 2 * |a ^ 2 - b ^ 2| + (a ^ 2 + b ^ 2) ^ 2 + 1
      have hc1_pos : 0 < c1 := by positivity
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min 1 (min ((2 * c1)⁻¹) (ε / (2 * c1))),
        lt_min zero_lt_one (lt_min (inv_pos.mpr (by positivity)) (div_pos hε (by positivity))),
        fun x hx hdist ↦ ?_⟩
      have hx0 : x ≠ 0 := hx
      rw [Real.dist_eq, sub_zero] at hdist ⊢
      have hx_le1 : |x| ≤ 1 := hdist.le.trans (min_le_left _ _)
      have hx_le2 : |x| ≤ (2 * c1)⁻¹ := hdist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hx_lt3 : |x| < ε / (2 * c1) :=
        hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      let u := 2 * (a ^ 2 - b ^ 2) * x ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * x ^ 4
      have hu_le : |u| ≤ c1 * |x| ^ 2 := by
        calc |u| ≤ |2 * (a ^ 2 - b ^ 2) * x ^ 2| + |(a ^ 2 + b ^ 2) ^ 2 * x ^ 4| :=
              abs_add_le _ _
          _ = 2 * |a ^ 2 - b ^ 2| * |x| ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * |x| ^ 2 * |x| ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow,
                abs_of_nonneg (by positivity : 0 ≤ (a ^ 2 + b ^ 2) ^ 2 * x ^ 4), sq_abs]
              ring
          _ ≤ 2 * |a ^ 2 - b ^ 2| * |x| ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * 1 ^ 2 * |x| ^ 2 := by
              gcongr
          _ ≤ c1 * |x| ^ 2 := by dsimp [c1]; nlinarith [sq_nonneg (|x|)]
      have hu_half : |u| ≤ 1 / 2 := by
        have hcx : c1 * |x| ^ 2 ≤ 1 / 2 := by
          have : |x| ^ 2 ≤ |x| := by nlinarith [abs_nonneg x]
          have h1' : c1 * |x| ≤ c1 * (2 * c1)⁻¹ := by gcongr
          have h2' : c1 * (2 * c1)⁻¹ = 1 / 2 := by field_simp [hc1_pos.ne']
          nlinarith
        linarith
      have hbd := abs_log_one_add_le hu_half
      rw [← hQ_expand x] at hbd
      rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc |Real.log (Q x)| / (2 * |x|)
        _ ≤ (2 * |u|) / (2 * |x|) := by gcongr
        _ ≤ (2 * (c1 * |x| ^ 2)) / (2 * |x|) := by gcongr
        _ = c1 * |x| := by field_simp [abs_ne_zero.mpr hx0]
        _ < c1 * (ε / (2 * c1)) := by gcongr
        _ = ε / 2 := by field_simp [hc1_pos.ne']
        _ < ε := by linarith
    have h2 : Filter.Tendsto (fun x : ℝ ↦ (b / 2) * (Real.log (P₁ x) - Real.log (P₂ x)))
        (nhdsWithin 0 ({0}ᶜ : Set ℝ)) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (b / 2) * (Real.log (P₁ x) - Real.log (P₂ x))) 0 := by
        refine ContinuousAt.const_mul ?_ (b / 2)
        refine ContinuousAt.sub ?_ ?_
        · exact (Real.continuousAt_log (hP₁_pos 0).ne').comp
            (by fun_prop : Continuous P₁).continuousAt
        · exact (Real.continuousAt_log (hP₂_pos 0).ne').comp
            (by fun_prop : Continuous P₂).continuousAt
      simpa [P₁, P₂] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Filter.Tendsto
        (fun x : ℝ ↦ |a| * (Real.arctan ((c * x - b) / |a|) + Real.arctan ((c * x + b) / |a|)))
        (nhdsWithin 0 ({0}ᶜ : Set ℝ))
        (nhds (|a| * (Real.arctan (-b / |a|) + Real.arctan (b / |a|)))) := by
      have hc : ContinuousAt
          (fun x : ℝ ↦ |a| * (Real.arctan ((c * x - b) / |a|) + Real.arctan ((c * x + b) / |a|)))
          0 := by
        refine ContinuousAt.const_mul ?_ |a|
        refine ContinuousAt.add ?_ ?_ <;>
          exact Real.continuous_arctan.continuousAt.comp (by fun_prop)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [H] using (h1.add h2).add h3
  have hlim_zero_val : |a| * (Real.arctan (-b / |a|) + Real.arctan (b / |a|)) = 0 := by
    rw [neg_div, Real.arctan_neg, neg_add_cancel, mul_zero]
  rw [hlim_zero_val] at hlim_zero
  have hlim_top : Filter.Tendsto H Filter.atTop (nhds (Real.pi * |a|)) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ -Real.log (Q x) / (2 * x)) Filter.atTop (nhds 0) := by
      let M : ℝ := ((a ^ 2 + b ^ 2) ^ 2 + 2 * |a ^ 2 - b ^ 2| + 1) + 1
      have hM_pos : 1 ≤ M := by
        dsimp [M]; linarith [sq_nonneg (a ^ 2 + b ^ 2), abs_nonneg (a ^ 2 - b ^ 2)]
      let r : ℝ := a ^ 2 / (a ^ 2 + b ^ 2)
      have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero hz
      have hab_pos : 0 < a ^ 2 + b ^ 2 := by positivity
      have hr_pos : 0 < r := div_pos ha2_pos hab_pos
      let K : ℝ := max (5 * Real.sqrt M) (|Real.log (r ^ 2)| / 2 + 1)
      have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 2 ((4 * K / ε) ^ 2), fun x hx ↦ ?_⟩
      have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
      have hxpos : 0 < x := by linarith
      have hQ_lb : r ^ 2 ≤ Q x := by
        have hp1_lb : r ≤ P₁ x := by
          rw [← sub_nonneg]
          have heq : P₁ x - r = ((a ^ 2 + b ^ 2) * x - b) ^ 2 / (a ^ 2 + b ^ 2) := by
            dsimp [P₁, r]; field_simp [hab_pos.ne']; ring
          rw [heq]; positivity
        have hp2_lb : r ≤ P₂ x := by
          rw [← sub_nonneg]
          have heq : P₂ x - r = ((a ^ 2 + b ^ 2) * x + b) ^ 2 / (a ^ 2 + b ^ 2) := by
            dsimp [P₂, r]; field_simp [hab_pos.ne']; ring
          rw [heq]; positivity
        simpa [Q, sq] using mul_le_mul hp1_lb hp2_lb hr_pos.le (by positivity)
      have hQ_ub : Q x ≤ M * x ^ 4 := by
        rw [hQ_expand x]
        have hx_sq1 : 1 ≤ x ^ 2 := by nlinarith
        have hx2' : x ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg x]
        have h1_le : 1 ≤ x ^ 4 := by nlinarith
        have hab_le : a ^ 2 - b ^ 2 ≤ |a ^ 2 - b ^ 2| := le_abs_self _
        have hx2_le_x4 : (a ^ 2 - b ^ 2) * x ^ 2 ≤ |a ^ 2 - b ^ 2| * x ^ 4 := by
          calc (a ^ 2 - b ^ 2) * x ^ 2 ≤ |a ^ 2 - b ^ 2| * x ^ 2 :=
                mul_le_mul_of_nonneg_right hab_le (sq_nonneg x)
            _ ≤ |a ^ 2 - b ^ 2| * x ^ 4 :=
                mul_le_mul_of_nonneg_left hx2' (abs_nonneg _)
        calc 1 + (2 * (a ^ 2 - b ^ 2) * x ^ 2 + (a ^ 2 + b ^ 2) ^ 2 * x ^ 4)
          _ ≤ x ^ 4 + (2 * |a ^ 2 - b ^ 2| * x ^ 4 + (a ^ 2 + b ^ 2) ^ 2 * x ^ 4) := by linarith
          _ ≤ M * x ^ 4 := by dsimp [M]; nlinarith [pow_nonneg hxpos.le 4]
      have hlog_bd : |Real.log (Q x)| ≤ 2 * K * Real.sqrt x := by
        have hsqrt1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
        have hsqrtM1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM_pos
        by_cases h1le : 1 ≤ Q x
        · have hlog1 : |Real.log (Q x)| ≤ Real.log (M * x ^ 4) := by
            rw [abs_of_nonneg (Real.log_nonneg h1le)]
            exact Real.log_le_log (hQ_pos x) hQ_ub
          have hMx : Real.log (M * x ^ 4) = Real.log M + 4 * Real.log x := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
          have hm1 : |Real.log M| ≤ 2 * Real.sqrt M := abs_log_le_two_sqrt hM_pos
          have hx_le : |Real.log x| ≤ 2 * Real.sqrt x := abs_log_le_two_sqrt (by linarith)
          have h5le : 5 * Real.sqrt M ≤ K := le_max_left _ _
          calc |Real.log (Q x)| ≤ Real.log M + 4 * Real.log x := hlog1.trans_eq hMx
            _ ≤ 2 * Real.sqrt M + 4 * (2 * Real.sqrt x) := by
                linarith [le_abs_self (Real.log M), le_abs_self (Real.log x)]
            _ ≤ 2 * Real.sqrt M * Real.sqrt x + 8 * Real.sqrt M * Real.sqrt x := by nlinarith
            _ = 2 * (5 * Real.sqrt M) * Real.sqrt x := by ring
            _ ≤ 2 * K * Real.sqrt x := by gcongr
        · push Not at h1le
          have hneg : Real.log (Q x) < 0 := Real.log_neg (hQ_pos x) h1le
          have hlow : Real.log (r ^ 2) ≤ Real.log (Q x) := Real.log_le_log (by positivity) hQ_lb
          have hle1 : |Real.log (Q x)| ≤ |Real.log (r ^ 2)| := by
            rw [abs_of_neg hneg]; linarith [neg_abs_le (Real.log (r ^ 2))]
          have hle2 : |Real.log (r ^ 2)| / 2 ≤ K :=
            (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
          calc |Real.log (Q x)| ≤ |Real.log (r ^ 2)| := hle1
            _ ≤ 2 * K := by linarith
            _ ≤ 2 * K * Real.sqrt x := by nlinarith [hK_pos]
      have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
      have hsqrt_gt : 4 * K / ε ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by positivity) hxpos.le]
        exact le_trans (le_max_right _ _) hx
      rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hxpos]
      have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      calc |Real.log (Q x)| / (2 * x)
        _ ≤ (2 * K * Real.sqrt x) / (2 * x) := by gcongr
        _ = K / Real.sqrt x := by
            calc (2 * K * Real.sqrt x) / (2 * x)
              _ = (2 * K * Real.sqrt x) / (2 * (Real.sqrt x * Real.sqrt x)) := by rw [hmul]
              _ = K / Real.sqrt x := by field_simp [hsqrt_pos.ne']
        _ ≤ ε / 4 := by
            rw [div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 4)]
            have := mul_le_mul_of_nonneg_left hsqrt_gt hε.le
            field_simp [hε.ne'] at this
            linarith
        _ < ε := by linarith
    have h2 : Filter.Tendsto (fun x : ℝ ↦ (b / 2) * (Real.log (P₁ x) - Real.log (P₂ x)))
        Filter.atTop (nhds 0) := by
      have hrew : ∀ᶠ x : ℝ in Filter.atTop,
          Real.log (P₁ x) - Real.log (P₂ x) =
            Real.log ((a ^ 2 + (1 / x - b) ^ 2) / (a ^ 2 + (1 / x + b) ^ 2)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        have hp1 : 0 < a ^ 2 + (1 / x - b) ^ 2 := by positivity
        have hp2 : 0 < a ^ 2 + (1 / x + b) ^ 2 := by positivity
        rw [← Real.log_div (hP₁_pos x).ne' (hP₂_pos x).ne']
        congr 1
        dsimp [P₁, P₂]
        field_simp [hx.ne']
      have hrat : Filter.Tendsto
          (fun x : ℝ ↦ (a ^ 2 + (1 / x - b) ^ 2) / (a ^ 2 + (1 / x + b) ^ 2))
          Filter.atTop (nhds 1) := by
        have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 / x) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop Filter.tendsto_id
        have hnum := (tendsto_const_nhds (x := a ^ 2)).add
          ((hinv.sub (tendsto_const_nhds (x := b))).pow 2)
        have hden := (tendsto_const_nhds (x := a ^ 2)).add
          ((hinv.add (tendsto_const_nhds (x := b))).pow 2)
        have hc_ne : a ^ 2 + (0 + b) ^ 2 ≠ 0 := by positivity
        have hdiv := hnum.div hden hc_ne
        have heq1 : (a ^ 2 + (0 - b) ^ 2) / (a ^ 2 + (0 + b) ^ 2) = 1 := by
          have : a ^ 2 + (0 + b) ^ 2 ≠ 0 := hc_ne
          field_simp [this]; ring
        rwa [heq1] at hdiv
      have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat).const_mul (b / 2)
      rw [Function.comp_def, Real.log_one, mul_zero] at hlog
      exact hlog.congr' (hrew.mono fun _ hx ↦ by dsimp; rw [hx])
    have h3 : Filter.Tendsto
        (fun x : ℝ ↦ |a| * (Real.arctan ((c * x - b) / |a|) + Real.arctan ((c * x + b) / |a|)))
        Filter.atTop (nhds (Real.pi * |a|)) := by
      have ht1 : Filter.Tendsto (fun x : ℝ ↦ (c * x - b) / |a|) Filter.atTop Filter.atTop :=
        (Filter.tendsto_atTop_add_const_right _ (-b)
          (Filter.tendsto_id.const_mul_atTop hc_pos)).atTop_div_const ha_pos
      have ht2 : Filter.Tendsto (fun x : ℝ ↦ (c * x + b) / |a|) Filter.atTop Filter.atTop :=
        (Filter.tendsto_atTop_add_const_right _ b
          (Filter.tendsto_id.const_mul_atTop hc_pos)).atTop_div_const ha_pos
      have hat1 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht1
      have hat2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht2
      have hsum := (hat1.add hat2).const_mul |a|
      have heq : |a| * (Real.pi / 2 + Real.pi / 2) = Real.pi * |a| := by ring
      rwa [heq] at hsum
    have htot := (h1.add h2).add h3
    simpa [H] using htot
  have hint := integrable_pairLogIntegrand_of_re_ne_zero hz
  have hIoo01 : ∫ x in Set.Ioo (0 : ℝ) 1, pairLogIntegrand z x = H 1 - 0 :=
    integral_Ioo_eq_sub_of_tendsto H (pairLogIntegrand z) zero_lt_one hint.integrableOn
      (fun x hx ↦ hH_deriv x hx.1.ne')
      (hlim_zero.mono_left (nhdsWithin_mono 0 fun _ hx ↦ LT.lt.ne' hx))
      ((hH_deriv 1 one_ne_zero).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hIoi1 : ∫ x in Set.Ioi (1 : ℝ), pairLogIntegrand z x = Real.pi * |a| - H 1 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x hx ↦ hH_deriv x (by linarith [hx.out])) hint.integrableOn hlim_top
  have hIoi0 : ∫ x in Set.Ioi (0 : ℝ), pairLogIntegrand z x = Real.pi * |a| := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hi1 : ∫ x in Set.Ioc (0 : ℝ) 1, pairLogIntegrand z x = H 1 - 0 := by
      rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, hIoo01]
    rw [hsplit, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi hint.integrableOn hint.integrableOn, hi1, hIoi1]
    ring
  have hIic0 : ∫ x in Set.Iic (0 : ℝ), pairLogIntegrand z x = Real.pi * |a| := by
    have hneg := integral_comp_neg_Iic (0 : ℝ) (pairLogIntegrand z)
    have hsame : (fun x : ℝ ↦ pairLogIntegrand z (-x)) = pairLogIntegrand z := by
      ext x
      simp only [pairLogIntegrand_eq_of_re_ne_zero hz, neg_sq]
      congr 2; ring
    rw [hsame, neg_zero] at hneg
    rw [hneg, hIoi0]
  rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, hIic0, hIoi0]
  ring

private theorem pairLogIntegrand_ae_eq_mul_of_re_eq_zero {z : ℂ} (hz : z.re = 0) (hz0 : z.im ≠ 0) :
    (fun x : ℝ ↦ z.im ^ 2 * (((z.im * x) ^ 2)⁻¹ * Real.log (1 - (z.im * x) ^ 2))) =ᵐ[
      MeasureTheory.volume] pairLogIntegrand z := by
  let b : ℝ := z.im
  have hz_eq : z = Complex.I * b := Complex.ext (by simpa using hz) (by simp [b])
  have hae1 : ∀ᵐ (x : ℝ) ∂MeasureTheory.volume, x ≠ 1 / b := by
    rw [MeasureTheory.ae_iff]
    exact MeasureTheory.measure_mono_null (fun _ h ↦ not_not.mp h)
      (MeasureTheory.measure_singleton _)
  have hae2 : ∀ᵐ (x : ℝ) ∂MeasureTheory.volume, x ≠ -(1 / b) := by
    rw [MeasureTheory.ae_iff]
    exact MeasureTheory.measure_mono_null (fun _ h ↦ not_not.mp h)
      (MeasureTheory.measure_singleton _)
  filter_upwards [hae1, hae2] with x hx1 hx2
  have h1 : 1 - b * x ≠ 0 := fun h ↦ hx1 (eq_div_of_mul_eq hz0 (by linarith : x * b = 1))
  have h2 : 1 + b * x ≠ 0 := fun h ↦ hx2 (by
    rw [← neg_div]
    exact eq_div_of_mul_eq hz0 (by linarith : x * b = -1))
  have hn1 : ‖Complex.I - z * x‖ = |1 - b * x| := by
    rw [hz_eq]
    have heq : Complex.I - (Complex.I * b) * x = Complex.I * ((1 - b * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hn2 : ‖Complex.I - starRingEnd ℂ z * x‖ = |1 + b * x| := by
    rw [hz_eq]
    have heq : Complex.I - starRingEnd ℂ (Complex.I * b) * x =
        Complex.I * ((1 + b * x : ℝ) : ℂ) := by
      simp; ring
    rw [heq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  dsimp [pairLogIntegrand]
  rw [hn1, hn2, Real.log_abs, Real.log_abs, ← mul_add, ← Real.log_mul h1 h2,
    show (1 - b * x) * (1 + b * x) = 1 - (b * x) ^ 2 by ring]
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hb0 : b ≠ 0 := hz0
    calc b ^ 2 * (((b * x) ^ 2)⁻¹ * Real.log (1 - (b * x) ^ 2))
      _ = (x ^ 2)⁻¹ * Real.log (1 - (b * x) ^ 2) := by field_simp [hx0, hb0]

private theorem integrable_pairLogIntegrand_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    MeasureTheory.Integrable (pairLogIntegrand z) := by
  by_cases hz0 : z.im = 0
  · have hz_zero : z = 0 := Complex.ext hz hz0
    have heq : pairLogIntegrand z = fun _ : ℝ ↦ 0 := by
      ext x; simp [pairLogIntegrand, hz_zero]
    rw [heq]
    exact MeasureTheory.integrable_zero _ _ _
  · have hint_base : MeasureTheory.Integrable
        (fun x : ℝ ↦ ((z.im * x) ^ 2)⁻¹ * Real.log (1 - (z.im * x) ^ 2)) :=
      (MeasureTheory.integrable_comp_mul_left_iff
        (fun t : ℝ ↦ (t ^ 2)⁻¹ * Real.log (1 - t ^ 2)) hz0).mpr integrable_inv_sq_mul_log_sub_sq
    exact (hint_base.const_mul (z.im ^ 2)).congr (pairLogIntegrand_ae_eq_mul_of_re_eq_zero hz hz0)

private theorem integral_pairLogIntegrand_of_re_eq_zero {z : ℂ} (hz : z.re = 0) :
    ∫ x : ℝ, pairLogIntegrand z x = 0 := by
  by_cases hz0 : z.im = 0
  · have hz_zero : z = 0 := Complex.ext hz hz0
    simp [pairLogIntegrand, hz_zero]
  · rw [← MeasureTheory.integral_congr_ae (pairLogIntegrand_ae_eq_mul_of_re_eq_zero hz hz0),
      MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left
        (fun t : ℝ ↦ (t ^ 2)⁻¹ * Real.log (1 - t ^ 2)) z.im,
      integral_inv_sq_mul_log_sub_sq, smul_zero, mul_zero]

private theorem integrable_pairLogIntegrand (z : ℂ) :
    MeasureTheory.Integrable (pairLogIntegrand z) := by
  by_cases hz : z.re = 0
  · exact integrable_pairLogIntegrand_of_re_eq_zero hz
  · exact integrable_pairLogIntegrand_of_re_ne_zero hz

private theorem integral_pairLogIntegrand (z : ℂ) :
    ∫ x : ℝ, pairLogIntegrand z x = 2 * (Real.pi * |z.re|) := by
  by_cases hz : z.re = 0
  · rw [hz, abs_zero, mul_zero, mul_zero]
    exact integral_pairLogIntegrand_of_re_eq_zero hz
  · exact integral_pairLogIntegrand_of_re_ne_zero hz

private theorem coulsonLogNormIntegrand_ae_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    (fun x : ℝ ↦ (1 / 2 : ℝ) * (S.eigenvalues.map fun z : ℂ ↦ pairLogIntegrand z x).sum) =ᵐ[
      MeasureTheory.volume] coulsonLogNormIntegrand S := by
  let pC := S.charpoly.map (algebraMap ℝ ℂ)
  have hpC : pC.Monic := by
    dsimp [pC]; rw [SignedDigraph.charpoly_def]; exact (Matrix.charpoly_monic (S.adjMatrix ℝ)).map _
  have hs : pC.Splits := IsAlgClosed.splits pC
  have hcards : pC.roots.card = Fintype.card V := by
    rw [monic_splits_roots_card pC]
    dsimp [pC]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      SignedDigraph.charpoly_def, Matrix.charpoly_natDegree_eq_dim]
  have hae0 : ∀ᵐ (x : ℝ) ∂MeasureTheory.volume, x ≠ (0 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    exact MeasureTheory.measure_mono_null (fun _ h ↦ not_not.mp h)
      (MeasureTheory.measure_singleton _)
  have hae_roots : ∀ m : Multiset ℂ, ∀ᵐ (x : ℝ) ∂MeasureTheory.volume,
      ∀ z ∈ m, ‖Complex.I - z * x‖ ≠ 0 := by
    intro m
    induction m using Multiset.induction with
    | empty => exact Filter.Eventually.of_forall fun _ _ hz ↦ (Multiset.notMem_zero _ hz).elim
    | cons a t ih =>
      have ha : ∀ᵐ (x : ℝ) ∂MeasureTheory.volume, ‖Complex.I - a * x‖ ≠ 0 := by
        by_cases ha0 : a.re = 0 ∧ a.im ≠ 0
        · let b₀ : ℝ := 1 / a.im
          have hae_b : ∀ᵐ (x : ℝ) ∂MeasureTheory.volume, x ≠ b₀ := by
            rw [MeasureTheory.ae_iff]
            exact MeasureTheory.measure_mono_null (fun _ h ↦ not_not.mp h)
              (MeasureTheory.measure_singleton _)
          filter_upwards [hae_b] with x hx h0
          rw [norm_eq_zero, sub_eq_zero] at h0
          have him := congrArg Complex.im h0
          simp only [Complex.I_im, Complex.mul_im, ha0.1, Complex.ofReal_im, mul_zero,
            Complex.ofReal_re, zero_add] at him
          have haim : a.im ≠ 0 := ha0.2
          apply hx
          dsimp [b₀]
          field_simp [haim]
          linarith
        · refine Filter.Eventually.of_forall fun (x : ℝ) h0 ↦ ?_
          rw [norm_eq_zero, sub_eq_zero] at h0
          have hre := congrArg Complex.re h0
          have him := congrArg Complex.im h0
          simp only [Complex.I_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero] at hre
          simp only [Complex.I_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero] at him
          by_cases hare : a.re = 0
          · have haim : a.im = 0 := by
              by_contra hne; exact ha0 ⟨hare, hne⟩
            rw [haim, zero_mul] at him
            linarith
          · have hx0 : x = 0 := (mul_eq_zero.mp hre.symm).resolve_left hare
            rw [hx0, mul_zero] at him
            linarith
      filter_upwards [ha, ih] with x hax htx z hz
      rcases Multiset.mem_cons.mp hz with rfl | hzt
      · exact hax
      · exact htx z hzt
  have hconj := charpoly_map_roots_conj S
  filter_upwards [hae0, hae_roots S.eigenvalues] with x hx0 hxroots
  have hroots_conj : ∀ z ∈ S.eigenvalues, ‖Complex.I - starRingEnd ℂ z * x‖ ≠ 0 := by
    intro z hz
    have hmem : starRingEnd ℂ z ∈ S.eigenvalues := by
      rw [SignedDigraph.eigenvalues_def, ← hconj]
      exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
    exact hxroots (starRingEnd ℂ z) hmem
  have heval : (x : ℂ) ^ Fintype.card V * pC.eval (Complex.I / x) =
      (S.eigenvalues.map fun z ↦ Complex.I - z * x).prod := by
    rw [hs.eval_eq_prod_roots_of_monic hpC, ← hcards,
      pow_card_mul_prod_div pC.roots (Complex.ofReal_ne_zero.mpr hx0)]
    rfl
  have hnorm_eq : ‖(x : ℂ) ^ Fintype.card V * pC.eval (Complex.I / x)‖ =
      (S.eigenvalues.map fun z ↦ ‖Complex.I - z * x‖).prod := by
    rw [heval, multiset_prod_norm]
  have hlog1 : Real.log ‖(x : ℂ) ^ Fintype.card V * pC.eval (Complex.I / x)‖ =
      (S.eigenvalues.map fun z ↦ Real.log ‖Complex.I - z * x‖).sum := by
    rw [hnorm_eq]
    exact log_multiset_prod_of_ne_zero S.eigenvalues (fun z ↦ ‖Complex.I - z * x‖) hxroots
  have hlog2 : (S.eigenvalues.map fun z ↦ Real.log ‖Complex.I - z * x‖).sum =
      (S.eigenvalues.map fun z ↦ Real.log ‖Complex.I - starRingEnd ℂ z * x‖).sum := by
    conv_lhs => rw [SignedDigraph.eigenvalues_def, ← hconj, Multiset.map_map]
    rfl
  have hpair : (S.eigenvalues.map fun z ↦ pairLogIntegrand z x).sum =
      2 * ((x ^ 2)⁻¹ * Real.log ‖(x : ℂ) ^ Fintype.card V * pC.eval (Complex.I / x)‖) := by
    have hsum_split : (S.eigenvalues.map fun z ↦ pairLogIntegrand z x).sum =
        (S.eigenvalues.map fun z ↦ (x ^ 2)⁻¹ * Real.log ‖Complex.I - z * x‖).sum +
        (S.eigenvalues.map fun z ↦ (x ^ 2)⁻¹ * Real.log ‖Complex.I - starRingEnd ℂ z * x‖).sum := by
      clear hxroots hroots_conj heval hnorm_eq hlog1 hlog2
      induction S.eigenvalues using Multiset.induction with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [ih]
        dsimp [pairLogIntegrand]
        ring
    have hmul1 : (S.eigenvalues.map fun z ↦ (x ^ 2)⁻¹ * Real.log ‖Complex.I - z * x‖).sum =
        (x ^ 2)⁻¹ * (S.eigenvalues.map fun z ↦ Real.log ‖Complex.I - z * x‖).sum := by
      clear hxroots hroots_conj heval hnorm_eq hlog1 hlog2 hsum_split
      induction S.eigenvalues using Multiset.induction with
      | empty => simp
      | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih]
    have hmul2 :
        (S.eigenvalues.map fun z ↦ (x ^ 2)⁻¹ * Real.log ‖Complex.I - starRingEnd ℂ z * x‖).sum =
        (x ^ 2)⁻¹ * (S.eigenvalues.map fun z ↦ Real.log ‖Complex.I - starRingEnd ℂ z * x‖).sum := by
      clear hxroots hroots_conj heval hnorm_eq hlog1 hlog2 hsum_split hmul1
      induction S.eigenvalues using Multiset.induction with
      | empty => simp
      | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih]
    rw [hsum_split, hmul1, hmul2, ← hlog2, ← hlog1]
    ring
  dsimp [coulsonLogNormIntegrand]
  rw [hpair]
  ring

namespace SignedDigraph

/-- For every finite signed digraph `S`, the repaired Coulson log-norm integrand
`(1 / x^2) log |x^n φ_S(i / x)|` is Lebesgue integrable on `ℝ`. -/
theorem integrable_coulsonLogNormIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    MeasureTheory.Integrable (coulsonLogNormIntegrand S) := by
  have hsum : MeasureTheory.Integrable
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (S.eigenvalues.map fun z : ℂ ↦ pairLogIntegrand z x).sum) := by
    refine MeasureTheory.Integrable.const_mul ?_ (1 / 2 : ℝ)
    induction S.eigenvalues using Multiset.induction with
    | empty =>
      simp only [Multiset.map_zero, Multiset.sum_zero]
      exact MeasureTheory.integrable_zero _ _ _
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (integrable_pairLogIntegrand a).add ih
  exact hsum.congr (coulsonLogNormIntegrand_ae_eq_sum S)

/-- **Corollary 3.5 (repaired modulus form)**: for every finite signed digraph `S`,
`S.energy = (1 / π) ∫_{-∞}^{∞} (1 / x^2) log |x^n φ_S(i / x)| dx`. -/
theorem coulson_log_norm_formula {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    S.energy = (Real.pi)⁻¹ * ∫ x : ℝ, coulsonLogNormIntegrand S x := by
  have hint_sum : ∫ x : ℝ, (S.eigenvalues.map fun z : ℂ ↦ pairLogIntegrand z x).sum =
      (S.eigenvalues.map fun z : ℂ ↦ ∫ x : ℝ, pairLogIntegrand z x).sum :=
    integral_multiset_sum (m := S.eigenvalues) (f := pairLogIntegrand)
      fun z _ ↦ integrable_pairLogIntegrand z
  have hval : (S.eigenvalues.map fun z : ℂ ↦ ∫ x : ℝ, pairLogIntegrand z x).sum =
      2 * Real.pi * S.energy := by
    simp_rw [integral_pairLogIntegrand]
    rw [energy_eq_sum_abs_re]
    clear hint_sum
    induction S.eigenvalues using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      ring
  rw [← MeasureTheory.integral_congr_ae (coulsonLogNormIntegrand_ae_eq_sum S),
    MeasureTheory.integral_const_mul, hint_sum, hval]
  field_simp [Real.pi_ne_zero]

end SignedDigraph

/-- **Formalization note for Corollary 3.5**: the unamended complex-logarithm integrand
`x^{-2} Complex.log (x^n φ_S(i / x))` fails to be Lebesgue integrable on `ℝ` for `S = bfC_2`,
because `x^2 φ_{bfC_2}(i / x) = x^2 - 1 < 0` on `(-1, 1)`, so its imaginary part equals `π / x^2`
on `(0, 1)`. -/
theorem coulson_complex_log_not_integrable :
    ¬ MeasureTheory.Integrable (coulsonComplexLogIntegrand (SignedDigraph.negCycle 2)) := by
  intro hint
  have him_Ioo : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (coulsonComplexLogIntegrand (SignedDigraph.negCycle 2) x).im)
      (Set.Ioo (0 : ℝ) 1) := by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.integrable_comp hint).integrableOn
  have hchar : (SignedDigraph.negCycle 2).charpoly = Polynomial.X ^ 2 + 1 :=
    SignedDigraph.negCycle_charpoly (by decide)
  have heq : Set.EqOn
      (fun x : ℝ ↦ Real.pi * x ^ (-2 : ℝ))
      (fun x : ℝ ↦ (coulsonComplexLogIntegrand (SignedDigraph.negCycle 2) x).im)
      (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hlt : x ^ 2 - 1 < 0 := by nlinarith [hx.1, hx.2]
    have heval : (x : ℂ) ^ Fintype.card (Fin 2) *
        ((SignedDigraph.negCycle 2).charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I / x) =
        ((x ^ 2 - 1 : ℝ) : ℂ) := by
      rw [Fintype.card_fin, hchar]
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [div_pow, Complex.I_sq]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hx0]; ring
    have hlog_im : (Complex.log ((x ^ 2 - 1 : ℝ) : ℂ)).im = Real.pi := by
      rw [Complex.log_im, Complex.arg_ofReal_of_neg hlt]
    have hmul : (((x : ℂ) ^ 2)⁻¹ * Complex.log ((x ^ 2 - 1 : ℝ) : ℂ)).im =
        (x ^ 2)⁻¹ * Real.pi := by
      rw [show (((x : ℂ) ^ 2)⁻¹) = (((x ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.im_ofReal_mul, hlog_im]
    dsimp [coulsonComplexLogIntegrand]
    rw [heval, hmul, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.1.le,
      Real.rpow_natCast]
    ring
  have hpow_int : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    ((him_Ioo.congr_fun (fun x hx ↦ (heq hx).symm) measurableSet_Ioo).const_mul (Real.pi)⁻¹).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Real.pi_ne_zero])
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hpow_int
  norm_num at hpow_int

end CoulsonLogNorm

/-! ### 2. Characteristic Polynomial of Uniform-Cycle-Length Sidigraphs (Theorem 3.6) -/

section UniformCycleLength

namespace SignedDigraph

/-- A signed digraph `S` lies in `S_{n, h}` if every directed cycle of `S` has length `h`. -/
@[expose] def IsUniformCycleLength {V : Type*} (S : SignedDigraph V) (h : ℕ) : Prop :=
  ∀ C : List V, S.IsDirectedCycle' C → C.length = h

theorem isUniformCycleLength_def {V : Type*} (S : SignedDigraph V) (h : ℕ) :
    S.IsUniformCycleLength h ↔ ∀ C : List V, S.IsDirectedCycle' C → C.length = h := by rfl

/-- Coefficient `c^*(S, m) = (# positive linear subdigraphs of order m) - (# negative linear
subdigraphs of order m)` (**Theorem 3.6**). -/
@[expose] noncomputable def cStar {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (m : ℕ) : ℤ :=
  ∑ L ∈ S.linearSubdigraphs m, S.linearSign L

theorem cStar_def {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (m : ℕ) :
    S.cStar m = ∑ L ∈ S.linearSubdigraphs m, S.linearSign L := by rfl

theorem cStar_eq_pos_sub_neg {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (m : ℕ) :
    S.cStar m =
      (((S.linearSubdigraphs m).filter fun L ↦ S.linearSign L = 1).card : ℤ) -
      (((S.linearSubdigraphs m).filter fun L ↦ S.linearSign L = -1).card : ℤ) := by
  let sPos := (S.linearSubdigraphs m).filter fun L ↦ S.linearSign L = 1
  let sNeg := (S.linearSubdigraphs m).filter fun L ↦ S.linearSign L = -1
  have hpart : S.linearSubdigraphs m = sPos ∪ sNeg := by
    ext L; simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hL ↦ (S.linearSign_eq_one_or_neg_one (S.mem_linearSubdigraphs_iff.mp hL)).elim
      (fun h ↦ Or.inl ⟨hL, h⟩) (fun h ↦ Or.inr ⟨hL, h⟩), fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint sPos sNeg := Finset.disjoint_left.mpr fun L hL1 hL2 ↦ by
    have h1 := (Finset.mem_filter.mp hL1).2; have h2 := (Finset.mem_filter.mp hL2).2; omega
  have hp1 : ∑ L ∈ sPos, S.linearSign L = (sPos.card : ℤ) := by
    trans ∑ _L ∈ sPos, (1 : ℤ)
    · exact Finset.sum_congr rfl fun L hL ↦ (Finset.mem_filter.mp hL).2
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hn1 : ∑ L ∈ sNeg, S.linearSign L = -(sNeg.card : ℤ) := by
    trans ∑ _L ∈ sNeg, (-1 : ℤ)
    · exact Finset.sum_congr rfl fun L hL ↦ (Finset.mem_filter.mp hL).2
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [cStar_def]
  calc ∑ L ∈ S.linearSubdigraphs m, S.linearSign L
    _ = ∑ L ∈ sPos ∪ sNeg, S.linearSign L := by rw [hpart]
    _ = ∑ L ∈ sPos, S.linearSign L + ∑ L ∈ sNeg, S.linearSign L := Finset.sum_union hdisj
    _ = (sPos.card : ℤ) - (sNeg.card : ℤ) := by rw [hp1, hn1, sub_eq_add_neg]

private theorem linearSubdigraph_cycles_card_of_isUniformCycleLength {V : Type*}
    [Fintype V] [DecidableEq V] {S : SignedDigraph V} {h m : ℕ}
    (hS : S.IsUniformCycleLength h) {L : LinearSubdigraph V} (hL : S.IsLinearSubdigraph m L) :
    L.arcs.card = L.componentCount * h := by
  rw [← sum_card_cycles_eq_card_arcs L]
  have hconst : ∀ W ∈ L.cycles, W.card = h := by
    intro W hW
    obtain ⟨C, hC, hlen, _⟩ := S.cycle_exists_isDirectedCycle'_of_mem_cycles hL hW
    rw [← hlen]
    exact hS C hC
  calc ∑ W ∈ L.cycles, W.card
    _ = ∑ _ ∈ L.cycles, h := Finset.sum_congr rfl hconst
    _ = L.cycles.card * h := by simp [Finset.sum_const, smul_eq_mul]
    _ = L.componentCount * h := rfl

/-- **Theorem 3.6**: If every directed cycle of `S` has length `h > 0`, then
`φ_S(x) = x^n + ∑_{k=1}^{⌊n / h⌋} (-1)^k c^*(S, kh) x^{n - kh}`. -/
theorem charpoly_of_isUniformCycleLength {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) {h : ℕ} (hh : 0 < h) (hS : S.IsUniformCycleLength h) :
    S.charpoly =
      Polynomial.X ^ Fintype.card V +
        ∑ k ∈ Finset.Icc 1 (Fintype.card V / h),
          Polynomial.C ((-1 : ℝ) ^ k * (S.cStar (k * h) : ℝ)) *
            Polynomial.X ^ (Fintype.card V - k * h) := by
  let n := Fintype.card V
  rw [charpoly_def, Matrix.charpoly_eq_sum_skewCharpolyCoeff (S.adjMatrix ℝ)]
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Matrix.skewCharpolyCoeff_zero, map_one, one_mul,
    Nat.sub_zero]
  congr 1
  have hcoeff_zero : ∀ m ∈ Finset.Icc 1 n, ¬ h ∣ m →
      (S.adjMatrix ℝ).skewCharpolyCoeff m = 0 := by
    intro m _ hndiv
    rw [S.skewCharpolyCoeff_eq_sum_linearSubdigraphs m]
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    exfalso
    have hL' := S.mem_linearSubdigraphs_iff.mp hL
    have heq := linearSubdigraph_cycles_card_of_isUniformCycleLength hS hL'
    rw [hL'.2.2] at heq
    exact hndiv ⟨L.componentCount, by linarith⟩
  have hcoeff_mul : ∀ k ∈ Finset.Icc 1 (n / h),
      (S.adjMatrix ℝ).skewCharpolyCoeff (k * h) = (-1 : ℝ) ^ k * (S.cStar (k * h) : ℝ) := by
    intro k _
    rw [S.skewCharpolyCoeff_eq_sum_linearSubdigraphs (k * h), cStar_def]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    have hL' := S.mem_linearSubdigraphs_iff.mp hL
    have heq := linearSubdigraph_cycles_card_of_isUniformCycleLength hS hL'
    rw [hL'.2.2] at heq
    have hk_eq : L.componentCount = k := Nat.mul_right_cancel hh heq.symm
    rw [hk_eq, S.linearSign_def L]
    push_cast
    rfl
  have hfilt : ∑ m ∈ Finset.Icc 1 n,
      Polynomial.C ((S.adjMatrix ℝ).skewCharpolyCoeff m) * Polynomial.X ^ (n - m) =
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ h ∣ m),
        Polynomial.C ((S.adjMatrix ℝ).skewCharpolyCoeff m) * Polynomial.X ^ (n - m) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
    have hndiv : ¬ h ∣ m := fun hd ↦ hnot (Finset.mem_filter.mpr ⟨hm, hd⟩)
    rw [hcoeff_zero m hm hndiv, map_zero, zero_mul]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun k : ℕ ↦ k * h) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_left h k⟩
    · nlinarith
    · exact (Nat.mul_le_mul_right h hk2).trans (Nat.div_mul_le_self n h)
  · intro k₁ _ k₂ _ heq
    exact Nat.mul_right_cancel hh heq
  · intro m hm
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm) with ⟨hmI, k, rfl⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm1, hm2⟩
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      omega
    have hk2 : k ≤ n / h := (Nat.le_div_iff_mul_le hh).mpr (by simpa [mul_comm] using hm2)
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk1, hk2⟩), mul_comm k h⟩
  · intro k hk
    rw [hcoeff_mul k hk]

end SignedDigraph

end UniformCycleLength

/-! ### 3. Quasi-Order `S^*_{n, h}` and Energy Monotonicity (Definition 3.7 and Theorem 3.8) -/

section QuasiOrderMonotonicity

namespace SignedDigraph

/-- Membership in `S^*_{n, h}` (**Definition 3.7**): every directed cycle has length `h` and
`c^*(S, kh) ≥ 0` for all `1 ≤ k ≤ ⌊n / h⌋`. -/
@[expose] def IsNonnegCStar {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (h : ℕ) : Prop :=
  S.IsUniformCycleLength h ∧ ∀ k ∈ Finset.Icc 1 (Fintype.card V / h), 0 ≤ S.cStar (k * h)

theorem isNonnegCStar_def {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (h : ℕ) :
    S.IsNonnegCStar h ↔
      S.IsUniformCycleLength h ∧ ∀ k ∈ Finset.Icc 1 (Fintype.card V / h), 0 ≤ S.cStar (k * h) := by
  rfl

/-- Quasi-order `S₁ ⪯ S₂` on `S^*_{n, h}` (**Definition 3.7**). -/
@[expose] def CStarLE {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (S₁ : SignedDigraph V₁) (S₂ : SignedDigraph V₂) (h : ℕ) : Prop :=
  Fintype.card V₁ = Fintype.card V₂ ∧
    ∀ k ∈ Finset.Icc 1 (Fintype.card V₁ / h), S₁.cStar (k * h) ≤ S₂.cStar (k * h)

theorem cStarLE_def {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (S₁ : SignedDigraph V₁) (S₂ : SignedDigraph V₂) (h : ℕ) :
    S₁.CStarLE S₂ h ↔
      Fintype.card V₁ = Fintype.card V₂ ∧
        ∀ k ∈ Finset.Icc 1 (Fintype.card V₁ / h), S₁.cStar (k * h) ≤ S₂.cStar (k * h) := by
  rfl

/-- Strict quasi-order `S₁ ≺ S₂` on `S^*_{n, h}` (**Definition 3.7**). -/
@[expose] def CStarLT {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (S₁ : SignedDigraph V₁) (S₂ : SignedDigraph V₂) (h : ℕ) : Prop :=
  S₁.CStarLE S₂ h ∧
    ∃ k ∈ Finset.Icc 1 (Fintype.card V₁ / h), S₁.cStar (k * h) < S₂.cStar (k * h)

theorem cStarLT_def {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (S₁ : SignedDigraph V₁) (S₂ : SignedDigraph V₂) (h : ℕ) :
    S₁.CStarLT S₂ h ↔
      S₁.CStarLE S₂ h ∧
        ∃ k ∈ Finset.Icc 1 (Fintype.card V₁ / h), S₁.cStar (k * h) < S₂.cStar (k * h) := by
  rfl

theorem cStarLE_refl {V : Type*} [Fintype V] [DecidableEq V] (S : SignedDigraph V) (h : ℕ) :
    S.CStarLE S h := ⟨rfl, fun _ _ ↦ le_rfl⟩

theorem cStarLE_trans {V₁ V₂ V₃ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype V₃] [DecidableEq V₃] {S₁ : SignedDigraph V₁} {S₂ : SignedDigraph V₂}
    {S₃ : SignedDigraph V₃} {h : ℕ} (h12 : S₁.CStarLE S₂ h) (h23 : S₂.CStarLE S₃ h) :
    S₁.CStarLE S₃ h :=
  ⟨h12.1.trans h23.1, fun k hk ↦
    (h12.2 k hk).trans (h23.2 k (by rwa [← h12.1]))⟩

private theorem neg_one_pow_mul_inv_I_pow_four_mul_add_two (k t : ℕ) :
    ((-1 : ℂ) ^ k * (Complex.I⁻¹) ^ (k * (4 * t + 2))) = 1 := by
  have hI2 : (Complex.I⁻¹) ^ 2 = (-1 : ℂ) := by
    rw [inv_pow, Complex.I_sq]; norm_num
  have hI4 : (Complex.I⁻¹) ^ 4 = (1 : ℂ) := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, hI2]; norm_num
  have hbase : (Complex.I⁻¹) ^ (4 * t + 2) = (-1 : ℂ) := by
    rw [pow_add, pow_mul, hI4, one_pow, one_mul, hI2]
  rw [mul_comm k (4 * t + 2), pow_mul, hbase, ← mul_pow]
  norm_num

theorem coulsonLogNormIntegrand_ae_eq_cStar {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) {t : ℕ} (hS : S.IsNonnegCStar (4 * t + 2)) :
    (fun x : ℝ ↦ coulsonLogNormIntegrand S x) =ᵐ[MeasureTheory.volume]
      (fun x : ℝ ↦ (x ^ 2)⁻¹ * Real.log
        (1 + ∑ k ∈ Finset.Icc 1 (Fintype.card V / (4 * t + 2)),
          (S.cStar (k * (4 * t + 2)) : ℝ) * x ^ (k * (4 * t + 2)))) := by
  let h := 4 * t + 2
  have hh : 0 < h := by dsimp [h]; omega
  let n := Fintype.card V
  have hchar := S.charpoly_of_isUniformCycleLength hh hS.1
  have hpos_val : ∀ x : ℝ,
      1 ≤ 1 + ∑ k ∈ Finset.Icc 1 (n / h), (S.cStar (k * h) : ℝ) * x ^ (k * h) := by
    intro x
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ ?_)
    have hc_nn : (0 : ℝ) ≤ (S.cStar (k * h) : ℝ) := by exact_mod_cast hS.2 k hk
    have hpow_nn : 0 ≤ x ^ (k * h) := by
      have heven : k * h = 2 * (k * (2 * t + 1)) := by dsimp [h]; ring
      rw [heven, pow_mul]
      positivity
    exact mul_nonneg hc_nn hpow_nn
  have hae0 : ∀ᵐ (x : ℝ) ∂MeasureTheory.volume, x ≠ (0 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    exact MeasureTheory.measure_mono_null (fun _ hx ↦ not_not.mp hx)
      (MeasureTheory.measure_singleton _)
  filter_upwards [hae0] with x hx0
  have hcx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hev : (x : ℂ) ^ n * (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I / x) =
      Complex.I ^ n *
        ((1 + ∑ k ∈ Finset.Icc 1 (n / h), (S.cStar (k * h) : ℝ) * x ^ (k * h) : ℝ) : ℂ) := by
    rw [hchar, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Complex.coe_algebraMap]
    rw [← Polynomial.coe_evalRingHom, map_sum, Polynomial.coe_evalRingHom]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_add, Finset.mul_sum]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    · rw [← mul_pow, mul_div_cancel₀ _ hcx]
      change (Complex.I : ℂ) ^ n = Complex.I ^ n * 1
      ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k * h ≤ n :=
        (Nat.mul_le_mul_right h (Finset.mem_Icc.mp hk).2).trans (Nat.div_mul_le_self n h)
      have hpow_split : (x : ℂ) ^ n * (Complex.I / x) ^ (n - k * h) =
          Complex.I ^ n * (Complex.I⁻¹) ^ (k * h) * (x : ℂ) ^ (k * h) := by
        have hsub : (x : ℂ) ^ n = (x : ℂ) ^ (k * h) * (x : ℂ) ^ (n - k * h) := by
          rw [← pow_add, Nat.add_sub_of_le hk_le]
        have hI : Complex.I ^ n * (Complex.I⁻¹) ^ (k * h) = Complex.I ^ (n - k * h) := by
          conv_lhs => rw [show n = (n - k * h) + k * h by omega]
          rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ Complex.I_ne_zero, one_pow, mul_one]
        rw [div_pow, hsub, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hcx), ← hI]; ring
      change (x : ℂ) ^ n * ((-1 : ℂ) ^ k * (S.cStar (k * h) : ℂ) * (Complex.I / x) ^ (n - k * h)) =
          Complex.I ^ n * ((S.cStar (k * h) : ℂ) * (x : ℂ) ^ (k * h))
      calc (x : ℂ) ^ n * ((-1 : ℂ) ^ k * (S.cStar (k * h) : ℂ) * (Complex.I / x) ^ (n - k * h))
        _ = (-1 : ℂ) ^ k * (S.cStar (k * h) : ℂ) *
              ((x : ℂ) ^ n * (Complex.I / x) ^ (n - k * h)) := by ring
        _ = ((-1 : ℂ) ^ k * (Complex.I⁻¹) ^ (k * h)) *
              (Complex.I ^ n * (S.cStar (k * h) : ℂ) * (x : ℂ) ^ (k * h)) := by
            rw [hpow_split]; ring
        _ = Complex.I ^ n * ((S.cStar (k * h) : ℂ) * (x : ℂ) ^ (k * h)) := by
            rw [neg_one_pow_mul_inv_I_pow_four_mul_add_two k t, one_mul]; ring
  have hnorm : ‖(x : ℂ) ^ n * (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I / x)‖ =
      1 + ∑ k ∈ Finset.Icc 1 (n / h), (S.cStar (k * h) : ℝ) * x ^ (k * h) := by
    rw [hev, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hpos_val x])]
  dsimp [coulsonLogNormIntegrand]
  rw [hnorm]

/-- Integrability of the rewritten log-`c^*` integrand in **Theorem 3.8**
(`coulson_log_cStar_formula`). -/
theorem integrable_coulson_log_cStar {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) {t : ℕ} (hS : S.IsNonnegCStar (4 * t + 2)) :
    MeasureTheory.Integrable (fun x : ℝ ↦
      (x ^ 2)⁻¹ * Real.log (1 + ∑ k ∈ Finset.Icc 1 (Fintype.card V / (4 * t + 2)),
        (S.cStar (k * (4 * t + 2)) : ℝ) * x ^ (k * (4 * t + 2)))) :=
  (integrable_coulsonLogNormIntegrand S).congr (coulsonLogNormIntegrand_ae_eq_cStar S hS)

/-- **Theorem 3.8 (integral formula)**: For `h = 4t + 2` and `S ∈ S^*_{n, h}`,
`E(S) = (1 / π) ∫_{-∞}^{∞} (1 / x^2) log (1 + ∑_{k=1}^{⌊n / h⌋} c^*(S, kh) x^{kh}) dx`. -/
theorem coulson_log_cStar_formula {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) {t : ℕ} (hS : S.IsNonnegCStar (4 * t + 2)) :
    S.energy =
      (Real.pi)⁻¹ * ∫ x : ℝ,
        (x ^ 2)⁻¹ * Real.log (1 + ∑ k ∈ Finset.Icc 1 (Fintype.card V / (4 * t + 2)),
          (S.cStar (k * (4 * t + 2)) : ℝ) * x ^ (k * (4 * t + 2))) := by
  rw [coulson_log_norm_formula S,
    MeasureTheory.integral_congr_ae (coulsonLogNormIntegrand_ae_eq_cStar S hS)]

/-- **Theorem 3.8 (strict energy monotonicity)**: For `h = 4t + 2` and `S₁, S₂ ∈ S^*_{n, h}`,
if `S₁ ≺ S₂`, then `E(S₁) < E(S₂)`. -/
theorem energy_lt_of_cStarLT {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {S₁ : SignedDigraph V₁} {S₂ : SignedDigraph V₂} {t : ℕ}
    (hS₁ : S₁.IsNonnegCStar (4 * t + 2)) (hS₂ : S₂.IsNonnegCStar (4 * t + 2))
    (hlt : S₁.CStarLT S₂ (4 * t + 2)) :
    S₁.energy < S₂.energy := by
  let h := 4 * t + 2
  let n := Fintype.card V₁
  have hn : Fintype.card V₂ = n := hlt.1.1.symm
  let f₁ : ℝ → ℝ := fun x ↦
    (x ^ 2)⁻¹ * Real.log (1 + ∑ k ∈ Finset.Icc 1 (n / h), (S₁.cStar (k * h) : ℝ) * x ^ (k * h))
  let f₂ : ℝ → ℝ := fun x ↦
    (x ^ 2)⁻¹ * Real.log (1 + ∑ k ∈ Finset.Icc 1 (n / h), (S₂.cStar (k * h) : ℝ) * x ^ (k * h))
  have hf₁_int : MeasureTheory.Integrable f₁ :=
    (integrable_coulsonLogNormIntegrand S₁).congr (coulsonLogNormIntegrand_ae_eq_cStar S₁ hS₁)
  have hf₂_int : MeasureTheory.Integrable f₂ := by
    simpa only [f₂, hn] using (integrable_coulsonLogNormIntegrand S₂).congr
      (coulsonLogNormIntegrand_ae_eq_cStar S₂ hS₂)
  have hpow_pos : ∀ k : ℕ, ∀ x : ℝ, x ≠ 0 → 0 < x ^ (k * h) := fun k x hx ↦ by
    rw [show k * h = 2 * (k * (2 * t + 1)) by dsimp [h]; ring, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hx) _
  have hpos_of : ∀ (c : ℕ → ℤ), (∀ k ∈ Finset.Icc 1 (n / h), 0 ≤ c k) → ∀ x : ℝ,
      0 < 1 + ∑ k ∈ Finset.Icc 1 (n / h), (c k : ℝ) * x ^ (k * h) := fun c hc x ↦ by
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 (n / h), (c k : ℝ) * x ^ (k * h) := by
      refine Finset.sum_nonneg fun k hk ↦ mul_nonneg (by exact_mod_cast hc k hk) ?_
      rw [show k * h = 2 * (k * (2 * t + 1)) by dsimp [h]; ring, pow_mul]; positivity
    linarith
  have hpos1 := hpos_of (fun k ↦ S₁.cStar (k * h)) hS₁.2
  have hpos2 := hpos_of (fun k ↦ S₂.cStar (k * h)) fun k hk ↦ hS₂.2 k (hn.symm ▸ hk)
  have hlt_pt : ∀ x : ℝ, x ≠ 0 → f₁ x < f₂ x := fun x hx ↦ by
    rcases hlt.2 with ⟨k₀, hk₀, hlt_k₀⟩
    have hsum_lt : ∑ k ∈ Finset.Icc 1 (n / h), (S₁.cStar (k * h) : ℝ) * x ^ (k * h) <
        ∑ k ∈ Finset.Icc 1 (n / h), (S₂.cStar (k * h) : ℝ) * x ^ (k * h) := by
      refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_right
        (Int.cast_le.mpr (hlt.1.2 k hk)) (hpow_pos k x hx).le)
        ⟨k₀, hk₀, mul_lt_mul_of_pos_right (Int.cast_lt.mpr hlt_k₀) (hpow_pos k₀ x hx)⟩
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (hpos1 x) (by linarith))
      (inv_pos.mpr (sq_pos_of_ne_zero hx))
  have hae_vol0 : ∀ᵐ (x : ℝ) ∂MeasureTheory.volume, x ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    exact MeasureTheory.measure_mono_null (fun _ hx ↦ not_not.mp hx)
      (MeasureTheory.measure_singleton _)
  have hIic_le : ∫ x in Set.Iic (1 : ℝ), f₁ x ≤ ∫ x in Set.Iic (1 : ℝ), f₂ x :=
    MeasureTheory.setIntegral_mono_ae hf₁_int.integrableOn hf₂_int.integrableOn
      (hae_vol0.mono fun x hx ↦ (hlt_pt x hx).le)
  have hIoi2_le : ∫ x in Set.Ioi (2 : ℝ), f₁ x ≤ ∫ x in Set.Ioi (2 : ℝ), f₂ x :=
    MeasureTheory.setIntegral_mono_on hf₁_int.integrableOn hf₂_int.integrableOn
      measurableSet_Ioi fun x hx ↦ (hlt_pt x (by linarith [hx.out])).le
  have hcont_of : ∀ (c : ℕ → ℤ),
      (∀ x : ℝ, 0 < 1 + ∑ k ∈ Finset.Icc 1 (n / h), (c k : ℝ) * x ^ (k * h)) →
      ContinuousOn (fun x : ℝ ↦ (x ^ 2)⁻¹ *
        Real.log (1 + ∑ k ∈ Finset.Icc 1 (n / h), (c k : ℝ) * x ^ (k * h)))
        (Set.Icc 1 2) := fun c hp ↦
    ContinuousOn.mul
      ((continuousOn_pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1]))
      (Real.continuousOn_log.comp (Continuous.continuousOn (by fun_prop))
        fun x _ hx0 ↦ (hp x).ne' (Set.mem_singleton_iff.mp hx0))
  have hIoc12_lt : ∫ x in Set.Ioc (1 : ℝ) 2, f₁ x < ∫ x in Set.Ioc (1 : ℝ) 2, f₂ x := by
    have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num : (1 : ℝ) < 2)
      (hcont_of (fun k ↦ S₁.cStar (k * h)) hpos1) (hcont_of (fun k ↦ S₂.cStar (k * h)) hpos2)
      (fun x hx ↦ (hlt_pt x (by linarith [hx.1])).le)
      ⟨3 / 2, ⟨by norm_num, by norm_num⟩, hlt_pt (3 / 2) (by norm_num)⟩
    rwa [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)] at hlt_int
  have htot : ∫ x : ℝ, f₁ x < ∫ x : ℝ, f₂ x := by
    rw [← MeasureTheory.setIntegral_univ (f := f₁), ← MeasureTheory.setIntegral_univ (f := f₂),
      ← Set.Iic_union_Ioi (a := (2 : ℝ)),
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf₁_int.integrableOn hf₁_int.integrableOn,
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hf₂_int.integrableOn hf₂_int.integrableOn,
      ← Set.Iic_union_Ioc_eq_Iic (by norm_num : (1 : ℝ) ≤ 2),
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf₁_int.integrableOn hf₁_int.integrableOn,
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf₂_int.integrableOn hf₂_int.integrableOn]
    linarith
  rw [coulson_log_cStar_formula S₁ hS₁, coulson_log_cStar_formula S₂ hS₂]
  have h2_eq : ∫ x : ℝ, (x ^ 2)⁻¹ * Real.log (1 + ∑ k ∈ Finset.Icc 1 (Fintype.card V₂ / h),
      (S₂.cStar (k * h) : ℝ) * x ^ (k * h)) = ∫ x : ℝ, f₂ x := by simp only [f₂, hn]
  rw [h2_eq]
  exact mul_lt_mul_of_pos_left htot (inv_pos.mpr Real.pi_pos)

/-- Non-degenerate `3`-vertex sidigraph in `S^*_{3, 2}`: one positive `K_2` on `{0, 1}` plus
one isolated vertex (`c^*(S₁, 2) = 1`, `E(S₁) = 2`). -/
@[expose] def cStarWitnessK2 : SignedDigraph (Fin 3) where
  arcSign u v := if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then some .pos else none

theorem cStarWitnessK2_arcSign (u v : Fin 3) :
    cStarWitnessK2.arcSign u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then some .pos else none := by rfl

/-- Non-degenerate `3`-vertex sidigraph in `S^*_{3, 2}`: symmetric positive path `0 ↔ 1 ↔ 2`
(`c^*(S₂, 2) = 2`, `E(S₂) = 2√2`). -/
@[expose] def cStarWitnessP3 : SignedDigraph (Fin 3) where
  arcSign u v :=
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then
      some .pos
    else none

theorem cStarWitnessP3_arcSign (u v : Fin 3) :
    cStarWitnessP3.arcSign u v =
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then
        some .pos
      else none := by rfl

private theorem isUniformCycleLength_two_of_star {V : Type*} (S : SignedDigraph V) (center : V)
    (hadj : ∀ u v, S.digraph.Adj u v → (u = center ∨ v = center) ∧ u ≠ v) :
    S.IsUniformCycleLength 2 := by
  intro C hC
  rw [isDirectedCycle'_iff_forall] at hC
  rcases hC with ⟨hne, hnd, hstep⟩
  have hpos : 0 < C.length := List.length_pos_iff.mpr hne
  have hne1 : C.length ≠ 1 := fun h1 ↦ by
    have hs := hstep 0 hpos
    simp only [h1, zero_add, Nat.mod_self] at hs
    exact (hadj C[0] C[0] hs).2 rfl
  by_contra hne2
  have hgt2 : 2 < C.length := by omega
  have hs0 := hstep 0 hpos
  simp only [zero_add, Nat.mod_eq_of_lt (by omega : 1 < C.length)] at hs0
  have hs1 := hstep 1 (by omega)
  simp only [Nat.mod_eq_of_lt hgt2] at hs1
  have h01 := hadj C[0] C[1] hs0
  have h12 := hadj C[1] C[2] hs1
  have hnd' := List.nodup_iff_injective_getElem.mp hnd
  rcases h01.1 with h0c | h1c
  · have h2c : C[2] = center := h12.1.resolve_left fun h ↦ by
      have := @hnd' ⟨1, by omega⟩ ⟨0, hpos⟩ (h.trans h0c.symm); simp at this
    have := @hnd' ⟨2, hgt2⟩ ⟨0, hpos⟩ (h2c.trans h0c.symm); simp at this
  · have hm := hstep (C.length - 1) (by omega)
    simp only [Nat.sub_add_cancel hpos, Nat.mod_self] at hm
    rcases (hadj _ _ hm).1 with hlc | h0c
    · have := @hnd' ⟨C.length - 1, by omega⟩ ⟨1, by omega⟩ (hlc.trans h1c.symm)
      simp at this; omega
    · have := @hnd' ⟨0, hpos⟩ ⟨1, by omega⟩ (h0c.trans h1c.symm); simp at this

theorem cStarWitnessK2_isUniformCycleLength : cStarWitnessK2.IsUniformCycleLength 2 :=
  isUniformCycleLength_two_of_star cStarWitnessK2 1 fun u v huv ↦ by
    rw [digraph_adj, cStarWitnessK2_arcSign] at huv
    fin_cases u <;> fin_cases v <;> simp_all

theorem cStarWitnessP3_isUniformCycleLength : cStarWitnessP3.IsUniformCycleLength 2 :=
  isUniformCycleLength_two_of_star cStarWitnessP3 1 fun u v huv ↦ by
    rw [digraph_adj, cStarWitnessP3_arcSign] at huv
    fin_cases u <;> fin_cases v <;> simp_all

private theorem fin3_uniform2_cStar_two (S : SignedDigraph (Fin 3))
    (hS : S.IsUniformCycleLength 2) (b : ℤ)
    (hs2 : (S.adjMatrix ℤ).skewCharpolyCoeff 2 = -b) : S.cStar 2 = b := by
  have h1 := S.charpoly_of_isUniformCycleLength (by decide) hS
  have h2 : S.charpoly = ∑ k ∈ Finset.range 4,
      Polynomial.C ((S.adjMatrix ℝ).skewCharpolyCoeff k) * Polynomial.X ^ (3 - k) := by
    rw [charpoly_def, Matrix.charpoly_eq_sum_skewCharpolyCoeff, Fintype.card_fin]
  rw [show Finset.Icc 1 (Fintype.card (Fin 3) / 2) = {1} by decide,
    Finset.sum_singleton, Fintype.card_fin] at h1
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) (h1.symm.trans h2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hc
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul] at hc
  norm_num at hc
  have hcast : (S.adjMatrix ℝ).skewCharpolyCoeff 2 =
      ((S.adjMatrix ℤ).skewCharpolyCoeff 2 : ℝ) := by
    rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by simp [Fintype.card_fin]),
      Matrix.skewCharpolyCoeff_eq_sum_minors _ (by simp [Fintype.card_fin])]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_sum]
    refine congrArg (fun x : ℝ ↦ (-1 : ℝ) ^ 2 * x) (Finset.sum_congr rfl fun s _ ↦ ?_)
    have hsub : (S.adjMatrix ℝ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1) =
        ((Int.castRingHom ℝ).mapMatrix
          ((S.adjMatrix ℤ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1))) := by
      ext i j; simp [(S.adjMatrix_map (Int.castRingHom ℝ)).symm]
    rw [hsub, ← RingHom.map_det]; simp
  rw [hcast, hs2, Int.cast_neg] at hc
  exact Int.cast_inj.mp (by linarith : (S.cStar 2 : ℝ) = (b : ℝ))

theorem cStarWitnessK2_cStar_two : cStarWitnessK2.cStar 2 = 1 :=
  fin3_uniform2_cStar_two cStarWitnessK2 cStarWitnessK2_isUniformCycleLength 1
    (by rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]; decide)

theorem cStarWitnessP3_cStar_two : cStarWitnessP3.cStar 2 = 2 :=
  fin3_uniform2_cStar_two cStarWitnessP3 cStarWitnessP3_isUniformCycleLength 2
    (by rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]; decide)

theorem cStarWitnessK2_isNonnegCStar : cStarWitnessK2.IsNonnegCStar (4 * 0 + 2) :=
  ⟨cStarWitnessK2_isUniformCycleLength, fun k hk ↦ by
    rcases Finset.mem_singleton.mp (by simpa [Fintype.card_fin] using hk) with rfl
    simp [cStarWitnessK2_cStar_two]⟩

theorem cStarWitnessP3_isNonnegCStar : cStarWitnessP3.IsNonnegCStar (4 * 0 + 2) :=
  ⟨cStarWitnessP3_isUniformCycleLength, fun k hk ↦ by
    rcases Finset.mem_singleton.mp (by simpa [Fintype.card_fin] using hk) with rfl
    simp [cStarWitnessP3_cStar_two]⟩

theorem cStarWitness_cStarLT : cStarWitnessK2.CStarLT cStarWitnessP3 (4 * 0 + 2) :=
  ⟨⟨rfl, fun k hk ↦ by
    rcases Finset.mem_singleton.mp (by simpa [Fintype.card_fin] using hk) with rfl
    simp [cStarWitnessK2_cStar_two, cStarWitnessP3_cStar_two]⟩,
    1, by simp [Fintype.card_fin], by simp [cStarWitnessK2_cStar_two, cStarWitnessP3_cStar_two]⟩

/-- Concrete instantiation of **Theorem 3.6** and **Theorem 3.8** on the non-degenerate pair
`cStarWitnessK2 ≺ cStarWitnessP3` in `S^*_{3, 2}`. -/
theorem cStarWitness_energy_lt :
    cStarWitnessK2.energy < cStarWitnessP3.energy :=
  energy_lt_of_cStarLT cStarWitnessK2_isNonnegCStar cStarWitnessP3_isNonnegCStar
    cStarWitness_cStarLT

theorem cStarWitnessP3_charpoly_uniform :
    cStarWitnessP3.charpoly =
      Polynomial.X ^ 3 +
        ∑ k ∈ Finset.Icc 1 (3 / 2),
          Polynomial.C ((-1 : ℝ) ^ k * (cStarWitnessP3.cStar (k * 2) : ℝ)) *
            Polynomial.X ^ (3 - k * 2) :=
  cStarWitnessP3.charpoly_of_isUniformCycleLength (by decide)
    cStarWitnessP3_isUniformCycleLength

theorem cStarWitnessP3_coulson_log_cStar_formula :
    cStarWitnessP3.energy =
      (Real.pi)⁻¹ * ∫ x : ℝ,
        (x ^ 2)⁻¹ * Real.log (1 + ∑ k ∈ Finset.Icc 1 (3 / (4 * 0 + 2)),
          (cStarWitnessP3.cStar (k * (4 * 0 + 2)) : ℝ) * x ^ (k * (4 * 0 + 2))) :=
  coulson_log_cStar_formula cStarWitnessP3 cStarWitnessP3_isNonnegCStar

end SignedDigraph

end QuasiOrderMonotonicity

end Papers.arxiv_1309_6266
