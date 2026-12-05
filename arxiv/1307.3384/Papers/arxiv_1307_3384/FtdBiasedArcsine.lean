module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, "From Discrete Time Quantum
   Walk to Continuous Time Quantum Walk in Limit Distribution", arXiv:1307.3384 (v1),
   https://arxiv.org/abs/1307.3384v1, DOI: https://doi.org/10.1166/jctn.2013.3097. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1307_3384.ContinuousWalk
public import Papers.arxiv_1307_3384.WalkDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Biased Arcsine Limit Distribution `A^{φ₀}(y)` for FTD-DTQWs

Formalization of the biased arcsine limit law `A^{φ₀}(y)` (Theorem 5.4, Equations (63)–(64),
`shikano3.tex:743-747`) of Yutaka Shikano (`arXiv:1307.3384v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1307_3384.ftdArcsineBias`, `Papers.arxiv_1307_3384.ftdCoinArcsineBias`,
  `Papers.arxiv_1307_3384.abs_ftdArcsineBias_le_one`,
  `Papers.arxiv_1307_3384.abs_ftdCoinArcsineBias_le_one`: bias coefficient
  `β = 2 Re(q_L conj(q_R))` and sharp bound `|β| ≤ 1`.
* `Papers.arxiv_1307_3384.biasedArcsineDensityReal`,
  `Papers.arxiv_1307_3384.biasedArcsineMeasure`,
  `Papers.arxiv_1307_3384.isProbabilityMeasure_biasedArcsineMeasure`,
  `Papers.arxiv_1307_3384.biasedArcsineMeasure_eq_withDensity`: biased arcsine probability
  measure `A^{φ₀}(y)` and its Lebesgue density (Equation (64)).
* `Papers.arxiv_1307_3384.charFun_biasedArcsineMeasure_one`,
  `Papers.arxiv_1307_3384.charFun_biasedArcsineMeasure`: exact circle-integral characteristic
  function formula and scaling identity.

## Source correspondence

* `shikano3.tex`, Section 5.3 (`shikano3.tex:743-747`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_1307_3384

/-! ### Biased Arcsine Law `A^{φ₀}(y)` (`shikano3.tex:743-747`) -/

/-- Bias coefficient `β = (star q_R * q_L + q_R * star q_L).re` in `A^{φ₀}(y)`. -/
def ftdArcsineBias (qL qR : ℂ) : ℝ :=
  (star qR * qL + qR * star qL).re

theorem ftdArcsineBias_def :
    ftdArcsineBias = fun qL qR => (star qR * qL + qR * star qL).re := by rfl

@[simp] theorem ftdArcsineBias_apply (qL qR : ℂ) :
    ftdArcsineBias qL qR = (star qR * qL + qR * star qL).re := by rfl

/-- Sharp bias bound `|β| ≤ 1` whenever `|q_L|² + |q_R|² = 1`. -/
theorem abs_ftdArcsineBias_le_one {qL qR : ℂ} (hq : ‖qL‖ ^ 2 + ‖qR‖ ^ 2 = 1) :
    |ftdArcsineBias qL qR| ≤ 1 := by
  have hre : ftdArcsineBias qL qR = 2 * (qL * star qR).re := by
    have hst : qR * star qL = star (star qR * qL) := by simp only [star_mul, star_star]; ring
    rw [ftdArcsineBias_apply, hst, Complex.add_re, RCLike.star_def, Complex.conj_re, mul_comm qL,
      two_mul]
  have hnorm_sq (s : ℝ) (hs : s = 1 ∨ s = -1) :
      0 ≤ ‖qL‖ ^ 2 + ‖qR‖ ^ 2 + s * (2 * (qL * star qR).re) := by
    have h := sq_nonneg ‖qL + (s : ℂ) * qR‖
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, map_mul, Complex.conj_ofReal,
      ← RCLike.star_def, show qL * ((s : ℂ) * star qR) = ((s : ℝ) : ℂ) * (qL * star qR) by ring,
      Complex.re_ofReal_mul] at h
    rcases hs with rfl | rfl <;> nlinarith
  have hp := hnorm_sq 1 (Or.inl rfl)
  have hm := hnorm_sq (-1) (Or.inr rfl)
  rw [hq] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Biased arcsine asymmetry coefficient `ftdCoinArcsineBias φ₀ = 2 Re(φ₀ 0 * star (φ₀ 1))`. -/
def ftdCoinArcsineBias (φ₀ : CoinState) : ℝ :=
  ftdArcsineBias (φ₀ 0) (φ₀ 1)

theorem ftdCoinArcsineBias_def :
    ftdCoinArcsineBias = fun φ₀ : CoinState => ftdArcsineBias (φ₀ 0) (φ₀ 1) := by rfl

@[simp] theorem ftdCoinArcsineBias_apply (φ₀ : CoinState) :
    ftdCoinArcsineBias φ₀ = ftdArcsineBias (φ₀ 0) (φ₀ 1) := by rfl

/-- Sharp bias bound `|ftdCoinArcsineBias φ₀| ≤ 1` for every unit coin state `φ₀`. -/
theorem abs_ftdCoinArcsineBias_le_one {φ₀ : CoinState} (hφ : ‖φ₀‖ = 1) :
    |ftdCoinArcsineBias φ₀| ≤ 1 := by
  have hq : ‖φ₀ 0‖ ^ 2 + ‖φ₀ 1‖ ^ 2 = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  exact abs_ftdArcsineBias_le_one hq

/-- Real Lebesgue density `f(x; y)` of the biased arcsine law `A^{φ₀}(y)`
(`shikano3.tex:745-746`). -/
def biasedArcsineDensityReal (y β x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (-|y|) |y|)
    (fun z => (Real.pi * Real.sqrt (y ^ 2 - z ^ 2))⁻¹ * (1 - β * (z / y))) x

theorem biasedArcsineDensityReal_def :
    biasedArcsineDensityReal = fun y β x : ℝ =>
      Set.indicator (Set.Ioo (-|y|) |y|)
        (fun z => (Real.pi * Real.sqrt (y ^ 2 - z ^ 2))⁻¹ * (1 - β * (z / y))) x := by rfl

@[simp] theorem biasedArcsineDensityReal_apply (y β x : ℝ) :
    biasedArcsineDensityReal y β x =
      Set.indicator (Set.Ioo (-|y|) |y|)
        (fun z => (Real.pi * Real.sqrt (y ^ 2 - z ^ 2))⁻¹ * (1 - β * (z / y))) x := by rfl

theorem biasedArcsineDensityReal_of_mem {y β x : ℝ} (hx : x ∈ Set.Ioo (-|y|) |y|) :
    biasedArcsineDensityReal y β x =
      (Real.pi * Real.sqrt (y ^ 2 - x ^ 2))⁻¹ * (1 - β * (x / y)) := by
  simp [hx]

theorem biasedArcsineDensityReal_of_notMem {y β x : ℝ} (hx : x ∉ Set.Ioo (-|y|) |y|) :
    biasedArcsineDensityReal y β x = 0 := by
  simp [hx]

theorem biasedArcsineDensityReal_nonneg {y β : ℝ} (hβ : |β| ≤ 1) (x : ℝ) :
    0 ≤ biasedArcsineDensityReal y β x := by
  by_cases hx : x ∈ Set.Ioo (-|y|) |y|
  · rw [biasedArcsineDensityReal_of_mem hx]
    have hy0 : y ≠ 0 := by rintro rfl; simp at hx
    have hxy : |x / y| < 1 := by
      rw [abs_div, div_lt_one (abs_pos.mpr hy0)]; exact abs_lt.mpr hx
    have hbx : β * (x / y) ≤ 1 := (le_abs_self _).trans <| by
      rw [abs_mul]; exact (mul_le_mul hβ hxy.le (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    exact mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)))
      (sub_nonneg.mpr hbx)
  · simp [hx]

theorem biasedArcsineDensityReal_zero_bias {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    biasedArcsineDensityReal y 0 x = symmetricArcsineDensityReal (y : ℂ) x := by
  have hnorm : ‖(y : ℂ)‖ = y := by simp [hy]
  rw [biasedArcsineDensityReal_apply, symmetricArcsineDensityReal_apply, hnorm, abs_of_nonneg hy]
  by_cases hx : x ∈ Set.Ioo (-y) y
  · simp [hx]
  · simp [hx]

theorem measurable_biasedArcsineDensityReal (y β : ℝ) :
    Measurable (biasedArcsineDensityReal y β) := by
  rw [show biasedArcsineDensityReal y β = Set.indicator (Set.Ioo (-|y|) |y|)
      (fun z => (Real.pi * Real.sqrt (y ^ 2 - z ^ 2))⁻¹ * (1 - β * (z / y))) from
    funext (biasedArcsineDensityReal_apply y β)]
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

/-- The biased arcsine probability distribution `A^{φ₀}(y)` on `ℝ` (`shikano3.tex:743-747`),
defined as the scaled density-weighted pushforward of `symmetricArcsineMeasure 1`. -/
def biasedArcsineMeasure (y β : ℝ) : Measure ℝ :=
  ((symmetricArcsineMeasure 1).withDensity (fun x : ℝ => ENNReal.ofReal (1 - β * x))).map
    (fun x : ℝ => y * x)

theorem biasedArcsineMeasure_def (y β : ℝ) :
    biasedArcsineMeasure y β =
      ((symmetricArcsineMeasure 1).withDensity (fun x : ℝ => ENNReal.ofReal (1 - β * x))).map
        (fun x : ℝ => y * x) := by rfl

theorem biasedArcsineMeasure_zero_bias {y : ℝ} (hy : 0 ≤ y) :
    biasedArcsineMeasure y 0 = symmetricArcsineMeasure (y : ℂ) := by
  have hdens : (symmetricArcsineMeasure 1).withDensity (fun _ : ℝ => ENNReal.ofReal (1 - 0)) =
      symmetricArcsineMeasure 1 := by simp
  rw [biasedArcsineMeasure_def]
  simp only [zero_mul]
  rw [hdens, symmetricArcsineMeasure_def, symmetricArcsineMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext u; simp [abs_of_nonneg hy]

private lemma biasedArcsineMeasure_unit_eq_withDensity {β : ℝ} (hβ : |β| ≤ 1) :
    (symmetricArcsineMeasure 1).withDensity (fun x : ℝ => ENNReal.ofReal (1 - β * x)) =
      volume.withDensity (fun x : ℝ => ENNReal.ofReal (biasedArcsineDensityReal 1 β x)) := by
  have hs1 : symmetricArcsineMeasure (1 : ℂ) =
      volume.withDensity (fun x : ℝ => ENNReal.ofReal (symmetricArcsineDensityReal 1 x)) :=
    symmetricArcsineMeasure_eq_withDensity one_ne_zero
  have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal (symmetricArcsineDensityReal 1 x)) := by
    simp_rw [symmetricArcsineDensityReal_apply]
    exact ENNReal.measurable_ofReal.comp
      (Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const)
  have hm2 : Measurable (fun x : ℝ => ENNReal.ofReal (1 - β * x)) := by fun_prop
  ext s hs
  rw [withDensity_apply _ hs, hs1, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hm1 hm2 hs]
  refine setLIntegral_congr_fun hs fun x _ => ?_
  dsimp only [Pi.mul_apply]
  by_cases hx : x ∈ Set.Ioo (-1 : ℝ) 1
  · have hnn : 0 ≤ 1 - β * x := by
      have hab : |β * x| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul hβ (abs_lt.mpr hx).le (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      linarith [le_abs_self (β * x)]
    rw [← ENNReal.ofReal_mul (symmetricArcsineDensityReal_nonneg 1 x),
      biasedArcsineDensityReal_of_mem (by simpa), symmetricArcsineDensityReal_apply]
    simp [hx]
  · have h1 : symmetricArcsineDensityReal 1 x = 0 := by
      rw [symmetricArcsineDensityReal_apply]
      exact ite_eq_right_iff.mpr fun h => absurd (by simpa only [norm_one] using h) hx
    rw [h1, ENNReal.ofReal_zero, zero_mul,
      biasedArcsineDensityReal_of_notMem (by simpa only [abs_one] using hx), ENNReal.ofReal_zero]

private lemma sin_arcsine_density_smul_eq (β : ℝ) (F : ℝ → ℂ) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Real.cos φ • ((biasedArcsineDensityReal 1 β (Real.sin φ) : ℂ) * F (Real.sin φ)) =
      (Real.pi : ℂ)⁻¹ * ((1 - (β : ℂ) * Real.sin φ) * F (Real.sin φ)) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (by rwa [neg_div] at hφ)
  have hsin : Real.sin φ ∈ Set.Ioo (-|(1 : ℝ)|) |(1 : ℝ)| := by
    have hlt : Real.sin φ ^ 2 < 1 := by nlinarith [Real.cos_sq_add_sin_sq φ, sq_pos_of_pos hcos]
    rw [abs_one, Set.mem_Ioo]; constructor <;> nlinarith
  have hsq : Real.sqrt (1 ^ 2 - Real.sin φ ^ 2) = Real.cos φ := by
    rw [one_pow, show 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 by
      linarith [Real.cos_sq_add_sin_sq φ], Real.sqrt_sq hcos.le]
  rw [biasedArcsineDensityReal_of_mem hsin, hsq, div_one, Complex.real_smul]
  have hpi : ((Real.cos φ * (Real.pi * Real.cos φ)⁻¹ : ℝ) : ℂ) = (Real.pi : ℂ)⁻¹ := by
    exact_mod_cast (by field_simp [hcos.ne', Real.pi_ne_zero])
  calc (Real.cos φ : ℂ) * (↑((Real.pi * Real.cos φ)⁻¹ * (1 - β * Real.sin φ)) * F (Real.sin φ))
      = ((Real.cos φ * (Real.pi * Real.cos φ)⁻¹ : ℝ) : ℂ) *
          ((1 - (β : ℂ) * Real.sin φ) * F (Real.sin φ)) := by push_cast; ring
    _ = (Real.pi : ℂ)⁻¹ * ((1 - (β : ℂ) * Real.sin φ) * F (Real.sin φ)) := by rw [hpi]

private lemma setIntegral_Ioo_biasedArcsineDensityReal_one_mul (β : ℝ) (F : ℝ → ℂ) :
    ∫ x in Set.Ioo (-1 : ℝ) 1, (biasedArcsineDensityReal 1 β x : ℂ) * F x =
      (Real.pi : ℂ)⁻¹ *
        ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (1 - (β : ℂ) * Real.sin φ) * F (Real.sin φ) := by
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := -Real.pi / 2) (b := Real.pi / 2)
    (g := fun x => (biasedArcsineDensityReal 1 β x : ℂ) * F x)
    (Real.continuous_sin.continuousOn) (fun φ _ => Real.hasDerivAt_sin φ)
    (fun φ hφ => (Real.cos_pos_of_mem_Ioo (by
      rwa [min_eq_left (by linarith [Real.pi_pos]),
        max_eq_right (by linarith [Real.pi_pos]), neg_div] at hφ)).le)
  rw [show Real.sin (-Real.pi / 2) = -1 by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two], Real.sin_pi_div_two] at hsub
  have hle_pi : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hle_pi, intervalIntegral.integral_of_le hle_pi,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun φ hφ => sin_arcsine_density_smul_eq β F hφ

private lemma integrable_biasedArcsineDensityReal_one_mul (β : ℝ) {F : ℝ → ℂ}
    (hF : ContinuousOn F (Set.Icc (-1) 1)) :
    Integrable (fun x => (biasedArcsineDensityReal 1 β x : ℂ) * F x) := by
  have hle_pi : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hiff := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg
    (g := fun x => (biasedArcsineDensityReal 1 β x : ℂ) * F x)
    (Real.continuous_sin.continuousOn) (fun φ _ => Real.hasDerivAt_sin φ)
    (fun φ hφ => (Real.cos_pos_of_mem_Ioo (by rwa [neg_div] at hφ)).le) hle_pi
  rw [show Real.sin (-Real.pi / 2) = -1 by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_two], Real.sin_pi_div_two] at hiff
  have hrhs_cont : ContinuousOn
      (fun φ => (Real.pi : ℂ)⁻¹ * ((1 - (β : ℂ) * Real.sin φ) * F (Real.sin φ)))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
    have hcomp : ContinuousOn (fun φ => F (Real.sin φ))
        (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
      hF.comp Real.continuous_sin.continuousOn fun φ _ =>
        ⟨Real.neg_one_le_sin φ, Real.sin_le_one φ⟩
    exact continuousOn_const.mul ((continuousOn_const.sub
      (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp
        Real.continuous_sin.continuousOn (Set.mapsTo_univ _ _)))).mul hcomp)
  have hrhs : IntegrableOn
      (fun φ => Real.cos φ • ((biasedArcsineDensityReal 1 β (Real.sin φ) : ℂ) * F (Real.sin φ)))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    (hrhs_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self |>.congr_fun
      (fun φ hφ => (sin_arcsine_density_smul_eq β F hφ).symm) measurableSet_Ioo).congr_set_ae
      Ioo_ae_eq_Icc.symm
  have hIoo : IntegrableOn (fun x => (biasedArcsineDensityReal 1 β x : ℂ) * F x)
      (Set.Ioo (-1) 1) := (hiff.mp hrhs).mono_set Set.Ioo_subset_Icc_self
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp hIoo
  by_contra hnot
  exact hx (by
    dsimp only; rw [biasedArcsineDensityReal_of_notMem (by simpa using hnot),
      Complex.ofReal_zero, zero_mul])

private lemma integral_biasedArcsineDensityReal_one_eq_one (β : ℝ) :
    ∫ x, biasedArcsineDensityReal 1 β x = 1 := by
  have hsub := setIntegral_Ioo_biasedArcsineDensityReal_one_mul β (fun _ => (1 : ℂ))
  have hodd : ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (Real.sin φ : ℂ) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi / 2) (b := Real.pi / 2)
      (f := fun φ : ℝ => (Real.sin φ : ℂ))
    rw [show -(Real.pi / 2 : ℝ) = -Real.pi / 2 by ring,
      show -(-Real.pi / 2 : ℝ) = Real.pi / 2 by ring] at hneg
    have hsum : (∫ φ in (-Real.pi / 2)..(Real.pi / 2), (Real.sin φ : ℂ)) =
        -∫ φ in (-Real.pi / 2)..(Real.pi / 2), (Real.sin φ : ℂ) := by
      nth_rw 1 [← hneg]
      simp_rw [Real.sin_neg, Complex.ofReal_neg, intervalIntegral.integral_neg]
    exact (mul_eq_zero.mp (by linear_combination hsum :
      (2 : ℂ) * ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (Real.sin φ : ℂ) = 0)).resolve_left
      (by norm_num)
  have hint_sin : IntervalIntegrable (fun φ => (β : ℂ) * Real.sin φ)
      volume (-Real.pi / 2) (Real.pi / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hrhs : ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (1 - (β : ℂ) * Real.sin φ) * 1 =
      (Real.pi : ℂ) := by
    simp only [mul_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_sin,
      intervalIntegral.integral_const_mul, hodd, mul_zero, sub_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  rw [hrhs, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)] at hsub
  have hlhs : ∫ x in Set.Ioo (-1 : ℝ) 1, (biasedArcsineDensityReal 1 β x : ℂ) * 1 =
      ((∫ x, biasedArcsineDensityReal 1 β x : ℝ) : ℂ) := by
    simp only [mul_one]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => biasedArcsineDensityReal_of_notMem (by simpa only [abs_one] using hx))]
    exact integral_ofReal
  rw [hlhs] at hsub; exact_mod_cast hsub

/-- `biasedArcsineMeasure y β` is a Borel probability measure on `ℝ` whenever `|β| ≤ 1`. -/
theorem isProbabilityMeasure_biasedArcsineMeasure (y : ℝ) {β : ℝ} (hβ : |β| ≤ 1) :
    IsProbabilityMeasure (biasedArcsineMeasure y β) := by
  have h1 : IsProbabilityMeasure
      ((symmetricArcsineMeasure 1).withDensity (fun x : ℝ => ENNReal.ofReal (1 - β * x))) := by
    refine ⟨?_⟩
    rw [biasedArcsineMeasure_unit_eq_withDensity hβ, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]
    have hint : Integrable (biasedArcsineDensityReal 1 β) := by
      simpa only [mul_one, RCLike.re_to_complex, Complex.ofReal_re] using
        (integrable_biasedArcsineDensityReal_one_mul β
          (F := fun _ => (1 : ℂ)) continuousOn_const).re
    have hnn : 0 ≤ᵐ[volume] biasedArcsineDensityReal 1 β :=
      Eventually.of_forall (biasedArcsineDensityReal_nonneg hβ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_biasedArcsineDensityReal_one_eq_one β, ENNReal.ofReal_one]
  rw [biasedArcsineMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr h1

/-- Radon–Nikodym density of `biasedArcsineMeasure y β` (Theorem 5.4, Equation (64),
`shikano3.tex:745-746`) for `y ≠ 0` and `|β| ≤ 1`. -/
theorem biasedArcsineMeasure_eq_withDensity {y β : ℝ} (hy : y ≠ 0) (hβ : |β| ≤ 1) :
    biasedArcsineMeasure y β =
      volume.withDensity (fun x => ENNReal.ofReal (biasedArcsineDensityReal y β x)) := by
  let f : ℝ → ℝ := fun u => y * u
  let g : ℝ → ℝ := fun x => x / y
  have hfg : ∀ u : ℝ, g (f u) = u := fun u => by dsimp [f, g]; field_simp [hy]
  have hmap_vol : Measure.map f volume = ENNReal.ofReal |y|⁻¹ • volume := by
    simpa [f] using Real.map_volume_mul_left hy
  have hdens : ∀ x : ℝ, ENNReal.ofReal |y|⁻¹ * ENNReal.ofReal (biasedArcsineDensityReal 1 β (g x)) =
      ENNReal.ofReal (biasedArcsineDensityReal y β x) := fun x => by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg y))]
    congr 1; by_cases hx : x ∈ Set.Ioo (-|y|) |y|
    · have hgx : g x ∈ Set.Ioo (-|(1 : ℝ)|) |(1 : ℝ)| := by
        rw [abs_one, Set.mem_Ioo, ← abs_lt]; dsimp [g]; rw [abs_div]
        exact (div_lt_one (abs_pos.mpr hy)).mpr (abs_lt.mpr hx)
      have hsq : 0 < y ^ 2 - x ^ 2 := by
        have hlt : x ^ 2 < y ^ 2 := by simpa [sq_abs] using sq_lt_sq.mpr (abs_lt.mpr hx)
        linarith
      rw [biasedArcsineDensityReal_of_mem hgx, biasedArcsineDensityReal_of_mem hx,
        show Real.sqrt (1 ^ 2 - (g x) ^ 2) = Real.sqrt (y ^ 2 - x ^ 2) / |y| by
          rw [show 1 ^ 2 - (g x) ^ 2 = (y ^ 2 - x ^ 2) / y ^ 2 by dsimp [g]; field_simp [hy],
            Real.sqrt_div hsq.le, Real.sqrt_sq_eq_abs]]
      dsimp [g]; field_simp [hy, Real.pi_ne_zero, (Real.sqrt_pos.mpr hsq).ne', abs_ne_zero.mpr hy]
    · have hgx : g x ∉ Set.Ioo (-|(1 : ℝ)|) |(1 : ℝ)| := fun hmem => hx (by
        rw [abs_one, Set.mem_Ioo, ← abs_lt] at hmem; dsimp [g] at hmem; rw [abs_div] at hmem
        exact abs_lt.mp ((div_lt_one (abs_pos.mpr hy)).mp hmem))
      rw [biasedArcsineDensityReal_of_notMem hgx, biasedArcsineDensityReal_of_notMem hx, mul_zero]
  ext s hs
  let φ : ℝ → ℝ≥0∞ := s.indicator fun x => ENNReal.ofReal (biasedArcsineDensityReal 1 β (g x))
  have hφ : Measurable φ := (ENNReal.measurable_ofReal.comp
    ((measurable_biasedArcsineDensityReal 1 β).comp (by fun_prop : Measurable g))).indicator hs
  rw [biasedArcsineMeasure_def, biasedArcsineMeasure_unit_eq_withDensity hβ,
    Measure.map_apply (by fun_prop) hs, withDensity_apply _ (hs.preimage (by fun_prop)),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage (by fun_prop)),
    ← lintegral_indicator hs,
    show (∫⁻ u, (f ⁻¹' s).indicator (fun z => ENNReal.ofReal (biasedArcsineDensityReal 1 β z)) u) =
        ∫⁻ u, φ (f u) from lintegral_congr fun u => by
      dsimp [φ]; by_cases hu : f u ∈ s <;> simp [hu, hfg u],
    ← lintegral_map hφ (by fun_prop), hmap_vol, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ hφ]
  refine lintegral_congr fun x => ?_; dsimp only [φ]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, Set.indicator_of_mem hxs, hdens]
  · simp [hxs]

/-- Exact circle-integral formula for the characteristic function of `biasedArcsineMeasure 1 β`. -/
theorem charFun_biasedArcsineMeasure_one {β : ℝ} (hβ : |β| ≤ 1) (τ : ℝ) :
    charFun (biasedArcsineMeasure 1 β) τ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ k in (-Real.pi)..Real.pi,
        (Complex.exp (-Complex.I * (τ : ℂ) * Real.cos k) * ((1 + (β : ℂ) * Real.cos k) / 2) +
          Complex.exp (Complex.I * (τ : ℂ) * Real.cos k) * ((1 - (β : ℂ) * Real.cos k) / 2)) := by
  let F : ℝ → ℂ := fun x => Complex.exp (Complex.I * (τ : ℂ) * x)
  have hμ1 : biasedArcsineMeasure 1 β =
      volume.withDensity (fun x => ENNReal.ofReal (biasedArcsineDensityReal 1 β x)) := by
    rw [biasedArcsineMeasure_def, biasedArcsineMeasure_unit_eq_withDensity hβ]
    simp only [one_mul]; rw [show (fun x : ℝ => x) = id from rfl, Measure.map_id]
  have hm : Measurable (fun x => ENNReal.ofReal (biasedArcsineDensityReal 1 β x)) :=
    ENNReal.measurable_ofReal.comp (measurable_biasedArcsineDensityReal 1 β)
  have hchar : charFun (biasedArcsineMeasure 1 β) τ =
      (Real.pi : ℂ)⁻¹ *
        ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (1 - (β : ℂ) * Real.sin φ) * F (Real.sin φ) := by
    rw [charFun_apply_real, hμ1,
      integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (biasedArcsineDensityReal_nonneg hβ _), Complex.real_smul,
      show ∀ x : ℝ, Complex.exp ((τ : ℂ) * (x : ℂ) * Complex.I) = F x from fun x => by
        dsimp [F]; congr 1; ring]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [biasedArcsineDensityReal_of_notMem (by simpa only [abs_one] using hx),
        Complex.ofReal_zero, zero_mul])]
    exact setIntegral_Ioo_biasedArcsineDensityReal_one_mul β F
  let h : ℝ → ℂ := fun k =>
    Complex.exp (-Complex.I * (τ : ℂ) * Real.cos k) * (1 + (β : ℂ) * Real.cos k)
  let h₂ : ℝ → ℂ := fun k =>
    Complex.exp (Complex.I * (τ : ℂ) * Real.cos k) * ((1 - (β : ℂ) * Real.cos k) / 2)
  have h_cont : Continuous h := by fun_prop
  have h₂_per : Function.Periodic h₂ (2 * Real.pi) := fun k => by
    dsimp only [h₂]; rw [Real.cos_add_two_pi]
  have h₂_shift : ∫ k in (-Real.pi)..Real.pi, h₂ k = ∫ k in (-Real.pi)..Real.pi, h k / 2 := by
    have hshift := intervalIntegral.integral_comp_add_right h₂ Real.pi
      (a := -Real.pi) (b := Real.pi)
    have hper_eq := h₂_per.intervalIntegral_add_eq (-Real.pi + Real.pi) (-Real.pi)
    rw [show -Real.pi + Real.pi + 2 * Real.pi = Real.pi + Real.pi by ring,
      show -Real.pi + 2 * Real.pi = Real.pi by ring] at hper_eq
    rw [← hper_eq, ← hshift]
    refine intervalIntegral.integral_congr fun k _ => ?_
    dsimp only [h₂, h]; rw [Real.cos_add_pi]; push_cast; ring
  have hsplit_pi : ∫ k in (-Real.pi)..Real.pi, h k = 2 * ∫ k in (0 : ℝ)..Real.pi, h k := by
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) (f := h)
    rw [neg_zero] at hneg
    have hi1 : IntervalIntegrable h volume (-Real.pi) 0 := h_cont.intervalIntegrable _ _
    have hi2 : IntervalIntegrable h volume 0 Real.pi := h_cont.intervalIntegrable _ _
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    rw [← hadd, show ∫ k in (-Real.pi)..0, h k = ∫ k in (0 : ℝ)..Real.pi, h k by
      rw [← hneg]; exact intervalIntegral.integral_congr fun k _ => by
        dsimp only [h]; rw [Real.cos_neg], two_mul]
  have hshift_half : ∫ k in (0 : ℝ)..Real.pi, h k =
      ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (1 - (β : ℂ) * Real.sin φ) * F (Real.sin φ) := by
    have hs := intervalIntegral.integral_comp_add_right h (Real.pi / 2)
      (a := -Real.pi / 2) (b := Real.pi / 2)
    rw [show -Real.pi / 2 + Real.pi / 2 = 0 by ring,
      show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hs
    rw [← hs]; refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [h, F]; rw [Real.cos_add_pi_div_two]; push_cast; ring
  have h1_int : IntervalIntegrable (fun k => h k / 2) volume (-Real.pi) Real.pi :=
    (h_cont.div_const 2).intervalIntegrable _ _
  have h2_int : IntervalIntegrable h₂ volume (-Real.pi) Real.pi :=
    (by fun_prop : Continuous h₂).intervalIntegrable _ _
  rw [hchar, show (∫ k in (-Real.pi)..Real.pi,
      (Complex.exp (-Complex.I * (τ : ℂ) * Real.cos k) * ((1 + (β : ℂ) * Real.cos k) / 2) +
        Complex.exp (Complex.I * (τ : ℂ) * Real.cos k) * ((1 - (β : ℂ) * Real.cos k) / 2))) =
      (∫ k in (-Real.pi)..Real.pi, h k / 2) + ∫ k in (-Real.pi)..Real.pi, h₂ k by
    rw [← intervalIntegral.integral_add h1_int h2_int]
    exact intervalIntegral.integral_congr fun k _ => by dsimp only [h, h₂]; ring,
    h₂_shift, ← two_mul, intervalIntegral.integral_div, hsplit_pi, hshift_half]
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [h2_ne, hpi_ne]

/-- Scaling identity
`charFun (biasedArcsineMeasure y β) τ = charFun (biasedArcsineMeasure 1 β) (y * τ)`. -/
theorem charFun_biasedArcsineMeasure (y β τ : ℝ) :
    charFun (biasedArcsineMeasure y β) τ = charFun (biasedArcsineMeasure 1 β) (y * τ) := by
  rw [biasedArcsineMeasure_def y β, charFun_map_mul, biasedArcsineMeasure_def 1 β]
  simp only [one_mul, mul_comm y τ]
  rw [show (fun x : ℝ => x) = id from rfl, Measure.map_id]

end Papers.arxiv_1307_3384
