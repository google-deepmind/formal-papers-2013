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

public import Papers.arxiv_1307_3384.WalkDefs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Konno Limit Distribution and Density

Formalization of the Konno limit distribution `K(r)` (`shikano3.tex:306-315`) as a genuine Borel
probability measure on `ℝ`, together with its bias bound, nonnegativity, exact trigonometric
change of variables, normalization to `1`, and circle-integral characteristic-function formula.

## Main declarations

* `Papers.arxiv_1307_3384.konnoBias`, `Papers.arxiv_1307_3384.konnoCoinBias`: the Konno
  asymmetry bias parameter `β` for a general unitary coin and initial coin state.
* `Papers.arxiv_1307_3384.konnoBias_one_sub_mul_pos`,
  `Papers.arxiv_1307_3384.abs_konnoBias_le_inv`,
  `Papers.arxiv_1307_3384.abs_konnoCoinBias_le_inv`: positivity of `1 - β * x` on `(-|a|, |a|)`
  and the sharp bound `|β| ≤ |a|⁻¹`.
* `Papers.arxiv_1307_3384.konnoDensityReal`, `Papers.arxiv_1307_3384.konnoDensity`,
  `Papers.arxiv_1307_3384.konnoMeasure`: the Konno probability density function and induced
  Borel measure on `ℝ`.
* `Papers.arxiv_1307_3384.konnoMap`, `Papers.arxiv_1307_3384.hasDerivAt_konnoMap`,
  `Papers.arxiv_1307_3384.konnoDensity_jacobian_eq`: the trigonometric substitution
  `φ ↦ r * sin φ / √(1 - r² * cos² φ)` and its exact Jacobian cancellation.
* `Papers.arxiv_1307_3384.setIntegral_Ioo_konnoDensityReal_mul`,
  `Papers.arxiv_1307_3384.integrable_konnoDensityReal`,
  `Papers.arxiv_1307_3384.integral_konnoDensityReal_eq_one`,
  `Papers.arxiv_1307_3384.isProbabilityMeasure_konnoMeasure`,
  `Papers.arxiv_1307_3384.konnoMeasure_real_eq`: integrability, normalization, and probability
  measure properties of `konnoMeasure r β`.
* `Papers.arxiv_1307_3384.charFun_konnoMeasure_eq_circle_integral`: circle-integral formula
  for `charFun (konnoMeasure r β) τ` bridging to the weak-limit proof.

## Source correspondence

* `shikano3.tex` (Section 3, Theorem 3.1): Konno limit density
  `f(x; r)` (Equations (8)–(9), `shikano3.tex:306-315`) and characteristic-function representation.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_1307_3384

/-! ### Konno Bias Parameter and Sharp Bound -/

/-- The Konno asymmetry bias parameter
`|qL|² - |qR|² + (a qL conj(b qR) + conj(a qL) b qR) / |a|²`. -/
def konnoBias (a b qL qR : ℂ) : ℝ :=
  ‖qL‖ ^ 2 - ‖qR‖ ^ 2 +
    (a * qL * star (b * qR) + star (a * qL) * (b * qR)).re / ‖a‖ ^ 2

theorem konnoBias_def :
    konnoBias = fun a b qL qR : ℂ =>
      ‖qL‖ ^ 2 - ‖qR‖ ^ 2 +
        (a * qL * star (b * qR) + star (a * qL) * (b * qR)).re / ‖a‖ ^ 2 := by
  rfl

@[simp] theorem konnoBias_apply (a b qL qR : ℂ) :
    konnoBias a b qL qR =
      ‖qL‖ ^ 2 - ‖qR‖ ^ 2 +
        (a * qL * star (b * qR) + star (a * qL) * (b * qR)).re / ‖a‖ ^ 2 := by
  rfl

private lemma complex_norm_sq_sub (w₁ w₂ : ℂ) :
    ‖w₁ - w₂‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 - 2 * (w₁ * star w₂).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp [RCLike.star_def]
  ring

private lemma konnoBias_identity {a b qL qR : ℂ} {x : ℝ}
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (ha₀ : 0 < ‖a‖)
    (hq : ‖qL‖ ^ 2 + ‖qR‖ ^ 2 = 1) (hx : x < 1) :
    let s : ℝ := Real.sqrt (1 - x)
    let u : ℂ := (s : ℂ) * qL - ((x : ℂ) * star a * b / ((‖a‖ ^ 2 * s : ℝ) : ℂ)) * qR
    1 - konnoBias a b qL qR * x =
      ‖u‖ ^ 2 + ((‖a‖ ^ 2 - x ^ 2) / (‖a‖ ^ 2 * (1 - x))) * ‖qR‖ ^ 2 := by
  intro s u
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  have hs_sq : s ^ 2 = 1 - x := Real.sq_sqrt (sub_pos.mpr hx).le
  have ha_ne : ‖a‖ ≠ 0 := ha₀.ne'
  have ha2_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos ha₀
  have h1mx_pos : 0 < 1 - x := sub_pos.mpr hx
  have hre_cross :
      (a * qL * star (b * qR) + star (a * qL) * (b * qR)).re =
        2 * (a * qL * star (b * qR)).re := by
    have hst : star (a * qL) * (b * qR) = star (a * qL * star (b * qR)) := by
      simp only [star_mul, star_star]; ring
    rw [hst, Complex.add_re, RCLike.star_def, Complex.conj_re]; ring
  have hw₁ : ‖(s : ℂ) * qL‖ ^ 2 = (1 - x) * ‖qL‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_of_nonneg hs_pos.le, hs_sq]
  have hw₂ :
      ‖((x : ℂ) * star a * b / ((‖a‖ ^ 2 * s : ℝ) : ℂ)) * qR‖ ^ 2 =
        (x ^ 2 * (1 - ‖a‖ ^ 2) / (‖a‖ ^ 2 * (1 - x))) * ‖qR‖ ^ 2 := by
    have hb2 : ‖b‖ ^ 2 = 1 - ‖a‖ ^ 2 := by linarith
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg ha2_pos.le hs_pos.le), norm_star,
      mul_pow, div_pow, mul_pow, mul_pow, sq_abs, mul_pow, hs_sq, hb2]
    field_simp [ha2_pos.ne', h1mx_pos.ne']
  have hcross :
      (((s : ℂ) * qL) *
        star (((x : ℂ) * star a * b / ((‖a‖ ^ 2 * s : ℝ) : ℂ)) * qR)).re =
        (x / ‖a‖ ^ 2) * (a * qL * star (b * qR)).re := by
    have hprod :
        ((s : ℂ) * qL) * star (((x : ℂ) * star a * b / ((‖a‖ ^ 2 * s : ℝ) : ℂ)) * qR) =
          ((x / ‖a‖ ^ 2 : ℝ) : ℂ) * (a * qL * star (b * qR)) := by
      simp only [RCLike.star_def, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_conj]
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have haC : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_ne
      push_cast; field_simp [hsC, haC]
    rw [hprod, Complex.re_ofReal_mul]
  rw [complex_norm_sq_sub, hw₁, hw₂, hcross, konnoBias_apply, hre_cross]
  have h1q : (1 : ℝ) = ‖qL‖ ^ 2 + ‖qR‖ ^ 2 := hq.symm
  field_simp [ha2_pos.ne', h1mx_pos.ne']
  linear_combination (‖a‖ ^ 2 * (1 - x)) * h1q

/-- Positivity of the Konno bias factor `1 - β * x` for `|x| < |a|` when `0 < |a| < 1`. -/
theorem konnoBias_one_sub_mul_pos {a b qL qR : ℂ} {x : ℝ}
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (ha₀ : 0 < ‖a‖) (ha₁ : ‖a‖ < 1)
    (hq : ‖qL‖ ^ 2 + ‖qR‖ ^ 2 = 1) (hx : |x| < ‖a‖) :
    0 < 1 - konnoBias a b qL qR * x := by
  have hx1 : x < 1 := (le_abs_self x).trans_lt (hx.trans ha₁)
  have hid := konnoBias_identity hab ha₀ hq hx1
  dsimp only at hid
  rw [hid]
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hx2 : x ^ 2 < ‖a‖ ^ 2 := by
    rw [← sq_abs x]
    exact sq_lt_sq' (by linarith [abs_nonneg x]) hx
  have hcoeff : 0 < (‖a‖ ^ 2 - x ^ 2) / (‖a‖ ^ 2 * (1 - x)) :=
    div_pos (sub_pos.mpr hx2) (mul_pos (sq_pos_of_pos ha₀) h1mx)
  classical
  by_cases hR : qR = 0
  · subst hR
    have hqL : ‖qL‖ ^ 2 = 1 := by simpa using hq
    have hs : ‖(Real.sqrt (1 - x) : ℂ) * qL -
        ((x : ℂ) * star a * b / ((‖a‖ ^ 2 * Real.sqrt (1 - x) : ℝ) : ℂ)) * 0‖ ^ 2 =
        1 - x := by
      rw [mul_zero, sub_zero, norm_mul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt h1mx.le, hqL, mul_one]
    rw [hs, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact h1mx
  · have hqR : 0 < ‖qR‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hR)
    have hterm : 0 < ((‖a‖ ^ 2 - x ^ 2) / (‖a‖ ^ 2 * (1 - x))) * ‖qR‖ ^ 2 :=
      mul_pos hcoeff hqR
    linarith [sq_nonneg ‖(Real.sqrt (1 - x) : ℂ) * qL -
      ((x : ℂ) * star a * b / ((‖a‖ ^ 2 * Real.sqrt (1 - x) : ℝ) : ℂ)) * qR‖]

/-- Sharp Konno bias bound `|β| ≤ |a|⁻¹` for `0 < |a| < 1`. -/
theorem abs_konnoBias_le_inv {a b qL qR : ℂ}
    (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (ha₀ : 0 < ‖a‖) (ha₁ : ‖a‖ < 1)
    (hq : ‖qL‖ ^ 2 + ‖qR‖ ^ 2 = 1) :
    |konnoBias a b qL qR| ≤ ‖a‖⁻¹ := by
  by_contra h
  rw [not_le] at h
  have hpos : 0 < |konnoBias a b qL qR| := (inv_pos.mpr ha₀).trans h
  have hne : konnoBias a b qL qR ≠ 0 := abs_pos.mp hpos
  have hx : |(konnoBias a b qL qR)⁻¹| < ‖a‖ := by
    rw [abs_inv, inv_lt_comm₀ hpos ha₀]
    exact h
  have hlt := konnoBias_one_sub_mul_pos hab ha₀ ha₁ hq hx
  rw [mul_inv_cancel₀ hne, sub_self] at hlt
  exact lt_irrefl 0 hlt

/-- The Konno bias parameter attached to a unitary `U(2)` coin `C` and initial state `φ₀`. -/
def konnoCoinBias (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState) : ℝ :=
  konnoBias (C 0 0) (C 0 1) (φ₀ 0) (φ₀ 1)

theorem konnoCoinBias_def :
    konnoCoinBias = fun C φ₀ => konnoBias (C 0 0) (C 0 1) (φ₀ 0) (φ₀ 1) := by
  rfl

@[simp] theorem konnoCoinBias_apply (C : Matrix.unitaryGroup (Fin 2) ℂ) (φ₀ : CoinState) :
    konnoCoinBias C φ₀ = konnoBias (C 0 0) (C 0 1) (φ₀ 0) (φ₀ 1) := by
  rfl

/-- Positivity of `1 - konnoCoinBias C φ₀ * x` on `|x| < |C 0 0|`. -/
theorem konnoCoinBias_one_sub_mul_pos {C : Matrix.unitaryGroup (Fin 2) ℂ} {φ₀ : CoinState}
    {x : ℝ} (ha₀ : 0 < ‖C 0 0‖) (ha₁ : ‖C 0 0‖ < 1) (hφ : ‖φ₀‖ = 1) (hx : |x| < ‖C 0 0‖) :
    0 < 1 - konnoCoinBias C φ₀ * x := by
  have hq : ‖φ₀ 0‖ ^ 2 + ‖φ₀ 1‖ ^ 2 = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  exact konnoBias_one_sub_mul_pos (unitary_finTwo_row0_normSq C) ha₀ ha₁ hq hx

/-- Sharp bound `|konnoCoinBias C φ₀| ≤ |C 0 0|⁻¹` for a unitary coin and unit initial state. -/
theorem abs_konnoCoinBias_le_inv {C : Matrix.unitaryGroup (Fin 2) ℂ} {φ₀ : CoinState}
    (ha₀ : 0 < ‖C 0 0‖) (ha₁ : ‖C 0 0‖ < 1) (hφ : ‖φ₀‖ = 1) :
    |konnoCoinBias C φ₀| ≤ ‖C 0 0‖⁻¹ := by
  have hq : ‖φ₀ 0‖ ^ 2 + ‖φ₀ 1‖ ^ 2 = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  exact abs_konnoBias_le_inv (unitary_finTwo_row0_normSq C) ha₀ ha₁ hq

/-! ### Konno Probability Density and Measure -/

/-- The Konno probability density function `f(x; r)` on `ℝ` (`shikano3.tex:306-315`). -/
def konnoDensityReal (r β x : ℝ) : ℝ :=
  Set.indicator (Set.Ioo (-r) r)
    (fun y => (Real.sqrt (1 - r ^ 2) /
      (Real.pi * (1 - y ^ 2) * Real.sqrt (r ^ 2 - y ^ 2))) * (1 - β * y)) x

theorem konnoDensityReal_def :
    konnoDensityReal = fun r β x : ℝ =>
      Set.indicator (Set.Ioo (-r) r)
        (fun y => (Real.sqrt (1 - r ^ 2) /
          (Real.pi * (1 - y ^ 2) * Real.sqrt (r ^ 2 - y ^ 2))) * (1 - β * y)) x := by
  rfl

@[simp] theorem konnoDensityReal_apply (r β x : ℝ) :
    konnoDensityReal r β x =
      Set.indicator (Set.Ioo (-r) r)
        (fun y => (Real.sqrt (1 - r ^ 2) /
          (Real.pi * (1 - y ^ 2) * Real.sqrt (r ^ 2 - y ^ 2))) * (1 - β * y)) x := by
  rfl

theorem konnoDensityReal_of_mem {r β x : ℝ} (hx : x ∈ Set.Ioo (-r) r) :
    konnoDensityReal r β x =
      (Real.sqrt (1 - r ^ 2) / (Real.pi * (1 - x ^ 2) * Real.sqrt (r ^ 2 - x ^ 2))) *
        (1 - β * x) := by
  simp [hx]

theorem konnoDensityReal_of_notMem {r β x : ℝ} (hx : x ∉ Set.Ioo (-r) r) :
    konnoDensityReal r β x = 0 := by
  simp [hx]

/-- Extended nonnegative density `ENNReal.ofReal (konnoDensityReal r β x)`. -/
def konnoDensity (r β x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (konnoDensityReal r β x)

theorem konnoDensity_def :
    konnoDensity = fun r β x => ENNReal.ofReal (konnoDensityReal r β x) := by
  rfl

@[simp] theorem konnoDensity_apply (r β x : ℝ) :
    konnoDensity r β x = ENNReal.ofReal (konnoDensityReal r β x) := by
  rfl

/-- The Konno limit distribution `K(r)` with bias `β` as a Borel measure on `ℝ`. -/
def konnoMeasure (r β : ℝ) : Measure ℝ :=
  volume.withDensity (konnoDensity r β)

theorem konnoMeasure_def :
    konnoMeasure = fun r β => volume.withDensity (konnoDensity r β) := by
  rfl

@[simp] theorem konnoMeasure_apply (r β : ℝ) (s : Set ℝ) :
    konnoMeasure r β s = ∫⁻ x in s, konnoDensity r β x ∂volume :=
  withDensity_apply' (konnoDensity r β) s

/-- Nonnegativity of the Konno density whenever `0 < r < 1` and `|β| ≤ r⁻¹`. -/
theorem konnoDensityReal_nonneg {r β : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hβ : |β| ≤ r⁻¹)
    (x : ℝ) : 0 ≤ konnoDensityReal r β x := by
  classical
  by_cases hx : x ∈ Set.Ioo (-r) r
  · rw [konnoDensityReal_of_mem hx]
    have hx_abs : |x| < r := abs_lt.mpr hx
    have hx2 : x ^ 2 < r ^ 2 := by
      rw [← sq_abs x]
      exact sq_lt_sq' (by linarith [abs_nonneg x]) hx_abs
    have hr2 : r ^ 2 < 1 := by nlinarith
    have h1mx : 0 < 1 - x ^ 2 := by linarith
    have hbx : β * x ≤ 1 := by
      have h1 : |β * x| ≤ 1 := by
        rw [abs_mul]
        calc
          |β| * |x| ≤ r⁻¹ * r := mul_le_mul hβ hx_abs.le (abs_nonneg x) (inv_nonneg.mpr hr₀.le)
          _ = 1 := inv_mul_cancel₀ hr₀.ne'
      exact (le_abs_self _).trans h1
    refine mul_nonneg (div_nonneg (Real.sqrt_nonneg _) ?_) (sub_nonneg.mpr hbx)
    exact mul_nonneg (mul_nonneg Real.pi_pos.le h1mx.le) (Real.sqrt_nonneg _)
  · simp [hx]

/-- Measurability of `konnoDensityReal r β`. -/
theorem measurable_konnoDensityReal (r β : ℝ) : Measurable (konnoDensityReal r β) := by
  have h : konnoDensityReal r β =
      Set.indicator (Set.Ioo (-r) r)
        (fun y => (Real.sqrt (1 - r ^ 2) /
          (Real.pi * (1 - y ^ 2) * Real.sqrt (r ^ 2 - y ^ 2))) * (1 - β * y)) :=
    funext (konnoDensityReal_apply r β)
  rw [h]
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

/-- Measurability of `konnoDensity r β`. -/
theorem measurable_konnoDensity (r β : ℝ) : Measurable (konnoDensity r β) :=
  ENNReal.measurable_ofReal.comp (measurable_konnoDensityReal r β)

/-! ### Trigonometric Substitution and Jacobian Cancellation -/

/-- Trigonometric parametrization `φ ↦ r * sin φ / √(1 - r² * cos² φ)` mapping `(-π/2, π/2)`
bijectively onto `(-r, r)`. -/
def konnoMap (r φ : ℝ) : ℝ :=
  r * Real.sin φ / Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2)

theorem konnoMap_def :
    konnoMap = fun r φ : ℝ => r * Real.sin φ / Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2) := by
  rfl

@[simp] theorem konnoMap_apply (r φ : ℝ) :
    konnoMap r φ = r * Real.sin φ / Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2) := by
  rfl

private lemma one_sub_r_sq_cos_sq_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    0 < 1 - r ^ 2 * Real.cos φ ^ 2 := by
  have hcos : Real.cos φ ^ 2 ≤ 1 := Real.cos_sq_le_one φ
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hmul : r ^ 2 * Real.cos φ ^ 2 ≤ r ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hcos (sq_nonneg r)
  linarith

private lemma one_sub_konnoMap_sq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    1 - (konnoMap r φ) ^ 2 = (1 - r ^ 2) / (1 - r ^ 2 * Real.cos φ ^ 2) := by
  have hD : 0 < 1 - r ^ 2 * Real.cos φ ^ 2 := one_sub_r_sq_cos_sq_pos hr₀ hr₁ φ
  rw [konnoMap_apply, div_pow, Real.sq_sqrt hD.le, one_sub_div hD.ne']
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  congr 1
  linear_combination -(r ^ 2) * htrig

private lemma r_sq_sub_konnoMap_sq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    r ^ 2 - (konnoMap r φ) ^ 2 =
      r ^ 2 * (1 - r ^ 2) * Real.cos φ ^ 2 / (1 - r ^ 2 * Real.cos φ ^ 2) := by
  have hD : 0 < 1 - r ^ 2 * Real.cos φ ^ 2 := one_sub_r_sq_cos_sq_pos hr₀ hr₁ φ
  rw [konnoMap_apply, div_pow, Real.sq_sqrt hD.le]
  have htrig : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  field_simp [hD.ne']
  linear_combination -(r ^ 2 * htrig)

theorem konnoMap_neg (r φ : ℝ) : konnoMap r (-φ) = -konnoMap r φ := by
  simp [konnoMap_apply, Real.sin_neg, Real.cos_neg, neg_div]

theorem konnoMap_pi_sub (r φ : ℝ) : konnoMap r (Real.pi - φ) = konnoMap r φ := by
  simp [konnoMap_apply, Real.sin_pi_sub, Real.cos_pi_sub]

theorem konnoMap_neg_pi_sub (r φ : ℝ) : konnoMap r (-Real.pi - φ) = konnoMap r φ := by
  have hsin : Real.sin (-Real.pi - φ) = Real.sin φ := by
    rw [show -Real.pi - φ = -(φ + Real.pi) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg]
  have hcos : Real.cos (-Real.pi - φ) = -Real.cos φ := by
    rw [show -Real.pi - φ = -(φ + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi]
  simp [konnoMap_apply, hsin, hcos]

theorem konnoMap_neg_pi_div_two (r : ℝ) : konnoMap r (-Real.pi / 2) = -r := by
  have hsin : Real.sin (-Real.pi / 2) = -1 := by
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have hcos : Real.cos (-Real.pi / 2) = 0 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  simp [konnoMap_apply, hsin, hcos]

theorem konnoMap_pi_div_two (r : ℝ) : konnoMap r (Real.pi / 2) = r := by
  simp [konnoMap_apply, Real.sin_pi_div_two, Real.cos_pi_div_two]

private lemma cos_pos_of_mem_Ioo_pi_div_two {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) : 0 < Real.cos φ := by
  refine Real.cos_pos_of_mem_Ioo ?_
  rwa [neg_div] at hφ

theorem konnoMap_mem_Ioo {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    konnoMap r φ ∈ Set.Ioo (-r) r := by
  have hcos : 0 < Real.cos φ := cos_pos_of_mem_Ioo_pi_div_two hφ
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hD : 0 < 1 - r ^ 2 * Real.cos φ ^ 2 := one_sub_r_sq_cos_sq_pos hr₀.le hr₁ φ
  have hsub : 0 < r ^ 2 - (konnoMap r φ) ^ 2 := by
    rw [r_sq_sub_konnoMap_sq hr₀.le hr₁ φ]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hr₀) hr2) (sq_pos_of_pos hcos)) hD
  have hsq : (konnoMap r φ) ^ 2 < r ^ 2 := sub_pos.mp hsub
  have habs : |konnoMap r φ| < r := by
    have hlt := sq_lt_sq.mp hsq
    rwa [abs_of_pos hr₀] at hlt
  exact abs_lt.mp habs

theorem continuous_konnoMap {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) : Continuous (konnoMap r) := by
  unfold konnoMap
  refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) fun φ => ?_
  exact (Real.sqrt_pos.mpr (one_sub_r_sq_cos_sq_pos hr₀ hr₁ φ)).ne'

theorem konnoMap_mem_Icc {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    konnoMap r φ ∈ Set.Icc (-r) r := by
  have hcos : 0 ≤ Real.cos φ := by
    refine Real.cos_nonneg_of_mem_Icc ?_
    rwa [neg_div] at hφ
  have hr2 : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hD : 0 < 1 - r ^ 2 * Real.cos φ ^ 2 := one_sub_r_sq_cos_sq_pos hr₀.le hr₁ φ
  have hsub : 0 ≤ r ^ 2 - (konnoMap r φ) ^ 2 := by
    rw [r_sq_sub_konnoMap_sq hr₀.le hr₁ φ]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg r) hr2) (sq_nonneg _)) hD.le
  have hsq : (konnoMap r φ) ^ 2 ≤ r ^ 2 := sub_nonneg.mp hsub
  have habs : |konnoMap r φ| ≤ r := by
    have hle := sq_le_sq.mp hsq
    rwa [abs_of_pos hr₀] at hle
  exact abs_le.mp habs

/-- Exact derivative of `konnoMap r` at any `φ : ℝ` for `0 < r < 1`. -/
theorem hasDerivAt_konnoMap {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (φ : ℝ) :
    HasDerivAt (konnoMap r)
      (r * (1 - r ^ 2) * Real.cos φ / (1 - r ^ 2 * Real.cos φ ^ 2) ^ (3 / 2 : ℝ)) φ := by
  let D : ℝ → ℝ := fun t => 1 - r ^ 2 * Real.cos t ^ 2
  have hD_pos : 0 < D φ := one_sub_r_sq_cos_sq_pos hr₀.le hr₁ φ
  have hcos : HasDerivAt (fun t => Real.cos t ^ 2) (2 * Real.cos φ * (-Real.sin φ)) φ := by
    have heq : (fun t => Real.cos t ^ 2) = Real.cos * Real.cos := by ext t; simp [sq]
    rw [heq]
    convert (Real.hasDerivAt_cos φ).mul (Real.hasDerivAt_cos φ) using 1
    ring
  have hD_deriv : HasDerivAt D (2 * r ^ 2 * Real.cos φ * Real.sin φ) φ := by
    convert (hasDerivAt_const φ (1 : ℝ)).sub (hcos.const_mul (r ^ 2)) using 1
    ring
  have hsqrt_deriv :
      HasDerivAt (fun t => Real.sqrt (D t))
        (r ^ 2 * Real.cos φ * Real.sin φ / Real.sqrt (D φ)) φ := by
    convert hD_deriv.sqrt hD_pos.ne' using 1
    field_simp [(Real.sqrt_pos.mpr hD_pos).ne']
  have hnum_deriv : HasDerivAt (fun t => r * Real.sin t) (r * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul r
  have hdiv := hnum_deriv.div hsqrt_deriv (Real.sqrt_pos.mpr hD_pos).ne'
  change HasDerivAt (konnoMap r) _ φ at hdiv
  convert hdiv using 1
  have hpow : (D φ) ^ (3 / 2 : ℝ) = D φ * Real.sqrt (D φ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hD_pos.le (by norm_num)]
    norm_num
  have hsq : Real.sqrt (D φ) ^ 2 = D φ := Real.sq_sqrt hD_pos.le
  have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hnum :
      r * Real.cos φ * D φ - r * Real.sin φ * (r ^ 2 * Real.cos φ * Real.sin φ) =
        r * (1 - r ^ 2) * Real.cos φ := by
    dsimp only [D]
    linear_combination -(r ^ 3 * Real.cos φ) * htrig
  rw [hpow]
  calc
    r * (1 - r ^ 2) * Real.cos φ / (D φ * Real.sqrt (D φ))
        = (r * Real.cos φ * D φ - r * Real.sin φ * (r ^ 2 * Real.cos φ * Real.sin φ)) /
            (D φ * Real.sqrt (D φ)) := by rw [hnum]
    _ = (r * Real.cos φ * Real.sqrt (D φ) -
            r * Real.sin φ * (r ^ 2 * Real.cos φ * Real.sin φ / Real.sqrt (D φ))) /
          Real.sqrt (D φ) ^ 2 := by
        field_simp [hD_pos.ne', (Real.sqrt_pos.mpr hD_pos).ne']
        rw [hsq]
        ring

private lemma konnoMap_deriv_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    0 < r * (1 - r ^ 2) * Real.cos φ / (1 - r ^ 2 * Real.cos φ ^ 2) ^ (3 / 2 : ℝ) := by
  have hcos : 0 < Real.cos φ := cos_pos_of_mem_Ioo_pi_div_two hφ
  have hD : 0 < 1 - r ^ 2 * Real.cos φ ^ 2 := one_sub_r_sq_cos_sq_pos hr₀.le hr₁ φ
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  exact div_pos (mul_pos (mul_pos hr₀ hr2) hcos) (Real.rpow_pos_of_pos hD _)

/-- `konnoMap r` is strictly increasing on `[-π/2, π/2]` for `0 < r < 1`. -/
theorem strictMonoOn_konnoMap {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    StrictMonoOn (konnoMap r) (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_konnoMap hr₀.le hr₁).continuousOn fun φ hφ => ?_
  rw [interior_Icc] at hφ
  rw [(hasDerivAt_konnoMap hr₀ hr₁ φ).deriv]
  exact konnoMap_deriv_pos hr₀ hr₁ hφ

/-- Exact Jacobian cancellation on `(-π/2, π/2)`:
`√(1 - r²) / (π (1 - x²) √(r² - x²)) * konnoMap'(φ) = π⁻¹`. -/
theorem konnoDensity_jacobian_eq {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (Real.sqrt (1 - r ^ 2) /
      (Real.pi * (1 - (konnoMap r φ) ^ 2) * Real.sqrt (r ^ 2 - (konnoMap r φ) ^ 2))) *
      deriv (konnoMap r) φ = Real.pi⁻¹ := by
  have hcos : 0 < Real.cos φ := cos_pos_of_mem_Ioo_pi_div_two hφ
  have hD : 0 < 1 - r ^ 2 * Real.cos φ ^ 2 := one_sub_r_sq_cos_sq_pos hr₀.le hr₁ φ
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1mx := one_sub_konnoMap_sq hr₀.le hr₁ φ
  have hrmx := r_sq_sub_konnoMap_sq hr₀.le hr₁ φ
  have hsqrt_rmx :
      Real.sqrt (r ^ 2 - (konnoMap r φ) ^ 2) =
        r * Real.sqrt (1 - r ^ 2) * Real.cos φ / Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2) := by
    rw [hrmx, Real.sqrt_div (mul_nonneg (mul_nonneg (sq_nonneg r) hr2.le) (sq_nonneg _)),
      Real.sqrt_mul (mul_nonneg (sq_nonneg r) hr2.le), Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr₀.le, Real.sqrt_sq hcos.le]
  have hpow :
      (1 - r ^ 2 * Real.cos φ ^ 2) ^ (3 / 2 : ℝ) =
        (1 - r ^ 2 * Real.cos φ ^ 2) * Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hD.le (by norm_num)]
    norm_num
  rw [(hasDerivAt_konnoMap hr₀ hr₁ φ).deriv, h1mx, hsqrt_rmx, hpow]
  have hsD_ne : Real.sqrt (1 - r ^ 2 * Real.cos φ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsr_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr2).ne'
  field_simp [Real.pi_ne_zero, hr₀.ne', hr2.ne', hcos.ne', hD.ne', hsD_ne, hsr_ne]

/-! ### Change of Variables, Integrability, and Normalization -/

private lemma konnoMap_deriv_smul_eq {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (β : ℝ) (F : ℝ → ℂ)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (r * (1 - r ^ 2) * Real.cos φ / (1 - r ^ 2 * Real.cos φ ^ 2) ^ (3 / 2 : ℝ)) •
        ((konnoDensityReal r β (konnoMap r φ) : ℂ) * F (konnoMap r φ)) =
      (Real.pi : ℂ)⁻¹ * ((1 - (β : ℂ) * konnoMap r φ) * F (konnoMap r φ)) := by
  set d := r * (1 - r ^ 2) * Real.cos φ / (1 - r ^ 2 * Real.cos φ ^ 2) ^ (3 / 2 : ℝ)
  set J := Real.sqrt (1 - r ^ 2) /
    (Real.pi * (1 - (konnoMap r φ) ^ 2) * Real.sqrt (r ^ 2 - (konnoMap r φ) ^ 2))
  have hjac : J * d = Real.pi⁻¹ := by
    simpa only [(hasDerivAt_konnoMap hr₀ hr₁ φ).deriv] using konnoDensity_jacobian_eq hr₀ hr₁ hφ
  rw [konnoDensityReal_of_mem (konnoMap_mem_Ioo hr₀ hr₁ hφ), Complex.real_smul]
  have hjacC : ((d * J : ℝ) : ℂ) = (Real.pi : ℂ)⁻¹ := by
    exact_mod_cast (mul_comm d J).trans hjac
  calc
    (d : ℂ) * (↑(J * (1 - β * konnoMap r φ)) * F (konnoMap r φ))
        = ((d * J : ℝ) : ℂ) * ((1 - (β : ℂ) * konnoMap r φ) * F (konnoMap r φ)) := by
          push_cast; ring
    _ = (Real.pi : ℂ)⁻¹ * ((1 - (β : ℂ) * konnoMap r φ) * F (konnoMap r φ)) := by rw [hjacC]

private lemma konno_integrableOn_Ioo_rhs {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (β : ℝ)
    {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Icc (-r) r)) :
    IntegrableOn
      (fun φ => (Real.pi : ℂ)⁻¹ * ((1 - (β : ℂ) * konnoMap r φ) * F (konnoMap r φ)))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) := by
  refine ContinuousOn.integrableOn_Icc ?_
  have hcomp : ContinuousOn (fun φ => F (konnoMap r φ))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    hF.comp (continuous_konnoMap hr₀.le hr₁).continuousOn fun φ hφ =>
      konnoMap_mem_Icc hr₀ hr₁ hφ
  have hk : ContinuousOn (fun φ => ((konnoMap r φ : ℝ) : ℂ))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    Complex.continuous_ofReal.continuousOn.comp
      (continuous_konnoMap hr₀.le hr₁).continuousOn (Set.mapsTo_univ _ _)
  exact continuousOn_const.mul ((continuousOn_const.sub (continuousOn_const.mul hk)).mul hcomp)

/-- Exact trigonometric change of variables on `(-r, r)` for `F : ℝ → ℂ`. -/
theorem setIntegral_Ioo_konnoDensityReal_mul {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (β : ℝ)
    (F : ℝ → ℂ) :
    ∫ x in Set.Ioo (-r) r, (konnoDensityReal r β x : ℂ) * F x =
      (Real.pi : ℂ)⁻¹ *
        ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
          (1 - (β : ℂ) * konnoMap r φ) * F (konnoMap r φ) := by
  let f' : ℝ → ℝ :=
    fun φ => r * (1 - r ^ 2) * Real.cos φ / (1 - r ^ 2 * Real.cos φ ^ 2) ^ (3 / 2 : ℝ)
  have hf_cont : ContinuousOn (konnoMap r) (Set.uIcc (-Real.pi / 2) (Real.pi / 2)) :=
    (continuous_konnoMap hr₀.le hr₁).continuousOn
  have hderiv : ∀ φ ∈ Set.Ioo (min (-Real.pi / 2) (Real.pi / 2))
      (max (-Real.pi / 2) (Real.pi / 2)), HasDerivAt (konnoMap r) (f' φ) φ :=
    fun φ _ => hasDerivAt_konnoMap hr₀ hr₁ φ
  have hnonneg : ∀ φ ∈ Set.Ioo (min (-Real.pi / 2) (Real.pi / 2))
      (max (-Real.pi / 2) (Real.pi / 2)), 0 ≤ f' φ := by
    intro φ hφ
    rw [min_eq_left (by linarith [Real.pi_pos]), max_eq_right (by linarith [Real.pi_pos])] at hφ
    exact (konnoMap_deriv_pos hr₀ hr₁ hφ).le
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := fun x => (konnoDensityReal r β x : ℂ) * F x) hf_cont hderiv hnonneg
  rw [konnoMap_neg_pi_div_two, konnoMap_pi_div_two] at hsub
  have hle_r : -r ≤ r := by linarith
  have hle_pi : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle_r, integral_Ioc_eq_integral_Ioo] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le hle_pi, intervalIntegral.integral_of_le hle_pi,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  exact konnoMap_deriv_smul_eq hr₀ hr₁ β F hφ

/-- Integrability of `(konnoDensityReal r β x : ℂ) * F x` on `ℝ` for any `F : ℝ → ℂ` continuous
on `[-r, r]`. -/
theorem integrable_konnoDensityReal_mul {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (β : ℝ)
    {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Icc (-r) r)) :
    Integrable (fun x => (konnoDensityReal r β x : ℂ) * F x) := by
  let f' : ℝ → ℝ :=
    fun φ => r * (1 - r ^ 2) * Real.cos φ / (1 - r ^ 2 * Real.cos φ ^ 2) ^ (3 / 2 : ℝ)
  have hle_pi : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hf_cont : ContinuousOn (konnoMap r) (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    (continuous_konnoMap hr₀.le hr₁).continuousOn
  have hderiv : ∀ φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
      HasDerivAt (konnoMap r) (f' φ) φ :=
    fun φ _ => hasDerivAt_konnoMap hr₀ hr₁ φ
  have hnonneg : ∀ φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2), 0 ≤ f' φ :=
    fun φ hφ => (konnoMap_deriv_pos hr₀ hr₁ hφ).le
  have hiff := integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg
    (g := fun x => (konnoDensityReal r β x : ℂ) * F x) hf_cont hderiv hnonneg hle_pi
  rw [konnoMap_neg_pi_div_two, konnoMap_pi_div_two] at hiff
  have hrhs_oo : IntegrableOn
      (fun φ => f' φ • ((konnoDensityReal r β (konnoMap r φ) : ℂ) * F (konnoMap r φ)))
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    (konno_integrableOn_Ioo_rhs hr₀ hr₁ β hF).mono_set Set.Ioo_subset_Icc_self |>.congr_fun
      (fun φ hφ => (konnoMap_deriv_smul_eq hr₀ hr₁ β F hφ).symm) measurableSet_Ioo
  have hrhs : IntegrableOn
      (fun φ => f' φ • ((konnoDensityReal r β (konnoMap r φ) : ℂ) * F (konnoMap r φ)))
      (Set.Icc (-Real.pi / 2) (Real.pi / 2)) :=
    hrhs_oo.congr_set_ae Ioo_ae_eq_Icc.symm
  have hIcc := hiff.mp hrhs
  have hIoo : IntegrableOn (fun x => (konnoDensityReal r β x : ℂ) * F x) (Set.Ioo (-r) r) :=
    hIcc.mono_set Set.Ioo_subset_Icc_self
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp hIoo
  by_contra hnot
  exact hx (by dsimp only; rw [konnoDensityReal_of_notMem hnot, Complex.ofReal_zero, zero_mul])

/-- Integrability of `konnoDensityReal r β` on `ℝ` for `0 < r < 1`. -/
theorem integrable_konnoDensityReal {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (β : ℝ) :
    Integrable (konnoDensityReal r β) := by
  have hc := integrable_konnoDensityReal_mul hr₀ hr₁ β
    (F := fun _ => (1 : ℂ)) continuousOn_const
  simpa only [mul_one, RCLike.re_to_complex, Complex.ofReal_re] using hc.re

/-- Normalization of the Konno density to `1`: `∫ x, konnoDensityReal r β x = 1`. -/
theorem integral_konnoDensityReal_eq_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (β : ℝ) :
    ∫ x, konnoDensityReal r β x = 1 := by
  have hsub := setIntegral_Ioo_konnoDensityReal_mul hr₀ hr₁ β (fun _ => (1 : ℂ))
  have hodd : ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (konnoMap r φ : ℂ) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi / 2) (b := Real.pi / 2)
      (f := fun φ : ℝ => (konnoMap r φ : ℂ))
    rw [show -(Real.pi / 2 : ℝ) = -Real.pi / 2 by ring,
      show -(-Real.pi / 2 : ℝ) = Real.pi / 2 by ring] at hneg
    have hsum : (∫ φ in (-Real.pi / 2)..(Real.pi / 2), (konnoMap r φ : ℂ)) =
        -∫ φ in (-Real.pi / 2)..(Real.pi / 2), (konnoMap r φ : ℂ) := by
      nth_rw 1 [← hneg]
      simp_rw [konnoMap_neg, Complex.ofReal_neg, intervalIntegral.integral_neg]
    have h2z : (2 : ℂ) * ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (konnoMap r φ : ℂ) = 0 := by
      linear_combination hsum
    exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
  have hint_map : IntervalIntegrable (fun φ => (β : ℂ) * konnoMap r φ)
      volume (-Real.pi / 2) (Real.pi / 2) :=
    Continuous.intervalIntegrable (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_konnoMap hr₀.le hr₁))) _ _
  have hrhs : (∫ φ in (-Real.pi / 2)..(Real.pi / 2), (1 - (β : ℂ) * konnoMap r φ) * 1) =
      (Real.pi : ℂ) := by
    simp only [mul_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_map,
      intervalIntegral.integral_const_mul, hodd, mul_zero, sub_zero,
      intervalIntegral.integral_const]
    simp only [Complex.real_smul]; push_cast; ring
  rw [hrhs, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)] at hsub
  have hlhs : ∫ x in Set.Ioo (-r) r, (konnoDensityReal r β x : ℂ) * 1 =
      ((∫ x, konnoDensityReal r β x : ℝ) : ℂ) := by
    simp only [mul_one]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => konnoDensityReal_of_notMem hx)]
    exact integral_ofReal
  rw [hlhs] at hsub
  exact_mod_cast hsub

/-- `konnoMeasure r β` is a probability measure whenever `0 < r < 1` and `|β| ≤ r⁻¹`. -/
theorem isProbabilityMeasure_konnoMeasure {r β : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hβ : |β| ≤ r⁻¹) : IsProbabilityMeasure (konnoMeasure r β) := by
  refine ⟨?_⟩
  rw [konnoMeasure_apply, setLIntegral_univ]
  simp_rw [konnoDensity_apply]
  have hint := integrable_konnoDensityReal hr₀ hr₁ β
  have hnn : 0 ≤ᵐ[volume] konnoDensityReal r β :=
    Filter.Eventually.of_forall (konnoDensityReal_nonneg hr₀ hr₁ hβ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_konnoDensityReal_eq_one hr₀ hr₁ β,
    ENNReal.ofReal_one]

/-- Real measure evaluation of `konnoMeasure r β` on any set `s : Set ℝ`. -/
theorem konnoMeasure_real_eq {r β : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hβ : |β| ≤ r⁻¹)
    (s : Set ℝ) : (konnoMeasure r β).real s = ∫ x in s, konnoDensityReal r β x := by
  rw [measureReal_def, konnoMeasure_apply]
  simp_rw [konnoDensity_apply]
  have hint : IntegrableOn (konnoDensityReal r β) s :=
    (integrable_konnoDensityReal hr₀ hr₁ β).integrableOn
  have hnn : 0 ≤ᵐ[volume.restrict s] konnoDensityReal r β :=
    Filter.Eventually.of_forall (konnoDensityReal_nonneg hr₀ hr₁ hβ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg_of_ae_restrict hnn

/-- Integrability against `konnoMeasure r β` for functions continuous on `[-r, r]`. -/
theorem integrable_konnoMeasure_of_continuousOn {r β : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hβ : |β| ≤ r⁻¹) {F : ℝ → ℂ} (hF : ContinuousOn F (Set.Icc (-r) r)) :
    Integrable F (konnoMeasure r β) := by
  rw [konnoMeasure_def, integrable_withDensity_iff_integrable_smul₀'
    (measurable_konnoDensity r β).aemeasurable
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have hdens : (fun x => (konnoDensity r β x).toReal • F x) =
      fun x => (konnoDensityReal r β x : ℂ) * F x := by
    ext x
    rw [konnoDensity_apply, ENNReal.toReal_ofReal (konnoDensityReal_nonneg hr₀ hr₁ hβ x),
      Complex.real_smul]
  rw [hdens]
  exact integrable_konnoDensityReal_mul hr₀ hr₁ β hF

/-- Integration against `konnoMeasure r β` reduces to the interval integral on `(-π/2, π/2)`
for any `F : ℝ → ℂ`. -/
theorem integral_konnoMeasure_eq_intervalIntegral {r β : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hβ : |β| ≤ r⁻¹) (F : ℝ → ℂ) :
    ∫ x, F x ∂(konnoMeasure r β) =
      (Real.pi : ℂ)⁻¹ *
        ∫ φ in (-Real.pi / 2)..(Real.pi / 2),
          (1 - (β : ℂ) * konnoMap r φ) * F (konnoMap r φ) := by
  rw [konnoMeasure_def, integral_withDensity_eq_integral_toReal_smul
    (measurable_konnoDensity r β) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have hdens : ∀ x : ℝ, (konnoDensity r β x).toReal • F x =
      (konnoDensityReal r β x : ℂ) * F x := fun x => by
    rw [konnoDensity_apply, ENNReal.toReal_ofReal (konnoDensityReal_nonneg hr₀ hr₁ hβ x),
      Complex.real_smul]
  simp_rw [hdens]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [konnoDensityReal_of_notMem hx, Complex.ofReal_zero, zero_mul])]
  exact setIntegral_Ioo_konnoDensityReal_mul hr₀ hr₁ β F

/-! ### Characteristic-Function Circle-Integral Formula -/

/-- Exact circle-integral formula for the characteristic function of `konnoMeasure r β`. -/
theorem charFun_konnoMeasure_eq_circle_integral {r β : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hβ : |β| ≤ r⁻¹) (τ : ℝ) :
    charFun (konnoMeasure r β) τ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * τ * konnoMap r φ) * ((1 - (β : ℂ) * konnoMap r φ) / 2) +
            Complex.exp (-(Complex.I * τ * konnoMap r φ)) *
              ((1 + (β : ℂ) * konnoMap r φ) / 2)) := by
  let F : ℝ → ℂ := fun x => Complex.exp (Complex.I * (τ : ℂ) * x)
  have hchar : charFun (konnoMeasure r β) τ = ∫ x, F x ∂(konnoMeasure r β) := by
    rw [charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [F]; congr 1; ring
  rw [hchar, integral_konnoMeasure_eq_intervalIntegral hr₀ hr₁ hβ F]
  let H : ℝ → ℂ := fun φ =>
    Complex.exp (Complex.I * τ * konnoMap r φ) * ((1 - (β : ℂ) * konnoMap r φ) / 2)
  let G : ℝ → ℂ := fun φ =>
    H φ + Complex.exp (-(Complex.I * τ * konnoMap r φ)) * ((1 + (β : ℂ) * konnoMap r φ) / 2)
  have hkC : Continuous (fun φ => (konnoMap r φ : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_konnoMap hr₀.le hr₁)
  have hH_cont : Continuous H := by fun_prop
  have hG_cont : Continuous G := by fun_prop
  have hG_int : ∀ a b : ℝ, IntervalIntegrable G volume a b :=
    fun a b => hG_cont.intervalIntegrable a b
  have hleft : ∫ φ in (-Real.pi)..(-Real.pi / 2), G φ = ∫ φ in (-Real.pi / 2)..0, G φ := by
    have h := intervalIntegral.integral_comp_sub_left (f := G) (a := -Real.pi / 2) (b := 0)
      (-Real.pi)
    rw [show (-Real.pi - 0 : ℝ) = -Real.pi by ring,
      show (-Real.pi - (-Real.pi / 2) : ℝ) = -Real.pi / 2 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [G, H]; rw [konnoMap_neg_pi_sub]
  have hright : ∫ φ in (Real.pi / 2)..Real.pi, G φ = ∫ φ in (0 : ℝ)..(Real.pi / 2), G φ := by
    have h := intervalIntegral.integral_comp_sub_left (f := G) (a := 0) (b := Real.pi / 2) Real.pi
    rw [show (Real.pi - Real.pi / 2 : ℝ) = Real.pi / 2 by ring,
      show (Real.pi - 0 : ℝ) = Real.pi by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [G, H]; rw [konnoMap_pi_sub]
  have hsplit : ∫ φ in (-Real.pi)..Real.pi, G φ =
      2 * ∫ φ in (-Real.pi / 2)..(Real.pi / 2), G φ := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hG_int (-Real.pi) (-Real.pi / 2)) (hG_int (-Real.pi / 2) Real.pi)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hG_int (-Real.pi / 2) (Real.pi / 2)) (hG_int (Real.pi / 2) Real.pi)).symm
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hG_int (-Real.pi / 2) 0) (hG_int 0 (Real.pi / 2))
    rw [h1, h2, hleft, hright]
    linear_combination h3
  have hH_neg : ∀ φ : ℝ, H (-φ) =
      Complex.exp (-(Complex.I * τ * konnoMap r φ)) * ((1 + (β : ℂ) * konnoMap r φ) / 2) :=
    fun φ => by dsimp only [H]; rw [konnoMap_neg, Complex.ofReal_neg]; ring_nf
  have hG_half : ∫ φ in (-Real.pi / 2)..(Real.pi / 2), G φ =
      2 * ∫ φ in (-Real.pi / 2)..(Real.pi / 2), H φ := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi / 2) (b := Real.pi / 2)
      (f := H)
    rw [show -(Real.pi / 2 : ℝ) = -Real.pi / 2 by ring,
      show -(-Real.pi / 2 : ℝ) = Real.pi / 2 by ring] at hcomp
    calc
      ∫ φ in (-Real.pi / 2)..(Real.pi / 2), G φ
          = ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (H φ + (H ∘ Neg.neg) φ) :=
            intervalIntegral.integral_congr fun φ _ => by
              dsimp only [G, Function.comp_apply]; rw [hH_neg]
      _ = (∫ φ in (-Real.pi / 2)..(Real.pi / 2), H φ) +
            ∫ φ in (-Real.pi / 2)..(Real.pi / 2), H (-φ) :=
          intervalIntegral.integral_add (hH_cont.intervalIntegrable _ _)
            ((hH_cont.comp continuous_neg).intervalIntegrable _ _)
      _ = 2 * ∫ φ in (-Real.pi / 2)..(Real.pi / 2), H φ := by rw [hcomp, two_mul]
  have hH_double : 2 * ∫ φ in (-Real.pi / 2)..(Real.pi / 2), H φ =
      ∫ φ in (-Real.pi / 2)..(Real.pi / 2), (1 - (β : ℂ) * konnoMap r φ) * F (konnoMap r φ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [H, F]; ring
  change _ = (2 * Real.pi : ℂ)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, G φ
  rw [hsplit, hG_half, hH_double]
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [h2_ne, hpi_ne]

end Papers.arxiv_1307_3384
