module

public import Papers.arxiv_1302_4618.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian Score Identities, Differentiation Under the Integral Sign, and Ray Unbiasedness

Gaussian likelihood, score-function identities, differentiation under the integral sign, and
analytic continuation along quadratic rays for noisy phase retrieval (`arXiv:1302.4618`,
Section 3.2 and Appendix):

- Isotropic Gaussian density `gaussianIntensityPdf` and its real and complex phase-retrieval
  specializations `realIntensityPdf` and `complexIntensityPdf`, together with finite first and
  second moments.
- Coordinate partial derivatives of `intensityMap`, logarithmic derivatives (scores) along curves
  and coordinates, and closed-form Fisher matrices `J(θ) = (4 / σ²) Ψ(θ) Ψ(θ)ᵀ`
  (`fisherInfoReal_eq_four_div_sq_mul`, `fisherInfoComplex_eq_four_div_sq_mul`).
- Differentiation under the integral sign for second-moment-bounded functions against
  `gaussianIntensityPdf`, `realIntensityPdf`, and `complexIntensityPdf`.
- Entire-function ray-unbiasedness impossibility (`not_exists_ray_unbiased_of_integrable_sq`):
  no measurable estimator with a finite second moment under a Gaussian reference density can be
  unbiased for `t ↦ c * t` (`c ≠ 0`) along `(t ^ 2) • μ₀` over any nonempty open interval.

## Main declarations

* Gaussian densities & moments: `Papers.«arxiv-1302.4618».gaussianIntensityPdf`,
  `Papers.«arxiv-1302.4618».realIntensityPdf`, `Papers.«arxiv-1302.4618».complexIntensityPdf`,
  `Papers.«arxiv-1302.4618».integrable_gaussianIntensityPdf`,
  `Papers.«arxiv-1302.4618».integral_gaussianIntensityPdf`,
  `Papers.«arxiv-1302.4618».integrable_sub_mul_gaussianIntensityPdf`,
  `Papers.«arxiv-1302.4618».integral_sub_mul_gaussianIntensityPdf`,
  `Papers.«arxiv-1302.4618».integrable_sub_mul_sub_mul_gaussianIntensityPdf`,
  `Papers.«arxiv-1302.4618».integral_sub_mul_sub_mul_gaussianIntensityPdf`,
  `Papers.«arxiv-1302.4618».integrable_norm_sub_sq_mul_gaussianIntensityPdf`,
  `Papers.«arxiv-1302.4618».integral_norm_sub_sq_mul_gaussianIntensityPdf`.
* Score identities & Fisher matrices: `Papers.«arxiv-1302.4618».hasDerivAt_intensityMap_real`,
  `Papers.«arxiv-1302.4618».hasDerivAt_intensityMap_complex`,
  `Papers.«arxiv-1302.4618».hasDerivAt_gaussianIntensityPdf_curve`,
  `Papers.«arxiv-1302.4618».hasDerivAt_log_gaussianIntensityPdf_curve`,
  `Papers.«arxiv-1302.4618».hasDerivAt_realIntensityPdf`,
  `Papers.«arxiv-1302.4618».hasDerivAt_log_realIntensityPdf`,
  `Papers.«arxiv-1302.4618».hasDerivAt_complexIntensityPdf`,
  `Papers.«arxiv-1302.4618».hasDerivAt_log_complexIntensityPdf`,
  `Papers.«arxiv-1302.4618».fisherPsiReal`, `Papers.«arxiv-1302.4618».fisherInfoReal`,
  `Papers.«arxiv-1302.4618».fisherInfoReal_eq_four_div_sq_mul`,
  `Papers.«arxiv-1302.4618».fisherPsiComplex`, `Papers.«arxiv-1302.4618».fisherInfoComplex`,
  `Papers.«arxiv-1302.4618».fisherInfoComplex_eq_four_div_sq_mul`.
* Differentiation under the integral sign & ray unbiasedness:
  `Papers.«arxiv-1302.4618».hasDerivAt_integral_gaussianIntensityPdf`,
  `Papers.«arxiv-1302.4618».hasDerivAt_integral_realIntensityPdf`,
  `Papers.«arxiv-1302.4618».hasDerivAt_integral_complexIntensityPdf`,
  `Papers.«arxiv-1302.4618».not_exists_ray_unbiased_of_integrable_sq`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex`:
  - Section 3.2 (L1290–1376): Gaussian noise density, score identity, and Fisher information
    matrices `J(θ) = (4 / σ²) Ψ(θ) Ψ(θ)ᵀ`.
  - Appendix (`\label{lemma.differentiation under the integral sign}`, L1475–1636):
    differentiation under the integral sign.
-/

public section
noncomputable section
open scoped InnerProductSpace RealInnerProductSpace Matrix Topology NNReal
namespace Papers.arxiv_1302_4618

/-! ### Gaussian Intensity Density and Moments -/

section GaussianIntensity

/-- Isotropic `N`-dimensional Gaussian density with mean `μ` and variance `σ²`. -/
def gaussianIntensityPdf {N : ℕ} (σ : ℝ) (μ y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) * Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2))

theorem gaussianIntensityPdf_def {N : ℕ} (σ : ℝ) (μ y : EuclideanSpace ℝ (Fin N)) :
    gaussianIntensityPdf σ μ y = (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) *
      Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2)) := by rfl

@[simp] theorem gaussianIntensityPdf_nonneg {N : ℕ} (σ : ℝ) (μ y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ gaussianIntensityPdf σ μ y := by
  rw [gaussianIntensityPdf_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

theorem gaussianIntensityPdf_pos {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ y : EuclideanSpace ℝ (Fin N)) : 0 < gaussianIntensityPdf σ μ y := by
  rw [gaussianIntensityPdf_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem continuous_gaussianIntensityPdf {N : ℕ} (σ : ℝ) (μ : EuclideanSpace ℝ (Fin N)) :
    Continuous (gaussianIntensityPdf σ μ) := by
  rw [show gaussianIntensityPdf σ μ = fun y ↦ (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) *
      Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2)) from funext (gaussianIntensityPdf_def σ μ)]
  fun_prop

theorem measurable_gaussianIntensityPdf {N : ℕ} (σ : ℝ) (μ : EuclideanSpace ℝ (Fin N)) :
    Measurable (gaussianIntensityPdf σ μ) := (continuous_gaussianIntensityPdf σ μ).measurable

/-- Gaussian density of noisy real phase-retrieval measurements `𝒜(θ) + Z`. -/
def realIntensityPdf {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  gaussianIntensityPdf σ (intensityMap Φ θ) y

theorem realIntensityPdf_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin N)) :
    realIntensityPdf σ Φ θ y = gaussianIntensityPdf σ (intensityMap Φ θ) y := by rfl

@[simp] theorem realIntensityPdf_nonneg {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin N)) :
    0 ≤ realIntensityPdf σ Φ θ y := gaussianIntensityPdf_nonneg σ _ y

theorem realIntensityPdf_pos {M N : ℕ} {σ : ℝ} (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin N)) :
    0 < realIntensityPdf σ Φ θ y := gaussianIntensityPdf_pos hσ _ y

/-- Gaussian density of noisy complex phase-retrieval measurements `𝒜(θ) + Z` in `ℝ^{2M}`. -/
def complexIntensityPdf {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  gaussianIntensityPdf σ (intensityMap Φ ((realImagStack M).symm θ)) y

theorem complexIntensityPdf_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) (y : EuclideanSpace ℝ (Fin N)) :
    complexIntensityPdf σ Φ θ y =
      gaussianIntensityPdf σ (intensityMap Φ ((realImagStack M).symm θ)) y := by rfl

@[simp] theorem complexIntensityPdf_nonneg {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (y : EuclideanSpace ℝ (Fin N)) : 0 ≤ complexIntensityPdf σ Φ θ y :=
  gaussianIntensityPdf_nonneg σ _ y

theorem complexIntensityPdf_pos {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (y : EuclideanSpace ℝ (Fin N)) : 0 < complexIntensityPdf σ Φ θ y :=
  gaussianIntensityPdf_pos hσ _ y

private def gaussian1dPdf (σ m x : ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - m) ^ 2 / (2 * σ ^ 2))

private lemma gaussian1dPdf_eq_gaussianPDFReal (σ m x : ℝ) :
    gaussian1dPdf σ m x =
      ProbabilityTheory.gaussianPDFReal m (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - m) ^ 2 / (2 * σ ^ 2)) =
    ProbabilityTheory.gaussianPDFReal m v x
  rw [ProbabilityTheory.gaussianPDFReal_def]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div]; rfl

private lemma gaussian1d_var_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ by have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith

private lemma integrable_sub_pow_mul_gaussian1dPdf {σ : ℝ} (hσ : 0 < σ) (m : ℝ)
    {k : ℕ} (hk : k ≤ 2) :
    MeasureTheory.Integrable (fun x ↦ (x - m) ^ k * gaussian1dPdf σ m x) MeasureTheory.volume := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmem1 : MeasureTheory.MemLp (fun x : ℝ ↦ x - m) 1 (ProbabilityTheory.gaussianReal m v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).sub (MeasureTheory.memLp_const m)
  have hmem2 : MeasureTheory.MemLp (fun x : ℝ ↦ x - m) 2 (ProbabilityTheory.gaussianReal m v) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).sub (MeasureTheory.memLp_const m)
  have hpow : MeasureTheory.Integrable (fun x : ℝ ↦ (x - m) ^ k)
      (ProbabilityTheory.gaussianReal m v) := by
    rcases Nat.le_succ_iff.mp hk with h01 | rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h01 with rfl | rfl
      · simp
      · simpa using hmem1.integrable le_rfl
    · simpa using hmem2.integrable_sq
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero m (gaussian1d_var_ne_zero hσ),
    MeasureTheory.integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF m v)
      (MeasureTheory.ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hpow
  exact hpow.congr (MeasureTheory.ae_of_all _ fun x ↦ by
    dsimp only
    rw [ProbabilityTheory.toReal_gaussianPDF, ← gaussian1dPdf_eq_gaussianPDFReal σ m x])

private lemma integral_sub_pow_mul_gaussian1dPdf {σ : ℝ} (hσ : 0 < σ) (m : ℝ)
    {k : ℕ} (hk : k ≤ 2) :
    ∫ x, (x - m) ^ k * gaussian1dPdf σ m x =
      if k = 0 then 1 else if k = 1 then 0 else σ ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rcases Nat.le_succ_iff.mp hk with h01 | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h01 with rfl | rfl
    · simp [gaussian1dPdf_eq_gaussianPDFReal,
        ProbabilityTheory.integral_gaussianPDFReal_eq_one m (gaussian1d_var_ne_zero hσ)]
    · have hid : MeasureTheory.Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.gaussianReal m v) :=
        (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
      simp only [Nat.one_ne_zero, ↓reduceIte, pow_one]
      rw [show (fun x ↦ (x - m) * gaussian1dPdf σ m x) =
          fun x ↦ ProbabilityTheory.gaussianPDFReal m v x • (x - m) from
          funext fun x ↦ by rw [smul_eq_mul, ← gaussian1dPdf_eq_gaussianPDFReal σ m x, mul_comm],
        ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul (gaussian1d_var_ne_zero hσ),
        MeasureTheory.integral_sub hid (MeasureTheory.integrable_const m),
        ProbabilityTheory.integral_id_gaussianReal]; simp
  · simp only [Nat.succ.injEq, ↓reduceIte, Nat.reduceEqDiff]
    rw [show (fun x ↦ (x - m) ^ 2 * gaussian1dPdf σ m x) =
        fun x ↦ ProbabilityTheory.gaussianPDFReal m v x • (x - m) ^ 2 from
        funext fun x ↦ by rw [smul_eq_mul, ← gaussian1dPdf_eq_gaussianPDFReal σ m x, mul_comm],
      ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul (gaussian1d_var_ne_zero hσ)]
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := m) (v := v)
    rwa [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
      ProbabilityTheory.integral_id_gaussianReal] at hvar

private lemma gaussianIntensityPdf_eq_prod {N : ℕ} (σ : ℝ) (μ y : EuclideanSpace ℝ (Fin N)) :
    gaussianIntensityPdf σ μ y = ∏ n : Fin N, gaussian1dPdf σ (μ n) (y n) := by
  rw [gaussianIntensityPdf_def]; simp_rw [gaussian1dPdf]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]; congr 1
  · calc (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2)
        = (2 * Real.pi * σ ^ 2) ^ ((-(1 : ℝ) / 2) * (N : ℝ)) := by congr 1; ring
      _ = ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2)) ^ (N : ℝ) := Real.rpow_mul (by positivity) _ _
      _ = ((2 * Real.pi * σ ^ 2) ^ (-(1 : ℝ) / 2)) ^ N := Real.rpow_natCast _ N
  · congr 1; rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib]; rfl

private lemma integrable_sub_pow_prod {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) (p : Fin N → ℕ) (hp : ∀ k, p k ≤ 2) :
    MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      (∏ k : Fin N, (y k - μ k) ^ p k) * gaussianIntensityPdf σ μ y) MeasureTheory.volume := by
  simp_rw [gaussianIntensityPdf_eq_prod, ← Finset.prod_mul_distrib]
  rw [← (PiLp.volume_preserving_toLp (Fin N)).integrable_comp_emb
    (g := fun y : EuclideanSpace ℝ (Fin N) ↦ ∏ k : Fin N, (y k - μ k) ^ p k *
      gaussian1dPdf σ (μ k) (y k)) (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
  exact MeasureTheory.Integrable.fintype_prod fun k ↦
    integrable_sub_pow_mul_gaussian1dPdf hσ (μ k) (hp k)

private lemma integral_sub_pow_prod {N : ℕ} (σ : ℝ) (μ : EuclideanSpace ℝ (Fin N))
    (p : Fin N → ℕ) :
    ∫ y : EuclideanSpace ℝ (Fin N),
        (∏ k : Fin N, (y k - μ k) ^ p k) * gaussianIntensityPdf σ μ y =
      ∏ k : Fin N, ∫ x : ℝ, (x - μ k) ^ p k * gaussian1dPdf σ (μ k) x := by
  simp_rw [gaussianIntensityPdf_eq_prod, ← Finset.prod_mul_distrib]
  rw [← (PiLp.volume_preserving_toLp (Fin N)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun k x ↦ (x - μ k) ^ p k * gaussian1dPdf σ (μ k) x)

/-- For `0 < σ`, `gaussianIntensityPdf σ μ` is integrable on `EuclideanSpace ℝ (Fin N)`. -/
theorem integrable_gaussianIntensityPdf {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) :
    MeasureTheory.Integrable (gaussianIntensityPdf σ μ) MeasureTheory.volume := by
  simpa using integrable_sub_pow_prod hσ μ (fun _ ↦ 0) (fun _ ↦ by omega)

/-- For `0 < σ`, `gaussianIntensityPdf σ μ` has total integral `1`. -/
theorem integral_gaussianIntensityPdf {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) : ∫ y, gaussianIntensityPdf σ μ y = 1 := by
  have h := integral_sub_pow_prod σ μ (fun _ ↦ 0)
  simp only [pow_zero, Finset.prod_const_one, one_mul] at h
  rw [h]; exact Finset.prod_eq_one fun k _ ↦ by
    simpa using integral_sub_pow_mul_gaussian1dPdf hσ (μ k) (k := 0) (by omega)

/-- For `0 < σ`, `(y n - μ n) * gaussianIntensityPdf σ μ y` is integrable. -/
theorem integrable_sub_mul_gaussianIntensityPdf {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    MeasureTheory.Integrable (fun y ↦ (y n - μ n) * gaussianIntensityPdf σ μ y)
      MeasureTheory.volume := by
  simpa [Finset.prod_ite_eq'] using
    integrable_sub_pow_prod hσ μ (fun k ↦ if k = n then 1 else 0) (fun k ↦ by split_ifs <;> omega)

/-- For `0 < σ`, the centered first coordinate moment `∫ y, (y n - μ n) * f(y; μ) = 0`. -/
theorem integral_sub_mul_gaussianIntensityPdf {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    ∫ y, (y n - μ n) * gaussianIntensityPdf σ μ y = 0 := by
  have h := integral_sub_pow_prod σ μ (fun k ↦ if k = n then 1 else 0)
  simp only [pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at h
  rw [h]; refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
  simpa using integral_sub_pow_mul_gaussian1dPdf hσ (μ n) (k := 1) (by omega)

private lemma prod_sub_two_eq {N : ℕ} (μ y : EuclideanSpace ℝ (Fin N)) (n n' : Fin N) :
    (y n - μ n) * (y n' - μ n') =
      ∏ k : Fin N, (y k - μ k) ^ ((if k = n then 1 else 0) + (if k = n' then 1 else 0)) := by
  simp_rw [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]

/-- For `0 < σ`, `(y n - μ n) * (y n' - μ n') * gaussianIntensityPdf σ μ y` is integrable. -/
theorem integrable_sub_mul_sub_mul_gaussianIntensityPdf {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) (n n' : Fin N) :
    MeasureTheory.Integrable (fun y ↦ (y n - μ n) * (y n' - μ n') * gaussianIntensityPdf σ μ y)
      MeasureTheory.volume := by
  simp_rw [prod_sub_two_eq]; exact integrable_sub_pow_prod hσ μ _ fun k ↦ by split_ifs <;> omega

/-- For `0 < σ`, the centered coordinate covariance is `if n = n' then σ² else 0`. -/
theorem integral_sub_mul_sub_mul_gaussianIntensityPdf {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) (n n' : Fin N) :
    ∫ y, (y n - μ n) * (y n' - μ n') * gaussianIntensityPdf σ μ y =
      if n = n' then σ ^ 2 else 0 := by
  simp_rw [prod_sub_two_eq, integral_sub_pow_prod]
  rw [Finset.prod_congr rfl fun k _ ↦
    integral_sub_pow_mul_gaussian1dPdf hσ (μ k) (by split_ifs <;> omega)]
  by_cases hnn' : n = n'
  · subst hnn'; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
    have hdiag : (if (if n = n then 1 else 0) + (if n = n then 1 else 0) = 0 then 1
        else if (if n = n then 1 else 0) + (if n = n then 1 else 0) = 1 then 0 else σ ^ 2) =
        σ ^ 2 := by simp
    rw [hdiag, Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1], mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hnn' h).elim)]
    exact Finset.prod_eq_zero (Finset.mem_univ n) (by simp [hnn'])

private lemma norm_sub_sq_mul_eq_sum {N : ℕ} (σ : ℝ) (μ y : EuclideanSpace ℝ (Fin N)) :
    ‖y - μ‖ ^ 2 * gaussianIntensityPdf σ μ y =
      ∑ n : Fin N, (y n - μ n) * (y n - μ n) * gaussianIntensityPdf σ μ y := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [sq]

/-- For `0 < σ`, `‖y - μ‖² * gaussianIntensityPdf σ μ y` is integrable. -/
theorem integrable_norm_sub_sq_mul_gaussianIntensityPdf {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) :
    MeasureTheory.Integrable (fun y ↦ ‖y - μ‖ ^ 2 * gaussianIntensityPdf σ μ y)
      MeasureTheory.volume := by
  simp_rw [norm_sub_sq_mul_eq_sum]
  exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
    integrable_sub_mul_sub_mul_gaussianIntensityPdf hσ μ n n

/-- For `0 < σ`, `∫ y, ‖y - μ‖² * gaussianIntensityPdf σ μ y = N * σ²`. -/
theorem integral_norm_sub_sq_mul_gaussianIntensityPdf {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) :
    ∫ y, ‖y - μ‖ ^ 2 * gaussianIntensityPdf σ μ y = (N : ℝ) * σ ^ 2 := by
  simp_rw [norm_sub_sq_mul_eq_sum]
  rw [MeasureTheory.integral_finsetSum _ fun n _ ↦
    integrable_sub_mul_sub_mul_gaussianIntensityPdf hσ μ n n]
  simp [integral_sub_mul_sub_mul_gaussianIntensityPdf hσ μ]

end GaussianIntensity

/-! ### Partial Derivatives, Score Identities, and Fisher Information Matrices -/

section ScoreAndFisher

/-- Coordinate partial derivative of the real intensity map `𝒜(θ)ₙ`. -/
theorem hasDerivAt_intensityMap_real {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) (i : Fin M) (n : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ intensityMap Φ (θ + s • EuclideanSpace.single i 1) n)
      (2 * ⟪Φ n, θ + t • EuclideanSpace.single i 1⟫_ℝ * Φ n i) t := by
  have hlin : ∀ s : ℝ, intensityMap Φ (θ + s • EuclideanSpace.single i 1) n =
      (⟪Φ n, θ⟫_ℝ + s * Φ n i) ^ 2 := fun s ↦ by
    rw [intensityMap_apply, inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hlin]
  convert (((hasDerivAt_id' t).mul_const (Φ n i)).const_add ⟪Φ n, θ⟫_ℝ).fun_pow 2 using 1
  rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
  simp only [RCLike.conj_to_real]; ring

/-- Coordinate partial derivative of the complex intensity map `𝒜(θ)ₙ` in `ℝ^{2M}`. -/
theorem hasDerivAt_intensityMap_complex {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) (i : Fin (2 * M)) (n : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        intensityMap Φ ((realImagStack M).symm (θ + s • EuclideanSpace.single i 1)) n)
      (2 * realImagStack M (⟪Φ n, (realImagStack M).symm
        (θ + t • EuclideanSpace.single i 1)⟫_ℂ • Φ n) i) t := by
  let z0 := (realImagStack M).symm θ
  let ui := (realImagStack M).symm (EuclideanSpace.single i 1)
  let a := ⟪Φ n, z0⟫_ℂ
  let b := ⟪Φ n, ui⟫_ℂ
  have hz : ∀ s : ℝ, (realImagStack M).symm (θ + s • EuclideanSpace.single i 1) = z0 + s • ui :=
    fun s ↦ by rw [map_add, (realImagStack M).symm.map_smul]
  have hinner : ∀ s : ℝ, ⟪Φ n, z0 + s • ui⟫_ℂ = a + (s : ℂ) * b := fun s ↦ by
    rw [inner_add_right]; change ⟪Φ n, z0⟫_ℂ + ⟪Φ n, (s : ℂ) • ui⟫_ℂ = _; rw [inner_smul_right]
  have hlin : ∀ s : ℝ,
      intensityMap Φ ((realImagStack M).symm (θ + s • EuclideanSpace.single i 1)) n =
        (a.re + s * b.re) ^ 2 + (a.im + s * b.im) ^ 2 := fun s ↦ by
    rw [hz s, intensityMap_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hinner s]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_im, Complex.mul_im, add_zero]; ring
  simp_rw [hlin]
  convert ((((hasDerivAt_id' t).mul_const b.re).const_add a.re).fun_pow 2).add
    ((((hasDerivAt_id' t).mul_const b.im).const_add a.im).fun_pow 2) using 1
  have hdot : ⟪EuclideanSpace.single i (1 : ℝ),
      realImagStack M (⟪Φ n, z0 + t • ui⟫_ℂ • Φ n)⟫_ℝ =
      realImagStack M (⟪Φ n, z0 + t • ui⟫_ℂ • Φ n) i := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [hz t, ← hdot, show EuclideanSpace.single i (1 : ℝ) = realImagStack M ui by simp [ui],
    inner_realImagStack, inner_smul_right, ← inner_conj_symm ui (Φ n), hinner t]
  simp only [Complex.conj_re, Complex.conj_im, b, Complex.mul_re, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im]; ring

/-- Derivative of `s ↦ gaussianIntensityPdf σ (γ s) y` along a coordinatewise differentiable
curve `γ`. -/
theorem hasDerivAt_gaussianIntensityPdf_curve {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (γ γ' : ℝ → EuclideanSpace ℝ (Fin N)) (hγ : ∀ n t, HasDerivAt (fun s ↦ γ s n) (γ' t n) t)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s ↦ gaussianIntensityPdf σ (γ s) y)
      ((∑ n : Fin N, (y n - γ t n) * γ' t n / σ ^ 2) * gaussianIntensityPdf σ (γ t) y) t := by
  have hsq : ∀ n : Fin N, HasDerivAt (fun s ↦ (y n - γ s n) ^ 2)
      (-2 * (y n - γ t n) * γ' t n) t :=
    fun n ↦ by convert ((hγ n t).const_sub (y n)).fun_pow 2 using 1; ring
  have hsum : HasDerivAt (fun s ↦ -‖y - γ s‖ ^ 2 / (2 * σ ^ 2))
      (∑ n : Fin N, (y n - γ t n) * γ' t n / σ ^ 2) t := by
    rw [show (fun s ↦ -‖y - γ s‖ ^ 2 / (2 * σ ^ 2)) =
        fun s ↦ -(∑ n : Fin N, (y n - γ s n) ^ 2) / (2 * σ ^ 2) from
      funext fun s ↦ by rw [EuclideanSpace.real_norm_sq_eq]; rfl]
    convert (HasDerivAt.fun_sum (u := Finset.univ) fun n _ ↦ hsq n).neg.div_const (2 * σ ^ 2)
      using 1
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hσ.ne']
  rw [show (fun s ↦ gaussianIntensityPdf σ (γ s) y) = fun s ↦
      (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) * Real.exp (-‖y - γ s‖ ^ 2 / (2 * σ ^ 2)) from
    funext fun s ↦ gaussianIntensityPdf_def σ (γ s) y]
  convert (hsum.exp.const_mul ((2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2))) using 1
  rw [gaussianIntensityPdf_def]; ring

/-- Logarithmic derivative (score) of `s ↦ gaussianIntensityPdf σ (γ s) y` along a curve `γ`. -/
theorem hasDerivAt_log_gaussianIntensityPdf_curve {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (γ γ' : ℝ → EuclideanSpace ℝ (Fin N)) (hγ : ∀ n t, HasDerivAt (fun s ↦ γ s n) (γ' t n) t)
    (y : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (gaussianIntensityPdf σ (γ s) y))
      (∑ n : Fin N, (y n - γ t n) * γ' t n / σ ^ 2) t := by
  have hpos := gaussianIntensityPdf_pos hσ (γ t) y
  convert (hasDerivAt_gaussianIntensityPdf_curve hσ γ γ' hγ y t).log hpos.ne' using 1
  rw [mul_div_cancel_right₀ _ hpos.ne']

/-- Coordinate partial derivative of `realIntensityPdf σ Φ θ y`. -/
theorem hasDerivAt_realIntensityPdf {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (θ : EuclideanSpace ℝ (Fin M))
    (i : Fin M) (y : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ realIntensityPdf σ Φ (θ + s • EuclideanSpace.single i 1) y)
      ((∑ n : Fin N, (y n - intensityMap Φ (θ + t • EuclideanSpace.single i 1) n) *
          (2 * ⟪Φ n, θ + t • EuclideanSpace.single i 1⟫_ℝ * Φ n i) / σ ^ 2) *
        realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y) t :=
  hasDerivAt_gaussianIntensityPdf_curve hσ
    (fun s ↦ intensityMap Φ (θ + s • EuclideanSpace.single i 1))
    (fun s ↦ WithLp.toLp 2 fun n ↦ 2 * ⟪Φ n, θ + s • EuclideanSpace.single i 1⟫_ℝ * Φ n i)
    (fun n s ↦ hasDerivAt_intensityMap_real Φ θ i n s) y t

/-- Coordinate partial derivative of `Real.log (realIntensityPdf σ Φ θ y)`. -/
theorem hasDerivAt_log_realIntensityPdf {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (θ : EuclideanSpace ℝ (Fin M))
    (i : Fin M) (y : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Real.log (realIntensityPdf σ Φ (θ + s • EuclideanSpace.single i 1) y))
      (∑ n : Fin N, (y n - intensityMap Φ (θ + t • EuclideanSpace.single i 1) n) *
        (2 * ⟪Φ n, θ + t • EuclideanSpace.single i 1⟫_ℝ * Φ n i) / σ ^ 2) t :=
  hasDerivAt_log_gaussianIntensityPdf_curve hσ
    (fun s ↦ intensityMap Φ (θ + s • EuclideanSpace.single i 1))
    (fun s ↦ WithLp.toLp 2 fun n ↦ 2 * ⟪Φ n, θ + s • EuclideanSpace.single i 1⟫_ℝ * Φ n i)
    (fun n s ↦ hasDerivAt_intensityMap_real Φ θ i n s) y t

/-- Coordinate partial derivative of `complexIntensityPdf σ Φ θ y`. -/
theorem hasDerivAt_complexIntensityPdf {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (i : Fin (2 * M)) (y : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ complexIntensityPdf σ Φ (θ + s • EuclideanSpace.single i 1) y)
      ((∑ n : Fin N, (y n - intensityMap Φ ((realImagStack M).symm
          (θ + t • EuclideanSpace.single i 1)) n) * (2 * realImagStack M (⟪Φ n,
            (realImagStack M).symm (θ + t • EuclideanSpace.single i 1)⟫_ℂ • Φ n) i) / σ ^ 2) *
        complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y) t :=
  hasDerivAt_gaussianIntensityPdf_curve hσ
    (fun s ↦ intensityMap Φ ((realImagStack M).symm (θ + s • EuclideanSpace.single i 1)))
    (fun s ↦ WithLp.toLp 2 fun n ↦ 2 * realImagStack M
      (⟪Φ n, (realImagStack M).symm (θ + s • EuclideanSpace.single i 1)⟫_ℂ • Φ n) i)
    (fun n s ↦ hasDerivAt_intensityMap_complex Φ θ i n s) y t

/-- Coordinate partial derivative of `Real.log (complexIntensityPdf σ Φ θ y)`. -/
theorem hasDerivAt_log_complexIntensityPdf {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (i : Fin (2 * M)) (y : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        Real.log (complexIntensityPdf σ Φ (θ + s • EuclideanSpace.single i 1) y))
      (∑ n : Fin N, (y n - intensityMap Φ ((realImagStack M).symm
          (θ + t • EuclideanSpace.single i 1)) n) * (2 * realImagStack M (⟪Φ n,
            (realImagStack M).symm (θ + t • EuclideanSpace.single i 1)⟫_ℂ • Φ n) i) / σ ^ 2) t :=
  hasDerivAt_log_gaussianIntensityPdf_curve hσ
    (fun s ↦ intensityMap Φ ((realImagStack M).symm (θ + s • EuclideanSpace.single i 1)))
    (fun s ↦ WithLp.toLp 2 fun n ↦ 2 * realImagStack M
      (⟪Φ n, (realImagStack M).symm (θ + s • EuclideanSpace.single i 1)⟫_ℂ • Φ n) i)
    (fun n s ↦ hasDerivAt_intensityMap_complex Φ θ i n s) y t

/-- The `M × N` Jacobian-factor matrix `Ψ(θ)` in the real case. -/
def fisherPsiReal {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i n ↦ ⟪θ, Φ n⟫_ℝ * Φ n i

theorem fisherPsiReal_def {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) :
    fisherPsiReal Φ θ = Matrix.of fun i n ↦ ⟪θ, Φ n⟫_ℝ * Φ n i := by rfl

@[simp, grind =] theorem fisherPsiReal_apply {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) (i : Fin M) (n : Fin N) :
    fisherPsiReal Φ θ i n = ⟪θ, Φ n⟫_ℝ * Φ n i := by rfl

/-- Real Fisher information matrix `J(θ)`. -/
def fisherInfoReal {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ ∫ y : EuclideanSpace ℝ (Fin N),
    deriv (fun t : ℝ ↦
      Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)) 0 *
    deriv (fun t : ℝ ↦
      Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single j 1) y)) 0 *
    realIntensityPdf σ Φ θ y

theorem fisherInfoReal_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) :
    fisherInfoReal σ Φ θ = Matrix.of fun i j ↦ ∫ y : EuclideanSpace ℝ (Fin N),
      deriv (fun t : ℝ ↦
        Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)) 0 *
      deriv (fun t : ℝ ↦
        Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single j 1) y)) 0 *
      realIntensityPdf σ Φ θ y := by rfl

@[simp, grind =] theorem fisherInfoReal_apply {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (θ : EuclideanSpace ℝ (Fin M)) (i j : Fin M) :
    fisherInfoReal σ Φ θ i j = ∫ y : EuclideanSpace ℝ (Fin N),
      deriv (fun t : ℝ ↦
        Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)) 0 *
      deriv (fun t : ℝ ↦
        Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single j 1) y)) 0 *
      realIntensityPdf σ Φ θ y := by rfl

/-- The `2M × N` Jacobian-factor matrix `Ψ(θ)` in the complex case. -/
def fisherPsiComplex {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) : Matrix (Fin (2 * M)) (Fin N) ℝ :=
  Matrix.of fun i n ↦ realImagStack M (⟪Φ n, (realImagStack M).symm θ⟫_ℂ • Φ n) i

theorem fisherPsiComplex_def {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) :
    fisherPsiComplex Φ θ =
      Matrix.of fun i n ↦ realImagStack M (⟪Φ n, (realImagStack M).symm θ⟫_ℂ • Φ n) i := by rfl

@[simp, grind =] theorem fisherPsiComplex_apply {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) (i : Fin (2 * M)) (n : Fin N) :
    fisherPsiComplex Φ θ i n =
      realImagStack M (⟪Φ n, (realImagStack M).symm θ⟫_ℂ • Φ n) i := by rfl

/-- Complex Fisher information matrix `J(θ)`. -/
def fisherInfoComplex {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun i j ↦ ∫ y : EuclideanSpace ℝ (Fin N),
    deriv (fun t : ℝ ↦
      Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)) 0 *
    deriv (fun t : ℝ ↦
      Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single j 1) y)) 0 *
    complexIntensityPdf σ Φ θ y

theorem fisherInfoComplex_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) :
    fisherInfoComplex σ Φ θ = Matrix.of fun i j ↦ ∫ y : EuclideanSpace ℝ (Fin N),
      deriv (fun t : ℝ ↦
        Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)) 0 *
      deriv (fun t : ℝ ↦
        Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single j 1) y)) 0 *
      complexIntensityPdf σ Φ θ y := by rfl

@[simp, grind =] theorem fisherInfoComplex_apply {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (i j : Fin (2 * M)) :
    fisherInfoComplex σ Φ θ i j = ∫ y : EuclideanSpace ℝ (Fin N),
      deriv (fun t : ℝ ↦
        Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)) 0 *
      deriv (fun t : ℝ ↦
        Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single j 1) y)) 0 *
      complexIntensityPdf σ Φ θ y := by rfl

private lemma integral_score_mul_score_eq {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) (a b : Fin N → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin N),
      (∑ n : Fin N, (y n - μ n) * (2 * a n) / σ ^ 2) *
      (∑ n' : Fin N, (y n' - μ n') * (2 * b n') / σ ^ 2) *
      gaussianIntensityPdf σ μ y = (4 / σ ^ 2) * ∑ n : Fin N, a n * b n := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦
      (∑ n : Fin N, (y n - μ n) * (2 * a n) / σ ^ 2) *
      (∑ n' : Fin N, (y n' - μ n') * (2 * b n') / σ ^ 2) * gaussianIntensityPdf σ μ y) =
      fun y ↦ ∑ n : Fin N, ∑ n' : Fin N, ((4 * a n * b n' / σ ^ 4) *
        ((y n - μ n) * (y n' - μ n') * gaussianIntensityPdf σ μ y)) from funext fun y ↦ by
      simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ by
        field_simp [hσ0]; ring,
    MeasureTheory.integral_finsetSum _ fun n _ ↦ MeasureTheory.integrable_finsetSum _
      fun n' _ ↦ (integrable_sub_mul_sub_mul_gaussianIntensityPdf hσ μ n n').const_mul _]
  simp_rw [MeasureTheory.integral_finsetSum _ fun n' _ ↦
      (integrable_sub_mul_sub_mul_gaussianIntensityPdf hσ μ _ n').const_mul _,
    MeasureTheory.integral_const_mul, integral_sub_mul_sub_mul_gaussianIntensityPdf hσ μ]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ by simp; field_simp [hσ0]

/-- Closed-form expression `J(θ) = (4 / σ²) Ψ(θ) Ψ(θ)ᵀ` for the real Fisher matrix. -/
theorem fisherInfoReal_eq_four_div_sq_mul {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (θ : EuclideanSpace ℝ (Fin M)) :
    fisherInfoReal σ Φ θ = (4 / σ ^ 2) • (fisherPsiReal Φ θ * (fisherPsiReal Φ θ)ᵀ) := by
  ext i j; rw [fisherInfoReal_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hderiv : ∀ k y,
      deriv (fun t : ℝ ↦
        Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single k 1) y)) 0 =
        ∑ n : Fin N, (y n - intensityMap Φ θ n) * (2 * fisherPsiReal Φ θ k n) / σ ^ 2 :=
    fun k y ↦ by
      simpa [real_inner_comm, mul_assoc] using (hasDerivAt_log_realIntensityPdf hσ Φ θ k y 0).deriv
  simp_rw [hderiv, realIntensityPdf_def]
  exact integral_score_mul_score_eq hσ (intensityMap Φ θ)
    (fisherPsiReal Φ θ i) (fisherPsiReal Φ θ j)

/-- Closed-form expression `J(θ) = (4 / σ²) Ψ(θ) Ψ(θ)ᵀ` for the complex Fisher matrix. -/
theorem fisherInfoComplex_eq_four_div_sq_mul {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M))) :
    fisherInfoComplex σ Φ θ = (4 / σ ^ 2) • (fisherPsiComplex Φ θ * (fisherPsiComplex Φ θ)ᵀ) := by
  ext i j; rw [fisherInfoComplex_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  have hderiv : ∀ k y,
      deriv (fun t : ℝ ↦
          Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single k 1) y)) 0 =
        ∑ n : Fin N, (y n - intensityMap Φ ((realImagStack M).symm θ) n) *
          (2 * fisherPsiComplex Φ θ k n) / σ ^ 2 :=
    fun k y ↦ by simpa using (hasDerivAt_log_complexIntensityPdf hσ Φ θ k y 0).deriv
  simp_rw [hderiv, complexIntensityPdf_def]
  exact integral_score_mul_score_eq hσ (intensityMap Φ ((realImagStack M).symm θ))
    (fisherPsiComplex Φ θ i) (fisherPsiComplex Φ θ j)

end ScoreAndFisher

/-! ### Appendix: Differentiation Under the Integral Sign -/

section DifferentiationUnderIntegral

private lemma integrable_linear_exp_mul_gaussian {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin N)) (K D : ℝ) :
    MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      ((K / σ ^ 2 * (‖y - μ‖ + D) * Real.exp (D / σ ^ 2 * ‖y - μ‖)) ^ 2) *
        gaussianIntensityPdf σ μ y) MeasureTheory.volume := by
  let σ' := Real.sqrt 2 * σ
  have hσ' : 0 < σ' := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
  have hσ'sq : σ' ^ 2 = 2 * σ ^ 2 := by dsimp [σ']; rw [mul_pow, Real.sq_sqrt zero_le_two]
  let C0 : ℝ := 2 * (K / σ ^ 2) ^ 2 * Real.exp (4 * D ^ 2 / σ ^ 2) *
    (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) * (2 * Real.pi * σ' ^ 2) ^ ((N : ℝ) / 2)
  have hint_dom : MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
      C0 * ((‖y - μ‖ ^ 2 + D ^ 2) * gaussianIntensityPdf σ' μ y)) MeasureTheory.volume :=
    (((integrable_norm_sub_sq_mul_gaussianIntensityPdf hσ' μ).add
      ((integrable_gaussianIntensityPdf hσ' μ).const_mul (D ^ 2))).congr
      (MeasureTheory.ae_of_all _ fun y ↦ by dsimp; ring)).const_mul C0
  refine hint_dom.mono' ((Continuous.pow ((continuous_const.mul
      ((continuous_id.sub continuous_const).norm.add continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const).norm))) 2).mul
      (continuous_gaussianIntensityPdf σ μ)).aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianIntensityPdf_nonneg _ _ _))]
  have hsq_le : (‖y - μ‖ + D) ^ 2 ≤ 2 * (‖y - μ‖ ^ 2 + D ^ 2) := by
    nlinarith [sq_nonneg (‖y - μ‖ - D)]
  have hexp_mul : Real.exp (2 * (D / σ ^ 2 * ‖y - μ‖)) * Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (4 * D ^ 2 / σ ^ 2) * Real.exp (-‖y - μ‖ ^ 2 / (2 * σ' ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hyoung : 0 ≤ (‖y - μ‖ - 4 * D) ^ 2 / (4 * σ ^ 2) := by positivity
    rw [show -‖y - μ‖ ^ 2 / (2 * σ' ^ 2) =
        -‖y - μ‖ ^ 2 / (2 * σ ^ 2) + ‖y - μ‖ ^ 2 / (4 * σ ^ 2) by
      rw [hσ'sq]; field_simp [hσ.ne']; ring]
    have hid : (‖y - μ‖ - 4 * D) ^ 2 / (4 * σ ^ 2) =
        ‖y - μ‖ ^ 2 / (4 * σ ^ 2) + 4 * D ^ 2 / σ ^ 2 - 2 * (D / σ ^ 2 * ‖y - μ‖) := by
      field_simp [hσ.ne']; ring
    linarith
  have hprod : (2 * Real.pi * σ' ^ 2) ^ ((N : ℝ) / 2) *
      (2 * Real.pi * σ' ^ 2) ^ (-(N : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (N : ℝ) / 2 + (-(N : ℝ) / 2) = 0 by ring,
      Real.rpow_zero]
  calc (K / σ ^ 2 * (‖y - μ‖ + D) * Real.exp (D / σ ^ 2 * ‖y - μ‖)) ^ 2 *
        gaussianIntensityPdf σ μ y
      = (K / σ ^ 2) ^ 2 * (‖y - μ‖ + D) ^ 2 *
          (Real.exp (2 * (D / σ ^ 2 * ‖y - μ‖)) * Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2))) *
          (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) := by
        rw [gaussianIntensityPdf_def, mul_pow, mul_pow, ← Real.exp_nat_mul]; push_cast; ring
    _ ≤ (K / σ ^ 2) ^ 2 * (2 * (‖y - μ‖ ^ 2 + D ^ 2)) *
          (Real.exp (4 * D ^ 2 / σ ^ 2) * Real.exp (-‖y - μ‖ ^ 2 / (2 * σ' ^ 2))) *
          (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _))
          hexp_mul (by positivity) (by positivity)) (Real.rpow_nonneg (by positivity) _)
    _ = C0 * ((‖y - μ‖ ^ 2 + D ^ 2) * gaussianIntensityPdf σ' μ y) := by
        rw [gaussianIntensityPdf_def]
        calc _ = 2 * (K / σ ^ 2) ^ 2 * Real.exp (4 * D ^ 2 / σ ^ 2) *
              (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) * 1 *
              ((‖y - μ‖ ^ 2 + D ^ 2) * Real.exp (-‖y - μ‖ ^ 2 / (2 * σ' ^ 2))) := by ring
          _ = _ := by rw [← hprod]; dsimp [C0]; ring

/-- Differentiation under the integral sign along a `C¹` mean curve `γ` for any measurable
function `g` with finite second moment under `gaussianIntensityPdf σ (γ 0)`. -/
theorem hasDerivAt_integral_gaussianIntensityPdf {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (γ γ' : ℝ → EuclideanSpace ℝ (Fin N)) (hγ_cont : Continuous γ) (hγ'_cont : Continuous γ')
    (hγ_deriv : ∀ n t, HasDerivAt (fun s ↦ γ s n) (γ' t n) t) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hg_sq : MeasureTheory.Integrable
      (fun y ↦ (g y) ^ 2 * gaussianIntensityPdf σ (γ 0) y) MeasureTheory.volume) :
    HasDerivAt (fun t : ℝ ↦ ∫ y, g y * gaussianIntensityPdf σ (γ t) y)
      (∫ y, g y * deriv (fun t : ℝ ↦ gaussianIntensityPdf σ (γ t) y) 0) 0 := by
  have hK_ne : (Metric.closedBall (0 : ℝ) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨t₁, _, ht₁⟩ := (isCompact_closedBall 0 1).exists_isMaxOn hK_ne
    (hγ_cont.sub continuous_const).norm.continuousOn
  obtain ⟨t₂, _, ht₂⟩ := (isCompact_closedBall 0 1).exists_isMaxOn hK_ne hγ'_cont.norm.continuousOn
  let D := ‖γ t₁ - γ 0‖; let K := ‖γ' t₂‖
  let b : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    K / σ ^ 2 * (‖y - γ 0‖ + D) * Real.exp (D / σ ^ 2 * ‖y - γ 0‖)
  have hbound_int : MeasureTheory.Integrable
      (fun y ↦ |g y| * b y * gaussianIntensityPdf σ (γ 0) y) MeasureTheory.volume := by
    refine ((hg_sq.add (integrable_linear_exp_mul_gaussian hσ (γ 0) K D)).const_mul
      (1 / 2 : ℝ)).mono' ((hg_meas.norm.mul (Continuous.aestronglyMeasurable (by fun_prop))).mul
        (continuous_gaussianIntensityPdf σ (γ 0)).aestronglyMeasurable)
      (MeasureTheory.ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by dsimp [b]; positivity))
      (gaussianIntensityPdf_nonneg _ _ _))]
    have hamgm : |g y| * b y ≤ (1 / 2 : ℝ) * ((g y) ^ 2 + (b y) ^ 2) := by
      nlinarith [sq_nonneg (|g y| - b y), sq_abs (g y)]
    simpa using (mul_le_mul_of_nonneg_right hamgm (gaussianIntensityPdf_nonneg σ (γ 0) y)).trans_eq
      (by ring)
  let F' : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun t y ↦
    g y * ((∑ n : Fin N, (y n - γ t n) * γ' t n / σ ^ 2) * gaussianIntensityPdf σ (γ t) y)
  have hF_int : MeasureTheory.Integrable (fun y ↦ g y * gaussianIntensityPdf σ (γ 0) y)
      MeasureTheory.volume := by
    refine ((hg_sq.add (integrable_gaussianIntensityPdf hσ (γ 0))).const_mul (1 / 2 : ℝ)).mono'
      (hg_meas.mul (continuous_gaussianIntensityPdf σ (γ 0)).aestronglyMeasurable)
      (MeasureTheory.ae_of_all _ fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (gaussianIntensityPdf_nonneg _ _ _), Real.norm_eq_abs]
    have hamgm : |g y| ≤ (1 / 2 : ℝ) * ((g y) ^ 2 + 1) := by
      nlinarith [sq_nonneg (|g y| - 1), sq_abs (g y)]
    simpa using (mul_le_mul_of_nonneg_right hamgm (gaussianIntensityPdf_nonneg σ (γ 0) y)).trans_eq
      (by ring)
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' 0) MeasureTheory.volume :=
    hg_meas.mul (Continuous.aestronglyMeasurable ((show Continuous
      (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ n : Fin N, (y n - γ 0 n) * γ' 0 n / σ ^ 2) by
      fun_prop).mul (continuous_gaussianIntensityPdf σ (γ 0))))
  have h_bound : ∀ᵐ y ∂MeasureTheory.volume, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖F' t y‖ ≤ |g y| * b y * gaussianIntensityPdf σ (γ 0) y := by
    refine MeasureTheory.ae_of_all _ fun y t ht ↦ ?_
    have hD_le : ‖γ t - γ 0‖ ≤ D := ht₁ (Metric.ball_subset_closedBall ht)
    have hK_le : ‖γ' t‖ ≤ K := ht₂ (Metric.ball_subset_closedBall ht)
    have hcs1 : |∑ n : Fin N, (y n - γ t n) * γ' t n| ≤ ‖y - γ t‖ * ‖γ' t‖ := by
      rw [show ∑ n : Fin N, (y n - γ t n) * γ' t n = ⟪y - γ t, γ' t⟫_ℝ by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]]
      exact abs_real_inner_le_norm (y - γ t) (γ' t)
    have htri : ‖y - γ t‖ ≤ ‖y - γ 0‖ + D := by
      calc ‖y - γ t‖ = ‖(y - γ 0) - (γ t - γ 0)‖ := by abel_nf
        _ ≤ ‖y - γ 0‖ + ‖γ t - γ 0‖ := norm_sub_le _ _
        _ ≤ ‖y - γ 0‖ + D := add_le_add_right hD_le _
    have hscore : |∑ n : Fin N, (y n - γ t n) * γ' t n / σ ^ 2| ≤ K / σ ^ 2 * (‖y - γ 0‖ + D) := by
      rw [← Finset.sum_div, abs_div, abs_of_pos (sq_pos_of_pos hσ)]
      calc |∑ n : Fin N, (y n - γ t n) * γ' t n| / σ ^ 2
          ≤ (‖y - γ t‖ * ‖γ' t‖) / σ ^ 2 := div_le_div_of_nonneg_right hcs1 (sq_nonneg σ)
        _ ≤ ((‖y - γ 0‖ + D) * K) / σ ^ 2 := div_le_div_of_nonneg_right
            (mul_le_mul htri hK_le (norm_nonneg _) (by positivity)) (sq_nonneg σ)
        _ = K / σ ^ 2 * (‖y - γ 0‖ + D) := by ring
    have hpdf_ratio : gaussianIntensityPdf σ (γ t) y ≤
        Real.exp (D / σ ^ 2 * ‖y - γ 0‖) * gaussianIntensityPdf σ (γ 0) y := by
      rw [gaussianIntensityPdf_def, gaussianIntensityPdf_def]
      have hquad : -‖y - γ t‖ ^ 2 / (2 * σ ^ 2) ≤
          D / σ ^ 2 * ‖y - γ 0‖ + (-‖y - γ 0‖ ^ 2 / (2 * σ ^ 2)) := by
        have hdiff : ‖y - γ 0‖ ^ 2 - ‖y - γ t‖ ^ 2 =
            2 * ⟪y - γ 0, γ t - γ 0⟫_ℝ - ‖γ t - γ 0‖ ^ 2 := by
          rw [show y - γ t = (y - γ 0) - (γ t - γ 0) by abel, norm_sub_sq_real (y - γ 0)]; ring
        have hcs2 : ⟪y - γ 0, γ t - γ 0⟫_ℝ ≤ ‖y - γ 0‖ * D :=
          (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hD_le (norm_nonneg _))
        have hdiv := div_le_div_of_nonneg_right (show ‖y - γ 0‖ ^ 2 - ‖y - γ t‖ ^ 2 ≤
            2 * (‖y - γ 0‖ * D) by linarith [sq_nonneg ‖γ t - γ 0‖])
          (by positivity : 0 ≤ 2 * σ ^ 2)
        rw [show (‖y - γ 0‖ ^ 2 - ‖y - γ t‖ ^ 2) / (2 * σ ^ 2) =
          -‖y - γ t‖ ^ 2 / (2 * σ ^ 2) - (-‖y - γ 0‖ ^ 2 / (2 * σ ^ 2)) by ring,
          show 2 * (‖y - γ 0‖ * D) / (2 * σ ^ 2) = D / σ ^ 2 * ‖y - γ 0‖ by field_simp [hσ.ne']]
          at hdiv
        linarith
      have hexp := Real.exp_le_exp.mpr hquad; rw [Real.exp_add] at hexp
      calc (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) * Real.exp (-‖y - γ t‖ ^ 2 / (2 * σ ^ 2))
          ≤ (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2) *
              (Real.exp (D / σ ^ 2 * ‖y - γ 0‖) * Real.exp (-‖y - γ 0‖ ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (by positivity) _)
        _ = _ := by ring
    dsimp [F', b]; rw [abs_mul, abs_mul, abs_of_nonneg (gaussianIntensityPdf_nonneg _ _ _),
      mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hscore hpdf_ratio
      (gaussianIntensityPdf_nonneg _ _ _) (by positivity)).trans_eq (by ring)) (abs_nonneg _)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) (Filter.Eventually.of_forall fun t ↦
      hg_meas.mul (continuous_gaussianIntensityPdf σ (γ t)).aestronglyMeasurable)
    hF_int hF'_meas h_bound hbound_int (MeasureTheory.ae_of_all _ fun y t _ ↦
      (hasDerivAt_gaussianIntensityPdf_curve hσ γ γ' hγ_deriv y t).const_mul (g y))).2
  refine hmain.congr_deriv (MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun y ↦ ?_))
  dsimp [F']; congr 1
  exact (hasDerivAt_gaussianIntensityPdf_curve hσ γ γ' hγ_deriv y 0).deriv.symm

/-- Differentiation under the integral sign for `realIntensityPdf`. -/
theorem hasDerivAt_integral_realIntensityPdf {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ : EuclideanSpace ℝ (Fin M))
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hg_sq : MeasureTheory.Integrable
      (fun y ↦ (g y) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume) (i : Fin M) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y, g y * realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)
      (∫ y, g y * deriv
        (fun t : ℝ ↦ realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y) 0) 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun t ↦ intensityMap Φ (θ + t • EuclideanSpace.single i 1)
  let γ' : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
    WithLp.toLp 2 fun n ↦ 2 * ⟪Φ n, θ + t • EuclideanSpace.single i 1⟫_ℝ * Φ n i
  simpa [γ, realIntensityPdf_def] using hasDerivAt_integral_gaussianIntensityPdf hσ γ γ'
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ by
      simp only [intensityMap_apply]; fun_prop))
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ by fun_prop))
    (fun n t ↦ hasDerivAt_intensityMap_real Φ θ i n t) g hg_meas
    (by simpa [γ, realIntensityPdf_def] using hg_sq)

/-- Differentiation under the integral sign for `complexIntensityPdf`. -/
theorem hasDerivAt_integral_complexIntensityPdf {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hg_sq : MeasureTheory.Integrable
      (fun y ↦ (g y) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume) (i : Fin (2 * M)) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y, g y * complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)
      (∫ y, g y * deriv
        (fun t : ℝ ↦ complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y) 0) 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun t ↦ intensityMap Φ ((realImagStack M).symm (θ + t • EuclideanSpace.single i 1))
  let γ' : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ WithLp.toLp 2 fun n ↦
    2 * realImagStack M (⟪Φ n,
      (realImagStack M).symm (θ + t • EuclideanSpace.single i 1)⟫_ℂ • Φ n) i
  have hcurv : Continuous fun t : ℝ ↦ (realImagStack M).symm (θ + t • EuclideanSpace.single i 1) :=
    (realImagStack M).symm.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hγ_cont : Continuous γ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ by
    simp only [intensityMap_apply]
    exact ((Continuous.inner (𝕜 := ℂ)
      (continuous_const : Continuous fun _ : ℝ ↦ Φ n) hcurv).norm).pow 2)
  have hγ'_cont : Continuous γ' := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ by
    change Continuous fun t : ℝ ↦ 2 * (EuclideanSpace.proj i) ((realImagStack M)
      (⟪Φ n, (realImagStack M).symm (θ + t • EuclideanSpace.single i 1)⟫_ℂ • Φ n))
    exact Continuous.const_mul ((EuclideanSpace.proj i).continuous.comp
      ((realImagStack M).continuous.comp ((Continuous.inner (𝕜 := ℂ)
        (continuous_const : Continuous fun _ : ℝ ↦ Φ n) hcurv).smul
        (continuous_const : Continuous fun _ : ℝ ↦ Φ n)))) 2)
  simpa [γ, complexIntensityPdf_def] using hasDerivAt_integral_gaussianIntensityPdf hσ γ γ' hγ_cont
    hγ'_cont (fun n t ↦ hasDerivAt_intensityMap_complex Φ θ i n t) g hg_meas
    (by simpa [γ, complexIntensityPdf_def] using hg_sq)

end DifferentiationUnderIntegral

/-! ### Entire-Function Ray-Unbiasedness Impossibility -/

section RayUnbiasednessImpossibility

/-- No measurable function `g` with a finite second moment under a fixed Gaussian density
`gaussianIntensityPdf σ μ₁` satisfies
`∫ y, g y * gaussianIntensityPdf σ ((t ^ 2) • μ₀) y = c * t` for `c ≠ 0` over a nonempty open
interval `(a, b)`, because the integral extends analytically in `r ∈ ℂ` to an entire function `F`,
forcing `w ↦ F (w ^ 2) - c * w` to vanish identically and contradicting
`F (1 ^ 2) = F ((-1) ^ 2)`. -/
theorem not_exists_ray_unbiased_of_integrable_sq {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ₀ μ₁ : EuclideanSpace ℝ (Fin N)) (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hg_sq : MeasureTheory.Integrable
      (fun y ↦ (g y) ^ 2 * gaussianIntensityPdf σ μ₁ y) MeasureTheory.volume)
    {c a b : ℝ} (hc : c ≠ 0) (hab : a < b)
    (hunbiased : ∀ t ∈ Set.Ioo a b,
      ∫ y, g y * gaussianIntensityPdf σ ((t ^ 2) • μ₀) y = c * t) : False := by
  let pre : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(N : ℝ) / 2)
  let Q : ℂ → EuclideanSpace ℝ (Fin N) → ℂ := fun z y ↦
    (pre : ℂ) * Complex.exp (-(((‖y‖ ^ 2 : ℝ) : ℂ) - 2 * z * (⟪y, μ₀⟫_ℝ : ℂ) +
      z ^ 2 * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)) / ((2 * σ ^ 2 : ℝ) : ℂ))
  let Q' : ℂ → EuclideanSpace ℝ (Fin N) → ℂ := fun z y ↦
    (((⟪y, μ₀⟫_ℝ : ℂ) - z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)) / ((σ ^ 2 : ℝ) : ℂ)) * Q z y
  let F : ℂ → ℂ := fun z ↦ ∫ y, (g y : ℂ) * Q z y
  have hQ_real : ∀ (r : ℝ) (y : EuclideanSpace ℝ (Fin N)),
      Q (r : ℂ) y = (gaussianIntensityPdf σ (r • μ₀) y : ℂ) := by
    intro r y
    have hnorm : ‖y - r • μ₀‖ ^ 2 = ‖y‖ ^ 2 - 2 * r * ⟪y, μ₀⟫_ℝ + r ^ 2 * ‖μ₀‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    dsimp [Q, pre]
    rw [gaussianIntensityPdf_def, hnorm]; push_cast; congr 2
  have hQ_deriv : ∀ (z : ℂ) (y : EuclideanSpace ℝ (Fin N)),
      HasDerivAt (fun w ↦ Q w y) (Q' z y) z := by
    intro z y
    have h1 : HasDerivAt
        (fun w : ℂ ↦ (((‖y‖ ^ 2 : ℝ) : ℂ) - 2 * w * (⟪y, μ₀⟫_ℝ : ℂ) +
          w ^ 2 * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)))
        (-2 * (⟪y, μ₀⟫_ℝ : ℂ) + 2 * z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)) z := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ 2 * w * (⟪y, μ₀⟫_ℝ : ℂ))
          (2 * 1 * (⟪y, μ₀⟫_ℝ : ℂ)) z :=
        ((hasDerivAt_id z).const_mul 2).mul_const _
      have hd2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 * ((‖μ₀‖ ^ 2 : ℝ) : ℂ))
          (((2 : ℕ) * z ^ 1) * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)) z :=
        (hasDerivAt_pow 2 z).mul_const _
      convert (hd1.const_sub (((‖y‖ ^ 2 : ℝ) : ℂ))).add hd2 using 1
      simp only [Nat.cast_ofNat, pow_one, mul_one]; ring
    have h2 : HasDerivAt
        (fun w : ℂ ↦ -(((‖y‖ ^ 2 : ℝ) : ℂ) - 2 * w * (⟪y, μ₀⟫_ℝ : ℂ) +
          w ^ 2 * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)) / ((2 * σ ^ 2 : ℝ) : ℂ))
        (((⟪y, μ₀⟫_ℝ : ℂ) - z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)) / ((σ ^ 2 : ℝ) : ℂ)) z := by
      convert h1.neg.div_const ((2 * σ ^ 2 : ℝ) : ℂ) using 1
      have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
      push_cast; field_simp [hσc]; ring
    dsimp [Q, Q']
    convert h2.cexp.const_mul (pre : ℂ) using 1; ring
  have hQ_cont : ∀ z : ℂ, Continuous (fun y ↦ Q z y) := fun z ↦ by
    dsimp [Q]
    have hnorm_c : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖y‖) := continuous_norm
    have hinn_c : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪y, μ₀⟫_ℝ) :=
      Continuous.inner continuous_id continuous_const
    refine Continuous.const_mul (Complex.continuous_exp.comp ?_) _
    exact (((Complex.continuous_ofReal.comp (hnorm_c.pow 2)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp hinn_c))).add
        continuous_const).neg.div_const _
  have hQ'_cont : ∀ z : ℂ, Continuous (fun y ↦ Q' z y) := fun z ↦ by
    dsimp [Q']
    have hinn_c : Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦ ⟪y, μ₀⟫_ℝ) :=
      Continuous.inner continuous_id continuous_const
    exact (((Complex.continuous_ofReal.comp hinn_c).sub continuous_const).div_const _).mul
      (hQ_cont z)
  have hF_diff : Differentiable ℂ F := by
    intro z₀
    let σ' := Real.sqrt 2 * σ
    have hσ' : 0 < σ' := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ
    have hσ'sq : σ' ^ 2 = 2 * σ ^ 2 := by dsimp [σ']; rw [mul_pow, Real.sq_sqrt zero_le_two]
    let R := ‖z₀‖ + 1
    let A := 4 * R * ‖μ₀‖ + 2 * ‖μ₁‖
    let B := 2 * R ^ 2 * ‖μ₀‖ ^ 2 + ‖μ₁‖ ^ 2
    let E₀ := (A ^ 2 / 2 + B) / (2 * σ ^ 2)
    let C₀ := Real.exp E₀ * pre * (2 * Real.pi * σ' ^ 2) ^ ((N : ℝ) / 2)
    let C₂ := ((2 * ‖μ₀‖ ^ 2 + 2 * R ^ 2 * ‖μ₀‖ ^ 4) / σ ^ 4) * C₀
    have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀, pre]; positivity
    have hC₂_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
    have hQ_sq_bound : ∀ z ∈ Metric.ball z₀ 1, ∀ y : EuclideanSpace ℝ (Fin N),
        ‖Q z y‖ ^ 2 ≤ C₀ * gaussianIntensityPdf σ' 0 y * gaussianIntensityPdf σ μ₁ y := by
      intro z hz y
      have hz_norm : ‖z‖ ≤ R := by
        have hdist : ‖z - z₀‖ ≤ 1 :=
          (dist_eq_norm z z₀).symm.trans_le (Metric.mem_ball.mp hz).le
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ R := by dsimp [R]; linarith [hdist]
      let w : ℂ := -(((‖y‖ ^ 2 : ℝ) : ℂ) - 2 * z * (⟪y, μ₀⟫_ℝ : ℂ) +
        z ^ 2 * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)) / ((2 * σ ^ 2 : ℝ) : ℂ)
      have hw_re : w.re =
          -(‖y‖ ^ 2 - 2 * z.re * ⟪y, μ₀⟫_ℝ + (z ^ 2).re * ‖μ₀‖ ^ 2) / (2 * σ ^ 2) := by
        dsimp [w]
        rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im]
        simp only [Complex.neg_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      have hre1 : z.re * ⟪y, μ₀⟫_ℝ ≤ R * ‖μ₀‖ * ‖y‖ := by
        calc z.re * ⟪y, μ₀⟫_ℝ ≤ |z.re * ⟪y, μ₀⟫_ℝ| := le_abs_self _
          _ = |z.re| * |⟪y, μ₀⟫_ℝ| := abs_mul _ _
          _ ≤ ‖z‖ * (‖y‖ * ‖μ₀‖) :=
              mul_le_mul (Complex.abs_re_le_norm z) (abs_real_inner_le_norm y μ₀)
                (abs_nonneg _) (norm_nonneg _)
          _ ≤ R * (‖y‖ * ‖μ₀‖) :=
              mul_le_mul_of_nonneg_right hz_norm (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = R * ‖μ₀‖ * ‖y‖ := by ring
      have hre2 : -(z ^ 2).re * ‖μ₀‖ ^ 2 ≤ R ^ 2 * ‖μ₀‖ ^ 2 := by
        have hle : -(z ^ 2).re ≤ R ^ 2 := by
          calc -(z ^ 2).re ≤ |(z ^ 2).re| := neg_le_abs _
            _ ≤ ‖z ^ 2‖ := Complex.abs_re_le_norm _
            _ = ‖z‖ ^ 2 := norm_pow z 2
            _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_norm 2
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      have hyμ₁ : ‖y - μ₁‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * ‖μ₁‖ * ‖y‖ + ‖μ₁‖ ^ 2 := by
        rw [norm_sub_sq_real]
        have hcs : -⟪y, μ₁⟫_ℝ ≤ ‖y‖ * ‖μ₁‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm y μ₁)
        linarith
      have hexp_ineq : 2 * w.re ≤
          E₀ + (-‖y‖ ^ 2 / (4 * σ ^ 2)) + (-‖y - μ₁‖ ^ 2 / (2 * σ ^ 2)) := by
        have hnum1 : -(‖y‖ ^ 2 - 2 * z.re * ⟪y, μ₀⟫_ℝ + (z ^ 2).re * ‖μ₀‖ ^ 2) ≤
            -‖y‖ ^ 2 + 2 * R * ‖μ₀‖ * ‖y‖ + R ^ 2 * ‖μ₀‖ ^ 2 := by linarith
        have hnum2 : 2 * -(‖y‖ ^ 2 - 2 * z.re * ⟪y, μ₀⟫_ℝ + (z ^ 2).re * ‖μ₀‖ ^ 2) +
            ‖y - μ₁‖ ^ 2 ≤ -‖y‖ ^ 2 + A * ‖y‖ + B := by
          dsimp [A, B]; linarith
        have hcomp : -‖y‖ ^ 2 + A * ‖y‖ + B ≤ -‖y‖ ^ 2 / 2 + (A ^ 2 / 2 + B) := by
          nlinarith [sq_nonneg (‖y‖ - A)]
        rw [hw_re, show 2 * (-(‖y‖ ^ 2 - 2 * z.re * ⟪y, μ₀⟫_ℝ + (z ^ 2).re * ‖μ₀‖ ^ 2) /
            (2 * σ ^ 2)) =
            (2 * -(‖y‖ ^ 2 - 2 * z.re * ⟪y, μ₀⟫_ℝ + (z ^ 2).re * ‖μ₀‖ ^ 2)) / (2 * σ ^ 2) by
              ring]
        refine (div_le_div_of_nonneg_right (show
            2 * -(‖y‖ ^ 2 - 2 * z.re * ⟪y, μ₀⟫_ℝ + (z ^ 2).re * ‖μ₀‖ ^ 2) ≤
              (A ^ 2 / 2 + B) + (-‖y‖ ^ 2 / 2) - ‖y - μ₁‖ ^ 2 by linarith [hnum2, hcomp])
          (by positivity)).trans_eq ?_
        dsimp [E₀]; ring
      have hnormQ : ‖Q z y‖ = pre * Real.exp w.re := by
        dsimp [Q]; change ‖(pre : ℂ) * Complex.exp w‖ = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
          Complex.norm_exp]
      have hprod : (2 * Real.pi * σ' ^ 2) ^ ((N : ℝ) / 2) *
          (2 * Real.pi * σ' ^ 2) ^ (-(N : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), show (N : ℝ) / 2 + (-(N : ℝ) / 2) = 0 by ring,
          Real.rpow_zero]
      have hexp := Real.exp_le_exp.mpr hexp_ineq
      rw [Real.exp_add, Real.exp_add] at hexp
      calc ‖Q z y‖ ^ 2 = pre ^ 2 * Real.exp (2 * w.re) := by
            rw [hnormQ, mul_pow, ← Real.exp_nat_mul]; push_cast; ring
        _ ≤ pre ^ 2 * (Real.exp E₀ * Real.exp (-‖y‖ ^ 2 / (4 * σ ^ 2)) *
              Real.exp (-‖y - μ₁‖ ^ 2 / (2 * σ ^ 2))) :=
            mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
        _ = C₀ * gaussianIntensityPdf σ' 0 y * gaussianIntensityPdf σ μ₁ y := by
            rw [gaussianIntensityPdf_def, gaussianIntensityPdf_def, sub_zero,
              show -‖y‖ ^ 2 / (2 * σ' ^ 2) = -‖y‖ ^ 2 / (4 * σ ^ 2) by rw [hσ'sq]; ring]
            calc pre ^ 2 * (Real.exp E₀ * Real.exp (-‖y‖ ^ 2 / (4 * σ ^ 2)) *
                  Real.exp (-‖y - μ₁‖ ^ 2 / (2 * σ ^ 2)))
                = Real.exp E₀ * pre * 1 * Real.exp (-‖y‖ ^ 2 / (4 * σ ^ 2)) *
                    (pre * Real.exp (-‖y - μ₁‖ ^ 2 / (2 * σ ^ 2))) := by ring
              _ = _ := by rw [← hprod]; dsimp [C₀, pre]; ring
    have hamgm : ∀ (a X Y : ℝ), 0 ≤ X → 0 ≤ Y → a ^ 2 ≤ X * Y → a ≤ (1 / 2 : ℝ) * (X + Y) := by
      intro a X Y hX hY ha
      have h4 : (2 * a) ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
      linarith [le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg hX hY) h4]
    have hg_cmplx : MeasureTheory.AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin N) ↦ (g y : ℂ)) MeasureTheory.volume :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas
    have hF_meas : ∀ᶠ z in 𝓝 z₀,
        MeasureTheory.AEStronglyMeasurable (fun y ↦ (g y : ℂ) * Q z y) MeasureTheory.volume :=
      Filter.Eventually.of_forall fun z ↦ hg_cmplx.mul (hQ_cont z).aestronglyMeasurable
    have hF_int : MeasureTheory.Integrable (fun y ↦ (g y : ℂ) * Q z₀ y) MeasureTheory.volume := by
      have hdom_int : MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
          (1 / 2 : ℝ) * ((g y) ^ 2 * gaussianIntensityPdf σ μ₁ y +
            C₀ * gaussianIntensityPdf σ' 0 y)) MeasureTheory.volume :=
        (hg_sq.add ((integrable_gaussianIntensityPdf hσ' 0).const_mul C₀)).const_mul _
      refine hdom_int.mono' (hg_cmplx.mul (hQ_cont z₀).aestronglyMeasurable)
        (MeasureTheory.ae_of_all _ fun y ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine hamgm (|g y| * ‖Q z₀ y‖) ((g y) ^ 2 * gaussianIntensityPdf σ μ₁ y)
        (C₀ * gaussianIntensityPdf σ' 0 y)
        (mul_nonneg (sq_nonneg _) (gaussianIntensityPdf_nonneg _ _ _))
        (mul_nonneg hC₀_nn (gaussianIntensityPdf_nonneg _ _ _)) ?_
      have hq := hQ_sq_bound z₀ (Metric.mem_ball_self zero_lt_one) y
      rw [mul_pow, sq_abs]
      calc (g y) ^ 2 * ‖Q z₀ y‖ ^ 2
          ≤ (g y) ^ 2 * (C₀ * gaussianIntensityPdf σ' 0 y * gaussianIntensityPdf σ μ₁ y) :=
            mul_le_mul_of_nonneg_left hq (sq_nonneg _)
        _ = ((g y) ^ 2 * gaussianIntensityPdf σ μ₁ y) * (C₀ * gaussianIntensityPdf σ' 0 y) := by
            ring
    have hF'_meas : MeasureTheory.AEStronglyMeasurable
        (fun y ↦ (g y : ℂ) * Q' z₀ y) MeasureTheory.volume :=
      hg_cmplx.mul (hQ'_cont z₀).aestronglyMeasurable
    let bound : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
      (1 / 2 : ℝ) * ((g y) ^ 2 * gaussianIntensityPdf σ μ₁ y +
        C₂ * (‖y‖ ^ 2 + 1) * gaussianIntensityPdf σ' 0 y)
    have hbound_int : MeasureTheory.Integrable bound MeasureTheory.volume := by
      have htail : MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
          C₂ * (‖y‖ ^ 2 + 1) * gaussianIntensityPdf σ' 0 y) MeasureTheory.volume :=
        (((integrable_norm_sub_sq_mul_gaussianIntensityPdf hσ' 0).add
          (integrable_gaussianIntensityPdf hσ' 0)).const_mul C₂).congr
          (MeasureTheory.ae_of_all _ fun y ↦ by dsimp; rw [sub_zero]; ring)
      exact (hg_sq.add htail).const_mul (1 / 2 : ℝ)
    have h_bound : ∀ᵐ y ∂MeasureTheory.volume, ∀ z ∈ Metric.ball z₀ 1,
        ‖(g y : ℂ) * Q' z y‖ ≤ bound y := by
      refine MeasureTheory.ae_of_all _ fun y z hz ↦ ?_
      have hz_norm : ‖z‖ ≤ R := by
        have hdist : ‖z - z₀‖ ≤ 1 :=
          (dist_eq_norm z z₀).symm.trans_le (Metric.mem_ball.mp hz).le
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ R := by dsimp [R]; linarith [hdist]
      have hnum_norm : ‖(⟪y, μ₀⟫_ℝ : ℂ) - z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)‖ ≤
          ‖y‖ * ‖μ₀‖ + R * ‖μ₀‖ ^ 2 := by
        calc ‖(⟪y, μ₀⟫_ℝ : ℂ) - z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)‖
            ≤ ‖(⟪y, μ₀⟫_ℝ : ℂ)‖ + ‖z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
          _ = |⟪y, μ₀⟫_ℝ| + ‖z‖ * ‖μ₀‖ ^ 2 := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_of_nonneg (sq_nonneg _)]
          _ ≤ ‖y‖ * ‖μ₀‖ + R * ‖μ₀‖ ^ 2 :=
              add_le_add (abs_real_inner_le_norm y μ₀)
                (mul_le_mul_of_nonneg_right hz_norm (sq_nonneg _))
      have hnum_sq : ‖(⟪y, μ₀⟫_ℝ : ℂ) - z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤
          (2 * ‖μ₀‖ ^ 2 + 2 * R ^ 2 * ‖μ₀‖ ^ 4) * (‖y‖ ^ 2 + 1) := by
        have hsq1 : ‖(⟪y, μ₀⟫_ℝ : ℂ) - z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤
            (‖y‖ * ‖μ₀‖ + R * ‖μ₀‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnum_norm 2
        have hsq2 : (‖y‖ * ‖μ₀‖ + R * ‖μ₀‖ ^ 2) ^ 2 ≤
            2 * (‖μ₀‖ ^ 2 * ‖y‖ ^ 2 + R ^ 2 * ‖μ₀‖ ^ 4) := by
          nlinarith [sq_nonneg (‖y‖ * ‖μ₀‖ - R * ‖μ₀‖ ^ 2)]
        have hsq3 : 2 * (‖μ₀‖ ^ 2 * ‖y‖ ^ 2 + R ^ 2 * ‖μ₀‖ ^ 4) ≤
            (2 * ‖μ₀‖ ^ 2 + 2 * R ^ 2 * ‖μ₀‖ ^ 4) * (‖y‖ ^ 2 + 1) := by
          linarith [show 0 ≤ 2 * ‖μ₀‖ ^ 2 + 2 * R ^ 2 * ‖μ₀‖ ^ 4 * ‖y‖ ^ 2 by positivity]
        exact hsq1.trans (hsq2.trans hsq3)
      have hQ'_norm : ‖Q' z y‖ =
          ‖(⟪y, μ₀⟫_ℝ : ℂ) - z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)‖ / σ ^ 2 * ‖Q z y‖ := by
        dsimp [Q']
        rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hQ'_sq : ‖Q' z y‖ ^ 2 ≤
          (C₂ * (‖y‖ ^ 2 + 1) * gaussianIntensityPdf σ' 0 y) * gaussianIntensityPdf σ μ₁ y := by
        rw [hQ'_norm, mul_pow, div_pow, show (σ ^ 2) ^ 2 = σ ^ 4 by ring]
        have hq := hQ_sq_bound z hz y
        calc (‖(⟪y, μ₀⟫_ℝ : ℂ) - z * ((‖μ₀‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 / σ ^ 4) * ‖Q z y‖ ^ 2
            ≤ ((2 * ‖μ₀‖ ^ 2 + 2 * R ^ 2 * ‖μ₀‖ ^ 4) * (‖y‖ ^ 2 + 1) / σ ^ 4) *
                (C₀ * gaussianIntensityPdf σ' 0 y * gaussianIntensityPdf σ μ₁ y) :=
              mul_le_mul (div_le_div_of_nonneg_right hnum_sq (by positivity)) hq (sq_nonneg _)
                (by positivity)
          _ = (C₂ * (‖y‖ ^ 2 + 1) * gaussianIntensityPdf σ' 0 y) *
                gaussianIntensityPdf σ μ₁ y := by dsimp [C₂]; ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine hamgm (|g y| * ‖Q' z y‖) ((g y) ^ 2 * gaussianIntensityPdf σ μ₁ y)
        (C₂ * (‖y‖ ^ 2 + 1) * gaussianIntensityPdf σ' 0 y)
        (mul_nonneg (sq_nonneg _) (gaussianIntensityPdf_nonneg _ _ _))
        (mul_nonneg (mul_nonneg hC₂_nn (by positivity)) (gaussianIntensityPdf_nonneg _ _ _)) ?_
      rw [mul_pow, sq_abs]
      calc (g y) ^ 2 * ‖Q' z y‖ ^ 2
          ≤ (g y) ^ 2 * ((C₂ * (‖y‖ ^ 2 + 1) * gaussianIntensityPdf σ' 0 y) *
              gaussianIntensityPdf σ μ₁ y) := mul_le_mul_of_nonneg_left hQ'_sq (sq_nonneg _)
        _ = ((g y) ^ 2 * gaussianIntensityPdf σ μ₁ y) *
              (C₂ * (‖y‖ ^ 2 + 1) * gaussianIntensityPdf σ' 0 y) := by ring
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int
      (MeasureTheory.ae_of_all _ fun y z _ ↦
        (hQ_deriv z y).const_mul (g y : ℂ))).2).differentiableAt
  let H : ℂ → ℂ := fun w ↦ F (w ^ 2) - (c : ℂ) * w
  have hH_diff : Differentiable ℂ H :=
    (hF_diff.comp (differentiable_id.pow 2)).sub (differentiable_id.const_mul (c : ℂ))
  have hH_ana : AnalyticOnNhd ℂ H Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr hH_diff
  have hH_real : ∀ t ∈ Set.Ioo a b, H (t : ℂ) = 0 := by
    intro t ht
    have hF_val : F ((t : ℂ) ^ 2) = ((c * t : ℝ) : ℂ) := by
      dsimp [F]
      rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring]
      simp_rw [hQ_real (t ^ 2)]
      rw [show (fun y : EuclideanSpace ℝ (Fin N) ↦
          (g y : ℂ) * (gaussianIntensityPdf σ ((t ^ 2) • μ₀) y : ℂ)) =
          fun y ↦ ((g y * gaussianIntensityPdf σ ((t ^ 2) • μ₀) y : ℝ) : ℂ) from
          funext fun y ↦ by push_cast; ring,
        integral_complex_ofReal, hunbiased t ht]
    dsimp [H]; rw [hF_val]; push_cast; ring
  let t₀ : ℝ := (a + b) / 2
  have ht₀_lt : t₀ < b := by dsimp [t₀]; linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (t₀ : ℂ), H w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let δ : ℝ := min ((b - t₀) / 2) (r / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_lt_b : δ < b - t₀ := (min_le_left _ _).trans_lt (by linarith)
    have hδ_lt_r : δ < r := (min_le_right _ _).trans_lt (by linarith)
    let t' : ℝ := t₀ + δ
    have ht'_mem : t' ∈ Set.Ioo a b := ⟨by dsimp [t', t₀]; linarith, by dsimp [t']; linarith⟩
    have ht'_ball : (t' : ℂ) ∈ Metric.ball (t₀ : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by dsimp [t']; linarith)]
      simpa [t'] using hδ_lt_r
    have ht'_ne : (t' : ℂ) ≠ (t₀ : ℂ) := by
      intro heq
      have : t' = t₀ := Complex.ofReal_injective heq
      dsimp [t'] at this; linarith
    exact ⟨(t' : ℂ), hrU ⟨ht'_ball, ht'_ne⟩, hH_real t' ht'_mem⟩
  have hH_zero : Set.EqOn H 0 Set.univ :=
    hH_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ _) hfreq
  have h1 : F ((1 : ℂ) ^ 2) = (c : ℂ) := by
    have h := hH_zero (Set.mem_univ (1 : ℂ))
    dsimp [H] at h; rw [sub_eq_zero] at h; simpa using h
  have hm1 : F ((-1 : ℂ) ^ 2) = -(c : ℂ) := by
    have h := hH_zero (Set.mem_univ (-1 : ℂ))
    dsimp [H] at h; rw [sub_eq_zero] at h; simpa using h
  have hsq : F ((1 : ℂ) ^ 2) = F ((-1 : ℂ) ^ 2) := by norm_num
  have hcc : (c : ℂ) = 0 := by linear_combination (h1.symm.trans (hsq.trans hm1)) / 2
  exact hc (Complex.ofReal_eq_zero.mp hcc)

end RayUnbiasednessImpossibility

end Papers.arxiv_1302_4618

end
