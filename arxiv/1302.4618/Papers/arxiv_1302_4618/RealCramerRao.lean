module

public import Papers.arxiv_1302_4618.GaussianScore
public import Papers.arxiv_1302_4618.Injectivity

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Real Phase-Retrieval Cramér–Rao Bound, Unbiasedness Impossibility, and Local Repair

Formalization of the real Fisher-information Cramér–Rao analysis for noisy phase retrieval
(`arXiv:1302.4618`, Section 3.2), proved under standard Lean axioms:

- Positive definiteness of `fisherInfoReal σ Φ θ` for all `θ ≠ 0` iff `intensityQuotientReal Φ` is
  injective (`posDef_fisherInfoReal_iff_injective`).
- Empirical covariance matrix `estimatorCovMatrix` and the abstract Cauchy–Schwarz Cramér–Rao
  machinery (`cramerRao_core`, `cramerRao_of_intensity_curve_hasDerivAt`,
  `cramerRao_of_intensity_curve`).
- Real sign-normalized domain `realNormalizedParamSet`, its interior characterization
  `mem_interior_realNormalizedParamSet_iff`, the coordinate-aligned domain `realSignAlignedSet`,
  and the real Cramér–Rao covariance and trace-MSE bounds.
- Exact unbiasedness impossibility
  (`not_exists_unbiased_real_estimator_with_finite_second_moment`,
  `not_exists_unbiased_real_estimator_on_normalizedSet`,
  `not_exists_unbiased_real_estimator_on_signAlignedSet`): because `intensityMap` is quadratic, no
  measurable estimator with finite second moment can be unbiased on any neighborhood of `θ₀ ≠ 0`.
- First-order local repair `IsLocallyFirstOrderUnbiasedReal`, the non-vacuous Cramér–Rao bounds
  (`posSemidef_estimatorCovReal_sub_fisherInfoReal_inv_of_locallyFirstOrderUnbiased`,
  `mse_ge_trace_fisherInfoReal_inv_of_locallyFirstOrderUnbiased`), and two non-vacuity witnesses:
  the equality-achieving affine score estimator (`affineScoreRealEst`,
  `exists_affineScoreRealEst_eq_cramer_rao`) and a bounded `realNormalizedParamSet`-valued
  estimator (`exists_bounded_realNormalized_locallyFirstOrderUnbiasedReal`).

## Main declarations

In `Papers.«arxiv-1302.4618»`:
* `dotProduct_fisherInfoReal_mulVec`, `posDef_fisherInfoReal_iff_injective`.
* `estimatorCovMatrix`, `integrable_mul_mul_pdf_of_sq`, `integrable_sub_sq_mul_pdf`,
  `cramerRao_core`, `cramerRao_of_intensity_curve_hasDerivAt`, `cramerRao_of_intensity_curve`.
* `realNormalizedParam`, `realNormalizedParamSet`, `mem_interior_realNormalizedParamSet_iff`,
  `IsUnbiasedRealEstimator`, `estimatorCovReal`, `IsLocallyFirstOrderUnbiasedReal`,
  `isLocallyFirstOrderUnbiasedReal_of_nhds`,
  `posSemidef_estimatorCovReal_sub_fisherInfoReal_inv_of_locallyFirstOrderUnbiased`,
  `posSemidef_estimatorCovReal_sub_inv_of_nhds`,
  `posSemidef_estimatorCovReal_sub_fisherInfoReal_inv`, `estimatorCovReal_trace`,
  `mse_ge_trace_fisherInfoReal_inv_of_locallyFirstOrderUnbiased`,
  `mse_ge_trace_fisherInfoReal_inv`, `realSignAlignedSet`, `realNormalizedParam_nonzero_remark`.
* `not_exists_unbiased_real_estimator_with_finite_second_moment`,
  `not_exists_unbiased_real_estimator_on_normalizedSet`,
  `not_exists_unbiased_real_estimator_on_signAlignedSet`.
* `affineScoreRealEst`, `exists_affineScoreRealEst_eq_cramer_rao`,
  `exists_bounded_realNormalized_locallyFirstOrderUnbiasedReal`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex`:
  Section 3.2 (L1319–1354, `\label{thm.real random stability}`).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix Topology NNReal

namespace Papers.arxiv_1302_4618

/-! ### Real Fisher Information Positive Definiteness -/

section RealFisherPosDef

/-- Quadratic form of the real Fisher information matrix:
`xᵀ J(θ) x = (4 / σ²) ∑ n, (⟪θ, Φ n⟫ * ⟪Φ n, x⟫)²`. -/
theorem dotProduct_fisherInfoReal_mulVec {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (θ : EuclideanSpace ℝ (Fin M)) (x : Fin M → ℝ) :
    x ⬝ᵥ (fisherInfoReal σ Φ θ *ᵥ x) =
      (4 / σ ^ 2) * ∑ n : Fin N, (⟪θ, Φ n⟫_ℝ * ⟪Φ n, WithLp.toLp 2 x⟫_ℝ) ^ 2 := by
  rw [fisherInfoReal_eq_four_div_sq_mul hσ, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  have hvec : (fisherPsiReal Φ θ)ᵀ *ᵥ x = fun n ↦ ⟪θ, Φ n⟫_ℝ * ⟪Φ n, WithLp.toLp 2 x⟫_ℝ := by
    ext n
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, fisherPsiReal_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [show x ᵥ* fisherPsiReal Φ θ = (fisherPsiReal Φ θ)ᵀ *ᵥ x from
    funext fun n ↦ by simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm], hvec]
  simp [dotProduct, sq]

/-- For `0 < σ`, `fisherInfoReal σ Φ θ` is positive definite at every nonzero `θ` iff
`intensityQuotientReal Φ` is injective. -/
theorem posDef_fisherInfoReal_iff_injective {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    (∀ θ : EuclideanSpace ℝ (Fin M), θ ≠ 0 → (fisherInfoReal σ Φ θ).PosDef) ↔
      Function.Injective (intensityQuotientReal Φ) := by
  rw [injective_intensityQuotientReal_iff_isComplementProperty, ← not_iff_not,
    not_isComplementProperty_iff]
  push Not
  constructor
  · rintro ⟨θ, hθ0, hnot⟩
    have hpsd : (fisherInfoReal σ Φ θ).PosSemidef := by
      rw [fisherInfoReal_eq_four_div_sq_mul hσ]
      exact (Matrix.posSemidef_self_mul_conjTranspose (fisherPsiReal Φ θ)).smul (by positivity)
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hnot
    have hnot' : ∃ x : Fin M → ℝ, x ≠ 0 ∧ ¬ 0 < star x ⬝ᵥ (fisherInfoReal σ Φ θ *ᵥ x) := by
      by_contra hall; push Not at hall; exact hnot ⟨hpsd.isHermitian, fun x hx ↦ hall x hx⟩
    rcases hnot' with ⟨x, hx0, hnonpos⟩
    have hzero : x ⬝ᵥ (fisherInfoReal σ Φ θ *ᵥ x) = 0 := by
      have hnn := hpsd.dotProduct_mulVec_nonneg x
      have hs : star x = x := rfl
      rw [hs] at hnonpos hnn; linarith
    rw [dotProduct_fisherInfoReal_mulVec hσ] at hzero
    have hsum0 : ∑ n : Fin N, (⟪θ, Φ n⟫_ℝ * ⟪Φ n, WithLp.toLp 2 x⟫_ℝ) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (by positivity)
    have hterm : ∀ n : Fin N, ⟪Φ n, θ⟫_ℝ * ⟪Φ n, WithLp.toLp 2 x⟫_ℝ = 0 := fun n ↦ by
      simpa [real_inner_comm] using sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ ↦ sq_nonneg _)).mp hsum0 n (Finset.mem_univ n))
    refine ⟨Finset.univ.filter (fun n : Fin N ↦ ⟪Φ n, θ⟫_ℝ = 0), θ, hθ0, WithLp.toLp 2 x,
      fun hv ↦ hx0 (by ext i; exact congrArg (fun u : EuclideanSpace ℝ (Fin M) ↦ u i) hv),
      fun n hn ↦ (Finset.mem_filter.mp hn).2, fun n hn ↦ ?_⟩
    rw [Finset.mem_compl, Finset.mem_filter, not_and] at hn
    exact (mul_eq_zero.mp (hterm n)).resolve_left (hn (Finset.mem_univ n))
  · rintro ⟨S, θ, hθ0, v, hv0, hSθ, hSv⟩
    refine ⟨θ, hθ0, fun hpd ↦ ?_⟩
    have hpos := hpd.dotProduct_mulVec_pos (fun h0 ↦ hv0 (by ext i; exact congrFun h0 i))
    have hstar : star v.ofLp = v.ofLp := rfl
    rw [hstar, dotProduct_fisherInfoReal_mulVec hσ] at hpos
    have hzero : ∑ n : Fin N, (⟪θ, Φ n⟫_ℝ * ⟪Φ n, WithLp.toLp 2 v.ofLp⟫_ℝ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        by_cases hn : n ∈ S
        · simp [show ⟪θ, Φ n⟫_ℝ = 0 by rw [real_inner_comm]; exact hSθ n hn]
        · simp [hSv n (Finset.mem_compl.mpr hn)]
    rw [hzero, mul_zero] at hpos; exact lt_irrefl 0 hpos

end RealFisherPosDef

/-! ### Covariance Matrix and Abstract Cramér–Rao Core -/

section AbstractCramerRao

/-- Empirical covariance matrix `C(est)_{ij} = ∫ (est(y)_i - θ_i)(est(y)_j - θ_j) p(y) dy`. -/
def estimatorCovMatrix {K N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (θ : EuclideanSpace ℝ (Fin K)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ ∫ y : EuclideanSpace ℝ (Fin N), (est y i - θ i) * (est y j - θ j) * p y

/-- Definitional unfolding of `estimatorCovMatrix`. -/
theorem estimatorCovMatrix_def {K N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K)) (θ : EuclideanSpace ℝ (Fin K)) :
    estimatorCovMatrix p est θ = Matrix.of fun i j ↦
      ∫ y : EuclideanSpace ℝ (Fin N), (est y i - θ i) * (est y j - θ j) * p y := by rfl

/-- Entrywise evaluation of `estimatorCovMatrix`. -/
@[simp, grind =] theorem estimatorCovMatrix_apply {K N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (θ : EuclideanSpace ℝ (Fin K)) (i j : Fin K) :
    estimatorCovMatrix p est θ i j =
      ∫ y : EuclideanSpace ℝ (Fin N), (est y i - θ i) * (est y j - θ j) * p y := by rfl

/-- Product `f y * g y * p y` is integrable when `f`, `g`, `p` are measurable, `0 ≤ p`, and
both `f² * p` and `g² * p` are integrable. -/
theorem integrable_mul_mul_pdf_of_sq {N : ℕ} (p f g : EuclideanSpace ℝ (Fin N) → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hp_meas : MeasureTheory.AEStronglyMeasurable p MeasureTheory.volume)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume)
    (hf_sq : MeasureTheory.Integrable (fun y ↦ (f y) ^ 2 * p y) MeasureTheory.volume)
    (hg_sq : MeasureTheory.Integrable (fun y ↦ (g y) ^ 2 * p y) MeasureTheory.volume) :
    MeasureTheory.Integrable (fun y ↦ f y * g y * p y) MeasureTheory.volume := by
  refine ((hf_sq.add hg_sq).const_mul (1 / 2 : ℝ)).mono' ((hf_meas.mul hg_meas).mul hp_meas)
    (MeasureTheory.ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (hp y), Real.norm_eq_abs, Real.norm_eq_abs]
  have hamgm : |f y| * |g y| ≤ (1 / 2 : ℝ) * ((f y) ^ 2 + (g y) ^ 2) := by
    nlinarith [sq_nonneg (|f y| - |g y|), sq_abs (f y), sq_abs (g y)]
  simpa using (mul_le_mul_of_nonneg_right hamgm (hp y)).trans_eq (by ring)

/-- Centered squared error `(est y k - θ k)² * p y` is integrable when `p` and `(est y k)² * p y`
are integrable. -/
theorem integrable_sub_sq_mul_pdf {K N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hp_meas : MeasureTheory.AEStronglyMeasurable p MeasureTheory.volume)
    (hp_int : MeasureTheory.Integrable p MeasureTheory.volume)
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (θ : EuclideanSpace ℝ (Fin K))
    (hest_sq : ∀ k, MeasureTheory.Integrable (fun y ↦ (est y k) ^ 2 * p y) MeasureTheory.volume)
    (k : Fin K) :
    MeasureTheory.Integrable (fun y ↦ (est y k - θ k) ^ 2 * p y) MeasureTheory.volume := by
  have hmul := integrable_mul_mul_pdf_of_sq p (fun y ↦ est y k) (fun _ ↦ 1) hp hp_meas
    ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable hest_meas)
    MeasureTheory.aestronglyMeasurable_const (hest_sq k) (by simpa using hp_int)
  rw [show (fun y ↦ (est y k - θ k) ^ 2 * p y) =
      fun y ↦ (est y k) ^ 2 * p y - (2 * θ k) * (est y k * 1 * p y) + (θ k) ^ 2 * p y from
    funext fun y ↦ by ring]
  exact ((hest_sq k).sub (hmul.const_mul (2 * θ k))).add (hp_int.const_mul ((θ k) ^ 2))

private lemma sum_mul_sq_mul_pdf {d N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (a : Fin d → ℝ) (f : Fin d → EuclideanSpace ℝ (Fin N) → ℝ) :
    (fun y ↦ (∑ i : Fin d, a i * f i y) ^ 2 * p y) =
      fun y ↦ ∑ i : Fin d, ∑ j : Fin d, (a i * a j) * (f i y * f j y * p y) := by
  ext y; rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_sum_mul_sq_mul_pdf {d N : ℕ} (p : EuclideanSpace ℝ (Fin N) → ℝ)
    (a : Fin d → ℝ) (f : Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (hint : ∀ i j, MeasureTheory.Integrable (fun y ↦ f i y * f j y * p y) MeasureTheory.volume) :
    a ⬝ᵥ (Matrix.of (fun i j ↦ ∫ y, f i y * f j y * p y) *ᵥ a) =
      ∫ y, (∑ i : Fin d, a i * f i y) ^ 2 * p y := by
  rw [sum_mul_sq_mul_pdf, MeasureTheory.integral_finsetSum _ fun i _ ↦
    MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _]
  simp_rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hint _ j).const_mul _,
    MeasureTheory.integral_const_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma weighted_l2_cauchy_schwarz {N : ℕ} (p u v : EuclideanSpace ℝ (Fin N) → ℝ)
    (hp : ∀ y, 0 ≤ p y)
    (hu2 : MeasureTheory.Integrable (fun y ↦ (u y) ^ 2 * p y) MeasureTheory.volume)
    (hv2 : MeasureTheory.Integrable (fun y ↦ (v y) ^ 2 * p y) MeasureTheory.volume)
    (huv : MeasureTheory.Integrable (fun y ↦ u y * v y * p y) MeasureTheory.volume) :
    (∫ y, u y * v y * p y) ^ 2 ≤ (∫ y, (u y) ^ 2 * p y) * (∫ y, (v y) ^ 2 * p y) := by
  let A := ∫ y, (u y) ^ 2 * p y
  let B := ∫ y, u y * v y * p y
  let C := ∫ y, (v y) ^ 2 * p y
  have hquad : ∀ t : ℝ, 0 ≤ C * t ^ 2 - 2 * B * t + A := fun t ↦ by
    let f₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ t ^ 2 * (v y ^ 2 * p y)
    let f₂ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ 2 * t * (u y * v y * p y)
    let f₃ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y ^ 2 * p y
    have hnn : 0 ≤ ∫ y, (t * v y - u y) ^ 2 * p y :=
      MeasureTheory.integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hp y)
    have hi1 : ∫ y, (f₁ y - f₂ y) + f₃ y = (∫ y, f₁ y - f₂ y) + ∫ y, f₃ y :=
      MeasureTheory.integral_add ((hv2.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))) hu2
    have hi2 : ∫ y, f₁ y - f₂ y = (∫ y, f₁ y) - ∫ y, f₂ y :=
      MeasureTheory.integral_sub (hv2.const_mul (t ^ 2)) (huv.const_mul (2 * t))
    rw [show (fun y ↦ (t * v y - u y) ^ 2 * p y) = fun y ↦ (f₁ y - f₂ y) + f₃ y from
        funext fun y ↦ by dsimp [f₁, f₂, f₃]; ring, hi1, hi2,
      MeasureTheory.integral_const_mul (t ^ 2), MeasureTheory.integral_const_mul (2 * t)] at hnn
    change 0 ≤ t ^ 2 * C - 2 * t * B + A at hnn; linarith
  by_cases hC : C = 0
  · have hB0 : B = 0 := by
      by_contra hB; have hq := hquad ((A + 1) / (2 * B))
      rw [hC, zero_mul, zero_sub,
        show 2 * B * ((A + 1) / (2 * B)) = A + 1 by field_simp [hB]] at hq; linarith
    change B ^ 2 ≤ A * C; rw [hB0, hC, mul_zero, zero_pow two_ne_zero]
  · have hC_pos : 0 < C := lt_of_le_of_ne
      (MeasureTheory.integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hp y)) (Ne.symm hC)
    have hq := hquad (B / C)
    rw [show C * (B / C) ^ 2 - 2 * B * (B / C) + A = (A * C - B ^ 2) / C by field_simp [hC]; ring,
      div_nonneg_iff] at hq
    rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> [exact (by change B ^ 2 ≤ A * C; linarith); linarith]

/-- Abstract Cramér–Rao matrix inequality on a coordinate submatrix `e : Fin d → Fin K` given
a family of score functions `s` satisfying `∫ (est_j - θ_j) s_i p = δ_{ij}`. -/
theorem cramerRao_core {K d N : ℕ} (e : Fin d → Fin K)
    (p : EuclideanSpace ℝ (Fin N) → ℝ) (hp_nonneg : ∀ y, 0 ≤ p y)
    (hp_meas : MeasureTheory.AEStronglyMeasurable p MeasureTheory.volume)
    (hp_int : MeasureTheory.Integrable p MeasureTheory.volume)
    (s : Fin K → EuclideanSpace ℝ (Fin N) → ℝ)
    (hs_meas : ∀ i, MeasureTheory.AEStronglyMeasurable (s i) MeasureTheory.volume)
    (hs_sq : ∀ i, MeasureTheory.Integrable (fun y ↦ (s i y) ^ 2 * p y) MeasureTheory.volume)
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_sq : ∀ i, MeasureTheory.Integrable (fun y ↦ (est y i) ^ 2 * p y) MeasureTheory.volume)
    (θ : EuclideanSpace ℝ (Fin K))
    (hcross : ∀ i j : Fin d,
      ∫ y, (est y (e j) - θ (e j)) * s (e i) y * p y = if i = j then 1 else 0) :
    let Csub := (estimatorCovMatrix p est θ).submatrix e e
    let Jsub := (Matrix.of fun i j ↦ ∫ y, s i y * s j y * p y).submatrix e e
    Jsub.PosDef ∧ (Csub - Jsub⁻¹).PosSemidef := by
  intro Csub Jsub
  have hest_i_meas : ∀ k, MeasureTheory.AEStronglyMeasurable (fun y ↦ est y k - θ k)
      MeasureTheory.volume := fun k ↦
    ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable hest_meas).sub
      MeasureTheory.aestronglyMeasurable_const
  have hest_i_sq := integrable_sub_sq_mul_pdf p hp_nonneg hp_meas hp_int est hest_meas θ hest_sq
  have hC_int : ∀ i j, MeasureTheory.Integrable
      (fun y ↦ (est y (e i) - θ (e i)) * (est y (e j) - θ (e j)) * p y) MeasureTheory.volume :=
    fun i j ↦ integrable_mul_mul_pdf_of_sq p _ _ hp_nonneg hp_meas (hest_i_meas (e i))
      (hest_i_meas (e j)) (hest_i_sq (e i)) (hest_i_sq (e j))
  have hJ_int : ∀ i j, MeasureTheory.Integrable (fun y ↦ s (e i) y * s (e j) y * p y)
      MeasureTheory.volume := fun i j ↦
    integrable_mul_mul_pdf_of_sq p _ _ hp_nonneg hp_meas (hs_meas (e i)) (hs_meas (e j))
      (hs_sq (e i)) (hs_sq (e j))
  have hcross_int : ∀ i j, MeasureTheory.Integrable
      (fun y ↦ (est y (e j) - θ (e j)) * s (e i) y * p y) MeasureTheory.volume := fun i j ↦
    integrable_mul_mul_pdf_of_sq p _ _ hp_nonneg hp_meas (hest_i_meas (e j)) (hs_meas (e i))
      (hest_i_sq (e j)) (hs_sq (e i))
  have hC_herm : Csub.IsHermitian := by
    ext i j; simp only [Csub, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      estimatorCovMatrix_apply, star_trivial]; congr 1 with y; ring
  have hJ_herm : Jsub.IsHermitian := by
    ext i j; simp only [Jsub, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.of_apply,
      star_trivial]; congr 1 with y; ring
  have hC_quad : ∀ a : Fin d → ℝ,
      a ⬝ᵥ (Csub *ᵥ a) = ∫ y, (∑ i : Fin d, a i * (est y (e i) - θ (e i))) ^ 2 * p y :=
    fun a ↦ by
      rw [show Csub = Matrix.of fun i j ↦
        ∫ y, (est y (e i) - θ (e i)) * (est y (e j) - θ (e j)) * p y from by ext i j; rfl]
      exact integral_sum_mul_sq_mul_pdf p a (fun i y ↦ est y (e i) - θ (e i)) hC_int
  have hJ_quad : ∀ b : Fin d → ℝ,
      b ⬝ᵥ (Jsub *ᵥ b) = ∫ y, (∑ i : Fin d, b i * s (e i) y) ^ 2 * p y := fun b ↦ by
    rw [show Jsub = Matrix.of fun i j ↦ ∫ y, s (e i) y * s (e j) y * p y from by ext i j; rfl]
    exact integral_sum_mul_sq_mul_pdf p b (fun i ↦ s (e i)) hJ_int
  have hCS : ∀ a b : Fin d → ℝ, (a ⬝ᵥ b) ^ 2 ≤ (a ⬝ᵥ (Csub *ᵥ a)) * (b ⬝ᵥ (Jsub *ᵥ b)) :=
    fun a b ↦ by
      let u : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ∑ j : Fin d, a j * (est y (e j) - θ (e j))
      let v : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ ∑ i : Fin d, b i * s (e i) y
      have hcross_eq : a ⬝ᵥ b = ∫ y, u y * v y * p y := by
        rw [show (fun y ↦ u y * v y * p y) = fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
            (a j * b i) * ((est y (e j) - θ (e j)) * s (e i) y * p y) by
          ext y; dsimp [u, v]; simp only [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
          MeasureTheory.integral_finsetSum _ fun i _ ↦
            MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hcross_int i j).const_mul _]
        simp_rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ (hcross_int _ j).const_mul _,
          MeasureTheory.integral_const_mul, hcross]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      have hu2 : MeasureTheory.Integrable (fun y ↦ (u y) ^ 2 * p y) MeasureTheory.volume := by
        dsimp [u]; rw [sum_mul_sq_mul_pdf p a (fun j y ↦ est y (e j) - θ (e j))]
        exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
          MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hC_int i j).const_mul _
      have hv2 : MeasureTheory.Integrable (fun y ↦ (v y) ^ 2 * p y) MeasureTheory.volume := by
        dsimp [v]; rw [sum_mul_sq_mul_pdf p b (fun i ↦ s (e i))]
        exact MeasureTheory.integrable_finsetSum _ fun i _ ↦
          MeasureTheory.integrable_finsetSum _ fun j _ ↦ (hJ_int i j).const_mul _
      have huv := integrable_mul_mul_pdf_of_sq p u v hp_nonneg hp_meas
        (Finset.aestronglyMeasurable_fun_sum Finset.univ
          fun j _ ↦ (hest_i_meas (e j)).const_mul (a j))
        (Finset.aestronglyMeasurable_fun_sum Finset.univ
          fun i _ ↦ (hs_meas (e i)).const_mul (b i))
        hu2 hv2
      rw [hcross_eq, hC_quad a, hJ_quad b]
      exact weighted_l2_cauchy_schwarz p u v hp_nonneg hu2 hv2 huv
  have hJ_posDef : Jsub.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hJ_herm, fun a ha ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    have ha_dot : 0 < a ⬝ᵥ a := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (a i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    have hcs := hCS a a
    have hJ_nn : 0 ≤ a ⬝ᵥ (Jsub *ᵥ a) := by
      rw [hJ_quad]
      exact MeasureTheory.integral_nonneg fun y ↦ mul_nonneg (sq_nonneg _) (hp_nonneg y)
    have hstar : star a = a := rfl; rw [hstar]
    by_contra hle; rw [le_antisymm (not_lt.mp hle) hJ_nn, mul_zero] at hcs
    linarith [sq_pos_of_pos ha_dot]
  refine ⟨hJ_posDef, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hC_herm.sub hJ_posDef.inv.isHermitian, fun a ↦ ?_⟩
  have hstar : star a = a := rfl
  rw [hstar, Matrix.sub_mulVec, dotProduct_sub]
  by_cases ha : a = 0
  · subst ha; simp
  · let b : Fin d → ℝ := Jsub⁻¹ *ᵥ a
    have hJb : Jsub *ᵥ b = a := by
      dsimp [b]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ_posDef.det_pos.ne'.isUnit,
        Matrix.one_mulVec]
    have hcs := hCS a b
    have hpos_b : 0 < a ⬝ᵥ b := by simpa [b, hstar] using hJ_posDef.inv.dotProduct_mulVec_pos ha
    rw [show b ⬝ᵥ (Jsub *ᵥ b) = a ⬝ᵥ b by rw [hJb, dotProduct_comm]] at hcs
    exact sub_nonneg.mpr (by nlinarith)

/-- Cramér–Rao bound along a `C¹` Gaussian intensity curve `μ` from first-order expectation
derivatives `HasDerivAt (t ↦ ∫ y, est y (e j) * f(y; θ + t e_i)) δ_{ij}` at `t = 0`. -/
theorem cramerRao_of_intensity_curve_hasDerivAt {K d N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : Fin d → Fin K) (μ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin N))
    (μ' : Fin K → ℝ → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin K))
    (hμ_cont : ∀ i, Continuous fun t : ℝ ↦ μ (θ + t • EuclideanSpace.single i 1))
    (hμ'_cont : ∀ i, Continuous (μ' i))
    (hμ_deriv : ∀ i n t, HasDerivAt (fun s ↦ μ (θ + s • EuclideanSpace.single i 1) n)
      (μ' i t n) t)
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_sq : ∀ i, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * gaussianIntensityPdf σ (μ θ) y) MeasureTheory.volume)
    (hderiv : ∀ i j : Fin d, HasDerivAt (fun t : ℝ ↦
        ∫ y, est y (e j) *
          gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single (e i) 1)) y)
      (if i = j then (1 : ℝ) else 0) 0) :
    let p := gaussianIntensityPdf σ (μ θ)
    let s : Fin K → EuclideanSpace ℝ (Fin N) → ℝ := fun i y ↦ deriv (fun t : ℝ ↦
      Real.log (gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single i 1)) y)) 0
    let Csub := (estimatorCovMatrix p est θ).submatrix e e
    let Jsub := (Matrix.of fun i j ↦ ∫ y, s i y * s j y * p y).submatrix e e
    Jsub.PosDef ∧ (Csub - Jsub⁻¹).PosSemidef := by
  intro p s Csub Jsub
  have hp_pos := gaussianIntensityPdf_pos hσ (μ θ)
  have hp_meas : MeasureTheory.AEStronglyMeasurable p MeasureTheory.volume :=
    (continuous_gaussianIntensityPdf σ (μ θ)).aestronglyMeasurable
  have hp_int := integrable_gaussianIntensityPdf hσ (μ θ)
  have hs_eq : ∀ i y, s i y = ∑ n : Fin N, (y n - μ θ n) * μ' i 0 n / σ ^ 2 := fun i y ↦ by
    simpa using (hasDerivAt_log_gaussianIntensityPdf_curve hσ
      (fun t ↦ μ (θ + t • EuclideanSpace.single i 1)) (μ' i) (hμ_deriv i) y 0).deriv
  have hpdf_deriv : ∀ i y, deriv (fun t : ℝ ↦
      gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single i 1)) y) 0 = s i y * p y :=
    fun i y ↦ by
      have hd1 := (hasDerivAt_gaussianIntensityPdf_curve hσ
        (fun t ↦ μ (θ + t • EuclideanSpace.single i 1)) (μ' i) (hμ_deriv i) y 0).deriv
      simpa [hs_eq i y, p] using hd1
  have hs_meas : ∀ i, MeasureTheory.AEStronglyMeasurable (s i) MeasureTheory.volume := fun i ↦ by
    rw [show s i = fun y ↦ ∑ n : Fin N, (y n - μ θ n) * μ' i 0 n / σ ^ 2 from funext (hs_eq i)]
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hs_sq : ∀ i, MeasureTheory.Integrable (fun y ↦ (s i y) ^ 2 * p y) MeasureTheory.volume :=
    fun i ↦ by
    rw [show (fun y ↦ (s i y) ^ 2 * p y) =
        fun y ↦ ∑ n : Fin N, ∑ n' : Fin N, (μ' i 0 n * μ' i 0 n' / σ ^ 4) *
          ((y n - μ θ n) * (y n' - μ θ n') * p y) by
      ext y; rw [hs_eq i y, sq, Finset.sum_mul]; simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ by field_simp [hσ.ne']]
    exact MeasureTheory.integrable_finsetSum _ fun n _ ↦ MeasureTheory.integrable_finsetSum _
      fun n' _ ↦ (integrable_sub_mul_sub_mul_gaussianIntensityPdf hσ (μ θ) n n').const_mul _
  have hderiv_int : ∀ (i : Fin K) (g : EuclideanSpace ℝ (Fin N) → ℝ),
      MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume →
      MeasureTheory.Integrable (fun y ↦ (g y) ^ 2 * p y) MeasureTheory.volume →
      HasDerivAt (fun t : ℝ ↦
          ∫ y, g y * gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single i 1)) y)
        (∫ y, g y * deriv (fun t : ℝ ↦
          gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single i 1)) y) 0) 0 :=
    fun i g hgm hgsq ↦ hasDerivAt_integral_gaussianIntensityPdf hσ
      (fun t ↦ μ (θ + t • EuclideanSpace.single i 1)) (μ' i) (hμ_cont i) (hμ'_cont i)
      (hμ_deriv i) g hgm (by simpa [p] using hgsq)
  have hcross : ∀ i j : Fin d, ∫ y, (est y (e j) - θ (e j)) * s (e i) y * p y =
      if i = j then 1 else 0 := fun i j ↦ by
    have hg_meas := (EuclideanSpace.proj (e j)).continuous.comp_aestronglyMeasurable hest_meas
    have h1 := (hderiv_int (e i) (fun y ↦ est y (e j)) hg_meas
      (hest_sq (e j))).unique (hderiv i j)
    have hconst_1 : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 0] fun t : ℝ ↦ ∫ y, (1 : ℝ) *
        gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single (e i) 1)) y :=
      Filter.Eventually.of_forall fun t ↦ by
        simp_rw [one_mul]; exact (integral_gaussianIntensityPdf hσ _).symm
    have h2 := ((hderiv_int (e i) (fun _ ↦ (1 : ℝ)) MeasureTheory.aestronglyMeasurable_const
      (by simpa using hp_int)).congr_of_eventuallyEq hconst_1).unique
      (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    have hint_1 : MeasureTheory.Integrable (fun y ↦ est y (e j) * (s (e i) y * p y))
        MeasureTheory.volume := (integrable_mul_mul_pdf_of_sq p (fun y ↦ est y (e j)) (s (e i))
      (fun y ↦ (hp_pos y).le) hp_meas hg_meas (hs_meas (e i)) (hest_sq (e j))
      (hs_sq (e i))).congr (MeasureTheory.ae_of_all _ fun y ↦ by dsimp; ring)
    have hint_2 : MeasureTheory.Integrable (fun y ↦ θ (e j) * (s (e i) y * p y))
        MeasureTheory.volume := ((integrable_mul_mul_pdf_of_sq p (fun _ ↦ 1) (s (e i))
      (fun y ↦ (hp_pos y).le) hp_meas MeasureTheory.aestronglyMeasurable_const (hs_meas (e i))
      (by simpa using hp_int) (hs_sq (e i))).const_mul (θ (e j))).congr
      (MeasureTheory.ae_of_all _ fun y ↦ by dsimp; ring)
    simp_rw [hpdf_deriv (e i)] at h1 h2
    rw [show (fun y ↦ (est y (e j) - θ (e j)) * s (e i) y * p y) =
        fun y ↦ est y (e j) * (s (e i) y * p y) - θ (e j) * (s (e i) y * p y) from
      funext fun y ↦ by ring, MeasureTheory.integral_sub hint_1 hint_2,
      MeasureTheory.integral_const_mul, h1, show ∫ y, s (e i) y * p y = 0 by simpa using h2,
      mul_zero, sub_zero]
  exact cramerRao_core e p (fun y ↦ (hp_pos y).le) hp_meas hp_int s hs_meas hs_sq
    est hest_meas hest_sq θ hcross

/-- Cramér–Rao bound along a `C¹` Gaussian intensity curve `μ` from unbiasedness on coordinate
segments `|t| < ε`. -/
theorem cramerRao_of_intensity_curve {K d N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (e : Fin d → Fin K) (μ : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin N))
    (μ' : Fin K → ℝ → EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin K))
    (hμ_cont : ∀ i, Continuous fun t : ℝ ↦ μ (θ + t • EuclideanSpace.single i 1))
    (hμ'_cont : ∀ i, Continuous (μ' i))
    (hμ_deriv : ∀ i n t, HasDerivAt (fun s ↦ μ (θ + s • EuclideanSpace.single i 1) n)
      (μ' i t n) t)
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin K))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_sq : ∀ i, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * gaussianIntensityPdf σ (μ θ) y) MeasureTheory.volume)
    (ε : ℝ) (hε : 0 < ε) (hunbiased : ∀ (i j : Fin d) (t : ℝ), |t| < ε →
      ∫ y, est y (e j) *
        gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single (e i) 1)) y =
      θ (e j) + t * (if i = j then (1 : ℝ) else 0)) :
    let p := gaussianIntensityPdf σ (μ θ)
    let s : Fin K → EuclideanSpace ℝ (Fin N) → ℝ := fun i y ↦ deriv (fun t : ℝ ↦
      Real.log (gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single i 1)) y)) 0
    let Csub := (estimatorCovMatrix p est θ).submatrix e e
    let Jsub := (Matrix.of fun i j ↦ ∫ y, s i y * s j y * p y).submatrix e e
    Jsub.PosDef ∧ (Csub - Jsub⁻¹).PosSemidef := by
  refine cramerRao_of_intensity_curve_hasDerivAt hσ e μ μ' θ hμ_cont hμ'_cont hμ_deriv est
    hest_meas hest_sq fun i j ↦ ?_
  have hnhds_eq : (fun t : ℝ ↦ ∫ y, est y (e j) *
      gaussianIntensityPdf σ (μ (θ + t • EuclideanSpace.single (e i) 1)) y) =ᶠ[𝓝 0]
      fun t : ℝ ↦ θ (e j) + t * (if i = j then (1 : ℝ) else 0) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hε) fun t ht ↦
      hunbiased i j t (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
  exact ((by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (if i = j then (1 : ℝ) else 0)).const_add (θ (e j))) :
      HasDerivAt (fun t : ℝ ↦ θ (e j) + t * (if i = j then (1 : ℝ) else 0))
        (if i = j then (1 : ℝ) else 0) 0).congr_of_eventuallyEq hnhds_eq

end AbstractCramerRao

/-! ### Real Normalized Parameter Space and Real Cramér–Rao Bound -/

section RealCramerRao

/-- If the largest nonzero coordinate index of `x : Fin M → α` is not `M - 1`, then its
last entry `x ⟨M - 1, _⟩` is zero. -/
theorem eq_zero_of_max_lt {M : ℕ} {α : Type*} [Zero α] [DecidableEq α] (hM : 1 ≤ M)
    (x : EuclideanSpace α (Fin M)) (hx : (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).Nonempty)
    (hk : (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).max' hx ≠ ⟨M - 1, by omega⟩) :
    x ⟨M - 1, by omega⟩ = 0 := by
  have hle : (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).max' hx ≤ ⟨M - 1, by omega⟩ :=
    Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt ((Finset.univ.filter _).max' hx).isLt)
  by_contra hne
  exact absurd (lt_of_le_of_ne hle hk) (not_lt_of_ge (Finset.le_max'
    (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0) ⟨M - 1, by omega⟩
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)))

/-- Shifting `θ` by `-(r / 2)` along a coordinate axis stays inside `Metric.ball θ r`. -/
theorem ball_sub_single_mem {K : ℕ} (θ : EuclideanSpace ℝ (Fin K)) (k : Fin K)
    {r : ℝ} (hr : 0 < r) : θ - (r / 2) • EuclideanSpace.single k 1 ∈ Metric.ball θ r := by
  rw [Metric.mem_ball, dist_eq_norm, show θ - (r / 2) • EuclideanSpace.single k (1 : ℝ) - θ =
      -(r / 2) • EuclideanSpace.single k (1 : ℝ) by module, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity), show ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 by simp, mul_one]
  linarith

/-- Canonical real phase normalization: maps `0` to `0`, and `x ≠ 0` to `x` divided by the sign
of its last nonzero entry. -/
def realNormalizedParam {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin M) :=
  if hx : (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).Nonempty then
    let k := (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).max' hx
    (if 0 < x k then (1 : ℝ) else (-1 : ℝ)) • x
  else 0

/-- Definitional unfolding of `realNormalizedParam`. -/
theorem realNormalizedParam_def {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    realNormalizedParam x =
      if hx : (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).Nonempty then
        let k := (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).max' hx
        (if 0 < x k then (1 : ℝ) else (-1 : ℝ)) • x
      else 0 := by rfl

/-- Parameter domain `Ω ⊆ ℝ^M` of sign-normalized vectors `realNormalizedParam x`. -/
def realNormalizedParamSet (M : ℕ) : Set (EuclideanSpace ℝ (Fin M)) :=
  Set.range realNormalizedParam

/-- Definitional unfolding of `realNormalizedParamSet`. -/
theorem realNormalizedParamSet_def (M : ℕ) :
    realNormalizedParamSet M = Set.range realNormalizedParam := by rfl

private lemma realNormalizedParam_last_nonneg {M : ℕ} (hM : 1 ≤ M)
    (x : EuclideanSpace ℝ (Fin M)) : 0 ≤ realNormalizedParam x ⟨M - 1, by omega⟩ := by
  rw [realNormalizedParam_def]; split_ifs with hx
  · by_cases hk : (Finset.univ.filter fun m : Fin M ↦ x m ≠ 0).max' hx = ⟨M - 1, by omega⟩
    · dsimp only; split_ifs with hpos
      · simp only [PiLp.smul_apply, smul_eq_mul, one_mul]; rw [← hk]; exact hpos.le
      · simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul, Left.nonneg_neg_iff]
        rw [← hk]; exact not_lt.mp hpos
    · have hx0 := eq_zero_of_max_lt hM x hx hk; dsimp only; split_ifs <;> simp [hx0]
  · simp

private lemma realNormalizedParam_eq_self_of_last_pos {M : ℕ} (hM : 1 ≤ M)
    {θ : EuclideanSpace ℝ (Fin M)} (hθ : 0 < θ ⟨M - 1, by omega⟩) :
    realNormalizedParam θ = θ := by
  have hmem : (⟨M - 1, by omega⟩ : Fin M) ∈ Finset.univ.filter fun m : Fin M ↦ θ m ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ.ne'⟩
  have hne : (Finset.univ.filter fun m : Fin M ↦ θ m ≠ 0).Nonempty := ⟨_, hmem⟩
  have hmax : (Finset.univ.filter fun m : Fin M ↦ θ m ≠ 0).max' hne = ⟨M - 1, by omega⟩ :=
    le_antisymm (Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt
      ((Finset.univ.filter _).max' hne).isLt)) (Finset.le_max' _ _ hmem)
  rw [realNormalizedParam_def]; split_ifs; dsimp only; simp [hmax, hθ]

/-- For `1 ≤ M`, `θ ∈ interior (realNormalizedParamSet M)` iff `0 < θ ⟨M - 1, _⟩`. -/
theorem mem_interior_realNormalizedParamSet_iff {M : ℕ} (hM : 1 ≤ M)
    (θ : EuclideanSpace ℝ (Fin M)) :
    θ ∈ interior (realNormalizedParamSet M) ↔ 0 < θ ⟨M - 1, by omega⟩ := by
  constructor
  · intro hmem
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
    obtain ⟨x, hx⟩ := hball (ball_sub_single_mem θ ⟨M - 1, by omega⟩ hr)
    have hnonneg :
        0 ≤ (θ - (r / 2) • EuclideanSpace.single (⟨M - 1, by omega⟩ : Fin M) (1 : ℝ))
          ⟨M - 1, by omega⟩ := by
      have hx' := congrArg (fun u : EuclideanSpace ℝ (Fin M) ↦ u ⟨M - 1, by omega⟩) hx
      rw [← hx']; exact realNormalizedParam_last_nonneg hM x
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true,
      mul_one] at hnonneg
    linarith
  · intro hθ
    have hsub : {y : EuclideanSpace ℝ (Fin M) | 0 < y ⟨M - 1, by omega⟩} ⊆
        realNormalizedParamSet M := fun y hy ↦ ⟨y, realNormalizedParam_eq_self_of_last_pos hM hy⟩
    exact interior_maximal hsub
      (isOpen_lt continuous_const (EuclideanSpace.proj (⟨M - 1, by omega⟩ : Fin M)).continuous) hθ

/-- Unbiasedness predicate for a real estimator `est : ℝ^N → ℝ^M` on `Ω`. -/
def IsUnbiasedRealEstimator {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (Ω : Set (EuclideanSpace ℝ (Fin M)))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) : Prop :=
  ∀ θ ∈ Ω, ∀ i : Fin M, ∫ y, est y i * realIntensityPdf σ Φ θ y = θ i

/-- Definitional unfolding of `IsUnbiasedRealEstimator`. -/
theorem isUnbiasedRealEstimator_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (Ω : Set (EuclideanSpace ℝ (Fin M)))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) :
    IsUnbiasedRealEstimator σ Φ Ω est =
      ∀ θ ∈ Ω, ∀ i : Fin M, ∫ y, est y i * realIntensityPdf σ Φ θ y = θ i := by rfl

/-- Covariance matrix `C(est)` of a real estimator `est` at `θ`. -/
def estimatorCovReal {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) : Matrix (Fin M) (Fin M) ℝ :=
  estimatorCovMatrix (realIntensityPdf σ Φ θ) est θ

/-- Definitional unfolding of `estimatorCovReal`. -/
theorem estimatorCovReal_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) :
    estimatorCovReal σ Φ est θ = estimatorCovMatrix (realIntensityPdf σ Φ θ) est θ := by rfl

/-- Entrywise evaluation of `estimatorCovReal`. -/
@[simp, grind =] theorem estimatorCovReal_apply {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) (i j : Fin M) :
    estimatorCovReal σ Φ est θ i j =
      ∫ y : EuclideanSpace ℝ (Fin N),
        (est y i - θ i) * (est y j - θ j) * realIntensityPdf σ Φ θ y := by rfl

/-- First-order local unbiasedness at `θ`: `est` has expectation `θ` at `θ` and Jacobian
`∂/∂t_i E_{θ + t e_i}[est_j] |_{t=0} = δ_{ij}`. -/
def IsLocallyFirstOrderUnbiasedReal {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (θ : EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) : Prop :=
  ∀ i j : Fin M,
    (∫ y, est y j * realIntensityPdf σ Φ θ y = θ j) ∧
      HasDerivAt (fun t : ℝ ↦
          ∫ y, est y j * realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)
        (if i = j then (1 : ℝ) else 0) 0

/-- Definitional unfolding of `IsLocallyFirstOrderUnbiasedReal`. -/
theorem isLocallyFirstOrderUnbiasedReal_def {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (θ : EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) :
    IsLocallyFirstOrderUnbiasedReal σ Φ θ est =
      ∀ i j : Fin M,
        (∫ y, est y j * realIntensityPdf σ Φ θ y = θ j) ∧
          HasDerivAt (fun t : ℝ ↦
              ∫ y, est y j * realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y)
            (if i = j then (1 : ℝ) else 0) 0 := by rfl

/-- Unbiasedness on a neighborhood `U ∈ 𝓝 θ` implies first-order local unbiasedness at `θ`. -/
theorem isLocallyFirstOrderUnbiasedReal_of_nhds {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    {U : Set (EuclideanSpace ℝ (Fin M))} {θ : EuclideanSpace ℝ (Fin M)} (hU : U ∈ 𝓝 θ)
    (hest_unbiased : IsUnbiasedRealEstimator σ Φ U est) :
    IsLocallyFirstOrderUnbiasedReal σ Φ θ est := by
  intro i j; refine ⟨hest_unbiased θ (mem_of_mem_nhds hU) j, ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hnhds_eq : (fun t : ℝ ↦
      ∫ y, est y j * realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y) =ᶠ[𝓝 0]
      fun t : ℝ ↦ θ j + t * (if i = j then (1 : ℝ) else 0) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hε) fun t ht ↦ ?_
    have hmem : θ + t • EuclideanSpace.single i 1 ∈ U := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 by simp, mul_one]
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
    dsimp only; rw [hest_unbiased _ hmem j]
    simp [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, eq_comm]
  exact ((by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (if i = j then (1 : ℝ) else 0)).const_add (θ j)) :
      HasDerivAt (fun t : ℝ ↦ θ j + t * (if i = j then (1 : ℝ) else 0))
        (if i = j then (1 : ℝ) else 0) 0).congr_of_eventuallyEq hnhds_eq

/-- Repaired real Cramér–Rao bound at `θ` under first-order local unbiasedness
`IsLocallyFirstOrderUnbiasedReal σ Φ θ est`. -/
theorem posSemidef_estimatorCovReal_sub_fisherInfoReal_inv_of_locallyFirstOrderUnbiased
    {M N : ℕ} {σ : ℝ} (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin M)}
    (hest_unbiased : IsLocallyFirstOrderUnbiasedReal σ Φ θ est)
    (hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (fisherInfoReal σ Φ θ).PosDef ∧
      (estimatorCovReal σ Φ est θ - (fisherInfoReal σ Φ θ)⁻¹).PosSemidef := by
  let μ' : Fin M → ℝ → EuclideanSpace ℝ (Fin N) := fun i t ↦
    WithLp.toLp 2 fun n ↦ 2 * ⟪Φ n, θ + t • EuclideanSpace.single i 1⟫_ℝ * Φ n i
  have hsq' : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * gaussianIntensityPdf σ (intensityMap Φ θ) y)
      MeasureTheory.volume := fun i ↦ by simpa [realIntensityPdf_def] using hest_sq i
  have hderiv' : ∀ i j : Fin M, HasDerivAt (fun t : ℝ ↦ ∫ y, est y (id j) *
      gaussianIntensityPdf σ (intensityMap Φ (θ + t • EuclideanSpace.single (id i) 1)) y)
      (if i = j then (1 : ℝ) else 0) 0 := fun i j ↦ by
    simpa [realIntensityPdf_def] using (hest_unbiased i j).2
  have hcr := cramerRao_of_intensity_curve_hasDerivAt hσ id (intensityMap Φ) μ' θ
    (fun i ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ by
      simp only [intensityMap_apply]; fun_prop))
    (fun i ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦ by fun_prop))
    (fun i n t ↦ hasDerivAt_intensityMap_real Φ θ i n t) est hest_meas hsq' hderiv'
  have hpdf_eq : realIntensityPdf σ Φ θ = gaussianIntensityPdf σ (intensityMap Φ θ) :=
    funext fun y ↦ realIntensityPdf_def σ Φ θ y
  rw [estimatorCovReal_def, fisherInfoReal_def, hpdf_eq]
  simpa [Matrix.submatrix_id_id, realIntensityPdf_def] using hcr

/-- Local real Cramér–Rao bound on any neighborhood `U ∈ 𝓝 θ`. -/
theorem posSemidef_estimatorCovReal_sub_inv_of_nhds {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    {U : Set (EuclideanSpace ℝ (Fin M))} {θ : EuclideanSpace ℝ (Fin M)} (hU : U ∈ 𝓝 θ)
    (hest_unbiased : IsUnbiasedRealEstimator σ Φ U est)
    (hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (fisherInfoReal σ Φ θ).PosDef ∧
      (estimatorCovReal σ Φ est θ - (fisherInfoReal σ Φ θ)⁻¹).PosSemidef :=
  posSemidef_estimatorCovReal_sub_fisherInfoReal_inv_of_locallyFirstOrderUnbiased hσ Φ est
    hest_meas (isLocallyFirstOrderUnbiasedReal_of_nhds σ Φ est hU hest_unbiased) hest_sq

/-- Real phase-retrieval Cramér–Rao bound at `θ ∈ interior (realNormalizedParamSet M)`. -/
theorem posSemidef_estimatorCovReal_sub_fisherInfoReal_inv {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_unbiased : IsUnbiasedRealEstimator σ Φ (realNormalizedParamSet M) est)
    {θ : EuclideanSpace ℝ (Fin M)} (hθ : θ ∈ interior (realNormalizedParamSet M))
    (hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (fisherInfoReal σ Φ θ).PosDef ∧
      (estimatorCovReal σ Φ est θ - (fisherInfoReal σ Φ θ)⁻¹).PosSemidef :=
  posSemidef_estimatorCovReal_sub_inv_of_nhds hσ Φ est hest_meas
    (mem_interior_iff_mem_nhds.mp hθ) hest_unbiased hest_sq

/-- Trace of the real estimator covariance matrix equals the mean squared error. -/
theorem estimatorCovReal_trace {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (θ : EuclideanSpace ℝ (Fin M))
    (hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (estimatorCovReal σ Φ est θ).trace =
      ∫ y : EuclideanSpace ℝ (Fin N), ‖est y - θ‖ ^ 2 * realIntensityPdf σ Φ θ y := by
  have hp_eq : realIntensityPdf σ Φ θ = gaussianIntensityPdf σ (intensityMap Φ θ) :=
    funext fun y ↦ realIntensityPdf_def σ Φ θ y
  have hint : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i - θ i) * (est y i - θ i) * realIntensityPdf σ Φ θ y)
      MeasureTheory.volume := fun i ↦ by
    have hsub := integrable_sub_sq_mul_pdf (gaussianIntensityPdf σ (intensityMap Φ θ))
      (gaussianIntensityPdf_nonneg σ (intensityMap Φ θ))
      (continuous_gaussianIntensityPdf σ (intensityMap Φ θ)).aestronglyMeasurable
      (integrable_gaussianIntensityPdf hσ (intensityMap Φ θ)) est hest_meas θ
      (fun k ↦ by simpa [hp_eq] using hest_sq k) i
    simpa [hp_eq, sq] using hsub
  rw [Matrix.trace]; simp only [Matrix.diag_apply, estimatorCovReal_apply]
  rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦ hint i]; congr 1 with y
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-- Trace MSE lower bound in real phase retrieval under first-order local unbiasedness:
`Tr[J(θ)⁻¹] ≤ E‖est(Y) - θ‖²`. -/
theorem mse_ge_trace_fisherInfoReal_inv_of_locallyFirstOrderUnbiased
    {M N : ℕ} {σ : ℝ} (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    {θ : EuclideanSpace ℝ (Fin M)}
    (hest_unbiased : IsLocallyFirstOrderUnbiasedReal σ Φ θ est)
    (hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (fisherInfoReal σ Φ θ)⁻¹.trace ≤
      ∫ y : EuclideanSpace ℝ (Fin N), ‖est y - θ‖ ^ 2 * realIntensityPdf σ Φ θ y := by
  have htr := (posSemidef_estimatorCovReal_sub_fisherInfoReal_inv_of_locallyFirstOrderUnbiased
    hσ Φ est hest_meas hest_unbiased hest_sq).2.trace_nonneg
  rw [Matrix.trace_sub, estimatorCovReal_trace hσ Φ est hest_meas θ hest_sq] at htr; linarith

/-- Trace MSE lower bound in real phase retrieval: `Tr[J(θ)⁻¹] ≤ E‖est(Y) - θ‖²`. -/
theorem mse_ge_trace_fisherInfoReal_inv {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_unbiased : IsUnbiasedRealEstimator σ Φ (realNormalizedParamSet M) est)
    {θ : EuclideanSpace ℝ (Fin M)} (hθ : θ ∈ interior (realNormalizedParamSet M))
    (hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume) :
    (fisherInfoReal σ Φ θ)⁻¹.trace ≤
      ∫ y : EuclideanSpace ℝ (Fin N), ‖est y - θ‖ ^ 2 * realIntensityPdf σ Φ θ y :=
  mse_ge_trace_fisherInfoReal_inv_of_locallyFirstOrderUnbiased hσ Φ est hest_meas
    (isLocallyFirstOrderUnbiasedReal_of_nhds σ Φ est (mem_interior_iff_mem_nhds.mp hθ)
      hest_unbiased)
    hest_sq

/-- Coordinate-aligned sign-normalization set `{x : ℝ^M | 0 ≤ θ k * x k}`. -/
def realSignAlignedSet {M : ℕ} (k : Fin M) (θ : EuclideanSpace ℝ (Fin M)) :
    Set (EuclideanSpace ℝ (Fin M)) := {x | 0 ≤ θ k * x k}

/-- Definitional unfolding of `realSignAlignedSet`. -/
theorem realSignAlignedSet_def {M : ℕ} (k : Fin M) (θ : EuclideanSpace ℝ (Fin M)) :
    realSignAlignedSet k θ = {x | 0 ≤ θ k * x k} := by rfl

/-- Nonzero localization remark: for any `θ ≠ 0`, choosing a nonzero coordinate `k` puts `θ` in
`interior (realSignAlignedSet k θ)`, giving the Cramér–Rao bound at `θ`. -/
theorem realNormalizedParam_nonzero_remark {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) {θ : EuclideanSpace ℝ (Fin M)} (hθ0 : θ ≠ 0) :
    ∃ k : Fin M, θ ∈ interior (realSignAlignedSet k θ) ∧
      ∀ (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)),
        MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume →
        IsUnbiasedRealEstimator σ Φ (realSignAlignedSet k θ) est →
        (∀ i : Fin M, MeasureTheory.Integrable
          (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume) →
        (fisherInfoReal σ Φ θ).PosDef ∧
          (estimatorCovReal σ Φ est θ - (fisherInfoReal σ Φ θ)⁻¹).PosSemidef := by
  obtain ⟨k, hk⟩ : ∃ k : Fin M, θ k ≠ 0 := by
    by_contra hall; push Not at hall; exact hθ0 (by ext k; exact hall k)
  have hsub : {x : EuclideanSpace ℝ (Fin M) | 0 < θ k * x k} ⊆ realSignAlignedSet k θ :=
    fun _ (hx : 0 < θ k * _) ↦ by rw [realSignAlignedSet_def]; exact hx.le
  have hmem : θ ∈ interior (realSignAlignedSet k θ) := interior_maximal hsub
    (isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj k).continuous))
    (mul_self_pos.mpr hk)
  exact ⟨k, hmem, fun est hm hu hsq ↦ posSemidef_estimatorCovReal_sub_inv_of_nhds
    hσ Φ est hm (mem_interior_iff_mem_nhds.mp hmem) hu hsq⟩

end RealCramerRao

/-! ### Exact Unbiasedness Impossibility -/

section RealUnbiasednessImpossibility

/-- **Exact unbiasedness impossibility**: no measurable real phase-retrieval estimator with finite
second moment at `θ₀ ≠ 0` can be unbiased on any neighborhood `U ∈ 𝓝 θ₀`. -/
theorem not_exists_unbiased_real_estimator_with_finite_second_moment {M N : ℕ} {σ : ℝ}
    (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (U : Set (EuclideanSpace ℝ (Fin M))) {θ₀ : EuclideanSpace ℝ (Fin M)} (hθ₀ : θ₀ ≠ 0)
    (hU : U ∈ 𝓝 θ₀) (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_unbiased : IsUnbiasedRealEstimator σ Φ U est)
    (hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ₀ y) MeasureTheory.volume) : False := by
  obtain ⟨i, hi⟩ : ∃ i : Fin M, θ₀ i ≠ 0 := by
    by_contra hall; push Not at hall; exact hθ₀ (by ext k; exact hall k)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hnorm_pos : 0 < ‖θ₀‖ := norm_pos_iff.mpr hθ₀
  let δ : ℝ := min (1 / 2) (r / (2 * ‖θ₀‖))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ r / (2 * ‖θ₀‖) := min_le_right _ _
  have hsqi : MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * gaussianIntensityPdf σ (intensityMap Φ θ₀) y)
      MeasureTheory.volume := by simpa [realIntensityPdf_def] using hest_sq i
  refine not_exists_ray_unbiased_of_integrable_sq hσ (intensityMap Φ θ₀) (intensityMap Φ θ₀)
    (fun y ↦ est y i) ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hest_meas)
    hsqi hi (show (1 - δ) < 1 + δ by linarith) fun t ht ↦ ?_
  have hmem : t • θ₀ ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm,
      show t • θ₀ - θ₀ = (t - 1) • θ₀ by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
    have habs : |t - 1| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc |t - 1| * ‖θ₀‖ < δ * ‖θ₀‖ := mul_lt_mul_of_pos_right habs hnorm_pos
      _ ≤ (r / (2 * ‖θ₀‖)) * ‖θ₀‖ := mul_le_mul_of_nonneg_right hδ_le (norm_nonneg _)
      _ = r / 2 := by field_simp [hnorm_pos.ne']
      _ < r := by linarith
  have hpdf : (fun y ↦ gaussianIntensityPdf σ ((t ^ 2) • intensityMap Φ θ₀) y) =
      fun y ↦ realIntensityPdf σ Φ (t • θ₀) y := by
    ext y; rw [realIntensityPdf_def, intensityMap_smul, Real.norm_eq_abs, sq_abs]
  simp_rw [hpdf]; rw [hest_unbiased (t • θ₀) hmem i, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- No measurable estimator with finite second moment at
`θ₀ ∈ interior (realNormalizedParamSet M)` (`1 ≤ M`) is unbiased on `realNormalizedParamSet M`. -/
theorem not_exists_unbiased_real_estimator_on_normalizedSet {M N : ℕ} (hM : 1 ≤ M) {σ : ℝ}
    (hσ : 0 < σ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    (hest_unbiased : IsUnbiasedRealEstimator σ Φ (realNormalizedParamSet M) est)
    {θ₀ : EuclideanSpace ℝ (Fin M)} (hθ₀ : θ₀ ∈ interior (realNormalizedParamSet M))
    (hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ₀ y) MeasureTheory.volume) : False := by
  have hpos := (mem_interior_realNormalizedParamSet_iff hM θ₀).mp hθ₀
  have hne : θ₀ ≠ 0 := fun h0 ↦ by rw [h0] at hpos; simp at hpos
  exact not_exists_unbiased_real_estimator_with_finite_second_moment hσ Φ
    (realNormalizedParamSet M) hne (mem_interior_iff_mem_nhds.mp hθ₀) est hest_meas
    hest_unbiased hest_sq

/-- No measurable estimator with finite second moment at `θ₀` (with `θ₀ k ≠ 0`) is unbiased on
the coordinate-aligned set `realSignAlignedSet k θ₀`. -/
theorem not_exists_unbiased_real_estimator_on_signAlignedSet {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume)
    {k : Fin M} {θ₀ : EuclideanSpace ℝ (Fin M)} (hk : θ₀ k ≠ 0)
    (hest_unbiased : IsUnbiasedRealEstimator σ Φ (realSignAlignedSet k θ₀) est)
    (hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ₀ y) MeasureTheory.volume) : False := by
  have hne : θ₀ ≠ 0 := fun h0 ↦ hk (by rw [h0]; simp)
  have hsub : {x : EuclideanSpace ℝ (Fin M) | 0 < θ₀ k * x k} ⊆ realSignAlignedSet k θ₀ :=
    fun _ (hx : 0 < θ₀ k * _) ↦ by rw [realSignAlignedSet_def]; exact hx.le
  have hmem : θ₀ ∈ interior (realSignAlignedSet k θ₀) := interior_maximal hsub
    (isOpen_lt continuous_const (continuous_const.mul (EuclideanSpace.proj k).continuous))
    (mul_self_pos.mpr hk)
  exact not_exists_unbiased_real_estimator_with_finite_second_moment hσ Φ
    (realSignAlignedSet k θ₀) hne (mem_interior_iff_mem_nhds.mp hmem) est hest_meas
    hest_unbiased hest_sq

end RealUnbiasednessImpossibility

/-! ### Non-Vacuity Witnesses for First-Order Local Unbiasedness -/

section RealNonVacuityWitnesses

/-- Affine score estimator `θ + J(θ)⁻¹ ∇_θ log f(y; θ)` achieving equality `C(est) = J(θ)⁻¹`
in the repaired real Cramér–Rao bound. -/
def affineScoreRealEst {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin M) :=
  θ + WithLp.toLp 2 ((fisherInfoReal σ Φ θ)⁻¹ *ᵥ fun k ↦
    deriv (fun t : ℝ ↦ Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single k 1) y)) 0)

/-- Definitional unfolding of `affineScoreRealEst`. -/
theorem affineScoreRealEst_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (θ : EuclideanSpace ℝ (Fin M)) (y : EuclideanSpace ℝ (Fin N)) :
    affineScoreRealEst σ Φ θ y =
      θ + WithLp.toLp 2 ((fisherInfoReal σ Φ θ)⁻¹ *ᵥ fun k ↦
        deriv (fun t : ℝ ↦
          Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single k 1) y)) 0) := by rfl

/-- Coordinate evaluation of `affineScoreRealEst`. -/
@[simp, grind =] theorem affineScoreRealEst_apply {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (θ : EuclideanSpace ℝ (Fin M))
    (y : EuclideanSpace ℝ (Fin N)) (i : Fin M) :
    affineScoreRealEst σ Φ θ y i =
      θ i + ((fisherInfoReal σ Φ θ)⁻¹ *ᵥ fun k ↦
        deriv (fun t : ℝ ↦
          Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single k 1) y)) 0) i := by rfl

/-- For any injective `Φ`, `0 < σ`, and `θ ≠ 0`, `affineScoreRealEst σ Φ θ` is continuous,
has finite second moment, is first-order locally unbiased at `θ`, and achieves
`estimatorCovReal σ Φ est θ = (fisherInfoReal σ Φ θ)⁻¹`. -/
theorem exists_affineScoreRealEst_eq_cramer_rao {M N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {Φ : Fin N → EuclideanSpace ℝ (Fin M)} (hinj : Function.Injective (intensityQuotientReal Φ))
    {θ : EuclideanSpace ℝ (Fin M)} (hθ : θ ≠ 0) :
    ∃ est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M),
      MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume ∧
      (∀ i : Fin M, MeasureTheory.Integrable
        (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume) ∧
      IsLocallyFirstOrderUnbiasedReal σ Φ θ est ∧
      (fisherInfoReal σ Φ θ).PosDef ∧
      estimatorCovReal σ Φ est θ = (fisherInfoReal σ Φ θ)⁻¹ := by
  let est := affineScoreRealEst σ Φ θ
  let J := fisherInfoReal σ Φ θ
  let s : Fin M → EuclideanSpace ℝ (Fin N) → ℝ := fun k y ↦
    deriv (fun t : ℝ ↦ Real.log (realIntensityPdf σ Φ (θ + t • EuclideanSpace.single k 1) y)) 0
  let p := realIntensityPdf σ Φ θ
  have hp_eq : p = gaussianIntensityPdf σ (intensityMap Φ θ) :=
    funext fun y ↦ realIntensityPdf_def σ Φ θ y
  have hJ_pd : J.PosDef := (posDef_fisherInfoReal_iff_injective hσ Φ).mpr hinj θ hθ
  have hs_eq : ∀ k y, s k y =
      ∑ n : Fin N, (2 * fisherPsiReal Φ θ k n / σ ^ 2) * (y n - intensityMap Φ θ n) :=
    fun k y ↦ by
      have hd := (hasDerivAt_log_realIntensityPdf hσ Φ θ k y 0).deriv
      change s k y = _ at hd
      rw [hd]
      exact Finset.sum_congr rfl fun n _ ↦ by
        simp only [fisherPsiReal_apply, real_inner_comm, zero_smul, add_zero]
        ring
  have hs_cont : ∀ k, Continuous (s k) := fun k ↦ by
    rw [show s k = fun y ↦ ∑ n : Fin N,
        (2 * fisherPsiReal Φ θ k n / σ ^ 2) * (y n - intensityMap Φ θ n) from funext (hs_eq k)]
    fun_prop
  have hest_cont : Continuous est := by
    change Continuous fun y ↦ θ + WithLp.toLp 2 (J⁻¹ *ᵥ fun k ↦ s k y)
    refine continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
    simp only [Matrix.mulVec, dotProduct]
    have hcont : ∀ k, Continuous (s k) := hs_cont
    fun_prop
  have hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume :=
    hest_cont.aestronglyMeasurable
  have hp_int : MeasureTheory.Integrable p MeasureTheory.volume := by
    rw [hp_eq]; exact integrable_gaussianIntensityPdf hσ (intensityMap Φ θ)
  have hs_int_aux : ∀ k, MeasureTheory.Integrable (fun y ↦ s k y * p y) MeasureTheory.volume ∧
      ∫ y, s k y * p y = 0 := fun k ↦ by
    have hfn : (fun y ↦ s k y * p y) = fun y ↦ ∑ n : Fin N,
        (2 * fisherPsiReal Φ θ k n / σ ^ 2) *
          ((y n - intensityMap Φ θ n) * gaussianIntensityPdf σ (intensityMap Φ θ) y) := by
      ext y; rw [hs_eq k y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show p y = gaussianIntensityPdf σ (intensityMap Φ θ) y from congrFun hp_eq y]; ring
    have hi : MeasureTheory.Integrable (fun y ↦ s k y * p y) MeasureTheory.volume := by
      rw [hfn]
      exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
        (integrable_sub_mul_gaussianIntensityPdf hσ (intensityMap Φ θ) n).const_mul _
    refine ⟨hi, ?_⟩
    rw [hfn, MeasureTheory.integral_finsetSum _ fun n _ ↦
      (integrable_sub_mul_gaussianIntensityPdf hσ (intensityMap Φ θ) n).const_mul _]
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [MeasureTheory.integral_const_mul,
        integral_sub_mul_gaussianIntensityPdf hσ (intensityMap Φ θ) n, mul_zero]
  have hs_int : ∀ k, MeasureTheory.Integrable (fun y ↦ s k y * p y) MeasureTheory.volume ∧
      ∫ y, s k y * p y = 0 := fun k ↦ by
    have hfn : (fun y ↦ s k y * p y) = fun y ↦ ∑ n : Fin N,
        (2 * fisherPsiReal Φ θ k n / σ ^ 2) *
          ((y n - intensityMap Φ θ n) * gaussianIntensityPdf σ (intensityMap Φ θ) y) := by
      ext y; rw [hs_eq k y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show p y = gaussianIntensityPdf σ (intensityMap Φ θ) y from congrFun hp_eq y]; ring
    have hi : MeasureTheory.Integrable (fun y ↦ s k y * p y) MeasureTheory.volume := by
      rw [hfn]; exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
        (integrable_sub_mul_gaussianIntensityPdf hσ (intensityMap Φ θ) n).const_mul _
    refine ⟨hi, ?_⟩
    rw [hfn, MeasureTheory.integral_finsetSum _ fun n _ ↦
      (integrable_sub_mul_gaussianIntensityPdf hσ (intensityMap Φ θ) n).const_mul _]
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [MeasureTheory.integral_const_mul,
        integral_sub_mul_gaussianIntensityPdf hσ (intensityMap Φ θ) n, mul_zero]
  have hs_mul_int : ∀ k l,
      MeasureTheory.Integrable (fun y ↦ s k y * s l y * p y) MeasureTheory.volume := fun k l ↦ by
    have hfn : (fun y ↦ s k y * s l y * p y) = fun y ↦ ∑ n : Fin N, ∑ n' : Fin N,
        ((2 * fisherPsiReal Φ θ k n / σ ^ 2) * (2 * fisherPsiReal Φ θ l n' / σ ^ 2)) *
          ((y n - intensityMap Φ θ n) * (y n' - intensityMap Φ θ n') *
            gaussianIntensityPdf σ (intensityMap Φ θ) y) := by
      ext y; rw [hs_eq k y, hs_eq l y, Finset.sum_mul]
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ ?_
      rw [show p y = gaussianIntensityPdf σ (intensityMap Φ θ) y from congrFun hp_eq y]; ring
    rw [hfn]
    exact MeasureTheory.integrable_finsetSum _ fun n _ ↦ MeasureTheory.integrable_finsetSum _
      fun n' _ ↦
        (integrable_sub_mul_sub_mul_gaussianIntensityPdf hσ (intensityMap Φ θ) n n').const_mul _
  have hest_sub_int : ∀ i k,
      MeasureTheory.Integrable (fun y ↦ J⁻¹ i k * (s k y * p y)) MeasureTheory.volume :=
    fun i k ↦ (hs_int k).1.const_mul _
  have hest_sq : ∀ i : Fin M, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) MeasureTheory.volume := fun i ↦ by
    have hdiff_sq : MeasureTheory.Integrable
        (fun y ↦ (∑ k : Fin M, J⁻¹ i k * s k y) ^ 2 * p y) MeasureTheory.volume := by
      rw [sum_mul_sq_mul_pdf p (fun k ↦ J⁻¹ i k) s]
      exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ MeasureTheory.integrable_finsetSum _
        fun l _ ↦ (hs_mul_int k l).const_mul _
    have hdiff_lin : MeasureTheory.Integrable
        (fun y ↦ (∑ k : Fin M, J⁻¹ i k * s k y) * p y) MeasureTheory.volume := by
      rw [show (fun y ↦ (∑ k : Fin M, J⁻¹ i k * s k y) * p y) =
          fun y ↦ ∑ k : Fin M, J⁻¹ i k * (s k y * p y) from funext fun y ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
      exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ hest_sub_int i k
    rw [show (fun y ↦ (est y i) ^ 2 * realIntensityPdf σ Φ θ y) = fun y ↦
        (θ i) ^ 2 * p y + (2 * θ i) * ((∑ k : Fin M, J⁻¹ i k * s k y) * p y) +
          (∑ k : Fin M, J⁻¹ i k * s k y) ^ 2 * p y from funext fun y ↦ by
      simp only [est, affineScoreRealEst_apply, J, s, Matrix.mulVec, dotProduct]
      change (θ i + ∑ k : Fin M, J⁻¹ i k * s k y) ^ 2 * p y = _; ring]
    exact ((hp_int.const_mul _).add (hdiff_lin.const_mul _)).add hdiff_sq
  have hunbiased : IsLocallyFirstOrderUnbiasedReal σ Φ θ est := by
    intro i j
    have hj_exp : ∫ y, est y j * realIntensityPdf σ Φ θ y = θ j := by
      rw [show (fun y ↦ est y j * realIntensityPdf σ Φ θ y) = fun y ↦
          θ j * p y + ∑ k : Fin M, J⁻¹ j k * (s k y * p y) from funext fun y ↦ by
        simp only [est, affineScoreRealEst_apply, J, s, p, Matrix.mulVec, dotProduct, add_mul,
          Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring,
        MeasureTheory.integral_add (hp_int.const_mul _)
          (MeasureTheory.integrable_finsetSum _ fun k _ ↦ hest_sub_int j k),
        MeasureTheory.integral_const_mul,
        show ∫ y, p y = 1 from by rw [hp_eq]; exact integral_gaussianIntensityPdf hσ _,
        mul_one, MeasureTheory.integral_finsetSum _ fun k _ ↦ hest_sub_int j k]
      simp [MeasureTheory.integral_const_mul, fun k ↦ (hs_int k).2]
    refine ⟨hj_exp, ?_⟩
    have hderiv_est := hasDerivAt_integral_realIntensityPdf hσ Φ (fun y ↦ est y j) θ
      ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hest_meas) (hest_sq j) i
    have hpdf_deriv : ∀ y, deriv (fun t : ℝ ↦
        realIntensityPdf σ Φ (θ + t • EuclideanSpace.single i 1) y) 0 = s i y * p y := fun y ↦ by
      have hd1 := (hasDerivAt_realIntensityPdf hσ Φ θ i y 0).deriv
      have hd2 := (hasDerivAt_log_realIntensityPdf hσ Φ θ i y 0).deriv
      rw [hd1, ← hd2, zero_smul, add_zero]
    simp_rw [hpdf_deriv] at hderiv_est
    have hcross_eq : ∫ y, est y j * (s i y * p y) = if i = j then (1 : ℝ) else 0 := by
      rw [show (fun y ↦ est y j * (s i y * p y)) = fun y ↦
          θ j * (s i y * p y) + ∑ k : Fin M, J⁻¹ j k * (s k y * s i y * p y) from
        funext fun y ↦ by
          simp only [est, affineScoreRealEst_apply, J, s, p, Matrix.mulVec, dotProduct, add_mul,
            Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring,
        MeasureTheory.integral_add ((hs_int i).1.const_mul _)
          (MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hs_mul_int k i).const_mul _),
        MeasureTheory.integral_const_mul, (hs_int i).2, mul_zero, zero_add,
        MeasureTheory.integral_finsetSum _ fun k _ ↦ (hs_mul_int k i).const_mul _]
      have hmul_id : (∑ k : Fin M, J⁻¹ j k * J k i) = if i = j then 1 else 0 := by
        have hid : (J⁻¹ * J) j i = (1 : Matrix (Fin M) (Fin M) ℝ) j i := by
          rw [Matrix.nonsing_inv_mul _ hJ_pd.det_pos.ne'.isUnit]
        simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using hid
      calc ∑ k : Fin M, ∫ y, J⁻¹ j k * (s k y * s i y * p y)
          = ∑ k : Fin M, J⁻¹ j k * J k i := Finset.sum_congr rfl fun k _ ↦ by
              rw [MeasureTheory.integral_const_mul]
              exact congrArg (J⁻¹ j k * ·) (fisherInfoReal_apply σ Φ θ k i).symm
        _ = if i = j then 1 else 0 := hmul_id
    rwa [hcross_eq] at hderiv_est
  have hcov : estimatorCovReal σ Φ est θ = J⁻¹ := by
    ext i j
    rw [estimatorCovReal_apply, show (fun y ↦
        (est y i - θ i) * (est y j - θ j) * realIntensityPdf σ Φ θ y) =
        fun y ↦ ∑ k : Fin M, ∑ l : Fin M, (J⁻¹ i k * J⁻¹ j l) * (s k y * s l y * p y) from
      funext fun y ↦ by
        simp only [est, affineScoreRealEst_apply, add_sub_cancel_left, Matrix.mulVec, dotProduct]
        rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
          change J⁻¹ i k * s k y * (J⁻¹ j l * s l y) * p y = _; ring,
      MeasureTheory.integral_finsetSum _ fun k _ ↦
        MeasureTheory.integrable_finsetSum _ fun l _ ↦ (hs_mul_int k l).const_mul _]
    simp_rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ (hs_mul_int _ l).const_mul _,
      MeasureTheory.integral_const_mul]
    have hJinv_symm : ∀ l : Fin M, J⁻¹ l j = J⁻¹ j l := fun l ↦ by
      have h := congr_fun (congr_fun hJ_pd.inv.isHermitian.eq j) l
      simpa [Matrix.conjTranspose_apply] using h
    have hJ_entry : ∀ k l : Fin M, ∫ y, s k y * s l y * p y = J k l := fun k l ↦
      (fisherInfoReal_apply σ Φ θ k l).symm
    simp_rw [hJ_entry]
    have hcalc : (∑ k : Fin M, ∑ l : Fin M, J⁻¹ i k * J⁻¹ j l * J k l) =
        (J⁻¹ * J * J⁻¹) i j := by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hJinv_symm k]; ring
    rw [hcalc, Matrix.nonsing_inv_mul _ hJ_pd.det_pos.ne'.isUnit, Matrix.one_mul]
  exact ⟨est, hest_meas, hest_sq, hunbiased, hJ_pd, hcov⟩

private lemma gaussianPDFReal_one_eq (m x : ℝ) :
    ProbabilityTheory.gaussianPDFReal m (1 : ℝ≥0) x =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(x - m) ^ 2 / 2) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]; congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div]

private lemma gaussianIntensityPdf_one_eq_prod {N : ℕ} (μ y : EuclideanSpace ℝ (Fin N)) :
    gaussianIntensityPdf 1 μ y =
      ∏ n : Fin N, ProbabilityTheory.gaussianPDFReal (μ n) 1 (y n) := by
  rw [gaussianIntensityPdf_def]; simp_rw [gaussianPDFReal_one_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  congr 1
  · calc (2 * Real.pi * 1 ^ 2) ^ (-(N : ℝ) / 2)
        = (2 * Real.pi) ^ ((-(1 : ℝ) / 2) * (N : ℝ)) := by congr 1 <;> ring
      _ = ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ (N : ℝ) := Real.rpow_mul (by positivity) _ _
      _ = ((2 * Real.pi) ^ (-(1 : ℝ) / 2)) ^ N := Real.rpow_natCast _ N
  · congr 1; rw [EuclideanSpace.real_norm_sq_eq, one_pow, mul_one, ← Finset.sum_div,
      Finset.sum_neg_distrib]; rfl

private lemma integral_euclid3_prod (f : Fin 3 → ℝ → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin 3), (∏ k : Fin 3, f k (y k)) =
      ∏ k : Fin 3, ∫ x : ℝ, f k x := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod f

private lemma integral_sign_mul_gaussianPDFReal_zero :
    ∫ u : ℝ, (if 0 ≤ u then (1 : ℝ) else -1) * ProbabilityTheory.gaussianPDFReal 0 1 u = 0 := by
  let f : ℝ → ℝ := fun u ↦
    (if 0 ≤ u then (1 : ℝ) else -1) * ProbabilityTheory.gaussianPDFReal 0 1 u
  have hneg : ∫ u : ℝ, f (-u) = ∫ u : ℝ, f u := MeasureTheory.integral_neg_eq_self f _
  have hae : (fun u : ℝ ↦ f (-u)) =ᵐ[MeasureTheory.volume] (fun u : ℝ ↦ -f u) := by
    have h0 : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ 0 := by rw [MeasureTheory.ae_iff]; simp
    filter_upwards [h0] with u hu
    have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 (-u) =
        ProbabilityTheory.gaussianPDFReal 0 1 u := by simp [gaussianPDFReal_one_eq]
    dsimp [f]; rw [hpdf]
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · simp [show 0 ≤ -u by linarith, show ¬ (0 ≤ u) from not_le.mpr hlt]
    · simp [show ¬ (0 ≤ -u) by linarith, show 0 ≤ u from hgt.le]
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_neg] at hneg; linarith

private lemma integral_id_mul_gaussianPDFReal_zero :
    ∫ u : ℝ, u * ProbabilityTheory.gaussianPDFReal 0 1 u = 0 := by
  rw [show (fun u : ℝ ↦ u * ProbabilityTheory.gaussianPDFReal 0 1 u) =
      fun u ↦ ProbabilityTheory.gaussianPDFReal 0 (1 : ℝ≥0) u • u from
    funext fun u ↦ by rw [smul_eq_mul, mul_comm],
    ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    ProbabilityTheory.integral_id_gaussianReal]

private lemma integrable_id_mul_gaussianPDFReal_zero :
    MeasureTheory.Integrable (fun u : ℝ ↦ u * ProbabilityTheory.gaussianPDFReal 0 1 u)
      MeasureTheory.volume := by
  have hid : MeasureTheory.Integrable (fun u : ℝ ↦ u) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    MeasureTheory.integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (MeasureTheory.ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at hid
  exact hid.congr (MeasureTheory.ae_of_all _ fun u ↦ by
    dsimp only; rw [ProbabilityTheory.toReal_gaussianPDF])

private lemma integrable_abs_mul_gaussianPDFReal_zero :
    MeasureTheory.Integrable (fun u : ℝ ↦ |u| * ProbabilityTheory.gaussianPDFReal 0 1 u)
      MeasureTheory.volume := by
  have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 (1 : ℝ≥0)
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    MeasureTheory.integrable_withDensity_iff (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (MeasureTheory.ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)] at habs
  exact habs.congr (MeasureTheory.ae_of_all _ fun u ↦ by
    dsimp only; rw [ProbabilityTheory.toReal_gaussianPDF])

private lemma integral_abs_mul_gaussianPDFReal_zero :
    ∫ u : ℝ, |u| * ProbabilityTheory.gaussianPDFReal 0 1 u = Real.sqrt (2 / Real.pi) := by
  rw [show (fun u : ℝ ↦ |u| * ProbabilityTheory.gaussianPDFReal 0 1 u) =
      fun u ↦ ProbabilityTheory.gaussianPDFReal 0 (1 : ℝ≥0) u • |u| from
    funext fun u ↦ by rw [smul_eq_mul, mul_comm],
    ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    TauCeti.Probability.integral_abs_gaussianReal (1 : ℝ≥0)]
  simp

/-- Bounded `realNormalizedParamSet`-valued non-vacuity witness for the repaired real
Cramér–Rao theorem (`M = 2, N = 3, σ = 1`, `θ₀ = (1, 1)`). -/
theorem exists_bounded_realNormalized_locallyFirstOrderUnbiasedReal :
    ∃ (Φ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (θ₀ : EuclideanSpace ℝ (Fin 2))
      (est : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)),
      Function.Injective (intensityQuotientReal Φ) ∧
      θ₀ ∈ interior (realNormalizedParamSet 2) ∧
      (∀ y, est y ∈ realNormalizedParamSet 2) ∧
      (∀ y (i : Fin 2), 0 < est y i ∧ est y i < 2) ∧
      MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume ∧
      (∀ i : Fin 2, MeasureTheory.Integrable
        (fun y ↦ (est y i) ^ 2 * realIntensityPdf 1 Φ θ₀ y) MeasureTheory.volume) ∧
      IsLocallyFirstOrderUnbiasedReal 1 Φ θ₀ est ∧
      (fisherInfoReal 1 Φ θ₀).PosDef ∧
      (estimatorCovReal 1 Φ est θ₀ - (fisherInfoReal 1 Φ θ₀)⁻¹).PosSemidef ∧
      (fisherInfoReal 1 Φ θ₀)⁻¹.trace ≤
        ∫ y : EuclideanSpace ℝ (Fin 3), ‖est y - θ₀‖ ^ 2 * realIntensityPdf 1 Φ θ₀ y := by
  let Φ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun n ↦ match n with
    | 0 => EuclideanSpace.single 0 1
    | 1 => EuclideanSpace.single 1 1
    | 2 => EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let θ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let α : ℝ := Real.sqrt (2 / Real.pi)
  let c : ℝ := (2 * α)⁻¹
  let sgn : ℝ → ℝ := fun u ↦ if 0 ≤ u then 1 else -1
  let est1d : ℝ → ℝ := fun x ↦ 1 + c * sgn (x - 1)
  let est : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun y ↦
    WithLp.toLp 2 fun i : Fin 2 ↦ est1d (y i.castSucc)
  have hpi_lt : Real.pi < 8 := Real.pi_lt_four.trans (by norm_num)
  have hα_gt : (1 / 2 : ℝ) < α := by
    dsimp [α]; rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num)
      (by rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt : c < 1 := by dsimp [c]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hθ₀_coord : ∀ i : Fin 2, θ₀ i = 1 := fun i ↦ by fin_cases i <;> simp [θ₀]
  have hΦ_inner : ∀ (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)),
      ⟪Φ i.castSucc, θ⟫_ℝ = θ i := fun i θ ↦ by
    fin_cases i <;> simp [Φ, EuclideanSpace.inner_single_left]
  have hΦ_2_inner : ∀ θ : EuclideanSpace ℝ (Fin 2), ⟪Φ 2, θ⟫_ℝ = θ 0 + θ 1 := fun θ ↦ by
    simp [Φ, inner_add_left, EuclideanSpace.inner_single_left]
  have hinj : Function.Injective (intensityQuotientReal Φ) := by
    rw [injective_intensityQuotientReal_iff_isComplementProperty]
    by_contra hnot
    obtain ⟨S, u, hu, v, hv, hSu, hSv⟩ := (not_isComplementProperty_iff Φ).mp hnot
    have hcard : S.card + Sᶜ.card = 3 := by simp
    have htwo : ∀ (T : Finset (Fin 3)) (w : EuclideanSpace ℝ (Fin 2)),
        2 ≤ T.card → (∀ n ∈ T, ⟪Φ n, w⟫_ℝ = 0) → w = 0 := by
      intro T w hT hTw
      have hΦ0 : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪Φ 0, u⟫_ℝ = u 0 := hΦ_inner 0
      have hΦ1 : ∀ u : EuclideanSpace ℝ (Fin 2), ⟪Φ 1, u⟫_ℝ = u 1 := hΦ_inner 1
      have hcompl : Tᶜ.card ≤ 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
      have hw01 : w 0 = 0 ∧ w 1 = 0 := by
        by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T
        · have e0 := hTw 0 h0; have e1 := hTw 1 h1
          rw [hΦ0 w] at e0; rw [hΦ1 w] at e1; exact ⟨e0, e1⟩
        · have h2 : (2 : Fin 3) ∈ T := by
            by_contra h2
            have hlt : 1 < Tᶜ.card := Finset.one_lt_card.mpr
              ⟨1, by simp [h1], 2, by simp [h2], by decide⟩
            omega
          have e0 := hTw 0 h0; have e2 := hTw 2 h2
          rw [hΦ0 w] at e0; rw [hΦ_2_inner w] at e2; exact ⟨e0, by linarith⟩
        · have h2 : (2 : Fin 3) ∈ T := by
            by_contra h2
            have hlt : 1 < Tᶜ.card := Finset.one_lt_card.mpr
              ⟨0, by simp [h0], 2, by simp [h2], by decide⟩
            omega
          have e1 := hTw 1 h1; have e2 := hTw 2 h2
          rw [hΦ1 w] at e1; rw [hΦ_2_inner w] at e2; exact ⟨by linarith, e1⟩
        · have hlt : 1 < Tᶜ.card := Finset.one_lt_card.mpr
            ⟨0, by simp [h0], 1, by simp [h1], by decide⟩
          omega
      ext k; fin_cases k; exacts [hw01.1, hw01.2]
    rcases (by omega : 2 ≤ S.card ∨ 2 ≤ Sᶜ.card) with hS | hSc
    · exact hu (htwo S u hS hSu)
    · exact hv (htwo Sᶜ v hSc hSv)
  have hθ₀_int : θ₀ ∈ interior (realNormalizedParamSet 2) :=
    (mem_interior_realNormalizedParamSet_iff (by norm_num) θ₀).mpr (by
      rw [hθ₀_coord ⟨2 - 1, by norm_num⟩]; norm_num)
  have hest_bounds : ∀ y (i : Fin 2), 0 < est y i ∧ est y i < 2 := fun y i ↦ by
    change 0 < est1d (y i.castSucc) ∧ est1d (y i.castSucc) < 2
    dsimp [est1d, sgn]; split_ifs <;> constructor <;> linarith
  have hest_range : ∀ y, est y ∈ realNormalizedParamSet 2 := fun y ↦
    interior_subset ((mem_interior_realNormalizedParamSet_iff (by norm_num) (est y)).mpr
      (hest_bounds y ⟨2 - 1, by norm_num⟩).1)
  have hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume := by
    have hmeas_1d : Measurable est1d := measurable_const.add (measurable_const.mul
      ((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
        (measurable_id.sub measurable_const)))
    exact ((PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i : Fin 2 ↦
      hmeas_1d.comp (EuclideanSpace.proj i.castSucc).continuous.measurable)).aestronglyMeasurable
  have hp_eq : realIntensityPdf 1 Φ θ₀ = gaussianIntensityPdf 1 (intensityMap Φ θ₀) :=
    funext fun y ↦ realIntensityPdf_def 1 Φ θ₀ y
  have hest_sq : ∀ i : Fin 2, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * realIntensityPdf 1 Φ θ₀ y) MeasureTheory.volume := fun i ↦ by
    rw [hp_eq]
    refine ((integrable_gaussianIntensityPdf zero_lt_one (intensityMap Φ θ₀)).const_mul 4).mono'
      (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hest_meas).pow 2 |>.mul
        (continuous_gaussianIntensityPdf 1 (intensityMap Φ θ₀)).aestronglyMeasurable)
      (MeasureTheory.ae_of_all _ fun y ↦ ?_)
    have hb := hest_bounds y i
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianIntensityPdf_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [hb.1, hb.2]) (gaussianIntensityPdf_nonneg _ _ _)
  have hμ₀_coord : ∀ j : Fin 2, intensityMap Φ θ₀ j.castSucc = 1 := fun j ↦ by
    rw [intensityMap_apply, hΦ_inner j θ₀, hθ₀_coord j]; norm_num
  have hint_est1d_0 : ∫ x : ℝ, est1d x * ProbabilityTheory.gaussianPDFReal 1 1 x = 1 := by
    rw [← MeasureTheory.integral_add_right_eq_self _ (1 : ℝ)]
    have hshift : (fun x : ℝ ↦ est1d (x + 1) * ProbabilityTheory.gaussianPDFReal 1 1 (x + 1)) =
        fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x +
          c * (sgn x * ProbabilityTheory.gaussianPDFReal 0 1 x) := funext fun x ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_add, sub_self]
      dsimp [est1d]; rw [add_sub_cancel_right]; ring
    have hi1 := ProbabilityTheory.integrable_gaussianPDFReal 0 1
    have hi2 : MeasureTheory.Integrable (fun x : ℝ ↦
        c * (sgn x * ProbabilityTheory.gaussianPDFReal 0 1 x)) MeasureTheory.volume :=
      (hi1.mono' (((Measurable.ite measurableSet_Ici measurable_const measurable_const).mul
          (ProbabilityTheory.measurable_gaussianPDFReal 0 1)).aestronglyMeasurable)
        (MeasureTheory.ae_of_all _ fun x ↦ by
          change ‖sgn x * ProbabilityTheory.gaussianPDFReal 0 1 x‖ ≤
            ProbabilityTheory.gaussianPDFReal 0 1 x
          rw [norm_mul, show ‖sgn x‖ = 1 by dsimp [sgn]; split_ifs <;> norm_num, one_mul,
            Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)])
      ).const_mul c
    rw [hshift, MeasureTheory.integral_add hi1 hi2,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      MeasureTheory.integral_const_mul, integral_sign_mul_gaussianPDFReal_zero, mul_zero,
      add_zero]
  have hint_est1d_1 :
      ∫ x : ℝ, est1d x * (x - 1) * ProbabilityTheory.gaussianPDFReal 1 1 x = 1 / 2 := by
    rw [← MeasureTheory.integral_add_right_eq_self _ (1 : ℝ)]
    have hshift : (fun x : ℝ ↦
        est1d (x + 1) * (x + 1 - 1) * ProbabilityTheory.gaussianPDFReal 1 1 (x + 1)) =
        fun x ↦ x * ProbabilityTheory.gaussianPDFReal 0 1 x +
          c * (|x| * ProbabilityTheory.gaussianPDFReal 0 1 x) := funext fun x ↦ by
      rw [ProbabilityTheory.gaussianPDFReal_add, sub_self]
      have hsgn_abs : sgn x * x = |x| := by
        dsimp [sgn]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      dsimp [est1d]; rw [add_sub_cancel_right, ← hsgn_abs]; ring
    rw [hshift, MeasureTheory.integral_add integrable_id_mul_gaussianPDFReal_zero
        (integrable_abs_mul_gaussianPDFReal_zero.const_mul c),
      integral_id_mul_gaussianPDFReal_zero, zero_add, MeasureTheory.integral_const_mul,
      integral_abs_mul_gaussianPDFReal_zero]
    change c * α = 1 / 2; have hα_ne : α ≠ 0 := by linarith
    dsimp [c]; field_simp [hα_ne]
  have hunbiased : IsLocallyFirstOrderUnbiasedReal 1 Φ θ₀ est := by
    intro i j
    have hj_exp : ∫ y, est y j * realIntensityPdf 1 Φ θ₀ y = θ₀ j := by
      have hprod : (fun y : EuclideanSpace ℝ (Fin 3) ↦ est y j * realIntensityPdf 1 Φ θ₀ y) =
          fun y ↦ ∏ k : Fin 3, (if k = j.castSucc then est1d (y k) else 1) *
            ProbabilityTheory.gaussianPDFReal (intensityMap Φ θ₀ k) 1 (y k) := by
        ext y; rw [hp_eq, gaussianIntensityPdf_one_eq_prod, Finset.prod_mul_distrib,
          Finset.prod_ite_eq']; simp only [Finset.mem_univ, ite_true, est]
      rw [hprod, integral_euclid3_prod (fun k x ↦ (if k = j.castSucc then est1d x else 1) *
        ProbabilityTheory.gaussianPDFReal (intensityMap Φ θ₀ k) 1 x)]
      have hfactor : ∀ k : Fin 3,
          (∫ x : ℝ, (if k = j.castSucc then est1d x else 1) *
            ProbabilityTheory.gaussianPDFReal (intensityMap Φ θ₀ k) 1 x) = 1 := fun k ↦ by
        by_cases hk : k = j.castSucc
        · subst hk; simp only [ite_true, hμ₀_coord j]; exact hint_est1d_0
        · simp only [hk, ite_false, one_mul]
          exact ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero
      rw [Finset.prod_eq_one fun k _ ↦ hfactor k, hθ₀_coord j]
    refine ⟨hj_exp, ?_⟩
    have hderiv_est := hasDerivAt_integral_realIntensityPdf zero_lt_one Φ (fun y ↦ est y j) θ₀
      ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hest_meas) (hest_sq j) i
    have hpdf_deriv : ∀ y : EuclideanSpace ℝ (Fin 3), deriv (fun t : ℝ ↦
        realIntensityPdf 1 Φ (θ₀ + t • EuclideanSpace.single i 1) y) 0 =
        (∑ n : Fin 3, (2 * ⟪Φ n, θ₀⟫_ℝ * Φ n i) *
          (y n - intensityMap Φ θ₀ n)) * realIntensityPdf 1 Φ θ₀ y := fun y ↦ by
      rw [(hasDerivAt_realIntensityPdf zero_lt_one Φ θ₀ i y 0).deriv, zero_smul, add_zero,
        one_pow]
      simp_rw [div_one]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ by ring
    simp_rw [hpdf_deriv] at hderiv_est
    have hterm_int : ∀ n : Fin 3, MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (2 * ⟪Φ n, θ₀⟫_ℝ * Φ n i) *
          (est y j * (y n - intensityMap Φ θ₀ n) * realIntensityPdf 1 Φ θ₀ y))
        MeasureTheory.volume := fun n ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (2 * ⟪Φ n, θ₀⟫_ℝ * Φ n i) *
            (est y j * (y n - intensityMap Φ θ₀ n) * realIntensityPdf 1 Φ θ₀ y)) =
          fun y ↦ (2 * ⟪Φ n, θ₀⟫_ℝ * Φ n i) * (est y j * (y n - intensityMap Φ θ₀ n) *
            gaussianIntensityPdf 1 (intensityMap Φ θ₀) y) from
        funext fun y ↦ by rw [congrFun hp_eq y]]
      exact (integrable_mul_mul_pdf_of_sq (gaussianIntensityPdf 1 (intensityMap Φ θ₀))
        (fun y ↦ est y j) (fun y ↦ y n - intensityMap Φ θ₀ n)
        (fun y ↦ gaussianIntensityPdf_nonneg _ _ y)
        (continuous_gaussianIntensityPdf 1 (intensityMap Φ θ₀)).aestronglyMeasurable
        ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hest_meas)
        ((EuclideanSpace.proj n).continuous.sub continuous_const).aestronglyMeasurable
        (by simpa [hp_eq] using hest_sq j) (by simpa [sq] using
          integrable_sub_mul_sub_mul_gaussianIntensityPdf zero_lt_one (intensityMap Φ θ₀) n n)
        ).const_mul _
    have hsum_eq : ∫ y : EuclideanSpace ℝ (Fin 3), est y j *
        ((∑ n : Fin 3, (2 * ⟪Φ n, θ₀⟫_ℝ * Φ n i) * (y n - intensityMap Φ θ₀ n)) *
          realIntensityPdf 1 Φ θ₀ y) = if i = j then (1 : ℝ) else 0 := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ est y j *
          ((∑ n : Fin 3, (2 * ⟪Φ n, θ₀⟫_ℝ * Φ n i) * (y n - intensityMap Φ θ₀ n)) *
            realIntensityPdf 1 Φ θ₀ y)) = fun y ↦ ∑ n : Fin 3,
          (2 * ⟪Φ n, θ₀⟫_ℝ * Φ n i) *
            (est y j * (y n - intensityMap Φ θ₀ n) * realIntensityPdf 1 Φ θ₀ y) from
        funext fun y ↦ by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring,
        MeasureTheory.integral_finsetSum _ fun n _ ↦ hterm_int n]
      have hterm_eval : ∀ n : Fin 3,
          (∫ y : EuclideanSpace ℝ (Fin 3),
            est y j * (y n - intensityMap Φ θ₀ n) * realIntensityPdf 1 Φ θ₀ y) =
            if n = j.castSucc then 1 / 2 else 0 := fun n ↦ by
        by_cases hn : n = j.castSucc
        · subst hn
          have hprod : (fun y : EuclideanSpace ℝ (Fin 3) ↦
              est y j * (y j.castSucc - intensityMap Φ θ₀ j.castSucc) *
                realIntensityPdf 1 Φ θ₀ y) = fun y ↦ ∏ k : Fin 3,
              (if k = j.castSucc then est1d (y k) * (y k - 1) else 1) *
                ProbabilityTheory.gaussianPDFReal (intensityMap Φ θ₀ k) 1 (y k) := by
            ext y; rw [hp_eq, gaussianIntensityPdf_one_eq_prod, Finset.prod_mul_distrib,
              Finset.prod_ite_eq']; simp only [Finset.mem_univ, ite_true, est, hμ₀_coord j]
          rw [hprod, integral_euclid3_prod (fun k x ↦
              (if k = j.castSucc then est1d x * (x - 1) else 1) *
                ProbabilityTheory.gaussianPDFReal (intensityMap Φ θ₀ k) 1 x),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j.castSucc)]
          rw [show (∫ x : ℝ, (if j.castSucc = j.castSucc then est1d x * (x - 1) else 1) *
              ProbabilityTheory.gaussianPDFReal (intensityMap Φ θ₀ j.castSucc) 1 x) = 1 / 2 by
                simp only [ite_true, hμ₀_coord j]; exact hint_est1d_1,
            Finset.prod_eq_one fun k hk ↦ by
              simp only [(Finset.mem_erase.mp hk).1, ite_false, one_mul]
              exact ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]
        · have hprod : (fun y : EuclideanSpace ℝ (Fin 3) ↦
              est y j * (y n - intensityMap Φ θ₀ n) * realIntensityPdf 1 Φ θ₀ y) = fun y ↦
              ∏ k : Fin 3, (if k = j.castSucc then est1d (y k) else
                if k = n then y k - intensityMap Φ θ₀ k else 1) *
                ProbabilityTheory.gaussianPDFReal (intensityMap Φ θ₀ k) 1 (y k) := by
            ext y; rw [hp_eq, gaussianIntensityPdf_one_eq_prod, Finset.prod_mul_distrib]
            congr 1; dsimp [est]; rw [Fin.prod_univ_three]
            fin_cases j <;> fin_cases n <;> simp_all; ring
          rw [hprod, integral_euclid3_prod (fun k x ↦ (if k = j.castSucc then est1d x else
              if k = n then x - intensityMap Φ θ₀ k else 1) *
              ProbabilityTheory.gaussianPDFReal (intensityMap Φ θ₀ k) 1 x),
            ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]
          refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
          simp only [hn, ite_false, ite_true]
          rw [← MeasureTheory.integral_add_right_eq_self _ (intensityMap Φ θ₀ n),
            show (fun x : ℝ ↦ (x + intensityMap Φ θ₀ n - intensityMap Φ θ₀ n) *
              ProbabilityTheory.gaussianPDFReal (intensityMap Φ θ₀ n) 1
                (x + intensityMap Φ θ₀ n)) =
              fun x ↦ x * ProbabilityTheory.gaussianPDFReal 0 1 x from funext fun x ↦ by
                rw [ProbabilityTheory.gaussianPDFReal_add, sub_self, add_sub_cancel_right],
            integral_id_mul_gaussianPDFReal_zero]
      simp_rw [MeasureTheory.integral_const_mul, hterm_eval]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hΦjj : ⟪Φ j.castSucc, θ₀⟫_ℝ = 1 := by rw [hΦ_inner j θ₀, hθ₀_coord j]
      have hΦji : Φ j.castSucc i = if i = j then 1 else 0 := by
        fin_cases i <;> fin_cases j <;> simp [Φ]
      rw [hΦjj, hΦji]; split_ifs <;> norm_num
    rw [hsum_eq] at hderiv_est; exact hderiv_est
  have hcr := posSemidef_estimatorCovReal_sub_fisherInfoReal_inv_of_locallyFirstOrderUnbiased
    zero_lt_one Φ est hest_meas hunbiased hest_sq
  exact ⟨Φ, θ₀, est, hinj, hθ₀_int, hest_range, hest_bounds, hest_meas, hest_sq, hunbiased,
    hcr.1, hcr.2, mse_ge_trace_fisherInfoReal_inv_of_locallyFirstOrderUnbiased
      zero_lt_one Φ est hest_meas hunbiased hest_sq⟩

end RealNonVacuityWitnesses

end Papers.arxiv_1302_4618

end
