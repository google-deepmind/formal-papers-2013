module

public import Papers.arxiv_1302_4618.ComplexCramerRao

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_1302_4618.RankNullity4M4
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Non-Vacuity Witnesses for Complex First-Order Local Unbiasedness

Concrete non-vacuity constructions for the repaired complex phase-retrieval Cramér–Rao bound
(`arXiv:1302.4618`, Section 3.2), proved under standard Lean axioms:

- An equality-achieving affine score estimator `affineScoreComplexEst`, showing that for every
  injective complex measurement ensemble `Φ`, `1 ≤ M`, `0 < σ`, and
  `θ ∈ complexParamRelInterior M`, the estimator is continuous, vanishes in the `(2M - 1)`-th
  coordinate, is first-order locally unbiased (`IsLocallyFirstOrderUnbiasedComplex`), and attains
  `reducedEstimatorCovComplex σ Φ est θ = (reducedFisherInfoComplex σ Φ θ)⁻¹`
  (`exists_affineScoreComplexEst_eq_cramer_rao`), instantiated on `balanFourFrame2D`
  (`exists_balanFourFrame2D_affineScoreComplexEst`).
- A bounded `complexParamRelInterior 2`-valued (hence `complexNormalizedParamSet 2`-valued)
  locally first-order unbiased estimator on `balanFourFrame2D` at `θ₀ = (1, 1, 0, 0)`
  (`exists_bounded_complexNormalized_locallyFirstOrderUnbiasedComplex`).

## Main declarations

* `Papers.«arxiv-1302.4618».affineScoreComplexEst`,
  `Papers.«arxiv-1302.4618».affineScoreComplexEst_def`,
  `Papers.«arxiv-1302.4618».affineScoreComplexEst_apply_castLE`,
  `Papers.«arxiv-1302.4618».affineScoreComplexEst_last_eq_zero`,
  `Papers.«arxiv-1302.4618».exists_affineScoreComplexEst_eq_cramer_rao`,
  `Papers.«arxiv-1302.4618».exists_balanFourFrame2D_affineScoreComplexEst`,
  `Papers.«arxiv-1302.4618».exists_bounded_complexNormalized_locallyFirstOrderUnbiasedComplex`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex`:
  Section 3.2 (L1403–1469, `\label{thm.complex random stability}`).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix Topology NNReal

namespace Papers.arxiv_1302_4618

/-! ### Non-Vacuity Witnesses for Complex First-Order Local Unbiasedness -/

section ComplexNonVacuityWitnesses

/-- Affine score estimator in `ℝ^{2M}`: adds `J̃(θ)⁻¹ ∇̃_θ log f(y; θ)` to the first `2M - 1`
coordinates of `θ` and sets the `(2M - 1)`-th coordinate to `0`. -/
def affineScoreComplexEst {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin (2 * M)) :=
  WithLp.toLp 2 fun k : Fin (2 * M) ↦
    if hk : (k : ℕ) < 2 * M - 1 then
      θ k + ((reducedFisherInfoComplex σ Φ θ)⁻¹ *ᵥ fun i : Fin (2 * M - 1) ↦
        deriv (fun t : ℝ ↦ Real.log (complexIntensityPdf σ Φ
          (θ + t • EuclideanSpace.single (Fin.castLE (Nat.sub_le (2 * M) 1) i) 1) y)) 0)
        ⟨k, hk⟩
    else 0

/-- Definitional unfolding of `affineScoreComplexEst`. -/
theorem affineScoreComplexEst_def {M N : ℕ} (σ : ℝ) (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (θ : EuclideanSpace ℝ (Fin (2 * M))) (y : EuclideanSpace ℝ (Fin N)) :
    affineScoreComplexEst σ Φ θ y = WithLp.toLp 2 fun k : Fin (2 * M) ↦
      if hk : (k : ℕ) < 2 * M - 1 then
        θ k + ((reducedFisherInfoComplex σ Φ θ)⁻¹ *ᵥ fun i : Fin (2 * M - 1) ↦
          deriv (fun t : ℝ ↦ Real.log (complexIntensityPdf σ Φ
            (θ + t • EuclideanSpace.single (Fin.castLE (Nat.sub_le (2 * M) 1) i) 1) y)) 0)
          ⟨k, hk⟩
      else 0 := by rfl

/-- Evaluation of `affineScoreComplexEst` on the first `2M - 1` coordinates. -/
@[simp, grind =] theorem affineScoreComplexEst_apply_castLE {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (y : EuclideanSpace ℝ (Fin N)) (j : Fin (2 * M - 1)) :
    affineScoreComplexEst σ Φ θ y (Fin.castLE (Nat.sub_le (2 * M) 1) j) =
      θ (Fin.castLE (Nat.sub_le (2 * M) 1) j) +
        ((reducedFisherInfoComplex σ Φ θ)⁻¹ *ᵥ fun i : Fin (2 * M - 1) ↦
          deriv (fun t : ℝ ↦ Real.log (complexIntensityPdf σ Φ
            (θ + t • EuclideanSpace.single (Fin.castLE (Nat.sub_le (2 * M) 1) i) 1) y)) 0) j := by
  change (if hk : (j : ℕ) < 2 * M - 1 then _ else 0) = _
  simp [j.isLt]

/-- Evaluation of `affineScoreComplexEst` on the `(2M - 1)`-th coordinate (`1 ≤ M`). -/
@[simp, grind =] theorem affineScoreComplexEst_last_eq_zero {M N : ℕ} (hM : 1 ≤ M) (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (θ : EuclideanSpace ℝ (Fin (2 * M)))
    (y : EuclideanSpace ℝ (Fin N)) :
    affineScoreComplexEst σ Φ θ y ⟨2 * M - 1, by omega⟩ = 0 := by
  change (if hk : 2 * M - 1 < 2 * M - 1 then _ else 0) = 0; simp

/-- For any injective complex ensemble `Φ`, `1 ≤ M`, `0 < σ`, and `θ ∈ complexParamRelInterior M`,
`affineScoreComplexEst σ Φ θ` is continuous, vanishes in coordinate `2M - 1`, has finite second
moment, is first-order locally unbiased at `θ`, and achieves equality
`reducedEstimatorCovComplex σ Φ est θ = (reducedFisherInfoComplex σ Φ θ)⁻¹`. -/
theorem exists_affineScoreComplexEst_eq_cramer_rao {M N : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ)
    {Φ : Fin N → EuclideanSpace ℂ (Fin M)}
    (hinj : Function.Injective (intensityQuotientComplex Φ))
    {θ : EuclideanSpace ℝ (Fin (2 * M))} (hθ : θ ∈ complexParamRelInterior M) :
    ∃ est : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (2 * M)),
      (∀ y, est y ⟨2 * M - 1, by omega⟩ = 0) ∧
      MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume ∧
      (∀ i : Fin (2 * M), MeasureTheory.Integrable
        (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume) ∧
      IsLocallyFirstOrderUnbiasedComplex σ Φ θ est ∧
      (reducedFisherInfoComplex σ Φ θ).PosDef ∧
      reducedEstimatorCovComplex σ Φ est θ = (reducedFisherInfoComplex σ Φ θ)⁻¹ := by
  let est := affineScoreComplexEst σ Φ θ
  let e : Fin (2 * M - 1) → Fin (2 * M) := Fin.castLE (Nat.sub_le (2 * M) 1)
  let J := reducedFisherInfoComplex σ Φ θ
  let s : Fin (2 * M - 1) → EuclideanSpace ℝ (Fin N) → ℝ := fun k y ↦ deriv (fun t : ℝ ↦
    Real.log (complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single (e k) 1) y)) 0
  let p := complexIntensityPdf σ Φ θ
  let μ₀ := intensityMap Φ ((realImagStack M).symm θ)
  have hp_eq : p = gaussianIntensityPdf σ μ₀ := funext fun y ↦ complexIntensityPdf_def σ Φ θ y
  have hJ_pd : J.PosDef := posDef_reducedFisherInfoComplex hM hσ hinj hθ
  have hest_lt : ∀ (j' : Fin (2 * M - 1)) (y : EuclideanSpace ℝ (Fin N)),
      est y (e j') = θ (e j') + ∑ k : Fin (2 * M - 1), J⁻¹ j' k * s k y := fun j' y ↦ by
    change affineScoreComplexEst σ Φ θ y (Fin.castLE (Nat.sub_le (2 * M) 1) j') = _
    rw [affineScoreComplexEst_apply_castLE]; rfl
  have hs_eq : ∀ k y, s k y =
      ∑ n : Fin N, (2 * fisherPsiComplex Φ θ (e k) n / σ ^ 2) * (y n - μ₀ n) := fun k y ↦ by
    have hd := (hasDerivAt_log_complexIntensityPdf hσ Φ θ (e k) y 0).deriv
    change s k y = _ at hd; rw [hd]
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [fisherPsiComplex_apply, μ₀, zero_smul, add_zero]; ring
  have hs_cont : ∀ k, Continuous (s k) := fun k ↦ by
    rw [show s k = fun y ↦ ∑ n : Fin N, (2 * fisherPsiComplex Φ θ (e k) n / σ ^ 2) *
      (y n - μ₀ n) from funext (hs_eq k)]
    fun_prop
  have hest_cont : Continuous est := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    by_cases hk : (k : ℕ) < 2 * M - 1
    · simp only [hk, dite_true]
      have hsum : Continuous fun y ↦ (J⁻¹ *ᵥ fun i ↦ s i y) ⟨k, hk⟩ := by
        simp only [Matrix.mulVec, dotProduct]
        have hc : ∀ i, Continuous (s i) := hs_cont
        fun_prop
      exact continuous_const.add hsum
    · simp only [hk, dite_false]; exact continuous_const
  have hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume :=
    hest_cont.aestronglyMeasurable
  have hp_int : MeasureTheory.Integrable p MeasureTheory.volume := by
    rw [hp_eq]; exact integrable_gaussianIntensityPdf hσ μ₀
  have hs_int : ∀ k, MeasureTheory.Integrable (fun y ↦ s k y * p y) MeasureTheory.volume ∧
      ∫ y, s k y * p y = 0 := fun k ↦ by
    have hfn : (fun y ↦ s k y * p y) = fun y ↦ ∑ n : Fin N,
        (2 * fisherPsiComplex Φ θ (e k) n / σ ^ 2) *
          ((y n - μ₀ n) * gaussianIntensityPdf σ μ₀ y) := by
      ext y; rw [hs_eq k y, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [congrFun hp_eq y]; ring
    have hi : MeasureTheory.Integrable (fun y ↦ s k y * p y) MeasureTheory.volume := by
      rw [hfn]; exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
        (integrable_sub_mul_gaussianIntensityPdf hσ μ₀ n).const_mul _
    refine ⟨hi, ?_⟩
    rw [hfn, MeasureTheory.integral_finsetSum _ fun n _ ↦
      (integrable_sub_mul_gaussianIntensityPdf hσ μ₀ n).const_mul _]
    exact Finset.sum_eq_zero fun n _ ↦ by
      rw [MeasureTheory.integral_const_mul, integral_sub_mul_gaussianIntensityPdf hσ μ₀ n, mul_zero]
  have hs_mul_int : ∀ k l,
      MeasureTheory.Integrable (fun y ↦ s k y * s l y * p y) MeasureTheory.volume := fun k l ↦ by
    have hfn : (fun y ↦ s k y * s l y * p y) = fun y ↦ ∑ n : Fin N, ∑ n' : Fin N,
        ((2 * fisherPsiComplex Φ θ (e k) n / σ ^ 2) *
          (2 * fisherPsiComplex Φ θ (e l) n' / σ ^ 2)) *
          ((y n - μ₀ n) * (y n' - μ₀ n') * gaussianIntensityPdf σ μ₀ y) := by
      ext y; rw [hs_eq k y, hs_eq l y, Finset.sum_mul]; simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ by
        rw [congrFun hp_eq y]; ring
    rw [hfn]
    exact MeasureTheory.integrable_finsetSum _ fun n _ ↦ MeasureTheory.integrable_finsetSum _
      fun n' _ ↦ (integrable_sub_mul_sub_mul_gaussianIntensityPdf hσ μ₀ n n').const_mul _
  have hest_last : ∀ y, est y ⟨2 * M - 1, by omega⟩ = 0 := fun y ↦
    affineScoreComplexEst_last_eq_zero hM σ Φ θ y
  have hest_sq : ∀ i : Fin (2 * M), MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) MeasureTheory.volume := fun i ↦ by
    by_cases hi : (i : ℕ) < 2 * M - 1
    · let j : Fin (2 * M - 1) := ⟨i, hi⟩
      have hij : i = e j := Fin.ext rfl
      have hdiff_sq : MeasureTheory.Integrable
          (fun y ↦ (∑ k : Fin (2 * M - 1), J⁻¹ j k * s k y) ^ 2 * p y) MeasureTheory.volume := by
        rw [show (fun y ↦ (∑ k : Fin (2 * M - 1), J⁻¹ j k * s k y) ^ 2 * p y) =
            fun y ↦ ∑ k : Fin (2 * M - 1), ∑ l : Fin (2 * M - 1),
              (J⁻¹ j k * J⁻¹ j l) * (s k y * s l y * p y) from funext fun y ↦ by
          rw [sq, Finset.sum_mul]; simp only [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
        exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ MeasureTheory.integrable_finsetSum _
          fun l _ ↦ (hs_mul_int k l).const_mul _
      have hdiff_lin : MeasureTheory.Integrable
          (fun y ↦ (∑ k : Fin (2 * M - 1), J⁻¹ j k * s k y) * p y) MeasureTheory.volume := by
        rw [show (fun y ↦ (∑ k : Fin (2 * M - 1), J⁻¹ j k * s k y) * p y) =
            fun y ↦ ∑ k : Fin (2 * M - 1), J⁻¹ j k * (s k y * p y) from funext fun y ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
        exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hs_int k).1.const_mul _
      rw [show (fun y ↦ (est y i) ^ 2 * complexIntensityPdf σ Φ θ y) = fun y ↦
          (θ (e j)) ^ 2 * p y +
            (2 * θ (e j)) * ((∑ k : Fin (2 * M - 1), J⁻¹ j k * s k y) * p y) +
            (∑ k : Fin (2 * M - 1), J⁻¹ j k * s k y) ^ 2 * p y from funext fun y ↦ by
        rw [hij, hest_lt j y]; ring]
      exact ((hp_int.const_mul _).add (hdiff_lin.const_mul _)).add hdiff_sq
    · have hilt := i.isLt
      have hilast : i = ⟨2 * M - 1, by omega⟩ := Fin.ext (by simp; omega)
      simp [hilast, hest_last]
  have hunbiased : IsLocallyFirstOrderUnbiasedComplex σ Φ θ est := by
    have hexp : ∀ j : Fin (2 * M), ∫ y, est y j * complexIntensityPdf σ Φ θ y = θ j := fun j ↦ by
      by_cases hj : (j : ℕ) < 2 * M - 1
      · let j' : Fin (2 * M - 1) := ⟨j, hj⟩
        have hjj : j = e j' := Fin.ext rfl
        rw [hjj, show (fun y ↦ est y (e j') * complexIntensityPdf σ Φ θ y) = fun y ↦
            θ (e j') * p y + ∑ k : Fin (2 * M - 1), J⁻¹ j' k * (s k y * p y) from
          funext fun y ↦ by
            rw [hest_lt j' y, add_mul, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring,
          MeasureTheory.integral_add (hp_int.const_mul _)
            (MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hs_int k).1.const_mul _),
          MeasureTheory.integral_const_mul,
          show ∫ y, p y = 1 from by rw [hp_eq]; exact integral_gaussianIntensityPdf hσ μ₀,
          mul_one, MeasureTheory.integral_finsetSum _ fun k _ ↦ (hs_int k).1.const_mul _]
        simp [MeasureTheory.integral_const_mul, fun k ↦ (hs_int k).2]
      · have hjlt := j.isLt
        have hjlast : j = ⟨2 * M - 1, by omega⟩ := Fin.ext (by simp; omega)
        simp [hjlast, hest_last, ((mem_complexParamRelInterior_iff.mp hθ) hM).2]
    rw [isLocallyFirstOrderUnbiasedComplex_def]
    refine ⟨hexp, fun i j ↦ ?_⟩
    have hderiv_est := hasDerivAt_integral_complexIntensityPdf hσ Φ (fun y ↦ est y j) θ
      ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hest_meas) (hest_sq j) (e i)
    have hpdf_deriv : ∀ y, deriv (fun t : ℝ ↦
        complexIntensityPdf σ Φ (θ + t • EuclideanSpace.single (e i) 1) y) 0 =
        s i y * p y := fun y ↦ by
      have hd1 := (hasDerivAt_complexIntensityPdf hσ Φ θ (e i) y 0).deriv
      have hd2 := (hasDerivAt_log_complexIntensityPdf hσ Φ θ (e i) y 0).deriv
      rw [hd1, ← hd2, zero_smul, add_zero]
    simp_rw [hpdf_deriv] at hderiv_est
    by_cases hj : (j : ℕ) < 2 * M - 1
    · let j' : Fin (2 * M - 1) := ⟨j, hj⟩
      have hjj : j = e j' := Fin.ext rfl
      have hcross_eq : ∫ y, est y j * (s i y * p y) =
          if e i = j then (1 : ℝ) else 0 := by
        rw [hjj, show (fun y ↦ est y (e j') * (s i y * p y)) = fun y ↦
            θ (e j') * (s i y * p y) +
              ∑ k : Fin (2 * M - 1), J⁻¹ j' k * (s k y * s i y * p y) from
          funext fun y ↦ by
            rw [hest_lt j' y, add_mul, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring,
          MeasureTheory.integral_add ((hs_int i).1.const_mul _)
            (MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hs_mul_int k i).const_mul _),
          MeasureTheory.integral_const_mul, (hs_int i).2, mul_zero, zero_add,
          MeasureTheory.integral_finsetSum _ fun k _ ↦ (hs_mul_int k i).const_mul _]
        have hmul_id : (∑ k : Fin (2 * M - 1), J⁻¹ j' k * J k i) =
            if e i = e j' then 1 else 0 := by
          have hid : (J⁻¹ * J) j' i = (1 : Matrix (Fin (2 * M - 1)) (Fin (2 * M - 1)) ℝ) j' i := by
            rw [Matrix.nonsing_inv_mul _ hJ_pd.det_pos.ne'.isUnit]
          simpa [Matrix.mul_apply, Matrix.one_apply, e, Fin.ext_iff, eq_comm] using hid
        calc ∑ k : Fin (2 * M - 1), ∫ y, J⁻¹ j' k * (s k y * s i y * p y)
            = ∑ k : Fin (2 * M - 1), J⁻¹ j' k * J k i := Finset.sum_congr rfl fun k _ ↦ by
                rw [MeasureTheory.integral_const_mul]; congr 1
                change ∫ y, s k y * s i y * p y = J k i
                rw [show J k i = fisherInfoComplex σ Φ θ (e k) (e i) from
                  reducedFisherInfoComplex_apply σ Φ θ k i, fisherInfoComplex_apply]
          _ = if e i = e j' then 1 else 0 := hmul_id
      rwa [hcross_eq] at hderiv_est
    · have hjlt := j.isLt
      have hjlast : j = ⟨2 * M - 1, by omega⟩ := Fin.ext (by simp; omega)
      have hne : e i ≠ j := fun heq ↦ by
        have hv := congrArg Fin.val heq; simp [e, hjlast] at hv; omega
      rw [show (if Fin.castLE (Nat.sub_le (2 * M) 1) i = j then (1 : ℝ) else 0) = 0 from
        ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      simpa [hjlast, hest_last] using hderiv_est
  have hcov : reducedEstimatorCovComplex σ Φ est θ = J⁻¹ := by
    ext i j
    rw [reducedEstimatorCovComplex_apply, estimatorCovMatrix_apply]
    rw [show (fun y ↦ (est y (e i) - θ (e i)) * (est y (e j) - θ (e j)) *
          complexIntensityPdf σ Φ θ y) =
        fun y ↦ ∑ k : Fin (2 * M - 1), ∑ l : Fin (2 * M - 1),
          (J⁻¹ i k * J⁻¹ j l) * (s k y * s l y * p y) from funext fun y ↦ by
      rw [hest_lt i y, hest_lt j y, add_sub_cancel_left, add_sub_cancel_left,
        Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring,
      MeasureTheory.integral_finsetSum _ fun k _ ↦
        MeasureTheory.integrable_finsetSum _ fun l _ ↦ (hs_mul_int k l).const_mul _]
    simp_rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ (hs_mul_int _ l).const_mul _,
      MeasureTheory.integral_const_mul]
    have hJinv_symm : ∀ l : Fin (2 * M - 1), J⁻¹ l j = J⁻¹ j l := fun l ↦ by
      have h := congr_fun (congr_fun hJ_pd.inv.isHermitian.eq j) l
      simpa [Matrix.conjTranspose_apply] using h
    have hJ_entry : ∀ k l : Fin (2 * M - 1), ∫ y, s k y * s l y * p y = J k l := fun k l ↦ by
      rw [show J k l = fisherInfoComplex σ Φ θ (e k) (e l) from
        reducedFisherInfoComplex_apply σ Φ θ k l, fisherInfoComplex_apply]
    simp_rw [hJ_entry]
    have hcalc : (∑ k : Fin (2 * M - 1), ∑ l : Fin (2 * M - 1),
        J⁻¹ i k * J⁻¹ j l * J k l) = (J⁻¹ * J * J⁻¹) i j := by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hJinv_symm k]; ring
    rw [hcalc, Matrix.nonsing_inv_mul _ hJ_pd.det_pos.ne'.isUnit, Matrix.one_mul]
  exact ⟨est, hest_last, hest_meas, hest_sq, hunbiased, hJ_pd, hcov⟩

/-- Concrete equality-achieving affine score witness on `balanFourFrame2D` (`M = 2, N = 4, σ = 1`).
-/
theorem exists_balanFourFrame2D_affineScoreComplexEst :
    ∃ (Φ : Fin 4 → EuclideanSpace ℂ (Fin 2)) (θ₀ : EuclideanSpace ℝ (Fin 4))
      (est : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      Function.Injective (intensityQuotientComplex Φ) ∧
      θ₀ ∈ complexParamRelInterior 2 ∧
      (∀ y, est y 3 = 0) ∧
      MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume ∧
      (∀ i : Fin 4, MeasureTheory.Integrable
        (fun y ↦ (est y i) ^ 2 * complexIntensityPdf 1 Φ θ₀ y) MeasureTheory.volume) ∧
      IsLocallyFirstOrderUnbiasedComplex 1 Φ θ₀ est ∧
      (reducedFisherInfoComplex 1 Φ θ₀).PosDef ∧
      reducedEstimatorCovComplex 1 Φ est θ₀ = (reducedFisherInfoComplex 1 Φ θ₀)⁻¹ := by
  let θ₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hθ₀ : θ₀ ∈ complexParamRelInterior 2 :=
    mem_complexParamRelInterior_iff.mpr fun _ ↦ by simp [θ₀]
  obtain ⟨est, hlast, hm, hsq, hu, hpd, hcov⟩ := exists_affineScoreComplexEst_eq_cramer_rao
    (by omega) zero_lt_one injective_intensityQuotientComplex_balanFourFrame2D hθ₀
  exact ⟨balanFourFrame2D, θ₀, est, injective_intensityQuotientComplex_balanFourFrame2D, hθ₀,
    hlast, hm, hsq, hu, hpd, hcov⟩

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

private lemma integral_euclid4_prod (f : Fin 4 → ℝ → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin 4), (∏ k : Fin 4, f k (y k)) =
      ∏ k : Fin 4, ∫ x : ℝ, f k x := by
  rw [← (PiLp.volume_preserving_toLp (Fin 4)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableEmbedding]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod f

private lemma integral_sign_mul_gaussianPDFReal_sub (m : ℝ) :
    ∫ u : ℝ, (if 0 ≤ u - m then (1 : ℝ) else -1) * ProbabilityTheory.gaussianPDFReal m 1 u = 0 := by
  rw [← MeasureTheory.integral_add_right_eq_self _ m]
  simp_rw [ProbabilityTheory.gaussianPDFReal_add, sub_self, add_sub_cancel_right]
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

private lemma integral_sign_mul_sub_gaussianPDFReal_sub (m : ℝ) :
    ∫ u : ℝ, (if 0 ≤ u - m then (1 : ℝ) else -1) * (u - m) *
        ProbabilityTheory.gaussianPDFReal m 1 u = Real.sqrt (2 / Real.pi) := by
  rw [← MeasureTheory.integral_add_right_eq_self _ m]
  have heq : (fun x : ℝ ↦ (if 0 ≤ x + m - m then (1 : ℝ) else -1) * (x + m - m) *
      ProbabilityTheory.gaussianPDFReal m 1 (x + m)) =
      fun x ↦ ProbabilityTheory.gaussianPDFReal 0 (1 : ℝ≥0) x • |x| := funext fun x ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_add, sub_self, add_sub_cancel_right, smul_eq_mul]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h, mul_comm]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h), mul_comm]
  rw [heq, ← ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    TauCeti.Probability.integral_abs_gaussianReal (1 : ℝ≥0)]
  simp

private lemma integrable_sgn_gaussianIntensityPdf4 (m : EuclideanSpace ℝ (Fin 4)) (n₀ : Fin 4) :
    MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
      (if 0 ≤ y n₀ - m n₀ then (1 : ℝ) else -1) * gaussianIntensityPdf 1 m y)
      MeasureTheory.volume := by
  let sgn : ℝ → ℝ := fun u ↦ if 0 ≤ u then 1 else -1
  refine (integrable_gaussianIntensityPdf zero_lt_one m).mono'
    ((((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
      ((EuclideanSpace.proj n₀).continuous.measurable.sub measurable_const)).aestronglyMeasurable
      ).mul (continuous_gaussianIntensityPdf 1 m).aestronglyMeasurable)
    (MeasureTheory.ae_of_all _ fun y ↦ ?_)
  change ‖sgn (y n₀ - m n₀) * gaussianIntensityPdf 1 m y‖ ≤ gaussianIntensityPdf 1 m y
  rw [norm_mul, show ‖sgn (y n₀ - m n₀)‖ = 1 by dsimp [sgn]; split_ifs <;> norm_num, one_mul,
    Real.norm_of_nonneg (gaussianIntensityPdf_nonneg _ _ _)]

private lemma integral_sgn_gaussianIntensityPdf4 (m : EuclideanSpace ℝ (Fin 4)) (n₀ : Fin 4) :
    ∫ y : EuclideanSpace ℝ (Fin 4),
      (if 0 ≤ y n₀ - m n₀ then (1 : ℝ) else -1) * gaussianIntensityPdf 1 m y = 0 := by
  let sgn : ℝ → ℝ := fun u ↦ if 0 ≤ u then 1 else -1
  have hprod : (fun y : EuclideanSpace ℝ (Fin 4) ↦
      sgn (y n₀ - m n₀) * gaussianIntensityPdf 1 m y) = fun y ↦ ∏ k : Fin 4,
      (if k = n₀ then sgn (y k - m k) else 1) *
        ProbabilityTheory.gaussianPDFReal (m k) 1 (y k) := by
    ext y; rw [gaussianIntensityPdf_one_eq_prod, Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  rw [hprod, integral_euclid4_prod (fun k x ↦
    (if k = n₀ then sgn (x - m k) else 1) * ProbabilityTheory.gaussianPDFReal (m k) 1 x)]
  refine Finset.prod_eq_zero (Finset.mem_univ n₀) ?_
  simp only [ite_true]; exact integral_sign_mul_gaussianPDFReal_sub (m n₀)

private lemma integrable_sgn_sub_mul_gaussianIntensityPdf4 (m : EuclideanSpace ℝ (Fin 4))
    (n₀ n : Fin 4) :
    MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
      (if 0 ≤ y n₀ - m n₀ then (1 : ℝ) else -1) * (y n - m n) * gaussianIntensityPdf 1 m y)
      MeasureTheory.volume := by
  have hsgn_meas : MeasureTheory.AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ if 0 ≤ y n₀ - m n₀ then (1 : ℝ) else -1)
      MeasureTheory.volume :=
    ((Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
      ((EuclideanSpace.proj n₀).continuous.measurable.sub measurable_const)).aestronglyMeasurable
  have hsgn_sq : MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
      (if 0 ≤ y n₀ - m n₀ then (1 : ℝ) else -1) ^ 2 * gaussianIntensityPdf 1 m y)
      MeasureTheory.volume := by
    simpa [show ∀ u : ℝ, (if 0 ≤ u then (1 : ℝ) else -1) ^ 2 = 1 from
      fun u ↦ by split_ifs <;> norm_num] using integrable_gaussianIntensityPdf zero_lt_one m
  exact integrable_mul_mul_pdf_of_sq (gaussianIntensityPdf 1 m) _ (fun y ↦ y n - m n)
    (gaussianIntensityPdf_nonneg 1 m) (continuous_gaussianIntensityPdf 1 m).aestronglyMeasurable
    hsgn_meas ((EuclideanSpace.proj n).continuous.sub continuous_const).aestronglyMeasurable
    hsgn_sq (by simpa [sq] using integrable_sub_mul_sub_mul_gaussianIntensityPdf zero_lt_one m n n)

private lemma integral_sgn_sub_mul_gaussianIntensityPdf4 (m : EuclideanSpace ℝ (Fin 4))
    (n₀ n : Fin 4) :
    ∫ y : EuclideanSpace ℝ (Fin 4),
      (if 0 ≤ y n₀ - m n₀ then (1 : ℝ) else -1) * (y n - m n) * gaussianIntensityPdf 1 m y =
        if n = n₀ then Real.sqrt (2 / Real.pi) else 0 := by
  let sgn : ℝ → ℝ := fun u ↦ if 0 ≤ u then 1 else -1
  by_cases hn : n = n₀
  · subst hn; simp only [ite_true]
    have hprod : (fun y : EuclideanSpace ℝ (Fin 4) ↦
        sgn (y n - m n) * (y n - m n) * gaussianIntensityPdf 1 m y) = fun y ↦ ∏ k : Fin 4,
        (if k = n then sgn (y k - m k) * (y k - m k) else 1) *
          ProbabilityTheory.gaussianPDFReal (m k) 1 (y k) := by
      ext y; rw [gaussianIntensityPdf_one_eq_prod, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp [mul_assoc]
    rw [hprod, integral_euclid4_prod (fun k x ↦
        (if k = n then sgn (x - m k) * (x - m k) else 1) *
          ProbabilityTheory.gaussianPDFReal (m k) 1 x),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
    rw [show (∫ x : ℝ, (if n = n then sgn (x - m n) * (x - m n) else 1) *
        ProbabilityTheory.gaussianPDFReal (m n) 1 x) = Real.sqrt (2 / Real.pi) by
          simp only [ite_true]; exact integral_sign_mul_sub_gaussianPDFReal_sub (m n),
      Finset.prod_eq_one fun k hk ↦ by
        simp only [(Finset.mem_erase.mp hk).1, ite_false, one_mul]
        exact ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]
  · simp only [hn, ite_false]
    have hprod : (fun y : EuclideanSpace ℝ (Fin 4) ↦
        sgn (y n₀ - m n₀) * (y n - m n) * gaussianIntensityPdf 1 m y) = fun y ↦ ∏ k : Fin 4,
        (if k = n₀ then sgn (y k - m k) else if k = n then y k - m k else 1) *
          ProbabilityTheory.gaussianPDFReal (m k) 1 (y k) := by
      ext y; rw [gaussianIntensityPdf_one_eq_prod, Finset.prod_mul_distrib]; congr 1
      rw [Fin.prod_univ_four]; fin_cases n₀ <;> fin_cases n <;> simp_all <;> ring
    rw [hprod, integral_euclid4_prod (fun k x ↦
      (if k = n₀ then sgn (x - m k) else if k = n then x - m k else 1) *
        ProbabilityTheory.gaussianPDFReal (m k) 1 x)]
    refine Finset.prod_eq_zero (Finset.mem_univ n₀) ?_
    simp only [ite_true]; exact integral_sign_mul_gaussianPDFReal_sub (m n₀)

/-- Bounded `complexParamRelInterior`-valued non-vacuity witness for the repaired complex
Cramér–Rao theorem on `balanFourFrame2D` (`M = 2, N = 4, σ = 1, θ₀ = (1, 1, 0, 0)`). -/
theorem exists_bounded_complexNormalized_locallyFirstOrderUnbiasedComplex :
    ∃ (Φ : Fin 4 → EuclideanSpace ℂ (Fin 2)) (θ₀ : EuclideanSpace ℝ (Fin 4))
      (est : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)),
      Function.Injective (intensityQuotientComplex Φ) ∧
      θ₀ ∈ complexParamRelInterior 2 ∧
      (∀ y, est y ∈ complexParamRelInterior 2) ∧
      (∀ y, est y ∈ complexNormalizedParamSet 2) ∧
      (∀ y, est y 3 = 0 ∧ 0 < est y 1 ∧ est y 1 < 2 ∧ |est y 0| < 2 ∧ |est y 2| < 3) ∧
      MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume ∧
      (∀ i : Fin 4, MeasureTheory.Integrable
        (fun y ↦ (est y i) ^ 2 * complexIntensityPdf 1 Φ θ₀ y) MeasureTheory.volume) ∧
      IsLocallyFirstOrderUnbiasedComplex 1 Φ θ₀ est ∧
      (reducedFisherInfoComplex 1 Φ θ₀).PosDef ∧
      (reducedEstimatorCovComplex 1 Φ est θ₀ -
        (reducedFisherInfoComplex 1 Φ θ₀)⁻¹).PosSemidef ∧
      (reducedFisherInfoComplex 1 Φ θ₀)⁻¹.trace ≤
        ∫ y : EuclideanSpace ℝ (Fin 4),
          ‖est y - θ₀‖ ^ 2 * complexIntensityPdf 1 Φ θ₀ y := by
  let θ₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let α : ℝ := Real.sqrt (2 / Real.pi)
  let c : ℝ := (2 * α)⁻¹
  let sgn : ℝ → ℝ := fun u ↦ if 0 ≤ u then 1 else -1
  let est : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y ↦
    WithLp.toLp 2 ![1 + c * sgn (y 0 - 1), 1 + c * sgn (y 1 - 1),
      c * sgn (y 0 - 1) + c * sgn (y 1 - 1) - c * sgn (y 3 - 2), 0]
  have hpi_lt : Real.pi < 8 := Real.pi_lt_four.trans (by norm_num)
  have hα_gt : (1 / 2 : ℝ) < α := by
    dsimp [α]; rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num)
      (by rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith)
  have hα_ne : α ≠ 0 := by linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt : c < 1 := by dsimp [c]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hc_alpha : c * α = 1 / 2 := by dsimp [c]; field_simp [hα_ne]
  have hθ₀_int : θ₀ ∈ complexParamRelInterior 2 :=
    mem_complexParamRelInterior_iff.mpr fun _ ↦ by simp [θ₀]
  have hsgn_abs : ∀ u : ℝ, |sgn u| = 1 := fun u ↦ by dsimp [sgn]; split_ifs <;> norm_num
  have hest_bounds : ∀ y,
      est y 3 = 0 ∧ 0 < est y 1 ∧ est y 1 < 2 ∧ |est y 0| < 2 ∧ |est y 2| < 3 := fun y ↦ by
    have h0 : |est y 0| < 2 := by
      change |1 + c * sgn (y 0 - 1)| < 2
      calc |1 + c * sgn (y 0 - 1)| ≤ |(1 : ℝ)| + |c * sgn (y 0 - 1)| := abs_add_le _ _
        _ = 1 + c := by rw [abs_one, abs_mul, abs_of_pos hc_pos, hsgn_abs, mul_one]
        _ < 2 := by linarith
    have h1 : 0 < est y 1 ∧ est y 1 < 2 := by
      change 0 < 1 + c * sgn (y 1 - 1) ∧ 1 + c * sgn (y 1 - 1) < 2
      dsimp [sgn]; split_ifs <;> constructor <;> linarith
    have h2 : |est y 2| < 3 := by
      change |c * sgn (y 0 - 1) + c * sgn (y 1 - 1) - c * sgn (y 3 - 2)| < 3
      calc |c * sgn (y 0 - 1) + c * sgn (y 1 - 1) - c * sgn (y 3 - 2)|
          ≤ |c * sgn (y 0 - 1) + c * sgn (y 1 - 1)| + |c * sgn (y 3 - 2)| := abs_sub _ _
        _ ≤ (|c * sgn (y 0 - 1)| + |c * sgn (y 1 - 1)|) + |c * sgn (y 3 - 2)| :=
            by linarith [abs_add_le (c * sgn (y 0 - 1)) (c * sgn (y 1 - 1))]
        _ = 3 * c := by simp_rw [abs_mul, abs_of_pos hc_pos, hsgn_abs, mul_one]; ring
        _ < 3 := by linarith
    exact ⟨rfl, h1.1, h1.2, h0, h2⟩
  have hest_rel : ∀ y, est y ∈ complexParamRelInterior 2 := fun y ↦
    mem_complexParamRelInterior_iff.mpr fun _ ↦ ⟨(hest_bounds y).2.1, (hest_bounds y).1⟩
  have hest_range : ∀ y, est y ∈ complexNormalizedParamSet 2 := fun y ↦
    complexParamRelInterior_subset_complexNormalizedParamSet 2 (hest_rel y)
  have hest_meas : MeasureTheory.AEStronglyMeasurable est MeasureTheory.volume := by
    have hsgn_meas : ∀ (k : Fin 4) (m : ℝ), Measurable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        sgn (y k - m)) := fun k m ↦
      (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp
        ((EuclideanSpace.proj k).continuous.measurable.sub measurable_const)
    have hcoord : ∀ i : Fin 4, Measurable (fun y : EuclideanSpace ℝ (Fin 4) ↦ est y i) := by
      intro i; fin_cases i
      · exact measurable_const.add ((hsgn_meas 0 1).const_mul c)
      · exact measurable_const.add ((hsgn_meas 1 1).const_mul c)
      · exact (((hsgn_meas 0 1).const_mul c).add ((hsgn_meas 1 1).const_mul c)).sub
          ((hsgn_meas 3 2).const_mul c)
      · exact measurable_const
    exact ((PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval hcoord)).aestronglyMeasurable
  let μ₀ := intensityMap balanFourFrame2D ((realImagStack 2).symm θ₀)
  have hz₀_0 : (realImagStack 2).symm θ₀ 0 = 1 := by
    rw [realImagStack_symm_apply]; simp [θ₀, Complex.ext_iff]
  have hz₀_1 : (realImagStack 2).symm θ₀ 1 = 1 := by
    rw [realImagStack_symm_apply]; simp [θ₀, Complex.ext_iff]
  have hμ₀_vals : μ₀ 0 = 1 ∧ μ₀ 1 = 1 ∧ μ₀ 2 = 4 ∧ μ₀ 3 = 2 := by
    have hinner : ∀ n : Fin 4, ⟪balanFourFrame2D n, (realImagStack 2).symm θ₀⟫_ℂ =
        star (balanFourFrame2D n 0) * 1 + star (balanFourFrame2D n 1) * 1 := fun n ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hz₀_0, hz₀_1]
      simp [Fin.isValue]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [intensityMap_apply, hinner 0]; simp [balanFourFrame2D_apply]
    · rw [intensityMap_apply, hinner 1]; simp [balanFourFrame2D_apply]
    · rw [intensityMap_apply, hinner 2]; norm_num [balanFourFrame2D_apply]
    · rw [intensityMap_apply, hinner 3]
      simp [balanFourFrame2D_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hp_eq : complexIntensityPdf 1 balanFourFrame2D θ₀ = gaussianIntensityPdf 1 μ₀ :=
    funext fun y ↦ complexIntensityPdf_def 1 balanFourFrame2D θ₀ y
  have hest_sq : ∀ i : Fin 4, MeasureTheory.Integrable
      (fun y ↦ (est y i) ^ 2 * complexIntensityPdf 1 balanFourFrame2D θ₀ y)
      MeasureTheory.volume := fun i ↦ by
    rw [hp_eq]
    refine ((integrable_gaussianIntensityPdf zero_lt_one μ₀).const_mul 9).mono'
      (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hest_meas).pow 2 |>.mul
        (continuous_gaussianIntensityPdf 1 μ₀).aestronglyMeasurable)
      (MeasureTheory.ae_of_all _ fun y ↦ ?_)
    have hb := hest_bounds y
    have h9 : (est y i) ^ 2 ≤ 9 := by
      fin_cases i
      · change (est y 0) ^ 2 ≤ 9; rw [← sq_abs]; nlinarith [abs_nonneg (est y 0), hb.2.2.2.1]
      · change (est y 1) ^ 2 ≤ 9; nlinarith [hb.2.1, hb.2.2.1]
      · change (est y 2) ^ 2 ≤ 9; rw [← sq_abs]; nlinarith [abs_nonneg (est y 2), hb.2.2.2.2]
      · change (est y 3) ^ 2 ≤ 9; rw [hb.1]; norm_num
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianIntensityPdf_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right h9 (gaussianIntensityPdf_nonneg _ _ _)
  have hint_sgn0 : ∀ n₀ : Fin 4,
      MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        sgn (y n₀ - μ₀ n₀) * gaussianIntensityPdf 1 μ₀ y) MeasureTheory.volume ∧
      ∫ y : EuclideanSpace ℝ (Fin 4),
        sgn (y n₀ - μ₀ n₀) * gaussianIntensityPdf 1 μ₀ y = 0 := fun n₀ ↦
    ⟨integrable_sgn_gaussianIntensityPdf4 μ₀ n₀, integral_sgn_gaussianIntensityPdf4 μ₀ n₀⟩
  have hint_sgn_sub : ∀ n₀ n : Fin 4,
      MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        sgn (y n₀ - μ₀ n₀) * (y n - μ₀ n) * gaussianIntensityPdf 1 μ₀ y) MeasureTheory.volume ∧
      ∫ y : EuclideanSpace ℝ (Fin 4),
        sgn (y n₀ - μ₀ n₀) * (y n - μ₀ n) * gaussianIntensityPdf 1 μ₀ y =
          if n = n₀ then α else 0 := fun n₀ n ↦
    ⟨integrable_sgn_sub_mul_gaussianIntensityPdf4 μ₀ n₀ n,
      integral_sgn_sub_mul_gaussianIntensityPdf4 μ₀ n₀ n⟩
  have hunbiased : IsLocallyFirstOrderUnbiasedComplex 1 balanFourFrame2D θ₀ est := by
    have hexp : ∀ j : Fin 4,
        ∫ y, est y j * complexIntensityPdf 1 balanFourFrame2D θ₀ y = θ₀ j := by
      have hp1 := integrable_gaussianIntensityPdf zero_lt_one μ₀
      have hp1_int := integral_gaussianIntensityPdf zero_lt_one μ₀
      intro j; rw [hp_eq]; fin_cases j
      · change ∫ y, est y 0 * gaussianIntensityPdf 1 μ₀ y = θ₀ 0
        have hi0 := (hint_sgn0 0).1.const_mul c
        rw [show (fun y ↦ est y 0 * gaussianIntensityPdf 1 μ₀ y) = fun y ↦
            gaussianIntensityPdf 1 μ₀ y + c * (sgn (y 0 - μ₀ 0) * gaussianIntensityPdf 1 μ₀ y) by
          ext y; dsimp [est]; rw [hμ₀_vals.1]; ring,
          MeasureTheory.integral_add hp1 hi0, hp1_int, MeasureTheory.integral_const_mul,
          (hint_sgn0 0).2]
        simp [θ₀]
      · change ∫ y, est y 1 * gaussianIntensityPdf 1 μ₀ y = θ₀ 1
        have hi1 := (hint_sgn0 1).1.const_mul c
        rw [show (fun y ↦ est y 1 * gaussianIntensityPdf 1 μ₀ y) = fun y ↦
            gaussianIntensityPdf 1 μ₀ y + c * (sgn (y 1 - μ₀ 1) * gaussianIntensityPdf 1 μ₀ y) by
          ext y; dsimp [est]; rw [hμ₀_vals.2.1]; ring,
          MeasureTheory.integral_add hp1 hi1, hp1_int, MeasureTheory.integral_const_mul,
          (hint_sgn0 1).2]
        simp [θ₀]
      · change ∫ y, est y 2 * gaussianIntensityPdf 1 μ₀ y = θ₀ 2
        have hi0 := (hint_sgn0 0).1.const_mul c
        have hi1 := (hint_sgn0 1).1.const_mul c
        have hi3 := (hint_sgn0 3).1.const_mul c
        have hi01 : MeasureTheory.Integrable (fun y ↦
            c * (sgn (y 0 - μ₀ 0) * gaussianIntensityPdf 1 μ₀ y) +
              c * (sgn (y 1 - μ₀ 1) * gaussianIntensityPdf 1 μ₀ y)) MeasureTheory.volume :=
          hi0.add hi1
        rw [show (fun y ↦ est y 2 * gaussianIntensityPdf 1 μ₀ y) = fun y ↦
            (c * (sgn (y 0 - μ₀ 0) * gaussianIntensityPdf 1 μ₀ y) +
              c * (sgn (y 1 - μ₀ 1) * gaussianIntensityPdf 1 μ₀ y)) -
              c * (sgn (y 3 - μ₀ 3) * gaussianIntensityPdf 1 μ₀ y) by
          ext y; dsimp [est]; rw [hμ₀_vals.1, hμ₀_vals.2.1, hμ₀_vals.2.2.2]; ring,
          MeasureTheory.integral_sub hi01 hi3, MeasureTheory.integral_add hi0 hi1]
        simp [MeasureTheory.integral_const_mul, (hint_sgn0 0).2, (hint_sgn0 1).2,
          (hint_sgn0 3).2, θ₀]
      · change ∫ y, est y 3 * gaussianIntensityPdf 1 μ₀ y = θ₀ 3
        simp [est, θ₀]
    rw [isLocallyFirstOrderUnbiasedComplex_def]
    refine ⟨hexp, fun i j ↦ ?_⟩
    let e := Fin.castLE (Nat.sub_le (2 * 2) 1)
    have hderiv_est := hasDerivAt_integral_complexIntensityPdf zero_lt_one balanFourFrame2D
      (fun y ↦ est y j) θ₀
      ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hest_meas) (hest_sq j) (e i)
    let a : Fin 4 → Fin 3 → ℝ := fun n k ↦
      2 * fisherPsiComplex balanFourFrame2D θ₀ (e k) n
    have he0 : e 0 = Fin.cast (two_mul 2).symm (Fin.castAdd 2 0) := by ext; rfl
    have he1 : e 1 = Fin.cast (two_mul 2).symm (Fin.castAdd 2 1) := by ext; rfl
    have he2 : e 2 = Fin.cast (two_mul 2).symm (Fin.natAdd 2 0) := by ext; rfl
    have ha_vals :
        (a 0 0 = 2 ∧ a 0 1 = 0 ∧ a 0 2 = 0) ∧
        (a 1 0 = 0 ∧ a 1 1 = 2 ∧ a 1 2 = 0) ∧
        (a 3 0 = 2 ∧ a 3 1 = 2 ∧ a 3 2 = -2) := by
      have ha_eq : ∀ (n : Fin 4) (k : Fin 3), a n k = 2 * realImagStack 2
          ((star (balanFourFrame2D n 0) + star (balanFourFrame2D n 1)) •
            balanFourFrame2D n) (e k) := fun n k ↦ by
        simp [a, fisherPsiComplex_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two, hz₀_0, hz₀_1]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
        (rw [ha_eq]; simp only [he0, he1, he2, realImagStack_apply_castAdd,
          realImagStack_apply_natAdd, balanFourFrame2D_apply, PiLp.smul_apply, smul_eq_mul,
          star_one, star_zero, Complex.star_def, Complex.conj_I]; norm_num)
    have hpdf_deriv : ∀ y, deriv (fun t : ℝ ↦
        complexIntensityPdf 1 balanFourFrame2D (θ₀ + t • EuclideanSpace.single (e i) 1) y) 0 =
        (∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y := fun y ↦ by
      rw [(hasDerivAt_complexIntensityPdf zero_lt_one balanFourFrame2D θ₀ (e i) y 0).deriv,
        zero_smul, add_zero, one_pow]
      simp_rw [div_one, ← hp_eq, hp_eq]; congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp [a, fisherPsiComplex_apply, μ₀, intensityMap_apply]; ring
    simp_rw [hpdf_deriv] at hderiv_est
    have hlinear_1 : ∀ k : Fin 3,
        ∫ y : EuclideanSpace ℝ (Fin 4),
          (∑ n : Fin 4, a n k * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y = 0 := fun k ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦
          (∑ n : Fin 4, a n k * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y) =
          fun y ↦ ∑ n : Fin 4, a n k * ((y n - μ₀ n) * gaussianIntensityPdf 1 μ₀ y) from
        funext fun y ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring,
        MeasureTheory.integral_finsetSum _ fun n _ ↦
          (integrable_sub_mul_gaussianIntensityPdf zero_lt_one μ₀ n).const_mul _]
      exact Finset.sum_eq_zero fun n _ ↦ by
        rw [MeasureTheory.integral_const_mul,
          integral_sub_mul_gaussianIntensityPdf zero_lt_one μ₀ n, mul_zero]
    have hsgn_deriv : ∀ (n₀ : Fin 4) (k : Fin 3),
        MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
          c * sgn (y n₀ - μ₀ n₀) * ((∑ n : Fin 4, a n k * (y n - μ₀ n)) *
            gaussianIntensityPdf 1 μ₀ y)) MeasureTheory.volume ∧
        ∫ y : EuclideanSpace ℝ (Fin 4), c * sgn (y n₀ - μ₀ n₀) *
            ((∑ n : Fin 4, a n k * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y) =
          a n₀ k / 2 := fun n₀ k ↦ by
      have hfn : (fun y : EuclideanSpace ℝ (Fin 4) ↦ c * sgn (y n₀ - μ₀ n₀) *
          ((∑ n : Fin 4, a n k * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y)) =
          fun y ↦ ∑ n : Fin 4, (c * a n k) *
            (sgn (y n₀ - μ₀ n₀) * (y n - μ₀ n) * gaussianIntensityPdf 1 μ₀ y) := funext fun y ↦ by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
      have hint : MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
          c * sgn (y n₀ - μ₀ n₀) * ((∑ n : Fin 4, a n k * (y n - μ₀ n)) *
            gaussianIntensityPdf 1 μ₀ y)) MeasureTheory.volume := by
        rw [hfn]; exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
          (hint_sgn_sub n₀ n).1.const_mul _
      refine ⟨hint, ?_⟩
      rw [hfn, MeasureTheory.integral_finsetSum _ fun n _ ↦ (hint_sgn_sub n₀ n).1.const_mul _]
      simp_rw [MeasureTheory.integral_const_mul, (hint_sgn_sub n₀ _).2, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      calc c * a n₀ k * α = a n₀ k * (c * α) := by ring
        _ = a n₀ k / 2 := by rw [hc_alpha]; ring
    have h1_int : ∀ k : Fin 3, MeasureTheory.Integrable (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (∑ n : Fin 4, a n k * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y)
        MeasureTheory.volume := fun k ↦ by
      rw [show (fun y : EuclideanSpace ℝ (Fin 4) ↦
          (∑ n : Fin 4, a n k * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y) =
          fun y ↦ ∑ n : Fin 4, a n k * ((y n - μ₀ n) * gaussianIntensityPdf 1 μ₀ y) from
        funext fun y ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ ↦ by ring]
      exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
        (integrable_sub_mul_gaussianIntensityPdf zero_lt_one μ₀ n).const_mul _
    have hcross_eq : ∫ y : EuclideanSpace ℝ (Fin 4), est y j *
        ((∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y) =
        if e i = j then (1 : ℝ) else 0 := by
      fin_cases j
      · change ∫ y, est y 0 *
            ((∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y) =
          if e i = 0 then (1 : ℝ) else 0
        rw [show (fun y ↦ est y 0 *
            ((∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y)) =
            fun y ↦ (∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y +
              c * sgn (y 0 - μ₀ 0) * ((∑ n : Fin 4, a n i * (y n - μ₀ n)) *
                gaussianIntensityPdf 1 μ₀ y) from funext fun y ↦ by
            dsimp [est]; rw [hμ₀_vals.1]; ring,
          MeasureTheory.integral_add (h1_int i) (hsgn_deriv 0 i).1, hlinear_1 i, zero_add,
          (hsgn_deriv 0 i).2]
        fin_cases i <;> simp [e, ha_vals.1]
      · change ∫ y, est y 1 *
            ((∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y) =
          if e i = 1 then (1 : ℝ) else 0
        rw [show (fun y ↦ est y 1 *
            ((∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y)) =
            fun y ↦ (∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y +
              c * sgn (y 1 - μ₀ 1) * ((∑ n : Fin 4, a n i * (y n - μ₀ n)) *
                gaussianIntensityPdf 1 μ₀ y) from funext fun y ↦ by
            dsimp [est]; rw [hμ₀_vals.2.1]; ring,
          MeasureTheory.integral_add (h1_int i) (hsgn_deriv 1 i).1, hlinear_1 i, zero_add,
          (hsgn_deriv 1 i).2]
        fin_cases i <;> simp [e, ha_vals.2.1]
      · change ∫ y, est y 2 *
            ((∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y) =
          if e i = 2 then (1 : ℝ) else 0
        have hs01 : MeasureTheory.Integrable (fun y ↦
            c * sgn (y 0 - μ₀ 0) * ((∑ n : Fin 4, a n i * (y n - μ₀ n)) *
                gaussianIntensityPdf 1 μ₀ y) +
              c * sgn (y 1 - μ₀ 1) * ((∑ n : Fin 4, a n i * (y n - μ₀ n)) *
                gaussianIntensityPdf 1 μ₀ y)) MeasureTheory.volume :=
          (hsgn_deriv 0 i).1.add (hsgn_deriv 1 i).1
        rw [show (fun y ↦ est y 2 *
            ((∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y)) =
            fun y ↦ (c * sgn (y 0 - μ₀ 0) * ((∑ n : Fin 4, a n i * (y n - μ₀ n)) *
                gaussianIntensityPdf 1 μ₀ y) +
              c * sgn (y 1 - μ₀ 1) * ((∑ n : Fin 4, a n i * (y n - μ₀ n)) *
                gaussianIntensityPdf 1 μ₀ y)) -
              c * sgn (y 3 - μ₀ 3) * ((∑ n : Fin 4, a n i * (y n - μ₀ n)) *
                gaussianIntensityPdf 1 μ₀ y) from funext fun y ↦ by
            dsimp [est]; rw [hμ₀_vals.1, hμ₀_vals.2.1, hμ₀_vals.2.2.2]; ring,
          MeasureTheory.integral_sub hs01 (hsgn_deriv 3 i).1,
          MeasureTheory.integral_add (hsgn_deriv 0 i).1 (hsgn_deriv 1 i).1,
          (hsgn_deriv 0 i).2, (hsgn_deriv 1 i).2, (hsgn_deriv 3 i).2]
        fin_cases i <;> simp [e, ha_vals.1, ha_vals.2.1, ha_vals.2.2]
      · change ∫ y, est y 3 *
            ((∑ n : Fin 4, a n i * (y n - μ₀ n)) * gaussianIntensityPdf 1 μ₀ y) =
          if e i = 3 then (1 : ℝ) else 0
        fin_cases i <;> simp [est, e]
    rwa [hcross_eq] at hderiv_est
  have hcr := complex_cramer_rao_phase_retrieval_of_locallyFirstOrderUnbiased (by omega) zero_lt_one
    balanFourFrame2D est hest_range hest_meas hθ₀_int hunbiased hest_sq
  exact ⟨balanFourFrame2D, θ₀, est, injective_intensityQuotientComplex_balanFourFrame2D,
    hθ₀_int, hest_rel, hest_range, hest_bounds, hest_meas, hest_sq, hunbiased, hcr.2.1, hcr.2.2,
    mse_ge_trace_reducedFisherInfoComplex_inv_of_locallyFirstOrderUnbiased (by omega) zero_lt_one
      balanFourFrame2D est hest_range hest_meas hθ₀_int hunbiased hest_sq⟩

end ComplexNonVacuityWitnesses

end Papers.arxiv_1302_4618

end
