module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John
   D. Matyjas, Zhi Ding, "Linear Precoder Design for MIMO Interference Channels with
   Finite-Alphabet Signaling", arXiv:1307.4815 (v1), https://arxiv.org/abs/1307.4815, DOI:
   https://doi.org/10.1109/TCOMM.2013.072213.130132. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_4815.Defs
public import Papers.arxiv_1307_4815.PrecoderCalculus

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Soft MAP Multiuser Detector, Interference Whitening, and Extrinsic LLR

This module formalizes Section III-D of Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John D. Matyjas,
and Zhi Ding, *Linear Precoder Design for MIMO Interference Channels with Finite-Alphabet
Signaling*, `arXiv:1307.4815v1`, proved under standard Lean axioms:

1. **Colored-Gaussian interference whitening**:
   positive definiteness and Hermitian symmetry of the whitening matrix
   $\mathbf{W}_j = \mathbf{C}_j^{-1/2}$, the algebraic whitening identity
   $\mathbf{W}_j \mathbf{C}_j \mathbf{W}_j^H = \mathbf{I}_{N_{r_j}}$, and exact Gaussian
   pushforward laws reducing colored interference-plus-noise to isotropic unit-variance noise
   $\mathcal{CN}(\mathbf{0}, \mathbf{I}_{N_{r_j}})$.
2. **Exact finite-alphabet MAP detector likelihood density**:
   nonnegativity, strict positivity, continuity/measurability, integrability, unit total integral,
   and `withDensity` identification for `finiteLikelihood`.
3. **Extrinsic log-likelihood ratio decomposition**:
   positivity of the bit-split sums `extrinsicNum` and `extrinsicDen`, the exact decomposition
   $(\ln 2) L_E(s_{j,i}) = L_{\mathrm{app}}(s_{j,i}) - L_A(s_{j,i})$, and specialization to
   zero a priori information.

## Main declarations

- `Papers.arxiv_1307_4815.whitenMatrix`, `Papers.arxiv_1307_4815.posDef_whitenMatrix`,
  `Papers.arxiv_1307_4815.isHermitian_whitenMatrix`,
  `Papers.arxiv_1307_4815.whitenMatrix_mul_gaussianInterfCov_mul_conjTranspose`,
  `Papers.arxiv_1307_4815.map_whitenedSignal_properComplexGaussianMeasure`,
  `Papers.arxiv_1307_4815.map_whitenedSignal_received_properComplexGaussianMeasure`.
- `Papers.arxiv_1307_4815.finiteLikelihood_nonneg`,
  `Papers.arxiv_1307_4815.finiteLikelihood_pos`,
  `Papers.arxiv_1307_4815.finiteLikelihood_eq_generalOutputDensity`,
  `Papers.arxiv_1307_4815.integrable_finiteLikelihood`,
  `Papers.arxiv_1307_4815.integral_finiteLikelihood_eq_one`,
  `Papers.arxiv_1307_4815.finiteUserOutputMeasure_eq_withDensity_finiteLikelihood`.
- `Papers.arxiv_1307_4815.aprioriBitWeight`, `Papers.arxiv_1307_4815.extrinsicNum`,
  `Papers.arxiv_1307_4815.extrinsicDen`, `Papers.arxiv_1307_4815.extrinsicNum_pos`,
  `Papers.arxiv_1307_4815.extrinsicDen_pos`, `Papers.arxiv_1307_4815.aposterioriNatLLR`,
  `Papers.arxiv_1307_4815.realLog_mul_extrinsicLLR_eq_aposterioriNatLLR_sub`,
  `Papers.arxiv_1307_4815.extrinsicLLR_zero_apriori`.

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section III-D, `\label{whiten}` (noting that `\label{cov_matrix}` prints
  $\sigma^2 \mathbf{I}_{N_t}$ where the receive dimension is $N_{r_j}$ as in
  `gaussianInterfCov`): whitening section.
- Section III-D, `\label{li_funtion}`: exact MAP likelihood density section.
- Section III-D, `\label{Ext}`: extrinsic LLR decomposition section.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_1307_4815

/-! ### 1. Colored-Gaussian Interference Whitening -/

section Whitening

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Interference-plus-noise whitening matrix $\mathbf{C}_j^{-1/2}$ at receiver $j$. -/
noncomputable def whitenMatrix (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    (σSq : ℝ) (j : Fin K) : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ :=
  (CFC.sqrt (gaussianInterfCov ch G σSq j))⁻¹

theorem whitenMatrix_def (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    (σSq : ℝ) (j : Fin K) :
    whitenMatrix ch G σSq j = (CFC.sqrt (gaussianInterfCov ch G σSq j))⁻¹ := by
  rfl

theorem whitenedSignal_eq_whitenMatrix_mulVec (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (y : Fin (Nr j) → ℂ) :
    whitenedSignal ch G σSq j y = whitenMatrix ch G σSq j *ᵥ y := by
  rw [whitenedSignal_def, whitenMatrix_def]

@[simp]
theorem whitenedSignal_zero (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    (σSq : ℝ) (j : Fin K) :
    whitenedSignal ch G σSq j 0 = 0 := by
  rw [whitenedSignal_def, Matrix.mulVec_zero]

theorem whitenedSignal_add (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    (σSq : ℝ) (j : Fin K) (y₁ y₂ : Fin (Nr j) → ℂ) :
    whitenedSignal ch G σSq j (y₁ + y₂) =
      whitenedSignal ch G σSq j y₁ + whitenedSignal ch G σSq j y₂ := by
  simp only [whitenedSignal_def, Matrix.mulVec_add]

@[simp]
theorem noiseCovMatrix_one (d : ℕ) :
    noiseCovMatrix d 1 = 1 := by
  rw [noiseCovMatrix_def, Complex.ofReal_one, one_smul]

/-- For strictly positive noise variance `0 < σSq`, the whitening matrix `whitenMatrix ch G σSq j`
is positive definite. -/
theorem posDef_whitenMatrix (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) :
    (whitenMatrix ch G σSq j).PosDef := by
  rw [whitenMatrix_def]
  set C := gaussianInterfCov ch G σSq j
  have hC : C.PosDef := posDef_gaussianInterfCov ch hσ G j
  have hpsd : (CFC.sqrt C).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hsq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  refine (hpsd.posDef_iff_det_ne_zero.mpr fun h ↦ ?_).inv
  have hp := hC.det_pos
  rw [← hsq, Matrix.det_mul, h, mul_zero] at hp
  exact lt_irrefl 0 hp

/-- The whitening matrix `whitenMatrix ch G σSq j` is Hermitian. -/
theorem isHermitian_whitenMatrix (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    (σSq : ℝ) (j : Fin K) :
    (whitenMatrix ch G σSq j).IsHermitian := by
  rw [whitenMatrix_def]
  have hsqrt : (CFC.sqrt (gaussianInterfCov ch G σSq j)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  exact hsqrt.inv

/-- Algebraic whitening identity $\mathbf{C}_j^{-1/2} \mathbf{C}_j (\mathbf{C}_j^{-1/2})^H =
\mathbf{I}_{N_{r_j}}$ for `0 < σSq`. -/
theorem whitenMatrix_mul_gaussianInterfCov_mul_conjTranspose (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) :
    whitenMatrix ch G σSq j * gaussianInterfCov ch G σSq j * (whitenMatrix ch G σSq j)ᴴ = 1 := by
  set C := gaussianInterfCov ch G σSq j
  have hC : C.PosDef := posDef_gaussianInterfCov ch hσ G j
  have hsq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt C).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hC.det_pos
    rw [← hsq, Matrix.det_mul, h, mul_zero] at hp
    exact lt_irrefl 0 hp
  calc
    whitenMatrix ch G σSq j * C * (whitenMatrix ch G σSq j)ᴴ
        = (CFC.sqrt C)⁻¹ * (CFC.sqrt C * CFC.sqrt C) * (CFC.sqrt C)⁻¹ := by
          rw [(isHermitian_whitenMatrix ch G σSq j).eq, whitenMatrix_def, hsq]
    _ = ((CFC.sqrt C)⁻¹ * CFC.sqrt C) * (CFC.sqrt C * (CFC.sqrt C)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- Algebraic whitening identity expressed with `noiseCovMatrix (Nr j) 1`. -/
theorem whitenMatrix_mul_gaussianInterfCov_mul_conjTranspose_eq_noiseCovMatrix
    (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) :
    whitenMatrix ch G σSq j * gaussianInterfCov ch G σSq j * (whitenMatrix ch G σSq j)ᴴ =
      noiseCovMatrix (Nr j) 1 := by
  rw [whitenMatrix_mul_gaussianInterfCov_mul_conjTranspose ch G hσ j, noiseCovMatrix_one]

/-- Whitening a general colored-Gaussian-interference received signal $\mathcal{CN}(\mathbf{m},
\mathbf{C}_j)$ produces an isotropic white-noise channel
$\mathcal{CN}(\mathbf{C}_j^{-1/2} \mathbf{m}, \mathbf{I}_{N_{r_j}})$. -/
theorem map_whitenedSignal_received_properComplexGaussianMeasure
    (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (m : Fin (Nr j) → ℂ) :
    (properComplexGaussianMeasure m (gaussianInterfCov ch G σSq j)).map
        (whitenedSignal ch G σSq j) =
      properComplexGaussianMeasure (whitenedSignal ch G σSq j m) (noiseCovMatrix (Nr j) 1) := by
  have hC : (gaussianInterfCov ch G σSq j).PosSemidef :=
    (posDef_gaussianInterfCov ch hσ G j).posSemidef
  have hmap := map_affine_properComplexGaussianMeasure m hC (whitenMatrix ch G σSq j) 0
  have hfun : (fun z ↦ whitenMatrix ch G σSq j *ᵥ z + 0) = whitenedSignal ch G σSq j := by
    ext z i
    simp [whitenedSignal_eq_whitenMatrix_mulVec]
  rw [hfun, add_zero, ← whitenedSignal_eq_whitenMatrix_mulVec,
    whitenMatrix_mul_gaussianInterfCov_mul_conjTranspose_eq_noiseCovMatrix ch G hσ j] at hmap
  exact hmap

/-- Whitening centered colored Gaussian interference $\mathcal{CN}(\mathbf{0}, \mathbf{C}_j)$
produces standard isotropic white complex Gaussian noise `noiseMeasure (Nr j) 1`. -/
theorem map_whitenedSignal_properComplexGaussianMeasure
    (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) :
    (properComplexGaussianMeasure 0 (gaussianInterfCov ch G σSq j)).map
        (whitenedSignal ch G σSq j) =
      noiseMeasure (Nr j) 1 := by
  rw [map_whitenedSignal_received_properComplexGaussianMeasure ch G hσ j 0,
    whitenedSignal_zero, noiseMeasure_def]

/-- Whitening the received signal $\mathbf{y}_j \sim \mathcal{CN}(\mathbf{H}_{jj}\mathbf{G}_j
\mathbf{x}_j, \mathbf{C}_j)$ yields the equivalent point-to-point isotropic white-noise channel
$\mathcal{CN}((\mathbf{C}_j^{-1/2}\mathbf{H}_{jj}\mathbf{G}_j)\mathbf{x}_j,
\mathbf{I}_{N_{r_j}})$. -/
theorem map_whitenedSignal_desired_properComplexGaussianMeasure
    (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (xj : Fin (Nt j) → ℂ) :
    (properComplexGaussianMeasure ((ch.H j j * G j) *ᵥ xj) (gaussianInterfCov ch G σSq j)).map
        (whitenedSignal ch G σSq j) =
      properComplexGaussianMeasure ((whitenMatrix ch G σSq j * ch.H j j * G j) *ᵥ xj)
        (noiseCovMatrix (Nr j) 1) := by
  rw [map_whitenedSignal_received_properComplexGaussianMeasure ch G hσ j,
    whitenedSignal_eq_whitenMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end Whitening

/-! ### 2. Exact Finite-Alphabet MAP Detector Likelihood Density -/

section LikelihoodDensity

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Nonnegativity of `finiteLikelihood` for `0 ≤ σSq`. -/
theorem finiteLikelihood_nonneg (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 ≤ σSq) (j : Fin K) (xj : Fin (Nt j) → ℂ)
    (y : Fin (Nr j) → ℂ) :
    0 ≤ finiteLikelihood ch fc G σSq j xj y := by
  rw [finiteLikelihood_def]
  refine mul_nonneg (one_div_nonneg.mpr (mul_nonneg (pow_nonneg (mul_nonneg pi_pos.le hσ) _)
    (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Strict positivity of `finiteLikelihood` for every input vector `xj` and observation `y`
whenever `0 < σSq`. -/
theorem finiteLikelihood_pos (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) (xj : Fin (Nt j) → ℂ)
    (y : Fin (Nr j) → ℂ) :
    0 < finiteLikelihood ch fc G σSq j xj y := by
  rw [finiteLikelihood_def]
  have hden : 0 < (Real.pi * σSq) ^ (Nr j) * ∏ t ∈ Finset.univ.erase j, (fc.M t : ℝ) :=
    mul_pos (pow_pos (mul_pos pi_pos hσ) _)
      (Finset.prod_pos fun t _ ↦ Nat.cast_pos.mpr (fc.M_pos t))
  exact mul_pos (one_div_pos.mpr hden)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)

/-- Extension of `finiteLikelihood_eq_outputDensity` to an arbitrary desired transmit vector
`xj : Fin (Nt j) → ℂ`, expressing `finiteLikelihood` as a uniform mixture
of proper complex Gaussian densities over the interference constellations. -/
theorem finiteLikelihood_eq_generalOutputDensity (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (xj : Fin (Nt j) → ℂ) (y : Fin (Nr j) → ℂ) :
    finiteLikelihood ch fc G σSq j xj y =
      (1 / ∏ t ∈ Finset.univ.erase j, (fc.M t : ℝ)) *
        ∑ mRest : fc.InterfIdx j,
          properComplexGaussianPDFReal
            ((ch.H j j * G j) *ᵥ xj +
              ∑ t : {t : Fin K // t ≠ j}, (ch.H j t.1 * G t.1) *ᵥ fc.xVec t.1 (mRest t))
            (noiseCovMatrix (Nr j) σSq) y := by
  have hC : (noiseCovMatrix (Nr j) σSq).PosDef := posDef_noiseCovMatrix hσ
  have hdet : (noiseCovMatrix (Nr j) σSq).det.re = σSq ^ (Nr j) := by
    rw [noiseCovMatrix_def, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hinv : (noiseCovMatrix (Nr j) σSq)⁻¹ =
      ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [noiseCovMatrix_def, smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hσ.ne', Complex.ofReal_one, one_smul]
  rw [finiteLikelihood_def, mul_pow, mul_comm ((Real.pi ^ Nr j) * (σSq ^ Nr j)), ← div_div,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun mRest _ ↦ ?_
  rw [properComplexGaussianPDFReal_of_posDef _ _ hC, Fintype.card_fin, hdet, hinv, ← sub_sub]
  set v := y - (ch.H j j * G j) *ᵥ xj -
    ∑ t : {t : Fin K // t ≠ j}, (ch.H j t.1 * G t.1) *ᵥ fc.xVec t.1 (mRest t)
  have hquad : (star v ⬝ᵥ (((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ)) *ᵥ v).re =
      complexNormSq v / σSq := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← complexNormSq_eq_re_dotProduct, div_eq_inv_mul]
  rw [hquad, neg_div]
  ring

/-- Continuity of `y ↦ finiteLikelihood ch fc G σSq j xj y`. -/
theorem continuous_finiteLikelihood (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (xj : Fin (Nt j) → ℂ) :
    Continuous (finiteLikelihood ch fc G σSq j xj) := by
  rw [show finiteLikelihood ch fc G σSq j xj = _
    from funext (finiteLikelihood_def ch fc G σSq j xj)]
  refine continuous_const.mul (continuous_finset_sum' _ fun mRest _ ↦ ?_)
  refine Real.continuous_exp.comp ((Continuous.neg ?_).div_const σSq)
  simp_rw [complexNormSq_def]
  refine continuous_finset_sum' _ fun r _ ↦ Continuous.pow ?_ 2
  exact ((continuous_apply r).comp
    ((continuous_id.sub continuous_const).sub continuous_const)).norm

/-- Measurability of `y ↦ finiteLikelihood ch fc G σSq j xj y`. -/
theorem measurable_finiteLikelihood (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (xj : Fin (Nt j) → ℂ) :
    Measurable (finiteLikelihood ch fc G σSq j xj) :=
  (continuous_finiteLikelihood ch fc G σSq j xj).measurable

/-- Integrability of `finiteLikelihood ch fc G σSq j xj` with respect to Lebesgue product volume on
$\mathbb{C}^{N_{r_j}}$ whenever `0 < σSq`. -/
theorem integrable_finiteLikelihood (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) (xj : Fin (Nt j) → ℂ) :
    Integrable (finiteLikelihood ch fc G σSq j xj) := by
  have hfun : finiteLikelihood ch fc G σSq j xj =
      fun y ↦ (1 / ∏ t ∈ Finset.univ.erase j, (fc.M t : ℝ)) *
        ∑ mRest : fc.InterfIdx j,
          properComplexGaussianPDFReal
            ((ch.H j j * G j) *ᵥ xj +
              ∑ t : {t : Fin K // t ≠ j}, (ch.H j t.1 * G t.1) *ᵥ fc.xVec t.1 (mRest t))
            (noiseCovMatrix (Nr j) σSq) y :=
    funext (finiteLikelihood_eq_generalOutputDensity ch fc G hσ j xj)
  rw [hfun]
  exact (integrable_finsetSum _ fun mRest _ ↦
    integrable_properComplexGaussianPDFReal _ _).const_mul _

/-- The detector likelihood function `finiteLikelihood ch fc G σSq j xj` integrates to `1` over
$\mathbb{C}^{N_{r_j}}$ whenever `0 < σSq`. -/
theorem integral_finiteLikelihood_eq_one (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (xj : Fin (Nt j) → ℂ) :
    ∫ y, finiteLikelihood ch fc G σSq j xj y = 1 := by
  have hfun : finiteLikelihood ch fc G σSq j xj =
      fun y ↦ (1 / ∏ t ∈ Finset.univ.erase j, (fc.M t : ℝ)) *
        ∑ mRest : fc.InterfIdx j,
          properComplexGaussianPDFReal
            ((ch.H j j * G j) *ᵥ xj +
              ∑ t : {t : Fin K // t ≠ j}, (ch.H j t.1 * G t.1) *ᵥ fc.xVec t.1 (mRest t))
            (noiseCovMatrix (Nr j) σSq) y :=
    funext (finiteLikelihood_eq_generalOutputDensity ch fc G hσ j xj)
  rw [hfun, integral_const_mul, integral_finsetSum _ fun mRest _ ↦
    integrable_properComplexGaussianPDFReal _ _]
  have hC : (noiseCovMatrix (Nr j) σSq).PosDef := posDef_noiseCovMatrix hσ
  simp_rw [integral_properComplexGaussianPDFReal_eq_one _ hC, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, fc.card_interfIdx j, Nat.cast_prod]
  have hprod : 0 < ∏ t ∈ Finset.univ.erase j, (fc.M t : ℝ) :=
    Finset.prod_pos fun t _ ↦ Nat.cast_pos.mpr (fc.M_pos t)
  exact one_div_mul_cancel hprod.ne'

/-- The conditional received output measure `finiteUserOutputMeasure ch fc G σSq j mj` has exact
Lebesgue density `finiteLikelihood ch fc G σSq j (fc.xVec j mj)`. -/
theorem finiteUserOutputMeasure_eq_withDensity_finiteLikelihood (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (mj : fc.CodebookIdx j) :
    finiteUserOutputMeasure ch fc G σSq j mj =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (finiteLikelihood ch fc G σSq j (fc.xVec j mj) y)) := by
  rw [finiteUserOutputMeasure_eq_withDensity ch fc G hσ j mj]
  simp_rw [finiteUserOutputPDFReal_eq_finiteLikelihood ch fc G hσ j mj]

end LikelihoodDensity

/-! ### 3. Extrinsic Log-Likelihood Ratio Decomposition -/

section ExtrinsicLLR

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Full-vector a priori exponential weight $\exp(\frac{1}{2} \mathbf{s}_j^T \mathbf{L}_A)$
for a coded bit vector `s : Fin B → Bool` and a priori LLR vector `LA : Fin B → ℝ`. -/
noncomputable def aprioriBitWeight {B : ℕ} (LA : Fin B → ℝ) (s : Fin B → Bool) : ℝ :=
  Real.exp ((1 / 2 : ℝ) * ∑ b : Fin B, (if s b then (1 : ℝ) else -1) * LA b)

theorem aprioriBitWeight_def {B : ℕ} (LA : Fin B → ℝ) (s : Fin B → Bool) :
    aprioriBitWeight LA s =
      Real.exp ((1 / 2 : ℝ) * ∑ b : Fin B, (if s b then (1 : ℝ) else -1) * LA b) := by
  rfl

theorem aprioriBitWeight_pos {B : ℕ} (LA : Fin B → ℝ) (s : Fin B → Bool) :
    0 < aprioriBitWeight LA s :=
  Real.exp_pos _

@[simp]
theorem aprioriBitWeight_zero {B : ℕ} (s : Fin B → Bool) :
    aprioriBitWeight (0 : Fin B → ℝ) s = 1 := by
  simp [aprioriBitWeight_def]

/-- Numerator sum of `extrinsicLLR` over bit vectors `s` with `s bitIdx = true`. -/
noncomputable def extrinsicNum {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = true),
    finiteLikelihood ch fc G σSq j (bitMap s) y *
      Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
        (if s b then (1 : ℝ) else -1) * LA b)

theorem extrinsicNum_def {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) :
    extrinsicNum ch fc G σSq j bitMap LA y bitIdx =
      ∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = true),
        finiteLikelihood ch fc G σSq j (bitMap s) y *
          Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
            (if s b then (1 : ℝ) else -1) * LA b) := by
  rfl

/-- Denominator sum of `extrinsicLLR` over bit vectors `s` with `s bitIdx = false`. -/
noncomputable def extrinsicDen {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = false),
    finiteLikelihood ch fc G σSq j (bitMap s) y *
      Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
        (if s b then (1 : ℝ) else -1) * LA b)

theorem extrinsicDen_def {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) :
    extrinsicDen ch fc G σSq j bitMap LA y bitIdx =
      ∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = false),
        finiteLikelihood ch fc G σSq j (bitMap s) y *
          Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
            (if s b then (1 : ℝ) else -1) * LA b) := by
  rfl

theorem extrinsicLLR_eq_logb_div {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) :
    extrinsicLLR ch fc G σSq j bitMap LA y bitIdx =
      Real.logb 2
        (extrinsicNum ch fc G σSq j bitMap LA y bitIdx /
          extrinsicDen ch fc G σSq j bitMap LA y bitIdx) := by
  rw [extrinsicLLR_def, extrinsicNum_def, extrinsicDen_def]

/-- Strict positivity of `extrinsicNum` whenever `0 < σSq`. -/
theorem extrinsicNum_pos {B : ℕ} (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) :
    0 < extrinsicNum ch fc G σSq j bitMap LA y bitIdx := by
  rw [extrinsicNum_def]
  refine Finset.sum_pos
    (fun s _ ↦ mul_pos (finiteLikelihood_pos ch fc G hσ j (bitMap s) y) (Real.exp_pos _)) ?_
  exact ⟨fun _ ↦ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Strict positivity of `extrinsicDen` whenever `0 < σSq`. -/
theorem extrinsicDen_pos {B : ℕ} (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) :
    0 < extrinsicDen ch fc G σSq j bitMap LA y bitIdx := by
  rw [extrinsicDen_def]
  refine Finset.sum_pos
    (fun s _ ↦ mul_pos (finiteLikelihood_pos ch fc G hσ j (bitMap s) y) (Real.exp_pos _)) ?_
  exact ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Natural-logarithm a posteriori LLR $L_{\mathrm{app}}(s_{j,i})$ including the full a priori
bit weight `aprioriBitWeight LA s` across all $B$ coded bits. -/
noncomputable def aposterioriNatLLR {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) : ℝ :=
  Real.log
    ((∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = true),
        finiteLikelihood ch fc G σSq j (bitMap s) y * aprioriBitWeight LA s) /
      (∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = false),
        finiteLikelihood ch fc G σSq j (bitMap s) y * aprioriBitWeight LA s))

theorem aposterioriNatLLR_def {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ)
    (bitIdx : Fin B) :
    aposterioriNatLLR ch fc G σSq j bitMap LA y bitIdx =
      Real.log
        ((∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = true),
            finiteLikelihood ch fc G σSq j (bitMap s) y * aprioriBitWeight LA s) /
          (∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = false),
            finiteLikelihood ch fc G σSq j (bitMap s) y * aprioriBitWeight LA s)) := by
  rfl

private theorem aprioriBitWeight_eq_true {B : ℕ} (LA : Fin B → ℝ) {s : Fin B → Bool}
    {bitIdx : Fin B} (hs : s bitIdx = true) :
    aprioriBitWeight LA s =
      Real.exp ((1 / 2 : ℝ) * LA bitIdx) *
        Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
          (if s b then (1 : ℝ) else -1) * LA b) := by
  rw [aprioriBitWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ bitIdx), hs]
  simp only [↓reduceIte, one_mul, mul_add, Real.exp_add]

private theorem aprioriBitWeight_eq_false {B : ℕ} (LA : Fin B → ℝ) {s : Fin B → Bool}
    {bitIdx : Fin B} (hs : s bitIdx = false) :
    aprioriBitWeight LA s =
      Real.exp (-(1 / 2 : ℝ) * LA bitIdx) *
        Real.exp ((1 / 2 : ℝ) * ∑ b ∈ Finset.univ.erase bitIdx,
          (if s b then (1 : ℝ) else -1) * LA b) := by
  rw [aprioriBitWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ bitIdx), hs]
  simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_add, mul_neg, Real.exp_add]

/-- Exact MAP/extrinsic decomposition: converting the base-2 extrinsic LLR
`extrinsicLLR` to natural logarithms yields `aposterioriNatLLR - LA bitIdx`, i.e., subtracting the
a priori bit LLR from the a posteriori LLR. -/
theorem realLog_mul_extrinsicLLR_eq_aposterioriNatLLR_sub {B : ℕ}
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt)
    {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ))
    (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ) (bitIdx : Fin B) :
    Real.log 2 * extrinsicLLR ch fc G σSq j bitMap LA y bitIdx =
      aposterioriNatLLR ch fc G σSq j bitMap LA y bitIdx - LA bitIdx := by
  set num := extrinsicNum ch fc G σSq j bitMap LA y bitIdx
  set den := extrinsicDen ch fc G σSq j bitMap LA y bitIdx
  have hnum_pos : 0 < num := extrinsicNum_pos ch fc G hσ j bitMap LA y bitIdx
  have hden_pos : 0 < den := extrinsicDen_pos ch fc G hσ j bitMap LA y bitIdx
  have hnum_eq :
      (∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = true),
          finiteLikelihood ch fc G σSq j (bitMap s) y * aprioriBitWeight LA s) =
        Real.exp ((1 / 2 : ℝ) * LA bitIdx) * num := by
    dsimp only [num]
    rw [extrinsicNum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [aprioriBitWeight_eq_true LA (Finset.mem_filter.mp hs).2]
    ring
  have hden_eq :
      (∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = false),
          finiteLikelihood ch fc G σSq j (bitMap s) y * aprioriBitWeight LA s) =
        Real.exp (-(1 / 2 : ℝ) * LA bitIdx) * den := by
    dsimp only [den]
    rw [extrinsicDen_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [aprioriBitWeight_eq_false LA (Finset.mem_filter.mp hs).2]
    ring
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hratio :
      (Real.exp ((1 / 2 : ℝ) * LA bitIdx) * num) /
          (Real.exp (-(1 / 2 : ℝ) * LA bitIdx) * den) =
        Real.exp (LA bitIdx) * (num / den) := by
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 1
    ring
  rw [extrinsicLLR_eq_logb_div, Real.logb, mul_div_cancel₀ _ hlog2,
    aposterioriNatLLR_def, hnum_eq, hden_eq, hratio,
    Real.log_mul (Real.exp_pos _).ne' (div_pos hnum_pos hden_pos).ne', Real.log_exp]
  ring

/-- Equivalent base-2 form of the MAP/extrinsic decomposition. -/
theorem extrinsicLLR_eq_aposterioriNatLLR_sub_div {B : ℕ}
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt)
    {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ))
    (LA : Fin B → ℝ) (y : Fin (Nr j) → ℂ) (bitIdx : Fin B) :
    extrinsicLLR ch fc G σSq j bitMap LA y bitIdx =
      (aposterioriNatLLR ch fc G σSq j bitMap LA y bitIdx - LA bitIdx) / Real.log 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [← realLog_mul_extrinsicLLR_eq_aposterioriNatLLR_sub ch fc G hσ j bitMap LA y bitIdx,
    mul_div_cancel_left₀ _ hlog2]

/-- At the initial turbo iteration (`LA = 0`), `extrinsicLLR` reduces to the log-likelihood ratio
of the un-weighted finite-alphabet detector likelihood sums. -/
theorem extrinsicLLR_zero_apriori {B : ℕ} (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (bitMap : (Fin B → Bool) → (Fin (Nt j) → ℂ)) (y : Fin (Nr j) → ℂ) (bitIdx : Fin B) :
    extrinsicLLR ch fc G σSq j bitMap 0 y bitIdx =
      Real.logb 2
        ((∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = true),
            finiteLikelihood ch fc G σSq j (bitMap s) y) /
          (∑ s ∈ Finset.univ.filter (fun s : Fin B → Bool ↦ s bitIdx = false),
            finiteLikelihood ch fc G σSq j (bitMap s) y)) := by
  simp [extrinsicLLR_def]

end ExtrinsicLLR

end Papers.arxiv_1307_4815
