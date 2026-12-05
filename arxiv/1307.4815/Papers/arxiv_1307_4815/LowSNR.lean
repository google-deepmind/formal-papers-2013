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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_1307_4815.AchievableRate

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Low-SNR Asymptotic Regime: Finite-Alphabet and Gaussian Beamforming

This module formalizes Proposition 2 and Corollary 1 (with Appendices B–C) from Yongpeng Wu,
Chengshan Xiao, Xiqi Gao, John D. Matyjas, and Zhi Ding, *Linear Precoder Design for MIMO
Interference Channels with Finite-Alphabet Signaling*, `arXiv:1307.4815v1`, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_1307_4815.integral_exp_neg_complexNormSq_div_noiseMeasure`: exact complex
  Gaussian expectation identity (`\label{eqn:I_low_02}`–`\label{eqn:I_low_03}`).
- `Papers.arxiv_1307_4815.tildeFiniteUserRate`,
  `Papers.arxiv_1307_4815.tildeFiniteUserRate_lowSnr_isLittleO`,
  `Papers.arxiv_1307_4815.lowSnrBeamformingPrecoder`,
  `lowSnrBeamformingPrecoder_optimal_tildeFinite`: **Proposition 2**, proving first-order Taylor
  expansion at
  $\sigma^2 \to \infty$ and spectral optimality of dominant-eigenmode beamforming.
- `Papers.arxiv_1307_4815.gaussianUserRate_lowSnr_isLittleO`,
  `Papers.arxiv_1307_4815.gaussianWSR_lowSnr_isLittleO`,
  `Papers.arxiv_1307_4815.lowSnrBeamformingPrecoder_optimal_gaussian`,
  `lowSnrBeamformingPrecoder_optimal_gaussianWSR`: **Corollary 1**, matching the Gaussian
  first-order rate expansion and beamforming
  optimum.

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section III-A and Appendix B:
  Proposition 2 definitions and theorems.
- Section III-A and Appendix C:
  Corollary 1 definitions and theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Matrix TauCeti TauCeti.Probability Asymptotics
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder Topology

namespace Papers.arxiv_1307_4815

/-! ### 1. Proposition 2: Exact Gaussian Expectation, Low-SNR Expansion, and Beamforming -/

section Proposition2

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

private theorem properComplexGaussianPDFReal_noiseCov_eq {d : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (μ y : Fin d → ℂ) :
    properComplexGaussianPDFReal μ (noiseCovMatrix d σSq) y =
      (Real.pi ^ d * σSq ^ d)⁻¹ * Real.exp (-complexNormSq (y - μ) / σSq) := by
  have hC : (noiseCovMatrix d σSq).PosDef := posDef_noiseCovMatrix hσ
  have hdet : (noiseCovMatrix d σSq).det.re = σSq ^ d := by
    rw [noiseCovMatrix_def, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hinv : (noiseCovMatrix d σSq)⁻¹ =
      ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [noiseCovMatrix_def, smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hσ.ne', Complex.ofReal_one, one_smul]
  rw [properComplexGaussianPDFReal_of_posDef _ _ hC, Fintype.card_fin, hdet, hinv,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← complexNormSq_eq_re_dotProduct,
    mul_comm σSq⁻¹, ← div_eq_mul_inv, neg_div, div_eq_inv_mul]

private theorem integral_noiseMeasure_eq_volume_aux {d : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (f : (Fin d → ℂ) → ℝ) :
    (∫ nVec, f nVec ∂noiseMeasure d σSq) =
      ∫ nVec, properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec * f nVec ∂volume := by
  have hC : (noiseCovMatrix d σSq).PosDef := posDef_noiseCovMatrix hσ
  rw [noiseMeasure_def, properComplexGaussianMeasure_eq_withDensity 0 hC,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_properComplexGaussianPDF 0 (noiseCovMatrix d σSq))
      (ae_of_all _ fun nVec ↦ (properComplexGaussianPDF_ne_top _ _ _).lt_top)]
  refine integral_congr_ae (ae_of_all _ fun nVec ↦ ?_)
  simp [toReal_properComplexGaussianPDF]

private theorem complexNormSq_add_add_self {d : ℕ} (v nVec : Fin d → ℂ) :
    complexNormSq (v + nVec) + complexNormSq nVec =
      (1 / 2 : ℝ) * complexNormSq v + 2 * complexNormSq (nVec - (-(2⁻¹ : ℂ) • v)) := by
  simp only [complexNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : ‖(v + nVec) r‖ ^ 2 = (v r).re ^ 2 + 2 * (v r).re * (nVec r).re + (nVec r).re ^ 2 +
      ((v r).im ^ 2 + 2 * (v r).im * (nVec r).im + (nVec r).im ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
    ring
  have h2 : ‖nVec r‖ ^ 2 = (nVec r).re ^ 2 + (nVec r).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h3 : ‖v r‖ ^ 2 = (v r).re ^ 2 + (v r).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h4 : ‖(nVec - (-(2⁻¹ : ℂ) • v)) r‖ ^ 2 =
      ((nVec r).re + (1 / 2 : ℝ) * (v r).re) ^ 2 +
        ((nVec r).im + (1 / 2 : ℝ) * (v r).im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im]
    norm_num; ring
  rw [h1, h2, h3, h4]
  ring

/-- Exact complex Gaussian expectation identity:
$E_{\mathbf{n}}[\exp(-\|\mathbf{v}+\mathbf{n}\|^2/\sigma^2)] = 2^{-d} \exp(-\|\mathbf{v}\|^2 /
(2\sigma^2))$ for $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_d)$. -/
theorem integral_exp_neg_complexNormSq_div_noiseMeasure {d : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (v : Fin d → ℂ) :
    (∫ nVec : Fin d → ℂ, Real.exp (-complexNormSq (v + nVec) / σSq) ∂noiseMeasure d σSq) =
      (2 : ℝ)⁻¹ ^ d * Real.exp (-complexNormSq v / (2 * σSq)) := by
  have hσ2 : 0 < σSq / 2 := half_pos hσ
  have hC2 : (noiseCovMatrix d (σSq / 2)).PosDef := posDef_noiseCovMatrix hσ2
  rw [integral_noiseMeasure_eq_volume_aux hσ]
  have hfun : (fun nVec : Fin d → ℂ ↦
      properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec *
        Real.exp (-complexNormSq (v + nVec) / σSq)) =
      fun nVec ↦ ((2 : ℝ)⁻¹ ^ d * Real.exp (-complexNormSq v / (2 * σSq))) *
        properComplexGaussianPDFReal (-(2⁻¹ : ℂ) • v) (noiseCovMatrix d (σSq / 2)) nVec := by
    ext nVec
    rw [properComplexGaussianPDFReal_noiseCov_eq hσ, properComplexGaussianPDFReal_noiseCov_eq hσ2,
      sub_zero]
    have hpow : (Real.pi ^ d * (σSq / 2) ^ d)⁻¹ =
        (2 : ℝ) ^ d * (Real.pi ^ d * σSq ^ d)⁻¹ := by
      rw [div_pow, mul_div_assoc', inv_div]
      field_simp [(pow_pos Real.pi_pos d).ne', (pow_pos hσ d).ne']
    have hsq := complexNormSq_add_add_self v nVec
    have hexp : Real.exp (-complexNormSq nVec / σSq) *
        Real.exp (-complexNormSq (v + nVec) / σSq) =
        Real.exp (-complexNormSq v / (2 * σSq)) *
          Real.exp (-complexNormSq (nVec - (-(2⁻¹ : ℂ) • v)) / (σSq / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have hid : -complexNormSq nVec / σSq + -complexNormSq (v + nVec) / σSq =
          -(complexNormSq (v + nVec) + complexNormSq nVec) / σSq := by ring
      rw [hid, hsq]
      ring
    calc (Real.pi ^ d * σSq ^ d)⁻¹ * Real.exp (-complexNormSq nVec / σSq) *
          Real.exp (-complexNormSq (v + nVec) / σSq)
        = (Real.pi ^ d * σSq ^ d)⁻¹ * (Real.exp (-complexNormSq nVec / σSq) *
            Real.exp (-complexNormSq (v + nVec) / σSq)) := by ring
      _ = (Real.pi ^ d * σSq ^ d)⁻¹ * (Real.exp (-complexNormSq v / (2 * σSq)) *
            Real.exp (-complexNormSq (nVec - (-(2⁻¹ : ℂ) • v)) / (σSq / 2))) := by rw [hexp]
      _ = ((2 : ℝ)⁻¹ ^ d * Real.exp (-complexNormSq v / (2 * σSq))) *
            ((2 : ℝ) ^ d * (Real.pi ^ d * σSq ^ d)⁻¹ *
              Real.exp (-complexNormSq (nVec - (-(2⁻¹ : ℂ) • v)) / (σSq / 2))) := by
          have h2 : (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
          calc _ = ((2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d) * ((Real.pi ^ d * σSq ^ d)⁻¹ *
              (Real.exp (-complexNormSq v / (2 * σSq)) *
                Real.exp (-complexNormSq (nVec - (-(2⁻¹ : ℂ) • v)) / (σSq / 2)))) := by
                rw [h2, one_mul]
            _ = _ := by ring
      _ = _ := by rw [hpow]
  rw [hfun, integral_const_mul, integral_properComplexGaussianPDFReal_eq_one _ hC2, mul_one]

/-- Parameterized Jensen inner sum $\sum_n \exp(-\frac{u}{2} \|\sum_{i=1}^K \mathbf{H}_{ji}
\mathbf{G}_i \mathbf{d}_{i,m_i,n_i}\|^2)$ with inverse noise variance $u = 1/\sigma^2$. -/
noncomputable def tildeFiniteH1Param (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (j : Fin K) (u : ℝ) (m : fc.JointIdx) : ℝ :=
  ∑ n : fc.JointIdx,
    Real.exp (-(u / 2) *
      complexNormSq (∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i)))

theorem tildeFiniteH1Param_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (j : Fin K) (u : ℝ) (m : fc.JointIdx) :
    tildeFiniteH1Param ch fc G j u m =
      ∑ n : fc.JointIdx,
        Real.exp (-(u / 2) *
          complexNormSq (∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i))) := by
  rfl

/-- Parameterized Jensen interference sum $\sum_{n_{-j}} \exp(-\frac{u}{2} \|\sum_{i \ne j}
\mathbf{H}_{ji} \mathbf{G}_i \mathbf{d}_{i,m_i,n_i}\|^2)$ with $u = 1/\sigma^2$. -/
noncomputable def tildeFiniteH2Param (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (j : Fin K) (u : ℝ) (mRest : fc.InterfIdx j) : ℝ :=
  ∑ nRest : fc.InterfIdx j,
    Real.exp (-(u / 2) *
      complexNormSq (∑ i : {i : Fin K // i ≠ j},
        (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i)))

theorem tildeFiniteH2Param_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (j : Fin K) (u : ℝ) (mRest : fc.InterfIdx j) :
    tildeFiniteH2Param ch fc G j u mRest =
      ∑ nRest : fc.InterfIdx j,
        Real.exp (-(u / 2) *
          complexNormSq (∑ i : {i : Fin K // i ≠ j},
            (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i))) := by
  rfl

/-- Parameterized Jensen approximation $\tilde{R}_{j,\mathrm{finite}}(u)$ as a function of
$u = 1/\sigma^2$. -/
noncomputable def tildeFiniteUserRateParam (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (j : Fin K) (u : ℝ) : ℝ :=
  Real.logb 2 (fc.M j) -
    (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
      (∑ m : fc.JointIdx, Real.logb 2 (tildeFiniteH1Param ch fc G j u m) -
        ∑ m : fc.JointIdx, Real.logb 2 (tildeFiniteH2Param ch fc G j u (fc.projInterf j m)))

theorem tildeFiniteUserRateParam_def (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (j : Fin K) (u : ℝ) :
    tildeFiniteUserRateParam ch fc G j u =
      Real.logb 2 (fc.M j) -
        (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
          (∑ m : fc.JointIdx, Real.logb 2 (tildeFiniteH1Param ch fc G j u m) -
            ∑ m : fc.JointIdx,
              Real.logb 2 (tildeFiniteH2Param ch fc G j u (fc.projInterf j m))) := by
  rfl

/-- Jensen approximation $\tilde{R}_{j,\mathrm{finite}}$ of user $j$'s
finite-alphabet rate at noise variance $\sigma^2$. -/
noncomputable def tildeFiniteUserRate (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) : ℝ :=
  tildeFiniteUserRateParam ch fc G j σSq⁻¹

theorem tildeFiniteUserRate_def (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    tildeFiniteUserRate ch fc G σSq j = tildeFiniteUserRateParam ch fc G j σSq⁻¹ := by
  rfl

@[simp]
theorem tildeFiniteUserRateParam_zero (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (j : Fin K) :
    tildeFiniteUserRateParam ch fc G j 0 = 0 := by
  rw [tildeFiniteUserRateParam_def]
  have h1 : ∀ m, tildeFiniteH1Param ch fc G j 0 m = ∏ i : Fin K, (fc.M i : ℝ) := fun m ↦ by
    simp [tildeFiniteH1Param_def, fc.card_jointIdx]
  have h2 : ∀ mRest, tildeFiniteH2Param ch fc G j 0 mRest =
      ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) := fun mRest ↦ by
    simp [tildeFiniteH2Param_def, fc.card_interfIdx j]
  simp_rw [h1, h2, Finset.sum_const, Finset.card_univ, fc.card_jointIdx, nsmul_eq_mul,
    Nat.cast_prod]
  have hMj_pos : (0 : ℝ) < fc.M j := Nat.cast_pos.mpr (fc.M_pos j)
  have hprod_pos : 0 < ∏ i : Fin K, (fc.M i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)
  have hpe_pos : 0 < ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)
  have hprod : (∏ i : Fin K, (fc.M i : ℝ)) =
      (fc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ)) (Finset.mem_univ j)).symm
  rw [hprod, Real.logb_mul hMj_pos.ne' hpe_pos.ne']
  field_simp [hMj_pos.ne', hpe_pos.ne']
  ring

private theorem integral_expSum_noiseMeasure {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin d → ℂ) {σSq : ℝ} (hσ : 0 < σSq) :
    (∫ nVec : Fin d → ℂ, ∑ n : ι, Real.exp (-complexNormSq (v n + nVec) / σSq)
        ∂noiseMeasure d σSq) =
      (2 : ℝ)⁻¹ ^ d * ∑ n : ι, Real.exp (-(σSq⁻¹ / 2) * complexNormSq (v n)) := by
  have hint : ∀ n : ι, Integrable (fun nVec : Fin d → ℂ ↦
      Real.exp (-complexNormSq (v n + nVec) / σSq)) (noiseMeasure d σSq) := fun n ↦ by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun nVec ↦ ?_)
    · simp only [complexNormSq_def]
      fun_prop
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (complexNormSq_nonneg _)) hσ.le
  rw [integral_finsetSum _ fun n _ ↦ hint n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_exp_neg_complexNormSq_div_noiseMeasure hσ]
  congr 2
  ring

/-- Cancellation identity (`\label{eqn:I_low_add_1}`–`\label{eqn:I_low_add_4}`): evaluating the
Gaussian noise expectations inside Jensen's approximation yields `tildeFiniteUserRate`, with the
$2^{-N_{r_j}}$ prefactors canceling between the two log terms. -/
theorem tildeFiniteUserRate_eq_logb_integral_finiteH (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) :
    tildeFiniteUserRate ch fc G σSq j =
      Real.logb 2 (fc.M j) -
        (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
          (∑ m : fc.JointIdx,
              Real.logb 2 (∫ nVec, finiteH1 ch fc G σSq j m nVec ∂noiseMeasure (Nr j) σSq) -
            ∑ m : fc.JointIdx,
              Real.logb 2 (∫ nVec, finiteH2 ch fc G σSq j (fc.projInterf j m) nVec
                ∂noiseMeasure (Nr j) σSq)) := by
  rw [tildeFiniteUserRate_def, tildeFiniteUserRateParam_def]
  have h1 : ∀ m : fc.JointIdx,
      (∫ nVec, finiteH1 ch fc G σSq j m nVec ∂noiseMeasure (Nr j) σSq) =
        (2 : ℝ)⁻¹ ^ Nr j * tildeFiniteH1Param ch fc G j σSq⁻¹ m := fun m ↦ by
    simp_rw [finiteH1_def]
    rw [integral_expSum_noiseMeasure _ hσ, tildeFiniteH1Param_def]
  have h2 : ∀ mRest : fc.InterfIdx j,
      (∫ nVec, finiteH2 ch fc G σSq j mRest nVec ∂noiseMeasure (Nr j) σSq) =
        (2 : ℝ)⁻¹ ^ Nr j * tildeFiniteH2Param ch fc G j σSq⁻¹ mRest := fun mRest ↦ by
    simp_rw [finiteH2_def]
    rw [integral_expSum_noiseMeasure _ hσ, tildeFiniteH2Param_def]
  have hc_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ Nr j := pow_pos (by norm_num) _
  have hH1_pos : ∀ m, 0 < tildeFiniteH1Param ch fc G j σSq⁻¹ m := fun m ↦ by
    rw [tildeFiniteH1Param_def]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hH2_pos : ∀ mRest, 0 < tildeFiniteH2Param ch fc G j σSq⁻¹ mRest := fun mRest ↦ by
    rw [tildeFiniteH2Param_def]
    exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  simp_rw [h1, h2]
  have hlog1 : ∀ m, Real.logb 2 ((2 : ℝ)⁻¹ ^ Nr j * tildeFiniteH1Param ch fc G j σSq⁻¹ m) =
      Real.logb 2 ((2 : ℝ)⁻¹ ^ Nr j) + Real.logb 2 (tildeFiniteH1Param ch fc G j σSq⁻¹ m) :=
    fun m ↦ Real.logb_mul hc_pos.ne' (hH1_pos m).ne'
  have hlog2 : ∀ m, Real.logb 2
      ((2 : ℝ)⁻¹ ^ Nr j * tildeFiniteH2Param ch fc G j σSq⁻¹ (fc.projInterf j m)) =
      Real.logb 2 ((2 : ℝ)⁻¹ ^ Nr j) +
        Real.logb 2 (tildeFiniteH2Param ch fc G j σSq⁻¹ (fc.projInterf j m)) :=
    fun m ↦ Real.logb_mul hc_pos.ne' (hH2_pos _).ne'
  simp_rw [hlog1, hlog2, Finset.sum_add_distrib]
  ring

private theorem hasDerivAt_logb_expSum_zero {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.logb 2 (∑ n : ι, Real.exp (-(u / 2) * c n)))
      (-(Real.logb 2 (Real.exp 1) / (2 * (Fintype.card ι : ℝ))) * ∑ n : ι, c n) 0 := by
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ n : ι, Real.exp (-(u / 2) * c n))
      (∑ n : ι, -(c n / 2)) 0 := by
    refine HasDerivAt.fun_sum fun n _ ↦ ?_
    have hexp : HasDerivAt (fun u : ℝ ↦ -(u / 2) * c n) (-(c n / 2)) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).div_const 2).neg.mul_const (c n)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp only [Pi.neg_apply, id])).congr_deriv (by ring)
    simpa using hexp.exp
  have hne : (∑ n : ι, Real.exp (-(0 / 2) * c n)) ≠ 0 := by
    simp only [zero_div, neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero
  have hlog := (hsum.log hne).div_const (Real.log 2)
  have hval : (∑ n : ι, Real.exp (-(0 / 2) * c n)) = (Fintype.card ι : ℝ) := by
    simp
  have hlogb_exp : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    simp [Real.logb, Real.log_exp]
  refine hlog.congr_deriv ?_
  rw [hval, hlogb_exp]
  simp only [Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

private theorem hasDerivAt_tildeFiniteUserRateParam_zero (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (j : Fin K) :
    HasDerivAt (tildeFiniteUserRateParam ch fc G j)
      (Real.logb 2 (Real.exp 1) / (2 * (∏ i : Fin K, (fc.M i : ℝ)) ^ 2) *
        ((∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
            complexNormSq (∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i))) -
          (fc.M j : ℝ) * ∑ m : fc.JointIdx, ∑ nRest : fc.InterfIdx j,
            complexNormSq (∑ i : {i : Fin K // i ≠ j},
              (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i)))) 0 := by
  have h1 : HasDerivAt (fun u : ℝ ↦ ∑ m : fc.JointIdx,
        Real.logb 2 (tildeFiniteH1Param ch fc G j u m))
      (∑ m : fc.JointIdx,
        -(Real.logb 2 (Real.exp 1) / (2 * (Fintype.card fc.JointIdx : ℝ))) *
          ∑ n : fc.JointIdx,
            complexNormSq (∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i))) 0 := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    rw [show (fun u : ℝ ↦ Real.logb 2 (tildeFiniteH1Param ch fc G j u m)) =
        fun u ↦ Real.logb 2 (∑ n : fc.JointIdx, Real.exp (-(u / 2) *
          complexNormSq (∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i)))) from
      funext fun u ↦ by rw [tildeFiniteH1Param_def]]
    exact hasDerivAt_logb_expSum_zero _
  have h2 : HasDerivAt (fun u : ℝ ↦ ∑ m : fc.JointIdx,
        Real.logb 2 (tildeFiniteH2Param ch fc G j u (fc.projInterf j m)))
      (∑ m : fc.JointIdx,
        -(Real.logb 2 (Real.exp 1) / (2 * (Fintype.card (fc.InterfIdx j) : ℝ))) *
          ∑ nRest : fc.InterfIdx j,
            complexNormSq (∑ i : {i : Fin K // i ≠ j},
              (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i))) 0 := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    rw [show (fun u : ℝ ↦ Real.logb 2 (tildeFiniteH2Param ch fc G j u (fc.projInterf j m))) =
        fun u ↦ Real.logb 2 (∑ nRest : fc.InterfIdx j, Real.exp (-(u / 2) *
          complexNormSq (∑ i : {i : Fin K // i ≠ j},
            (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i)))) from
      funext fun u ↦ by rw [tildeFiniteH2Param_def]]
    exact hasDerivAt_logb_expSum_zero _
  have hfull := (hasDerivAt_const (0 : ℝ) (Real.logb 2 (fc.M j))).sub
    (((h1.sub h2).const_mul (1 / ∏ i : Fin K, (fc.M i : ℝ))))
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
    dsimp only [Pi.sub_apply]; rw [tildeFiniteUserRateParam_def])).congr_deriv ?_
  rw [fc.card_jointIdx, fc.card_interfIdx j, Nat.cast_prod, Nat.cast_prod]
  have hprod : (∏ i : Fin K, (fc.M i : ℝ)) =
      (fc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ)) (Finset.mem_univ j)).symm
  have hMj_ne : (fc.M j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fc.M_pos j)).ne'
  have hpe_ne : (∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)).ne'
  simp only [← Finset.mul_sum]
  rw [hprod]
  field_simp [hMj_ne, hpe_ne]
  ring

private theorem complexNormSq_finsetSum {d : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → Fin d → ℂ) :
    complexNormSq (∑ i ∈ s, v i) =
      ∑ i ∈ s, ∑ k ∈ s, (star (v i) ⬝ᵥ v k).re := by
  simp only [complexNormSq_eq_re_dotProduct, star_sum, sum_dotProduct, dotProduct_sum,
    Complex.re_sum]
  exact Finset.sum_comm

private theorem sum_diffVec_eq_zero {fc : FiniteConstellation K Nt} (i : Fin K) :
    ∑ mi : fc.CodebookIdx i, ∑ ni : fc.CodebookIdx i, fc.diffVec i mi ni = 0 := by
  simp only [fc.diffVec_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, sub_self]

private theorem sum_diffVec_outer_eq (fc : FiniteConstellation K Nt)
    (hsym : fc.IsUnitCovSymmetric) (i : Fin K) :
    ∑ mi : fc.CodebookIdx i, ∑ ni : fc.CodebookIdx i,
        Matrix.vecMulVec (fc.diffVec i mi ni) (star (fc.diffVec i mi ni)) =
      (2 * (fc.M i : ℂ) ^ 2) • (1 : Matrix (Fin (Nt i)) (Fin (Nt i)) ℂ) := by
  rcases fc.isUnitCovSymmetric_iff.mp hsym with ⟨hmean, hcov⟩
  have hsum_x : ∑ mi : fc.CodebookIdx i, fc.xVec i mi = 0 := hmean i
  have hsum_star : ∑ mi : fc.CodebookIdx i, star (fc.xVec i mi) = 0 := by
    rw [← star_sum, hsum_x, star_zero]
  have hterm : ∀ mi ni : fc.CodebookIdx i,
      Matrix.vecMulVec (fc.diffVec i mi ni) (star (fc.diffVec i mi ni)) =
        Matrix.vecMulVec (fc.xVec i mi) (star (fc.xVec i mi)) -
          Matrix.vecMulVec (fc.xVec i mi) (star (fc.xVec i ni)) -
          Matrix.vecMulVec (fc.xVec i ni) (star (fc.xVec i mi)) +
          Matrix.vecMulVec (fc.xVec i ni) (star (fc.xVec i ni)) := fun mi ni ↦ by
    ext a b
    simp [fc.diffVec_def, Matrix.vecMulVec_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ mi : fc.CodebookIdx i, ∑ _ni : fc.CodebookIdx i,
      Matrix.vecMulVec (fc.xVec i mi) (star (fc.xVec i mi))) =
      ((fc.M i : ℂ) ^ 2) • (1 : Matrix (Fin (Nt i)) (Fin (Nt i)) ℂ) := by
    simp_rw [Finset.sum_const, Finset.card_univ, fc.card_codebookIdx i, ← Finset.smul_sum,
      hcov i, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← sq]
  have h4 : (∑ _mi : fc.CodebookIdx i, ∑ ni : fc.CodebookIdx i,
      Matrix.vecMulVec (fc.xVec i ni) (star (fc.xVec i ni))) =
      ((fc.M i : ℂ) ^ 2) • (1 : Matrix (Fin (Nt i)) (Fin (Nt i)) ℂ) := by
    rw [Finset.sum_const, Finset.card_univ, fc.card_codebookIdx i, hcov i,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← sq]
  have h2 : (∑ mi : fc.CodebookIdx i, ∑ ni : fc.CodebookIdx i,
      Matrix.vecMulVec (fc.xVec i mi) (star (fc.xVec i ni))) = 0 := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hst : (∑ ni : fc.CodebookIdx i, star (fc.xVec i ni) b) = 0 := by
      simpa using congr_fun hsum_star b
    simp_rw [← Finset.mul_sum, hst, mul_zero, Finset.sum_const_zero]
  have h3 : (∑ mi : fc.CodebookIdx i, ∑ ni : fc.CodebookIdx i,
      Matrix.vecMulVec (fc.xVec i ni) (star (fc.xVec i mi))) = 0 := by
    rw [Finset.sum_comm]
    exact h2
  rw [h1, h2, h3, h4, sub_zero, sub_zero, ← add_smul]
  congr 1
  ring

private theorem sum_joint_mulVec_dot_eq_zero {d : ℕ} (fc : FiniteConstellation K Nt)
    (A : ∀ i : Fin K, Matrix (Fin d) (Fin (Nt i)) ℂ) {i k : Fin K} (hik : i ≠ k) :
    (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
      star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A k *ᵥ fc.diffVec k (m k) (n k))) = 0 := by
  have heq : (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
      star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A k *ᵥ fc.diffVec k (m k) (n k))) =
      ∑ p : fc.CodebookIdx i × fc.InterfIdx i, ∑ q : fc.CodebookIdx i × fc.InterfIdx i,
        star (A i *ᵥ fc.diffVec i p.1 q.1) ⬝ᵥ
          (A k *ᵥ fc.diffVec k (p.2 ⟨k, hik.symm⟩) (q.2 ⟨k, hik.symm⟩)) := by
    refine Fintype.sum_equiv (fc.splitJointEquiv i) _ _ fun m ↦ ?_
    refine Fintype.sum_equiv (fc.splitJointEquiv i) _ _ fun n ↦ ?_
    simp [fc.splitJointEquiv_apply]
  rw [heq]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ (mRest nRest : fc.InterfIdx i),
      (∑ mi : fc.CodebookIdx i, ∑ ni : fc.CodebookIdx i,
        star (A i *ᵥ fc.diffVec i mi ni) ⬝ᵥ
          (A k *ᵥ fc.diffVec k (mRest ⟨k, hik.symm⟩) (nRest ⟨k, hik.symm⟩))) = 0 := by
    intro mRest nRest
    simp_rw [← sum_dotProduct, ← star_sum, ← Matrix.mulVec_sum,
      sum_diffVec_eq_zero i, Matrix.mulVec_zero, star_zero, zero_dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun mRest _ ↦ ?_
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  exact Finset.sum_eq_zero fun nRest _ ↦ hinner mRest nRest

private theorem re_dotProduct_mulVec_eq_trace {d nt : ℕ} (A : Matrix (Fin d) (Fin nt) ℂ)
    (v : Fin nt → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = (A * Matrix.vecMulVec v (star v) * Aᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply, RCLike.star_def, dotProduct, Matrix.mulVec, Pi.star_apply,
    star_sum, star_mul']
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private theorem sum_joint_mulVec_diag_eq {d : ℕ} (fc : FiniteConstellation K Nt)
    (hsym : fc.IsUnitCovSymmetric) (A : ∀ i : Fin K, Matrix (Fin d) (Fin (Nt i)) ℂ) (i : Fin K) :
    (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
      (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A i *ᵥ fc.diffVec i (m i) (n i))).re) =
      2 * (∏ a : Fin K, (fc.M a : ℝ)) ^ 2 * (A i * (A i)ᴴ).trace.re := by
  have heq : (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
      star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A i *ᵥ fc.diffVec i (m i) (n i))) =
      ∑ p : fc.CodebookIdx i × fc.InterfIdx i, ∑ q : fc.CodebookIdx i × fc.InterfIdx i,
        star (A i *ᵥ fc.diffVec i p.1 q.1) ⬝ᵥ (A i *ᵥ fc.diffVec i p.1 q.1) := by
    refine Fintype.sum_equiv (fc.splitJointEquiv i) _ _ fun m ↦ ?_
    refine Fintype.sum_equiv (fc.splitJointEquiv i) _ _ fun n ↦ ?_
    simp [fc.splitJointEquiv_apply]
  have hre : (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
      (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A i *ᵥ fc.diffVec i (m i) (n i))).re) =
      (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
        star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A i *ᵥ fc.diffVec i (m i) (n i))).re := by
    simp [Complex.re_sum]
  rw [hre, heq]
  simp only [Fintype.sum_prod_type]
  have hinner : (∑ mi : fc.CodebookIdx i, ∑ ni : fc.CodebookIdx i,
      star (A i *ᵥ fc.diffVec i mi ni) ⬝ᵥ (A i *ᵥ fc.diffVec i mi ni)) =
      (2 * (fc.M i : ℂ) ^ 2) * (A i * (A i)ᴴ).trace := by
    simp_rw [re_dotProduct_mulVec_eq_trace, ← Matrix.trace_sum, ← Matrix.sum_mul,
      ← Matrix.mul_sum, sum_diffVec_outer_eq fc hsym i, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have hsplit : (∑ mi : fc.CodebookIdx i, ∑ _mRest : fc.InterfIdx i,
      ∑ ni : fc.CodebookIdx i, ∑ _nRest : fc.InterfIdx i,
        star (A i *ᵥ fc.diffVec i mi ni) ⬝ᵥ (A i *ᵥ fc.diffVec i mi ni)) =
      ((∏ a ∈ Finset.univ.erase i, (fc.M a : ℂ)) ^ 2) *
        ∑ mi : fc.CodebookIdx i, ∑ ni : fc.CodebookIdx i,
          star (A i *ᵥ fc.diffVec i mi ni) ⬝ᵥ (A i *ᵥ fc.diffVec i mi ni) := by
    simp only [Finset.sum_const, Finset.card_univ, fc.card_interfIdx i, nsmul_eq_mul,
      Nat.cast_prod, ← Finset.mul_sum]
    ring
  rw [hsplit, hinner]
  have hprod : (∏ a : Fin K, (fc.M a : ℝ)) =
      (fc.M i : ℝ) * ∏ a ∈ Finset.univ.erase i, (fc.M a : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun a ↦ (fc.M a : ℝ)) (Finset.mem_univ i)).symm
  have hprodC : (∏ a : Fin K, (fc.M a : ℂ)) =
      (fc.M i : ℂ) * ∏ a ∈ Finset.univ.erase i, (fc.M a : ℂ) := by
    exact_mod_cast hprod
  have hc : (∏ a ∈ Finset.univ.erase i, (fc.M a : ℂ)) ^ 2 *
      (2 * (fc.M i : ℂ) ^ 2 * (A i * (A i)ᴴ).trace) =
      ((2 * (∏ a : Fin K, (fc.M a : ℝ)) ^ 2 : ℝ) : ℂ) * (A i * (A i)ᴴ).trace := by
    push_cast [hprodC]
    ring
  rw [hc, Complex.re_ofReal_mul]

private theorem sum_joint_complexNormSq_diff {d : ℕ} (fc : FiniteConstellation K Nt)
    (hsym : fc.IsUnitCovSymmetric) (A : ∀ i : Fin K, Matrix (Fin d) (Fin (Nt i)) ℂ) :
    (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
        complexNormSq (∑ i : Fin K, A i *ᵥ fc.diffVec i (m i) (n i))) =
      2 * (∏ a : Fin K, (fc.M a : ℝ)) ^ 2 * ∑ i : Fin K, (A i * (A i)ᴴ).trace.re := by
  simp_rw [complexNormSq_finsetSum]
  have hswap : (∑ m : fc.JointIdx, ∑ n : fc.JointIdx, ∑ i : Fin K, ∑ k : Fin K,
      (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A k *ᵥ fc.diffVec k (m k) (n k))).re) =
      ∑ i : Fin K, ∑ k : Fin K, ∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
        (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A k *ᵥ fc.diffVec k (m k) (n k))).re := by
    calc (∑ m : fc.JointIdx, ∑ n : fc.JointIdx, ∑ i : Fin K, ∑ k : Fin K,
          (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A k *ᵥ fc.diffVec k (m k) (n k))).re)
        = ∑ m : fc.JointIdx, ∑ i : Fin K, ∑ n : fc.JointIdx, ∑ k : Fin K,
            (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ
              (A k *ᵥ fc.diffVec k (m k) (n k))).re :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin K, ∑ m : fc.JointIdx, ∑ n : fc.JointIdx, ∑ k : Fin K,
            (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ
              (A k *ᵥ fc.diffVec k (m k) (n k))).re := Finset.sum_comm
      _ = ∑ i : Fin K, ∑ m : fc.JointIdx, ∑ k : Fin K, ∑ n : fc.JointIdx,
            (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ
              (A k *ᵥ fc.diffVec k (m k) (n k))).re :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hdiag : ∀ i : Fin K, (∑ k : Fin K, ∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
      (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ (A k *ᵥ fc.diffVec k (m k) (n k))).re) =
      2 * (∏ a : Fin K, (fc.M a : ℝ)) ^ 2 * (A i * (A i)ᴴ).trace.re := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sum_joint_mulVec_diag_eq fc hsym A i]
    have hzero : (∑ k ∈ Finset.univ.erase i, ∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
        (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ
          (A k *ᵥ fc.diffVec k (m k) (n k))).re) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hre : (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
          (star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ
            (A k *ᵥ fc.diffVec k (m k) (n k))).re) =
          (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
            star (A i *ᵥ fc.diffVec i (m i) (n i)) ⬝ᵥ
              (A k *ᵥ fc.diffVec k (m k) (n k))).re := by
        simp [Complex.re_sum]
      rw [hre, sum_joint_mulVec_dot_eq_zero fc A (Finset.mem_erase.mp hk).1.symm, Complex.zero_re]
    rw [hzero, add_zero]
  simp_rw [hdiag, ← Finset.mul_sum]

private theorem sum_interf_complexNormSq_diff {d : ℕ} (fc : FiniteConstellation K Nt)
    (hsym : fc.IsUnitCovSymmetric) (A : ∀ i : Fin K, Matrix (Fin d) (Fin (Nt i)) ℂ)
    (j : Fin K) :
    (fc.M j : ℝ) * (∑ m : fc.JointIdx, ∑ nRest : fc.InterfIdx j,
        complexNormSq (∑ i : {i : Fin K // i ≠ j},
          A i.1 *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i))) =
      2 * (∏ a : Fin K, (fc.M a : ℝ)) ^ 2 *
        ∑ i ∈ Finset.univ.erase j, (A i * (A i)ᴴ).trace.re := by
  let A' : ∀ i : Fin K, Matrix (Fin d) (Fin (Nt i)) ℂ := fun i ↦ if i = j then 0 else A i
  have hsum_eq : (∑ m : fc.JointIdx, ∑ nRest : fc.InterfIdx j,
      complexNormSq (∑ i : {i : Fin K // i ≠ j},
        A i.1 *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i))) =
      (fc.M j : ℝ)⁻¹ * ∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
        complexNormSq (∑ i : Fin K, A' i *ᵥ fc.diffVec i (m i) (n i)) := by
    have hsplit : (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
        complexNormSq (∑ i : Fin K, A' i *ᵥ fc.diffVec i (m i) (n i))) =
        (fc.M j : ℝ) * ∑ m : fc.JointIdx, ∑ nRest : fc.InterfIdx j,
          complexNormSq (∑ i : {i : Fin K // i ≠ j},
            A i.1 *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i)) := by
      have hterm : ∀ m n : fc.JointIdx,
          (∑ i : Fin K, A' i *ᵥ fc.diffVec i (m i) (n i)) =
            ∑ i : {i : Fin K // i ≠ j},
              A i.1 *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (fc.projInterf j n i) := by
        intro m n
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hj0 : A' j = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        rw [hj0, Matrix.zero_mulVec, zero_add]
        refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
          (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩) ?_
        intro i hi
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [A', hne]
      simp_rw [hterm]
      have heq : (∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
          complexNormSq (∑ i : {i : Fin K // i ≠ j},
            A i.1 *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (fc.projInterf j n i))) =
          ∑ m : fc.JointIdx, ∑ p : fc.CodebookIdx j × fc.InterfIdx j,
            complexNormSq (∑ i : {i : Fin K // i ≠ j},
              A i.1 *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (p.2 i)) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        exact Fintype.sum_equiv (fc.splitJointEquiv j) _ _ fun n ↦ rfl
      rw [heq]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := (Finset.univ : Finset fc.JointIdx))]
      simp only [Finset.sum_const, Finset.card_univ, fc.card_codebookIdx j, nsmul_eq_mul]
    have hMj_ne : (fc.M j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fc.M_pos j)).ne'
    rw [hsplit, inv_mul_cancel_left₀ hMj_ne]
  have hMj_ne : (fc.M j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fc.M_pos j)).ne'
  rw [hsum_eq, mul_inv_cancel_left₀ hMj_ne, sum_joint_complexNormSq_diff fc hsym A']
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj0 : (A' j * (A' j)ᴴ).trace.re = 0 := by simp [A']
  rw [hj0, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hi).1
  simp [A', hne]

/-- **Proposition 2 (low-SNR expansion)**: under symmetric unit-covariance
constellations (`fc.IsUnitCovSymmetric`), $\tilde{R}_{j,\mathrm{finite}}(G, \sigma^2)$ admits the
exact first-order expansion $\frac{\log_2 e}{\sigma^2}\mathrm{tr}(\mathbf{H}_{jj}\mathbf{G}_j
\mathbf{G}_j^H\mathbf{H}_{jj}^H) + o(1/\sigma^2)$ as $\sigma^2 \to \infty$. -/
theorem tildeFiniteUserRate_lowSnr_isLittleO (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (hsym : fc.IsUnitCovSymmetric)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    (fun σSq ↦ tildeFiniteUserRate ch fc G σSq j -
      Real.logb 2 (Real.exp 1) *
        (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re * σSq⁻¹) =o[atTop]
      fun σSq ↦ σSq⁻¹ := by
  have hd := hasDerivAt_tildeFiniteUserRateParam_zero ch fc G j
  have hcoeff : Real.logb 2 (Real.exp 1) / (2 * (∏ i : Fin K, (fc.M i : ℝ)) ^ 2) *
      ((∑ m : fc.JointIdx, ∑ n : fc.JointIdx,
          complexNormSq (∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i))) -
        (fc.M j : ℝ) * ∑ m : fc.JointIdx, ∑ nRest : fc.InterfIdx j,
          complexNormSq (∑ i : {i : Fin K // i ≠ j},
            (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i))) =
      Real.logb 2 (Real.exp 1) * (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re := by
    rw [sum_joint_complexNormSq_diff fc hsym (fun i ↦ ch.H j i * G i),
      sum_interf_complexNormSq_diff fc hsym (fun i ↦ ch.H j i * G i) j]
    have hsub : (∑ i : Fin K, ((ch.H j i * G i) * (ch.H j i * G i)ᴴ).trace.re) -
        ∑ i ∈ Finset.univ.erase j, ((ch.H j i * G i) * (ch.H j i * G i)ᴴ).trace.re =
        ((ch.H j j * G j) * (ch.H j j * G j)ᴴ).trace.re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_right]
    have hprod_ne : (∏ i : Fin K, (fc.M i : ℝ)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)).ne'
    have hmat : (ch.H j j * G j) * (ch.H j j * G j)ᴴ =
        ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [← mul_sub, hsub, hmat]
    field_simp [hprod_ne]
  rw [hcoeff] at hd
  have hlo : (fun u : ℝ ↦ tildeFiniteUserRateParam ch fc G j u -
      Real.logb 2 (Real.exp 1) *
        (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re * u) =o[𝓝 (0 : ℝ)] id := by
    have h := (hasDerivAt_iff_isLittleO_nhds_zero).mp hd
    refine h.congr (fun u ↦ ?_) (fun _ ↦ rfl)
    simp only [zero_add, tildeFiniteUserRateParam_zero, sub_zero, smul_eq_mul, mul_comm u]
  have hcomp := hlo.comp_tendsto (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine hcomp.congr_left fun σSq ↦ ?_
  simp [tildeFiniteUserRate_def]

/-- Largest real eigenvalue $\lambda_{\max}(\mathbf{A})$ of an $n \times n$ Hermitian matrix
$\mathbf{A}$ (defaulting to $0$ when $n = 0$). -/
noncomputable def maxEigVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) : ℝ :=
  if hn : 0 < n then
    (Finset.univ.image hA.eigenvalues).max'
      (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
  else 0

theorem maxEigVal_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    maxEigVal A hA = if hn : 0 < n then
      (Finset.univ.image hA.eigenvalues).max'
        (Finset.image_nonempty.mpr ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
    else 0 := by
  rfl

theorem eigenvalues_le_maxEigVal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (i : Fin n) :
    hA.eigenvalues i ≤ maxEigVal A hA := by
  have hn : 0 < n := Fin.pos i
  rw [maxEigVal_def]
  split_ifs
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem maxEigVal_conjTranspose_mul_self_nonneg {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) :
    0 ≤ maxEigVal (Bᴴ * B) (Matrix.isHermitian_conjTranspose_mul_self B) := by
  by_cases hn : 0 < n
  · exact le_trans (Matrix.eigenvalues_conjTranspose_mul_self_nonneg B ⟨0, hn⟩)
      (eigenvalues_le_maxEigVal _ _)
  · rw [maxEigVal_def, dite_eq_right_iff.mpr fun h ↦ absurd h hn]

/-- Unit eigenvector $\mathbf{v}_{\max}(\mathbf{A})$ achieving the largest eigenvalue of an
$n \times n$ Hermitian matrix $\mathbf{A}$ ($n > 0$). -/
noncomputable def maxEigVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    Fin n → ℂ :=
  if hn : 0 < n then
    ⇑(hA.eigenvectorBasis
      (Classical.choose (Finset.exists_max_image Finset.univ hA.eigenvalues
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩)))
  else 0

theorem maxEigVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) :
    maxEigVec A hA = if hn : 0 < n then
      ⇑(hA.eigenvectorBasis
        (Classical.choose (Finset.exists_max_image Finset.univ hA.eigenvalues
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩)))
    else 0 := by
  rfl

private theorem maxEigVec_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (hn : 0 < n) :
    complexNormSq (maxEigVec A hA) = 1 ∧
      A *ᵥ maxEigVec A hA = (maxEigVal A hA : ℂ) • maxEigVec A hA := by
  set hEx := Finset.exists_max_image Finset.univ hA.eigenvalues ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set iMax := Classical.choose hEx
  have hiMax : ∀ i : Fin n, hA.eigenvalues i ≤ hA.eigenvalues iMax :=
    fun i ↦ (Classical.choose_spec hEx).2 i (Finset.mem_univ i)
  have heig_eq : hA.eigenvalues iMax = maxEigVal A hA := by
    refine le_antisymm (eigenvalues_le_maxEigVal hA iMax) ?_
    rw [maxEigVal_def]
    split_ifs
    exact Finset.max'_le _ _ _ fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact hiMax i
  have hvec : maxEigVec A hA = ⇑(hA.eigenvectorBasis iMax) := by
    rw [maxEigVec_def]
    split_ifs
    rfl
  have hnorm : complexNormSq (maxEigVec A hA) = 1 := by
    rw [hvec, complexNormSq_def, ← EuclideanSpace.norm_sq_eq (hA.eigenvectorBasis iMax),
      hA.eigenvectorBasis.orthonormal.norm_eq_one iMax, one_pow]
  have hmul : A *ᵥ maxEigVec A hA = (maxEigVal A hA : ℂ) • maxEigVec A hA := by
    rw [hvec, hA.mulVec_eigenvectorBasis iMax, heig_eq, Complex.coe_smul]
  exact ⟨hnorm, hmul⟩

/-- Low-SNR dominant-eigenmode beamforming precoder:
$\mathbf{G}_j = \sqrt{P_j} [\mathbf{v}_{\max,j} \ \mathbf{0}]$, where $\mathbf{v}_{\max,j}$ is a
unit eigenvector for the largest eigenvalue of $\mathbf{H}_{jj}^H \mathbf{H}_{jj}$. -/
noncomputable def lowSnrBeamformingPrecoder (ch : MIMOICChannel K Nt Nr)
    (P : Fin K → ℝ) : PrecoderProfile K Nt :=
  fun j r c ↦
    if c.1 = 0 then
      (Real.sqrt (P j) : ℂ) *
        maxEigVec ((ch.H j j)ᴴ * ch.H j j)
          (Matrix.isHermitian_conjTranspose_mul_self (ch.H j j)) r
    else 0

theorem lowSnrBeamformingPrecoder_def (ch : MIMOICChannel K Nt Nr) (P : Fin K → ℝ) :
    lowSnrBeamformingPrecoder ch P = fun j r c ↦
      if c.1 = 0 then
        (Real.sqrt (P j) : ℂ) *
          maxEigVec ((ch.H j j)ᴴ * ch.H j j)
            (Matrix.isHermitian_conjTranspose_mul_self (ch.H j j)) r
      else 0 := by
  rfl

@[simp]
theorem lowSnrBeamformingPrecoder_apply (ch : MIMOICChannel K Nt Nr) (P : Fin K → ℝ)
    (j : Fin K) (r c : Fin (Nt j)) :
    lowSnrBeamformingPrecoder ch P j r c =
      if c.1 = 0 then
        (Real.sqrt (P j) : ℂ) *
          maxEigVec ((ch.H j j)ᴴ * ch.H j j)
            (Matrix.isHermitian_conjTranspose_mul_self (ch.H j j)) r
      else 0 := by
  rfl

/-- Power feasibility of `lowSnrBeamformingPrecoder`. -/
theorem isPowerFeasible_lowSnrBeamformingPrecoder (ch : MIMOICChannel K Nt Nr)
    {P : Fin K → ℝ} (hP : ∀ j, 0 ≤ P j) :
    IsPowerFeasible P (lowSnrBeamformingPrecoder ch P) := by
  rw [isPowerFeasible_iff]
  intro j
  rw [frobeniusNormSq_def, Finset.sum_comm]
  by_cases hNt : 0 < Nt j
  · have hnorm := (maxEigVec_spec (Matrix.isHermitian_conjTranspose_mul_self (ch.H j j)) hNt).1
    let c0 : Fin (Nt j) := ⟨0, hNt⟩
    have hc0 : (∑ c : Fin (Nt j), ∑ r : Fin (Nt j),
        ‖lowSnrBeamformingPrecoder ch P j r c‖ ^ 2) =
        ∑ r : Fin (Nt j), ‖lowSnrBeamformingPrecoder ch P j r c0‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
      have hzero : (∑ c ∈ Finset.univ.erase c0, ∑ r : Fin (Nt j),
          ‖lowSnrBeamformingPrecoder ch P j r c‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : c.1 ≠ 0 := by
          intro h0
          exact (Finset.mem_erase.mp hc).1 (Fin.ext h0)
        simp [hne]
      rw [hzero, add_zero]
    rw [hc0]
    simp only [lowSnrBeamformingPrecoder_apply, c0, ↓reduceIte, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, ← Finset.mul_sum, ← complexNormSq_def, hnorm, mul_one,
      sq_abs, Real.sq_sqrt (hP j), le_refl]
  · have hemp : IsEmpty (Fin (Nt j)) := ⟨fun c ↦ hNt (Fin.pos c)⟩
    simp [hP j]

private theorem re_dotProduct_hermitian_le_maxEigVal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (w : Fin n → ℂ) :
    (star w ⬝ᵥ (A *ᵥ w)).re ≤ maxEigVal A hA * complexNormSq w := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let y : Fin n → ℂ := Uᴴ *ᵥ w
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
  have hspec : A = U * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      using hA.spectral_theorem
  have hquad : star w ⬝ᵥ (A *ᵥ w) =
      star y ⬝ᵥ (diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ y) := by
    conv_lhs =>
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
    have hst : star w ᵥ* U = star y := by
      simp [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hst]
  have hnorm_eq : complexNormSq y = complexNormSq w := by
    simp only [complexNormSq_eq_re_dotProduct, y]
    congr 1
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← dotProduct_mulVec,
      Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
  rw [hquad, ← hnorm_eq]
  simp only [dotProduct, Matrix.mulVec_diagonal, RCLike.ofReal_eq_complex_ofReal,
    Function.comp_apply, Complex.re_sum, Pi.star_apply, RCLike.star_def, complexNormSq_def,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hterm : (starRingEnd ℂ (y i) * ((hA.eigenvalues i : ℂ) * y i)).re =
      hA.eigenvalues i * ‖y i‖ ^ 2 := by
    rw [mul_left_comm, Complex.re_ofReal_mul, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [hterm]
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_maxEigVal hA i) (sq_nonneg _)

private theorem trace_conjTranspose_mul_mul_re {n : ℕ} (A G : Matrix (Fin n) (Fin n) ℂ) :
    (Gᴴ * A * G).trace.re =
      ∑ c : Fin n, (star (fun r ↦ G r c) ⬝ᵥ (A *ᵥ (fun r ↦ G r c))).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.star_def, dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg Complex.re ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact first-order trace gain achieved by `lowSnrBeamformingPrecoder`
(`0 < Nt j`, `0 ≤ P j`). -/
theorem lowSnrBeamformingPrecoder_trace_eq (ch : MIMOICChannel K Nt Nr) {P : Fin K → ℝ}
    (hP : ∀ j, 0 ≤ P j) {j : Fin K} (hNt : 0 < Nt j) :
    (ch.H j j * lowSnrBeamformingPrecoder ch P j * (lowSnrBeamformingPrecoder ch P j)ᴴ *
        (ch.H j j)ᴴ).trace.re =
      P j * maxEigVal ((ch.H j j)ᴴ * ch.H j j)
        (Matrix.isHermitian_conjTranspose_mul_self (ch.H j j)) := by
  let A := (ch.H j j)ᴴ * ch.H j j
  have hA : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self (ch.H j j)
  obtain ⟨hnorm, hmul⟩ := maxEigVec_spec hA hNt
  have htr : (ch.H j j * lowSnrBeamformingPrecoder ch P j *
      (lowSnrBeamformingPrecoder ch P j)ᴴ * (ch.H j j)ᴴ).trace =
      ((lowSnrBeamformingPrecoder ch P j)ᴴ * A * lowSnrBeamformingPrecoder ch P j).trace := by
    calc (ch.H j j * lowSnrBeamformingPrecoder ch P j *
          (lowSnrBeamformingPrecoder ch P j)ᴴ * (ch.H j j)ᴴ).trace
        = ((ch.H j j)ᴴ * (ch.H j j * lowSnrBeamformingPrecoder ch P j *
            (lowSnrBeamformingPrecoder ch P j)ᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (((ch.H j j)ᴴ * ch.H j j * lowSnrBeamformingPrecoder ch P j) *
            (lowSnrBeamformingPrecoder ch P j)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((lowSnrBeamformingPrecoder ch P j)ᴴ * A * lowSnrBeamformingPrecoder ch P j).trace := by
            rw [Matrix.trace_mul_comm]; simp [A, Matrix.mul_assoc]
  rw [htr, trace_conjTranspose_mul_mul_re]
  let c0 : Fin (Nt j) := ⟨0, hNt⟩
  have hdiag : ∀ c : Fin (Nt j),
      (star (fun r ↦ lowSnrBeamformingPrecoder ch P j r c) ⬝ᵥ
        (A *ᵥ (fun r ↦ lowSnrBeamformingPrecoder ch P j r c))).re =
      if c = c0 then P j * maxEigVal A hA else 0 := fun c ↦ by
    by_cases hc : c = c0
    · subst hc
      have hcol : (fun r ↦ lowSnrBeamformingPrecoder ch P j r c0) =
          ((Real.sqrt (P j) : ℂ) • maxEigVec A hA) := by
        ext r
        dsimp [A, c0]
        simp
      rw [hcol, Matrix.mulVec_smul, hmul, smul_smul, dotProduct_smul, star_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hst : star (Real.sqrt (P j) : ℂ) = (Real.sqrt (P j) : ℂ) := by simp
      have hassoc : (Real.sqrt (P j) : ℂ) * (maxEigVal A hA : ℂ) *
          (star (Real.sqrt (P j) : ℂ) * (star (maxEigVec A hA) ⬝ᵥ maxEigVec A hA)) =
          ((Real.sqrt (P j) * Real.sqrt (P j) * maxEigVal A hA : ℝ) : ℂ) *
            (star (maxEigVec A hA) ⬝ᵥ maxEigVec A hA) := by
        rw [hst]
        push_cast
        ring
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hassoc, Complex.re_ofReal_mul,
        ← complexNormSq_eq_re_dotProduct, hnorm, mul_one, Real.mul_self_sqrt (hP j)]
    · have hne : c.1 ≠ 0 := fun h0 ↦ hc (Fin.ext h0)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      have hcol0 : (fun r ↦ lowSnrBeamformingPrecoder ch P j r c) = 0 := by
        ext r
        simp [hne]
      rw [hcol0, star_zero, zero_dotProduct, Complex.zero_re]
  calc (∑ c : Fin (Nt j),
        (star (fun r ↦ lowSnrBeamformingPrecoder ch P j r c) ⬝ᵥ
          (A *ᵥ (fun r ↦ lowSnrBeamformingPrecoder ch P j r c))).re)
      = ∑ c : Fin (Nt j), (if c = c0 then P j * maxEigVal A hA else 0) :=
        Finset.sum_congr rfl fun c _ ↦ hdiag c
    _ = P j * maxEigVal A hA := by simp

private theorem trace_direct_gain_le_maxEigVal (ch : MIMOICChannel K Nt Nr) {P : Fin K → ℝ}
    (G : PrecoderProfile K Nt) (hfeas : IsPowerFeasible P G) (j : Fin K) :
    (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re ≤
      P j * maxEigVal ((ch.H j j)ᴴ * ch.H j j)
        (Matrix.isHermitian_conjTranspose_mul_self (ch.H j j)) := by
  let A := (ch.H j j)ᴴ * ch.H j j
  have hA : A.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self (ch.H j j)
  have htr : (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace =
      ((G j)ᴴ * A * G j).trace := by
    calc (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace
        = ((ch.H j j)ᴴ * (ch.H j j * G j * (G j)ᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (((ch.H j j)ᴴ * ch.H j j * G j) * (G j)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((G j)ᴴ * A * G j).trace := by rw [Matrix.trace_mul_comm]; simp [A, Matrix.mul_assoc]
  rw [htr, trace_conjTranspose_mul_mul_re]
  have hle_eig : (∑ c : Fin (Nt j),
      (star (fun r ↦ G j r c) ⬝ᵥ (A *ᵥ (fun r ↦ G j r c))).re) ≤
      maxEigVal A hA * frobeniusNormSq (G j) := by
    rw [frobeniusNormSq_def, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    simpa [complexNormSq_def] using re_dotProduct_hermitian_le_maxEigVal hA (fun r ↦ G j r c)
  exact le_trans hle_eig (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((isPowerFeasible_iff P G).mp hfeas j)
      (maxEigVal_conjTranspose_mul_self_nonneg _))

/-- **Proposition 2 (optimality)**: among
all power-feasible precoders `IsPowerFeasible P G`, `lowSnrBeamformingPrecoder ch P` maximizes
the exact first-order coefficient of `tildeFiniteUserRate ch fc G σSq j` as $\sigma^2 \to
\infty$. -/
theorem lowSnrBeamformingPrecoder_optimal_tildeFinite (ch : MIMOICChannel K Nt Nr)
    {P : Fin K → ℝ} (hP : ∀ j, 0 ≤ P j) {j : Fin K} (hNt : 0 < Nt j)
    {G : PrecoderProfile K Nt} (hfeas : IsPowerFeasible P G) :
    Real.logb 2 (Real.exp 1) * (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re ≤
      Real.logb 2 (Real.exp 1) *
        (ch.H j j * lowSnrBeamformingPrecoder ch P j *
          (lowSnrBeamformingPrecoder ch P j)ᴴ * (ch.H j j)ᴴ).trace.re := by
  have hlog_nonneg : 0 ≤ Real.logb 2 (Real.exp 1) :=
    Real.logb_nonneg (by norm_num) (Real.one_le_exp zero_le_one)
  rw [lowSnrBeamformingPrecoder_trace_eq ch hP hNt]
  exact mul_le_mul_of_nonneg_left (trace_direct_gain_le_maxEigVal ch G hfeas j) hlog_nonneg

end Proposition2

/-! ### 2. Corollary 1: Low-SNR Expansion and Beamforming Optimality for Gaussian Inputs -/

section Corollary1

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Total signal-only covariance $\sum_{i=1}^K \mathbf{H}_{ji}\mathbf{G}_i\mathbf{G}_i^H
\mathbf{H}_{ji}^H$ at receiver $j$. -/
def gaussianTotalSignalCov (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt) (j : Fin K) :
    Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ :=
  ∑ i : Fin K, (ch.H j i * G i) * (ch.H j i * G i)ᴴ

theorem gaussianTotalSignalCov_def (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    (j : Fin K) :
    gaussianTotalSignalCov ch G j =
      ∑ i : Fin K, (ch.H j i * G i) * (ch.H j i * G i)ᴴ := by
  rfl

/-- Interference-only signal covariance $\sum_{i \neq j} \mathbf{H}_{ji}\mathbf{G}_i\mathbf{G}_i^H
\mathbf{H}_{ji}^H$ at receiver $j$. -/
def gaussianInterfSignalCov (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt) (j : Fin K) :
    Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ :=
  ∑ i ∈ Finset.univ.erase j, (ch.H j i * G i) * (ch.H j i * G i)ᴴ

theorem gaussianInterfSignalCov_def (ch : MIMOICChannel K Nt Nr) (G : PrecoderProfile K Nt)
    (j : Fin K) :
    gaussianInterfSignalCov ch G j =
      ∑ i ∈ Finset.univ.erase j, (ch.H j i * G i) * (ch.H j i * G i)ᴴ := by
  rfl

private theorem posSemidef_mul_conjTranspose_self_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A * Aᴴ).PosSemidef := by
  simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Aᴴ

private theorem posSemidef_gaussianTotalSignalCov (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    (gaussianTotalSignalCov ch G j).PosSemidef := by
  rw [gaussianTotalSignalCov_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun i _ ↦ posSemidef_mul_conjTranspose_self_local _

private theorem posSemidef_gaussianInterfSignalCov (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    (gaussianInterfSignalCov ch G j).PosSemidef := by
  rw [gaussianInterfSignalCov_def]
  refine Finset.sum_induction _ (fun M : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun i _ ↦ posSemidef_mul_conjTranspose_self_local _

private theorem one_le_det_re_one_add_smul {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ (1 + (u : ℂ) • X).det.re := by
  have hsmul : ((u : ℂ) • X).PosSemidef := by
    have heq : (u : ℂ) • X = u • X := by ext a b; simp [Algebra.smul_def]
    rw [heq]
    exact hX.smul hu
  have h1 := Matrix.PosSemidef.one_le_det_one_add hsmul
  exact_mod_cast (RCLike.le_iff_re_im.mp h1).1

/-- Rewriting `gaussianUserRate` in terms of inverse noise variance $u = \sigma^{-2}$. -/
theorem gaussianUserRate_eq_one_add_smul (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) :
    gaussianUserRate ch G σSq j =
      Real.logb 2 (1 + (σSq⁻¹ : ℂ) • gaussianTotalSignalCov ch G j).det.re -
        Real.logb 2 (1 + (σSq⁻¹ : ℂ) • gaussianInterfSignalCov ch G j).det.re := by
  have hdet_eq : ∀ X : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ, X.PosSemidef →
      (noiseCovMatrix (Nr j) σSq + X).det.re =
        σSq ^ Nr j * (1 + (σSq⁻¹ : ℂ) • X).det.re := by
    intro X hX
    have hmat : noiseCovMatrix (Nr j) σSq + X =
        (σSq : ℂ) • (1 + (σSq⁻¹ : ℂ) • X) := by
      rw [noiseCovMatrix_def, smul_add, smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ.ne'), one_smul]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have htot := hdet_eq (gaussianTotalSignalCov ch G j) (posSemidef_gaussianTotalSignalCov ch G j)
  have hint := hdet_eq (gaussianInterfSignalCov ch G j)
    (posSemidef_gaussianInterfSignalCov ch G j)
  have htot_pos : 0 < (1 + (σSq⁻¹ : ℂ) • gaussianTotalSignalCov ch G j).det.re := by
    have h := one_le_det_re_one_add_smul (posSemidef_gaussianTotalSignalCov ch G j)
      (inv_nonneg.mpr hσ.le)
    rw [Complex.ofReal_inv] at h
    exact lt_of_lt_of_le zero_lt_one h
  have hint_pos : 0 < (1 + (σSq⁻¹ : ℂ) • gaussianInterfSignalCov ch G j).det.re := by
    have h := one_le_det_re_one_add_smul (posSemidef_gaussianInterfSignalCov ch G j)
      (inv_nonneg.mpr hσ.le)
    rw [Complex.ofReal_inv] at h
    exact lt_of_lt_of_le zero_lt_one h
  have hpow_ne : σSq ^ Nr j ≠ 0 := (pow_pos hσ _).ne'
  rw [gaussianUserRate_def, gaussianTotalCov_def, gaussianInterfCov_def,
    ← gaussianTotalSignalCov_def, ← gaussianInterfSignalCov_def, htot, hint,
    Real.logb_mul hpow_ne htot_pos.ne', Real.logb_mul hpow_ne hint_pos.ne']
  ring

private theorem hasDerivAt_logb_det_one_add_smul_zero {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    HasDerivAt (fun u : ℝ ↦ Real.logb 2 (1 + (u : ℂ) • X).det.re)
      (Real.logb 2 (Real.exp 1) * X.trace.re) 0 := by
  have hdet := (Matrix.hasDerivAt_det_one_add_smul X).real_of_complex
  have h1 : (1 + ((0 : ℝ) : ℂ) • X).det.re ≠ 0 := by simp
  have hlog := (hdet.log h1).div_const (Real.log 2)
  have hlogb_exp : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
    simp [Real.logb, Real.log_exp]
  refine hlog.congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_smul, add_zero, Matrix.det_one, Complex.one_re, div_one,
    hlogb_exp]
  ring

/-- **Corollary 1 (low-SNR expansion)**: the Gaussian user rate admits the
exact first-order Taylor expansion $R_j(G, \sigma^2) = \frac{\log_2 e}{\sigma^2}
\mathrm{tr}(\mathbf{H}_{jj}\mathbf{G}_j\mathbf{G}_j^H\mathbf{H}_{jj}^H) + o(1/\sigma^2)$ as
$\sigma^2 \to \infty$. -/
theorem gaussianUserRate_lowSnr_isLittleO (ch : MIMOICChannel K Nt Nr)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    (fun σSq ↦ gaussianUserRate ch G σSq j -
      Real.logb 2 (Real.exp 1) *
        (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re * σSq⁻¹) =o[atTop]
      fun σSq ↦ σSq⁻¹ := by
  let f : ℝ → ℝ := fun u ↦
    Real.logb 2 (1 + (u : ℂ) • gaussianTotalSignalCov ch G j).det.re -
      Real.logb 2 (1 + (u : ℂ) • gaussianInterfSignalCov ch G j).det.re
  have hd : HasDerivAt f
      (Real.logb 2 (Real.exp 1) *
        (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re) 0 := by
    have hdiff := (hasDerivAt_logb_det_one_add_smul_zero (gaussianTotalSignalCov ch G j)).sub
      (hasDerivAt_logb_det_one_add_smul_zero (gaussianInterfSignalCov ch G j))
    refine hdiff.congr_deriv ?_
    have htr : (gaussianTotalSignalCov ch G j).trace.re -
        (gaussianInterfSignalCov ch G j).trace.re =
        (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re := by
      rw [gaussianTotalSignalCov_def, gaussianInterfSignalCov_def, Matrix.trace_sum,
        Matrix.trace_sum, Complex.re_sum, Complex.re_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_right,
        Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [← mul_sub, htr]
  have hlo : (fun u : ℝ ↦ f u - Real.logb 2 (Real.exp 1) *
      (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re * u) =o[𝓝 (0 : ℝ)] id := by
    have hf0 : f 0 = 0 := by simp [f]
    have h := (hasDerivAt_iff_isLittleO_nhds_zero).mp hd
    refine h.congr (fun u ↦ ?_) (fun _ ↦ rfl)
    simp only [zero_add, hf0, sub_zero, smul_eq_mul, mul_comm u]
  have hcomp := hlo.comp_tendsto (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine hcomp.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σSq hσ
  simp only [Function.comp_apply, f, gaussianUserRate_eq_one_add_smul ch G hσ j,
    Complex.ofReal_inv]

/-- Low-SNR first-order Taylor expansion for the Gaussian weighted sum-rate `gaussianWSR`. -/
theorem gaussianWSR_lowSnr_isLittleO (ch : MIMOICChannel K Nt Nr) (μ : Fin K → ℝ)
    (G : PrecoderProfile K Nt) :
    (fun σSq ↦ gaussianWSR ch μ G σSq -
      (∑ j : Fin K, μ j * (Real.logb 2 (Real.exp 1) *
        (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re)) * σSq⁻¹) =o[atTop]
      fun σSq ↦ σSq⁻¹ := by
  have hsum : (fun σSq ↦ ∑ j : Fin K, μ j *
      (gaussianUserRate ch G σSq j -
        Real.logb 2 (Real.exp 1) *
          (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re * σSq⁻¹)) =o[atTop]
      fun σSq ↦ σSq⁻¹ := by
    refine (IsLittleO.sum fun j (_ : j ∈ Finset.univ) ↦
      (gaussianUserRate_lowSnr_isLittleO ch G j).const_mul_left (μ j)).congr_left
        fun σSq ↦ by simp [Finset.sum_apply]
  refine hsum.congr_left fun σSq ↦ ?_
  simp only [gaussianWSR_def, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Corollary 1 (optimality)**: `lowSnrBeamformingPrecoder ch P`
simultaneously maximizes the first-order term of `gaussianUserRate` for every user `j` (and of
`gaussianWSR` for nonnegative weights `μ`), matching the finite-alphabet low-SNR optimum. -/
theorem lowSnrBeamformingPrecoder_optimal_gaussian (ch : MIMOICChannel K Nt Nr)
    {P : Fin K → ℝ} (hP : ∀ j, 0 ≤ P j) {j : Fin K} (hNt : 0 < Nt j)
    {G : PrecoderProfile K Nt} (hfeas : IsPowerFeasible P G) :
    Real.logb 2 (Real.exp 1) * (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re ≤
      Real.logb 2 (Real.exp 1) *
        (ch.H j j * lowSnrBeamformingPrecoder ch P j *
          (lowSnrBeamformingPrecoder ch P j)ᴴ * (ch.H j j)ᴴ).trace.re :=
  lowSnrBeamformingPrecoder_optimal_tildeFinite ch hP hNt hfeas

theorem lowSnrBeamformingPrecoder_optimal_gaussianWSR (ch : MIMOICChannel K Nt Nr)
    {P μ : Fin K → ℝ} (hP : ∀ j, 0 ≤ P j) (hμ : ∀ j, 0 ≤ μ j) (hNt : ∀ j, 0 < Nt j)
    {G : PrecoderProfile K Nt} (hfeas : IsPowerFeasible P G) :
    (∑ j : Fin K, μ j * (Real.logb 2 (Real.exp 1) *
        (ch.H j j * G j * (G j)ᴴ * (ch.H j j)ᴴ).trace.re)) ≤
      ∑ j : Fin K, μ j * (Real.logb 2 (Real.exp 1) *
        (ch.H j j * lowSnrBeamformingPrecoder ch P j *
          (lowSnrBeamformingPrecoder ch P j)ᴴ * (ch.H j j)ᴴ).trace.re) :=
  Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left
      (lowSnrBeamformingPrecoder_optimal_gaussian ch hP (hNt j) hfeas) (hμ j)

end Corollary1

end Papers.arxiv_1307_4815
