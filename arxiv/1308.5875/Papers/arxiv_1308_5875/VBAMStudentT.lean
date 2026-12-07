module

public import Papers.arxiv_1308_5875.Defs
public import Papers.arxiv_1308_5875.KernelAndSLLN

import Mathlib.Probability.Distributions.Gamma
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isambi S. Mbalawata, Simo Särkkä, Matti
   Vihola, Heikki Haario, "Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive
   Kalman Filter", arXiv:1308.5875v3, https://arxiv.org/abs/1308.5875v3. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Multivariate Student-`t` Proposal Kernel for VBAM (`arXiv:1308.5875v3`, Remark 10)

Formalizes the general `d`-dimensional multivariate Student-`t` random-walk Metropolis–Hastings
proposal extension from Remark 10 (`Revised_VBAM_corrected.tex:1068-1076`) and Algorithm 2
(`Revised_VBAM_corrected.tex:731-733`) of Mbalawata–Särkkä–Vihola–Haario (`arXiv:1308.5875v3`),
using the Gamma–Gaussian scale-mixture representation:
1. Normalization (`lintegral_multivariateStudentTPDFReal_eq_one`) for arbitrary dimension `d : ℕ`,
   `nu > 0`, and `S.PosDef`.
2. Markov, reversibility, target invariance, and support-preservation properties of
   `vbamStudentTKernel`.
3. Total-variation Frobenius Lipschitz stability
   (`tvDist_multivariateStudentTMHKernel_le_frobenius`, `tvDist_vbamStudentTKernel_le_split`) and
   uniform small-set Doeblin minorization (`isSmallSetDoeblinMinorized_vbamStudentTKernel`).
4. Jointly measurable parameterized kernel `vbamStudentTParamKernel` (see `VBAMStudentTSLLN` for
   the end-to-end SLLN `th_slln_studentT`, `th_slln_studentT_rwm`, and 2D witness).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix ENNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_1308_5875

/-! ### 1. Multivariate Student-`t` Proposal Density and Scale-Mixture Normalization -/

private lemma posDef_of_isFeasibleCov' {d : ℕ} {mu₁ mu₂ : ℝ} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hmu₁ : 0 < mu₁) (hfeas : IsFeasibleCov mu₁ mu₂ Sigma) : Sigma.PosDef := by
  have hI : (mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hmu₁
  have hH : Sigma.IsHermitian := by
    rw [show Sigma = (Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
        mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ) by abel]
    exact hfeas.1.isHermitian.add hI.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  have h1 := hfeas.1.dotProduct_mulVec_nonneg x
  have h2 := hI.dotProduct_mulVec_pos hx
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1
  simp only [star_trivial] at h2 ⊢; linarith

private lemma quadForm_nonneg_of_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ v.ofLp ⬝ᵥ S⁻¹ *ᵥ v.ofLp := by
  simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg v.ofLp

private lemma ae_ne_zero_real : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
  rw [ae_iff]
  have : {t : ℝ | ¬ t ≠ 0} = {0} := by ext t; simp
  rw [this, Real.volume_singleton]

private lemma measurable_gammaPDF (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

private lemma multivariateStudentTPDFReal_of_pos {d : ℕ} {nu : ℝ} (hnu : 0 < nu)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    multivariateStudentTPDFReal nu x S y =
      Real.Gamma ((nu + d) / 2) /
          (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) *
        (1 + ((y - x).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - x).ofLp) / nu) ^ (-((nu + d) / 2)) := by
  simp only [multivariateStudentTPDFReal_def, hnu, ↓reduceIte]

/-- `multivariateStudentTPDFReal` is nonnegative everywhere when `S` is positive definite. -/
theorem multivariateStudentTPDFReal_nonneg {d : ℕ} {nu : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ multivariateStudentTPDFReal nu x S y := by
  rw [multivariateStudentTPDFReal_def]
  split_ifs with hnu
  · have hq : 0 ≤ (y - x).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - x).ofLp := quadForm_nonneg_of_posDef hS (y - x)
    have hdet : 0 < S.det := hS.det_pos
    have hg1 : 0 < Real.Gamma ((nu + d) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hg2 : 0 < Real.Gamma (nu / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · exact le_rfl

/-- `multivariateStudentTPDFReal` is strictly positive everywhere when `nu > 0` and `S.PosDef`. -/
theorem multivariateStudentTPDFReal_pos {d : ℕ} {nu : ℝ} (hnu : 0 < nu)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateStudentTPDFReal nu x S y := by
  rw [multivariateStudentTPDFReal_of_pos hnu]
  have hq : 0 ≤ (y - x).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - x).ofLp := quadForm_nonneg_of_posDef hS (y - x)
  have hdet : 0 < S.det := hS.det_pos
  have hg1 : 0 < Real.Gamma ((nu + d) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (nu / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma dotProduct_mulVec_eq_inner {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    v.ofLp ⬝ᵥ A *ᵥ v.ofLp = ⟪v, A.toEuclideanLin v⟫ := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]; simp

private lemma inv_smul_posDef {d : ℕ} {c : ℝ} (hc : c ≠ 0) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) : (c • S)⁻¹ = c⁻¹ • S⁻¹ := by
  let _ := hS.isUnit.invertible
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_inv_of_invertible]

private lemma measurable_uncurry_multivariateStudentTPDFReal {d : ℕ} (nu : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (Function.uncurry (fun x y : EuclideanSpace ℝ (Fin d) ↦
      multivariateStudentTPDFReal nu x S y)) := by
  by_cases hnu : 0 < nu
  · have hfun : (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
        multivariateStudentTPDFReal nu x S y) = fun p ↦
        Real.Gamma ((nu + d) / 2) /
          (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) *
        (1 + (∑ i : Fin d, ∑ j : Fin d,
          (p.2 i - p.1 i) * (S⁻¹ i j * (p.2 j - p.1 j))) / nu) ^ (-((nu + d) / 2)) := by
      ext ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, multivariateStudentTPDFReal_def, hnu, ↓reduceIte]
      have hquad : (y - x).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - x).ofLp =
          ∑ i : Fin d, ∑ j : Fin d, (y i - x i) * (S⁻¹ i j * (y j - x j)) := by
        simp only [dotProduct, Matrix.mulVec, PiLp.sub_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hquad]
    rw [hfun]
    refine measurable_const.mul ((measurable_const.add ?_).pow_const _)
    refine (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦ ?_).div_const nu
    have hi : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        q.2 i - q.1 i) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst)).measurable
    have hj : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        q.2 j - q.1 j) :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst)).measurable
    exact hi.mul (measurable_const.mul hj)
  · have hzero : (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
        multivariateStudentTPDFReal nu x S y) = 0 := by
      ext ⟨x, y⟩; simp [multivariateStudentTPDFReal_def, hnu]
    rw [hzero]
    exact measurable_zero

private lemma measurable_gamma_gaussian_pair {d : ℕ} (nu : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      gammaPDF (nu / 2) 1 p.1 *
        TauCeti.Probability.multivariateGaussianPDF x ((nu / (2 * p.1)) • S) p.2) := by
  refine ((measurable_gammaPDF (nu / 2) 1).comp measurable_fst).mul ?_
  have hc_meas : Measurable (fun t : ℝ ↦ nu / (2 * t)) :=
    measurable_const.div (measurable_const.mul measurable_id)
  have hS_cont : Continuous (fun c : ℝ ↦ c • S) := continuous_id.smul continuous_const
  have hdet_cont : Continuous (fun c : ℝ ↦ (c • S).det) := hS_cont.matrix_det
  have hdet_meas : Measurable (fun t : ℝ ↦ ((nu / (2 * t)) • S).det) :=
    hdet_cont.measurable.comp hc_meas
  have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.Probability.multivariateGaussianPDFReal x ((nu / (2 * p.1)) • S) p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        ((nu / (2 * p.1)) • S).det ^ (-(1 : ℝ) / 2) *
        Real.exp (-(∑ i : Fin d, ∑ j : Fin d,
          (p.2 i - x i) *
            ((((nu / (2 * p.1)) • S).det⁻¹ * ((nu / (2 * p.1)) • S).adjugate i j) *
              (p.2 j - x j))) / 2) := by
    ext ⟨t, y⟩
    simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
    congr 3
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, PiLp.sub_apply, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def]
  refine Measurable.ennreal_ofReal ?_
  rw [hfun]
  refine (measurable_const.mul ((hdet_meas.comp measurable_fst).pow_const _)).mul ?_
  refine Real.continuous_exp.measurable.comp ((Measurable.neg ?_).div_const 2)
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hi : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2 i - x i) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd).sub
      continuous_const).measurable
  have hj : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ p.2 j - x j) :=
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_snd).sub
      continuous_const).measurable
  have hadj_cont : Continuous (fun c : ℝ ↦ (c • S).adjugate i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hS_cont.matrix_adjugate)
  have hij : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ((nu / (2 * p.1)) • S).det⁻¹ * ((nu / (2 * p.1)) • S).adjugate i j) :=
    (hdet_meas.comp measurable_fst).inv.mul
      (hadj_cont.measurable.comp (hc_meas.comp measurable_fst))
  exact hi.mul (hij.mul hj)

private lemma multivariateStudentTPDF_eq_lintegral_gamma_gaussian {d : ℕ} {nu : ℝ}
    (hnu : 0 < nu) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (multivariateStudentTPDFReal nu x S y) =
      ∫⁻ t, gammaPDF (nu / 2) 1 t *
        TauCeti.Probability.multivariateGaussianPDF x ((nu / (2 * t)) • S) y ∂volume := by
  let Q : ℝ := (y - x).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - x).ofLp
  have hQ_nn : 0 ≤ Q := quadForm_nonneg_of_posDef hS (y - x)
  let r : ℝ := 1 + Q / nu
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hdet_pos : 0 < S.det := hS.det_pos
  have ha_pos : 0 < (nu + d) / 2 := by positivity
  have hnu2_pos : 0 < nu / 2 := by positivity
  have hae : (fun t : ℝ ↦ gammaPDF (nu / 2) 1 t *
        TauCeti.Probability.multivariateGaussianPDF x ((nu / (2 * t)) • S) y) =ᵐ[volume]
      fun t : ℝ ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu x S y) *
        gammaPDF ((nu + d) / 2) r t := by
    refine ae_ne_zero_real.mono fun t ht0 ↦ ?_
    dsimp only
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · have h1 : gammaPDF (nu / 2) 1 t = 0 := gammaPDF_of_neg ht_neg
      have h2 : gammaPDF ((nu + d) / 2) r t = 0 := gammaPDF_of_neg ht_neg
      rw [h1, h2, zero_mul, mul_zero]
    · have hc_pos : 0 < nu / (2 * t) := by positivity
      rw [gammaPDF_of_nonneg ht_pos.le, gammaPDF_of_nonneg ht_pos.le,
        TauCeti.Probability.multivariateGaussianPDF_def,
        ← ENNReal.ofReal_mul (by
          have : 0 < Real.Gamma (nu / 2) := Real.Gamma_pos_of_pos hnu2_pos
          positivity),
        ← ENNReal.ofReal_mul (multivariateStudentTPDFReal_nonneg hS x y)]
      congr 1
      rw [multivariateStudentTPDFReal_of_pos hnu,
        TauCeti.Probability.multivariateGaussianPDFReal_def]
      have hdet_smul : ((nu / (2 * t)) • S).det = (nu / (2 * t)) ^ d * S.det := by
        rw [Matrix.det_smul, Fintype.card_fin]
      have hinv_smul : ((nu / (2 * t)) • S)⁻¹ = (2 * t / nu) • S⁻¹ := by
        rw [inv_smul_posDef hc_pos.ne' hS]
        congr 1
        field_simp [hnu.ne', ht_pos.ne']
      have hquad_eq : ⟪y - x, ((nu / (2 * t)) • S)⁻¹.toEuclideanLin (y - x)⟫ =
          (2 * t / nu) * Q := by
        rw [← dotProduct_mulVec_eq_inner, hinv_smul, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]
      dsimp only
      rw [hdet_smul, hquad_eq, Fintype.card_fin]
      have hdet_rpow : ((nu / (2 * t)) ^ d * S.det) ^ (-(1 : ℝ) / 2) =
          (nu / (2 * t)) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) hdet_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hc_pos.le]
        congr 2
        ring
      have hpi_rpow : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (nu / (2 * t)) ^ (-(d : ℝ) / 2) =
          (nu * Real.pi) ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) hc_pos.le,
          show 2 * Real.pi * (nu / (2 * t)) = (nu * Real.pi) * t⁻¹ by
            field_simp [ht_pos.ne'],
          Real.mul_rpow (by positivity) (inv_nonneg.mpr ht_pos.le),
          Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
        congr 1
        ring_nf
      have ht_pow : t ^ (nu / 2 - 1) * t ^ ((d : ℝ) / 2) = t ^ ((nu + d) / 2 - 1) := by
        rw [← Real.rpow_add ht_pos]
        congr 1
        ring
      have hexp_mul : Real.exp (-(1 * t)) * Real.exp (-(2 * t / nu * Q) / 2) =
          Real.exp (-(r * t)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [r]
        field_simp [hnu.ne']
        ring
      have hSdet_neg : S.det ^ (-(1 : ℝ) / 2) = (S.det ^ ((1 : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hdet_pos.le]
        congr 1
        ring
      have hnu_pi_neg : (nu * Real.pi) ^ (-(d : ℝ) / 2) =
          ((nu * Real.pi) ^ ((d : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg (by positivity)]
        congr 1
        ring
      have hr_pow : r ^ (-((nu + d) / 2)) * r ^ ((nu + d) / 2) = 1 := by
        rw [← Real.rpow_add hr_pos, neg_add_cancel, Real.rpow_zero]
      have hg_ne : Real.Gamma ((nu + d) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha_pos).ne'
      have hSdet_ne : S.det ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdet_pos _).ne'
      have hnu_pi_ne : (nu * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      rw [hdet_rpow]
      calc (1 : ℝ) ^ (nu / 2) / Real.Gamma (nu / 2) * t ^ (nu / 2 - 1) * Real.exp (-(1 * t)) *
            ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
              ((nu / (2 * t)) ^ (-(d : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
              Real.exp (-(2 * t / nu * Q) / 2))
          = (Real.Gamma (nu / 2))⁻¹ *
              ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (nu / (2 * t)) ^ (-(d : ℝ) / 2)) *
              S.det ^ (-(1 : ℝ) / 2) * t ^ (nu / 2 - 1) *
              (Real.exp (-(1 * t)) * Real.exp (-(2 * t / nu * Q) / 2)) := by
            rw [Real.one_rpow, one_div]; ring
        _ = (Real.Gamma (nu / 2))⁻¹ *
              ((nu * Real.pi) ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) *
              S.det ^ (-(1 : ℝ) / 2) * t ^ (nu / 2 - 1) * Real.exp (-(r * t)) := by
            rw [hpi_rpow, hexp_mul]
        _ = (Real.Gamma (nu / 2))⁻¹ * ((nu * Real.pi) ^ ((d : ℝ) / 2))⁻¹ *
              (S.det ^ ((1 : ℝ) / 2))⁻¹ * (t ^ (nu / 2 - 1) * t ^ ((d : ℝ) / 2)) *
              Real.exp (-(r * t)) := by
            rw [hnu_pi_neg, hSdet_neg]; ring
        _ = (Real.Gamma (nu / 2))⁻¹ * ((nu * Real.pi) ^ ((d : ℝ) / 2))⁻¹ *
              (S.det ^ ((1 : ℝ) / 2))⁻¹ * t ^ ((nu + d) / 2 - 1) * Real.exp (-(r * t)) := by
            rw [ht_pow]
        _ = Real.Gamma ((nu + d) / 2) /
              (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) *
              r ^ (-((nu + d) / 2)) *
              (r ^ ((nu + d) / 2) / Real.Gamma ((nu + d) / 2) *
                t ^ ((nu + d) / 2 - 1) * Real.exp (-(r * t))) := by
            field_simp [hg_ne, hSdet_ne, hnu_pi_ne]
            exact hr_pow.symm
  rw [lintegral_congr_ae hae,
    lintegral_const_mul _ (measurable_gammaPDF _ _),
    lintegral_gammaPDF_eq_one ha_pos hr_pos, mul_one]

/-- For every dimension `d : ℕ`, `nu > 0`, and positive-definite scale matrix `S`, the
multivariate Student-`t` proposal density `multivariateStudentTPDFReal nu x S` integrates to `1`
against Lebesgue measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem lintegral_multivariateStudentTPDFReal_eq_one {d : ℕ} {nu : ℝ} (hnu : 0 < nu)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (multivariateStudentTPDFReal nu x S y) ∂volume = 1 := by
  have hmeas : Measurable (Function.uncurry fun t (y : EuclideanSpace ℝ (Fin d)) ↦
      gammaPDF (nu / 2) 1 t *
        TauCeti.Probability.multivariateGaussianPDF x ((nu / (2 * t)) • S) y) :=
    measurable_gamma_gaussian_pair nu x S
  have heq : (fun y ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu x S y)) =
      fun y ↦ ∫⁻ t, gammaPDF (nu / 2) 1 t *
        TauCeti.Probability.multivariateGaussianPDF x ((nu / (2 * t)) • S) y ∂volume :=
    funext fun y ↦ multivariateStudentTPDF_eq_lintegral_gamma_gaussian hnu hS x y
  rw [heq, (lintegral_lintegral_swap hmeas.aemeasurable).symm]
  have hae : (fun t : ℝ ↦ ∫⁻ y : EuclideanSpace ℝ (Fin d),
        gammaPDF (nu / 2) 1 t *
          TauCeti.Probability.multivariateGaussianPDF x ((nu / (2 * t)) • S) y ∂volume) =ᵐ[volume]
      fun t : ℝ ↦ gammaPDF (nu / 2) 1 t := by
    refine ae_ne_zero_real.mono fun t ht0 ↦ ?_
    dsimp only
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · simp [gammaPDF_of_neg ht_neg]
    · rw [lintegral_const_mul _
        (TauCeti.Probability.measurable_multivariateGaussianPDF x _)]
      have hSt : ((nu / (2 * t)) • S).PosDef := hS.smul (by positivity)
      have hprob : ∫⁻ y, TauCeti.Probability.multivariateGaussianPDF x ((nu / (2 * t)) • S) y
          ∂volume = 1 := by
        have hwd := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Set.univ)
          (TauCeti.Probability.multivariateGaussian_eq_withDensity hSt x)
        rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hwd
        exact hwd.symm
      rw [hprob, mul_one]
  rw [lintegral_congr_ae hae, lintegral_gammaPDF_eq_one (by positivity) one_pos]

/-! ### 2. Markov, Reversibility, and Invariance Properties of `vbamStudentTKernel` -/

/-- Because `multivariateStudentTPDFReal` is symmetric in `x` and `y`, `vbamStudentTKernel` reduces
to an accept–reject kernel with `targetRatioAcceptProb`. -/
theorem vbamStudentTKernel_eq_acceptRejectKernel {d : ℕ}
    {piHat : EuclideanSpace ℝ (Fin d) → ℝ} (hpi : Measurable piHat)
    (nu lambda : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    vbamStudentTKernel piHat nu lambda Sigma =
      acceptRejectKernel
        (proposalDensityKernel volume
          (fun x y ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu x (lambda • Sigma) y)))
        (targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (piHat x))) :=
  mhKernel_eq_acceptRejectKernel_of_symm volume hpi.ennreal_ofReal
    (measurable_uncurry_multivariateStudentTPDFReal nu (lambda • Sigma)).ennreal_ofReal
    (fun x y ↦ congrArg ENNReal.ofReal (multivariateStudentTPDFReal_symm nu x (lambda • Sigma) y))
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- `vbamStudentTKernel` is reversible with respect to the normalized target density measure. -/
theorem isReversible_vbamStudentTKernel {d : ℕ} {piHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpi : Measurable piHat) (nu lambda : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    (vbamStudentTKernel piHat nu lambda Sigma).IsReversible
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))) :=
  isReversible_mhKernel_normalizedDensityMeasure volume hpi.ennreal_ofReal
    (measurable_uncurry_multivariateStudentTPDFReal nu (lambda • Sigma)).ennreal_ofReal
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- For `nu > 0` and `(lambda • Sigma).PosDef`, `vbamStudentTKernel` is a Markov kernel. -/
theorem isMarkovKernel_vbamStudentTKernel {d : ℕ} {piHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpi : Measurable piHat) {nu lambda : ℝ} (hnu : 0 < nu)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hS : (lambda • Sigma).PosDef) :
    IsMarkovKernel (vbamStudentTKernel piHat nu lambda Sigma) :=
  isMarkovKernel_mhKernel volume hpi.ennreal_ofReal
    (measurable_uncurry_multivariateStudentTPDFReal nu (lambda • Sigma)).ennreal_ofReal
    (lintegral_multivariateStudentTPDFReal_eq_one hnu hS)

/-- For `nu > 0` and `(lambda • Sigma).PosDef`, the normalized target density measure is invariant
under `vbamStudentTKernel`. -/
theorem invariant_vbamStudentTKernel {d : ℕ} {piHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpi : Measurable piHat) {nu lambda : ℝ} (hnu : 0 < nu)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hS : (lambda • Sigma).PosDef) :
    (vbamStudentTKernel piHat nu lambda Sigma).Invariant
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))) :=
  have := isMarkovKernel_vbamStudentTKernel hpi hnu hS
  (isReversible_vbamStudentTKernel hpi nu lambda Sigma).invariant

/-- Starting inside `{z | 0 < piHat z}`, one step of `vbamStudentTKernel` places zero mass on
its complement. -/
theorem vbamStudentTKernel_apply_support_compl {d : ℕ} {piHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpi : Measurable piHat) (nu lambda : ℝ) (Sigma : Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ {z | 0 < piHat z}) :
    vbamStudentTKernel piHat nu lambda Sigma x {z | 0 < piHat z}ᶜ = 0 := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (piHat z)
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z w ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu z (lambda • Sigma) w)
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | 0 < piHat z}
  have hp : Measurable p := hpi.ennreal_ofReal
  have hq : Measurable (Function.uncurry q) :=
    (measurable_uncurry_multivariateStudentTPDFReal nu (lambda • Sigma)).ennreal_ofReal
  have hSc : MeasurableSet Sᶜ := (measurableSet_lt measurable_const hpi).compl
  have hx' : x ∉ Sᶜ := fun h ↦ h hx
  rw [vbamStudentTKernel_def, mhKernel_apply volume hp hq (fun _ _ ↦ ENNReal.ofReal_ne_top) x,
    add_apply, smul_apply, Measure.dirac_apply' _ hSc, Set.indicator_of_notMem hx',
    smul_eq_mul, mul_zero, add_zero, withDensity_apply _ hSc,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hq.of_uncurry_left
      (measurable_uncurry_mhAcceptProb hp hq).of_uncurry_left hSc]
  refine (setLIntegral_eq_zero_iff hSc
    (hq.of_uncurry_left.mul (measurable_uncurry_mhAcceptProb hp hq).of_uncurry_left)).mpr
    (ae_of_all volume fun y hy ↦ ?_)
  dsimp only [Pi.mul_apply]
  by_cases hq0 : q x y = 0
  · simp [hq0]
  · have hpy : p y = 0 := by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy
      exact ENNReal.ofReal_of_nonpos hy
    have hpq0 : p x * q x y ≠ 0 := mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hx) hq0
    rw [mhAcceptProb_of_mul_ne_zero hpq0, hpy, zero_mul, ENNReal.zero_div, min_zero, mul_zero]

/-! ### 3. Total-Variation Lipschitz Stability and Uniform Doeblin Minorization -/

private lemma posDef_of_sub_smul_one_posSemidef' {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hS : (S - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) : S.PosDef := by
  have hI : (μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hμ
  have hS_herm : S.IsHermitian := by
    rw [show S = (S - μ • (1 : Matrix (Fin d) (Fin d) ℝ)) + μ • (1 : Matrix (Fin d) (Fin d) ℝ)
      by abel]
    exact hS.isHermitian.add hI.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
  have h1 := hS.dotProduct_mulVec_nonneg x
  have h2 := hI.dotProduct_mulVec_pos hx
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at h1
  simp only [star_trivial] at h2 ⊢; linarith

private lemma inner_toEuclideanLin_le_of_smul_one_sub' {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {μ : ℝ} (hS : (μ • (1 : Matrix (Fin d) (Fin d) ℝ) - S).PosSemidef)
    (w : EuclideanSpace ℝ (Fin d)) : ⟪w, S.toEuclideanLin w⟫ ≤ μ * ‖w‖ ^ 2 := by
  have hq := hS.dotProduct_mulVec_nonneg w.ofLp
  have hnorm : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq w, EuclideanSpace.inner_eq_star_dotProduct]; simp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm, dotProduct_mulVec_eq_inner] at hq
  linarith

private lemma inv_cfcSqrt_specs' {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    let Q := (CFC.sqrt S)⁻¹
    Qᵀ = Q ∧ Q * Q = S⁻¹ ∧ Q * S * Q = 1 := by
  let R := CFC.sqrt S; let Q := R⁻¹
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hRu : IsUnit R := hS.isStrictlyPositive.isUnit_cfcSqrt S
  have h1 : Q * R = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hRu)
  have h2 : R * Q = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hRu)
  have hQT : Qᵀ = Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.inv.eq
  have hQQ : Q * Q = S⁻¹ := by rw [← Matrix.mul_inv_rev, hRR]
  have hQSQ : Q * S * Q = 1 := by
    calc Q * S * Q = Q * (R * R) * Q := by rw [hRR]
      _ = (Q * R) * (R * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.mul_one]
  exact ⟨hQT, hQQ, hQSQ⟩

private lemma inv_sub_posSemidef_of_sub_smul_one' {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hS : (S - μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    (μ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - S⁻¹).PosSemidef := by
  obtain ⟨hQT, hQQ, hQSQ⟩ := inv_cfcSqrt_specs' (posDef_of_sub_smul_one_posSemidef' hμ hS)
  let Q := (CFC.sqrt S)⁻¹
  have hQh : Qᴴ = Q := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hQT]
  have hcong : Qᴴ * (μ⁻¹ • (S - μ • (1 : Matrix (Fin d) (Fin d) ℝ))) * Q =
      μ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) - S⁻¹ := by
    rw [hQh, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, hQSQ,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ, smul_sub, smul_smul,
      inv_mul_cancel₀ hμ.ne', one_smul]
  rw [← hcong]; exact (hS.smul (inv_nonneg.mpr hμ.le)).conjTranspose_mul_mul_same Q

private lemma det_le_rpow_of_posSemidef_sub {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} {μ₂ : ℝ}
    (hSdef : S.PosDef)
    (hS_hi : (μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - S).PosSemidef) :
    S.det ≤ μ₂ ^ d := by
  rw [hSdef.isHermitian.det_eq_prod_eigenvalues]
  have heig_le : ∀ i : Fin d, hSdef.isHermitian.eigenvalues i ≤ μ₂ := fun i ↦ by
    let v : EuclideanSpace ℝ (Fin d) := hSdef.isHermitian.eigenvectorBasis i
    have hvS : ⟪v, S.toEuclideanLin v⟫ = hSdef.isHermitian.eigenvalues i := by
      rw [hSdef.isHermitian.eigenvalues_eq i, RCLike.re_to_real]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, star_trivial]
      dsimp only [v]
      rw [dotProduct_comm]
    linarith [inner_toEuclideanLin_le_of_smul_one_sub' hS_hi v, hvS,
      show μ₂ * ‖v‖ ^ 2 = μ₂ by
        rw [hSdef.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow, mul_one]]
  calc ∏ i : Fin d, hSdef.isHermitian.eigenvalues i
      ≤ ∏ _i : Fin d, μ₂ :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hSdef.eigenvalues_pos i).le) fun i _ ↦ heig_le i
    _ = μ₂ ^ d := by simp

/-- **Uniform small-set Doeblin minorization for multivariate Student-`t` VBAM kernels**
(Remark 10, uniform minorization companion to Vihola 2011): for `0 < nu`, bounded compactly
supported `piHat` (`0 ≤ piHat ≤ M_pi`, `0 < ∫ piHat`, `piHat x = 0` for `‖x‖ > R`), and
`μ₁ • 1 ≤ S ≤ μ₂ • 1` (`0 < μ₁ ≤ μ₂`), the Student-`t` MH kernel satisfies small-set Doeblin
minorization on `{x | 0 < piHat x}` with an explicit strictly positive constant `ε > 0`
independent of `S`. -/
theorem isSmallSetDoeblinMinorized_multivariateStudentTMHKernel {d : ℕ}
    {piHat : EuclideanSpace ℝ (Fin d) → ℝ} (hpi : Measurable piHat)
    {nu M_pi R μ₁ μ₂ : ℝ} (hnu : 0 < nu) (hM_pos : 0 < M_pi) (hμ₁ : 0 < μ₁)
    (hμ₁₂ : μ₁ ≤ μ₂) (hpi_nonneg : ∀ x, 0 ≤ piHat x) (hpi_le : ∀ x, piHat x ≤ M_pi)
    (hpi_int_pos : 0 < ∫ x, piHat x ∂volume)
    (hR_supp : ∀ x, R < ‖x‖ → piHat x = 0)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS_lo : (S - μ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hS_hi : (μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - S).PosSemidef) :
    let Z := ∫ x, piHat x ∂volume
    let c₀ := Real.Gamma ((nu + d) / 2) /
      (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * μ₂ ^ ((d : ℝ) / 2)) *
      (1 + (4 * max R 0 ^ 2 / μ₁) / nu) ^ (-((nu + d) / 2))
    let ε := (Z / M_pi) * c₀
    0 < ε ∧ IsSmallSetDoeblinMinorized
      (mhKernel volume (fun x ↦ ENNReal.ofReal (piHat x))
        (fun x y ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu x S y)))
      {x | 0 < piHat x} ε
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))) := by
  have hSdef := posDef_of_sub_smul_one_posSemidef' hμ₁ hS_lo
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ hμ₁₂
  have hpi_int : Integrable piHat volume := by
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (max R 0)
    have hfin : IsFiniteMeasure (volume.restrict B) :=
      ⟨by simpa [Measure.restrict_apply_univ] using
        (measure_closedBall_lt_top : volume B < ⊤)⟩
    have h_on : IntegrableOn piHat B volume :=
      Integrable.of_bound (μ := volume.restrict B) hpi.aestronglyMeasurable M_pi
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hpi_nonneg x)]
          exact hpi_le x)
    have hind : Integrable (B.indicator piHat) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr h_on
    have heq : B.indicator piHat = piHat := by
      ext x
      by_cases hx : x ∈ B
      · exact Set.indicator_of_mem hx piHat
      · rw [Set.indicator_of_notMem hx]
        have hlt : R < ‖x‖ := by
          have hx' : max R 0 < dist x 0 := not_le.mp (by simpa [B, Metric.mem_closedBall] using hx)
          rw [dist_zero_right] at hx'
          exact lt_of_le_of_lt (le_max_left R 0) hx'
        exact (hR_supp x hlt).symm
    rwa [heq] at hind
  have hZ_eq : ∫⁻ x, ENNReal.ofReal (piHat x) ∂volume = ENNReal.ofReal (∫ x, piHat x ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hpi_int (ae_of_all volume hpi_nonneg)).symm
  have hprob : IsProbabilityMeasure
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))) :=
    isProbabilityMeasure_normalizedDensityMeasure
      (by rw [hZ_eq, ENNReal.ofReal_pos]; exact hpi_int_pos)
      (by rw [hZ_eq]; exact ENNReal.ofReal_ne_top)
  let c₀ : ℝ := Real.Gamma ((nu + d) / 2) /
    (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * μ₂ ^ ((d : ℝ) / 2)) *
    (1 + (4 * max R 0 ^ 2 / μ₁) / nu) ^ (-((nu + d) / 2))
  have hg1 : 0 < Real.Gamma ((nu + d) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (nu / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hε_pos : 0 < ((∫ x, piHat x ∂volume) / M_pi) * c₀ := by positivity
  dsimp only
  refine ⟨hε_pos, ?_⟩
  rw [isSmallSetDoeblinMinorized_iff]
  refine ⟨hε_pos.le, hprob, fun x hx B hB ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ max R 0 := by
    by_contra hlt; rw [not_le] at hlt
    have h0 := hR_supp x (lt_of_le_of_lt (le_max_left R 0) hlt)
    rw [Set.mem_ofPred_eq, h0] at hx; exact lt_irrefl 0 hx
  have hinv_psd := inv_sub_posSemidef_of_sub_smul_one' hμ₁ hS_lo
  have hdet_le : S.det ≤ μ₂ ^ d := det_le_rpow_of_posSemidef_sub hSdef hS_hi
  have hdet_rpow : S.det ^ ((1 : ℝ) / 2) ≤ μ₂ ^ ((d : ℝ) / 2) := by
    rw [show μ₂ ^ ((d : ℝ) / 2) = (μ₂ ^ d) ^ ((1 : ℝ) / 2) by
      rw [← Real.rpow_natCast μ₂ d, ← Real.rpow_mul hμ₂.le]; congr 1; ring]
    exact Real.rpow_le_rpow hSdef.det_pos.le hdet_le (by norm_num)
  let p : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (piHat z)
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z w ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu z S w)
  have hp : Measurable p := hpi.ennreal_ofReal
  have hq : Measurable (Function.uncurry q) :=
    (measurable_uncurry_multivariateStudentTPDFReal nu S).ennreal_ofReal
  have hε_eq : ENNReal.ofReal (((∫ z, piHat z ∂volume) / M_pi) * c₀) *
        normalizedDensityMeasure volume p B =
      ∫⁻ y in B, ENNReal.ofReal (c₀ * (piHat y / M_pi)) ∂volume := by
    rw [normalizedDensityMeasure_apply volume p hB, hZ_eq,
      ← ENNReal.ofReal_inv_of_pos hpi_int_pos, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show (((∫ z, piHat z ∂volume) / M_pi) * c₀) * (∫ z, piHat z ∂volume)⁻¹ = c₀ / M_pi by
        field_simp [hpi_int_pos.ne', hM_pos.ne'],
      ← lintegral_const_mul _ hp]
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  rw [hε_eq, mhKernel_apply volume hp hq (fun _ _ ↦ ENNReal.ofReal_ne_top) x, add_apply]
  refine le_trans ?_ le_self_add
  rw [withDensity_apply _ hB, setLIntegral_withDensity_eq_setLIntegral_mul volume
    hq.of_uncurry_left (measurable_uncurry_mhAcceptProb hp hq).of_uncurry_left hB]
  refine setLIntegral_mono' hB fun y _ ↦ ?_
  by_cases hy0 : piHat y ≤ 0
  · simp [le_antisymm hy0 (hpi_nonneg y)]
  · rw [not_le] at hy0
    have hy_norm : ‖y‖ ≤ max R 0 := by
      by_contra hlt; rw [not_le] at hlt
      linarith [hR_supp y (lt_of_le_of_lt (le_max_left R 0) hlt)]
    have hsq : ‖y - x‖ ^ 2 ≤ (2 * max R 0) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (y - x), le_max_right R 0])
        (by linarith [norm_sub_le y x])
    have hquad_le : (y - x).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - x).ofLp ≤ 4 * max R 0 ^ 2 / μ₁ := by
      rw [dotProduct_mulVec_eq_inner]
      have h1 := inner_toEuclideanLin_le_of_smul_one_sub' hinv_psd (y - x)
      have h2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hμ₁.le)
      linarith [show μ₁⁻¹ * (2 * max R 0) ^ 2 = 4 * max R 0 ^ 2 / μ₁ by ring]
    have hquad_nn : 0 ≤ (y - x).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - x).ofLp :=
      quadForm_nonneg_of_posDef hSdef (y - x)
    have hbase_le : 1 + ((y - x).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - x).ofLp) / nu ≤
        1 + (4 * max R 0 ^ 2 / μ₁) / nu :=
      by linarith [div_le_div_of_nonneg_right hquad_le hnu.le]
    have hpow_ge : (1 + (4 * max R 0 ^ 2 / μ₁) / nu) ^ (-((nu + d) / 2)) ≤
        (1 + ((y - x).ofLp ⬝ᵥ S⁻¹ *ᵥ (y - x).ofLp) / nu) ^ (-((nu + d) / 2)) := by
      have hnn : 0 ≤ (nu + (d : ℝ)) / 2 := by positivity
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hbase_le (by linarith)
    have hpref_ge : Real.Gamma ((nu + d) / 2) /
          (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * μ₂ ^ ((d : ℝ) / 2)) ≤
        Real.Gamma ((nu + d) / 2) /
          (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) := by
      refine div_le_div_of_nonneg_left hg1.le (by have := hSdef.det_pos; positivity) ?_
      exact mul_le_mul_of_nonneg_left hdet_rpow (by positivity)
    have hq_ge : c₀ ≤ multivariateStudentTPDFReal nu x S y := by
      rw [multivariateStudentTPDFReal_of_pos hnu]
      have hdet := hSdef.det_pos
      exact mul_le_mul hpref_ge hpow_ge (by positivity) (by positivity)
    have hacc_ge : ENNReal.ofReal (piHat y / M_pi) ≤ mhAcceptProb p q x y := by
      have hpx0 : p x ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hx
      rw [mhAcceptProb_eq_targetRatioAcceptProb_of_symm
        (by simp only [q, multivariateStudentTPDFReal_symm])
        (ENNReal.ofReal_pos.mpr (multivariateStudentTPDFReal_pos hnu hSdef x y))
        ENNReal.ofReal_ne_top, targetRatioAcceptProb_of_ne_zero hpx0]
      refine le_min (ENNReal.ofReal_le_one.mpr ((div_le_one hM_pos).mpr (hpi_le y))) ?_
      rw [← ENNReal.ofReal_div_of_pos hx, ENNReal.ofReal_le_ofReal_iff (div_nonneg hy0.le hx.le)]
      exact div_le_div_of_nonneg_left hy0.le hx (hpi_le x)
    calc ENNReal.ofReal (c₀ * (piHat y / M_pi))
        = ENNReal.ofReal c₀ * ENNReal.ofReal (piHat y / M_pi) := ENNReal.ofReal_mul hc₀_pos.le
      _ ≤ q x y * mhAcceptProb p q x y := mul_le_mul' (ENNReal.ofReal_le_ofReal hq_ge) hacc_ge

private lemma proposalDensityKernel_multivariateGaussian_eq_measure {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    volume.withDensity (TauCeti.Probability.multivariateGaussianPDF x S) =
      (multivariateGaussian 0 S).map (fun z ↦ x + z) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0]
  have hwd := (Homeomorph.addLeft x).toMeasurableEquiv.map_withDensity volume
    (TauCeti.Probability.multivariateGaussianPDF 0 S)
  rw [show Measure.map ⇑(Homeomorph.addLeft x).toMeasurableEquiv volume = volume from
    (measurePreserving_add_left volume x).map_eq] at hwd
  change volume.withDensity (TauCeti.Probability.multivariateGaussianPDF x S) =
    Measure.map ⇑(Homeomorph.addLeft x).toMeasurableEquiv
      (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S))
  rw [hwd]
  refine withDensity_congr_ae (ae_of_all volume fun y ↦ ?_)
  have hsymm : (Homeomorph.addLeft x).toMeasurableEquiv.symm y = y - x := by
    simp [Homeomorph.addLeft_symm, neg_add_eq_sub]
  simp only [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def, hsymm, sub_zero]

private lemma tvDist_map_add_left_le {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x : EuclideanSpace ℝ (Fin d)) :
    etvDist (μ.map (fun z ↦ x + z)) (ν.map (fun z ↦ x + z)) ≤ etvDist μ ν := by
  have heq : (μ.map (fun z ↦ x + z)) Set.univ = (ν.map (fun z ↦ x + z)) Set.univ := by
    rw [Measure.map_apply (measurable_const_add x) MeasurableSet.univ,
      Measure.map_apply (measurable_const_add x) MeasurableSet.univ]
    simp
  let c : ℝ≥0∞ := etvDist μ ν / 2
  have hc2 : etvDist μ ν = 2 * c := by
    dsimp only [c]
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  rw [hc2, etvDist_le_two_mul_iff heq]
  intro A hA
  have hpre : MeasurableSet ((fun z ↦ x + z) ⁻¹' A) := (measurable_const_add x) hA
  rw [Measure.map_apply (measurable_const_add x) hA,
    Measure.map_apply (measurable_const_add x) hA]
  exact ((etvDist_le_two_mul_iff (by simp)).mp hc2.le) ((fun z ↦ x + z) ⁻¹' A) hpre

/-- **Total-variation Frobenius Lipschitz bound for multivariate Student-`t` proposals**
(Remark 10 companion to Vihola 2011 Proposition 26(i)): via the Gamma–Gaussian scale-mixture
representation, for `0 < nu` and `μ₁ • 1 ≤ S₁, S₂ ≤ μ₂ • 1` (`0 < μ₁ ≤ μ₂`), the multivariate
Student-`t` MH kernels satisfy the exact same Frobenius TV bound as the Gaussian RWMH kernels:
`tvDist (mh_t(S₁, x)) (mh_t(S₂, x)) ≤ (√(μ₂ / 2) / (μ₁ * √μ₁)) * ‖S₁ - S₂‖_F`. -/
theorem tvDist_multivariateStudentTMHKernel_le_frobenius {d : ℕ}
    {piHat : EuclideanSpace ℝ (Fin d) → ℝ} (hpi : Measurable piHat)
    {nu μ₁ μ₂ : ℝ} (hnu : 0 < nu) (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁_lo : (S₁ - μ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (h₁_hi : (μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - S₁).PosSemidef)
    (h₂_lo : (S₂ - μ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (h₂_hi : (μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - S₂).PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    tvDist
        (mhKernel volume (fun z ↦ ENNReal.ofReal (piHat z))
          (fun z w ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu z S₁ w)) x)
        (mhKernel volume (fun z ↦ ENNReal.ofReal (piHat z))
          (fun z w ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu z S₂ w)) x) ≤
      (Real.sqrt (μ₂ / 2) / (μ₁ * Real.sqrt μ₁)) *
        Real.sqrt (∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2) := by
  have hS₁def := posDef_of_sub_smul_one_posSemidef' hμ₁ h₁_lo
  have hS₂def := posDef_of_sub_smul_one_posSemidef' hμ₁ h₂_lo
  let q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z w ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu z S₁ w)
  let q₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z w ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu z S₂ w)
  have hq₁ : Measurable (Function.uncurry q₁) :=
    (measurable_uncurry_multivariateStudentTPDFReal nu S₁).ennreal_ofReal
  have hq₂ : Measurable (Function.uncurry q₂) :=
    (measurable_uncurry_multivariateStudentTPDFReal nu S₂).ennreal_ofReal
  have hmh := tvDist_mhKernel_le_proposal_of_symm volume hpi.ennreal_ofReal hq₁ hq₂
    (fun a b ↦ congrArg ENNReal.ofReal (multivariateStudentTPDFReal_symm nu a S₁ b))
    (fun a b ↦ congrArg ENNReal.ofReal (multivariateStudentTPDFReal_symm nu a S₂ b))
    (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun _ _ ↦ ENNReal.ofReal_ne_top)
    (lintegral_multivariateStudentTPDFReal_eq_one hnu hS₁def)
    (lintegral_multivariateStudentTPDFReal_eq_one hnu hS₂def) x
  refine hmh.trans ?_
  let K : ℝ := (Real.sqrt (μ₂ / 2) / (μ₁ * Real.sqrt μ₁)) *
    Real.sqrt (∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  let c₀ : ℝ≥0∞ := ENNReal.ofReal (K / 2)
  have hP₁ : IsProbabilityMeasure (proposalDensityKernel volume q₁ x) :=
    ⟨by rw [proposalDensityKernel_apply volume hq₁ x, withDensity_apply _ MeasurableSet.univ,
          setLIntegral_univ]
        exact lintegral_multivariateStudentTPDFReal_eq_one hnu hS₁def x⟩
  have hP₂ : IsProbabilityMeasure (proposalDensityKernel volume q₂ x) :=
    ⟨by rw [proposalDensityKernel_apply volume hq₂ x, withDensity_apply _ MeasurableSet.univ,
          setLIntegral_univ]
        exact lintegral_multivariateStudentTPDFReal_eq_one hnu hS₂def x⟩
  have hetv : etvDist (proposalDensityKernel volume q₁ x) (proposalDensityKernel volume q₂ x) ≤
      2 * c₀ := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro A hA
    rw [proposalDensityKernel_apply volume hq₁ x, proposalDensityKernel_apply volume hq₂ x,
      withDensity_apply _ hA, withDensity_apply _ hA]
    have hmix1 : ∫⁻ y in A, q₁ x y ∂volume =
        ∫⁻ t, gammaPDF (nu / 2) 1 t *
          (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF x
            ((nu / (2 * t)) • S₁)) A) ∂volume := by
      have heq1 : (fun y ↦ q₁ x y) = fun y ↦ ∫⁻ t, gammaPDF (nu / 2) 1 t *
          TauCeti.Probability.multivariateGaussianPDF x ((nu / (2 * t)) • S₁) y ∂volume :=
        funext fun y ↦ multivariateStudentTPDF_eq_lintegral_gamma_gaussian hnu hS₁def x y
      rw [heq1,
        (lintegral_lintegral_swap (measurable_gamma_gaussian_pair nu x S₁).aemeasurable).symm]
      refine lintegral_congr fun t ↦ ?_
      rw [lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF x _),
        withDensity_apply _ hA]
    have hmix2 : ∫⁻ y in A, q₂ x y ∂volume =
        ∫⁻ t, gammaPDF (nu / 2) 1 t *
          (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF x
            ((nu / (2 * t)) • S₂)) A) ∂volume := by
      have heq2 : (fun y ↦ q₂ x y) = fun y ↦ ∫⁻ t, gammaPDF (nu / 2) 1 t *
          TauCeti.Probability.multivariateGaussianPDF x ((nu / (2 * t)) • S₂) y ∂volume :=
        funext fun y ↦ multivariateStudentTPDF_eq_lintegral_gamma_gaussian hnu hS₂def x y
      rw [heq2,
        (lintegral_lintegral_swap (measurable_gamma_gaussian_pair nu x S₂).aemeasurable).symm]
      refine lintegral_congr fun t ↦ ?_
      rw [lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF x _),
        withDensity_apply _ hA]
    rw [hmix1, hmix2]
    have hc0_eq : c₀ = ∫⁻ t, gammaPDF (nu / 2) 1 t * c₀ ∂volume := by
      rw [lintegral_mul_const _ (measurable_gammaPDF _ _),
        lintegral_gammaPDF_eq_one (by positivity) one_pos, one_mul]
    have hrhs_eq : (∫⁻ t, gammaPDF (nu / 2) 1 t *
          (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF x
            ((nu / (2 * t)) • S₂)) A) ∂volume) + c₀ =
        ∫⁻ t, gammaPDF (nu / 2) 1 t *
          (volume.withDensity (TauCeti.Probability.multivariateGaussianPDF x
            ((nu / (2 * t)) • S₂)) A + c₀) ∂volume := by
      nth_rw 1 [hc0_eq]
      rw [← lintegral_add_right _ ((measurable_gammaPDF _ _).mul_const c₀)]
      refine lintegral_congr fun t ↦ (mul_add _ _ _).symm
    rw [hrhs_eq]
    refine lintegral_mono_ae ?_
    refine ae_ne_zero_real.mono fun t ht0 ↦ ?_
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · simp [gammaPDF_of_neg ht_neg]
    · refine mul_le_mul_of_nonneg_left ?_ bot_le
      let c : ℝ := nu / (2 * t)
      have hc_pos : 0 < c := by dsimp only [c]; positivity
      have hcS₁_lo : (c • S₁ - (c * μ₁) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
        rw [show c • S₁ - (c * μ₁) • (1 : Matrix (Fin d) (Fin d) ℝ) =
            c • (S₁ - μ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) by
          ext i j; simp [smul_eq_mul]; ring]
        exact h₁_lo.smul hc_pos.le
      have hcS₁_hi : ((c * μ₂) • (1 : Matrix (Fin d) (Fin d) ℝ) - c • S₁).PosSemidef := by
        rw [show (c * μ₂) • (1 : Matrix (Fin d) (Fin d) ℝ) - c • S₁ =
            c • (μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - S₁) by
          ext i j; simp [smul_eq_mul]; ring]
        exact h₁_hi.smul hc_pos.le
      have hcS₂_lo : (c • S₂ - (c * μ₁) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
        rw [show c • S₂ - (c * μ₁) • (1 : Matrix (Fin d) (Fin d) ℝ) =
            c • (S₂ - μ₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) by
          ext i j; simp [smul_eq_mul]; ring]
        exact h₂_lo.smul hc_pos.le
      have hcS₂_hi : ((c * μ₂) • (1 : Matrix (Fin d) (Fin d) ℝ) - c • S₂).PosSemidef := by
        rw [show (c * μ₂) • (1 : Matrix (Fin d) (Fin d) ℝ) - c • S₂ =
            c • (μ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - S₂) by
          ext i j; simp [smul_eq_mul]; ring]
        exact h₂_hi.smul hc_pos.le
      have htv0 := tvDist_multivariateGaussian_zero_le_frobenius (mul_pos hc_pos hμ₁)
        (mul_le_mul_of_nonneg_left hμ₁₂ hc_pos.le) hcS₁_lo hcS₁_hi hcS₂_lo hcS₂_hi
      have hK_scale :
          (Real.sqrt ((c * μ₂) / 2) / ((c * μ₁) * Real.sqrt (c * μ₁))) *
            Real.sqrt (∑ i, ∑ j, ((c • S₁) i j - (c • S₂) i j) ^ 2) = K := by
        have hsqrt_c : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
        have hnorm_smul : Real.sqrt (∑ i, ∑ j, ((c • S₁) i j - (c • S₂) i j) ^ 2) =
            c * Real.sqrt (∑ i, ∑ j, (S₁ i j - S₂ i j) ^ 2) := by
          have hsum : ∑ i : Fin d, ∑ j : Fin d, ((c • S₁) i j - (c • S₂) i j) ^ 2 =
              c ^ 2 * ∑ i : Fin d, ∑ j : Fin d, (S₁ i j - S₂ i j) ^ 2 := by
            simp_rw [Matrix.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, ← Finset.mul_sum]
          rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le]
        have hnum : Real.sqrt ((c * μ₂) / 2) = Real.sqrt c * Real.sqrt (μ₂ / 2) := by
          rw [show (c * μ₂) / 2 = c * (μ₂ / 2) by ring, Real.sqrt_mul hc_pos.le]
        have hden : Real.sqrt (c * μ₁) = Real.sqrt c * Real.sqrt μ₁ :=
          Real.sqrt_mul hc_pos.le μ₁
        rw [hnorm_smul, hnum, hden]
        dsimp only [K]
        field_simp [hc_pos.ne', hsqrt_c, hμ₁.ne', (Real.sqrt_pos.mpr hμ₁).ne']
      have htv0' : tvDist (multivariateGaussian 0 (c • S₁))
          (multivariateGaussian 0 (c • S₂)) ≤ K := htv0.trans_eq hK_scale
      have hcS₁_pd : (c • S₁).PosDef := hS₁def.smul hc_pos
      have hcS₂_pd : (c • S₂).PosDef := hS₂def.smul hc_pos
      rw [proposalDensityKernel_multivariateGaussian_eq_measure hcS₁_pd x,
        proposalDensityKernel_multivariateGaussian_eq_measure hcS₂_pd x]
      have hetv_map : etvDist ((multivariateGaussian 0 (c • S₁)).map (fun z ↦ x + z))
          ((multivariateGaussian 0 (c • S₂)).map (fun z ↦ x + z)) ≤ 2 * c₀ := by
        refine (tvDist_map_add_left_le (multivariateGaussian 0 (c • S₁))
          (multivariateGaussian 0 (c • S₂)) x).trans ?_
        have hne_top : etvDist (multivariateGaussian 0 (c • S₁))
            (multivariateGaussian 0 (c • S₂)) ≠ ⊤ := etvDist_ne_top _ _
        have hetv0 : etvDist (multivariateGaussian 0 (c • S₁))
            (multivariateGaussian 0 (c • S₂)) ≤ ENNReal.ofReal K := by
          rw [← ENNReal.ofReal_toReal hne_top]
          exact ENNReal.ofReal_le_ofReal htv0'
        refine hetv0.trans_eq ?_
        dsimp only [c₀]
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      have heq_map : ((multivariateGaussian 0 (c • S₁)).map (fun z ↦ x + z)) Set.univ =
          ((multivariateGaussian 0 (c • S₂)).map (fun z ↦ x + z)) Set.univ := by
        rw [Measure.map_apply (measurable_const_add x) MeasurableSet.univ,
          Measure.map_apply (measurable_const_add x) MeasurableSet.univ]
        simp
      exact (etvDist_le_two_mul_iff heq_map).mp hetv_map A hA
  have htv : tvDist (proposalDensityKernel volume q₁ x) (proposalDensityKernel volume q₂ x) ≤
      (2 * c₀).toReal := by
    rw [tvDist]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hetv
  refine htv.trans_eq ?_
  rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma isFeasibleCov_smul_of_mem_Icc' {d : ℕ} {deltaLambda mu₁ mu₂ lam : ℝ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁)
    (hmu₁₂ : mu₁ ≤ mu₂) (hlam : lam ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    (hfeas : IsFeasibleCov mu₁ mu₂ Sigma) :
    IsFeasibleCov (deltaLambda * mu₁) (deltaLambda⁻¹ * mu₂) (lam • Sigma) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le hdelta hlam.1
  have hmu₂ : 0 < mu₂ := lt_of_lt_of_le hmu₁ hmu₁₂
  constructor
  · have heq : lam • Sigma - (deltaLambda * mu₁) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        lam • (Sigma - mu₁ • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ((lam - deltaLambda) * mu₁) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact (hfeas.1.smul hlam_pos.le).add
      (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hlam.1) hmu₁.le))
  · have heq : (deltaLambda⁻¹ * mu₂) • (1 : Matrix (Fin d) (Fin d) ℝ) - lam • Sigma =
        lam • (mu₂ • (1 : Matrix (Fin d) (Fin d) ℝ) - Sigma) +
          ((deltaLambda⁻¹ - lam) * mu₂) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact (hfeas.2.smul hlam_pos.le).add
      (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hlam.2) hmu₂.le))

/-- Uniform small-set Doeblin minorization for `vbamStudentTKernel` over all feasible
`(λ, Σ) ∈ [deltaLambda, deltaLambda⁻¹] × [mu₁ I, mu₂ I]`. -/
theorem isSmallSetDoeblinMinorized_vbamStudentTKernel {d : ℕ}
    {piHat : EuclideanSpace ℝ (Fin d) → ℝ} (hpi : Measurable piHat)
    {nu M_pi R deltaLambda mu₁ mu₂ lam : ℝ} (hnu : 0 < nu) (hM_pos : 0 < M_pi)
    (hdelta : 0 < deltaLambda) (hdelta1 : deltaLambda ≤ 1) (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂)
    (hpi_nonneg : ∀ x, 0 ≤ piHat x) (hpi_le : ∀ x, piHat x ≤ M_pi)
    (hpi_int_pos : 0 < ∫ x, piHat x ∂volume)
    (hR_supp : ∀ x, R < ‖x‖ → piHat x = 0)
    (hlam : lam ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : IsFeasibleCov mu₁ mu₂ Sigma) :
    let Z := ∫ x, piHat x ∂volume
    let c₀ := Real.Gamma ((nu + d) / 2) /
      (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) *
        (deltaLambda⁻¹ * mu₂) ^ ((d : ℝ) / 2)) *
      (1 + (4 * max R 0 ^ 2 / (deltaLambda * mu₁)) / nu) ^ (-((nu + d) / 2))
    let ε := (Z / M_pi) * c₀
    0 < ε ∧ IsSmallSetDoeblinMinorized (vbamStudentTKernel piHat nu lam Sigma) {x | 0 < piHat x} ε
      (normalizedDensityMeasure volume (fun x ↦ ENNReal.ofReal (piHat x))) := by
  have hdelta_le_inv : deltaLambda ≤ deltaLambda⁻¹ :=
    hdelta1.trans ((one_le_inv₀ hdelta).mpr hdelta1)
  have hmu₁' : 0 < deltaLambda * mu₁ := mul_pos hdelta hmu₁
  have hmu₁₂' : deltaLambda * mu₁ ≤ deltaLambda⁻¹ * mu₂ :=
    mul_le_mul hdelta_le_inv hmu₁₂ hmu₁.le (inv_nonneg.mpr hdelta.le)
  have hfeas' := isFeasibleCov_smul_of_mem_Icc' hdelta hmu₁ hmu₁₂ hlam hSigma
  simpa only [vbamStudentTKernel_def] using
    isSmallSetDoeblinMinorized_multivariateStudentTMHKernel hpi hnu hM_pos hmu₁' hmu₁₂'
      hpi_nonneg hpi_le hpi_int_pos hR_supp hfeas'.1 hfeas'.2

/-- Total-variation Frobenius Lipschitz bound for `vbamStudentTKernel` in terms of `|λ₁ - λ₂|`
and `‖Σ₁ - Σ₂‖_F`. -/
theorem tvDist_vbamStudentTKernel_le_split {d : ℕ} {piHat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpi : Measurable piHat) {nu deltaLambda mu₁ mu₂ : ℝ} (hnu : 0 < nu)
    (hdelta : 0 < deltaLambda) (hdelta1 : deltaLambda ≤ 1) (hmu₁ : 0 < mu₁) (hmu₁₂ : mu₁ ≤ mu₂)
    {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    (hlam₂ : lam₂ ∈ Set.Icc deltaLambda deltaLambda⁻¹)
    {Sigma₁ Sigma₂ : Matrix (Fin d) (Fin d) ℝ}
    (hSigma₁ : IsFeasibleCov mu₁ mu₂ Sigma₁) (hSigma₂ : IsFeasibleCov mu₁ mu₂ Sigma₂)
    (theta : EuclideanSpace ℝ (Fin d)) :
    tvDist (vbamStudentTKernel piHat nu lam₁ Sigma₁ theta)
        (vbamStudentTKernel piHat nu lam₂ Sigma₂ theta) ≤
      (Real.sqrt (deltaLambda⁻¹ * mu₂ / 2) /
          ((deltaLambda * mu₁) * Real.sqrt (deltaLambda * mu₁))) *
        (|lam₁ - lam₂| * (Real.sqrt d * mu₂) + deltaLambda⁻¹ * frobNorm (Sigma₁ - Sigma₂)) := by
  have hdelta_le_inv : deltaLambda ≤ deltaLambda⁻¹ :=
    hdelta1.trans ((one_le_inv₀ hdelta).mpr hdelta1)
  have hmu₁' : 0 < deltaLambda * mu₁ := mul_pos hdelta hmu₁
  have hmu₁₂' : deltaLambda * mu₁ ≤ deltaLambda⁻¹ * mu₂ :=
    mul_le_mul hdelta_le_inv hmu₁₂ hmu₁.le (inv_nonneg.mpr hdelta.le)
  have h1 := isFeasibleCov_smul_of_mem_Icc' hdelta hmu₁ hmu₁₂ hlam₁ hSigma₁
  have h2 := isFeasibleCov_smul_of_mem_Icc' hdelta hmu₁ hmu₁₂ hlam₂ hSigma₂
  have htv := tvDist_multivariateStudentTMHKernel_le_frobenius hpi hnu hmu₁' hmu₁₂'
    h1.1 h1.2 h2.1 h2.2 theta
  have hfro_eq : Real.sqrt (∑ i, ∑ j, ((lam₁ • Sigma₁) i j - (lam₂ • Sigma₂) i j) ^ 2) =
      frobNorm (lam₁ • Sigma₁ - lam₂ • Sigma₂) := (frobNorm_sub_eq_sqrt _ _).symm
  rw [hfro_eq] at htv
  have hsplit : lam₁ • Sigma₁ - lam₂ • Sigma₂ =
      (lam₁ - lam₂) • Sigma₁ + lam₂ • (Sigma₁ - Sigma₂) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hSigma₁_frob : frobNorm Sigma₁ ≤ Real.sqrt d * mu₂ :=
    frobNorm_le_of_posSemidef_le (posDef_of_isFeasibleCov' hmu₁ hSigma₁).posSemidef
      (lt_of_lt_of_le hmu₁ hmu₁₂).le hSigma₁.2
  have hlam₂_abs : |lam₂| ≤ deltaLambda⁻¹ := by
    rw [abs_of_pos (lt_of_lt_of_le hdelta hlam₂.1)]; exact hlam₂.2
  have hfro_le : frobNorm (lam₁ • Sigma₁ - lam₂ • Sigma₂) ≤
      |lam₁ - lam₂| * (Real.sqrt d * mu₂) + deltaLambda⁻¹ * frobNorm (Sigma₁ - Sigma₂) := by
    rw [hsplit]
    calc frobNorm ((lam₁ - lam₂) • Sigma₁ + lam₂ • (Sigma₁ - Sigma₂))
        ≤ frobNorm ((lam₁ - lam₂) • Sigma₁) + frobNorm (lam₂ • (Sigma₁ - Sigma₂)) :=
          frobNorm_add_le _ _
      _ = |lam₁ - lam₂| * frobNorm Sigma₁ + |lam₂| * frobNorm (Sigma₁ - Sigma₂) := by
          rw [frobNorm_smul, frobNorm_smul]
      _ ≤ |lam₁ - lam₂| * (Real.sqrt d * mu₂) + deltaLambda⁻¹ * frobNorm (Sigma₁ - Sigma₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hSigma₁_frob (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hlam₂_abs (frobNorm_nonneg _))
  exact htv.trans (mul_le_mul_of_nonneg_left hfro_le (by positivity))

/-! ### 4. Jointly Measurable Parameterized Student-`t` VBAM Kernel -/

private lemma continuous_multivariateStudentTPDFReal_joint {d : ℕ} {nu deltaLambda mu₁ mu₂ : ℝ}
    (hnu : 0 < nu) (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁) :
    Continuous (fun q : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      multivariateStudentTPDFReal nu q.1.2 (q.1.1.1.1 • q.1.1.1.2) q.2) := by
  let S : FeasibleVBAMParam d deltaLambda mu₁ mu₂ → Matrix (Fin d) (Fin d) ℝ :=
    fun ϑ ↦ ϑ.1.1 • ϑ.1.2
  have hS_cont : Continuous S :=
    (continuous_fst.comp continuous_subtype_val).smul (continuous_snd.comp continuous_subtype_val)
  have hS_pd : ∀ ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂, (S ϑ).PosDef := fun ϑ ↦
    (posDef_of_isFeasibleCov' hmu₁ ϑ.2.2).smul (lt_of_lt_of_le hdelta ϑ.2.1.1)
  have hS_det_pos : ∀ ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂, 0 < (S ϑ).det :=
    fun ϑ ↦ (hS_pd ϑ).det_pos
  have hdet_cont : Continuous (fun ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ↦ (S ϑ).det) :=
    hS_cont.matrix_det
  have hinv_cont : Continuous (fun ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ↦ (S ϑ)⁻¹) := by
    have heq : (fun ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ↦ (S ϑ)⁻¹) =
        fun ϑ ↦ (S ϑ).det⁻¹ • (S ϑ).adjugate := by
      ext ϑ i j; rw [Matrix.inv_def]; simp
    rw [heq]
    exact (hdet_cont.inv₀ fun ϑ ↦ (hS_det_pos ϑ).ne').smul hS_cont.matrix_adjugate
  let Q := (FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin d)
  have hfun : (fun q : Q ↦
        multivariateStudentTPDFReal nu q.1.2 (q.1.1.1.1 • q.1.1.1.2) q.2) =
      fun q ↦ Real.Gamma ((nu + d) / 2) /
          (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * (S q.1.1).det ^ ((1 : ℝ) / 2)) *
        (1 + (∑ i : Fin d, ∑ j : Fin d,
          (q.2 i - q.1.2 i) * ((S q.1.1)⁻¹ i j * (q.2 j - q.1.2 j))) / nu) ^
          (-((nu + d) / 2)) := by
    ext ⟨⟨ϑ, x⟩, y⟩
    rw [multivariateStudentTPDFReal_of_pos hnu]
    dsimp only [S]
    have hquad : (y - x).ofLp ⬝ᵥ (ϑ.1.1 • ϑ.1.2)⁻¹ *ᵥ (y - x).ofLp =
        ∑ i : Fin d, ∑ j : Fin d,
          (y i - x i) * ((ϑ.1.1 • ϑ.1.2)⁻¹ i j * (y j - x j)) := by
      simp only [dotProduct, Matrix.mulVec, PiLp.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hquad]
  rw [hfun]
  have hdet_rpow : Continuous (fun q : Q ↦ (S q.1.1).det ^ ((1 : ℝ) / 2)) :=
    (hdet_cont.comp (continuous_fst.comp continuous_fst)).rpow continuous_const
      (fun q ↦ Or.inl (hS_det_pos q.1.1).ne')
  have hden_cont : Continuous (fun q : Q ↦
      Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * (S q.1.1).det ^ ((1 : ℝ) / 2)) :=
    continuous_const.mul hdet_rpow
  have hg2 : 0 < Real.Gamma (nu / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hden_ne : ∀ q : Q,
      Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) *
        (S q.1.1).det ^ ((1 : ℝ) / 2) ≠ 0 := fun q ↦ by
    have hdet := hS_det_pos q.1.1
    positivity
  have hpref_cont : Continuous (fun q : Q ↦ Real.Gamma ((nu + d) / 2) /
      (Real.Gamma (nu / 2) * (nu * Real.pi) ^ ((d : ℝ) / 2) * (S q.1.1).det ^ ((1 : ℝ) / 2))) :=
    continuous_const.div hden_cont hden_ne
  have hsum_cont : ∀ (s : Finset (Fin d)) (f : Fin d → Q → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun a : Q ↦ ∑ i ∈ s, f i a) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hquad : Continuous (fun q : Q ↦
      ∑ i : Fin d, ∑ j : Fin d,
        (q.2 i - q.1.2 i) * ((S q.1.1)⁻¹ i j * (q.2 j - q.1.2 j))) := by
    refine hsum_cont Finset.univ _ fun i _ ↦ hsum_cont Finset.univ _ fun j _ ↦ ?_
    have hi : Continuous (fun q : Q ↦ q.2 i - q.1.2 i) :=
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 _ i).comp (continuous_snd.comp continuous_fst))
    have hj : Continuous (fun q : Q ↦ q.2 j - q.1.2 j) :=
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd).sub
        ((PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_fst))
    have hij : Continuous (fun q : Q ↦ (S q.1.1)⁻¹ i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp
        (hinv_cont.comp (continuous_fst.comp continuous_fst)))
    exact hi.mul (hij.mul hj)
  have hbase_pos : ∀ q : Q,
      0 < 1 + (∑ i : Fin d, ∑ j : Fin d,
        (q.2 i - q.1.2 i) * ((S q.1.1)⁻¹ i j * (q.2 j - q.1.2 j))) / nu := fun q ↦ by
    have hq_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
        (q.2 i - q.1.2 i) * ((S q.1.1)⁻¹ i j * (q.2 j - q.1.2 j)) := by
      have heq := quadForm_nonneg_of_posDef (hS_pd q.1.1) (q.2 - q.1.2)
      refine le_trans heq (le_of_eq ?_)
      simp only [dotProduct, Matrix.mulVec, PiLp.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
    positivity
  exact hpref_cont.mul ((continuous_const.add (hquad.div_const nu)).rpow continuous_const
    fun q ↦ Or.inl (hbase_pos q).ne')

/-- **Jointly measurable parameterized Student-`t` VBAM Markov transition kernel** mapping
`((λ, Σ), θ)` to `vbamStudentTKernel piHat nu λ Σ θ` on
`FeasibleVBAMParam d deltaLambda mu₁ mu₂ × ℝ^d`. -/
def vbamStudentTParamKernel {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpi : Measurable piHat) {nu deltaLambda mu₁ mu₂ : ℝ} (hnu : 0 < nu)
    (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁) :
    Kernel (FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) where
  toFun p := vbamStudentTKernel piHat nu p.1.1.1 p.1.1.2 p.2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    let p_target : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (piHat z)
    let α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      targetRatioAcceptProb p_target
    have hα_meas : Measurable (Function.uncurry α) :=
      measurable_uncurry_targetRatioAcceptProb hpi.ennreal_ofReal
    let q : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun p y ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu p.2 (p.1.1.1 • p.1.1.2) y)
    have hq_meas : Measurable (Function.uncurry q) :=
      (continuous_multivariateStudentTPDFReal_joint hnu hdelta hmu₁).measurable.ennreal_ofReal
    have heval : (fun p : FeasibleVBAMParam d deltaLambda mu₁ mu₂ × EuclideanSpace ℝ (Fin d) ↦
        vbamStudentTKernel piHat nu p.1.1.1 p.1.1.2 p.2 A) =
        fun p ↦ (∫⁻ y in A, q p y * α p.2 y ∂volume) +
          A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p.2 *
            ∫⁻ y, q p y * (1 - α p.2 y) ∂volume := by
      ext ⟨ϑ, x⟩
      let qϑ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
        fun z w ↦ ENNReal.ofReal (multivariateStudentTPDFReal nu z (ϑ.1.1 • ϑ.1.2) w)
      have hqϑ_meas : Measurable (Function.uncurry qϑ) :=
        (measurable_uncurry_multivariateStudentTPDFReal nu (ϑ.1.1 • ϑ.1.2)).ennreal_ofReal
      have : IsSFiniteKernel (proposalDensityKernel volume qϑ) :=
        isSFiniteKernel_proposalDensityKernel volume (fun _ _ ↦ ENNReal.ofReal_ne_top)
      have hsub_meas : Measurable (fun y ↦ 1 - α x y) :=
        measurable_const.sub hα_meas.of_uncurry_left
      rw [vbamStudentTKernel_def,
        mhKernel_eq_acceptRejectKernel_of_symm volume hpi.ennreal_ofReal hqϑ_meas
          (fun z w ↦ congrArg ENNReal.ofReal (multivariateStudentTPDFReal_symm nu z _ w))
          (fun _ _ ↦ ENNReal.ofReal_ne_top),
        acceptRejectKernel_apply' _ hα_meas x hA,
        proposalDensityKernel_apply volume hqϑ_meas x,
        setLIntegral_withDensity_eq_setLIntegral_mul volume hqϑ_meas.of_uncurry_left
          hα_meas.of_uncurry_left hA,
        lintegral_withDensity_eq_lintegral_mul volume hqϑ_meas.of_uncurry_left hsub_meas]
      rfl
    rw [heval]
    have hterm1 : Measurable (fun p : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
        EuclideanSpace ℝ (Fin d) ↦ ∫⁻ y in A, q p y * α p.2 y ∂volume) := by
      have hα_prod : Measurable (fun r : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
          EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ α r.1.2 r.2) :=
        hα_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      exact (hq_meas.mul hα_prod).lintegral_prod_right'
    have hterm2 : Measurable (fun p : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
        EuclideanSpace ℝ (Fin d) ↦ ∫⁻ y, q p y * (1 - α p.2 y) ∂volume) := by
      have hα_prod : Measurable (fun r : (FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
          EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ 1 - α r.1.2 r.2) :=
        measurable_const.sub
          (hα_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact (hq_meas.mul hα_prod).lintegral_prod_right'
    have hind : Measurable (fun p : FeasibleVBAMParam d deltaLambda mu₁ mu₂ ×
        EuclideanSpace ℝ (Fin d) ↦
        A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p.2) :=
      (measurable_const.indicator hA).comp measurable_snd
    exact hterm1.add (hind.mul hterm2)

/-- Pointwise evaluation of `vbamStudentTParamKernel`. -/
@[simp]
theorem vbamStudentTParamKernel_apply {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpi : Measurable piHat) {nu deltaLambda mu₁ mu₂ : ℝ} (hnu : 0 < nu)
    (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁)
    (ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂) (x : EuclideanSpace ℝ (Fin d)) :
    vbamStudentTParamKernel piHat hpi hnu hdelta hmu₁ (ϑ, x) =
      vbamStudentTKernel piHat nu ϑ.1.1 ϑ.1.2 x := by rfl

/-- Fixing the parameter `ϑ` in `vbamStudentTParamKernel` recovers
`vbamStudentTKernel piHat nu ϑ.1.1 ϑ.1.2`. -/
theorem sliceKernel_vbamStudentTParamKernel_apply {d : ℕ}
    (piHat : EuclideanSpace ℝ (Fin d) → ℝ) (hpi : Measurable piHat)
    {nu deltaLambda mu₁ mu₂ : ℝ} (hnu : 0 < nu) (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁)
    (ϑ : FeasibleVBAMParam d deltaLambda mu₁ mu₂) (x : EuclideanSpace ℝ (Fin d)) :
    sliceKernel (vbamStudentTParamKernel piHat hpi hnu hdelta hmu₁) ϑ x =
      vbamStudentTKernel piHat nu ϑ.1.1 ϑ.1.2 x :=
  sliceKernel_apply _ ϑ x

/-- `vbamStudentTParamKernel` is a Markov kernel. -/
theorem isMarkovKernel_vbamStudentTParamKernel {d : ℕ} (piHat : EuclideanSpace ℝ (Fin d) → ℝ)
    (hpi : Measurable piHat) {nu deltaLambda mu₁ mu₂ : ℝ} (hnu : 0 < nu)
    (hdelta : 0 < deltaLambda) (hmu₁ : 0 < mu₁) :
    IsMarkovKernel (vbamStudentTParamKernel (mu₂ := mu₂) piHat hpi hnu hdelta hmu₁) := by
  refine ⟨fun ⟨ϑ, x⟩ ↦ ?_⟩
  have hpd : (ϑ.1.1 • ϑ.1.2).PosDef :=
    (posDef_of_isFeasibleCov' hmu₁ ϑ.2.2).smul (lt_of_lt_of_le hdelta ϑ.2.1.1)
  have := isMarkovKernel_vbamStudentTKernel hpi hnu hpd
  exact IsMarkovKernel.isProbabilityMeasure x

end Papers.arxiv_1308_5875
