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

public import Papers.arxiv_1307_4815.PrecoderCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Finite-Alphabet Weighted Sum-Rate Gradient Calculus and Regularity

This module defines the finite-alphabet expectation matrices $\mathbf{T}_{1,i,j}$ and
$\mathbf{T}_{2,i,j}$, establishes Fréchet differentiation
under the complex Gaussian noise integral, $C^1$ regularity of `finiteWSR`, and connects the
Fréchet derivative to the conjugate Wirtinger derivative (`TauCeti.conjWirtingerDeriv`) for Yongpeng
Wu, Chengshan Xiao, Xiqi Gao, John D. Matyjas, and Zhi Ding, *Linear Precoder Design for MIMO
Interference Channels with Finite-Alphabet Signaling*, `arXiv:1307.4815v1`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1307_4815.finiteT1`, `Papers.arxiv_1307_4815.finiteT2`,
  `Papers.arxiv_1307_4815.finiteUserRateGrad`, `Papers.arxiv_1307_4815.finiteWSRGrad`:
  expectation matrix terms $\mathbf{T}_{1,i,j}$, $\mathbf{T}_{2,i,j}$ and the exact conjugate
  Wirtinger gradients
  $\nabla_{\mathbf{G}_j} R_{i,\mathrm{finite}}$ and
  $\nabla_{\mathbf{G}_j} R_{\mathrm{wsum,finite}}$
  (with $\mathbf{H}_{ij}^H$, correcting the index typo in `\label{eqn:nec_cod_1}`).
- `Papers.arxiv_1307_4815.paperTypoFiniteWSRGrad`: literal printed gradient expression from
  `\label{eqn:nec_cod_1}` with $\mathbf{H}_{ii}^H$, recorded solely for formal errata
  counterexamples.
- `Papers.arxiv_1307_4815.hasFDerivAt_finiteUserRate`,
  `Papers.arxiv_1307_4815.hasFDerivAt_finiteWSR`,
  `Papers.arxiv_1307_4815.continuous_finiteWSRGrad`,
  `Papers.arxiv_1307_4815.contDiff_one_finiteWSR`,
  `Papers.arxiv_1307_4815.conjWirtingerDeriv_finiteWSR`,
  `Papers.arxiv_1307_4815.conjWirtingerDeriv_finiteWSR_single`: Fréchet differentiation under the
  complex Gaussian noise integral, $C^1$ regularity, and the complex Wirtinger gradient bridge.

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section III-C and Appendix F: `finiteT1`, `finiteT2`, `finiteUserRateGrad`, `finiteWSRGrad`,
  `hasFDerivAt_finiteWSR`, `contDiff_one_finiteWSR`, `conjWirtingerDeriv_finiteWSR`,
  `conjWirtingerDeriv_finiteWSR_single`.

## Formalization Notes

See `README.md#formalization-notes`: `\label{eqn:nec_cod_1}` and Step 4 of Algorithm 1
misprint $\mathbf{H}_{ii}^H$ (or $\mathbf{H}_i^H$) in place of $\mathbf{H}_{ij}^H$; here
`finiteWSRGrad` uses the exact Wirtinger derivative factor $\mathbf{H}_{ij}^H$, matching
Section II.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Matrix TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexOrder Topology ContDiff InnerProductSpace

namespace Papers.arxiv_1307_4815

/-! ### 1. Expectation Matrices $T_{1,i,j}$, $T_{2,i,j}$ and Wirtinger Gradient -/

section GradientDefs

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Matrix expectation term $\mathbf{T}_{1,i,j} \in \mathbb{C}^{N_{r_i} \times N_{t_j}}$
appearing in Proposition 4. -/
noncomputable def finiteT1 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i j : Fin K) :
    Matrix (Fin (Nr i)) (Fin (Nt j)) ℂ :=
  ((1 / ∏ t : Fin K, (fc.M t : ℝ)) : ℂ) • Matrix.of fun r c ↦ ∑ m : fc.JointIdx,
    ∫ nVec, ((finiteH1 ch fc G σSq i m nVec : ℂ)⁻¹ * ∑ n : fc.JointIdx,
      (Real.exp (-complexNormSq ((∑ t : Fin K,
        (ch.H i t * G t) *ᵥ fc.diffVec t (m t) (n t)) + nVec) / σSq) : ℂ) *
      (((∑ t : Fin K, (ch.H i t * G t) *ᵥ fc.diffVec t (m t) (n t)) + nVec) r *
        star (fc.diffVec j (m j) (n j) c))) ∂noiseMeasure (Nr i) σSq

theorem finiteT1_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i j : Fin K) :
    finiteT1 ch fc G σSq i j =
      ((1 / ∏ t : Fin K, (fc.M t : ℝ)) : ℂ) • Matrix.of fun r c ↦ ∑ m : fc.JointIdx,
        ∫ nVec, ((finiteH1 ch fc G σSq i m nVec : ℂ)⁻¹ * ∑ n : fc.JointIdx,
          (Real.exp (-complexNormSq ((∑ t : Fin K,
            (ch.H i t * G t) *ᵥ fc.diffVec t (m t) (n t)) + nVec) / σSq) : ℂ) *
          (((∑ t : Fin K, (ch.H i t * G t) *ᵥ fc.diffVec t (m t) (n t)) + nVec) r *
            star (fc.diffVec j (m j) (n j) c))) ∂noiseMeasure (Nr i) σSq := by rfl

@[simp]
theorem finiteT1_apply (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i j : Fin K) (r : Fin (Nr i)) (c : Fin (Nt j)) :
    finiteT1 ch fc G σSq i j r c =
      ((1 / ∏ t : Fin K, (fc.M t : ℝ)) : ℂ) * ∑ m : fc.JointIdx,
        ∫ nVec, ((finiteH1 ch fc G σSq i m nVec : ℂ)⁻¹ * ∑ n : fc.JointIdx,
          (Real.exp (-complexNormSq ((∑ t : Fin K,
            (ch.H i t * G t) *ᵥ fc.diffVec t (m t) (n t)) + nVec) / σSq) : ℂ) *
          (((∑ t : Fin K, (ch.H i t * G t) *ᵥ fc.diffVec t (m t) (n t)) + nVec) r *
            star (fc.diffVec j (m j) (n j) c))) ∂noiseMeasure (Nr i) σSq := by rfl

/-- Matrix expectation term $\mathbf{T}_{2,i,j} \in \mathbb{C}^{N_{r_i} \times N_{t_j}}$
appearing in Proposition 4 for $i \neq j$ (`\label{eqn:T_2}`; zero on the diagonal $i = j$). -/
noncomputable def finiteT2 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i j : Fin K) :
    Matrix (Fin (Nr i)) (Fin (Nt j)) ℂ :=
  if hij : j = i then 0 else ((1 / ∏ t ∈ Finset.univ.erase i, (fc.M t : ℝ)) : ℂ) •
    Matrix.of fun r c ↦ ∑ mRest : fc.InterfIdx i,
      ∫ nVec, ((finiteH2 ch fc G σSq i mRest nVec : ℂ)⁻¹ * ∑ nRest : fc.InterfIdx i,
        (Real.exp (-complexNormSq ((∑ t : {t : Fin K // t ≠ i},
          (ch.H i t.1 * G t.1) *ᵥ fc.diffVec t.1 (mRest t) (nRest t)) + nVec) / σSq) : ℂ) *
        (((∑ t : {t : Fin K // t ≠ i},
          (ch.H i t.1 * G t.1) *ᵥ fc.diffVec t.1 (mRest t) (nRest t)) + nVec) r *
          star (fc.diffVec j (mRest ⟨j, hij⟩) (nRest ⟨j, hij⟩) c))) ∂noiseMeasure (Nr i) σSq

theorem finiteT2_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i j : Fin K) :
    finiteT2 ch fc G σSq i j =
      if hij : j = i then 0 else ((1 / ∏ t ∈ Finset.univ.erase i, (fc.M t : ℝ)) : ℂ) •
        Matrix.of fun r c ↦ ∑ mRest : fc.InterfIdx i,
          ∫ nVec, ((finiteH2 ch fc G σSq i mRest nVec : ℂ)⁻¹ * ∑ nRest : fc.InterfIdx i,
            (Real.exp (-complexNormSq ((∑ t : {t : Fin K // t ≠ i},
              (ch.H i t.1 * G t.1) *ᵥ fc.diffVec t.1 (mRest t) (nRest t)) + nVec) / σSq) : ℂ) *
            (((∑ t : {t : Fin K // t ≠ i},
              (ch.H i t.1 * G t.1) *ᵥ fc.diffVec t.1 (mRest t) (nRest t)) + nVec) r *
              star (fc.diffVec j (mRest ⟨j, hij⟩) (nRest ⟨j, hij⟩) c)))
            ∂noiseMeasure (Nr i) σSq := by rfl

@[simp]
theorem finiteT2_self (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i : Fin K) :
    finiteT2 ch fc G σSq i i = 0 := by
  rw [finiteT2_def, dite_eq_left_iff]; intro h; exact absurd rfl h

@[simp]
theorem finiteT2_apply_of_ne (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) {i j : Fin K} (hij : j ≠ i) (r : Fin (Nr i))
    (c : Fin (Nt j)) :
    finiteT2 ch fc G σSq i j r c =
      ((1 / ∏ t ∈ Finset.univ.erase i, (fc.M t : ℝ)) : ℂ) * ∑ mRest : fc.InterfIdx i,
        ∫ nVec, ((finiteH2 ch fc G σSq i mRest nVec : ℂ)⁻¹ * ∑ nRest : fc.InterfIdx i,
          (Real.exp (-complexNormSq ((∑ t : {t : Fin K // t ≠ i},
            (ch.H i t.1 * G t.1) *ᵥ fc.diffVec t.1 (mRest t) (nRest t)) + nVec) / σSq) : ℂ) *
          (((∑ t : {t : Fin K // t ≠ i},
            (ch.H i t.1 * G t.1) *ᵥ fc.diffVec t.1 (mRest t) (nRest t)) + nVec) r *
            star (fc.diffVec j (mRest ⟨j, hij⟩) (nRest ⟨j, hij⟩) c)))
          ∂noiseMeasure (Nr i) σSq := by
  rw [finiteT2_def]
  split_ifs with h
  · exact absurd h hij
  · rfl

/-- Exact conjugate Wirtinger gradient $\nabla_{\mathbf{G}_j} R_{\mathrm{wsum,finite}} =
\frac{\partial R_{\mathrm{wsum,finite}}}{\partial \mathbf{G}_j^*}$ (`\label{eqn:nec_cod_1}` with
the corrected cross-channel factor $\mathbf{H}_{ij}^H$). -/
noncomputable def finiteWSRGrad (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ :=
  ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) •
    ((∑ i : Fin K, ((μ i : ℂ) • ((ch.H i j)ᴴ * finiteT1 ch fc G σSq i j))) -
      ∑ i ∈ Finset.univ.erase j, ((μ i : ℂ) • ((ch.H i j)ᴴ * finiteT2 ch fc G σSq i j)))

theorem finiteWSRGrad_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    finiteWSRGrad ch fc μ G σSq j =
      ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) •
        ((∑ i : Fin K, ((μ i : ℂ) • ((ch.H i j)ᴴ * finiteT1 ch fc G σSq i j))) -
          ∑ i ∈ Finset.univ.erase j,
            ((μ i : ℂ) • ((ch.H i j)ᴴ * finiteT2 ch fc G σSq i j))) := by rfl

/-- Exact conjugate Wirtinger gradient of a single user's rate $R_{i,\mathrm{finite}}$ with
respect to $\mathbf{G}_j$. -/
noncomputable def finiteUserRateGrad (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i j : Fin K) :
    Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ :=
  ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) •
    ((ch.H i j)ᴴ * finiteT1 ch fc G σSq i j -
      if i = j then 0 else (ch.H i j)ᴴ * finiteT2 ch fc G σSq i j)

theorem finiteUserRateGrad_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i j : Fin K) :
    finiteUserRateGrad ch fc G σSq i j =
      ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) •
        ((ch.H i j)ᴴ * finiteT1 ch fc G σSq i j -
          if i = j then 0 else (ch.H i j)ᴴ * finiteT2 ch fc G σSq i j) := by rfl

theorem finiteWSRGrad_eq_sum (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    finiteWSRGrad ch fc μ G σSq j =
      ∑ i : Fin K, (μ i : ℂ) • finiteUserRateGrad ch fc G σSq i j := by
  rw [finiteWSRGrad_def]
  simp_rw [finiteUserRateGrad_def, smul_comm ((μ _ : ℂ))
    ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ), ← Finset.smul_sum]
  congr 1; simp_rw [smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero]; congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then (0 : Matrix _ _ ℂ)
    else (μ i : ℂ) • ((ch.H i j)ᴴ * finiteT2 ch fc G σSq i j)) (Finset.mem_univ j)]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun i hi ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1).symm

/-- Literal printed gradient formula in `\label{eqn:nec_cod_1}` with $\mathbf{H}_{ii}^H$ in
place of $\mathbf{H}_{ij}^H$ (conformable only when all transmitters have equal antenna count
$N_{t_i} = n_t$). Recorded solely for formal counterexamples in `README.md#formalization-notes`. -/
noncomputable def paperTypoFiniteWSRGrad {K nt : ℕ} {Nr : Fin K → ℕ}
    (ch : MIMOICChannel K (fun _ ↦ nt) Nr) (fc : FiniteConstellation K (fun _ ↦ nt))
    (μ : Fin K → ℝ) (G : PrecoderProfile K (fun _ ↦ nt)) (σSq : ℝ) (j : Fin K) :
    Matrix (Fin nt) (Fin nt) ℂ :=
  ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) •
    ((∑ i : Fin K, ((μ i : ℂ) • ((ch.H i i)ᴴ * finiteT1 ch fc G σSq i j))) -
      ∑ i ∈ Finset.univ.erase j, ((μ i : ℂ) • ((ch.H i i)ᴴ * finiteT2 ch fc G σSq i j)))

theorem paperTypoFiniteWSRGrad_def {K nt : ℕ} {Nr : Fin K → ℕ}
    (ch : MIMOICChannel K (fun _ ↦ nt) Nr) (fc : FiniteConstellation K (fun _ ↦ nt))
    (μ : Fin K → ℝ) (G : PrecoderProfile K (fun _ ↦ nt)) (σSq : ℝ) (j : Fin K) :
    paperTypoFiniteWSRGrad ch fc μ G σSq j =
      ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) •
        ((∑ i : Fin K, ((μ i : ℂ) • ((ch.H i i)ᴴ * finiteT1 ch fc G σSq i j))) -
          ∑ i ∈ Finset.univ.erase j,
            ((μ i : ℂ) • ((ch.H i i)ᴴ * finiteT2 ch fc G σSq i j))) := by rfl

end GradientDefs

/-! ### 2. Differentiation Under the Noise Integral, $C^1$ Regularity, and Wirtinger Bridge -/

section RateCalculus

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

private theorem integrable_complexNormSq_noiseMeasure (d : ℕ) (σSq : ℝ) :
    Integrable (fun nVec : Fin d → ℂ ↦ complexNormSq nVec) (noiseMeasure d σSq) := by
  rw [noiseMeasure_def, funext (complexNormSq_def)]
  exact integrable_finsetSum Finset.univ fun r _ ↦ by
    simpa using integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin d → ℂ)
      (noiseCovMatrix d σSq) r

private theorem re_star_mul_eq (a b : ℂ) : (star a * b).re = a.re * b.re + a.im * b.im := by
  simp [Complex.mul_re]

private noncomputable def linErrMap (ch : MIMOICChannel K Nt Nr) (i : Fin K)
    (d : ∀ t : Fin K, Fin (Nt t) → ℂ) : PrecoderSpace K Nt →L[ℝ] (Fin (Nr i) → ℂ) where
  toFun v := ∑ t : Fin K, (ch.H i t * precoderEquiv K Nt v t) *ᵥ d t
  map_add' x y := by
    simp only [map_add, Pi.add_apply, Matrix.mul_add, Matrix.add_mulVec, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply, map_smul, Pi.smul_apply]
    have hterm : ∀ t : Fin K, (ch.H i t * (c • precoderEquiv K Nt x t)) *ᵥ d t =
        c • ((ch.H i t * precoderEquiv K Nt x t) *ᵥ d t) := fun t ↦ by
      have hmat : c • precoderEquiv K Nt x t = (c : ℂ) • precoderEquiv K Nt x t := by
        ext r c'; simp [Algebra.smul_def]
      rw [hmat, Matrix.mul_smul, Matrix.smul_mulVec]; ext r; simp [Algebra.smul_def]
    simp_rw [hterm, ← Finset.smul_sum]
  cont := continuous_finset_sum' Finset.univ fun t _ ↦ continuous_pi fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    exact continuous_finset_sum' Finset.univ fun c _ ↦ (continuous_finset_sum' Finset.univ
      fun a _ ↦ continuous_const.mul ((continuous_apply c).comp ((continuous_apply a).comp
        ((continuous_apply t).comp continuous_precoderEquiv)))).mul continuous_const

private theorem linErrMap_apply (ch : MIMOICChannel K Nt Nr) (i : Fin K)
    (d : ∀ t : Fin K, Fin (Nt t) → ℂ) (v : PrecoderSpace K Nt) :
    linErrMap ch i d v = ∑ t : Fin K, (ch.H i t * precoderEquiv K Nt v t) *ᵥ d t := by rfl

private noncomputable def complexNormSqDerivCLM {d : ℕ}
    (L : PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) (v : Fin d → ℂ) :
    PrecoderSpace K Nt →L[ℝ] ℝ where
  toFun Δv := 2 * ∑ r : Fin d, (star (v r) * L Δv r).re
  map_add' a b := by simp [map_add, mul_add, Complex.add_re, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [RingHom.id_apply, map_smul, Pi.smul_apply]
    have hterm : ∀ r : Fin d, (star (v r) * (c • L a r)).re = c * (star (v r) * L a r).re :=
      fun r ↦ by
        rw [show c • L a r = (c : ℂ) • L a r by simp [Algebra.smul_def], smul_eq_mul,
          mul_left_comm, Complex.re_ofReal_mul]
    simp_rw [hterm, ← Finset.mul_sum]; ring
  cont := continuous_const.mul (continuous_finset_sum' Finset.univ fun r _ ↦
    Complex.continuous_re.comp (continuous_const.mul ((continuous_apply r).comp L.continuous)))

private theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private theorem hasFDerivAt_complexNormSq_add {d : ℕ}
    (L : PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) (nVec : Fin d → ℂ) (v : PrecoderSpace K Nt) :
    HasFDerivAt (fun x : PrecoderSpace K Nt ↦ complexNormSq (L x + nVec))
      (complexNormSqDerivCLM L (L v + nVec)) v := by
  rw [show (fun x : PrecoderSpace K Nt ↦ complexNormSq (L x + nVec)) =
      fun x ↦ ∑ r : Fin d, (((L x + nVec) r).re ^ 2 + ((L x + nVec) r).im ^ 2) from
    funext fun x ↦ (complexNormSq_def _).trans (by simp_rw [norm_sq_eq_re_sq_add_im_sq])]
  let proj : Fin d → PrecoderSpace K Nt →L[ℝ] ℂ :=
    fun r ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℂ) r).comp L
  have hterm : ∀ r : Fin d, HasFDerivAt
      (fun x : PrecoderSpace K Nt ↦ ((L x + nVec) r).re ^ 2 + ((L x + nVec) r).im ^ 2)
      ((2 * ((L v + nVec) r).re) • (Complex.reCLM.comp (proj r)) +
        (2 * ((L v + nVec) r).im) • (Complex.imCLM.comp (proj r))) v := fun r ↦ by
    have hc : HasFDerivAt (fun x : PrecoderSpace K Nt ↦ (L x + nVec) r) (proj r) v :=
      ((proj r).hasFDerivAt.add_const (nVec r)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by simp [proj])
    exact (((Complex.reCLM.hasFDerivAt.comp v hc).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp v hc).pow 2)).congr_fderiv
      (by ext Δv; simp [proj, Pi.add_apply]; ring)
  refine (HasFDerivAt.fun_sum fun r _ ↦ hterm r).congr_fderiv ?_
  ext Δv
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, complexNormSqDerivCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum, proj]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [re_star_mul_eq]; ring

private theorem logb_two_exp_one_eq : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
  rw [Real.logb, Real.log_exp, one_div]

private noncomputable def expSumLogbDerivCLM {ι : Type*} [Fintype ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) (σSq : ℝ)
    (nVec : Fin d → ℂ) (v : PrecoderSpace K Nt) : PrecoderSpace K Nt →L[ℝ] ℝ :=
  -(2 * Real.logb 2 (Real.exp 1) / σSq) •
    ((∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq))⁻¹ •
      ∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq) •
        ((2⁻¹ : ℝ) • complexNormSqDerivCLM (L k) (L k v + nVec)))

private theorem expSumLogbDerivCLM_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) (σSq : ℝ)
    (nVec : Fin d → ℂ) (v Δv : PrecoderSpace K Nt) :
    expSumLogbDerivCLM L σSq nVec v Δv = -(2 * Real.logb 2 (Real.exp 1) / σSq) *
      ((∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq))⁻¹ *
        ∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq) *
          ∑ r : Fin d, (star ((L k v + nVec) r) * L k Δv r).re) := by
  simp only [expSumLogbDerivCLM, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    complexNormSqDerivCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul]
  simp_rw [show ∀ k : ι, (2⁻¹ : ℝ) * (2 * ∑ r : Fin d, (star ((L k v + nVec) r) * L k Δv r).re) =
    ∑ r : Fin d, (star ((L k v + nVec) r) * L k Δv r).re from fun k ↦ by ring]

private theorem hasFDerivAt_logb_expSum {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) {σSq : ℝ} (_hσ : 0 < σSq)
    (nVec : Fin d → ℂ) (v : PrecoderSpace K Nt) :
    HasFDerivAt (fun x : PrecoderSpace K Nt ↦
        Real.logb 2 (∑ k : ι, Real.exp (-complexNormSq (L k x + nVec) / σSq)))
      (expSumLogbDerivCLM L σSq nVec v) v := by
  let S : PrecoderSpace K Nt → ℝ :=
    fun x ↦ ∑ k : ι, Real.exp (-complexNormSq (L k x + nVec) / σSq)
  have hS_pos : 0 < S v := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ k : ι, HasFDerivAt (fun x ↦ Real.exp (-complexNormSq (L k x + nVec) / σSq))
      ((-Real.exp (-complexNormSq (L k v + nVec) / σSq) / σSq) •
        complexNormSqDerivCLM (L k) (L k v + nVec)) v := fun k ↦ by
    have harg : HasFDerivAt (fun x ↦ -complexNormSq (L k x + nVec) / σSq)
        ((-σSq⁻¹) • complexNormSqDerivCLM (L k) (L k v + nVec)) v :=
      ((hasFDerivAt_complexNormSq_add (L k) nVec v).const_mul (-σSq⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp only; ring)
    exact ((Real.hasDerivAt_exp _).comp_hasFDerivAt v harg).congr_fderiv
      (by ext Δv; simp only [smul_apply, smul_eq_mul]; ring)
  have hlog : HasDerivAt (fun t ↦ Real.logb 2 t) ((S v)⁻¹ / Real.log 2) (S v) := by
    simp only [Real.logb]; exact (Real.hasDerivAt_log hS_pos.ne').div_const (Real.log 2)
  refine (hlog.comp_hasFDerivAt v (HasFDerivAt.fun_sum fun k _ ↦ hterm k)).congr_fderiv ?_
  ext Δv; rw [expSumLogbDerivCLM_apply]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, complexNormSqDerivCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, logb_two_exp_one_eq, S]
  rw [show ∑ k : ι, (-Real.exp (-complexNormSq (L k v + nVec) / σSq) / σSq) *
      (2 * ∑ r : Fin d, (star ((L k v + nVec) r) * L k Δv r).re) =
      (-2 / σSq) * ∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq) *
        ∑ r : Fin d, (star ((L k v + nVec) r) * L k Δv r).re by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
  ring

private theorem ball_norm_le {v v₀ : PrecoderSpace K Nt} (hv : v ∈ Metric.ball v₀ 1) :
    ‖v‖ ≤ ‖v₀‖ + 1 := by
  have hd : dist v v₀ < 1 := Metric.mem_ball.mp hv
  linarith [norm_add_le (v - v₀) v₀, show ‖(v - v₀) + v₀‖ = ‖v‖ by rw [sub_add_cancel],
    show ‖v - v₀‖ = dist v v₀ by rw [dist_eq_norm]]

private theorem norm_expSumLogbDerivCLM_le {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) {σSq : ℝ} (hσ : 0 < σSq)
    (v₀ : PrecoderSpace K Nt) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (v : PrecoderSpace K Nt) (_hv : v ∈ Metric.ball v₀ 1)
      (nVec : Fin d → ℂ), ‖expSumLogbDerivCLM L σSq nVec v‖ ≤ C₁ + C₂ * complexNormSq nVec := by
  let M : ℝ := ∑ k : ι, ‖L k‖; let R : ℝ := ‖v₀‖ + 1
  let c0 : ℝ := 2 * Real.logb 2 (Real.exp 1) / σSq
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : 0 ≤ R := by positivity
  have hc0 : 0 ≤ c0 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [show c0 = 2 * (Real.log 2)⁻¹ / σSq by simp [c0, logb_two_exp_one_eq]]; positivity
  refine ⟨c0 * M * (d * (M * R + 1)), c0 * M, by positivity, by positivity, fun v hv nVec ↦ ?_⟩
  have hvnorm : ‖v‖ ≤ R := ball_norm_le hv
  let S : ℝ := ∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq)
  have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hn_nonneg : 0 ≤ complexNormSq nVec := complexNormSq_nonneg nVec
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Δv ↦ ?_
  rw [expSumLogbDerivCLM_apply, Real.norm_eq_abs, neg_mul, abs_neg, abs_mul, abs_of_nonneg hc0,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr hS_pos.le)]
  have hsum_le : |∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq) *
      ∑ r : Fin d, (star ((L k v + nVec) r) * L k Δv r).re| ≤
      S * ((d * (M * R + 1) + complexNormSq nVec) * M * ‖Δv‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.sum_mul ..).symm
    have hexp_pos : 0 ≤ Real.exp (-complexNormSq (L k v + nVec) / σSq) := (Real.exp_pos _).le
    rw [abs_mul, abs_of_nonneg hexp_pos]; refine mul_le_mul_of_nonneg_left ?_ hexp_pos
    have hkM : ‖L k‖ ≤ M := Finset.single_le_sum (fun j _ ↦ norm_nonneg (L j)) (Finset.mem_univ k)
    have hr_le : ∀ r : Fin d, |(star ((L k v + nVec) r) * L k Δv r).re| ≤
        ((M * R + 1) + ‖nVec r‖ ^ 2) * (M * ‖Δv‖) := fun r ↦ by
      have hre : |(star ((L k v + nVec) r) * L k Δv r).re| ≤ ‖(L k v + nVec) r‖ * ‖L k Δv r‖ :=
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
      have hLv : ‖L k v r‖ ≤ M * R := (norm_le_pi_norm (L k v) r).trans
        ((L k).le_opNorm v |>.trans (mul_le_mul hkM hvnorm (norm_nonneg _) hM))
      have hLΔ : ‖L k Δv r‖ ≤ M * ‖Δv‖ := (norm_le_pi_norm (L k Δv) r).trans
        ((L k).le_opNorm Δv |>.trans (mul_le_mul_of_nonneg_right hkM (norm_nonneg _)))
      have h1 : ‖(L k v + nVec) r‖ ≤ ‖L k v r‖ + ‖nVec r‖ := norm_add_le _ _
      have h2 : ‖nVec r‖ ≤ 1 + ‖nVec r‖ ^ 2 := by nlinarith [sq_nonneg (‖nVec r‖ - 1 / 2)]
      exact hre.trans (mul_le_mul (by linarith) hLΔ (norm_nonneg _) (by positivity))
    refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun r _ ↦ hr_le r).trans_eq
      (by rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← complexNormSq_def]; ring)
  calc c0 * (S⁻¹ * |∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq) *
          ∑ r : Fin d, (star ((L k v + nVec) r) * L k Δv r).re|)
      ≤ c0 * (S⁻¹ * (S * ((d * (M * R + 1) + complexNormSq nVec) * M * ‖Δv‖))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hS_pos.le)) hc0
    _ = (c0 * M * (d * (M * R + 1)) + c0 * M * complexNormSq nVec) * ‖Δv‖ := by
        rw [← mul_assoc S⁻¹, inv_mul_cancel₀ hS_pos.ne', one_mul]; ring

private theorem continuous_exp_complexNormSq {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f : X → Fin d → ℂ} (hf : Continuous f) (σSq : ℝ) :
    Continuous (fun x ↦ Real.exp (-complexNormSq (f x) / σSq)) := by
  simp_rw [complexNormSq_def]
  exact Real.continuous_exp.comp (((continuous_finset_sum' Finset.univ fun r _ ↦
    ((continuous_apply r).comp hf).norm.pow 2).neg).div_const σSq)

private theorem continuous_expSumLogbDerivCLM {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) {σSq : ℝ} (_hσ : 0 < σSq)
    (v : PrecoderSpace K Nt) :
    Continuous (fun nVec : Fin d → ℂ ↦ expSumLogbDerivCLM L σSq nVec v) := by
  unfold expSumLogbDerivCLM
  refine Continuous.const_smul (Continuous.smul
    (f := fun nVec : Fin d → ℂ ↦ (∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq))⁻¹)
    (g := fun nVec : Fin d → ℂ ↦ ∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq) •
        ((2⁻¹ : ℝ) • complexNormSqDerivCLM (L k) (L k v + nVec))) ?_ ?_)
    (-(2 * Real.logb 2 (Real.exp 1) / σSq))
  · exact Continuous.inv₀ (continuous_finset_sum' Finset.univ fun k _ ↦
      continuous_exp_complexNormSq (continuous_const.add continuous_id) σSq) fun _ ↦
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  · refine continuous_finset_sum' Finset.univ fun k _ ↦ Continuous.smul
      (f := fun nVec : Fin d → ℂ ↦ Real.exp (-complexNormSq (L k v + nVec) / σSq))
      (g := fun nVec : Fin d → ℂ ↦ (2⁻¹ : ℝ) • complexNormSqDerivCLM (L k) (L k v + nVec))
      (continuous_exp_complexNormSq (continuous_const.add continuous_id) σSq) ?_
    refine Continuous.const_smul ?_ (2⁻¹ : ℝ)
    let M : (Fin d → ℂ) →ₗ[ℝ] (PrecoderSpace K Nt →L[ℝ] ℝ) :=
      { toFun := complexNormSqDerivCLM (L k)
        map_add' := fun a b ↦ by
          ext Δv; simp [complexNormSqDerivCLM, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
        map_smul' := fun c a ↦ by
          ext Δv; simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
            complexNormSqDerivCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
          have h : ∀ r : Fin d, (star (c • a r) * L k Δv r).re = c * (star (a r) * L k Δv r).re :=
            fun r ↦ by simp [Complex.real_smul, Complex.mul_re]; ring
          simp_rw [h, ← Finset.mul_sum]; ring }
    exact (LinearMap.continuous_of_finiteDimensional M).comp (continuous_const.add continuous_id)

private theorem hasFDerivAt_integral_logb_expSum {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) {σSq : ℝ} (hσ : 0 < σSq)
    (v₀ : PrecoderSpace K Nt)
    (hF_int : Integrable (fun nVec : Fin d → ℂ ↦
      Real.logb 2 (∑ k : ι, Real.exp (-complexNormSq (L k v₀ + nVec) / σSq)))
      (noiseMeasure d σSq)) :
    HasFDerivAt (fun v : PrecoderSpace K Nt ↦
        ∫ nVec, Real.logb 2 (∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq))
          ∂noiseMeasure d σSq)
      (∫ nVec, expSumLogbDerivCLM L σSq nVec v₀ ∂noiseMeasure d σSq) v₀ := by
  obtain ⟨C₁, C₂, _, _, hbound⟩ := norm_expSumLogbDerivCLM_le L hσ v₀
  have hF_meas : ∀ᶠ v in 𝓝 v₀, AEStronglyMeasurable (fun nVec : Fin d → ℂ ↦
      Real.logb 2 (∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq)))
      (noiseMeasure d σSq) :=
    Eventually.of_forall fun v ↦
      ((Continuous.log (continuous_finset_sum' Finset.univ fun k _ ↦
        continuous_exp_complexNormSq (continuous_const.add continuous_id) σSq) fun _ ↦
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne').div_const
        (Real.log 2)).measurable.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun nVec : Fin d → ℂ ↦ expSumLogbDerivCLM L σSq nVec v₀) (noiseMeasure d σSq) :=
    (continuous_expSumLogbDerivCLM L hσ v₀).measurable.aestronglyMeasurable
  have hdom : Integrable (fun nVec : Fin d → ℂ ↦ C₁ + C₂ * complexNormSq nVec)
      (noiseMeasure d σSq) :=
    (integrable_const C₁).add ((integrable_complexNormSq_noiseMeasure d σSq).const_mul C₂)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun v nVec ↦ Real.logb 2 (∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq)))
    (F' := fun v nVec ↦ expSumLogbDerivCLM L σSq nVec v)
    (bound := fun nVec ↦ C₁ + C₂ * complexNormSq nVec)
    (Metric.ball_mem_nhds v₀ one_pos) hF_meas hF_int hF'_meas
    (ae_of_all _ fun nVec v hv ↦ hbound v hv nVec) hdom
    (ae_of_all _ fun nVec v _ ↦ hasFDerivAt_logb_expSum L hσ nVec v)

private noncomputable def expSumWeightedExpectation {ι : Type*} [Fintype ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) (w : ι → ℂ) (σSq : ℝ) (r : Fin d)
    (v : PrecoderSpace K Nt) (nVec : Fin d → ℂ) : ℂ :=
  ((∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq) : ℝ) : ℂ)⁻¹ *
    ∑ k : ι, (Real.exp (-complexNormSq (L k v + nVec) / σSq) : ℂ) * ((L k v + nVec) r * w k)

private theorem norm_expSumWeightedExpectation_le {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) (w : ι → ℂ) {σSq : ℝ} (_hσ : 0 < σSq)
    (r : Fin d) (v₀ : PrecoderSpace K Nt) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ v ∈ Metric.ball v₀ 1, ∀ nVec : Fin d → ℂ,
      ‖expSumWeightedExpectation L w σSq r v nVec‖ ≤ C₁ + C₂ * complexNormSq nVec := by
  let M : ℝ := ∑ k : ι, ‖L k‖; let W : ℝ := ∑ k : ι, ‖w k‖; let R : ℝ := ‖v₀‖ + 1
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR : 0 ≤ R := by positivity
  refine ⟨(M * R + 1) * W, W, by positivity, hW, fun v hv nVec ↦ ?_⟩
  have hvnorm : ‖v‖ ≤ R := ball_norm_le hv
  let S : ℝ := ∑ k : ι, Real.exp (-complexNormSq (L k v + nVec) / σSq)
  have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hnr_le : ‖nVec r‖ ^ 2 ≤ complexNormSq nVec := (complexNormSq_def nVec).symm ▸
    Finset.single_le_sum (fun r' _ ↦ sq_nonneg ‖nVec r'‖) (Finset.mem_univ r)
  have hterm_le : ∀ k : ι,
      ‖(Real.exp (-complexNormSq (L k v + nVec) / σSq) : ℂ) * ((L k v + nVec) r * w k)‖ ≤
        Real.exp (-complexNormSq (L k v + nVec) / σSq) *
          ((M * R + 1 + complexNormSq nVec) * ‖w k‖) := fun k ↦ by
    have hexp : 0 ≤ Real.exp (-complexNormSq (L k v + nVec) / σSq) := (Real.exp_pos _).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp, norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hexp
    have hkM : ‖L k‖ ≤ M := Finset.single_le_sum (fun j _ ↦ norm_nonneg (L j)) (Finset.mem_univ k)
    have hLv : ‖L k v r‖ ≤ M * R := (norm_le_pi_norm (L k v) r).trans
      ((L k).le_opNorm v |>.trans (mul_le_mul hkM hvnorm (norm_nonneg _) hM))
    have h1 : ‖(L k v + nVec) r‖ ≤ ‖L k v r‖ + ‖nVec r‖ := norm_add_le _ _
    have h2 : ‖nVec r‖ ≤ 1 + ‖nVec r‖ ^ 2 := by nlinarith [sq_nonneg (‖nVec r‖ - 1 / 2)]
    linarith
  calc ‖expSumWeightedExpectation L w σSq r v nVec‖
      = S⁻¹ * ‖∑ k : ι, (Real.exp (-complexNormSq (L k v + nVec) / σSq) : ℂ) *
          ((L k v + nVec) r * w k)‖ := by
        rw [expSumWeightedExpectation, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hS_pos.le]
    _ ≤ S⁻¹ * ∑ k : ι, S * ((M * R + 1 + complexNormSq nVec) * ‖w k‖) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦
          (hterm_le k).trans <| mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun k' ↦ Real.exp (-complexNormSq (L k' v + nVec) / σSq))
            (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k))
            (by have := complexNormSq_nonneg nVec; positivity)) (inv_nonneg.mpr hS_pos.le)
    _ = (M * R + 1) * W + W * complexNormSq nVec := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc S⁻¹, inv_mul_cancel₀ hS_pos.ne',
          one_mul]; simp only [W]; ring

private theorem continuous_expSumWeightedExpectation_of {X : Type*} [TopologicalSpace X]
    {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} (f : ι → X → Fin d → ℂ)
    (hf : ∀ k, Continuous (f k)) (w : ι → ℂ) (σSq : ℝ) (r : Fin d) :
    Continuous (fun x : X ↦ ((∑ k : ι, Real.exp (-complexNormSq (f k x) / σSq) : ℝ) : ℂ)⁻¹ *
      ∑ k : ι, (Real.exp (-complexNormSq (f k x) / σSq) : ℂ) * ((f k x) r * w k)) :=
  Continuous.mul (Continuous.inv₀ (Complex.continuous_ofReal.comp
    (continuous_finset_sum' Finset.univ fun k _ ↦ continuous_exp_complexNormSq (hf k) σSq))
    fun _ ↦ Complex.ofReal_ne_zero.mpr
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    (continuous_finset_sum' Finset.univ fun k _ ↦
      (Complex.continuous_ofReal.comp (continuous_exp_complexNormSq (hf k) σSq)).mul
        (((continuous_apply r).comp (hf k)).mul continuous_const))

private theorem integrable_expSumWeightedExpectation {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) (w : ι → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (r : Fin d) (v : PrecoderSpace K Nt) :
    Integrable (fun nVec : Fin d → ℂ ↦ expSumWeightedExpectation L w σSq r v nVec)
      (noiseMeasure d σSq) := by
  obtain ⟨C₁, C₂, _, _, hbound⟩ := norm_expSumWeightedExpectation_le L w hσ r v
  exact ((integrable_const C₁).add
    ((integrable_complexNormSq_noiseMeasure d σSq).const_mul C₂)).mono'
    (continuous_expSumWeightedExpectation_of (fun k nVec ↦ L k v + nVec)
      (fun _ ↦ continuous_const.add continuous_id) w σSq r).measurable.aestronglyMeasurable
    (ae_of_all _ fun nVec ↦ hbound v (Metric.mem_ball_self one_pos) nVec)

private theorem continuous_expSumWeightedExpectation_integral {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ℕ} (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) (w : ι → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (r : Fin d) :
    Continuous (fun v : PrecoderSpace K Nt ↦
      ∫ nVec, expSumWeightedExpectation L w σSq r v nVec ∂noiseMeasure d σSq) := by
  rw [continuous_iff_continuousAt]; intro v₀
  obtain ⟨C₁, C₂, _, _, hbound⟩ := norm_expSumWeightedExpectation_le L w hσ r v₀
  exact continuousAt_of_dominated
    (Eventually.of_forall fun v ↦ (continuous_expSumWeightedExpectation_of
      (fun k nVec ↦ L k v + nVec) (fun _ ↦ continuous_const.add continuous_id) w σSq r
      ).measurable.aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.ball_mem_nhds v₀ one_pos) fun v hv ↦
      ae_of_all _ fun nVec ↦ hbound v hv nVec)
    ((integrable_const C₁).add ((integrable_complexNormSq_noiseMeasure d σSq).const_mul C₂))
    (ae_of_all _ fun nVec ↦ (continuous_expSumWeightedExpectation_of
      (fun k v ↦ L k v + nVec) (fun k ↦ (L k).continuous.add continuous_const) w σSq r
      ).continuousAt)

section NormedRateCalculus

open scoped Matrix.Norms.Elementwise

private def diffVec2 (fc : FiniteConstellation K Nt) (i : Fin K)
    (mRest nRest : fc.InterfIdx i) (t : Fin K) : Fin (Nt t) → ℂ :=
  if h : t = i then 0 else fc.diffVec t (mRest ⟨t, h⟩) (nRest ⟨t, h⟩)

private noncomputable def linErrH1 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (i : Fin K) (m n : fc.JointIdx) : PrecoderSpace K Nt →L[ℝ] (Fin (Nr i) → ℂ) :=
  linErrMap ch i (fun t ↦ fc.diffVec t (m t) (n t))

private noncomputable def linErrH2 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (i : Fin K) (mRest nRest : fc.InterfIdx i) : PrecoderSpace K Nt →L[ℝ] (Fin (Nr i) → ℂ) :=
  linErrMap ch i (diffVec2 fc i mRest nRest)

private theorem linErrH2_apply (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (i : Fin K) (mRest nRest : fc.InterfIdx i) (v : PrecoderSpace K Nt) :
    linErrH2 ch fc i mRest nRest v =
      ∑ t : {t : Fin K // t ≠ i},
        (ch.H i t.1 * precoderEquiv K Nt v t.1) *ᵥ fc.diffVec t.1 (mRest t) (nRest t) := by
  simp only [linErrH2, linErrMap_apply, diffVec2]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceDIte, Matrix.mulVec_zero, zero_add]
  exact (Finset.sum_bij (fun t _ ↦ t.1) (fun t _ ↦ Finset.mem_erase.mpr ⟨t.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
    (fun t _ ↦ by simp [t.2])).symm

private theorem finiteT1_apply_eq_expectation (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (i j : Fin K)
    (r : Fin (Nr i)) (c : Fin (Nt j)) :
    finiteT1 ch fc G σSq i j r c =
      ((1 / ∏ t : Fin K, (fc.M t : ℝ)) : ℂ) * ∑ m : fc.JointIdx,
        ∫ nVec, expSumWeightedExpectation (linErrH1 ch fc i m)
          (fun n ↦ star (fc.diffVec j (m j) (n j) c)) σSq r
          ((precoderEquiv K Nt).symm G) nVec ∂noiseMeasure (Nr i) σSq := by
  rw [finiteT1_apply]; congr 1
  refine Finset.sum_congr rfl fun m _ ↦ integral_congr_ae (ae_of_all _ fun nVec ↦ ?_)
  simp only [expSumWeightedExpectation, linErrH1, linErrMap_apply,
    LinearEquiv.apply_symm_apply, finiteH1_def]

private theorem finiteT2_apply_eq_expectation (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) {i j : Fin K}
    (hij : j ≠ i) (r : Fin (Nr i)) (c : Fin (Nt j)) :
    finiteT2 ch fc G σSq i j r c =
      ((1 / ∏ t ∈ Finset.univ.erase i, (fc.M t : ℝ)) : ℂ) * ∑ mRest : fc.InterfIdx i,
        ∫ nVec, expSumWeightedExpectation (linErrH2 ch fc i mRest)
          (fun nRest ↦ star (fc.diffVec j (mRest ⟨j, hij⟩) (nRest ⟨j, hij⟩) c)) σSq r
          ((precoderEquiv K Nt).symm G) nVec ∂noiseMeasure (Nr i) σSq := by
  rw [finiteT2_apply_of_ne ch fc G σSq hij]; congr 1
  refine Finset.sum_congr rfl fun mRest _ ↦ integral_congr_ae (ae_of_all _ fun nVec ↦ ?_)
  simp only [expSumWeightedExpectation, finiteH2_def]
  congr 1
  · congr 2
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [linErrH2_apply, LinearEquiv.apply_symm_apply]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [linErrH2_apply, LinearEquiv.apply_symm_apply]

private theorem continuous_matrix_mul_left {α : Type*} [TopologicalSpace α] {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℂ) {f : α → Matrix (Fin k) (Fin n) ℂ} (hf : Continuous f) :
    Continuous (fun x ↦ A * f x) :=
  continuous_pi fun r ↦ continuous_pi fun c ↦ continuous_finset_sum' Finset.univ fun t _ ↦
    (continuous_const (y := A r t)).mul ((continuous_apply c).comp ((continuous_apply t).comp hf))

private theorem continuous_matrix_smul_const {α : Type*} [TopologicalSpace α] {m n : ℕ}
    (s : ℂ) {f : α → Matrix (Fin m) (Fin n) ℂ} (hf : Continuous f) :
    Continuous (fun x ↦ s • f x) :=
  continuous_pi fun r ↦ continuous_pi fun c ↦
    (continuous_const (y := s)).mul ((continuous_apply c).comp ((continuous_apply r).comp hf))

private theorem continuous_finiteT1 {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (i j : Fin K) :
    Continuous (fun G : PrecoderProfile K Nt ↦ finiteT1 ch fc G σSq i j) := by
  refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
  rw [show (fun G : PrecoderProfile K Nt ↦ finiteT1 ch fc G σSq i j r c) =
      fun G ↦ ((1 / ∏ t : Fin K, (fc.M t : ℝ)) : ℂ) * ∑ m : fc.JointIdx,
        ∫ nVec, expSumWeightedExpectation (linErrH1 ch fc i m)
          (fun n ↦ star (fc.diffVec j (m j) (n j) c)) σSq r
          ((precoderEquiv K Nt).symm G) nVec ∂noiseMeasure (Nr i) σSq from
      funext fun G ↦ finiteT1_apply_eq_expectation ch fc G σSq i j r c]
  exact continuous_const.mul (continuous_finset_sum' Finset.univ fun m _ ↦
    (continuous_expSumWeightedExpectation_integral (linErrH1 ch fc i m) _ hσ r).comp
      continuous_precoderEquiv_symm)

private theorem continuous_finiteT2 {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (i j : Fin K) :
    Continuous (fun G : PrecoderProfile K Nt ↦ finiteT2 ch fc G σSq i j) := by
  by_cases hij : j = i
  · subst hij
    rw [show (fun G : PrecoderProfile K Nt ↦ finiteT2 ch fc G σSq j j) = 0 from
      funext fun G ↦ finiteT2_self ch fc G σSq j]
    exact continuous_const
  · refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
    rw [show (fun G : PrecoderProfile K Nt ↦ finiteT2 ch fc G σSq i j r c) =
        fun G ↦ ((1 / ∏ t ∈ Finset.univ.erase i, (fc.M t : ℝ)) : ℂ) * ∑ mRest : fc.InterfIdx i,
          ∫ nVec, expSumWeightedExpectation (linErrH2 ch fc i mRest)
            (fun nRest ↦ star (fc.diffVec j (mRest ⟨j, hij⟩) (nRest ⟨j, hij⟩) c)) σSq r
            ((precoderEquiv K Nt).symm G) nVec ∂noiseMeasure (Nr i) σSq from
        funext fun G ↦ finiteT2_apply_eq_expectation ch fc G σSq hij r c]
    exact continuous_const.mul (continuous_finset_sum' Finset.univ fun mRest _ ↦
      (continuous_expSumWeightedExpectation_integral (linErrH2 ch fc i mRest) _ hσ r).comp
        continuous_precoderEquiv_symm)

/-- Continuity of the finite-alphabet WSR Wirtinger gradient map `G ↦ finiteWSRGrad ch fc μ G σSq`
whenever `0 < σSq`. -/
theorem continuous_finiteWSRGrad {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) :
    Continuous (fun G : PrecoderProfile K Nt ↦ finiteWSRGrad ch fc μ G σSq) :=
  continuous_pi fun j ↦ continuous_matrix_smul_const _ (Continuous.sub
    (continuous_finset_sum' Finset.univ fun i _ ↦ continuous_matrix_smul_const _
      (continuous_matrix_mul_left _ (continuous_finiteT1 hσ ch fc i j)))
    (continuous_finset_sum' (Finset.univ.erase j) fun i _ ↦ continuous_matrix_smul_const _
      (continuous_matrix_mul_left _ (continuous_finiteT2 hσ ch fc i j))))

private theorem integrable_expSumLogbDerivCLM {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (L : ι → PrecoderSpace K Nt →L[ℝ] (Fin d → ℂ)) {σSq : ℝ} (hσ : 0 < σSq)
    (v₀ : PrecoderSpace K Nt) :
    Integrable (fun nVec : Fin d → ℂ ↦ expSumLogbDerivCLM L σSq nVec v₀)
      (noiseMeasure d σSq) := by
  obtain ⟨C₁, C₂, _, _, hbound⟩ := norm_expSumLogbDerivCLM_le L hσ v₀
  exact ((integrable_const C₁).add
    ((integrable_complexNormSq_noiseMeasure d σSq).const_mul C₂)).mono'
    (continuous_expSumLogbDerivCLM L hσ v₀).measurable.aestronglyMeasurable
    (ae_of_all _ fun nVec ↦ hbound v₀ (Metric.mem_ball_self one_pos) nVec)

private theorem re_star_comm (u v : ℂ) : (star u * v).re = (star v * u).re := by
  simp [Complex.mul_re]; ring

private theorem re_trace_conjTranspose_mul_eq_sum {nr nt : ℕ}
    (H M : Matrix (Fin nr) (Fin nt) ℂ) (ΔG : Matrix (Fin nt) (Fin nt) ℂ) :
    ((Hᴴ * M)ᴴ * ΔG).trace.re =
      ∑ r : Fin nr, ∑ c : Fin nt, (star ((H * ΔG) r c) * M r c).re := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
    Matrix.trace, Complex.re_sum]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ re_star_comm _ _

private theorem re_star_mulVec_eq_sum {nr nt : ℕ} (v : Fin nr → ℂ) (d : Fin nt → ℂ)
    (A : Matrix (Fin nr) (Fin nt) ℂ) :
    ∑ r : Fin nr, (star (v r) * (A *ᵥ d) r).re =
      ∑ r : Fin nr, ∑ c : Fin nt, (star (A r c) * (v r * star (d c))).re := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    simp [Complex.mul_re]; ring

private theorem frobeniusGradCLM_linErrMap_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (ch : MIMOICChannel K Nt Nr) (dVec : ι → ∀ t : Fin K, Fin (Nt t) → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (G ΔG : PrecoderProfile K Nt) (i : Fin K) :
    frobeniusGradCLM (fun j ↦
        ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) • ((ch.H i j)ᴴ * Matrix.of fun r c ↦
          ∫ nVec, expSumWeightedExpectation (fun k ↦ linErrMap ch i (dVec k))
            (fun k ↦ star (dVec k j c)) σSq r ((precoderEquiv K Nt).symm G) nVec
            ∂noiseMeasure (Nr i) σSq)) ΔG =
      -((∫ nVec, expSumLogbDerivCLM (fun k ↦ linErrMap ch i (dVec k)) σSq nVec
          ((precoderEquiv K Nt).symm G) ∂noiseMeasure (Nr i) σSq)
        ((precoderEquiv K Nt).symm ΔG)) := by
  let L : ι → PrecoderSpace K Nt →L[ℝ] (Fin (Nr i) → ℂ) := fun k ↦ linErrMap ch i (dVec k)
  let v₀ := (precoderEquiv K Nt).symm G; let Δv := (precoderEquiv K Nt).symm ΔG
  rw [ContinuousLinearMap.integral_apply (integrable_expSumLogbDerivCLM L hσ v₀) Δv]
  have hint : ∀ (j : Fin K) (r : Fin (Nr i)) (c : Fin (Nt j)),
      Integrable (fun nVec : Fin (Nr i) → ℂ ↦
        (star ((ch.H i j * ΔG j) r c) * expSumWeightedExpectation L
          (fun k ↦ star (dVec k j c)) σSq r v₀ nVec).re) (noiseMeasure (Nr i) σSq) :=
    fun j r c ↦ Complex.reCLM.integrable_comp
      ((integrable_expSumWeightedExpectation L _ hσ r v₀).const_mul _)
  have hfun : (fun nVec : Fin (Nr i) → ℂ ↦ expSumLogbDerivCLM L σSq nVec v₀ Δv) =
      fun nVec ↦ -(2 * (Real.logb 2 (Real.exp 1) / σSq)) * ∑ j : Fin K, ∑ r : Fin (Nr i),
        ∑ c : Fin (Nt j), (star ((ch.H i j * ΔG j) r c) *
          expSumWeightedExpectation L (fun k ↦ star (dVec k j c)) σSq r v₀ nVec).re := by
    ext nVec
    rw [expSumLogbDerivCLM_apply,
      show -(2 * Real.logb 2 (Real.exp 1) / σSq) = -(2 * (Real.logb 2 (Real.exp 1) / σSq)) by
        ring]
    congr 1
    let S := ∑ k : ι, Real.exp (-complexNormSq (L k v₀ + nVec) / σSq)
    have hL : ∀ k : ι, L k Δv = ∑ j : Fin K, (ch.H i j * ΔG j) *ᵥ dVec k j := fun k ↦ by
      rw [show L k Δv = ∑ j, (ch.H i j * precoderEquiv K Nt ((precoderEquiv K Nt).symm ΔG) j) *ᵥ
        dVec k j from rfl]
      simp_rw [LinearEquiv.apply_symm_apply]
    have hterm : ∀ k : ι,
        (∑ r : Fin (Nr i), (star ((L k v₀ + nVec) r) * L k Δv r).re) =
        ∑ j : Fin K, ∑ r : Fin (Nr i), ∑ c : Fin (Nt j),
          (star ((ch.H i j * ΔG j) r c) * ((L k v₀ + nVec) r * star (dVec k j c))).re :=
      fun k ↦ by
        rw [hL k]; simp_rw [Finset.sum_apply, Finset.mul_sum, Complex.re_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ re_star_mulVec_eq_sum _ _ _
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [expSumWeightedExpectation, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hre : ∀ (a : ℝ) (w z : ℂ), a * (w * z).re = (w * ((a : ℂ) * z)).re := fun a w z ↦ by
      rw [mul_left_comm, Complex.re_ofReal_mul]
    rw [← mul_assoc, hre, show (S⁻¹ : ℝ) * Real.exp (-complexNormSq (L k v₀ + nVec) / σSq) =
        Real.exp (-complexNormSq (L k v₀ + nVec) / σSq) * S⁻¹ from mul_comm _ _]
    congr 2; dsimp only [S]; push_cast; ring
  rw [hfun, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
      hint j r c, frobeniusGradCLM_apply]
  have hlhs : ∀ j : Fin K,
      ((((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) • ((ch.H i j)ᴴ * Matrix.of fun r c ↦
        ∫ nVec, expSumWeightedExpectation L (fun k ↦ star (dVec k j c)) σSq r v₀ nVec
          ∂noiseMeasure (Nr i) σSq))ᴴ * ΔG j).trace.re =
        (Real.logb 2 (Real.exp 1) / σSq) * ∑ r : Fin (Nr i), ∑ c : Fin (Nt j),
          (star ((ch.H i j * ΔG j) r c) *
            ∫ nVec, expSumWeightedExpectation L (fun k ↦ star (dVec k j c)) σSq r v₀ nVec
              ∂noiseMeasure (Nr i) σSq).re := fun j ↦ by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, re_trace_conjTranspose_mul_eq_sum]
    rfl
  rw [Finset.sum_congr rfl fun j _ ↦ hlhs j, ← Finset.mul_sum, ← mul_assoc, ← neg_mul, neg_neg]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
    hint j r c]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun c _ ↦ hint j r c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc := integrable_expSumWeightedExpectation L (fun k ↦ star (dVec k j c)) hσ r v₀
  change _ = (∫ nVec, RCLike.re (star ((ch.H i j * ΔG j) r c) *
    expSumWeightedExpectation L (fun k ↦ star (dVec k j c)) σSq r v₀ nVec)
    ∂noiseMeasure (Nr i) σSq)
  rw [integral_re (hc.const_mul _), integral_const_mul]; rfl

private noncomputable def gradTerm1 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i : Fin K) (m : fc.JointIdx) :
    PrecoderProfile K Nt := fun j ↦
  ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) • ((ch.H i j)ᴴ * Matrix.of fun r c ↦
    ∫ nVec, expSumWeightedExpectation (linErrH1 ch fc i m)
      (fun n ↦ star (fc.diffVec j (m j) (n j) c)) σSq r ((precoderEquiv K Nt).symm G) nVec
      ∂noiseMeasure (Nr i) σSq)

private noncomputable def gradTerm2 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (i : Fin K) (mRest : fc.InterfIdx i) :
    PrecoderProfile K Nt := fun j ↦
  ((Real.logb 2 (Real.exp 1) / σSq : ℝ) : ℂ) • ((ch.H i j)ᴴ * Matrix.of fun r c ↦
    ∫ nVec, expSumWeightedExpectation (linErrH2 ch fc i mRest)
      (fun nRest ↦ star (diffVec2 fc i mRest nRest j c)) σSq r ((precoderEquiv K Nt).symm G) nVec
      ∂noiseMeasure (Nr i) σSq)

private theorem hasFDerivAt_finiteUserRate_space {σSq : ℝ} (hσ : 0 < σSq)
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt)
    (i : Fin K) :
    HasFDerivAt (fun v : PrecoderSpace K Nt ↦ finiteUserRate ch fc (precoderEquiv K Nt v) σSq i)
      ((frobeniusGradCLM (fun j ↦ finiteUserRateGrad ch fc G σSq i j)).comp
        (precoderFwdCLM K Nt)) ((precoderEquiv K Nt).symm G) := by
  let v₀ := (precoderEquiv K Nt).symm G
  let c1 : ℝ := 1 / ∏ t : Fin K, (fc.M t : ℝ)
  let c2 : ℝ := 1 / ∏ t ∈ Finset.univ.erase i, (fc.M t : ℝ)
  have h1 : ∀ m : fc.JointIdx, HasFDerivAt
        (fun v ↦ ∫ nVec, Real.logb 2 (finiteH1 ch fc (precoderEquiv K Nt v) σSq i m nVec)
          ∂noiseMeasure (Nr i) σSq)
        (∫ nVec, expSumLogbDerivCLM (linErrH1 ch fc i m) σSq nVec v₀ ∂noiseMeasure (Nr i) σSq)
        v₀ := fun m ↦ by
    rw [show (fun v ↦ ∫ nVec, Real.logb 2 (finiteH1 ch fc (precoderEquiv K Nt v) σSq i m nVec)
        ∂noiseMeasure (Nr i) σSq) = fun v ↦ ∫ nVec, Real.logb 2 (∑ n, Real.exp (-complexNormSq
          (linErrH1 ch fc i m n v + nVec) / σSq)) ∂noiseMeasure (Nr i) σSq from funext fun v ↦
      congr_arg (integral (noiseMeasure (Nr i) σSq)) (funext fun nVec ↦ by rw [finiteH1_def]; rfl)]
    refine hasFDerivAt_integral_logb_expSum (linErrH1 ch fc i m) hσ v₀ ?_
    have hint := integrable_logb_finiteH1 ch fc G hσ i m
    rw [show G = precoderEquiv K Nt v₀ from (LinearEquiv.apply_symm_apply _ G).symm] at hint
    exact hint.congr (ae_of_all _ fun _ ↦ by dsimp only; rw [finiteH1_def]; rfl)
  have h2 : ∀ mRest : fc.InterfIdx i, HasFDerivAt
        (fun v ↦ ∫ nVec, Real.logb 2 (finiteH2 ch fc (precoderEquiv K Nt v) σSq i mRest nVec)
          ∂noiseMeasure (Nr i) σSq)
        (∫ nVec, expSumLogbDerivCLM (linErrH2 ch fc i mRest) σSq nVec v₀ ∂noiseMeasure (Nr i) σSq)
        v₀ := fun mRest ↦ by
    have hfun : (fun v ↦
          ∫ nVec, Real.logb 2 (finiteH2 ch fc (precoderEquiv K Nt v) σSq i mRest nVec)
            ∂noiseMeasure (Nr i) σSq) = fun v ↦ ∫ nVec, Real.logb 2 (∑ nRest, Real.exp
          (-complexNormSq (linErrH2 ch fc i mRest nRest v + nVec) / σSq))
            ∂noiseMeasure (Nr i) σSq := by
      ext v; congr 1; ext nVec; rw [finiteH2_def]; congr 1
      exact Finset.sum_congr rfl fun nRest _ ↦ by rw [linErrH2_apply]
    rw [hfun]
    refine hasFDerivAt_integral_logb_expSum (linErrH2 ch fc i mRest) hσ v₀ ?_
    have hint := integrable_logb_finiteH2 ch fc G hσ i mRest
    rw [show G = precoderEquiv K Nt v₀ from (LinearEquiv.apply_symm_apply _ G).symm] at hint
    exact hint.congr (ae_of_all _ fun _ ↦ by
      dsimp only; rw [finiteH2_def]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [linErrH2_apply])
  have hrate := (((hasFDerivAt_const (Real.logb 2 (fc.M i)) v₀).add
    ((HasFDerivAt.fun_sum fun mRest (_ : mRest ∈ Finset.univ) ↦ h2 mRest).const_mul c2)).sub
    ((HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ h1 m).const_mul c1)).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ (finiteUserRate_eq_sub_add ch fc (precoderEquiv K Nt v) hσ i))
  refine hrate.congr_fderiv ?_
  ext Δv; let ΔG := precoderEquiv K Nt Δv
  have hΔv : Δv = (precoderEquiv K Nt).symm ΔG := (LinearEquiv.symm_apply_apply _ Δv).symm
  have hgm1 : ∀ m, frobeniusGradCLM (gradTerm1 ch fc G σSq i m) ΔG = -((∫ nVec,
      expSumLogbDerivCLM (linErrH1 ch fc i m) σSq nVec v₀ ∂noiseMeasure (Nr i) σSq) Δv) :=
    fun m ↦ by rw [hΔv]; exact frobeniusGradCLM_linErrMap_eq ch _ hσ G ΔG i
  have hgm2 : ∀ mRest, frobeniusGradCLM (gradTerm2 ch fc G σSq i mRest) ΔG = -((∫ nVec,
      expSumLogbDerivCLM (linErrH2 ch fc i mRest) σSq nVec v₀ ∂noiseMeasure (Nr i) σSq) Δv) :=
    fun mRest ↦ by rw [hΔv]; exact frobeniusGradCLM_linErrMap_eq ch _ hσ G ΔG i
  have hgrad_eq : (fun j ↦ finiteUserRateGrad ch fc G σSq i j) =
      (c1 • ∑ m : fc.JointIdx, gradTerm1 ch fc G σSq i m) -
        (c2 • ∑ mRest : fc.InterfIdx i, gradTerm2 ch fc G σSq i mRest) := by
    ext j r c
    by_cases hij : j = i
    · subst hij
      simp only [gradTerm1, gradTerm2, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
        smul_eq_mul, finiteUserRateGrad_def, diffVec2, ↓reduceIte, ↓reduceDIte, Pi.zero_apply,
        star_zero, expSumWeightedExpectation, mul_zero, Finset.sum_const_zero, integral_zero,
        smul_zero, sub_zero, finiteT1_apply_eq_expectation]
      simp only [c1, Algebra.smul_def, Complex.coe_algebraMap, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    · have hd2 : ∀ mRest nRest, diffVec2 fc i mRest nRest j c =
          fc.diffVec j (mRest ⟨j, hij⟩) (nRest ⟨j, hij⟩) c := fun _ _ ↦ by simp [diffVec2, hij]
      rw [finiteUserRateGrad_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hij)]
      simp only [gradTerm1, gradTerm2, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
        smul_eq_mul]
      simp_rw [hd2, finiteT1_apply_eq_expectation, finiteT2_apply_eq_expectation ch fc G σSq hij]
      simp only [c1, c2, Algebra.smul_def, Complex.coe_algebraMap, Finset.mul_sum, mul_sub]
      congr 1 <;> rw [Finset.sum_comm] <;>
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  simp only [sub_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, zero_add]
  change _ = frobeniusGradCLM (fun j ↦ finiteUserRateGrad ch fc G σSq i j) (precoderFwdCLM K Nt Δv)
  rw [precoderFwdCLM_apply]
  change _ = frobeniusGradCLM (fun j ↦ finiteUserRateGrad ch fc G σSq i j) ΔG
  rw [hgrad_eq, frobeniusGradCLM_sub, frobeniusGradCLM_smul, frobeniusGradCLM_smul,
    frobeniusGradCLM_sum, frobeniusGradCLM_sum]
  simp_rw [hgm1, hgm2, Finset.sum_neg_distrib, mul_neg]; ring

/-- Fréchet derivative of a single user's finite-alphabet rate `X ↦ finiteUserRate ch fc X σSq i`
on `PrecoderProfile K Nt`. -/
theorem hasFDerivAt_finiteUserRate {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (i : Fin K) :
    HasFDerivAt (fun X : PrecoderProfile K Nt ↦ finiteUserRate ch fc X σSq i)
      (frobeniusGradCLM (fun j ↦ finiteUserRateGrad ch fc G σSq i j)) G :=
  (hasFDerivAt_comp_precoderSymm (A := fun j ↦ finiteUserRateGrad ch fc G σSq i j)
    (hasFDerivAt_finiteUserRate_space hσ ch fc G i) fun Δv ↦ by
      rw [ContinuousLinearMap.comp_apply, precoderFwdCLM_apply]).congr_of_eventuallyEq
    (Eventually.of_forall fun X ↦ by simp)

/-- Fréchet derivative of the finite-alphabet weighted sum-rate `X ↦ finiteWSR ch fc μ X σSq`
on `PrecoderProfile K Nt`. -/
theorem hasFDerivAt_finiteWSR {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) :
    HasFDerivAt (fun X : PrecoderProfile K Nt ↦ finiteWSR ch fc μ X σSq)
      (frobeniusGradCLM (finiteWSRGrad ch fc μ G σSq)) G := by
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hasFDerivAt_finiteUserRate_space hσ ch fc G i).const_mul (μ i)
  refine (hasFDerivAt_comp_precoderSymm (A := finiteWSRGrad ch fc μ G σSq) hsum fun Δv ↦ ?_
    ).congr_of_eventuallyEq (Eventually.of_forall fun X ↦ by
      simp [finiteWSR_def])
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    precoderFwdCLM_apply, smul_eq_mul, frobeniusGradCLM_apply, finiteWSRGrad_eq_sum]
  simp_rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ((μ i : ℂ) • finiteUserRateGrad ch fc G σSq i j)ᴴ =
      (μ i : ℂ) • (finiteUserRateGrad ch fc G σSq i j)ᴴ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal],
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; ring

/-- Continuous real differentiability (`ContDiff ℝ 1`) of `X ↦ finiteWSR ch fc μ X σSq`. -/
theorem contDiff_one_finiteWSR {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) :
    ContDiff ℝ 1 (fun X : PrecoderProfile K Nt ↦ finiteWSR ch fc μ X σSq) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun X ↦ (hasFDerivAt_finiteWSR hσ ch fc μ X).differentiableAt, ?_⟩
  have heq : fderiv ℝ (fun X : PrecoderProfile K Nt ↦ finiteWSR ch fc μ X σSq) =
      fun X ↦ frobeniusGradCLM (finiteWSRGrad ch fc μ X σSq) :=
    funext fun X ↦ (hasFDerivAt_finiteWSR hσ ch fc μ X).fderiv
  have hcont : Continuous (fun X : PrecoderProfile K Nt ↦
      frobeniusGradCLM (finiteWSRGrad ch fc μ X σSq)) :=
    continuous_frobeniusGradCLM.comp (continuous_finiteWSRGrad hσ ch fc μ)
  convert hcont using 1 <;> first | rfl | exact heq_of_eq heq

/-- Conjugate Wirtinger derivative of the finite-alphabet weighted sum-rate along any direction
`ΔG : PrecoderProfile K Nt`. -/
theorem conjWirtingerDeriv_finiteWSR {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) (G ΔG : PrecoderProfile K Nt) :
    TauCeti.conjWirtingerDeriv
        (fun X : PrecoderProfile K Nt ↦ (finiteWSR ch fc μ X σSq : ℂ)) G ΔG =
      ∑ j : Fin K, ((ΔG j)ᴴ * finiteWSRGrad ch fc μ G σSq j).trace :=
  conjWirtingerDeriv_of_hasFDerivAt_frobeniusGrad (hasFDerivAt_finiteWSR hσ ch fc μ G)

/-- Entrywise conjugate Wirtinger derivative
`\frac{\partial R_{\mathrm{wsum,finite}}}{\partial (\mathbf{G}_j^*)_{r,c}}` in direction
`Pi.single j (Matrix.single r c 1)`. -/
theorem conjWirtingerDeriv_finiteWSR_single {σSq : ℝ} (hσ : 0 < σSq)
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ)
    (G : PrecoderProfile K Nt) (j : Fin K) (r c : Fin (Nt j)) :
    TauCeti.conjWirtingerDeriv
        (fun X : PrecoderProfile K Nt ↦ (finiteWSR ch fc μ X σSq : ℂ)) G
        (Pi.single j (Matrix.single r c 1)) =
      finiteWSRGrad ch fc μ G σSq j r c :=
  conjWirtingerDeriv_single_of_hasFDerivAt_frobeniusGrad
    (hasFDerivAt_finiteWSR hσ ch fc μ G) j r c

end NormedRateCalculus

end RateCalculus

end Papers.arxiv_1307_4815
