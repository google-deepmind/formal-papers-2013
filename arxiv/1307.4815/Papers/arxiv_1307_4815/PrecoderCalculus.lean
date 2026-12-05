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

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_1307_4815.AchievableRate
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# Matrix Frobenius Calculus, Wirtinger Bridge, and Gaussian WSR Gradient

This module develops the real-Hilbert-space and matrix Frobenius calculus on `PrecoderProfile`,
the conjugate Wirtinger gradient bridge via `TauCeti.conjWirtingerDeriv`, and the exact
Gaussian-input weighted sum-rate (WSR) Wirtinger gradient from Yongpeng
Wu, Chengshan Xiao, Xiqi Gao, John D. Matyjas, and Zhi Ding, *Linear Precoder Design for MIMO
Interference Channels with Finite-Alphabet Signaling*, `arXiv:1307.4815v1`, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_1307_4815.PrecoderCoord`, `Papers.arxiv_1307_4815.PrecoderSpace`,
  `Papers.arxiv_1307_4815.precoderEquiv`: canonical real Euclidean Hilbert space
  `EuclideanSpace ℝ (PrecoderCoord K Nt)` isometrically isomorphic to `PrecoderProfile K Nt` under
  the Frobenius real inner product.
- `Papers.arxiv_1307_4815.precoderSymmCLM`, `Papers.arxiv_1307_4815.precoderFwdCLM`,
  `Papers.arxiv_1307_4815.frobeniusGradCLM`: continuous linear equivalences and the Frobenius
  gradient functional `ΔG ↦ 2 * ∑ j, ((A j)ᴴ * ΔG j).trace.re`, together with injectivity and
  evaluation lemmas.
- `Papers.arxiv_1307_4815.hasFDerivAt_frobeniusNormSq`,
  `Papers.arxiv_1307_4815.contDiff_frobeniusNormSq`: Fréchet differentiability and smoothness of
  the per-user transmit power functional `G ↦ frobeniusNormSq (G j)`.
- `Papers.arxiv_1307_4815.conjWirtingerDeriv_of_isLittleO_complexToReal`,
  `Papers.arxiv_1307_4815.conjWirtingerDeriv_of_hasFDerivAt_frobeniusGrad`: bridge from real
  Fréchet derivatives represented by `frobeniusGradCLM` to `TauCeti.conjWirtingerDeriv`.
- `Papers.arxiv_1307_4815.gaussianCovOn`, `Papers.arxiv_1307_4815.posDef_gaussianTotalCov`,
  `Papers.arxiv_1307_4815.posDef_gaussianInterfCov`,
  `Papers.arxiv_1307_4815.hasFDerivAt_gaussianWSR`,
  `Papers.arxiv_1307_4815.conjWirtingerDeriv_gaussianWSR`,
  `Papers.arxiv_1307_4815.conjWirtingerDeriv_gaussianWSR_single`: positive definiteness of the
  Gaussian covariance matrices and exact Wirtinger gradient formula matching `gaussianWSRGrad`.

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section II, `\label{eqn:gradient}`:
  `posDef_gaussianTotalCov`, `posDef_gaussianInterfCov`, `hasFDerivAt_gaussianWSR`,
  `conjWirtingerDeriv_gaussianWSR`, `conjWirtingerDeriv_gaussianWSR_single`.
- Section III-C and Appendix F: Frobenius Hilbert bridge and
  conjugate Wirtinger gradient machinery shared across Gaussian and finite-alphabet optimization.
-/

public section

open Filter MeasureTheory Real Matrix TauCeti
open scoped BigOperators Matrix ComplexOrder Topology ContDiff InnerProductSpace

namespace Papers.arxiv_1307_4815

/-! ### 1. Matrix Frobenius Calculus and EuclideanSpace Hilbert Bridge -/

section MatrixCalculus

/-- Continuity of a finite sum of continuous functions indexed by a `Finset`. -/
theorem continuous_finset_sum' {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

private theorem norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private theorem re_star_mul_eq (a b : ℂ) : (star a * b).re = a.re * b.re + a.im * b.im := by
  simp [Complex.mul_re]

private theorem frobeniusNormSq_eq_sum_re_im {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (A : Matrix ρ κ ℂ) :
    frobeniusNormSq A = ∑ r : ρ, ∑ c : κ, ((A r c).re ^ 2 + (A r c).im ^ 2) := by
  simp_rw [frobeniusNormSq_def, norm_sq_eq_re_sq_add_im_sq]

/-- Index set for the real coordinates `(j, r, c, part)` of a precoder profile
`PrecoderProfile K Nt`, where `part = 0` denotes the real part and `part = 1` is imaginary. -/
abbrev PrecoderCoord (K : ℕ) (Nt : Fin K → ℕ) : Type :=
  Σ j : Fin K, Fin (Nt j) × Fin (Nt j) × Fin 2

/-- Real Euclidean Hilbert space `EuclideanSpace ℝ (PrecoderCoord K Nt)` isometrically isomorphic
to `PrecoderProfile K Nt` with the Frobenius real inner product. -/
abbrev PrecoderSpace (K : ℕ) (Nt : Fin K → ℕ) : Type :=
  EuclideanSpace ℝ (PrecoderCoord K Nt)

/-- Canonical `ℝ`-linear equivalence `PrecoderSpace K Nt ≃ₗ[ℝ] PrecoderProfile K Nt`. -/
noncomputable def precoderEquiv (K : ℕ) (Nt : Fin K → ℕ) :
    PrecoderSpace K Nt ≃ₗ[ℝ] PrecoderProfile K Nt where
  toFun v j := Matrix.of fun r c ↦ ⟨v ⟨j, r, c, 0⟩, v ⟨j, r, c, 1⟩⟩
  invFun G := WithLp.toLp 2 fun p ↦
    if p.2.2.2 = 0 then (G p.1 p.2.1 p.2.2.1).re else (G p.1 p.2.1 p.2.2.1).im
  left_inv v := by ext ⟨j, r, c, p⟩; fin_cases p <;> rfl
  right_inv G := by ext j r c; simp
  map_add' u v := by ext j r c; apply Complex.ext <;> simp
  map_smul' a u := by ext j r c; apply Complex.ext <;> simp [Algebra.smul_def]

@[simp]
theorem precoderEquiv_apply {K : ℕ} {Nt : Fin K → ℕ} (v : PrecoderSpace K Nt) (j : Fin K)
    (r c : Fin (Nt j)) :
    precoderEquiv K Nt v j r c = ⟨v ⟨j, r, c, 0⟩, v ⟨j, r, c, 1⟩⟩ := by rfl

@[simp]
theorem precoderEquiv_symm_apply_zero {K : ℕ} {Nt : Fin K → ℕ} (G : PrecoderProfile K Nt)
    (j : Fin K) (r c : Fin (Nt j)) :
    (precoderEquiv K Nt).symm G ⟨j, r, c, 0⟩ = (G j r c).re := by rfl

@[simp]
theorem precoderEquiv_symm_apply_one {K : ℕ} {Nt : Fin K → ℕ} (G : PrecoderProfile K Nt)
    (j : Fin K) (r c : Fin (Nt j)) :
    (precoderEquiv K Nt).symm G ⟨j, r, c, 1⟩ = (G j r c).im := by rfl

/-- Real inner product on `PrecoderSpace K Nt` equals the real Frobenius inner product on
`PrecoderProfile K Nt`. -/
theorem inner_precoderEquiv {K : ℕ} {Nt : Fin K → ℕ} (u v : PrecoderSpace K Nt) :
    ⟪u, v⟫_ℝ =
      ∑ j : Fin K, ((precoderEquiv K Nt u j)ᴴ * precoderEquiv K Nt v j).trace.re := by
  rw [PiLp.inner_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, precoderEquiv_apply]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Squared Euclidean norm on `PrecoderSpace K Nt` equals the total squared Frobenius norm. -/
theorem norm_sq_precoderEquiv {K : ℕ} {Nt : Fin K → ℕ} (v : PrecoderSpace K Nt) :
    ‖v‖ ^ 2 = ∑ j : Fin K, frobeniusNormSq (precoderEquiv K Nt v j) := by
  rw [← real_inner_self_eq_norm_sq, inner_precoderEquiv]
  exact Finset.sum_congr rfl fun j _ ↦ (frobeniusNormSq_eq_re_trace_conjTranspose_mul _).symm

section NormedPrecoder

open scoped Matrix.Norms.Elementwise

private theorem norm_precoderEquiv_symm_le {K : ℕ} {Nt : Fin K → ℕ} (G : PrecoderProfile K Nt) :
    ‖(precoderEquiv K Nt).symm G‖ ≤ Real.sqrt (∑ j : Fin K, (Nt j : ℝ) ^ 2) * ‖G‖ := by
  have hsq : ‖(precoderEquiv K Nt).symm G‖ ^ 2 ≤ (∑ j : Fin K, (Nt j : ℝ) ^ 2) * ‖G‖ ^ 2 := by
    rw [norm_sq_precoderEquiv, LinearEquiv.apply_symm_apply, Finset.sum_mul]
    simp_rw [frobeniusNormSq_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc ∑ r : Fin (Nt j), ∑ c : Fin (Nt j), ‖G j r c‖ ^ 2
        ≤ ∑ _r : Fin (Nt j), ∑ _c : Fin (Nt j), ‖G‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
            sq_le_sq' (by linarith [norm_nonneg (G j r c), norm_nonneg G])
              ((Matrix.norm_apply_le_norm (G j)).trans (norm_le_pi_norm G j))
      _ = (Nt j : ℝ) ^ 2 * ‖G‖ ^ 2 := by simp [sq]; ring
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hrt

/-- Continuous real-linear map `(precoderEquiv K Nt).symm` from `PrecoderProfile K Nt` to
`PrecoderSpace K Nt`. -/
noncomputable def precoderSymmCLM (K : ℕ) (Nt : Fin K → ℕ) :
    PrecoderProfile K Nt →L[ℝ] PrecoderSpace K Nt :=
  ((precoderEquiv K Nt).symm.toLinearMap).mkContinuous
    (Real.sqrt (∑ j : Fin K, (Nt j : ℝ) ^ 2)) norm_precoderEquiv_symm_le

@[simp]
theorem precoderSymmCLM_apply {K : ℕ} {Nt : Fin K → ℕ} (G : PrecoderProfile K Nt) :
    precoderSymmCLM K Nt G = (precoderEquiv K Nt).symm G := by rfl

private theorem norm_precoderEquiv_le {K : ℕ} {Nt : Fin K → ℕ} (v : PrecoderSpace K Nt) :
    ‖precoderEquiv K Nt v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j ↦
    (Matrix.norm_le_iff (norm_nonneg v)).mpr fun r c ↦ ?_
  have h1 : ‖precoderEquiv K Nt v j r c‖ ^ 2 ≤ frobeniusNormSq (precoderEquiv K Nt v j) := by
    rw [frobeniusNormSq_def]
    exact (Finset.single_le_sum (fun c' _ ↦ sq_nonneg ‖precoderEquiv K Nt v j r c'‖)
      (Finset.mem_univ c)).trans (Finset.single_le_sum
        (fun r' _ ↦ Finset.sum_nonneg fun c' _ ↦ sq_nonneg ‖precoderEquiv K Nt v j r' c'‖)
        (Finset.mem_univ r))
  have hle : ‖precoderEquiv K Nt v j r c‖ ^ 2 ≤ ‖v‖ ^ 2 := h1.trans <|
    (Finset.single_le_sum (fun _ _ ↦ frobeniusNormSq_nonneg _) (Finset.mem_univ j)).trans_eq
      (norm_sq_precoderEquiv v).symm
  nlinarith [norm_nonneg (precoderEquiv K Nt v j r c), norm_nonneg v]

/-- Continuous real-linear map `precoderEquiv K Nt` from `PrecoderSpace K Nt` to
`PrecoderProfile K Nt`. -/
noncomputable def precoderFwdCLM (K : ℕ) (Nt : Fin K → ℕ) :
    PrecoderSpace K Nt →L[ℝ] PrecoderProfile K Nt :=
  ((precoderEquiv K Nt).toLinearMap).mkContinuous 1 fun v ↦ by simpa using norm_precoderEquiv_le v

@[simp]
theorem precoderFwdCLM_apply {K : ℕ} {Nt : Fin K → ℕ} (v : PrecoderSpace K Nt) :
    precoderFwdCLM K Nt v = precoderEquiv K Nt v := by rfl

/-- Continuity of `precoderEquiv K Nt`. -/
theorem continuous_precoderEquiv {K : ℕ} {Nt : Fin K → ℕ} : Continuous (precoderEquiv K Nt) :=
  (precoderFwdCLM K Nt).continuous

/-- Continuity of `(precoderEquiv K Nt).symm`. -/
theorem continuous_precoderEquiv_symm {K : ℕ} {Nt : Fin K → ℕ} :
    Continuous (precoderEquiv K Nt).symm :=
  (precoderSymmCLM K Nt).continuous

/-- Continuous real-linear functional induced by a precoder gradient profile `A`,
`ΔG ↦ 2 * ∑ j, ((A j)ᴴ * ΔG j).trace.re`. -/
noncomputable def frobeniusGradCLM {K : ℕ} {Nt : Fin K → ℕ}
    (A : PrecoderProfile K Nt) : PrecoderProfile K Nt →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ΔG ↦ 2 * ∑ j : Fin K, ((A j)ᴴ * ΔG j).trace.re
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, Matrix.trace_add, Complex.add_re,
          Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply]
        have hsmul : ∀ j : Fin K, ((A j)ᴴ * (c • x j)).trace.re =
            c * ((A j)ᴴ * x j).trace.re := fun j ↦ by
          have hmat : c • x j = (c : ℂ) • x j := by ext r c'; simp [Algebra.smul_def]
          rw [hmat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        simp_rw [hsmul, ← Finset.mul_sum]; ring }
    (2 * ∑ j : Fin K, ∑ r : Fin (Nt j), ∑ c : Fin (Nt j), ‖A j r c‖) fun ΔG ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hle : ∀ j : Fin K, |((A j)ᴴ * ΔG j).trace.re| ≤
          (∑ r : Fin (Nt j), ∑ c : Fin (Nt j), ‖A j r c‖) * ‖ΔG‖ := fun j ↦ by
        rw [Matrix.trace, Complex.re_sum]
        have hc_le : ∀ c : Fin (Nt j), |(((A j)ᴴ * ΔG j).diag c).re| ≤
            (∑ r : Fin (Nt j), ‖A j r c‖) * ‖ΔG‖ := fun c ↦ by
          simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum, re_star_mul_eq]
          have hr_le : ∀ r : Fin (Nt j),
              |(A j r c).re * (ΔG j r c).re + (A j r c).im * (ΔG j r c).im| ≤
                ‖A j r c‖ * ‖ΔG‖ := fun r ↦ by
            have hre_le : |(A j r c).re * (ΔG j r c).re + (A j r c).im * (ΔG j r c).im| ≤
                ‖A j r c‖ * ‖ΔG j r c‖ := by
              rw [← re_star_mul_eq]; exact (Complex.abs_re_le_norm _).trans_eq (by simp)
            exact hre_le.trans (mul_le_mul_of_nonneg_left
              ((Matrix.norm_apply_le_norm (ΔG j)).trans (norm_le_pi_norm ΔG j)) (norm_nonneg _))
          exact (Finset.abs_sum_le_sum_abs _ _).trans <|
            (Finset.sum_le_sum fun r _ ↦ hr_le r).trans_eq (Finset.sum_mul ..).symm
        exact (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun c _ ↦ hc_le c).trans_eq
            (by rw [← Finset.sum_mul, Finset.sum_comm])
      calc 2 * |∑ j : Fin K, ((A j)ᴴ * ΔG j).trace.re|
          ≤ 2 * ∑ j : Fin K, |((A j)ᴴ * ΔG j).trace.re| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ 2 * ∑ j : Fin K, (∑ r : Fin (Nt j), ∑ c : Fin (Nt j), ‖A j r c‖) * ‖ΔG‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hle j) (by norm_num)
        _ = (2 * ∑ j : Fin K, ∑ r : Fin (Nt j), ∑ c : Fin (Nt j), ‖A j r c‖) * ‖ΔG‖ := by
            rw [← Finset.sum_mul, mul_assoc]

theorem frobeniusGradCLM_apply {K : ℕ} {Nt : Fin K → ℕ} (A ΔG : PrecoderProfile K Nt) :
    frobeniusGradCLM A ΔG = 2 * ∑ j : Fin K, ((A j)ᴴ * ΔG j).trace.re := by rfl

private noncomputable def frobeniusGradLM (K : ℕ) (Nt : Fin K → ℕ) :
    PrecoderProfile K Nt →ₗ[ℝ] (PrecoderProfile K Nt →L[ℝ] ℝ) where
  toFun := frobeniusGradCLM
  map_add' A B := by
    ext ΔG
    simp only [frobeniusGradCLM_apply, add_apply, Pi.add_apply,
      Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
      Finset.sum_add_distrib, mul_add]
  map_smul' c A := by
    ext ΔG
    simp only [frobeniusGradCLM_apply, RingHom.id_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    have h : ∀ j : Fin K, ((c • A j)ᴴ * ΔG j).trace.re = c * ((A j)ᴴ * ΔG j).trace.re :=
      fun j ↦ by
        rw [show c • A j = (c : ℂ) • A j by ext r c'; simp [Algebra.smul_def],
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    simp_rw [h, ← Finset.mul_sum]; ring

theorem frobeniusGradCLM_add {K : ℕ} {Nt : Fin K → ℕ} (A B ΔG : PrecoderProfile K Nt) :
    frobeniusGradCLM (A + B) ΔG = frobeniusGradCLM A ΔG + frobeniusGradCLM B ΔG :=
  congr_arg (fun L : PrecoderProfile K Nt →L[ℝ] ℝ ↦ L ΔG) ((frobeniusGradLM K Nt).map_add A B)

theorem frobeniusGradCLM_smul {K : ℕ} {Nt : Fin K → ℕ} (c : ℝ) (A ΔG : PrecoderProfile K Nt) :
    frobeniusGradCLM (c • A) ΔG = c * frobeniusGradCLM A ΔG :=
  congr_arg (fun L : PrecoderProfile K Nt →L[ℝ] ℝ ↦ L ΔG) ((frobeniusGradLM K Nt).map_smul c A)

theorem frobeniusGradCLM_sub {K : ℕ} {Nt : Fin K → ℕ} (A B ΔG : PrecoderProfile K Nt) :
    frobeniusGradCLM (A - B) ΔG = frobeniusGradCLM A ΔG - frobeniusGradCLM B ΔG :=
  congr_arg (fun L : PrecoderProfile K Nt →L[ℝ] ℝ ↦ L ΔG) ((frobeniusGradLM K Nt).map_sub A B)

theorem frobeniusGradCLM_sum {K : ℕ} {Nt : Fin K → ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → PrecoderProfile K Nt) (ΔG : PrecoderProfile K Nt) :
    frobeniusGradCLM (∑ k ∈ s, A k) ΔG = ∑ k ∈ s, frobeniusGradCLM (A k) ΔG := by
  classical
  have h := congr_arg (fun L : PrecoderProfile K Nt →L[ℝ] ℝ ↦ L ΔG)
    (map_sum (frobeniusGradLM K Nt) A s)
  rw [sum_apply] at h; exact h

theorem continuous_frobeniusGradCLM {K : ℕ} {Nt : Fin K → ℕ} :
    Continuous (frobeniusGradCLM : PrecoderProfile K Nt → PrecoderProfile K Nt →L[ℝ] ℝ) :=
  LinearMap.continuous_of_finiteDimensional (frobeniusGradLM K Nt)

theorem frobeniusGradCLM_eval_single {K : ℕ} {Nt : Fin K → ℕ} (A : PrecoderProfile K Nt)
    (j : Fin K) (M : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ) :
    frobeniusGradCLM A (Pi.single j M) = 2 * ((A j)ᴴ * M).trace.re := by
  classical
  rw [frobeniusGradCLM_apply]; congr 1
  rw [Fintype.sum_eq_single j fun k hk ↦ by simp [hk], Pi.single_eq_same]

theorem frobeniusGradCLM_single_matrix {K : ℕ} {Nt : Fin K → ℕ} (A : PrecoderProfile K Nt)
    (j : Fin K) (r c : Fin (Nt j)) (z : ℂ) :
    frobeniusGradCLM A (Pi.single j (Matrix.single r c z)) = 2 * (star (A j r c) * z).re := by
  classical
  rw [frobeniusGradCLM_eval_single]; congr 1
  rw [Matrix.trace, Complex.re_sum, Finset.sum_eq_single c]
  · simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro c' _ hc'; simp [Matrix.diag_apply, Matrix.mul_apply, hc'.symm]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- Injectivity of `frobeniusGradCLM`: the real Frobenius gradient functional uniquely determines
the complex matrix gradient profile `A`. -/
theorem frobeniusGradCLM_injective {K : ℕ} {Nt : Fin K → ℕ} :
    Function.Injective
      (frobeniusGradCLM : PrecoderProfile K Nt → PrecoderProfile K Nt →L[ℝ] ℝ) := by
  intro A B hAB
  ext j r c
  have h1 := congr_arg (fun L : PrecoderProfile K Nt →L[ℝ] ℝ ↦
    L (Pi.single j (Matrix.single r c (1 : ℂ)))) hAB
  have hI := congr_arg (fun L : PrecoderProfile K Nt →L[ℝ] ℝ ↦
    L (Pi.single j (Matrix.single r c Complex.I))) hAB
  simp only [frobeniusGradCLM_single_matrix, mul_one, Complex.star_def, Complex.conj_re] at h1
  simp only [frobeniusGradCLM_single_matrix, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, neg_neg] at hI
  exact Complex.ext (by linarith) (by linarith)

/-- Transfer a Fréchet derivative from `PrecoderSpace K Nt` to `PrecoderProfile K Nt` via
`precoderSymmCLM`. -/
theorem hasFDerivAt_comp_precoderSymm {K : ℕ} {Nt : Fin K → ℕ}
    {f : PrecoderSpace K Nt → ℝ} {f' : PrecoderSpace K Nt →L[ℝ] ℝ}
    {G A : PrecoderProfile K Nt}
    (hf : HasFDerivAt f f' ((precoderEquiv K Nt).symm G))
    (hf' : ∀ Δv : PrecoderSpace K Nt, f' Δv = frobeniusGradCLM A (precoderEquiv K Nt Δv)) :
    HasFDerivAt (fun x : PrecoderProfile K Nt ↦ f ((precoderEquiv K Nt).symm x))
      (frobeniusGradCLM A) G := by
  refine (HasFDerivAt.comp G hf (precoderSymmCLM K Nt).hasFDerivAt).congr_fderiv ?_
  ext ΔG
  change f' (precoderSymmCLM K Nt ΔG) = frobeniusGradCLM A ΔG
  rw [precoderSymmCLM_apply, hf', LinearEquiv.apply_symm_apply]

private theorem hasFDerivAt_frobeniusNormSq_space {K : ℕ} {Nt : Fin K → ℕ} (j : Fin K)
    (v : PrecoderSpace K Nt) :
    HasFDerivAt (fun x : PrecoderSpace K Nt ↦ frobeniusNormSq (precoderEquiv K Nt x j))
      ((2 : ℝ) •
        (innerSL ℝ ((precoderEquiv K Nt).symm (Pi.single j (precoderEquiv K Nt v j))))) v := by
  have hfun : (fun x : PrecoderSpace K Nt ↦ frobeniusNormSq (precoderEquiv K Nt x j)) =
      fun x ↦ ∑ r : Fin (Nt j), ∑ c : Fin (Nt j),
        (x ⟨j, r, c, 0⟩ ^ 2 + x ⟨j, r, c, 1⟩ ^ 2) := by
    ext x; rw [frobeniusNormSq_eq_sum_re_im]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by simp
  rw [hfun]
  have hsq : ∀ p : PrecoderCoord K Nt, HasFDerivAt (fun x : PrecoderSpace K Nt ↦ x p ^ 2)
      ((2 * v p) • EuclideanSpace.proj (𝕜 := ℝ) p) v := fun p ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) p : PrecoderSpace K Nt →L[ℝ] ℝ).hasFDerivAt
      (x := v)).pow 2).congr_fderiv (by ext Δv; simp [smul_eq_mul])
  refine (HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun c _ ↦
    (hsq ⟨j, r, c, 0⟩).add (hsq ⟨j, r, c, 1⟩)).congr_fderiv ?_
  ext Δv
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_apply, PiLp.inner_apply, coe_innerSL_apply, smul_eq_mul]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single j]
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [precoderEquiv_symm_apply_zero, precoderEquiv_symm_apply_one,
      Pi.single_eq_same, precoderEquiv_apply]
    change 2 * v ⟨j, r, c, 0⟩ * Δv ⟨j, r, c, 0⟩ + 2 * v ⟨j, r, c, 1⟩ * Δv ⟨j, r, c, 1⟩ = _
    ring
  · intro k hk
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hk]

/-- Fréchet derivative of the block Frobenius norm squared `G ↦ frobeniusNormSq (G j)` on
`PrecoderProfile K Nt`. -/
theorem hasFDerivAt_frobeniusNormSq {K : ℕ} {Nt : Fin K → ℕ} (j : Fin K)
    (G : PrecoderProfile K Nt) :
    HasFDerivAt (fun x : PrecoderProfile K Nt ↦ frobeniusNormSq (x j))
      (frobeniusGradCLM (Pi.single j (G j))) G := by
  have hcomp := hasFDerivAt_comp_precoderSymm (A := Pi.single j (G j))
    (hasFDerivAt_frobeniusNormSq_space j ((precoderEquiv K Nt).symm G)) fun Δv ↦ by
      rw [smul_apply, smul_eq_mul, coe_innerSL_apply]; dsimp only
      rw [inner_precoderEquiv, frobeniusGradCLM_apply]; simp only [LinearEquiv.apply_symm_apply]
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp)

/-- Smoothness (`ContDiff ℝ ⊤`, in particular $C^2$) of `G ↦ frobeniusNormSq (G j)`. -/
theorem contDiff_frobeniusNormSq {K : ℕ} {Nt : Fin K → ℕ} (j : Fin K) :
    ContDiff ℝ ⊤ (fun x : PrecoderProfile K Nt ↦ frobeniusNormSq (x j)) := by
  rw [show (fun x : PrecoderProfile K Nt ↦ frobeniusNormSq (x j)) =
      fun x ↦ ∑ r : Fin (Nt j), ∑ c : Fin (Nt j),
        (((precoderSymmCLM K Nt x) ⟨j, r, c, 0⟩) ^ 2 +
          ((precoderSymmCLM K Nt x) ⟨j, r, c, 1⟩) ^ 2) from funext fun x ↦ by
    rw [frobeniusNormSq_eq_sum_re_im]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      simp [precoderSymmCLM_apply]]
  refine ContDiff.sum fun r _ ↦ ContDiff.sum fun c _ ↦ ?_
  have hp : ∀ p : Fin 2, ContDiff ℝ ⊤
      (fun x : PrecoderProfile K Nt ↦ precoderSymmCLM K Nt x ⟨j, r, c, p⟩) := fun p ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) ⟨j, r, c, p⟩ : PrecoderSpace K Nt →L[ℝ] ℝ).comp
      (precoderSymmCLM K Nt)).contDiff
  exact ((hp 0).pow 2).add ((hp 1).pow 2)

end NormedPrecoder

end MatrixCalculus

/-! ### 2. Conjugate Wirtinger Derivative Bridge -/

section WirtingerBridge

/-- Compute `TauCeti.conjWirtingerDeriv g x v` from a continuous `ℝ`-linear map witnessing the
first-order `o(‖h‖)` Taylor remainder at `x`. -/
theorem conjWirtingerDeriv_of_isLittleO_complexToReal {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {g : V → W} {x v : V} (Lfun : V → W) (hadd : ∀ a b, Lfun (a + b) = Lfun a + Lfun b)
    (hsmul : ∀ (c : ℝ) (a : V), Lfun ((c : ℂ) • a) = (c : ℂ) • Lfun a)
    (hcont : Continuous Lfun) (h0 : (fun h : V ↦ g (x + h) - g x - Lfun h) =o[𝓝 0] id) :
    TauCeti.conjWirtingerDeriv g x v =
      (2 : ℂ)⁻¹ • (Lfun v + Complex.I • Lfun (Complex.I • v)) := by
  let L : V →L[ℝ] W := { toFun := Lfun, map_add' := hadd, map_smul' := hsmul, cont := hcont }
  have hc : HasFDerivAt g L x := hasFDerivAt_iff_isLittleO_nhds_zero.mpr h0
  rw [TauCeti.conjWirtingerDeriv_apply, hc.fderiv]; rfl

section NormedWirtinger

open scoped Matrix.Norms.Elementwise

/-- If `f : PrecoderProfile K Nt → ℝ` has Fréchet derivative `frobeniusGradCLM A` at `G`, then
the conjugate Wirtinger derivative of `X ↦ (f X : ℂ)` along `ΔG` is
`∑ k, ((ΔG k)ᴴ * A k).trace`. -/
theorem conjWirtingerDeriv_of_hasFDerivAt_frobeniusGrad {K : ℕ} {Nt : Fin K → ℕ}
    {f : PrecoderProfile K Nt → ℝ} {G A ΔG : PrecoderProfile K Nt}
    (hf : HasFDerivAt f (frobeniusGradCLM A) G) :
    TauCeti.conjWirtingerDeriv (fun X : PrecoderProfile K Nt ↦ (f X : ℂ)) G ΔG =
      ∑ k : Fin K, ((ΔG k)ᴴ * A k).trace := by
  have haux : TauCeti.conjWirtingerDeriv (fun X : PrecoderProfile K Nt ↦ (f X : ℂ)) G ΔG =
      (2 : ℂ)⁻¹ • ((frobeniusGradCLM A ΔG : ℂ) +
        Complex.I • (frobeniusGradCLM A (Complex.I • ΔG) : ℂ)) := by
    refine conjWirtingerDeriv_of_isLittleO_complexToReal
      (fun X ↦ (frobeniusGradCLM A X : ℂ)) (fun a b ↦ by simp) (fun c a ↦ ?_)
      (Complex.continuous_ofReal.comp (frobeniusGradCLM A).continuous)
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp (Complex.ofRealCLM.hasFDerivAt.comp G hf))
    rw [show ((c : ℂ) • a) = c • a by ext j r c'; simp [Algebra.smul_def],
      map_smul, smul_eq_mul, Complex.ofReal_mul, smul_eq_mul]
  rw [haux, frobeniusGradCLM_apply, frobeniusGradCLM_apply]
  have hI : ∀ k : Fin K, ((A k)ᴴ * (Complex.I • ΔG) k).trace.re =
      -(((A k)ᴴ * ΔG k).trace.im) := fun k ↦ by
    rw [Pi.smul_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  rw [show (2 : ℂ)⁻¹ •
      ((2 * ∑ k : Fin K, ((A k)ᴴ * ΔG k).trace.re : ℝ) +
        Complex.I • ((2 * ∑ k : Fin K, ((A k)ᴴ * (Complex.I • ΔG) k).trace.re : ℝ) : ℂ)) =
      ∑ k : Fin K, star (((A k)ᴴ * ΔG k).trace) by
    simp_rw [hI, Finset.sum_neg_distrib, mul_neg]
    apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum]]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]

/-- Entrywise specialization of `conjWirtingerDeriv_of_hasFDerivAt_frobeniusGrad` at the
coordinate direction `Pi.single k (Matrix.single r c 1)`. -/
theorem conjWirtingerDeriv_single_of_hasFDerivAt_frobeniusGrad {K : ℕ} {Nt : Fin K → ℕ}
    {f : PrecoderProfile K Nt → ℝ} {G A : PrecoderProfile K Nt}
    (hf : HasFDerivAt f (frobeniusGradCLM A) G) (k : Fin K) (r c : Fin (Nt k)) :
    TauCeti.conjWirtingerDeriv (fun X : PrecoderProfile K Nt ↦ (f X : ℂ)) G
        (Pi.single k (Matrix.single r c 1)) =
      A k r c := by
  classical
  rw [conjWirtingerDeriv_of_hasFDerivAt_frobeniusGrad hf,
    Fintype.sum_eq_single k fun i hi ↦ by simp [hi], Pi.single_eq_same,
    Matrix.conjTranspose_single, star_one, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro c' _ hc'; simp [Ne.symm hc']
  · intro h; exact absurd (Finset.mem_univ c) h

end NormedWirtinger

end WirtingerBridge

/-! ### 3. Gaussian Covariance Positive Definiteness and Wirtinger Gradient -/

section GaussianCovariance

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Partial received covariance matrix at receiver $j$ contributed by a subset $s$ of
transmitters, $\sigma^2 \mathbf{I}_{N_{r_j}} +
\sum_{i \in s} \mathbf{H}_{ji}\mathbf{G}_i\mathbf{G}_i^H\mathbf{H}_{ji}^H$. -/
def gaussianCovOn (ch : MIMOICChannel K Nt Nr) (j : Fin K) (s : Finset (Fin K))
    (σSq : ℝ) (G : PrecoderProfile K Nt) : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ :=
  noiseCovMatrix (Nr j) σSq +
    ∑ i ∈ s, (ch.H j i * G i) * (ch.H j i * G i)ᴴ

theorem gaussianCovOn_def (ch : MIMOICChannel K Nt Nr) (j : Fin K) (s : Finset (Fin K))
    (σSq : ℝ) (G : PrecoderProfile K Nt) :
    gaussianCovOn ch j s σSq G =
      noiseCovMatrix (Nr j) σSq +
        ∑ i ∈ s, (ch.H j i * G i) * (ch.H j i * G i)ᴴ := by
  rfl

theorem gaussianCovOn_univ (ch : MIMOICChannel K Nt Nr) (j : Fin K) (σSq : ℝ)
    (G : PrecoderProfile K Nt) :
    gaussianCovOn ch j Finset.univ σSq G = gaussianTotalCov ch G σSq j := by
  rw [gaussianCovOn_def, gaussianTotalCov_def]

theorem gaussianCovOn_erase (ch : MIMOICChannel K Nt Nr) (j : Fin K) (σSq : ℝ)
    (G : PrecoderProfile K Nt) :
    gaussianCovOn ch j (Finset.univ.erase j) σSq G = gaussianInterfCov ch G σSq j := by
  rw [gaussianCovOn_def, gaussianInterfCov_def]

/-- Positive definiteness of `gaussianCovOn ch j s σSq G` whenever `0 < σSq`. -/
theorem posDef_gaussianCovOn (ch : MIMOICChannel K Nt Nr) (j : Fin K) (s : Finset (Fin K))
    {σSq : ℝ} (hσ : 0 < σSq) (G : PrecoderProfile K Nt) :
    (gaussianCovOn ch j s σSq G).PosDef := by
  rw [gaussianCovOn_def]
  exact (posDef_noiseCovMatrix hσ).add_posSemidef
    (Matrix.posSemidef_sum s fun i _ ↦ Matrix.posSemidef_self_mul_conjTranspose (ch.H j i * G i))

/-- Positive definiteness of the total Gaussian received covariance matrix `gaussianTotalCov`
whenever `0 < σSq`. -/
theorem posDef_gaussianTotalCov (ch : MIMOICChannel K Nt Nr) {σSq : ℝ} (hσ : 0 < σSq)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    (gaussianTotalCov ch G σSq j).PosDef := by
  rw [← gaussianCovOn_univ]
  exact posDef_gaussianCovOn ch j Finset.univ hσ G

/-- Positive definiteness of the interference-plus-noise Gaussian covariance matrix
`gaussianInterfCov` whenever `0 < σSq`. -/
theorem posDef_gaussianInterfCov (ch : MIMOICChannel K Nt Nr) {σSq : ℝ} (hσ : 0 < σSq)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    (gaussianInterfCov ch G σSq j).PosDef := by
  rw [← gaussianCovOn_erase]
  exact posDef_gaussianCovOn ch j (Finset.univ.erase j) hσ G

end GaussianCovariance

section OperatorDetCalculus

open scoped Matrix.Norms.Operator

private theorem linfty_opNorm_precoderEquiv_le {K : ℕ} {Nt : Fin K → ℕ}
    (v : PrecoderSpace K Nt) (i : Fin K) :
    ‖precoderEquiv K Nt v i‖ ≤ 2 * (Nt i : ℝ) * ‖v‖ := by
  have hentry : ∀ r c : Fin (Nt i), ‖precoderEquiv K Nt v i r c‖₊ ≤ 2 * ‖v‖₊ := fun r c ↦ by
    change ‖precoderEquiv K Nt v i r c‖ ≤ 2 * ‖v‖
    have h1 : ‖precoderEquiv K Nt v i r c‖ ≤
        |(precoderEquiv K Nt v i r c).re| + |(precoderEquiv K Nt v i r c).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    have h0 : |v ⟨i, r, c, 0⟩| ≤ ‖v‖ := PiLp.norm_apply_le v ⟨i, r, c, 0⟩
    have h2 : |v ⟨i, r, c, 1⟩| ≤ ‖v‖ := PiLp.norm_apply_le v ⟨i, r, c, 1⟩
    simp only [precoderEquiv_apply] at h1 ⊢
    linarith
  have hnn : ‖precoderEquiv K Nt v i‖₊ ≤ (Nt i : NNReal) * (2 * ‖v‖₊) := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun r _ ↦ ?_
    calc ∑ c : Fin (Nt i), ‖precoderEquiv K Nt v i r c‖₊
        ≤ ∑ _c : Fin (Nt i), (2 * ‖v‖₊) := Finset.sum_le_sum fun c _ ↦ hentry r c
      _ = (Nt i : NNReal) * (2 * ‖v‖₊) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hr : (‖precoderEquiv K Nt v i‖₊ : ℝ) ≤ ((Nt i : NNReal) * (2 * ‖v‖₊) : NNReal) := hnn
  simpa [mul_assoc, mul_left_comm] using hr

private theorem linfty_opNorm_conjTranspose_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    ‖Mᴴ‖ ≤ (m : ℝ) * ‖M‖ := by
  have hnn : ‖Mᴴ‖₊ ≤ (m : NNReal) * ‖M‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun c _ ↦ ?_
    calc ∑ r : Fin m, ‖Mᴴ c r‖₊
        = ∑ r : Fin m, ‖M r c‖₊ := Finset.sum_congr rfl fun r _ ↦ by
          simp [Matrix.conjTranspose_apply]
      _ ≤ ∑ _r : Fin m, ‖M‖₊ :=
          Finset.sum_le_sum fun r _ ↦ Matrix.nnNorm_apply_le_linfty_opNNNorm M r c
      _ = (m : NNReal) * ‖M‖₊ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hr : (‖Mᴴ‖₊ : ℝ) ≤ ((m : NNReal) * ‖M‖₊ : NNReal) := hnn
  simpa using hr

private theorem hasFDerivAt_mul_conjTranspose_space {K : ℕ} {Nt Nr : Fin K → ℕ}
    (ch : MIMOICChannel K Nt Nr) (j i : Fin K) (v₀ : PrecoderSpace K Nt) :
    ∃ D : PrecoderSpace K Nt →L[ℝ] Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ,
      HasFDerivAt (fun v : PrecoderSpace K Nt ↦
        (ch.H j i * precoderEquiv K Nt v i) * (ch.H j i * precoderEquiv K Nt v i)ᴴ) D v₀ ∧
      ∀ Δv : PrecoderSpace K Nt,
        D Δv = (ch.H j i * precoderEquiv K Nt Δv i) *
            (ch.H j i * precoderEquiv K Nt v₀ i)ᴴ +
          (ch.H j i * precoderEquiv K Nt v₀ i) *
            (ch.H j i * precoderEquiv K Nt Δv i)ᴴ := by
  let L : PrecoderSpace K Nt →L[ℝ] Matrix (Fin (Nr j)) (Fin (Nt i)) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ch.H j i * precoderEquiv K Nt v i
        map_add' := fun x y ↦ by simp [Matrix.mul_add]
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply]
          have hmat : precoderEquiv K Nt (c • x) i = (c : ℂ) • precoderEquiv K Nt x i := by
            rw [map_smul, Pi.smul_apply]; ext r c'; simp [Algebra.smul_def]
          rw [hmat, Matrix.mul_smul]; ext r c'; simp [Algebra.smul_def] }
  let D : PrecoderSpace K Nt →L[ℝ] Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Δv ↦ L Δv * (L v₀)ᴴ + L v₀ * (L Δv)ᴴ
        map_add' := fun x y ↦ by
          simp only [map_add, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
          abel
        map_smul' := fun (c : ℝ) x ↦ by
          have hcL : L (c • x) = (c : ℂ) • L x := by
            rw [map_smul]; ext r c'; simp [Algebra.smul_def]
          simp only [RingHom.id_apply, hcL, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
          ext r c'; simp [Algebra.smul_def] }
  let g : PrecoderSpace K Nt → Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ :=
    fun v ↦ L v * (L v)ᴴ - L v₀ * (L v₀)ᴴ - D (v - v₀)
  have hg_eq : ∀ v, g v = L (v - v₀) * (L (v - v₀))ᴴ := fun v ↦ by
    have hD : D (v - v₀) = L (v - v₀) * (L v₀)ᴴ + L v₀ * (L (v - v₀))ᴴ := rfl
    have hL : L v = L v₀ + L (v - v₀) := by rw [← map_add, add_sub_cancel]
    have hLH : (L v)ᴴ = (L v₀)ᴴ + (L (v - v₀))ᴴ := by rw [hL, Matrix.conjTranspose_add]
    rw [show g v = L v * (L v)ᴴ - L v₀ * (L v₀)ᴴ - D (v - v₀) from rfl, hD, hLH, hL,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  let C1 : ℝ := ‖ch.H j i‖ * (2 * (Nt i : ℝ))
  have hO : g =O[𝓝 v₀] fun v ↦ ‖v - v₀‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((Nr j : ℝ) * C1 * C1) (Eventually.of_forall fun v ↦ ?_)
    rw [hg_eq v, Real.norm_of_nonneg (sq_nonneg _)]
    have hL_le : ‖L (v - v₀)‖ ≤ C1 * ‖v - v₀‖ :=
      (Matrix.linfty_opNorm_mul (ch.H j i) _).trans <|
        (mul_le_mul_of_nonneg_left (linfty_opNorm_precoderEquiv_le (v - v₀) i)
          (norm_nonneg _)).trans_eq (by ring)
    have hLH_le : ‖(L (v - v₀))ᴴ‖ ≤ (Nr j : ℝ) * (C1 * ‖v - v₀‖) :=
      (linfty_opNorm_conjTranspose_le _).trans (mul_le_mul_of_nonneg_left hL_le (by positivity))
    exact (Matrix.linfty_opNorm_mul _ _).trans <|
      (mul_le_mul hL_le hLH_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hg0 : HasFDerivAt g (0 : PrecoderSpace K Nt →L[ℝ] Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ) v₀ :=
    hO.hasFDerivAt one_lt_two
  have haff : HasFDerivAt (fun v ↦ D v + (L v₀ * (L v₀)ᴴ - D v₀)) D v₀ :=
    D.hasFDerivAt.add_const _
  refine ⟨D, ?_, fun Δv ↦ rfl⟩
  refine ((hg0.add haff).congr_fderiv (ContinuousLinearMap.ext fun Δv ↦ by
    change 0 + D Δv = D Δv; rw [zero_add])).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ ?_)
  change L v * (L v)ᴴ = g v + (D v + (L v₀ * (L v₀)ᴴ - D v₀))
  dsimp only [g]
  rw [map_sub]; abel

private theorem hasFDerivAt_logb_det_gaussianCovOn_space {K : ℕ} {Nt Nr : Fin K → ℕ}
    (ch : MIMOICChannel K Nt Nr) (j : Fin K) (s : Finset (Fin K)) {σSq : ℝ} (hσ : 0 < σSq)
    (G : PrecoderProfile K Nt) :
    ∃ f' : PrecoderSpace K Nt →L[ℝ] ℝ,
      HasFDerivAt (fun v : PrecoderSpace K Nt ↦
        Real.logb 2 (gaussianCovOn ch j s σSq (precoderEquiv K Nt v)).det.re)
        f' ((precoderEquiv K Nt).symm G) ∧
      ∀ Δv : PrecoderSpace K Nt,
        f' Δv = 2 * ∑ k ∈ s,
          ((((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
              ((ch.H j k)ᴴ * (gaussianCovOn ch j s σSq G)⁻¹ * ch.H j k * G k))ᴴ *
            precoderEquiv K Nt Δv k).trace.re := by
  let v₀ := (precoderEquiv K Nt).symm G
  let Mspace : PrecoderSpace K Nt → Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ :=
    fun v ↦ gaussianCovOn ch j s σSq (precoderEquiv K Nt v)
  let C : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ := gaussianCovOn ch j s σSq G
  have hMv₀ : Mspace v₀ = C := by simp [Mspace, C, v₀, LinearEquiv.apply_symm_apply]
  have hterm : ∀ i : Fin K, ∃ D : PrecoderSpace K Nt →L[ℝ] Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ,
      HasFDerivAt (fun v ↦
        (ch.H j i * precoderEquiv K Nt v i) * (ch.H j i * precoderEquiv K Nt v i)ᴴ) D v₀ ∧
      ∀ Δv, D Δv = (ch.H j i * precoderEquiv K Nt Δv i) * (ch.H j i * G i)ᴴ +
        (ch.H j i * G i) * (ch.H j i * precoderEquiv K Nt Δv i)ᴴ := fun i ↦ by
    obtain ⟨D, hD, hD_apply⟩ := hasFDerivAt_mul_conjTranspose_space ch j i v₀
    refine ⟨D, hD, fun Δv ↦ ?_⟩
    rw [hD_apply Δv, show precoderEquiv K Nt v₀ i = G i by simp [v₀]]
  choose D hD hD_apply using hterm
  have hM : HasFDerivAt Mspace (∑ i ∈ s, D i) v₀ := by
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ s) ↦ hD i
    exact (hsum.const_add (noiseCovMatrix (Nr j) σSq)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ rfl)
  have hC : C.PosDef := posDef_gaussianCovOn ch j s hσ G
  have hC_unit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hC_pos : 0 < C.det.re := (Complex.pos_iff.mp hC.det_pos).1
  have hC_im : C.det.im = 0 := (Complex.pos_iff.mp hC.det_pos).2.symm
  have hdetC : HasFDerivAt (Matrix.det : Matrix (Fin (Nr j)) (Fin (Nr j)) ℂ → ℂ)
      (fderiv ℂ Matrix.det C) (Mspace v₀) := by
    rw [hMv₀]
    exact (Matrix.hasFDerivAt_det hC_unit).congr_fderiv
      (Matrix.hasFDerivAt_det hC_unit).fderiv.symm
  have hdet : HasFDerivAt (fun v ↦ (Mspace v).det)
      (((fderiv ℂ Matrix.det C).restrictScalars ℝ).comp (∑ i ∈ s, D i)) v₀ :=
    (hdetC.restrictScalars ℝ).comp v₀ hM
  have hdet_re := Complex.reCLM.hasFDerivAt.comp v₀ hdet
  have hlog_deriv :
      HasDerivAt (fun t : ℝ ↦ Real.logb 2 t) ((C.det.re)⁻¹ / Real.log 2) C.det.re := by
    simpa only [Real.logb] using (Real.hasDerivAt_log hC_pos.ne').div_const (Real.log 2)
  have hlog : HasFDerivAt (fun v ↦ Real.logb 2 (Mspace v).det.re) _ v₀ :=
    hlog_deriv.comp_hasFDerivAt_of_eq v₀ hdet_re (by rw [hMv₀])
  refine ⟨_, hlog, fun Δv ↦ ?_⟩
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_eq_mul, sum_apply,
    Matrix.fderiv_det_apply hC_unit]
  rw [Complex.mul_re, hC_im, zero_mul, sub_zero]
  rw [show (C.det.re)⁻¹ / Real.log 2 * (C.det.re * (C⁻¹ * ∑ i ∈ s, D i Δv).trace.re) =
      Real.logb 2 (Real.exp 1) * (C⁻¹ * ∑ i ∈ s, D i Δv).trace.re by
    rw [Real.logb, Real.log_exp]; field_simp [hC_pos.ne']]
  have hCinv_herm : (C⁻¹)ᴴ = C⁻¹ := hC.inv.isHermitian.eq
  have htr : (C⁻¹ * ∑ i ∈ s, D i Δv).trace.re =
      2 * ∑ k ∈ s, (((ch.H j k)ᴴ * C⁻¹ * ch.H j k * G k)ᴴ *
        precoderEquiv K Nt Δv k).trace.re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hD_apply k Δv, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    let B := (ch.H j k)ᴴ * C⁻¹ * ch.H j k * G k
    have hBH : Bᴴ = (ch.H j k * G k)ᴴ * C⁻¹ * ch.H j k := by
      simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hCinv_herm,
        Matrix.mul_assoc]
    have h1 : (C⁻¹ * ((ch.H j k * precoderEquiv K Nt Δv k) * (ch.H j k * G k)ᴴ)).trace.re =
        (Bᴴ * precoderEquiv K Nt Δv k).trace.re := by
      congr 1
      rw [← Matrix.mul_assoc C⁻¹, Matrix.trace_mul_comm, hBH]
      simp only [Matrix.mul_assoc]
    have h2 : (C⁻¹ * ((ch.H j k * G k) * (ch.H j k * precoderEquiv K Nt Δv k)ᴴ)).trace.re =
        (Bᴴ * precoderEquiv K Nt Δv k).trace.re := by
      have hconj : ((C⁻¹ * ((ch.H j k * G k) * (ch.H j k * precoderEquiv K Nt Δv k)ᴴ))ᴴ).trace =
          (Bᴴ * precoderEquiv K Nt Δv k).trace := by
        calc ((C⁻¹ * ((ch.H j k * G k) * (ch.H j k * precoderEquiv K Nt Δv k)ᴴ))ᴴ).trace
            = ((ch.H j k * precoderEquiv K Nt Δv k) * ((ch.H j k * G k)ᴴ * C⁻¹)).trace := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hCinv_herm,
                Matrix.mul_assoc]
          _ = (((ch.H j k * G k)ᴴ * C⁻¹) * (ch.H j k * precoderEquiv K Nt Δv k)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (Bᴴ * precoderEquiv K Nt Δv k).trace := by
              rw [hBH]; simp only [Matrix.mul_assoc]
      rw [Matrix.trace_conjTranspose] at hconj
      simpa [Complex.conj_re] using congr_arg Complex.re hconj
    rw [h1, h2]; ring
  rw [htr, ← mul_assoc, mul_comm (Real.logb 2 (Real.exp 1)) 2, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : ((((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
      ((ch.H j k)ᴴ * C⁻¹ * ch.H j k * G k))ᴴ * precoderEquiv K Nt Δv k).trace.re =
      Real.logb 2 (Real.exp 1) * (((ch.H j k)ᴴ * C⁻¹ * ch.H j k * G k)ᴴ *
        precoderEquiv K Nt Δv k).trace.re := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  exact hsmul.symm

end OperatorDetCalculus

section GaussianWSRGradient

open scoped Matrix.Norms.Elementwise

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Fréchet derivative of `X ↦ Real.logb 2 (gaussianCovOn ch j s σSq X).det.re` on
`PrecoderProfile K Nt`. -/
theorem hasFDerivAt_logb_det_gaussianCovOn (ch : MIMOICChannel K Nt Nr) (j : Fin K)
    (s : Finset (Fin K)) {σSq : ℝ} (hσ : 0 < σSq) (G : PrecoderProfile K Nt) :
    HasFDerivAt (fun X : PrecoderProfile K Nt ↦ Real.logb 2 (gaussianCovOn ch j s σSq X).det.re)
      (frobeniusGradCLM (fun k ↦ if k ∈ s then
        ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
          ((ch.H j k)ᴴ * (gaussianCovOn ch j s σSq G)⁻¹ * ch.H j k * G k)
        else 0)) G := by
  classical
  obtain ⟨f', hf', hfev⟩ := hasFDerivAt_logb_det_gaussianCovOn_space ch j s hσ G
  refine (hasFDerivAt_comp_precoderSymm hf' fun Δv ↦ ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun X ↦ by simp)
  rw [hfev Δv, frobeniusGradCLM_apply]
  congr 1
  have hterm : ∀ k : Fin K,
      ((if k ∈ s then
          ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
            ((ch.H j k)ᴴ * (gaussianCovOn ch j s σSq G)⁻¹ * ch.H j k * G k)
        else 0)ᴴ * precoderEquiv K Nt Δv k).trace.re =
      if k ∈ s then
        ((((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
            ((ch.H j k)ᴴ * (gaussianCovOn ch j s σSq G)⁻¹ * ch.H j k * G k))ᴴ *
          precoderEquiv K Nt Δv k).trace.re
      else 0 := fun k ↦ by split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Fréchet derivative of user `j`'s Gaussian achievable rate `X ↦ gaussianUserRate ch X σSq j`
on `PrecoderProfile K Nt`. -/
theorem hasFDerivAt_gaussianUserRate (ch : MIMOICChannel K Nt Nr) {σSq : ℝ} (hσ : 0 < σSq)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    HasFDerivAt (fun X : PrecoderProfile K Nt ↦ gaussianUserRate ch X σSq j)
      (frobeniusGradCLM (fun k ↦ ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
        ((ch.H j k)ᴴ * (gaussianTotalCov ch G σSq j)⁻¹ * ch.H j k * G k -
          if j = k then 0 else
            (ch.H j k)ᴴ * (gaussianInterfCov ch G σSq j)⁻¹ * ch.H j k * G k))) G := by
  have htot : HasFDerivAt
      (fun X : PrecoderProfile K Nt ↦ Real.logb 2 (gaussianTotalCov ch X σSq j).det.re)
      (frobeniusGradCLM (fun k ↦ if k ∈ (Finset.univ : Finset (Fin K)) then
        ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
          ((ch.H j k)ᴴ * (gaussianCovOn ch j Finset.univ σSq G)⁻¹ * ch.H j k * G k)
        else 0)) G :=
    (hasFDerivAt_logb_det_gaussianCovOn ch j Finset.univ hσ G).congr_of_eventuallyEq
      (Eventually.of_forall fun X ↦ by dsimp only; rw [← gaussianCovOn_univ])
  have hint : HasFDerivAt
      (fun X : PrecoderProfile K Nt ↦ Real.logb 2 (gaussianInterfCov ch X σSq j).det.re)
      (frobeniusGradCLM (fun k ↦ if k ∈ Finset.univ.erase j then
        ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
          ((ch.H j k)ᴴ * (gaussianCovOn ch j (Finset.univ.erase j) σSq G)⁻¹ * ch.H j k * G k)
        else 0)) G :=
    (hasFDerivAt_logb_det_gaussianCovOn ch j (Finset.univ.erase j) hσ G).congr_of_eventuallyEq
      (Eventually.of_forall fun X ↦ by dsimp only; rw [← gaussianCovOn_erase])
  refine ((htot.sub hint).congr_of_eventuallyEq
    (Eventually.of_forall fun X ↦ gaussianUserRate_def ch X σSq j)).congr_fderiv ?_
  change frobeniusGradLM K Nt _ - frobeniusGradLM K Nt _ = frobeniusGradLM K Nt _
  rw [← map_sub]
  congr 1
  ext k r c
  by_cases hjk : j = k
  · subst hjk; simp [gaussianCovOn_univ]
  · simp [hjk, Ne.symm hjk, gaussianCovOn_univ, gaussianCovOn_erase, mul_sub]

/-- Fréchet derivative of the Gaussian weighted sum-rate `X ↦ gaussianWSR ch μ X σSq` on
`PrecoderProfile K Nt`. -/
theorem hasFDerivAt_gaussianWSR (ch : MIMOICChannel K Nt Nr) (μ : Fin K → ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G : PrecoderProfile K Nt) :
    HasFDerivAt (fun X : PrecoderProfile K Nt ↦ gaussianWSR ch μ X σSq)
      (frobeniusGradCLM (gaussianWSRGrad ch μ G σSq)) G := by
  have hsum := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (hasFDerivAt_gaussianUserRate ch hσ G j).const_mul (μ j)).congr_of_eventuallyEq
    (Eventually.of_forall fun X ↦ gaussianWSR_def ch μ X σSq)
  refine hsum.congr_fderiv ?_
  have heq : gaussianWSRGrad ch μ G σSq = ∑ j : Fin K, μ j •
      (fun k ↦ ((Real.logb 2 (Real.exp 1) : ℝ) : ℂ) •
        ((ch.H j k)ᴴ * (gaussianTotalCov ch G σSq j)⁻¹ * ch.H j k * G k -
          if j = k then 0 else
            (ch.H j k)ᴴ * (gaussianInterfCov ch G σSq j)⁻¹ * ch.H j k * G k)) := by
    ext k r c
    rw [gaussianWSRGrad_def]
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Complex.real_smul, smul_sub, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte, Matrix.zero_apply, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1]
      ring
  change ∑ j : Fin K, μ j • frobeniusGradLM K Nt _ =
    frobeniusGradLM K Nt (gaussianWSRGrad ch μ G σSq)
  rw [heq, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (map_smul (frobeniusGradLM K Nt) (μ j) _).symm

/-- Conjugate Wirtinger derivative of the Gaussian weighted sum-rate along any direction
`ΔG : PrecoderProfile K Nt`. -/
theorem conjWirtingerDeriv_gaussianWSR (ch : MIMOICChannel K Nt Nr) (μ : Fin K → ℝ) {σSq : ℝ}
    (hσ : 0 < σSq) (G ΔG : PrecoderProfile K Nt) :
    TauCeti.conjWirtingerDeriv
        (fun X : PrecoderProfile K Nt ↦ (gaussianWSR ch μ X σSq : ℂ)) G ΔG =
      ∑ k : Fin K, ((ΔG k)ᴴ * gaussianWSRGrad ch μ G σSq k).trace :=
  conjWirtingerDeriv_of_hasFDerivAt_frobeniusGrad (hasFDerivAt_gaussianWSR ch μ hσ G)

/-- Entrywise conjugate Wirtinger derivative of the Gaussian weighted sum-rate
(`Section II`) in coordinate direction
`Pi.single k (Matrix.single r c 1)`. -/
theorem conjWirtingerDeriv_gaussianWSR_single (ch : MIMOICChannel K Nt Nr) (μ : Fin K → ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) (G : PrecoderProfile K Nt) (k : Fin K) (r c : Fin (Nt k)) :
    TauCeti.conjWirtingerDeriv
        (fun X : PrecoderProfile K Nt ↦ (gaussianWSR ch μ X σSq : ℂ)) G
        (Pi.single k (Matrix.single r c 1)) =
      gaussianWSRGrad ch μ G σSq k r c :=
  conjWirtingerDeriv_single_of_hasFDerivAt_frobeniusGrad (hasFDerivAt_gaussianWSR ch μ hσ G) k r c

end GaussianWSRGradient

end Papers.arxiv_1307_4815
