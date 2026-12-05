module

public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import Papers.arxiv_1302_4618.WorstCaseStability

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_1302_4618.GaussianWishartTail
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Random Gaussian Strong Complement Property

Formalization of the random Gaussian strong complement property analysis (`arXiv:1302.4618`,
Section 3.1):

- Viewing the columns of an `M × N` real Gaussian matrix `G` as a finite frame
  `Papers.«arxiv-1302.4618».matrixCols G : Fin N → EuclideanSpace ℝ (Fin M)`, identifying the
  subframe Gram matrix `subframeGramSym (matrixCols G) S` with `TauCeti.Probability.gramSym` of
  the column submatrix, and establishing measure preservation and complementary-column
  independence under `TauCeti.Probability.stdGaussianMatrix M N`.
- Chen–Dongarra smallest-eigenvalue lower-tail bound for standard real Gaussian Gram matrices
  (`measureReal_minEigenvalue_gramSym_stdGaussianMatrix_le`).
- The random Gaussian `σ`-strong complement property bound (`gaussianSCPConst`,
  `measureReal_not_isStrongComplementProperty_stdGaussianMatrix_le`,
  `measureReal_isStrongComplementProperty_stdGaussianMatrix_ge`) for all dimensions `1 ≤ M`,
  measurement counts `2 * M < N` (both even and odd `N`), and `0 < ε`.
  (The stability curves `a(R, M)`, `b(R)` and worst-case stability corollaries for Gaussian
  ensembles are formalized in `Papers.«arxiv-1302.4618».StabilityCurves`.)

## Main declarations

* `Papers.«arxiv-1302.4618».matrixCols`, `Papers.«arxiv-1302.4618».matrixCols_def`,
  `Papers.«arxiv-1302.4618».matrixCols_apply`,
  `Papers.«arxiv-1302.4618».measurable_matrixCols`,
  `Papers.«arxiv-1302.4618».continuous_matrixCols`,
  `Papers.«arxiv-1302.4618».subframeGramSym_matrixCols_eq_gramSym_submatrix`,
  `Papers.«arxiv-1302.4618».wishartMinEigenvalue_subframeGramSym_matrixCols_eq`,
  `Papers.«arxiv-1302.4618».measurePreserving_splitCols_stdGaussianMatrix`,
  `Papers.«arxiv-1302.4618».measurePreserving_submatrix_cols_stdGaussianMatrix`,
  `Papers.«arxiv-1302.4618».indepFun_submatrix_cols_stdGaussianMatrix`,
  `Papers.«arxiv-1302.4618».indepFun_wishartMinEigenvalue_subframeGramSym_matrixCols`.
* `Papers.«arxiv-1302.4618».measureReal_minEigenvalue_gramSym_stdGaussianMatrix_le`.
* `Papers.«arxiv-1302.4618».gaussianSCPConst`, `Papers.«arxiv-1302.4618».gaussianSCPConst_def`,
  `Papers.«arxiv-1302.4618».gaussianSCPConst_pos`,
  `Papers.«arxiv-1302.4618».measurableSet_not_isStrongComplementProperty_matrixCols`,
  `Papers.«arxiv-1302.4618».measureReal_not_isStrongComplementProperty_stdGaussianMatrix_le`,
  `Papers.«arxiv-1302.4618».measureReal_isStrongComplementProperty_stdGaussianMatrix_ge`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex` (Section 3.1, L1139–1244):
  - `\label{lemma.random bound smallest eigenvalue}` (L1139–1148):
    `measureReal_minEigenvalue_gramSym_stdGaussianMatrix_le`.
  - `\label{theorem.random scp bound}` (L1150–1244): `gaussianSCPConst`,
    `measureReal_not_isStrongComplementProperty_stdGaussianMatrix_le`,
    `measureReal_isStrongComplementProperty_stdGaussianMatrix_ge`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1302_4618

/-! ### Gaussian Matrix Columns and Subframe Gram Independence -/

section MatrixColumnsAndIndependence

/-- View the `N` columns of an `M × N` real matrix `G` as a frame in `ℝ^M`. -/
def matrixCols {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℝ) :
    Fin N → EuclideanSpace ℝ (Fin M) :=
  fun n ↦ WithLp.toLp 2 fun m ↦ G m n

/-- Definitional unfolding of `matrixCols`. -/
theorem matrixCols_def {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℝ) :
    matrixCols G = fun n ↦ WithLp.toLp 2 fun m ↦ G m n := by
  rfl

@[simp, grind =]
theorem matrixCols_apply {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℝ)
    (n : Fin N) (m : Fin M) :
    matrixCols G n m = G m n := by
  rfl

/-- `matrixCols` is measurable from `Matrix (Fin M) (Fin N) ℝ` to `Fin N → ℝ^M`. -/
@[fun_prop]
theorem measurable_matrixCols (M N : ℕ) :
    Measurable (matrixCols (M := M) (N := N)) := by
  rw [show (matrixCols (M := M) (N := N)) =
      fun G n ↦ WithLp.toLp 2 fun m ↦ G m n from funext matrixCols_def]
  exact measurable_pi_iff.mpr fun n ↦ (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun m ↦ Matrix.measurable_apply)

/-- `matrixCols` is continuous from `Matrix (Fin M) (Fin N) ℝ` to `Fin N → ℝ^M`. -/
@[fun_prop]
theorem continuous_matrixCols (M N : ℕ) :
    Continuous (matrixCols (M := M) (N := N)) := by
  rw [show (matrixCols (M := M) (N := N)) =
      fun G n ↦ WithLp.toLp 2 fun m ↦ G m n from funext matrixCols_def]
  exact continuous_pi fun n ↦ (PiLp.continuous_toLp (p := 2) (β := fun _ ↦ ℝ)).comp
    (continuous_pi fun m ↦ continuous_apply_apply m n)

/-- The symmetric subframe Gram matrix `subframeGramSym (matrixCols G) S` coincides with
`TauCeti.Probability.gramSym` of the column submatrix of `G` indexed by `S`. -/
theorem subframeGramSym_matrixCols_eq_gramSym_submatrix {M N : ℕ}
    (G : Matrix (Fin M) (Fin N) ℝ) (S : Finset (Fin N)) :
    subframeGramSym (matrixCols G) S =
      TauCeti.Probability.gramSym
        (G.submatrix id fun j : Fin S.card ↦ (S.orderEmbOfFin rfl j : Fin N)) := by
  refine Subtype.ext ?_
  ext i k
  rw [coe_subframeGramSym_apply, TauCeti.Probability.coe_gramSym, Matrix.mul_apply]
  simp only [matrixCols_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S rfl, Finset.sum_map]
  rfl

/-- The smallest eigenvalue of `subframeGramSym (matrixCols G) S` equals that of
`TauCeti.Probability.gramSym` of the column submatrix indexed by `S`. -/
theorem wishartMinEigenvalue_subframeGramSym_matrixCols_eq {M N : ℕ}
    (G : Matrix (Fin M) (Fin N) ℝ) (S : Finset (Fin N)) :
    TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S) =
      TauCeti.Probability.wishartMinEigenvalue
        (TauCeti.Probability.gramSym
          (G.submatrix id fun j : Fin S.card ↦ (S.orderEmbOfFin rfl j : Fin N))) := by
  rw [subframeGramSym_matrixCols_eq_gramSym_submatrix]

private def splitColsEquiv {N : ℕ} (S : Finset (Fin N)) :
    Fin S.card ⊕ Fin Sᶜ.card ≃ Fin N :=
  Equiv.ofBijective
    (Sum.elim (fun j ↦ S.orderEmbOfFin rfl j) (fun j ↦ Sᶜ.orderEmbOfFin rfl j))
    ⟨by
      rintro (j₁ | j₁) (j₂ | j₂) h
      · exact congrArg Sum.inl ((S.orderEmbOfFin rfl).injective h)
      · have h1 := Finset.orderEmbOfFin_mem S rfl j₁
        have h2 := Finset.orderEmbOfFin_mem Sᶜ rfl j₂
        change S.orderEmbOfFin rfl j₁ = Sᶜ.orderEmbOfFin rfl j₂ at h
        rw [h] at h1
        exact False.elim ((Finset.mem_compl.mp h2) h1)
      · have h1 := Finset.orderEmbOfFin_mem Sᶜ rfl j₁
        have h2 := Finset.orderEmbOfFin_mem S rfl j₂
        change Sᶜ.orderEmbOfFin rfl j₁ = S.orderEmbOfFin rfl j₂ at h
        rw [h] at h1
        exact False.elim ((Finset.mem_compl.mp h1) h2)
      · exact congrArg Sum.inr ((Sᶜ.orderEmbOfFin rfl).injective h),
    fun n ↦ by
      by_cases hn : n ∈ S
      · obtain ⟨j, hj⟩ := (by simpa [Finset.range_orderEmbOfFin] using hn :
          n ∈ Set.range (S.orderEmbOfFin rfl))
        exact ⟨Sum.inl j, hj⟩
      · obtain ⟨j, hj⟩ := (by simpa [Finset.range_orderEmbOfFin, Finset.mem_compl] using hn :
          n ∈ Set.range (Sᶜ.orderEmbOfFin rfl))
        exact ⟨Sum.inr j, hj⟩⟩

/-- Splitting the columns of an `M × N` standard Gaussian matrix along `S` and `Sᶜ` yields
the product law `(stdGaussianMatrix M S.card).prod (stdGaussianMatrix M Sᶜ.card)`. -/
theorem measurePreserving_splitCols_stdGaussianMatrix (M N : ℕ) (S : Finset (Fin N)) :
    MeasurePreserving
      (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        (G.submatrix id fun j : Fin S.card ↦ (S.orderEmbOfFin rfl j : Fin N),
         G.submatrix id fun j : Fin Sᶜ.card ↦ (Sᶜ.orderEmbOfFin rfl j : Fin N)))
      (TauCeti.Probability.stdGaussianMatrix M N)
      ((TauCeti.Probability.stdGaussianMatrix M S.card).prod
        (TauCeti.Probability.stdGaussianMatrix M Sᶜ.card)) := by
  let e : (Fin M × Fin S.card) ⊕ (Fin M × Fin Sᶜ.card) ≃ Fin M × Fin N :=
    (Equiv.prodSumDistrib (Fin M) (Fin S.card) (Fin Sᶜ.card)).symm.trans
      ((Equiv.refl (Fin M)).prodCongr (splitColsEquiv S))
  have hcomp :=
    ((TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix M S.card).prod
      (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix M Sᶜ.card)).comp
      ((measurePreserving_sumPiEquivProdPi (fun _ ↦ gaussianReal 0 1)).comp
        (((measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) e).symm
          (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)).comp
          (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix M N)))
  convert hcomp using 1
  funext G
  refine Prod.ext ?_ ?_ <;> ext i j <;>
    (simp [e, splitColsEquiv, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]; rfl)

/-- Projecting an `M × N` standard Gaussian matrix onto the columns indexed by `S` is
measure-preserving into `stdGaussianMatrix M S.card`. -/
theorem measurePreserving_submatrix_cols_stdGaussianMatrix (M N : ℕ) (S : Finset (Fin N)) :
    MeasurePreserving
      (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        G.submatrix id fun j : Fin S.card ↦ (S.orderEmbOfFin rfl j : Fin N))
      (TauCeti.Probability.stdGaussianMatrix M N)
      (TauCeti.Probability.stdGaussianMatrix M S.card) :=
  measurePreserving_fst.comp (measurePreserving_splitCols_stdGaussianMatrix M N S)

/-- Under `stdGaussianMatrix M N`, the column submatrices indexed by `S` and `Sᶜ` are
independent. -/
theorem indepFun_submatrix_cols_stdGaussianMatrix (M N : ℕ) (S : Finset (Fin N)) :
    IndepFun
      (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        G.submatrix id fun j : Fin S.card ↦ (S.orderEmbOfFin rfl j : Fin N))
      (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        G.submatrix id fun j : Fin Sᶜ.card ↦ (Sᶜ.orderEmbOfFin rfl j : Fin N))
      (TauCeti.Probability.stdGaussianMatrix M N) := by
  have hmp := measurePreserving_splitCols_stdGaussianMatrix M N S
  have hm₁ : Measurable (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      G.submatrix id fun j : Fin S.card ↦ (S.orderEmbOfFin rfl j : Fin N)) :=
    measurable_fst.comp hmp.measurable
  have hm₂ : Measurable (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      G.submatrix id fun j : Fin Sᶜ.card ↦ (Sᶜ.orderEmbOfFin rfl j : Fin N)) :=
    measurable_snd.comp hmp.measurable
  have h1 : (TauCeti.Probability.stdGaussianMatrix M N).map (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      G.submatrix id fun j : Fin S.card ↦ (S.orderEmbOfFin rfl j : Fin N)) =
      TauCeti.Probability.stdGaussianMatrix M S.card :=
    (measurePreserving_fst.comp hmp).map_eq
  have h2 : (TauCeti.Probability.stdGaussianMatrix M N).map (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      G.submatrix id fun j : Fin Sᶜ.card ↦ (Sᶜ.orderEmbOfFin rfl j : Fin N)) =
      TauCeti.Probability.stdGaussianMatrix M Sᶜ.card :=
    (measurePreserving_snd.comp hmp).map_eq
  rw [indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable,
    hmp.map_eq, h1, h2]

/-- Under `stdGaussianMatrix M N`, the smallest eigenvalues of `subframeGramSym (matrixCols G) S`
and `subframeGramSym (matrixCols G) Sᶜ` are independent random variables. -/
theorem indepFun_wishartMinEigenvalue_subframeGramSym_matrixCols (M N : ℕ)
    (S : Finset (Fin N)) :
    IndepFun
      (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S))
      (fun G : Matrix (Fin M) (Fin N) ℝ ↦
        TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) Sᶜ))
      (TauCeti.Probability.stdGaussianMatrix M N) := by
  have hm : ∀ k : ℕ, Measurable (fun A : Matrix (Fin M) (Fin k) ℝ ↦
      TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym A)) := fun k ↦
    (TauCeti.Probability.measurable_wishartMinEigenvalue M).comp
      (TauCeti.Probability.measurable_gramSym M k)
  simpa only [Function.comp_def, ← wishartMinEigenvalue_subframeGramSym_matrixCols_eq] using
    (indepFun_submatrix_cols_stdGaussianMatrix M N S).comp (hm S.card) (hm Sᶜ.card)

end MatrixColumnsAndIndependence

/-! ### Chen–Dongarra Smallest-Eigenvalue Lower Tail for Gaussian Matrices -/

section GaussianMinEigenvalueTail

/-- Chen–Dongarra smallest-eigenvalue lower-tail bound for a standard real Gaussian `m × n`
matrix (`1 ≤ m ≤ n`, `t > 0`):
`P(λ_min(G Gᵀ) ≤ n / t²) ≤ (Γ(n - m + 2))⁻¹ * (n / t)^(n - m + 1)`. -/
theorem measureReal_minEigenvalue_gramSym_stdGaussianMatrix_le {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G) ≤
          (n : ℝ) / t ^ 2} ≤
      (Real.Gamma (((n - m + 2 : ℕ) : ℝ)))⁻¹ * ((n : ℝ) / t) ^ (n - m + 1) := by
  set p : ℕ := n - m
  have hn_eq : (n : ℝ) = (m : ℝ) + (p : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hmn).symm
  have hgam_eq : (((n - m + 2 : ℕ) : ℝ)) = (p : ℝ) + 2 := by push_cast [p]; ring
  have hms : MeasurableSet {W : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) |
      TauCeti.Probability.wishartMinEigenvalue W ≤ ((m : ℝ) + p) / t ^ 2} :=
    measurableSet_le (TauCeti.Probability.measurable_wishartMinEigenvalue m) measurable_const
  have hpre : {G : Matrix (Fin m) (Fin n) ℝ |
      TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G) ≤
        (n : ℝ) / t ^ 2} =
      TauCeti.Probability.gramSym ⁻¹' {W |
        TauCeti.Probability.wishartMinEigenvalue W ≤ ((m : ℝ) + p) / t ^ 2} := by
    ext G; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hn_eq]
  rw [hpre, ← map_measureReal_apply (TauCeti.Probability.measurable_gramSym m n) hms,
    TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure hmn,
    hn_eq, hgam_eq]
  exact measureReal_minEigenvalue_le_div_sq_nonsingularWishartMeasure hm ht

private lemma measureReal_minEigenvalue_gramSym_stdGaussianMatrix_lt_sq_le {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    (TauCeti.Probability.stdGaussianMatrix m n).real
        {G | TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G) <
          σ ^ 2} ≤
      (Real.Gamma (((n - m + 2 : ℕ) : ℝ)))⁻¹ * (σ * Real.sqrt n) ^ (n - m + 1) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < m) hmn)
  let t : ℝ := Real.sqrt n / σ
  have ht : 0 < t := div_pos (Real.sqrt_pos.mpr hn) hσ
  have ht_sq : (n : ℝ) / t ^ 2 = σ ^ 2 := by
    simp only [t, div_pow, Real.sq_sqrt hn.le]; field_simp [hn.ne', hσ.ne']
  have ht_mul : (n : ℝ) / t = σ * Real.sqrt n := by
    calc (n : ℝ) / t = (Real.sqrt n) ^ 2 / (Real.sqrt n / σ) := by rw [Real.sq_sqrt hn.le]
      _ = σ * Real.sqrt n := by field_simp [(Real.sqrt_pos.mpr hn).ne']
  have hsub :
      {G : Matrix (Fin m) (Fin n) ℝ |
        TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G) < σ ^ 2} ⊆
      {G : Matrix (Fin m) (Fin n) ℝ |
        TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G) ≤
          (n : ℝ) / t ^ 2} := fun G hG ↦ by
    simp only [Set.mem_ofPred_eq] at hG ⊢; exact hG.le.trans_eq ht_sq.symm
  exact (measureReal_mono hsub).trans
    ((measureReal_minEigenvalue_gramSym_stdGaussianMatrix_le hm hmn ht).trans_eq (by rw [ht_mul]))

end GaussianMinEigenvalueTail

/-! ### Random Gaussian Strong Complement Property -/

section RandomGaussianSCP

/-- The strong complement property threshold `σ` for a standard real Gaussian `M × N` matrix
at redundancy `R = N / M > 2` and failure-exponent parameter `ε > 0`:
`σ = (1 / (√2 * exp(1 + ε / (R - 2)))) * ((N - 2M + 2) / (2^(R / (R - 2)) * √N))`. -/
def gaussianSCPConst (M N : ℕ) (ε : ℝ) : ℝ :=
  1 / (Real.sqrt 2 * Real.exp (1 + ε / ((N : ℝ) / (M : ℝ) - 2))) *
    (((N : ℝ) - 2 * (M : ℝ) + 2) /
      ((2 : ℝ) ^ (((N : ℝ) / (M : ℝ)) / ((N : ℝ) / (M : ℝ) - 2)) * Real.sqrt (N : ℝ)))

/-- Definitional unfolding of `gaussianSCPConst`. -/
theorem gaussianSCPConst_def (M N : ℕ) (ε : ℝ) :
    gaussianSCPConst M N ε =
      1 / (Real.sqrt 2 * Real.exp (1 + ε / ((N : ℝ) / (M : ℝ) - 2))) *
        (((N : ℝ) - 2 * (M : ℝ) + 2) /
          ((2 : ℝ) ^ (((N : ℝ) / (M : ℝ)) / ((N : ℝ) / (M : ℝ) - 2)) * Real.sqrt (N : ℝ))) := by
  rfl

/-- Positivity of `gaussianSCPConst M N ε` whenever `1 ≤ M` and `2 * M < N`. -/
theorem gaussianSCPConst_pos {M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N) (ε : ℝ) :
    0 < gaussianSCPConst M N ε := by
  rw [gaussianSCPConst_def]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h2MN : 2 * (M : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnum : 0 < (N : ℝ) - 2 * (M : ℝ) + 2 := by linarith
  positivity

private def scpTailTerm (M : ℕ) (σ x : ℝ) : ℝ :=
  (Real.Gamma (x - (M : ℝ) + 2))⁻¹ * (σ * Real.sqrt x) ^ (x - (M : ℝ) + 1)

private lemma scpTailTerm_pos {M : ℕ} {σ x : ℝ} (hσ : 0 < σ) (hx : (M : ℝ) ≤ x)
    (hM : 1 ≤ M) : 0 < scpTailTerm M σ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Nat.cast_pos.mpr hM) hx
  exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
    (Real.rpow_pos_of_pos (mul_pos hσ (Real.sqrt_pos.mpr hx0)) _)

private lemma scpTailTerm_nat_eq {M K : ℕ} (hMK : M ≤ K) (σ : ℝ) :
    scpTailTerm M σ K =
      (Real.Gamma (((K - M + 2 : ℕ) : ℝ)))⁻¹ * (σ * Real.sqrt K) ^ (K - M + 1) := by
  have hsub : (K : ℝ) - (M : ℝ) = ((K - M : ℕ) : ℝ) := (Nat.cast_sub hMK).symm
  have h1 : (K : ℝ) - (M : ℝ) + 2 = ((K - M + 2 : ℕ) : ℝ) := by rw [hsub]; push_cast; rfl
  have h2 : (K : ℝ) - (M : ℝ) + 1 = ((K - M + 1 : ℕ) : ℝ) := by rw [hsub]; push_cast; rfl
  simp only [scpTailTerm, h1, h2, Real.rpow_natCast]

private lemma measurable_wishartMinEigenvalue_subframeGramSym (M N : ℕ) (S : Finset (Fin N)) :
    Measurable (fun G : Matrix (Fin M) (Fin N) ℝ ↦
      TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S)) := by
  simp_rw [wishartMinEigenvalue_subframeGramSym_matrixCols_eq]
  have hsub := measurable_fst.comp (measurePreserving_splitCols_stdGaussianMatrix M N S).measurable
  exact ((TauCeti.Probability.measurable_wishartMinEigenvalue M).comp
    (TauCeti.Probability.measurable_gramSym M S.card)).comp hsub

/-- The set of `M × N` matrices whose columns fail the `σ`-strong complement property is
measurable. -/
theorem measurableSet_not_isStrongComplementProperty_matrixCols (M N : ℕ) (σ : ℝ) :
    MeasurableSet {G : Matrix (Fin M) (Fin N) ℝ |
      ¬ IsStrongComplementProperty σ (matrixCols G)} := by
  have heq : {G : Matrix (Fin M) (Fin N) ℝ | ¬ IsStrongComplementProperty σ (matrixCols G)} =
      ⋃ S : Finset (Fin N),
        ({G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S) <
            σ ^ 2} ∩
          {G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) Sᶜ) <
            σ ^ 2}) := by
    ext G
    simp only [Set.mem_ofPred_eq, isStrongComplementProperty_def, not_forall, not_le,
      max_lt_iff, Set.mem_iUnion, Set.mem_inter_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun S ↦
    (measurableSet_lt (measurable_wishartMinEigenvalue_subframeGramSym M N S)
      measurable_const).inter
      (measurableSet_lt (measurable_wishartMinEigenvalue_subframeGramSym M N Sᶜ)
        measurable_const)

private lemma measureReal_subframeBad_le {M N : ℕ} (hM : 1 ≤ M)
    {S : Finset (Fin N)} (hS : M ≤ S.card) {σ : ℝ} (hσ : 0 < σ) :
    (TauCeti.Probability.stdGaussianMatrix M N).real
        {G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S) <
          σ ^ 2} ≤
      scpTailTerm M σ S.card := by
  let fsub : Matrix (Fin M) (Fin N) ℝ → Matrix (Fin M) (Fin S.card) ℝ :=
    fun G ↦ G.submatrix id fun j : Fin S.card ↦ (S.orderEmbOfFin rfl j : Fin N)
  have hmp := measurePreserving_submatrix_cols_stdGaussianMatrix M N S
  have hpre :
      {G : Matrix (Fin M) (Fin N) ℝ |
        TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S) < σ ^ 2} =
      fsub ⁻¹' {A : Matrix (Fin M) (Fin S.card) ℝ |
        TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym A) < σ ^ 2} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, fsub,
      wishartMinEigenvalue_subframeGramSym_matrixCols_eq]
  have hms : MeasurableSet {A : Matrix (Fin M) (Fin S.card) ℝ |
      TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym A) < σ ^ 2} :=
    measurableSet_lt ((TauCeti.Probability.measurable_wishartMinEigenvalue M).comp
      (TauCeti.Probability.measurable_gramSym M S.card)) measurable_const
  rw [hpre, ← map_measureReal_apply hmp.measurable hms, hmp.map_eq, scpTailTerm_nat_eq hS σ]
  exact measureReal_minEigenvalue_gramSym_stdGaussianMatrix_lt_sq_le hM hS hσ

private lemma measureReal_subframeBad_inter_compl_le {M N : ℕ} (hM : 1 ≤ M)
    {S : Finset (Fin N)} (hS1 : M ≤ S.card) (hS2 : S.card ≤ N - M)
    {σ : ℝ} (hσ : 0 < σ) :
    (TauCeti.Probability.stdGaussianMatrix M N).real
        ({G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S) <
            σ ^ 2} ∩
          {G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) Sᶜ) <
            σ ^ 2}) ≤
      scpTailTerm M σ S.card * scpTailTerm M σ (N - S.card) := by
  let μ := TauCeti.Probability.stdGaussianMatrix M N
  have hSc_card : Sᶜ.card = N - S.card := by simp [Finset.card_compl]
  have hSc_ge : M ≤ Sᶜ.card := by omega
  have hind :=
    (indepFun_wishartMinEigenvalue_subframeGramSym_matrixCols M N S).measure_inter_preimage_eq_mul
      (Set.Iio (σ ^ 2)) (Set.Iio (σ ^ 2)) measurableSet_Iio measurableSet_Iio
  have hprod : μ.real
      ({G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S) < σ ^ 2} ∩
        {G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) Sᶜ) <
          σ ^ 2}) =
      μ.real {G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S) <
        σ ^ 2} *
      μ.real {G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) Sᶜ) <
        σ ^ 2} := by
    simpa [Measure.real, Set.preimage, ENNReal.toReal_mul] using congrArg ENNReal.toReal hind
  have hSc_le : S.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have h2 : μ.real {G |
      TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) Sᶜ) < σ ^ 2} ≤
      scpTailTerm M σ (N - S.card) := by
    rw [← Nat.cast_sub hSc_le, ← hSc_card]
    exact measureReal_subframeBad_le hM hSc_ge hσ
  rw [hprod]
  exact mul_le_mul (measureReal_subframeBad_le hM hS1 hσ) h2
    measureReal_nonneg (scpTailTerm_pos hσ (by exact_mod_cast hS1) hM).le

private lemma measureReal_not_isStrongComplementProperty_stdGaussianMatrix_le_sum
    {M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N) {σ : ℝ} (hσ : 0 < σ) :
    (TauCeti.Probability.stdGaussianMatrix M N).real
        {G | ¬ IsStrongComplementProperty σ (matrixCols G)} ≤
      (N.choose (N - M + 1) : ℝ) * scpTailTerm M σ (N - M + 1) +
        (1 / 2 : ℝ) * ∑ K ∈ Finset.Icc M (N - M),
          (N.choose K : ℝ) * (scpTailTerm M σ K * scpTailTerm M σ (N - K)) := by
  let μ := TauCeti.Probability.stdGaussianMatrix M N
  let bad (S : Finset (Fin N)) : Set (Matrix (Fin M) (Fin N) ℝ) :=
    {G | TauCeti.Probability.wishartMinEigenvalue (subframeGramSym (matrixCols G) S) < σ ^ 2}
  let i₀ : Fin N := ⟨0, by omega⟩
  let 𝒜₁ := Finset.powersetCard (N - M + 1) (Finset.univ : Finset (Fin N))
  let 𝒜 := (Finset.univ : Finset (Finset (Fin N))).filter fun S ↦ M ≤ S.card ∧ S.card ≤ N - M
  let 𝒜₀ := 𝒜.filter fun S ↦ i₀ ∈ S
  have hsub : {G : Matrix (Fin M) (Fin N) ℝ | ¬ IsStrongComplementProperty σ (matrixCols G)} ⊆
      (⋃ T ∈ 𝒜₁, bad T) ∪ (⋃ T ∈ 𝒜₀, bad T ∩ bad Tᶜ) := by
    intro G hG
    simp only [Set.mem_ofPred_eq, isStrongComplementProperty_def, not_forall, not_le,
      max_lt_iff] at hG
    obtain ⟨S, hS1, hS2⟩ := hG
    rcases le_or_gt (N - M + 1) S.card with hbig | hlt
    · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hbig
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ T, hTcard⟩,
        (wishartMinEigenvalue_subframeGramSym_mono hM _ hTS).trans_lt hS1⟩)
    · rcases lt_or_ge S.card M with hsmall | hmid
      · have hSc_card : N - M + 1 ≤ Sᶜ.card := by
          have := Finset.card_compl S; simp only [Fintype.card_fin] at this; omega
        obtain ⟨T, hTSc, hTcard⟩ := Finset.exists_subset_card_eq hSc_card
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨T, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ T, hTcard⟩,
          (wishartMinEigenvalue_subframeGramSym_mono hM _ hTSc).trans_lt hS2⟩)
      · have hS_le : S.card ≤ N - M := by omega
        have hb1 : G ∈ bad S := hS1
        have hb2 : G ∈ bad Sᶜ := hS2
        by_cases hi : i₀ ∈ S
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨S, by simp [𝒜₀, 𝒜, hmid, hS_le, hi], hb1, hb2⟩)
        · have hSc_card : Sᶜ.card = N - S.card := by simp [Finset.card_compl]
          have hb1' : G ∈ bad (Sᶜ)ᶜ := by simpa only [compl_compl] using hb1
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨Sᶜ,
            by simp only [𝒜₀, 𝒜, Finset.mem_filter, Finset.mem_univ, Finset.mem_compl, true_and,
                hSc_card]; exact ⟨⟨by omega, by omega⟩, hi⟩,
            hb2, hb1'⟩)
  have hbound1 :
      μ.real (⋃ T ∈ 𝒜₁, bad T) ≤ (N.choose (N - M + 1) : ℝ) * scpTailTerm M σ (N - M + 1) := by
    calc μ.real (⋃ T ∈ 𝒜₁, bad T)
        ≤ ∑ T ∈ 𝒜₁, μ.real (bad T) := measureReal_biUnion_finset_le 𝒜₁ bad
      _ ≤ ∑ _T ∈ 𝒜₁, scpTailTerm M σ (N - M + 1) := Finset.sum_le_sum fun T hT ↦ by
          have hTcard : T.card = N - M + 1 := (Finset.mem_powersetCard.mp hT).2
          have hTcast : (T.card : ℝ) = (N : ℝ) - (M : ℝ) + 1 := by
            rw [hTcard, Nat.cast_add, Nat.cast_sub (by omega : M ≤ N)]; push_cast; ring
          exact (measureReal_subframeBad_le hM (by omega : M ≤ T.card) hσ).trans_eq
            (by rw [hTcast])
      _ = (N.choose (N - M + 1) : ℝ) * scpTailTerm M σ (N - M + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp [𝒜₁, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h𝒜_eq :
      2 * (∑ T ∈ 𝒜₀, scpTailTerm M σ T.card * scpTailTerm M σ (N - T.card)) =
        ∑ T ∈ 𝒜, scpTailTerm M σ T.card * scpTailTerm M σ (N - T.card) := by
    let 𝒜₀c := 𝒜.filter fun S ↦ i₀ ∉ S
    have hbij : ∑ T ∈ 𝒜₀, scpTailTerm M σ T.card * scpTailTerm M σ (N - T.card) =
        ∑ T ∈ 𝒜₀c, scpTailTerm M σ T.card * scpTailTerm M σ (N - T.card) := by
      refine Finset.sum_bij (fun T _ ↦ Tᶜ) ?_ (fun _ _ _ _ h ↦ compl_inj_iff.mp h) ?_ ?_
      · intro T hT
        simp only [𝒜₀, 𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hTc : Tᶜ.card = N - T.card := by simp [Finset.card_compl]
        simp only [𝒜₀c, 𝒜, Finset.mem_filter, Finset.mem_univ, Finset.mem_compl, true_and, hTc]
        exact ⟨⟨by omega, by omega⟩, not_not.mpr hT.2⟩
      · intro T hT
        simp only [𝒜₀c, 𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hTc : Tᶜ.card = N - T.card := by simp [Finset.card_compl]
        refine ⟨Tᶜ, ?_, compl_compl T⟩
        simp only [𝒜₀, 𝒜, Finset.mem_filter, Finset.mem_univ, Finset.mem_compl, true_and, hTc]
        exact ⟨⟨by omega, by omega⟩, hT.2⟩
      · intro T _
        have hTc : Tᶜ.card = N - T.card := by simp [Finset.card_compl]
        have hle : T.card ≤ N := by simpa [Fintype.card_fin] using Finset.card_le_univ T
        have hsub_cast : ((N - T.card : ℕ) : ℝ) = (N : ℝ) - (T.card : ℝ) := Nat.cast_sub hle
        rw [hTc, hsub_cast, sub_sub_cancel, mul_comm]
    have hpart := Finset.sum_filter_add_sum_filter_not 𝒜 (fun S ↦ i₀ ∈ S)
      (fun T ↦ scpTailTerm M σ T.card * scpTailTerm M σ (N - T.card))
    change (∑ T ∈ 𝒜₀, _) + (∑ T ∈ 𝒜₀c, _) = _ at hpart
    linarith
  have h𝒜_group :
      ∑ T ∈ 𝒜, scpTailTerm M σ T.card * scpTailTerm M σ (N - T.card) =
        ∑ K ∈ Finset.Icc M (N - M),
          (N.choose K : ℝ) * (scpTailTerm M σ K * scpTailTerm M σ (N - K)) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := 𝒜) (t := Finset.Icc M (N - M)) (g := Finset.card)
      (f := fun T ↦ scpTailTerm M σ T.card * scpTailTerm M σ (N - T.card))
      (fun T hT ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hT).2)
    rw [← hfib]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hK_bounds := Finset.mem_Icc.mp hK
    have hfilt_eq : 𝒜.filter (fun T ↦ T.card = K) = Finset.powersetCard K Finset.univ := by
      ext T
      simp only [𝒜, Finset.mem_filter, Finset.mem_univ, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hK_bounds, h⟩⟩
    rw [hfilt_eq]
    have hsum_c :
        ∑ T ∈ Finset.powersetCard K (Finset.univ : Finset (Fin N)),
          scpTailTerm M σ T.card * scpTailTerm M σ (N - T.card) =
          ∑ _T ∈ Finset.powersetCard K (Finset.univ : Finset (Fin N)),
            scpTailTerm M σ K * scpTailTerm M σ (N - K) :=
      Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_powersetCard.mp hT).2]
    rw [hsum_c, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hbound2 :
      μ.real (⋃ T ∈ 𝒜₀, bad T ∩ bad Tᶜ) ≤
        (1 / 2 : ℝ) * ∑ K ∈ Finset.Icc M (N - M),
          (N.choose K : ℝ) * (scpTailTerm M σ K * scpTailTerm M σ (N - K)) := by
    calc μ.real (⋃ T ∈ 𝒜₀, bad T ∩ bad Tᶜ)
        ≤ ∑ T ∈ 𝒜₀, μ.real (bad T ∩ bad Tᶜ) := measureReal_biUnion_finset_le 𝒜₀ _
      _ ≤ ∑ T ∈ 𝒜₀, scpTailTerm M σ T.card * scpTailTerm M σ (N - T.card) :=
          Finset.sum_le_sum fun T hT ↦
            let hT' := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
            measureReal_subframeBad_inter_compl_le hM hT'.1 hT'.2 hσ
      _ = (1 / 2 : ℝ) * ∑ K ∈ Finset.Icc M (N - M),
            (N.choose K : ℝ) * (scpTailTerm M σ K * scpTailTerm M σ (N - K)) := by
          linarith [h𝒜_eq, h𝒜_group]
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hbound1 hbound2))

private lemma log_scpTailTerm_eq {M : ℕ} (hM : 1 ≤ M) {σ y : ℝ} (hσ : 0 < σ)
    (hy : (M : ℝ) ≤ y) :
    Real.log (scpTailTerm M σ y) =
      (y - (M : ℝ) + 1) * Real.log σ +
        (((y - (M : ℝ) + 1) / 2) * Real.log y - Real.log (Real.Gamma (y - (M : ℝ) + 2))) := by
  have hy0 : 0 < y := lt_of_lt_of_le (Nat.cast_pos.mpr hM) hy
  have hgam : 0 < Real.Gamma (y - (M : ℝ) + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hbase : 0 < σ * Real.sqrt y := mul_pos hσ (Real.sqrt_pos.mpr hy0)
  rw [scpTailTerm, Real.log_mul (inv_pos.mpr hgam).ne' (Real.rpow_pos_of_pos hbase _).ne',
    Real.log_inv, Real.log_rpow hbase, Real.log_mul hσ.ne' (Real.sqrt_pos.mpr hy0).ne',
    Real.log_sqrt hy0.le]
  ring

private lemma concaveOn_psi_approx {M N n : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N)
    (hn : Nat.ceil (((N : ℝ) + 2) ^ 2 * ((N : ℝ) + 3)) ≤ n) :
    ConcaveOn ℝ (Set.Icc (M : ℝ) (N : ℝ)) (fun y ↦
      ((y - (M : ℝ) + 1) / 2) * Real.log y -
        Real.BohrMollerup.logGammaSeq (y - (M : ℝ) + 2) n) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let ψn : ℝ → ℝ := fun y ↦
    ((y - (M : ℝ) + 1) / 2) * Real.log y - Real.BohrMollerup.logGammaSeq (y - (M : ℝ) + 2) n
  let ψn' : ℝ → ℝ := fun y ↦
    (1 / 2 : ℝ) * Real.log y + 1 / 2 - ((M : ℝ) - 1) / 2 * y⁻¹ - Real.log n +
      ∑ j ∈ Finset.range (n + 1), (y - (M : ℝ) + 2 + j)⁻¹
  let ψn'' : ℝ → ℝ := fun y ↦
    (1 / 2 : ℝ) * y⁻¹ + ((M : ℝ) - 1) / 2 * (y ^ 2)⁻¹ -
      ∑ j ∈ Finset.range (n + 1), ((y - (M : ℝ) + 2 + j) ^ 2)⁻¹
  have hz_pos : ∀ {y : ℝ}, (M : ℝ) ≤ y → ∀ j : ℕ, 0 < y - (M : ℝ) + 2 + (j : ℝ) := by
    intro y hy j; have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  have hderiv1_all : ∀ y ∈ Set.Icc (M : ℝ) (N : ℝ), HasDerivAt ψn (ψn' y) y := fun y hy ↦ by
    have hy0 : y ≠ 0 := (lt_of_lt_of_le hMpos hy.1).ne'
    have h1 : HasDerivAt (fun t ↦ ((t - (M : ℝ) + 1) / 2) * Real.log t)
        ((1 / 2 : ℝ) * Real.log y + ((y - (M : ℝ) + 1) / 2) * y⁻¹) y := by
      have hu : HasDerivAt (fun t : ℝ ↦ (t - (M : ℝ) + 1) / 2) (1 / 2) y := by
        simpa using (((hasDerivAt_id y).sub_const (M : ℝ)).add_const (1 : ℝ)).div_const 2
      exact hu.mul (Real.hasDerivAt_log hy0)
    have h2 : HasDerivAt (fun t ↦ (t - (M : ℝ) + 2) * Real.log n + Real.log (Nat.factorial n))
        (1 * Real.log n) y := by
      have hu : HasDerivAt (fun t : ℝ ↦ t - (M : ℝ) + 2) 1 y := by
        simpa using ((hasDerivAt_id y).sub_const (M : ℝ)).add_const (2 : ℝ)
      simpa using (hu.mul_const (Real.log n)).add_const (Real.log (Nat.factorial n))
    have h3 : HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.range (n + 1), Real.log (t - (M : ℝ) + 2 + j))
        (∑ j ∈ Finset.range (n + 1), (y - (M : ℝ) + 2 + j)⁻¹) y :=
      HasDerivAt.fun_sum fun j _ ↦ by
        have hu : HasDerivAt (fun t : ℝ ↦ t - (M : ℝ) + 2 + (j : ℝ)) 1 y := by
          simpa using (((hasDerivAt_id y).sub_const (M : ℝ)).add_const (2 : ℝ)).add_const (j : ℝ)
        simpa using hu.log (hz_pos hy.1 j).ne'
    have hseq_eq : ψn = fun t ↦ ((t - (M : ℝ) + 1) / 2) * Real.log t -
        (((t - (M : ℝ) + 2) * Real.log n + Real.log (Nat.factorial n)) -
          ∑ j ∈ Finset.range (n + 1), Real.log (t - (M : ℝ) + 2 + j)) := by
      funext t; simp [ψn, Real.BohrMollerup.logGammaSeq]
    have hval : (1 / 2 : ℝ) * Real.log y + ((y - (M : ℝ) + 1) / 2) * y⁻¹ -
        (1 * Real.log n - ∑ j ∈ Finset.range (n + 1), (y - (M : ℝ) + 2 + j)⁻¹) = ψn' y := by
      simp only [ψn']; field_simp [hy0]; ring
    rw [hseq_eq, ← hval]
    exact h1.sub (h2.sub h3)
  have hcont : ContinuousOn ψn (Set.Icc (M : ℝ) (N : ℝ)) :=
    fun y hy ↦ (hderiv1_all y hy).continuousAt.continuousWithinAt
  have hderiv1 : ∀ y ∈ interior (Set.Icc (M : ℝ) (N : ℝ)),
      HasDerivWithinAt ψn (ψn' y) (interior (Set.Icc (M : ℝ) (N : ℝ))) y :=
    fun y hy ↦ (hderiv1_all y (interior_subset hy)).hasDerivWithinAt
  have hderiv2 : ∀ y ∈ interior (Set.Icc (M : ℝ) (N : ℝ)),
      HasDerivWithinAt ψn' (ψn'' y) (interior (Set.Icc (M : ℝ) (N : ℝ))) y := fun y hy ↦ by
    rw [interior_Icc] at hy
    have hy0 : y ≠ 0 := (lt_trans hMpos hy.1).ne'
    have h1 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log t + 1 / 2) ((1 / 2 : ℝ) * y⁻¹) y := by
      simpa using ((Real.hasDerivAt_log hy0).const_mul (1 / 2 : ℝ)).add_const (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun t ↦ ((M : ℝ) - 1) / 2 * t⁻¹)
        (((M : ℝ) - 1) / 2 * (-(y ^ 2)⁻¹)) y :=
      (hasDerivAt_inv hy0).const_mul (((M : ℝ) - 1) / 2)
    have h4 : HasDerivAt
        (fun t ↦ ∑ j ∈ Finset.range (n + 1), (t - (M : ℝ) + 2 + j)⁻¹)
        (∑ j ∈ Finset.range (n + 1), -((y - (M : ℝ) + 2 + j) ^ 2)⁻¹) y :=
      HasDerivAt.fun_sum fun j _ ↦ by
        have hu : HasDerivAt (fun t : ℝ ↦ t - (M : ℝ) + 2 + (j : ℝ)) 1 y := by
          simpa using (((hasDerivAt_id y).sub_const (M : ℝ)).add_const (2 : ℝ)).add_const (j : ℝ)
        have hd := hu.inv (hz_pos hy.1.le j).ne'
        simp only [neg_div, one_div] at hd
        convert hd
    have hval : (1 / 2 : ℝ) * y⁻¹ - ((M : ℝ) - 1) / 2 * -(y ^ 2)⁻¹ - 0 +
        ∑ j ∈ Finset.range (n + 1), -((y - (M : ℝ) + 2 + j) ^ 2)⁻¹ = ψn'' y := by
      simp only [ψn'', Finset.sum_neg_distrib]; ring
    rw [← hval]
    exact (((h1.sub h2).sub (hasDerivAt_const y _)).add h4).hasDerivWithinAt
  have hnonpos : ∀ y ∈ interior (Set.Icc (M : ℝ) (N : ℝ)), ψn'' y ≤ 0 := fun y hy ↦ by
    rw [interior_Icc] at hy
    have hy_ge1 : 1 ≤ y := le_trans (by exact_mod_cast hM) hy.1.le
    have hy_pos : 0 < y := by linarith
    let z : ℝ := y - (M : ℝ) + 2
    have hz_pos : 0 < z := by dsimp [z]; linarith [hy.1]
    have hz_ub : z ≤ (N : ℝ) + 2 := by
      have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      dsimp [z]; linarith [hy.2]
    have hsum_ge : (z ^ 2)⁻¹ + (z + 1)⁻¹ - (z + 1 + n)⁻¹ ≤
        ∑ j ∈ Finset.range (n + 1), ((z + j) ^ 2)⁻¹ := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, add_zero]
      have htel : (z + 1)⁻¹ - (z + 1 + n)⁻¹ =
          ∑ k ∈ Finset.range n, ((z + 1 + k)⁻¹ - (z + 1 + ((k + 1 : ℕ) : ℝ))⁻¹) := by
        simpa using (Finset.sum_range_sub' (fun k : ℕ ↦ (z + 1 + (k : ℝ))⁻¹) n).symm
      have htail : (z + 1)⁻¹ - (z + 1 + n)⁻¹ ≤
          ∑ k ∈ Finset.range n, ((z + ((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
        rw [htel]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hzk : 0 < z + 1 + (k : ℝ) := by positivity
        rw [show z + ((k + 1 : ℕ) : ℝ) = z + 1 + (k : ℝ) by push_cast; ring,
          show z + 1 + ((k + 1 : ℕ) : ℝ) = z + 1 + (k : ℝ) + 1 by push_cast; ring]
        have hdiff : (z + 1 + (k : ℝ))⁻¹ - (z + 1 + (k : ℝ) + 1)⁻¹ =
            ((z + 1 + (k : ℝ)) * (z + 1 + (k : ℝ) + 1))⁻¹ := by
          field_simp [hzk.ne', (show z + 1 + (k : ℝ) + 1 ≠ 0 by positivity)]; ring
        rw [hdiff]
        exact inv_anti₀ (sq_pos_of_pos hzk) (by nlinarith)
      linarith
    have hcmp1 : (1 / 2 : ℝ) * y⁻¹ + ((M : ℝ) - 1) / 2 * (y ^ 2)⁻¹ ≤ z⁻¹ := by
      have hz0 : y - (M : ℝ) + 2 ≠ 0 := by dsimp [z] at hz_pos; exact hz_pos.ne'
      rw [← sub_nonneg, show z⁻¹ - ((1 / 2 : ℝ) * y⁻¹ + ((M : ℝ) - 1) / 2 * (y ^ 2)⁻¹) =
          (y * (y - 1) + ((M : ℝ) - 1) * ((M : ℝ) - 2)) / (2 * y ^ 2 * z) by
            dsimp [z]; field_simp [hy_pos.ne', hz0]; ring]
      have hM_term : 0 ≤ ((M : ℝ) - 1) * ((M : ℝ) - 2) := by
        rcases eq_or_lt_of_le hM with rfl | hM2
        · norm_num
        · have hM2' : (2 : ℝ) ≤ M := by exact_mod_cast hM2
          exact mul_nonneg (by linarith) (by linarith)
      exact div_nonneg (add_nonneg (mul_nonneg hy_pos.le (by linarith)) hM_term) (by positivity)
    have hcmp2 : z⁻¹ ≤ (z ^ 2)⁻¹ + (z + 1)⁻¹ - (z + 1 + n)⁻¹ := by
      have hn_real : ((N : ℝ) + 2) ^ 2 * ((N : ℝ) + 3) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hzn : z ^ 2 * (z + 1) ≤ z + 1 + (n : ℝ) := by
        have hz2 : z ^ 2 ≤ ((N : ℝ) + 2) ^ 2 := by nlinarith [hz_pos, hz_ub]
        have h1 : z ^ 2 * (z + 1) ≤ ((N : ℝ) + 2) ^ 2 * ((N : ℝ) + 3) := by
          nlinarith [hz_pos, hz_ub, hz2]
        linarith
      have hinv_le := inv_anti₀ (by positivity : 0 < z ^ 2 * (z + 1)) hzn
      have hid : (z ^ 2)⁻¹ + (z + 1)⁻¹ - z⁻¹ = (z ^ 2 * (z + 1))⁻¹ := by
        field_simp [hz_pos.ne', (show z + 1 ≠ 0 by positivity)]; ring
      linarith
    have hsum_eq : ∑ j ∈ Finset.range (n + 1), ((y - (M : ℝ) + 2 + j) ^ 2)⁻¹ =
        ∑ j ∈ Finset.range (n + 1), ((z + j) ^ 2)⁻¹ :=
      Finset.sum_congr rfl fun j _ ↦ by simp [z]
    dsimp [ψn'']; rw [hsum_eq]; linarith
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (M : ℝ) (N : ℝ)) hcont hderiv1 hderiv2
    hnonpos

private lemma scpTailTerm_mul_compl_le {M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N)
    {σ x : ℝ} (hσ : 0 < σ) (hx1 : (M : ℝ) ≤ x) (hx2 : x ≤ (N : ℝ) - M) :
    scpTailTerm M σ x * scpTailTerm M σ ((N : ℝ) - x) ≤ scpTailTerm M σ ((N : ℝ) / 2) ^ 2 := by
  let ψ : ℝ → ℝ := fun y ↦
    ((y - (M : ℝ) + 1) / 2) * Real.log y - Real.log (Real.Gamma (y - (M : ℝ) + 2))
  let ψn : ℕ → ℝ → ℝ := fun n y ↦
    ((y - (M : ℝ) + 1) / 2) * Real.log y - Real.BohrMollerup.logGammaSeq (y - (M : ℝ) + 2) n
  let N₀ : ℕ := Nat.ceil (((N : ℝ) + 2) ^ 2 * ((N : ℝ) + 3))
  have hlim : ∀ y ∈ Set.Icc (M : ℝ) (N : ℝ),
      Filter.Tendsto (fun n ↦ ψn n y) Filter.atTop (𝓝 (ψ y)) := fun y hy ↦ by
    have hz : 0 < y - (M : ℝ) + 2 := by
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith [hy.1]
    exact tendsto_const_nhds.sub (Real.BohrMollerup.tendsto_log_gamma hz)
  have hconc : ConcaveOn ℝ (Set.Icc (M : ℝ) (N : ℝ)) ψ := by
    refine ⟨convex_Icc (M : ℝ) (N : ℝ), fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have hmid := (convex_Icc (M : ℝ) (N : ℝ)) hx₁ hx₂ ha hb hab
    have hle_ev : ∀ᶠ n in Filter.atTop, a • ψn n x₁ + b • ψn n x₂ ≤ ψn n (a • x₁ + b • x₂) :=
      Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦
        (concaveOn_psi_approx hM hN hn).2 hx₁ hx₂ ha hb hab⟩
    exact le_of_tendsto_of_tendsto
      (((hlim x₁ hx₁).const_smul a).add ((hlim x₂ hx₂).const_smul b)) (hlim _ hmid) hle_ev
  have hx_mem : x ∈ Set.Icc (M : ℝ) (N : ℝ) := ⟨hx1, by linarith⟩
  have hcx_mem : (N : ℝ) - x ∈ Set.Icc (M : ℝ) (N : ℝ) := ⟨by linarith, by linarith⟩
  have hmid_eq : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((N : ℝ) - x) = (N : ℝ) / 2 := by
    simp only [smul_eq_mul]; ring
  have hconc_mid := hconc.2 hx_mem hcx_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid_eq] at hconc_mid
  simp only [smul_eq_mul] at hconc_mid
  have hhalf_le : (M : ℝ) ≤ (N : ℝ) / 2 := by
    have h2MN : 2 * (M : ℝ) < (N : ℝ) := by exact_mod_cast hN
    linarith
  have hlog_ineq : Real.log (scpTailTerm M σ x * scpTailTerm M σ ((N : ℝ) - x)) ≤
      Real.log (scpTailTerm M σ ((N : ℝ) / 2) ^ 2) := by
    rw [Real.log_mul (scpTailTerm_pos hσ hx1 hM).ne' (scpTailTerm_pos hσ hcx_mem.1 hM).ne',
      Real.log_pow, log_scpTailTerm_eq hM hσ hx1, log_scpTailTerm_eq hM hσ hcx_mem.1,
      log_scpTailTerm_eq hM hσ hhalf_le]
    dsimp [ψ] at hconc_mid
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rwa [Real.exp_log (mul_pos (scpTailTerm_pos hσ hx1 hM) (scpTailTerm_pos hσ hcx_mem.1 hM)),
    Real.exp_log (sq_pos_of_pos (scpTailTerm_pos hσ hhalf_le hM))] at hexp

private lemma nat_ge_two_ind {P : ℕ → Prop} (h2 : P 2) (h3 : P 3)
    (hstep : ∀ d, 2 ≤ d → P d → P (d + 2)) : ∀ d, 2 ≤ d → P d
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => h2
  | 3, _ => h3
  | d + 4, _ => hstep (d + 2) (by omega) (nat_ge_two_ind h2 h3 hstep (d + 2) (by omega))

private lemma two_rpow_half_mul_gamma_sq_le_gamma {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ^ ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2 + 1)) ^ 2 ≤ Real.Gamma ((d : ℝ) + 1) := by
  refine nat_ge_two_ind
    (P := fun d : ℕ ↦
      (2 : ℝ) ^ ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2 + 1)) ^ 2 ≤ Real.Gamma ((d : ℝ) + 1))
    ?_ ?_ (fun k hk ih ↦ ?_) d hd
  · norm_num [show (2 : ℝ) + 1 = ((2 + 1 : ℕ) : ℝ) by norm_num, Real.Gamma_nat_eq_factorial]
  · push_cast
    have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hgam32 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hgam4 : Real.Gamma ((3 : ℝ) + 1) = 6 := by
      rw [show (3 : ℝ) + 1 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [h2, hgam32, hgam4, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.sqrt_nonneg 2, Real.pi_pos]
  · let m : ℝ := (k : ℝ) / 2
    have hm : 1 ≤ m := by
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      dsimp [m]; linarith
    have hcast1 : (((k + 2 : ℕ) : ℝ) / 2) = m + 1 := by push_cast [m]; ring
    have hcast2 : (((k + 2 : ℕ) : ℝ) + 1) = ((k : ℝ) + 2) + 1 := by push_cast; ring
    rw [hcast1, hcast2, Real.rpow_add zero_lt_two, Real.rpow_one,
      Real.Gamma_add_one (by linarith : (m + 1) ≠ 0),
      Real.Gamma_add_one (by positivity : ((k : ℝ) + 2) ≠ 0),
      show (k : ℝ) + 2 = (k : ℝ) + 1 + 1 by ring,
      Real.Gamma_add_one (by positivity : ((k : ℝ) + 1) ≠ 0)]
    have hmult : 2 * (m + 1) ^ 2 ≤ ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1) := by
      rw [show (k : ℝ) = 2 * m by dsimp [m]; ring]; nlinarith
    calc (2 : ℝ) ^ m * 2 * ((m + 1) * Real.Gamma (m + 1)) ^ 2
        = (2 * (m + 1) ^ 2) * ((2 : ℝ) ^ m * (Real.Gamma (m + 1)) ^ 2) := by ring
      _ ≤ ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) :=
          mul_le_mul hmult ih (by positivity) (by positivity)
      _ = ((k : ℝ) + 1 + 1) * (((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1)) := by ring

private lemma scpTailTerm_boundary_le {M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N)
    {σ : ℝ} (hσ : 0 < σ) :
    scpTailTerm M σ ((N : ℝ) - (M : ℝ) + 1) ≤ scpTailTerm M σ ((N : ℝ) / 2) ^ 2 := by
  let d : ℕ := N - 2 * M + 2
  have hd2 : 2 ≤ d := by dsimp [d]; omega
  let m : ℝ := (d : ℝ) / 2
  have hd_real : (d : ℝ) = (N : ℝ) - 2 * (M : ℝ) + 2 := by
    have h2MN : 2 * M ≤ N := by omega
    dsimp [d]; rw [Nat.cast_add, Nat.cast_sub h2MN]; push_cast; ring
  have h2m_eq : 2 * m = (d : ℝ) := by dsimp [m]; ring
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNM_le : (N : ℝ) - (M : ℝ) + 1 ≤ (N : ℝ) := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hlhs_le : scpTailTerm M σ ((N : ℝ) - (M : ℝ) + 1) ≤
      (Real.Gamma ((d : ℝ) + 1))⁻¹ * (σ * Real.sqrt (N : ℝ)) ^ (d : ℝ) := by
    have hlhs_eq : scpTailTerm M σ ((N : ℝ) - (M : ℝ) + 1) =
        (Real.Gamma ((d : ℝ) + 1))⁻¹ * (σ * Real.sqrt ((N : ℝ) - (M : ℝ) + 1)) ^ (d : ℝ) := by
      simp only [scpTailTerm]; congr 2
      · congr 1; linarith
      · linarith
    rw [hlhs_eq]
    gcongr
  have hrhs_eq : scpTailTerm M σ ((N : ℝ) / 2) ^ 2 =
      ((2 : ℝ) ^ m * (Real.Gamma (m + 1)) ^ 2)⁻¹ * (σ * Real.sqrt (N : ℝ)) ^ (d : ℝ) := by
    have hbase : scpTailTerm M σ ((N : ℝ) / 2) =
        (Real.Gamma (m + 1))⁻¹ * (σ * (Real.sqrt (N : ℝ) / Real.sqrt 2)) ^ m := by
      simp only [scpTailTerm]
      rw [show (N : ℝ) / 2 - (M : ℝ) + 2 = m + 1 by linarith,
        show (N : ℝ) / 2 - (M : ℝ) + 1 = m by linarith, Real.sqrt_div hNpos.le]
    rw [hbase, mul_pow, inv_pow, mul_inv]
    have hpow2 : ((σ * (Real.sqrt (N : ℝ) / Real.sqrt 2)) ^ m) ^ 2 =
        (σ * Real.sqrt (N : ℝ)) ^ (d : ℝ) / (2 : ℝ) ^ m := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm m 2, h2m_eq,
        show σ * (Real.sqrt (N : ℝ) / Real.sqrt 2) = (σ * Real.sqrt (N : ℝ)) / Real.sqrt 2 by ring,
        Real.div_rpow (by positivity) (Real.sqrt_nonneg 2)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
        show (1 / 2 : ℝ) * (d : ℝ) = m by linarith]
    rw [hpow2]; ring
  rw [hrhs_eq]
  have hgam_inv : (Real.Gamma ((d : ℝ) + 1))⁻¹ ≤ ((2 : ℝ) ^ m * (Real.Gamma (m + 1)) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by simpa [m] using two_rpow_half_mul_gamma_sq_le_gamma hd2)
  exact hlhs_le.trans (mul_le_mul_of_nonneg_right hgam_inv (by positivity))

private lemma exp_mul_div_rpow_le_gamma {d : ℕ} (hd : 2 ≤ d) :
    Real.exp 1 * (((d : ℝ) / 2) / Real.exp 1) ^ ((d : ℝ) / 2) ≤ Real.Gamma ((d : ℝ) / 2 + 1) := by
  refine nat_ge_two_ind
    (P := fun d : ℕ ↦
      Real.exp 1 * (((d : ℝ) / 2) / Real.exp 1) ^ ((d : ℝ) / 2) ≤ Real.Gamma ((d : ℝ) / 2 + 1))
    ?_ ?_ (fun k hk ih ↦ ?_) d hd
  · have h1 : Real.exp 1 * (((2 : ℝ) / 2) / Real.exp 1) ^ ((2 : ℝ) / 2) = 1 := by norm_num
    have h2 : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
      rw [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    linarith
  · push_cast
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hgam : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 + 1 = (1 / 2 + 1) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hexp32 : ∀ a : ℝ, 0 < a → a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := fun a ha ↦ by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hlhs : Real.exp 1 * (((3 : ℝ) / 2) / Real.exp 1) ^ ((3 : ℝ) / 2) =
        (3 / 2 : ℝ) * (Real.sqrt (3 / 2) / Real.sqrt (Real.exp 1)) := by
      rw [hexp32 _ (by positivity), Real.sqrt_div (by norm_num)]
      field_simp [he_pos.ne']
    rw [hgam, hlhs]
    have h6_le : 6 ≤ Real.exp 1 * Real.pi := by
      have he2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have hsqrt6 : 2 * Real.sqrt (3 / 2) ≤ Real.sqrt (Real.exp 1) * Real.sqrt Real.pi := by
      have h1 : 2 * Real.sqrt (3 / 2) = Real.sqrt 6 := by
        calc 2 * Real.sqrt (3 / 2) = Real.sqrt (2 ^ 2) * Real.sqrt (3 / 2) := by
              rw [Real.sqrt_sq zero_le_two]
          _ = Real.sqrt (2 ^ 2 * (3 / 2)) := (Real.sqrt_mul (by norm_num) (3 / 2)).symm
          _ = Real.sqrt 6 := by norm_num
      rw [h1, ← Real.sqrt_mul he_pos.le]
      exact Real.sqrt_le_sqrt h6_le
    rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr he_pos)]
    linarith
  · let m : ℝ := (k : ℝ) / 2
    have hm : 0 < m := by
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      dsimp [m]; linarith
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hadd_le : (m + 1) / m ≤ Real.exp (m⁻¹) := by
      rw [show (m + 1) / m = m⁻¹ + 1 by field_simp [hm.ne']; ring]
      exact Real.add_one_le_exp (m⁻¹)
    have hpow_le : ((m + 1) / m) ^ m ≤ Real.exp 1 := by
      calc ((m + 1) / m) ^ m
          ≤ (Real.exp (m⁻¹)) ^ m := Real.rpow_le_rpow (by positivity) hadd_le hm.le
        _ = Real.exp (m⁻¹ * m) := by rw [← Real.exp_mul]
        _ = Real.exp 1 := by rw [inv_mul_cancel₀ hm.ne']
    have hpow_mul : ((m + 1) / Real.exp 1) ^ m ≤ Real.exp 1 * (m / Real.exp 1) ^ m := by
      rw [show (m + 1) / Real.exp 1 = ((m + 1) / m) * (m / Real.exp 1) by
          field_simp [hm.ne', he_pos.ne'], Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    have hcast1 : (((k + 2 : ℕ) : ℝ) / 2) = m + 1 := by push_cast [m]; ring
    rw [hcast1, Real.Gamma_add_one (by linarith : (m + 1) ≠ 0),
      Real.rpow_add (by positivity : 0 < (m + 1) / Real.exp 1), Real.rpow_one]
    calc Real.exp 1 * (((m + 1) / Real.exp 1) ^ m * ((m + 1) / Real.exp 1))
        = (m + 1) * ((m + 1) / Real.exp 1) ^ m := by field_simp [he_pos.ne']
      _ ≤ (m + 1) * (Real.exp 1 * (m / Real.exp 1) ^ m) :=
          mul_le_mul_of_nonneg_left hpow_mul (by linarith)
      _ ≤ (m + 1) * Real.Gamma (m + 1) := mul_le_mul_of_nonneg_left ih (by linarith)

private lemma choose_sum_le_two_pow {M N : ℕ} (hM : 1 ≤ M) (hN : 2 * M < N) :
    (N.choose (N - M + 1) : ℝ) +
        (1 / 2 : ℝ) * ∑ K ∈ Finset.Icc M (N - M), (N.choose K : ℝ) ≤
      (2 : ℝ) ^ (N - 1) := by
  have hsymm : N.choose (M - 1) = N.choose (N - M + 1) := by
    rw [← Nat.choose_symm (by omega : M - 1 ≤ N)]; congr 1; omega
  have hsplit :
      ∑ K ∈ Finset.Icc (M - 1) (N - M + 1), (N.choose K : ℝ) =
        (N.choose (M - 1) : ℝ) + (∑ K ∈ Finset.Icc M (N - M), (N.choose K : ℝ)) +
          (N.choose (N - M + 1) : ℝ) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : M - 1 ≤ N - M + 1),
      show Finset.Ioc (M - 1) (N - M + 1) = Finset.Icc M (N - M + 1) by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
      ← Finset.sum_Ico_add_eq_sum_Icc (by omega : M ≤ N - M + 1),
      show Finset.Ico M (N - M + 1) = Finset.Icc M (N - M) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
    ring
  have hsub : Finset.Icc (M - 1) (N - M + 1) ⊆ Finset.range (N + 1) := fun k hk ↦ by
    simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  have hsum_range : ∑ K ∈ Finset.range (N + 1), (N.choose K : ℝ) = (2 : ℝ) ^ N := by
    exact_mod_cast Nat.sum_range_choose N
  have hsum_le : ∑ K ∈ Finset.Icc (M - 1) (N - M + 1), (N.choose K : ℝ) ≤ (2 : ℝ) ^ N :=
    hsum_range ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
  have h2pow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
  have hsymmR : (N.choose (M - 1) : ℝ) = (N.choose (N - M + 1) : ℝ) := by exact_mod_cast hsymm
  linarith

/-- Complement upper-tail bound for the random Gaussian `σ`-strong complement property:
for all `1 ≤ M`, `2 * M < N` (both even and odd `N`), and `0 < ε`, a standard Gaussian
`M × N` matrix fails to satisfy `IsStrongComplementProperty (gaussianSCPConst M N ε)` with
probability at most `exp (-ε * M)`. -/
theorem measureReal_not_isStrongComplementProperty_stdGaussianMatrix_le {M N : ℕ}
    (hM : 1 ≤ M) (hN : 2 * M < N) {ε : ℝ} (hε : 0 < ε) :
    (TauCeti.Probability.stdGaussianMatrix M N).real
        {G | ¬ IsStrongComplementProperty (gaussianSCPConst M N ε) (matrixCols G)} ≤
      Real.exp (-ε * (M : ℝ)) := by
  let σ : ℝ := gaussianSCPConst M N ε
  have hσ : 0 < σ := gaussianSCPConst_pos hM hN ε
  have hmid : ∀ K ∈ Finset.Icc M (N - M),
      scpTailTerm M σ K * scpTailTerm M σ (N - K) ≤ scpTailTerm M σ ((N : ℝ) / 2) ^ 2 := by
    intro K hK
    have hK' := Finset.mem_Icc.mp hK
    exact scpTailTerm_mul_compl_le hM hN hσ (by exact_mod_cast hK'.1)
      (by have h1 : (K : ℝ) + (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : K + M ≤ N)
          linarith)
  have hstep1 :
      (N.choose (N - M + 1) : ℝ) * scpTailTerm M σ (N - M + 1) +
          (1 / 2 : ℝ) * ∑ K ∈ Finset.Icc M (N - M),
            (N.choose K : ℝ) * (scpTailTerm M σ K * scpTailTerm M σ (N - K)) ≤
        (2 : ℝ) ^ (N - 1) * scpTailTerm M σ ((N : ℝ) / 2) ^ 2 := by
    have hterm_sum :
        ∑ K ∈ Finset.Icc M (N - M),
            (N.choose K : ℝ) * (scpTailTerm M σ K * scpTailTerm M σ (N - K)) ≤
          (∑ K ∈ Finset.Icc M (N - M), (N.choose K : ℝ)) * scpTailTerm M σ ((N : ℝ) / 2) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun K hK ↦
        mul_le_mul_of_nonneg_left (hmid K hK) (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left (scpTailTerm_boundary_le hM hN hσ)
      (Nat.cast_nonneg (N.choose (N - M + 1)))
    have h3 := mul_le_mul_of_nonneg_right (choose_sum_le_two_pow hM hN)
      (sq_nonneg (scpTailTerm M σ ((N : ℝ) / 2)))
    linarith
  let d : ℕ := N - 2 * M + 2
  let m : ℝ := (d : ℝ) / 2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hd_real : (d : ℝ) = (N : ℝ) - 2 * (M : ℝ) + 2 := by
    dsimp [d]; rw [Nat.cast_add, Nat.cast_sub (by omega : 2 * M ≤ N)]; push_cast; ring
  have h2m_eq : 2 * m = (d : ℝ) := by dsimp [m]; ring
  have hgam_inv :
      (Real.Gamma (m + 1))⁻¹ ^ 2 ≤
        ((Real.exp 1) ^ 2)⁻¹ * (2 * Real.exp 1 / (d : ℝ)) ^ (d : ℕ) := by
    have hst_inv : (Real.Gamma (m + 1))⁻¹ ≤ (Real.exp 1 * (m / Real.exp 1) ^ m)⁻¹ :=
      inv_anti₀ (by positivity) (by simpa [m] using exp_mul_div_rpow_le_gamma (by omega : 2 ≤ d))
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le)
      hst_inv 2
    have hpow : ((Real.exp 1 / m) ^ m) ^ 2 = (2 * Real.exp 1 / (d : ℝ)) ^ (d : ℕ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm m 2, h2m_eq,
        Real.rpow_natCast]
      congr 1; dsimp [m]; ring
    refine hsq.trans_eq ?_
    rw [mul_inv, mul_pow, ← Real.inv_rpow (by positivity), inv_div, hpow, inv_pow]
  have hhalf_sq : scpTailTerm M σ ((N : ℝ) / 2) ^ 2 =
      (Real.Gamma (m + 1))⁻¹ ^ 2 * (σ * (Real.sqrt (N : ℝ) / Real.sqrt 2)) ^ (d : ℕ) := by
    have hbase : scpTailTerm M σ ((N : ℝ) / 2) =
        (Real.Gamma (m + 1))⁻¹ * (σ * (Real.sqrt (N : ℝ) / Real.sqrt 2)) ^ m := by
      simp only [scpTailTerm]
      rw [show (N : ℝ) / 2 - (M : ℝ) + 2 = m + 1 by linarith,
        show (N : ℝ) / 2 - (M : ℝ) + 1 = m by linarith, Real.sqrt_div hNpos.le]
    have hpow2 : ((σ * (Real.sqrt (N : ℝ) / Real.sqrt 2)) ^ m) ^ 2 =
        (σ * (Real.sqrt (N : ℝ) / Real.sqrt 2)) ^ (d : ℕ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm m 2, h2m_eq,
        Real.rpow_natCast]
    rw [hbase, mul_pow, hpow2]
  let R : ℝ := (N : ℝ) / (M : ℝ)
  have hR2 : 0 < R - 2 := by
    have h2MN : 2 * (M : ℝ) < (N : ℝ) := by exact_mod_cast hN
    dsimp [R]; rw [sub_pos, lt_div_iff₀ hMpos]; linarith
  let a : ℝ := Real.exp (-ε / (R - 2)) * (2 : ℝ) ^ (-R / (R - 2))
  have ha_le1 : a ≤ 1 := by
    have h1 : Real.exp (-ε / (R - 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hR2.le)
    have h2 : (2 : ℝ) ^ (-R / (R - 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hNpos.le hMpos.le)) hR2.le)
    exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
  have ha_eq : (2 * Real.exp 1 / (d : ℝ)) * (σ * (Real.sqrt (N : ℝ) / Real.sqrt 2)) = a := by
    dsimp [σ, a]; rw [gaussianSCPConst_def]; dsimp only [R]
    rw [hd_real, Real.exp_add, neg_div, Real.exp_neg, neg_div, Real.rpow_neg zero_le_two]
    have hd_ne : (N : ℝ) - 2 * (M : ℝ) + 2 ≠ 0 := by
      have h2MN : 2 * (M : ℝ) < (N : ℝ) := by exact_mod_cast hN
      linarith
    field_simp [hd_ne, (Real.exp_pos 1).ne', (Real.exp_pos _).ne',
      (Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr hNpos).ne']
    rw [Real.sq_sqrt zero_le_two]
  have had_le : a ^ d ≤ Real.exp (-ε * (M : ℝ)) * ((2 : ℝ) ^ N)⁻¹ := by
    rw [show d = (N - 2 * M) + 2 from rfl, pow_add]
    have hNM_real : ((N - 2 * M : ℕ) : ℝ) = (R - 2) * (M : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * M ≤ N)]; dsimp [R]; push_cast; field_simp [hMpos.ne']
    have ha_NM : a ^ (N - 2 * M) = Real.exp (-ε * (M : ℝ)) * ((2 : ℝ) ^ N)⁻¹ := by
      dsimp [a]
      rw [mul_pow, ← Real.rpow_natCast (Real.exp _), ← Real.exp_mul,
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two, hNM_real]
      have hexp1 : (-ε / (R - 2)) * ((R - 2) * (M : ℝ)) = -ε * (M : ℝ) := by
        field_simp [hR2.ne']
      have hexp2 : (-R / (R - 2)) * ((R - 2) * (M : ℝ)) = -(N : ℝ) := by
        calc (-R / (R - 2)) * ((R - 2) * (M : ℝ)) = -R * (M : ℝ) := by field_simp [hR2.ne']
          _ = -(N : ℝ) := by dsimp [R]; field_simp [hMpos.ne']
      rw [hexp1, hexp2, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    calc a ^ (N - 2 * M) * a ^ 2
        ≤ a ^ (N - 2 * M) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) ha_le1)
          (by positivity)
      _ = Real.exp (-ε * (M : ℝ)) * ((2 : ℝ) ^ N)⁻¹ := by rw [mul_one, ha_NM]
  have hstep2 : (2 : ℝ) ^ (N - 1) * scpTailTerm M σ ((N : ℝ) / 2) ^ 2 ≤
      Real.exp (-ε * (M : ℝ)) := by
    rw [hhalf_sq]
    calc (2 : ℝ) ^ (N - 1) *
          ((Real.Gamma (m + 1))⁻¹ ^ 2 * (σ * (Real.sqrt (N : ℝ) / Real.sqrt 2)) ^ (d : ℕ))
        ≤ (2 : ℝ) ^ (N - 1) *
            (((Real.exp 1) ^ 2)⁻¹ * (2 * Real.exp 1 / (d : ℝ)) ^ (d : ℕ) *
              (σ * (Real.sqrt (N : ℝ) / Real.sqrt 2)) ^ (d : ℕ)) := by gcongr
      _ = (2 : ℝ) ^ (N - 1) * ((Real.exp 1) ^ 2)⁻¹ * a ^ d := by rw [← ha_eq, mul_pow]; ring
      _ ≤ (2 : ℝ) ^ (N - 1) * ((Real.exp 1) ^ 2)⁻¹ *
            (Real.exp (-ε * (M : ℝ)) * ((2 : ℝ) ^ N)⁻¹) := by gcongr
      _ = ((2 : ℝ) ^ (N - 1) / (2 : ℝ) ^ N) * ((Real.exp 1) ^ 2)⁻¹ *
            Real.exp (-ε * (M : ℝ)) := by ring
      _ ≤ 1 * 1 * Real.exp (-ε * (M : ℝ)) := by
            have h2div : (2 : ℝ) ^ (N - 1) / (2 : ℝ) ^ N ≤ 1 := by
              rw [show (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 by
                rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ N)], div_le_one (by positivity)]
              linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (N - 1) by positivity]
            have he2 : ((Real.exp 1) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
              have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one; nlinarith)
            exact mul_le_mul_of_nonneg_right (mul_le_mul h2div he2 (by positivity) (by positivity))
              (Real.exp_pos _).le
      _ = Real.exp (-ε * (M : ℝ)) := by ring
  exact (measureReal_not_isStrongComplementProperty_stdGaussianMatrix_le_sum hM hN hσ).trans
    (hstep1.trans hstep2)

/-- For `1 ≤ M`, `2 * M < N` (arbitrary parity of `N`), and `0 < ε`, a standard real Gaussian
`M × N` matrix satisfies the `σ`-strong complement property with `σ = gaussianSCPConst M N ε`
with probability at least `1 - exp (-ε * M)`. -/
theorem measureReal_isStrongComplementProperty_stdGaussianMatrix_ge {M N : ℕ}
    (hM : 1 ≤ M) (hN : 2 * M < N) {ε : ℝ} (hε : 0 < ε) :
    1 - Real.exp (-ε * (M : ℝ)) ≤
      (TauCeti.Probability.stdGaussianMatrix M N).real
        {G | IsStrongComplementProperty (gaussianSCPConst M N ε) (matrixCols G)} := by
  let μ := TauCeti.Probability.stdGaussianMatrix M N
  let E : Set (Matrix (Fin M) (Fin N) ℝ) :=
    {G | ¬ IsStrongComplementProperty (gaussianSCPConst M N ε) (matrixCols G)}
  have hms := measurableSet_not_isStrongComplementProperty_matrixCols M N (gaussianSCPConst M N ε)
  have hcomp : μ.real E + μ.real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hms]; simp [Measure.real]
  have hEc : Eᶜ = {G | IsStrongComplementProperty (gaussianSCPConst M N ε) (matrixCols G)} := by
    ext G; simp [E]
  rw [← hEc]
  linarith [measureReal_not_isStrongComplementProperty_stdGaussianMatrix_le hM hN hε]

end RandomGaussianSCP

end Papers.arxiv_1302_4618

end
