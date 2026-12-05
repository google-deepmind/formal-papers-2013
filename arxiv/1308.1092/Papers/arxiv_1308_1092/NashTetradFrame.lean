module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott T Alsid, Mario A Serna, "Unifying
   Geometrical Representations of Gauge Theory", arXiv:1308.1092 (v1),
   https://arxiv.org/abs/1308.1092, DOI: https://doi.org/10.1007/s10701-014-9841-x. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Riemannian.NashSmoothProof
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Papers.arxiv_1308_1092.Defs
public import Papers.arxiv_1308_1092.HaagensenJohnsonSpin

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Nash Isometric Embeddings, Tetrad-to-Grassmannian Frames, and Gauss Identities

Formalizes the first half of Section 4 (`\label{sec4}`) of Alsid and Serna (2015), *Unifying
Geometrical Representations of Gauge Theory* (`arXiv:1308.1092v1`), establishing Nash smooth
isometric embedding realizations of hidden spatial metrics (Eq. (15)), the tetrad-to-Grassmannian
frame map and Gram–Schmidt compatibility (Eqs. (16)–(17)), matter-field identifications, and the
Gauss tangent-Christoffel identities.

## Main declarations

- `exists_isIsometricEmbedding_nash_fin`, `exists_coordTangents_nash_embedding`,
  `exists_coordTangents_nash_embedding_tetradMetric`: Nash isometric embedding realization of any
  smooth Riemannian metric and coordinate Gram matrix `tetradMetric (u x)`.
- `tetradToGrassmannianFrame`, `cotangentVec`, `tangentFullRankFrame`,
  `span_tetradToGrassmannianFrame`, `frameSpan_tetradToGrassmannianFrame`,
  `frameSpan_tetradToGrassmannianFrame_eq_orthonormalize`,
  `matterField_tetradToGrassmannianFrame`, `tangentLinearComb_eq_matterField`: mapping between
  tetrads, coordinate tangents, orthonormal Grassmannian frames, and tautological matter fields.
- `partialDeriv_comm_of_contDiffAt`, `partialDeriv_congr_nhds`, `christoffelSymbol_congr_nhds`,
  `christoffelSymbol_symm`, `gauss_tangent_koszul`, `gauss_cotangent_christoffel`,
  `gauss_tangent_christoffel`: Clairaut symmetry and Gauss tangent-Christoffel formulas.

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v1`), Section 4
  (`\label{sec4}`, Eqs. (15)–(17), lines 376–420).
-/

public section

open scoped ContDiff Manifold Matrix Topology
open Bundle PaperLib.Geometry.Riemannian TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

/-- Nash's smooth isometric embedding theorem specialized to smooth second-countable Hausdorff
Riemannian `n`-manifolds modeled on `EuclideanSpace ℝ (Fin n)` (`\label{sec4}`). -/
theorem exists_isIsometricEmbedding_nash_fin {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)] :
    ∃ f : M → EuclideanSpace ℝ (Fin (nashEmbeddingDim n)),
      IsIsometricEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (nashEmbeddingDim n))) ∞ f := by
  have hN : nashEmbeddingDim (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) = nashEmbeddingDim n :=
    congr_arg nashEmbeddingDim finrank_euclideanSpace_fin
  exact hN ▸ TauCeti.exists_isIsometricEmbedding_euclideanSpace_nash_proof
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M)

/-- Coordinate-slice Nash embedding bridge: any smooth Riemannian metric on `Fin n → ℝ` admits a
`C^∞` injective embedding `X : (Fin n → ℝ) → (Fin (nashEmbeddingDim n) → ℝ)` whose induced
`tangentMetric (coordTangents X x)` reproduces the Riemannian inner product at every point. -/
theorem exists_coordTangents_nash_embedding {n : ℕ}
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x)) :
    ∃ X : (Fin n → ℝ) → (Fin (nashEmbeddingDim n) → ℝ),
      ContDiff ℝ ∞ X ∧ Function.Injective X ∧
        ∀ (x : Fin n → ℝ) (j k : Fin n),
          tangentMetric (coordTangents X x) j k =
            g.inner x (Pi.single j 1) (Pi.single k 1) := by
  let _ : RiemannianBundle (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :=
    ⟨g.toRiemannianMetric⟩
  have hN : nashEmbeddingDim (Module.finrank ℝ (Fin n → ℝ)) = nashEmbeddingDim n :=
    congr_arg nashEmbeddingDim (Module.finrank_fin_fun ℝ)
  obtain ⟨f, hf⟩ := hN ▸ TauCeti.exists_isIsometricEmbedding_euclideanSpace_nash_proof
    (I := 𝓘(ℝ, Fin n → ℝ)) (M := Fin n → ℝ)
  refine ⟨fun x r ↦ f x r, ?_, ?_, ?_⟩
  · have hcd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp hf.contMDiff
    exact contDiff_pi.mpr fun r ↦
      ((EuclideanSpace.proj r) : EuclideanSpace ℝ _ →L[ℝ] ℝ).contDiff.comp hcd
  · intro x y hxy
    apply hf.injective
    ext r
    exact congr_fun hxy r
  · intro x j k
    have hinner := hf.inner_mfderiv x (Pi.single j 1) (Pi.single k 1)
    have hg_inner : g.inner x (Pi.single j 1) (Pi.single k 1) =
        @inner ℝ (TangentSpace 𝓘(ℝ, Fin n → ℝ) x) _ (Pi.single j 1) (Pi.single k 1) := rfl
    rw [hg_inner, ← hinner]
    have hcd : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.mp hf.contMDiff
    have hdf : DifferentiableAt ℝ f x := (hcd.differentiable (by simp)).differentiableAt
    have hproj : ∀ i r, coordTangents (fun z q ↦ f z q) x i r =
        (fderiv ℝ f x (Pi.single i 1)) r := by
      intro i r
      have hcomp : HasFDerivAt (fun z q ↦ f z q)
          (ContinuousLinearMap.pi fun q ↦ (EuclideanSpace.proj q).comp (fderiv ℝ f x)) x :=
        hasFDerivAt_pi.mpr fun q ↦
          ((EuclideanSpace.proj q :
            EuclideanSpace ℝ (Fin (nashEmbeddingDim n)) →L[ℝ] ℝ).hasFDerivAt.comp
              x hdf.hasFDerivAt)
      rw [coordTangents_def, partialDeriv_eq_of_hasFDerivAt hcomp]
      rfl
    simp only [tangentMetric_apply, hproj, mfderiv_eq_fderiv]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change _ = (fderiv ℝ f x (Pi.single k 1)) r * (fderiv ℝ f x (Pi.single j 1)) r
    ring

/-- When a smooth Riemannian metric on `Fin n → ℝ` has coordinate Gram matrix `tetradMetric (u x)`,
Nash's theorem yields a `C^∞` injective embedding `X` satisfying Eq. (15):
`tangentMetric (coordTangents X x) = tetradMetric (u x)`. -/
theorem exists_coordTangents_nash_embedding_tetradMetric {n : ℕ}
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin n → ℝ) ∞ (Fin n → ℝ)
      (fun x : Fin n → ℝ ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x))
    (u : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hu : ∀ (x : Fin n → ℝ) (j k : Fin n),
      g.inner x (Pi.single j 1) (Pi.single k 1) = tetradMetric (u x) j k) :
    ∃ X : (Fin n → ℝ) → (Fin (nashEmbeddingDim n) → ℝ),
      ContDiff ℝ ∞ X ∧ Function.Injective X ∧
        ∀ x : Fin n → ℝ, tangentMetric (coordTangents X x) = tetradMetric (u x) := by
  obtain ⟨X, hX_cd, hX_inj, hX_met⟩ := exists_coordTangents_nash_embedding g
  refine ⟨X, hX_cd, hX_inj, fun x ↦ ?_⟩
  ext j k
  rw [hX_met x j k, hu x j k]

private theorem orthonormal_tetradToGrassmannian {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) :
    Orthonormal ℝ fun a : Fin n ↦
      (WithLp.toLp 2 (fun r : Fin N ↦ ∑ i : Fin n, U⁻¹ i a * t i r) :
        EuclideanSpace ℝ (Fin N)) := by
  rw [orthonormal_iff_ite]
  intro a b
  have hdot : (∑ r : Fin N, (∑ i : Fin n, U⁻¹ i a * t i r) * ∑ j : Fin n, U⁻¹ j b * t j r) =
      ((U * U⁻¹)ᵀ * (U * U⁻¹)) a b := by
    have hL : (∑ r : Fin N, (∑ i : Fin n, U⁻¹ i a * t i r) * ∑ j : Fin n, U⁻¹ j b * t j r) =
        ∑ i : Fin n, ∑ j : Fin n, U⁻¹ i a * tangentMetric t i j * U⁻¹ j b := by
      have hexp : ∀ r : Fin N,
          (∑ i : Fin n, U⁻¹ i a * t i r) * ∑ j : Fin n, U⁻¹ j b * t j r =
            ∑ i : Fin n, ∑ j : Fin n, U⁻¹ i a * (t i r * t j r) * U⁻¹ j b := fun r ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tangentMetric_apply, Finset.mul_sum, Finset.sum_mul]
    have hR : ((U * U⁻¹)ᵀ * (U * U⁻¹)) a b =
        ∑ i : Fin n, ∑ j : Fin n, U⁻¹ i a * tetradMetric U i j * U⁻¹ j b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hexp : ∀ c : Fin n,
          (∑ i : Fin n, U c i * U⁻¹ i a) * (∑ j : Fin n, U c j * U⁻¹ j b) =
            ∑ i : Fin n, ∑ j : Fin n, U⁻¹ i a * (U c i * U c j) * U⁻¹ j b := fun c ↦ by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [tetradMetric_apply, Finset.mul_sum, Finset.sum_mul]
    rw [hL, hR, ht]
  have hUU : U * U⁻¹ = 1 := mul_inv_of_det_ne_zero hU
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial]
  have hcomm : (∑ r : Fin N, (∑ j : Fin n, U⁻¹ j b * t j r) * ∑ i : Fin n, U⁻¹ i a * t i r) =
      ∑ r : Fin N, (∑ i : Fin n, U⁻¹ i a * t i r) * ∑ j : Fin n, U⁻¹ j b * t j r :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hcomm, hdot, hUU, Matrix.transpose_one, Matrix.one_mul, Matrix.one_apply]

/-- Mapping from hidden-spatial-geometry coordinate tangents `t_i` and an invertible tetrad `U`
satisfying `tangentMetric t = tetradMetric U` onto an orthonormal Grassmannian frame
`e_a = ∑_i (U⁻¹)_{ia} t_i` (`\label{EqTetradGrassmanMap}`, Eq. (16)). -/
def tetradToGrassmannianFrame {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) : finiteOrthonormalFrame ℝ n N :=
  ⟨fun a r ↦ ∑ i : Fin n, U⁻¹ i a * t i r, orthonormal_tetradToGrassmannian t U ht hU⟩

/-- Underlying coordinate function of `tetradToGrassmannianFrame`. -/
theorem tetradToGrassmannianFrame_def {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) :
    (tetradToGrassmannianFrame t U ht hU).1 = fun a r ↦ ∑ i : Fin n, U⁻¹ i a * t i r := by rfl

@[simp, grind =]
theorem tetradToGrassmannianFrame_apply {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) (a : Fin n) (r : Fin N) :
    (tetradToGrassmannianFrame t U ht hU).1 a r = ∑ i : Fin n, U⁻¹ i a * t i r := by rfl

@[simp]
theorem frameVec_tetradToGrassmannianFrame {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) (a : Fin n) :
    frameVec (tetradToGrassmannianFrame t U ht hU) a =
      ∑ i : Fin n, U⁻¹ i a • (WithLp.toLp 2 (t i) : EuclideanSpace ℝ (Fin N)) := by
  ext r
  simp [frameVec_apply]

@[simp]
theorem frameMatrix_tetradToGrassmannianFrame {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) :
    frameMatrix (tetradToGrassmannianFrame t U ht hU) =
      Matrix.of (fun r i ↦ t i r) * U⁻¹ := by
  ext r a
  simp [Matrix.mul_apply, mul_comm]

/-- Metric-dual tangent vector `t^i = ∑_j g^{ij} t_j` in `Fin N → ℝ` associated with coordinate
tangent vectors `t : Fin n → Fin N → ℝ`. -/
def cotangentVec {n N : ℕ} (t : Fin n → Fin N → ℝ) (i : Fin n) : Fin N → ℝ :=
  fun r ↦ ∑ j : Fin n, (tangentMetric t)⁻¹ i j * t j r

/-- Definitional formula for `cotangentVec`. -/
theorem cotangentVec_def {n N : ℕ} (t : Fin n → Fin N → ℝ) (i : Fin n) :
    cotangentVec t i = fun r ↦ ∑ j : Fin n, (tangentMetric t)⁻¹ i j * t j r := by rfl

@[simp, grind =]
theorem cotangentVec_apply {n N : ℕ} (t : Fin n → Fin N → ℝ) (i : Fin n) (r : Fin N) :
    cotangentVec t i r = ∑ j : Fin n, (tangentMetric t)⁻¹ i j * t j r := by rfl

/-- Duality pairing `∑_r t^i_r t_k^r = δ^i_k` when `tangentMetric t` is nonsingular. -/
theorem cotangentVec_dot_tangent {n N : ℕ} {t : Fin n → Fin N → ℝ}
    (hg : (tangentMetric t).det ≠ 0) (i k : Fin n) :
    (∑ r : Fin N, cotangentVec t i r * t k r) = if i = k then 1 else 0 := by
  have hinv : (tangentMetric t)⁻¹ * tangentMetric t = 1 := inv_mul_of_det_ne_zero hg
  calc
    (∑ r : Fin N, cotangentVec t i r * t k r) =
        ∑ j : Fin n, (tangentMetric t)⁻¹ i j * tangentMetric t j k := by
      simp only [cotangentVec_apply, tangentMetric_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ((tangentMetric t)⁻¹ * tangentMetric t) i k := by rw [Matrix.mul_apply]
    _ = if i = k then 1 else 0 := by rw [hinv, Matrix.one_apply]

/-- Dual tetrad-to-Grassmannian relation `e^a = ∑_i u^a_i t^i` (Eq. (17)). -/
theorem tetradToGrassmannianFrame_eq_sum_cotangentVec {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) (a : Fin n) (r : Fin N) :
    (tetradToGrassmannianFrame t U ht hU).1 a r = ∑ i : Fin n, U a i * cotangentVec t i r := by
  have hUg : U * (tangentMetric t)⁻¹ = (U⁻¹)ᵀ := by
    rw [ht, inv_tetradMetric hU, ← Matrix.mul_assoc, mul_inv_of_det_ne_zero hU, Matrix.one_mul]
  calc
    (tetradToGrassmannianFrame t U ht hU).1 a r = ∑ j : Fin n, (U⁻¹)ᵀ a j * t j r := by
      simp [Matrix.transpose_apply]
    _ = ∑ j : Fin n, (U * (tangentMetric t)⁻¹) a j * t j r := by rw [hUg]
    _ = ∑ i : Fin n, U a i * cotangentVec t i r := by
      simp only [cotangentVec_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Inverse expansion `t_j = ∑_a u^a_j e_a` recovering the coordinate tangents from
`tetradToGrassmannianFrame`. -/
theorem tangent_eq_sum_tetradToGrassmannianFrame {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) (j : Fin n) (r : Fin N) :
    t j r = ∑ a : Fin n, U a j * (tetradToGrassmannianFrame t U ht hU).1 a r := by
  have hU_inv : U⁻¹ * U = 1 := inv_mul_of_det_ne_zero hU
  calc
    t j r = ∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * t i r := by simp
    _ = ∑ i : Fin n, (U⁻¹ * U) i j * t i r := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hU_inv, Matrix.one_apply]
    _ = ∑ a : Fin n, U a j * (tetradToGrassmannianFrame t U ht hU).1 a r := by
      simp only [tetradToGrassmannianFrame_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Coordinate tangent vectors `t` satisfying `tangentMetric t = tetradMetric U` with `U.det ≠ 0`
form a linearly independent full-rank `n`-frame in `ℝ^N`. -/
def tangentFullRankFrame {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) : finiteFullRankFrame ℝ n N :=
  ⟨t, by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hdot : ∀ j : Fin n, ∑ i : Fin n, c i * tangentMetric t i j = 0 := fun j ↦ by
      have hcj : ∑ r : Fin N, (∑ i : Fin n, c i • t i) r * t j r = 0 := by
        rw [hc]
        simp
      have hsw : ∑ r : Fin N, (∑ i : Fin n, c i • t i) r * t j r =
          ∑ i : Fin n, c i * tangentMetric t i j := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          tangentMetric_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      linarith
    have hg_det : (tangentMetric t).det ≠ 0 := by
      rw [ht, det_tetradMetric]
      exact pow_ne_zero 2 hU
    have hginv : tangentMetric t * (tangentMetric t)⁻¹ = 1 := mul_inv_of_det_ne_zero hg_det
    intro k
    have hk : ∑ j : Fin n, (∑ i : Fin n, c i * tangentMetric t i j) * (tangentMetric t)⁻¹ j k = 0 :=
      by simp only [hdot, zero_mul, Finset.sum_const_zero]
    have hcollapse : ∑ j : Fin n, (∑ i : Fin n, c i * tangentMetric t i j) *
        (tangentMetric t)⁻¹ j k = c k := by
      calc
        ∑ j : Fin n, (∑ i : Fin n, c i * tangentMetric t i j) * (tangentMetric t)⁻¹ j k =
            ∑ i : Fin n, c i * (tangentMetric t * (tangentMetric t)⁻¹) i k := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = c k := by simp [hginv, Matrix.one_apply]
    linarith⟩

@[simp]
theorem coe_tangentFullRankFrame {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) :
    (tangentFullRankFrame t U ht hU).1 = t := by rfl

/-- The orthonormal frame `tetradToGrassmannianFrame t U ht hU` spans the exact same subspace of
`Fin N → ℝ` as the coordinate tangent vectors `t`. -/
theorem span_tetradToGrassmannianFrame {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) :
    Submodule.span ℝ (Set.range (tetradToGrassmannianFrame t U ht hU).1) =
      Submodule.span ℝ (Set.range t) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have hlin : (tetradToGrassmannianFrame t U ht hU).1 a = ∑ i : Fin n, U⁻¹ i a • t i := by
      ext r; simp
    rw [hlin]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hlin : t j = ∑ a : Fin n, U a j • (tetradToGrassmannianFrame t U ht hU).1 a := by
      ext r
      simpa using tangent_eq_sum_tetradToGrassmannianFrame t U ht hU j r
    rw [hlin]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- The Grassmannian point `frameSpan` of `tetradToGrassmannianFrame` coincides with the tangent
plane `frameSpan (tangentFullRankFrame t U ht hU)`. -/
theorem frameSpan_tetradToGrassmannianFrame {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) :
    finiteGrassmannian.frameSpan (tetradToGrassmannianFrame t U ht hU).toFullRankFrame =
      finiteGrassmannian.frameSpan (tangentFullRankFrame t U ht hU) := by
  apply Subtype.ext
  rw [finiteGrassmannian.coe_frameSpan, finiteGrassmannian.coe_frameSpan,
    finiteOrthonormalFrame.coe_toFullRankFrame, coe_tangentFullRankFrame]
  exact span_tetradToGrassmannianFrame t U ht hU

/-- Gram-Schmidt compatibility: `tetradToGrassmannianFrame` spans the exact same Grassmannian
subspace as the Gram-Schmidt orthonormalization `(tangentFullRankFrame t U ht hU).orthonormalize`,
so the two orthonormal frames lie in the same `O(n)` gauge orbit. -/
theorem frameSpan_tetradToGrassmannianFrame_eq_orthonormalize {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) (ht : tangentMetric t = tetradMetric U)
    (hU : U.det ≠ 0) :
    finiteGrassmannian.frameSpan (tetradToGrassmannianFrame t U ht hU).toFullRankFrame =
      finiteGrassmannian.frameSpan
        (tangentFullRankFrame t U ht hU).orthonormalize.toFullRankFrame := by
  rw [frameSpan_tetradToGrassmannianFrame,
    finiteGrassmannian.frameSpan_toFullRankFrame_orthonormalize]

/-- Identification of the Grassmannian matter vector `matterField φ` with the tangent-space wave
function `∑_i φ^i t_i` (`φ^i = ∑_a (U⁻¹)_{ia} φ_a`, Eq. (9) and Section 4). -/
theorem matterField_tetradToGrassmannianFrame {n N : ℕ} (φ : Fin n → ℝ)
    (t : Fin n → Fin N → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (ht : tangentMetric t = tetradMetric U) (hU : U.det ≠ 0) :
    matterField φ (tetradToGrassmannianFrame t U ht hU) =
      ∑ i : Fin n, (∑ a : Fin n, U⁻¹ i a * φ a) •
        (WithLp.toLp 2 (t i) : EuclideanSpace ℝ (Fin N)) := by
  rw [matterField_def]
  simp_rw [frameVec_tetradToGrassmannianFrame, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm]

/-- Converse tangent-to-Grassmannian matter-field identification: every tangent vector
`∑_i ψ^i t_i` equals `matterField (fun a ↦ ∑_i U_{ai} ψ^i) (tetradToGrassmannianFrame ...)`. -/
theorem tangentLinearComb_eq_matterField {n N : ℕ} (ψ : Fin n → ℝ)
    (t : Fin n → Fin N → ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (ht : tangentMetric t = tetradMetric U) (hU : U.det ≠ 0) :
    (∑ i : Fin n, ψ i • (WithLp.toLp 2 (t i) : EuclideanSpace ℝ (Fin N))) =
      matterField (fun a ↦ ∑ i : Fin n, U a i * ψ i) (tetradToGrassmannianFrame t U ht hU) := by
  rw [matterField_tetradToGrassmannianFrame]
  have hU_inv : U⁻¹ * U = 1 := inv_mul_of_det_ne_zero hU
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  calc
    ψ i = ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * ψ j := by simp
    _ = ∑ j : Fin n, (U⁻¹ * U) i j * ψ j := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hU_inv, Matrix.one_apply]
    _ = ∑ a : Fin n, U⁻¹ i a * ∑ j : Fin n, U a j * ψ j := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Gauss Tangent-Christoffel Formula -/

/-- Symmetry of mixed second partial derivatives `∂_i ∂_j f = ∂_j ∂_i f` at a `C²` point. -/
theorem partialDeriv_comm_of_contDiffAt {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    partialDeriv (partialDeriv f j) i x = partialDeriv (partialDeriv f i) j x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval : ∀ k l : Fin d,
      partialDeriv (partialDeriv f k) l x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single l 1) (Pi.single k 1) := by
    intro k l
    let ev : ((Fin d → ℝ) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (Pi.single k 1)
    have hcomp : HasFDerivAt (fun y ↦ ev (fderiv ℝ f y))
        (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hdf.hasFDerivAt
    have heq : partialDeriv f k = fun y ↦ ev (fderiv ℝ f y) := by
      ext y; rw [partialDeriv_def]; rfl
    rw [heq, partialDeriv_def, hcomp.fderiv]
    rfl
  rw [heval j i, heval i j]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-- Locality of `partialDeriv` for maps agreeing on a neighborhood of `x`. -/
theorem partialDeriv_congr_nhds {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : (Fin d → ℝ) → F} {x : Fin d → ℝ}
    (h : f₁ =ᶠ[𝓝 x] f₂) (μ : Fin d) :
    partialDeriv f₁ μ x = partialDeriv f₂ μ x := by
  rw [partialDeriv_def, partialDeriv_def, h.fderiv_eq]

/-- Local congruence of `christoffelSymbol` for metrics agreeing on a neighborhood of `x`. -/
theorem christoffelSymbol_congr_nhds {n : ℕ}
    {g₁ g₂ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hg : g₁ =ᶠ[𝓝 x] g₂) (i j k : Fin n) :
    christoffelSymbol g₁ i j k x = christoffelSymbol g₂ i j k x := by
  have hgx : g₁ x = g₂ x := hg.eq_of_nhds
  have hentry : ∀ p q : Fin n, (fun y ↦ g₁ y p q) =ᶠ[𝓝 x] fun y ↦ g₂ y p q := fun p q ↦
    hg.mono fun y hy ↦ congr_fun (congr_fun hy p) q
  rw [christoffelSymbol_def, christoffelSymbol_def, hgx]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [partialDeriv_congr_nhds (hentry m k) j, partialDeriv_congr_nhds (hentry j m) k,
    partialDeriv_congr_nhds (hentry j k) m]

/-- Lower-index symmetry `Γ^i_{jk} = Γ^i_{kj}` of `christoffelSymbol` for any symmetric metric
field. -/
theorem christoffelSymbol_symm {n : ℕ} {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ y p q, g y p q = g y q p) (i j k : Fin n) (x : Fin n → ℝ) :
    christoffelSymbol g i j k x = christoffelSymbol g i k j x := by
  rw [christoffelSymbol_def, christoffelSymbol_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmk : (fun y ↦ g y m k) = fun y ↦ g y k m := funext fun y ↦ hg y m k
  have hjm : (fun y ↦ g y j m) = fun y ↦ g y m j := funext fun y ↦ hg y j m
  have hjk : (fun y ↦ g y j k) = fun y ↦ g y k j := funext fun y ↦ hg y j k
  rw [hmk, hjm, hjk]
  ring

/-- Koszul derivative identity for an immersed surface `X : (Fin n → ℝ) → (Fin N → ℝ)` of class
`C²` at `x`: `½ (∂_j g_{mk} + ∂_k g_{jm} - ∂_m g_{jk}) = ∑_r t_m^r ∂_j t_k^r`. -/
theorem gauss_tangent_koszul {n N : ℕ} {X : (Fin n → ℝ) → (Fin N → ℝ)} {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (m j k : Fin n) :
    (1 / 2 : ℝ) *
      (partialDeriv (fun y ↦ tangentMetric (coordTangents X y) m k) j x +
        partialDeriv (fun y ↦ tangentMetric (coordTangents X y) j m) k x -
        partialDeriv (fun y ↦ tangentMetric (coordTangents X y) j k) m x) =
      ∑ r : Fin N, coordTangents X x m r *
        partialDeriv (fun y ↦ coordTangents X y k r) j x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_diff : ∀ p : Fin n, DifferentiableAt ℝ (fun y ↦ coordTangents X y p) x := fun p ↦ by
    let ev : ((Fin n → ℝ) →L[ℝ] (Fin N → ℝ)) →L[ℝ] (Fin N → ℝ) :=
      ContinuousLinearMap.apply ℝ (Fin N → ℝ) (Pi.single p 1)
    have hfun : (fun y ↦ coordTangents X y p) = fun y ↦ ev (fderiv ℝ X y) := by
      ext y r; simp [ev, coordTangents_def, partialDeriv_def]
    rw [hfun]
    exact ev.differentiableAt.comp x hdf
  have htr_diff : ∀ p : Fin n, ∀ r : Fin N,
      DifferentiableAt ℝ (fun y ↦ coordTangents X y p r) x := fun p r ↦ by
    have hfn : (fun y ↦ coordTangents X y p r) =
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) r) ∘ fun y ↦ coordTangents X y p := rfl
    rw [hfn]
    exact (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) r).differentiableAt.comp x (ht_diff p)
  have ht_comm : ∀ p q : Fin n, ∀ r : Fin N,
      partialDeriv (fun y ↦ coordTangents X y p r) q x =
        partialDeriv (fun y ↦ coordTangents X y q r) p x := by
    intro p q r
    let pr : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) r
    have hev : ∀ a b : Fin n,
        partialDeriv (fun y ↦ coordTangents X y a r) b x =
          partialDeriv (partialDeriv X a) b x r := by
      intro a b
      have hpa : DifferentiableAt ℝ (partialDeriv X a) x := by
        simpa [coordTangents_def] using ht_diff a
      have hc : HasFDerivAt (fun y ↦ pr (partialDeriv X a y))
          (pr.comp (fderiv ℝ (partialDeriv X a) x)) x :=
        pr.hasFDerivAt.comp x hpa.hasFDerivAt
      simpa [pr, coordTangents_def, partialDeriv_def] using
        partialDeriv_eq_of_hasFDerivAt hc (μ := b)
    rw [hev p q, hev q p, partialDeriv_comm_of_contDiffAt hX q p]
  have hdg : ∀ a b c : Fin n,
      partialDeriv (fun y ↦ tangentMetric (coordTangents X y) a b) c x =
        ∑ r : Fin N, (partialDeriv (fun y ↦ coordTangents X y a r) c x * coordTangents X x b r +
          coordTangents X x a r * partialDeriv (fun y ↦ coordTangents X y b r) c x) := by
    intro a b c
    simp only [tangentMetric_apply]
    rw [partialDeriv_sum fun r _ ↦ (htr_diff a r).fun_mul (htr_diff b r)]
    refine Finset.sum_congr rfl fun r _ ↦ partialDeriv_mul (htr_diff a r) (htr_diff b r)
  rw [hdg m k j, hdg j m k, hdg j k m, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ht_comm m j r, ht_comm m k r, ht_comm j k r]
  ring

/-- Inverted Gauss tangent-Christoffel formula expressing `christoffelSymbol` via `g⁻¹`:
`Γ^i_{jk} = ∑_m g^{im} ∑_r t_m^r ∂_j t_k^r` (`= ∑_r t^i_r ∂_j t_k^r`). -/
theorem gauss_cotangent_christoffel {n N : ℕ} {X : (Fin n → ℝ) → (Fin N → ℝ)} {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (i j k : Fin n) :
    christoffelSymbol (fun y ↦ tangentMetric (coordTangents X y)) i j k x =
      ∑ r : Fin N, cotangentVec (coordTangents X x) i r *
        partialDeriv (fun y ↦ coordTangents X y k r) j x := by
  rw [christoffelSymbol_def, Finset.mul_sum]
  have hsum : (∑ m : Fin n, (1 / 2 : ℝ) * ((tangentMetric (coordTangents X x))⁻¹ i m *
      (partialDeriv (fun y ↦ tangentMetric (coordTangents X y) m k) j x +
        partialDeriv (fun y ↦ tangentMetric (coordTangents X y) j m) k x -
        partialDeriv (fun y ↦ tangentMetric (coordTangents X y) j k) m x))) =
      ∑ m : Fin n, (tangentMetric (coordTangents X x))⁻¹ i m *
        ∑ r : Fin N, coordTangents X x m r *
          partialDeriv (fun y ↦ coordTangents X y k r) j x := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hk := gauss_tangent_koszul hX m j k
    linarith [congr_arg ((tangentMetric (coordTangents X x))⁻¹ i m * ·) hk]
  rw [hsum]
  simp only [cotangentVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- Gauss tangent-Christoffel formula: for any map `X : (Fin n → ℝ) → (Fin N → ℝ)` of class `C²`
at `x` with nonsingular induced metric, `∑_r t_i^r ∂_j t_k^r = ∑_l g_{il} Γ^l_{jk}`. -/
theorem gauss_tangent_christoffel {n N : ℕ} {X : (Fin n → ℝ) → (Fin N → ℝ)} {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x) (hg : (tangentMetric (coordTangents X x)).det ≠ 0)
    (i j k : Fin n) :
    (∑ r : Fin N, coordTangents X x i r *
      partialDeriv (fun y ↦ coordTangents X y k r) j x) =
      ∑ l : Fin n, tangentMetric (coordTangents X x) i l *
        christoffelSymbol (fun y ↦ tangentMetric (coordTangents X y)) l j k x := by
  let g₀ : Matrix (Fin n) (Fin n) ℝ := tangentMetric (coordTangents X x)
  have hginv : g₀ * g₀⁻¹ = 1 := mul_inv_of_det_ne_zero hg
  simp_rw [gauss_cotangent_christoffel hX]
  calc
    (∑ r : Fin N, coordTangents X x i r *
        partialDeriv (fun y ↦ coordTangents X y k r) j x) =
        ∑ m : Fin n, (if i = m then (1 : ℝ) else 0) *
          ∑ r : Fin N, coordTangents X x m r *
            partialDeriv (fun y ↦ coordTangents X y k r) j x := by simp
    _ = ∑ m : Fin n, (g₀ * g₀⁻¹) i m *
          ∑ r : Fin N, coordTangents X x m r *
            partialDeriv (fun y ↦ coordTangents X y k r) j x := by
      refine Finset.sum_congr rfl fun m _ ↦ by rw [hginv, Matrix.one_apply]
    _ = ∑ l : Fin n, g₀ i l * ∑ r : Fin N, cotangentVec (coordTangents X x) l r *
          partialDeriv (fun y ↦ coordTangents X y k r) j x := by
      simp only [Matrix.mul_apply]
      calc
        (∑ m : Fin n, (∑ l : Fin n, g₀ i l * g₀⁻¹ l m) *
            ∑ r : Fin N, coordTangents X x m r *
              partialDeriv (fun y ↦ coordTangents X y k r) j x) =
            ∑ m : Fin n, ∑ l : Fin n, ∑ r : Fin N,
              g₀ i l * (g₀⁻¹ l m * coordTangents X x m r *
                partialDeriv (fun y ↦ coordTangents X y k r) j x) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = ∑ l : Fin n, ∑ m : Fin n, ∑ r : Fin N,
              g₀ i l * (g₀⁻¹ l m * coordTangents X x m r *
                partialDeriv (fun y ↦ coordTangents X y k r) j x) := Finset.sum_comm
        _ = ∑ l : Fin n, ∑ r : Fin N, ∑ m : Fin n,
              g₀ i l * (g₀⁻¹ l m * coordTangents X x m r *
                partialDeriv (fun y ↦ coordTangents X y k r) j x) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
        _ = ∑ l : Fin n, g₀ i l * ∑ r : Fin N, cotangentVec (coordTangents X x) l r *
              partialDeriv (fun y ↦ coordTangents X y k r) j x := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [cotangentVec_apply, g₀, Finset.sum_mul, Finset.mul_sum]

end

end Papers.arxiv_1308_1092
