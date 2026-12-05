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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_1308_1092.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The Grassmannian School and Hidden Time Dependence of Electric Fields

Formalizes the Grassmannian gauge-theory representation (`\label{Sec2.2}`) and the hidden time
dependence of electric fields (`\label{SecHiddenTimeDependence}`) from Alsid and Serna (2015),
*Unifying Geometrical Representations of Gauge Theory* (`arXiv:1308.1092v1`), proved under
standard Lean axioms. (The local flat-space Narasimhan–Ramanan realization is proved in
`NarasimhanRamananRealization.lean`.)

## Main declarations

- `frameProjectorMat_conjTranspose`, `frameProjectorMat_mul_self`, `trace_frameProjectorMat`,
  `ofLp_frameProjectorOp_apply`, `grassmannianConn_conjTranspose`: Hermiticity, idempotence, rank
  trace, Euclidean orthogonal-projection bridge, and Hermiticity of the Grassmannian connection.
- `ymFieldStrength_grassmannianConn_eq_proj_commutator`,
  `frameMatrix_mul_conjTranspose_eq_one_of_eq`,
  `ymFieldStrength_grassmannianConn_eq_zero_of_eq_dim`: projector-commutator curvature formula and
  pure-gauge triviality of the Grassmannian curvature when `n = N`.
- `frameSpan_localGauge_invariant`, `frameProjectorMat_smul`, `matterField_inv_transpose_smul`,
  `grassmannianConn_smul`, `ymFieldStrength_grassmannianConn_smul`, `grassmannianConn_unitaryMap`:
  local `U(n)` gauge covariance and global `U(N)` embedding invariance.
- `frameOfIsometryMatrix`, `grassmannianConn_frameOfIsometryMatrix`,
  `cpModel_frameProjectorMat_and_conn`, `felsager_scaled_conn_eq_neg_so2VectorPotential`,
  `unitaryMatrixFrame`, `grassmannianConn_unitaryMatrixFrame_pureGauge`: equivalences across the
  rectangular-matrix, `CP^{N-1}`, Felsager–Leinaas–Gliozzi, and Bars–Stoll conventions.
- `wilczekZee_curve_parallelTransport_iff`, `wilczekZee_parallelTransport_iff`: Wilczek–Zee
  adiabatic parallel-transport equation along smooth parameter curves.
- `duboisVioletteGeorgelin_identity`, `duboisVioletteGeorgelin_sandwich_identity`,
  `hidden_time_dependence_of_electric_field`, `electricFieldWitness_time_dependence`: the
  Dubois-Violette–Georgelin projector-commutator curvature identity, non-vanishing time derivative
  and non-constancy of the Grassmannian fiber in the presence of an electric field, and a smooth
  `4`D `U(1)` non-vacuity witness.

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v1`), Section 2.2
  (lines 163–234) and Section 2.4 (lines 276–307).
-/

public section

open scoped Matrix ContDiff
open TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

/-! ### 1. Grassmannian Projector and Connection Properties -/

/-- The Grassmannian outer-product projector `P = E Eᴴ` is Hermitian. -/
@[simp]
theorem frameProjectorMat_conjTranspose {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (f : finiteOrthonormalFrame 𝕜 n N) :
    (frameProjectorMat f)ᴴ = frameProjectorMat f := by
  rw [frameProjectorMat_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The Grassmannian outer-product projector `P = E Eᴴ` is idempotent (`P² = P`). -/
@[simp]
theorem frameProjectorMat_mul_self {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (f : finiteOrthonormalFrame 𝕜 n N) :
    frameProjectorMat f * frameProjectorMat f = frameProjectorMat f := by
  rw [frameProjectorMat_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (frameMatrix f)ᴴ (frameMatrix f) (frameMatrix f)ᴴ,
    frameMatrix_conjTranspose_mul_frameMatrix, Matrix.one_mul]

/-- The trace of the Grassmannian projector `P = E Eᴴ` equals the fiber rank `n`. -/
@[simp]
theorem trace_frameProjectorMat {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (f : finiteOrthonormalFrame 𝕜 n N) :
    (frameProjectorMat f).trace = (n : 𝕜) := by
  rw [frameProjectorMat_def, Matrix.trace_mul_comm, frameMatrix_conjTranspose_mul_frameMatrix,
    Matrix.trace_one, Fintype.card_fin]

/-- Expansion of the canonical orthogonal projection `frameProjectorOp f` in the orthonormal basis
`frameVec f`. -/
theorem frameProjectorOp_apply {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (f : finiteOrthonormalFrame 𝕜 n N) (v : EuclideanSpace 𝕜 (Fin N)) :
    frameProjectorOp f v = ∑ a : Fin n, inner 𝕜 (frameVec f a) v • frameVec f a := by
  rw [frameProjectorOp_def]
  have hspan :
      Submodule.span 𝕜 (Set.range (frameVec f)) =
        (finiteGrassmannian.frameSpan f.toFullRankFrame).toEuclidean := by
    rw [finiteGrassmannian.toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
    congr 1
    ext v'
    simp [frameVec_def]
  exact (orthonormal_frameVec f).starProjection_apply_eq_sum hspan v

/-- Coordinate bridge between the canonical Grassmannian `starProjection` operator and matrix-vector
multiplication by `frameProjectorMat f` (`P^j_k = e^j_a e^a_k`). -/
theorem ofLp_frameProjectorOp_apply {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (f : finiteOrthonormalFrame 𝕜 n N) (v : EuclideanSpace 𝕜 (Fin N)) :
    WithLp.ofLp (frameProjectorOp f v) = frameProjectorMat f *ᵥ WithLp.ofLp v := by
  ext j
  rw [frameProjectorOp_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, frameProjectorMat_apply, frameVec_def,
    EuclideanSpace.inner_eq_star_dotProduct]
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Pi.star_apply]
  ring

/-- The canonical Grassmannian projector fixes every embedded matter vector `matterField φ f`. -/
@[simp]
theorem frameProjectorOp_matterField {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (φ : Fin n → 𝕜) (f : finiteOrthonormalFrame 𝕜 n N) :
    frameProjectorOp f (matterField φ f) = matterField φ f := by
  rw [frameProjectorOp_def, Submodule.starProjection_eq_self_iff]
  exact matterField_mem_toEuclidean φ f

private theorem differentiableAt_star_comp {d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {g : (Fin d → ℝ) → 𝕜} {x : Fin d → ℝ} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ star (g y)) x :=
  (RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜).toContinuousLinearMap.differentiableAt.comp x hg

private theorem differentiableAt_frameCoord {d n N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : (Fin d → ℝ) → finiteOrthonormalFrame 𝕜 n N} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ (f y).1) x) (b : Fin n) (k : Fin N) :
    DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x :=
  (differentiableAt_pi.mp ((differentiableAt_pi.mp hf) b)) k

private theorem differentiableAt_frameMatrix_entry {d n N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : (Fin d → ℝ) → finiteOrthonormalFrame 𝕜 n N} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ (f y).1) x) (k : Fin N) (b : Fin n) :
    DifferentiableAt ℝ (fun y ↦ frameMatrix (f y) k b) x := by
  simpa only [frameMatrix_apply] using differentiableAt_frameCoord hf b k

private theorem conjTranspose_mul_matPartialDeriv_frameMatrix {d n N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : (Fin d → ℝ) → finiteOrthonormalFrame 𝕜 n N} (μ : Fin d) {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ (f y).1) x) :
    (matPartialDeriv (fun y ↦ frameMatrix (f y)) μ x)ᴴ * frameMatrix (f x) +
      (frameMatrix (f x))ᴴ * matPartialDeriv (fun y ↦ frameMatrix (f y)) μ x = 0 := by
  let E : (Fin d → ℝ) → Matrix (Fin N) (Fin n) 𝕜 := fun y ↦ frameMatrix (f y)
  have hE : ∀ k b, DifferentiableAt ℝ (fun y ↦ E y k b) x :=
    differentiableAt_frameMatrix_entry hf
  have hEh : ∀ a k, DifferentiableAt ℝ (fun y ↦ (E y)ᴴ a k) x := fun a k ↦ by
    simpa only [Matrix.conjTranspose_apply] using differentiableAt_star_comp (hE k a)
  have hconst : matPartialDeriv (fun y ↦ (E y)ᴴ * E y) μ x = 0 := by
    have h1 : (fun y ↦ (E y)ᴴ * E y) = fun _ ↦ (1 : Matrix (Fin n) (Fin n) 𝕜) :=
      funext fun y ↦ frameMatrix_conjTranspose_mul_frameMatrix (f y)
    rw [h1]
    ext a b
    simp [matPartialDeriv_apply]
  rw [matPartialDeriv_mul hEh hE, matPartialDeriv_conjTranspose hE] at hconst
  exact hconst

/-- When the frame `f` is differentiable at `x`, the Grassmannian connection matrix
`(A_μ)^a_b = i ⟪e_a, ∂_μ e_b⟫` is Hermitian. -/
theorem grassmannianConn_conjTranspose {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ (f y).1) x) :
    (grassmannianConn f μ x)ᴴ = grassmannianConn f μ x := by
  rw [grassmannianConn_eq_I_smul_conjTranspose_mul (differentiableAt_frameCoord hf),
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hskew := eq_neg_of_add_eq_zero_left (conjTranspose_mul_matPartialDeriv_frameMatrix μ hf)
  rw [hskew, smul_neg, neg_smul, neg_neg]

private theorem realFrameConn_transpose_of_diff {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ (f y).1) x) :
    (realFrameConn f μ x)ᵀ = -realFrameConn f μ x := by
  rw [realFrameConn_eq_transpose_mul (differentiableAt_frameCoord hf), Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hskew := eq_neg_of_add_eq_zero_left (conjTranspose_mul_matPartialDeriv_frameMatrix μ hf)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hskew

private theorem so2VectorPotential_eq_neg_realFrameConn_of_diff {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ (f y).1) x) :
    so2VectorPotential f μ x = -realFrameConn f μ x 0 1 := by
  rw [so2VectorPotential_def, ← realFrameConn_apply]
  have h : (realFrameConn f μ x)ᵀ 0 1 = (-realFrameConn f μ x) 0 1 := by
    rw [realFrameConn_transpose_of_diff (μ := μ) hf]
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h

/-! ### 2. Pure Gauge at Equal Fiber and Ambient Dimension (`n = N`) -/

private theorem differentiable_fderiv_of_contDiff_two {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (Fin d → ℝ) → F} (hg : ContDiff ℝ 2 g) :
    Differentiable ℝ (fderiv ℝ g) := by
  have hg' : ContDiff ℝ ((1 : ℕ∞ω) + 1) g := hg
  exact (contDiff_succ_iff_fderiv.mp hg').2.2.differentiable one_ne_zero

private theorem differentiableAt_matPartialDeriv_of_contDiff_two {d m n : ℕ} {𝕜 : Type*}
    [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] {M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) 𝕜}
    {i : Fin m} {j : Fin n} (hM : ContDiff ℝ 2 (fun y ↦ M y i j)) (α : Fin d) (x : Fin d → ℝ) :
    DifferentiableAt ℝ (fun y ↦ matPartialDeriv M α y i j) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ M y i j)) x :=
    (differentiable_fderiv_of_contDiff_two hM).differentiableAt
  let ev : ((Fin d → ℝ) →L[ℝ] 𝕜) →L[ℝ] 𝕜 := ContinuousLinearMap.apply ℝ 𝕜 (Pi.single α 1)
  have hcomp : DifferentiableAt ℝ (fun y ↦ ev (fderiv ℝ (fun z ↦ M z i j) y)) x :=
    ev.differentiableAt.comp x hfd
  have hfn : (fun y ↦ matPartialDeriv M α y i j) = fun y ↦ ev (fderiv ℝ (fun z ↦ M z i j) y) := by
    funext y
    rw [matPartialDeriv_apply, partialDeriv_def]
    rfl
  rwa [hfn]

private theorem partialDeriv_comm {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : (Fin d → ℝ) → F} (hg : ContDiff ℝ 2 g) (μ ν : Fin d) (x : Fin d → ℝ) :
    partialDeriv (partialDeriv g ν) μ x = partialDeriv (partialDeriv g μ) ν x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (differentiable_fderiv_of_contDiff_two hg).differentiableAt
  have hsymm : IsSymmSndFDerivAt ℝ g x := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  have heval : ∀ α β : Fin d,
      partialDeriv (partialDeriv g β) α x =
        fderiv ℝ (fderiv ℝ g) x (Pi.single α 1) (Pi.single β 1) := by
    intro α β
    let ev : ((Fin d → ℝ) →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F (Pi.single β 1)
    have hcomp : HasFDerivAt (fun y ↦ ev (fderiv ℝ g y))
        (ev.comp (fderiv ℝ (fderiv ℝ g) x)) x := ev.hasFDerivAt.comp x hfd.hasFDerivAt
    have hfn : partialDeriv g β = fun y ↦ ev (fderiv ℝ g y) :=
      funext fun y ↦ partialDeriv_def g β y
    rw [partialDeriv_def, hfn, hcomp.fderiv]
    rfl
  rw [heval μ ν, heval ν μ, hsymm.eq]

private theorem matPartialDeriv_comm {d m n : ℕ} {𝕜 : Type*}
    [NormedAddCommGroup 𝕜] [NormedSpace ℝ 𝕜] {M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) 𝕜}
    (hM : ∀ i j, ContDiff ℝ 2 (fun y ↦ M y i j)) (μ ν : Fin d) (x : Fin d → ℝ) :
    matPartialDeriv (matPartialDeriv M ν) μ x = matPartialDeriv (matPartialDeriv M μ) ν x := by
  ext i j
  simp only [matPartialDeriv_apply]
  exact partialDeriv_comm (hM i j) μ ν x

private theorem matPartialDeriv_const_smul_complex {d m n : ℕ} (c : ℂ)
    {M : (Fin d → ℝ) → Matrix (Fin m) (Fin n) ℂ} {μ : Fin d} {x : Fin d → ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) x) :
    matPartialDeriv (fun y ↦ c • M y) μ x = c • matPartialDeriv M μ x := by
  ext i j
  simp only [matPartialDeriv_apply, Matrix.smul_apply, smul_eq_mul]
  rw [partialDeriv_mul (differentiableAt_const c) (hM i j), partialDeriv_const, zero_mul, zero_add]

/-- Expression of the Grassmannian Yang–Mills field strength in terms of the commutator of
coordinate partial derivatives of the outer-product projector `P(y) = frameProjectorMat (f y)`:
`F_{μν} = i Eᴴ [∂_μ P, ∂_ν P] E` (Section 2.4, lines 294–299). -/
theorem ymFieldStrength_grassmannianConn_eq_proj_commutator {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N}
    (hf : ContDiff ℝ 2 (fun y ↦ (f y).1)) (μ ν : Fin d) (x : Fin d → ℝ) :
    ymFieldStrength (grassmannianConn f) μ ν x =
      Complex.I • ((frameMatrix (f x))ᴴ *
        (matPartialDeriv (fun y ↦ frameProjectorMat (f y)) μ x *
          matPartialDeriv (fun y ↦ frameProjectorMat (f y)) ν x -
        matPartialDeriv (fun y ↦ frameProjectorMat (f y)) ν x *
          matPartialDeriv (fun y ↦ frameProjectorMat (f y)) μ x) *
        frameMatrix (f x)) := by
  let E : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ := fun y ↦ frameMatrix (f y)
  let P : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun y ↦ frameProjectorMat (f y)
  have hE2 : ∀ k a, ContDiff ℝ 2 (fun y ↦ E y k a) := fun k a ↦ by
    simpa only [E, frameMatrix_apply] using (contDiff_pi.mp ((contDiff_pi.mp hf) a)) k
  have hEdiff : ∀ y k a, DifferentiableAt ℝ (fun z ↦ E z k a) y := fun y k a ↦
    ((hE2 k a).differentiable (by norm_num)).differentiableAt
  have hEhdiff : ∀ y a k, DifferentiableAt ℝ (fun z ↦ (E z)ᴴ a k) y := fun y a k ↦ by
    simpa only [Matrix.conjTranspose_apply] using differentiableAt_star_comp (hEdiff y k a)
  have hdEdiff : ∀ α k a, DifferentiableAt ℝ (fun y ↦ matPartialDeriv E α y k a) x :=
    fun α k a ↦ differentiableAt_matPartialDeriv_of_contDiff_two (hE2 k a) α x
  have hA_eq : ∀ α : Fin d, grassmannianConn f α =
      fun y ↦ Complex.I • ((E y)ᴴ * matPartialDeriv E α y) := fun α ↦
    funext fun y ↦ grassmannianConn_eq_I_smul_conjTranspose_mul fun b k ↦ by
      simpa only [E, frameMatrix_apply] using hEdiff y k b
  have hdA : ∀ α β : Fin d,
      matPartialDeriv (grassmannianConn f β) α x =
        Complex.I • ((matPartialDeriv E α x)ᴴ * matPartialDeriv E β x +
          (E x)ᴴ * matPartialDeriv (matPartialDeriv E β) α x) := by
    intro α β
    have hmul : ∀ a b, DifferentiableAt ℝ (fun y ↦ ((E y)ᴴ * matPartialDeriv E β y) a b) x :=
      fun a b ↦ by
        simp only [Matrix.mul_apply]
        exact DifferentiableAt.fun_sum fun k _ ↦ (hEhdiff x a k).fun_mul (hdEdiff β k b)
    rw [hA_eq β, matPartialDeriv_const_smul_complex Complex.I hmul,
      matPartialDeriv_mul (hEhdiff x) (hdEdiff β), matPartialDeriv_conjTranspose (hEdiff x)]
  have hdP : ∀ α : Fin d,
      matPartialDeriv P α x = matPartialDeriv E α x * (E x)ᴴ + E x * (matPartialDeriv E α x)ᴴ := by
    intro α
    have hP_eq : P = fun y ↦ E y * (E y)ᴴ := funext fun y ↦ frameProjectorMat_def (f y)
    rw [hP_eq, matPartialDeriv_mul (hEdiff x) (hEhdiff x),
      matPartialDeriv_conjTranspose (hEdiff x)]
  have hf_diff : DifferentiableAt ℝ (fun y ↦ (f y).1) x :=
    (hf.differentiable (by norm_num)).differentiableAt
  have hEhE : (E x)ᴴ * E x = 1 := frameMatrix_conjTranspose_mul_frameMatrix (f x)
  have hskew : ∀ α : Fin d, (matPartialDeriv E α x)ᴴ * E x = -((E x)ᴴ * matPartialDeriv E α x) :=
    fun α ↦ eq_neg_of_add_eq_zero_left (conjTranspose_mul_matPartialDeriv_frameMatrix α hf_diff)
  have hdP_E : ∀ β : Fin d, matPartialDeriv P β x * E x = (1 - P x) * matPartialDeriv E β x := by
    intro β
    have hPx : P x = E x * (E x)ᴴ := frameProjectorMat_def (f x)
    rw [hdP β, Matrix.add_mul, Matrix.mul_assoc, hEhE, Matrix.mul_one, Matrix.mul_assoc (E x),
      hskew β, Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul, hPx, Matrix.mul_assoc]
    abel
  have hEh_dP : ∀ α : Fin d,
      (E x)ᴴ * matPartialDeriv P α x = (matPartialDeriv E α x)ᴴ * (1 - P x) := by
    intro α
    have hPx : P x = E x * (E x)ᴴ := frameProjectorMat_def (f x)
    rw [hdP α, Matrix.mul_add, ← Matrix.mul_assoc (E x)ᴴ (E x), hEhE, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hPx, ← Matrix.mul_assoc (matPartialDeriv E α x)ᴴ (E x),
      hskew α, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc]
    abel
  have h1subP_idem : (1 - P x) * (1 - P x) = 1 - P x := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      frameProjectorMat_mul_self (f x)]
    abel
  have hprod : ∀ α β : Fin d,
      (E x)ᴴ * (matPartialDeriv P α x * matPartialDeriv P β x) * E x =
        (matPartialDeriv E α x)ᴴ * matPartialDeriv E β x +
          ((E x)ᴴ * matPartialDeriv E α x) * ((E x)ᴴ * matPartialDeriv E β x) := by
    intro α β
    have hPx : P x = E x * (E x)ᴴ := frameProjectorMat_def (f x)
    calc
      (E x)ᴴ * (matPartialDeriv P α x * matPartialDeriv P β x) * E x
          = ((E x)ᴴ * matPartialDeriv P α x) * (matPartialDeriv P β x * E x) := by
            simp only [Matrix.mul_assoc]
      _ = (matPartialDeriv E α x)ᴴ * ((1 - P x) * (1 - P x)) * matPartialDeriv E β x := by
            rw [hEh_dP α, hdP_E β]
            simp only [Matrix.mul_assoc]
      _ = (matPartialDeriv E α x)ᴴ * (1 - P x) * matPartialDeriv E β x := by rw [h1subP_idem]
      _ = (matPartialDeriv E α x)ᴴ * matPartialDeriv E β x -
            ((matPartialDeriv E α x)ᴴ * E x) * ((E x)ᴴ * matPartialDeriv E β x) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPx]
            simp only [Matrix.mul_assoc]
      _ = (matPartialDeriv E α x)ᴴ * matPartialDeriv E β x +
            ((E x)ᴴ * matPartialDeriv E α x) * ((E x)ᴴ * matPartialDeriv E β x) := by
            rw [hskew α, neg_mul, sub_neg_eq_add]
  rw [ymFieldStrength_def, hdA μ ν, hdA ν μ, matPartialDeriv_comm hE2 μ ν x,
    congr_fun (hA_eq μ) x, congr_fun (hA_eq ν) x]
  change _ = Complex.I • ((E x)ᴴ * (matPartialDeriv P μ x * matPartialDeriv P ν x -
      matPartialDeriv P ν x * matPartialDeriv P μ x) * E x)
  rw [Matrix.mul_sub, Matrix.sub_mul, hprod μ ν, hprod ν μ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, mul_one, neg_smul,
    smul_neg, smul_add, smul_sub]
  abel

/-- When `n = N`, the square frame matrix `E` satisfies `E * Eᴴ = 1`. -/
theorem frameMatrix_mul_conjTranspose_eq_one_of_eq {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hn : n = N) (f : finiteOrthonormalFrame 𝕜 n N) :
    frameMatrix f * (frameMatrix f)ᴴ = 1 := by
  subst hn
  exact mul_eq_one_comm.mp (frameMatrix_conjTranspose_mul_frameMatrix f)

/-- When `n = N`, the Grassmannian projector matrix is the `N × N` identity matrix. -/
theorem frameProjectorMat_eq_one_of_eq {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (hn : n = N) (f : finiteOrthonormalFrame 𝕜 n N) :
    frameProjectorMat f = 1 := by
  rw [frameProjectorMat_def]
  exact frameMatrix_mul_conjTranspose_eq_one_of_eq hn f

/-- For `n = N`, `frameMatrix f` belongs to the unitary group `U(N)`. -/
theorem frameMatrix_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (f : finiteOrthonormalFrame 𝕜 N N) :
    frameMatrix f ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact frameMatrix_mul_conjTranspose_eq_one_of_eq rfl f

/-- When `n = N`, the Grassmannian connection of any `C²` frame field `f` is pure gauge and its
Yang–Mills field strength vanishes identically (Section 2.2, line 184). -/
theorem ymFieldStrength_grassmannianConn_eq_zero_of_eq_dim {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ N N}
    (hf : ContDiff ℝ 2 (fun y ↦ (f y).1)) (μ ν : Fin d) (x : Fin d → ℝ) :
    ymFieldStrength (grassmannianConn f) μ ν x = 0 := by
  rw [ymFieldStrength_grassmannianConn_eq_proj_commutator hf μ ν x]
  have hP : (fun y ↦ frameProjectorMat (f y)) = fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) :=
    funext fun y ↦ frameProjectorMat_eq_one_of_eq rfl (f y)
  have hd0 : ∀ α : Fin d, matPartialDeriv (fun y ↦ frameProjectorMat (f y)) α x = 0 := by
    intro α
    rw [hP]
    ext i j
    simp [matPartialDeriv_apply]
  rw [hd0 μ, hd0 ν]
  simp

/-! ### 3. Local `U(n)` Gauge Invariance and Global `U(N)` Embedding Invariance -/

/-- Local `U(n)` gauge transformations leave the Grassmannian subspace `frameSpan` invariant
(Section 2.2, line 194). -/
theorem frameSpan_localGauge_invariant {d n N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (U : (Fin d → ℝ) → Matrix.unitaryGroup (Fin n) 𝕜)
    (f : (Fin d → ℝ) → finiteOrthonormalFrame 𝕜 n N) (x : Fin d → ℝ) :
    finiteGrassmannian.frameSpan (U x • f x).toFullRankFrame =
      finiteGrassmannian.frameSpan (f x).toFullRankFrame :=
  finiteGrassmannian.frameSpan_toFullRankFrame_smul (U x) (f x)

/-- Left `U(n)` action on a frame multiplies `frameMatrix` on the right by `uᵀ`. -/
theorem frameMatrix_smul {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (u : Matrix.unitaryGroup (Fin n) 𝕜) (f : finiteOrthonormalFrame 𝕜 n N) :
    frameMatrix (u • f) = frameMatrix f * (u : Matrix (Fin n) (Fin n) 𝕜)ᵀ := by
  ext k a
  simp [frameMatrix_apply, finiteOrthonormalFrame.coe_smul, Matrix.mul_apply, mul_comm]

private theorem transpose_mul_conjTranspose_transpose_unitary {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : Matrix.unitaryGroup (Fin n) 𝕜) :
    (u : Matrix (Fin n) (Fin n) 𝕜)ᵀ * ((u : Matrix (Fin n) (Fin n) 𝕜)ᵀ)ᴴ = 1 := by
  have hu : (u : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (u : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp u.2
  have htr : ((u : Matrix (Fin n) (Fin n) 𝕜)ᵀ)ᴴ = ((u : Matrix (Fin n) (Fin n) 𝕜)ᴴ)ᵀ := by
    ext i j; simp
  rw [htr, ← Matrix.transpose_mul, hu, Matrix.transpose_one]

/-- Local `U(n)` gauge transformations leave the Grassmannian projector matrix `P = E Eᴴ`
invariant (Section 2.2, line 194). -/
@[simp]
theorem frameProjectorMat_smul {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (u : Matrix.unitaryGroup (Fin n) 𝕜) (f : finiteOrthonormalFrame 𝕜 n N) :
    frameProjectorMat (u • f) = frameProjectorMat f := by
  rw [frameProjectorMat_def, frameMatrix_smul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc (u : Matrix (Fin n) (Fin n) 𝕜)ᵀ,
    transpose_mul_conjTranspose_transpose_unitary u, Matrix.one_mul, ← frameProjectorMat_def]

/-- Local `U(n)` gauge transformations leave the canonical orthogonal projection `frameProjectorOp`
invariant. -/
@[simp]
theorem frameProjectorOp_smul {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (u : Matrix.unitaryGroup (Fin n) 𝕜) (f : finiteOrthonormalFrame 𝕜 n N) :
    frameProjectorOp (u • f) = frameProjectorOp f := by
  rw [frameProjectorOp_def, frameProjectorOp_def,
    finiteGrassmannian.frameSpan_toFullRankFrame_smul]

/-- Two orthonormal frames spanning the same Grassmannian subspace determine the same outer-product
projection matrix. -/
theorem frameProjectorMat_eq_of_frameSpan_eq {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    {f g : finiteOrthonormalFrame 𝕜 n N}
    (h : finiteGrassmannian.frameSpan f.toFullRankFrame =
      finiteGrassmannian.frameSpan g.toFullRankFrame) :
    frameProjectorMat f = frameProjectorMat g := by
  rcases finiteGrassmannian.frameSpan_toFullRankFrame_eq_iff.mp h with ⟨u, rfl⟩
  exact (frameProjectorMat_smul u f).symm

/-- Action of a `U(n)` frame rotation on an embedded matter vector `matterField`. -/
theorem matterField_smul {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (u : Matrix.unitaryGroup (Fin n) 𝕜) (φ : Fin n → 𝕜) (f : finiteOrthonormalFrame 𝕜 n N) :
    matterField φ (u • f) = matterField ((u : Matrix (Fin n) (Fin n) 𝕜)ᵀ *ᵥ φ) f := by
  ext k
  simp only [matterField_def, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, frameVec_def, finiteOrthonormalFrame.coe_smul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Rotating the frame by `u ∈ U(n)` and transforming the matter coefficients contravariantly by
`(u⁻¹)ᵀ` leaves the embedded wave function `ϕ = ∑ a, φ^a e_a` invariant (Section 2.2, line 194). -/
theorem matterField_inv_transpose_smul {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (u : Matrix.unitaryGroup (Fin n) 𝕜) (φ : Fin n → 𝕜) (f : finiteOrthonormalFrame 𝕜 n N) :
    matterField (((u⁻¹ : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᵀ *ᵥ φ)
      (u • f) = matterField φ f := by
  rw [matterField_smul, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  have hinv : ((u⁻¹ : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) *
      (u : Matrix (Fin n) (Fin n) 𝕜) = 1 := congr_arg Subtype.val (inv_mul_cancel u)
  rw [hinv, Matrix.transpose_one, Matrix.one_mulVec]

/-- The contravariant gauge transformation `(u⁻¹)ᵀ` preserves the Euclidean inner product of matter
coefficient vectors (Section 2.2, line 194). -/
theorem inner_matterCoeff_inv_transpose {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : Matrix.unitaryGroup (Fin n) 𝕜) (φ ψ : Fin n → 𝕜) :
    inner 𝕜
      (WithLp.toLp 2 (((u⁻¹ : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᵀ *ᵥ φ))
      (WithLp.toLp 2 (((u⁻¹ : Matrix.unitaryGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜)ᵀ *ᵥ ψ)) =
      inner 𝕜 (WithLp.toLp 2 φ) (WithLp.toLp 2 ψ) := by
  let v : Matrix.unitaryGroup (Fin n) 𝕜 := ⟨_, Matrix.transpose_mem_unitaryGroup_iff.mpr (u⁻¹).2⟩
  simpa [v, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using
    (Matrix.UnitaryGroup.toLinearIsometryEquiv v).inner_map_map
      (WithLp.toLp 2 φ) (WithLp.toLp 2 ψ)

/-- Inhomogeneous gauge transformation law of the Grassmannian connection `grassmannianConn` under
a differentiable local `U(n)` frame transformation `y ↦ U y • f y`:
`A'_μ = Gᴴ A_μ G + i Gᴴ ∂_μ G`, where `G(y) = (U(y))ᵀ`. -/
theorem grassmannianConn_smul {d n N : ℕ}
    {U : (Fin d → ℝ) → Matrix.unitaryGroup (Fin n) ℂ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hU : ∀ a b, DifferentiableAt ℝ (fun y ↦ (U y : Matrix (Fin n) (Fin n) ℂ) a b) x)
    (hf : DifferentiableAt ℝ (fun y ↦ (f y).1) x) :
    grassmannianConn (fun y ↦ U y • f y) μ x =
      ((U x : Matrix (Fin n) (Fin n) ℂ)ᵀ)ᴴ * grassmannianConn f μ x *
        (U x : Matrix (Fin n) (Fin n) ℂ)ᵀ +
      Complex.I • (((U x : Matrix (Fin n) (Fin n) ℂ)ᵀ)ᴴ *
        matPartialDeriv (fun y ↦ (U y : Matrix (Fin n) (Fin n) ℂ)ᵀ) μ x) := by
  let E : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ := fun y ↦ frameMatrix (f y)
  let G : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun y ↦ (U y : Matrix (Fin n) (Fin n) ℂ)ᵀ
  have hG : ∀ a b, DifferentiableAt ℝ (fun y ↦ G y a b) x := fun a b ↦ hU b a
  have hE : ∀ k a, DifferentiableAt ℝ (fun y ↦ E y k a) x :=
    differentiableAt_frameMatrix_entry hf
  have hUf : ∀ b : Fin n, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (U y • f y).1 b k) x := by
    intro b k
    simp only [finiteOrthonormalFrame.coe_smul, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact DifferentiableAt.fun_sum fun a _ ↦
      (hU b a).fun_mul (differentiableAt_frameCoord hf a k)
  rw [grassmannianConn_eq_I_smul_conjTranspose_mul hUf,
    grassmannianConn_eq_I_smul_conjTranspose_mul (differentiableAt_frameCoord hf)]
  have hEG : (fun y ↦ frameMatrix (U y • f y)) = fun y ↦ E y * G y :=
    funext fun y ↦ frameMatrix_smul (U y) (f y)
  rw [frameMatrix_smul (U x) (f x), hEG, matPartialDeriv_mul hE hG, Matrix.conjTranspose_mul,
    Matrix.mul_add]
  have hEhE : (E x)ᴴ * E x = 1 := frameMatrix_conjTranspose_mul_frameMatrix (f x)
  change Complex.I • ((G x)ᴴ * (E x)ᴴ * (matPartialDeriv E μ x * G x) +
      (G x)ᴴ * (E x)ᴴ * (E x * matPartialDeriv G μ x)) =
    (G x)ᴴ * (Complex.I • ((E x)ᴴ * matPartialDeriv E μ x)) * G x +
      Complex.I • ((G x)ᴴ * matPartialDeriv G μ x)
  calc
    Complex.I • ((G x)ᴴ * (E x)ᴴ * (matPartialDeriv E μ x * G x) +
        (G x)ᴴ * (E x)ᴴ * (E x * matPartialDeriv G μ x))
        = Complex.I • ((G x)ᴴ * ((E x)ᴴ * matPartialDeriv E μ x) * G x) +
            Complex.I • ((G x)ᴴ * ((E x)ᴴ * E x) * matPartialDeriv G μ x) := by
          rw [smul_add]; congr 2 <;> simp only [Matrix.mul_assoc]
    _ = (G x)ᴴ * (Complex.I • ((E x)ᴴ * matPartialDeriv E μ x)) * G x +
          Complex.I • ((G x)ᴴ * matPartialDeriv G μ x) := by
          rw [hEhE, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]

/-- General Yang–Mills gauge covariance: under `A'_μ = Gᴴ A_μ G + i Gᴴ ∂_μ G` for a `C²` unitary
matrix field `G`, the Yang–Mills field strength conjugates homogeneously
(`F'_{μν} = Gᴴ F_{μν} G`). -/
theorem ymFieldStrength_gaugeTransform {d n : ℕ}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {G : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {μ ν : Fin d} {x : Fin d → ℝ}
    (hA : ∀ α a b, DifferentiableAt ℝ (fun y ↦ A α y a b) x)
    (hG : ∀ a b, ContDiff ℝ 2 (fun y ↦ G y a b))
    (hG_unitary : ∀ y, G y ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ymFieldStrength
      (fun α y ↦ (G y)ᴴ * A α y * G y + Complex.I • ((G y)ᴴ * matPartialDeriv G α y)) μ ν x =
      (G x)ᴴ * ymFieldStrength A μ ν x * G x := by
  have hGdiff : ∀ y a b, DifferentiableAt ℝ (fun z ↦ G z a b) y := fun y a b ↦
    ((hG a b).differentiable (by norm_num)).differentiableAt
  have hGhdiff : ∀ y a b, DifferentiableAt ℝ (fun z ↦ (G z)ᴴ a b) y := fun y a b ↦ by
    simpa only [Matrix.conjTranspose_apply] using differentiableAt_star_comp (hGdiff y b a)
  have hdGdiff : ∀ α a b, DifferentiableAt ℝ (fun y ↦ matPartialDeriv G α y a b) x :=
    fun α a b ↦ differentiableAt_matPartialDeriv_of_contDiff_two (hG a b) α x
  have hGhG_one : ∀ y, (G y)ᴴ * G y = 1 := fun y ↦ by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp (hG_unitary y)
  have hGGh_one : ∀ y, G y * (G y)ᴴ = 1 := fun y ↦ by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp (hG_unitary y)
  have hdGh : ∀ α : Fin d,
      matPartialDeriv (fun y ↦ (G y)ᴴ) α x = -((G x)ᴴ * matPartialDeriv G α x * (G x)ᴴ) := by
    intro α
    have h0 : matPartialDeriv (fun y ↦ (G y)ᴴ * G y) α x = 0 := by
      rw [funext hGhG_one]; ext a b; simp [matPartialDeriv_apply]
    rw [matPartialDeriv_mul (hGhdiff x) (hGdiff x)] at h0
    calc
      matPartialDeriv (fun y ↦ (G y)ᴴ) α x
          = (matPartialDeriv (fun y ↦ (G y)ᴴ) α x * G x) * (G x)ᴴ := by
            rw [Matrix.mul_assoc, hGGh_one x, Matrix.mul_one]
      _ = -((G x)ᴴ * matPartialDeriv G α x * (G x)ᴴ) := by
            rw [eq_neg_of_add_eq_zero_left h0, neg_mul]
  let B : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ :=
    fun α y ↦ (G y)ᴴ * A α y * G y + Complex.I • ((G y)ᴴ * matPartialDeriv G α y)
  have hdB : ∀ α β : Fin d,
      matPartialDeriv (B β) α x =
        -((G x)ᴴ * matPartialDeriv G α x * (G x)ᴴ * A β x * G x) +
          (G x)ᴴ * matPartialDeriv (A β) α x * G x +
          (G x)ᴴ * A β x * matPartialDeriv G α x +
          Complex.I • (-((G x)ᴴ * matPartialDeriv G α x * (G x)ᴴ * matPartialDeriv G β x) +
            (G x)ᴴ * matPartialDeriv (matPartialDeriv G β) α x) := by
    intro α β
    have hGhA : ∀ a b, DifferentiableAt ℝ (fun y ↦ ((G y)ᴴ * A β y) a b) x := fun a b ↦ by
      simp only [Matrix.mul_apply]
      exact DifferentiableAt.fun_sum fun c _ ↦ (hGhdiff x a c).fun_mul (hA β c b)
    have hterm1 : ∀ a b, DifferentiableAt ℝ (fun y ↦ ((G y)ᴴ * A β y * G y) a b) x :=
      fun a b ↦ by
        simp only [Matrix.mul_apply]
        exact DifferentiableAt.fun_sum fun c _ ↦ (hGhA a c).fun_mul (hGdiff x c b)
    have hGhdG : ∀ a b, DifferentiableAt ℝ (fun y ↦ ((G y)ᴴ * matPartialDeriv G β y) a b) x :=
      fun a b ↦ by
        simp only [Matrix.mul_apply]
        exact DifferentiableAt.fun_sum fun c _ ↦ (hGhdiff x a c).fun_mul (hdGdiff β c b)
    have hterm2 : ∀ a b,
        DifferentiableAt ℝ (fun y ↦ (Complex.I • ((G y)ᴴ * matPartialDeriv G β y)) a b) x :=
      fun a b ↦ (differentiableAt_const Complex.I).fun_mul (hGhdG a b)
    change matPartialDeriv (fun y ↦ (G y)ᴴ * A β y * G y +
      Complex.I • ((G y)ᴴ * matPartialDeriv G β y)) α x = _
    rw [matPartialDeriv_add hterm1 hterm2, matPartialDeriv_mul hGhA (hGdiff x),
      matPartialDeriv_mul (hGhdiff x) (hA β), matPartialDeriv_const_smul_complex Complex.I hGhdG,
      matPartialDeriv_mul (hGhdiff x) (hdGdiff β), hdGh α]
    simp only [Matrix.add_mul, neg_mul, Matrix.mul_assoc, add_assoc]
  change ymFieldStrength B μ ν x = _
  rw [ymFieldStrength_def, ymFieldStrength_def, hdB μ ν, hdB ν μ, matPartialDeriv_comm hG μ ν x]
  simp only [B]
  let gx := G x
  have hgg : gx * gxᴴ = 1 := hGGh_one x
  have hprod : ∀ (M₁ N₁ M₂ N₂ : Matrix (Fin n) (Fin n) ℂ),
      (gxᴴ * M₁ * gx + Complex.I • (gxᴴ * N₁)) * (gxᴴ * M₂ * gx + Complex.I • (gxᴴ * N₂)) =
        gxᴴ * (M₁ * M₂) * gx + Complex.I • (gxᴴ * M₁ * N₂) +
          Complex.I • (gxᴴ * N₁ * gxᴴ * M₂ * gx) - gxᴴ * N₁ * gxᴴ * N₂ := by
    intro M₁ N₁ M₂ N₂
    have h1 : (gxᴴ * M₁ * gx) * (gxᴴ * M₂ * gx) = gxᴴ * (M₁ * M₂) * gx := by
      calc (gxᴴ * M₁ * gx) * (gxᴴ * M₂ * gx)
          = gxᴴ * M₁ * (gx * gxᴴ) * M₂ * gx := by simp only [Matrix.mul_assoc]
        _ = gxᴴ * (M₁ * M₂) * gx := by rw [hgg, Matrix.mul_one, Matrix.mul_assoc gxᴴ M₁ M₂]
    have h2 : (gxᴴ * M₁ * gx) * (Complex.I • (gxᴴ * N₂)) = Complex.I • (gxᴴ * M₁ * N₂) := by
      rw [Matrix.mul_smul]; congr 1
      calc (gxᴴ * M₁ * gx) * (gxᴴ * N₂) = gxᴴ * M₁ * (gx * gxᴴ) * N₂ := by
            simp only [Matrix.mul_assoc]
        _ = gxᴴ * M₁ * N₂ := by rw [hgg, Matrix.mul_one]
    have h3 : (Complex.I • (gxᴴ * N₁)) * (gxᴴ * M₂ * gx) =
        Complex.I • (gxᴴ * N₁ * gxᴴ * M₂ * gx) := by
      rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    have h4 : (Complex.I • (gxᴴ * N₁)) * (Complex.I • (gxᴴ * N₂)) = -(gxᴴ * N₁ * gxᴴ * N₂) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h1, h2, h3, h4]; abel
  change -(gxᴴ * matPartialDeriv G μ x * gxᴴ * A ν x * gx) +
      gxᴴ * matPartialDeriv (A ν) μ x * gx + gxᴴ * A ν x * matPartialDeriv G μ x +
      Complex.I • (-(gxᴴ * matPartialDeriv G μ x * gxᴴ * matPartialDeriv G ν x) +
        gxᴴ * matPartialDeriv (matPartialDeriv G μ) ν x) -
      (-(gxᴴ * matPartialDeriv G ν x * gxᴴ * A μ x * gx) +
        gxᴴ * matPartialDeriv (A μ) ν x * gx + gxᴴ * A μ x * matPartialDeriv G ν x +
        Complex.I • (-(gxᴴ * matPartialDeriv G ν x * gxᴴ * matPartialDeriv G μ x) +
          gxᴴ * matPartialDeriv (matPartialDeriv G μ) ν x)) -
      Complex.I • ((gxᴴ * A μ x * gx + Complex.I • (gxᴴ * matPartialDeriv G μ x)) *
        (gxᴴ * A ν x * gx + Complex.I • (gxᴴ * matPartialDeriv G ν x)) -
        (gxᴴ * A ν x * gx + Complex.I • (gxᴴ * matPartialDeriv G ν x)) *
          (gxᴴ * A μ x * gx + Complex.I • (gxᴴ * matPartialDeriv G μ x))) =
      gxᴴ * (matPartialDeriv (A ν) μ x - matPartialDeriv (A μ) ν x -
        Complex.I • (A μ x * A ν x - A ν x * A μ x)) * gx
  rw [hprod (A μ x) (matPartialDeriv G μ x) (A ν x) (matPartialDeriv G ν x),
    hprod (A ν x) (matPartialDeriv G ν x) (A μ x) (matPartialDeriv G μ x)]
  simp only [smul_add, smul_sub, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  abel

/-- Covariant conjugation of the Grassmannian Yang–Mills field strength under a `C²` local `U(n)`
gauge transformation `y ↦ U y • f y`. -/
theorem ymFieldStrength_grassmannianConn_smul {d n N : ℕ}
    {U : (Fin d → ℝ) → Matrix.unitaryGroup (Fin n) ℂ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N}
    (hU : ∀ a b, ContDiff ℝ 2 (fun y ↦ (U y : Matrix (Fin n) (Fin n) ℂ) a b))
    (hf : ContDiff ℝ 2 (fun y ↦ (f y).1))
    (μ ν : Fin d) (x : Fin d → ℝ) :
    ymFieldStrength (grassmannianConn (fun y ↦ U y • f y)) μ ν x =
      ((U x : Matrix (Fin n) (Fin n) ℂ)ᵀ)ᴴ *
        ymFieldStrength (grassmannianConn f) μ ν x *
        (U x : Matrix (Fin n) (Fin n) ℂ)ᵀ := by
  let G : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ := fun y ↦ (U y : Matrix (Fin n) (Fin n) ℂ)ᵀ
  have hG2 : ∀ a b, ContDiff ℝ 2 (fun y ↦ G y a b) := fun a b ↦ hU b a
  have hG_unitary : ∀ y, G y ∈ Matrix.unitaryGroup (Fin n) ℂ := fun y ↦
    Matrix.transpose_mem_unitaryGroup_iff.mpr (U y).2
  have hconn_eq : grassmannianConn (fun y ↦ U y • f y) =
      fun α y ↦ (G y)ᴴ * grassmannianConn f α y * G y +
        Complex.I • ((G y)ᴴ * matPartialDeriv G α y) :=
    funext fun α ↦ funext fun y ↦ grassmannianConn_smul
      (fun a b ↦ ((hU a b).differentiable (by norm_num)).differentiableAt)
      ((hf.differentiable (by norm_num)).differentiableAt)
  have hE2 : ∀ k a, ContDiff ℝ 2 (fun y ↦ frameMatrix (f y) k a) := fun k a ↦ by
    simpa only [frameMatrix_apply] using (contDiff_pi.mp ((contDiff_pi.mp hf) a)) k
  have hA_diff : ∀ α a b, DifferentiableAt ℝ (fun y ↦ grassmannianConn f α y a b) x := by
    intro α a b
    have hA_mat : (fun y ↦ grassmannianConn f α y a b) =
        fun y ↦ Complex.I * ∑ k : Fin N, star (frameMatrix (f y) k a) *
          matPartialDeriv (fun z ↦ frameMatrix (f z)) α y k b := by
      funext y
      have hdiff_y : DifferentiableAt ℝ (fun z ↦ (f z).1) y :=
        (hf.differentiable (by norm_num)).differentiableAt
      have hm := grassmannianConn_eq_I_smul_conjTranspose_mul (μ := α) (x := y)
        (differentiableAt_frameCoord hdiff_y)
      have h : grassmannianConn f α y a b =
          (Complex.I • ((frameMatrix (f y))ᴴ *
            matPartialDeriv (fun z ↦ frameMatrix (f z)) α y)) a b := by rw [hm]
      simpa only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, smul_eq_mul]
        using h
    rw [hA_mat]
    refine (differentiableAt_const Complex.I).fun_mul (DifferentiableAt.fun_sum fun k _ ↦ ?_)
    exact (differentiableAt_star_comp (((hE2 k a).differentiable (by norm_num)).differentiableAt))
      |>.fun_mul (differentiableAt_matPartialDeriv_of_contDiff_two (hE2 k b) α x)
  rw [hconn_eq]
  exact ymFieldStrength_gaugeTransform hA_diff hG2 hG_unitary

/-- Global `U(N)` transformations on the ambient Euclidean space leave Eq. (4) (`grassmannianConn`)
identically invariant (Section 2.2, line 194). -/
@[simp]
theorem grassmannianConn_unitaryMap {d n N : ℕ}
    (V : Matrix.unitaryGroup (Fin N) ℂ)
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N) (μ : Fin d) (x : Fin d → ℝ) :
    grassmannianConn (fun y ↦ finiteOrthonormalFrame.unitaryMap V (f y)) μ x =
      grassmannianConn f μ x := by
  let L : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv V
  let LR : EuclideanSpace ℂ (Fin N) ≃L[ℝ] EuclideanSpace ℂ (Fin N) :=
    L.toContinuousLinearEquiv.restrictScalars ℝ
  have hvec : ∀ y : Fin d → ℝ, ∀ c : Fin n,
      frameVec (finiteOrthonormalFrame.unitaryMap V (f y)) c = L (frameVec (f y) c) := by
    intro y c; ext k
    simp only [frameVec_apply, finiteOrthonormalFrame.coe_unitaryMap]
    change ((V : Matrix (Fin N) (Fin N) ℂ) *ᵥ (f y).1 c) k =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv V (frameVec (f y) c)) k
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, frameVec_def]
  ext a b
  simp only [grassmannianConn_apply]
  congr 1
  have hderiv : partialDeriv (fun y ↦ frameVec (finiteOrthonormalFrame.unitaryMap V (f y)) b) μ x =
      L (partialDeriv (fun y ↦ frameVec (f y) b) μ x) := by
    have hfn : (fun y ↦ frameVec (finiteOrthonormalFrame.unitaryMap V (f y)) b) =
        LR ∘ fun y ↦ frameVec (f y) b := funext fun y ↦ hvec y b
    rw [partialDeriv_def, partialDeriv_def, hfn, LR.comp_fderiv]; rfl
  rw [hvec x a, hderiv, L.inner_map_map]

/-! ### 4. Literature Notation Equivalences (Section 2.2) -/

/-- Construct a `TauCeti.finiteOrthonormalFrame 𝕜 n N` directly from an isometric `N × n` matrix
`V` satisfying `Vᴴ * V = 1` (Atiyah / Dubois-Violette rectangular-matrix convention, lines
198–202). -/
def frameOfIsometryMatrix {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (V : Matrix (Fin N) (Fin n) 𝕜) (hV : Vᴴ * V = 1) : finiteOrthonormalFrame 𝕜 n N :=
  ⟨fun a k ↦ V k a, by
    rw [orthonormal_iff_ite]
    intro a b
    have h := congr_fun (congr_fun hV a) b
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using h⟩

@[simp]
theorem frameMatrix_frameOfIsometryMatrix {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (V : Matrix (Fin N) (Fin n) 𝕜) (hV : Vᴴ * V = 1) :
    frameMatrix (frameOfIsometryMatrix V hV) = V := by
  ext k a
  simp [frameMatrix_apply, frameOfIsometryMatrix]

@[simp]
theorem frameProjectorMat_frameOfIsometryMatrix {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (V : Matrix (Fin N) (Fin n) 𝕜) (hV : Vᴴ * V = 1) :
    frameProjectorMat (frameOfIsometryMatrix V hV) = V * Vᴴ := by
  rw [frameProjectorMat_def, frameMatrix_frameOfIsometryMatrix]

/-- In the Dubois-Violette / Atiyah rectangular-matrix representation `V(x)ᴴ * V(x) = 1`, the
Grassmannian connection evaluates to `A_μ = i Vᴴ ∂_μ V` (Section 2.2, lines 198–202). -/
theorem grassmannianConn_frameOfIsometryMatrix {d n N : ℕ}
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (hV : ∀ y, (V y)ᴴ * V y = 1)
    {μ : Fin d} {x : Fin d → ℝ} (hVdiff : ∀ k a, DifferentiableAt ℝ (fun y ↦ V y k a) x) :
    grassmannianConn (fun y ↦ frameOfIsometryMatrix (V y) (hV y)) μ x =
      Complex.I • ((V x)ᴴ * matPartialDeriv V μ x) := by
  rw [grassmannianConn_eq_I_smul_conjTranspose_mul fun b k ↦ hVdiff k b]
  simp only [frameMatrix_frameOfIsometryMatrix]

/-- `CP^{N-1}` unit-vector (`n = 1`) specialization (Section 2.2, lines 205–218): normalization
`z† · z = 1`, rank-1 projector `P^j_k = z^j z^*_k`, and connection `A_μ = i z† ∂_μ z`. -/
theorem cpModel_frameProjectorMat_and_conn {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ 1 N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 0 k) x) :
    (∑ k : Fin N, star ((f x).1 0 k) * (f x).1 0 k = 1) ∧
      (∀ j k : Fin N, frameProjectorMat (f x) j k = (f x).1 0 j * star ((f x).1 0 k)) ∧
      grassmannianConn f μ x 0 0 =
        Complex.I * ∑ k : Fin N, star ((f x).1 0 k) *
          partialDeriv (fun y ↦ (f y).1 0 k) μ x := by
  have hnorm : ∑ k : Fin N, star ((f x).1 0 k) * (f x).1 0 k = 1 := by
    have h := congr_fun (congr_fun (frameMatrix_conjTranspose_mul_frameMatrix (f x)) 0) 0
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, frameMatrix_apply] using h
  refine ⟨hnorm, fun j k ↦ by simp [frameProjectorMat_apply], ?_⟩
  have hconn := grassmannianConn_eq_I_smul_conjTranspose_mul (μ := μ) (x := x)
    fun b k ↦ by simpa only [Fin.eq_zero b] using hf k
  have h00 := congr_fun (congr_fun hconn 0) 0
  simpa [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, frameMatrix_apply,
    matPartialDeriv_apply] using h00

/-- Felsager–Leinaas–Gliozzi scaled `SO(2)` vector potential `λ e_1 · ∂_μ e_2` equals
`-λ A_μ` (`A_μ = e_2 · ∂_μ e_1`) for any differentiable real `2`-frame (Section 2.2, line 221). -/
theorem felsager_scaled_conn_eq_neg_so2VectorPotential {d N : ℕ} (lam : ℝ)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ (f y).1) x) :
    lam * inner ℝ (frameVec (f x) 0) (partialDeriv (fun y ↦ frameVec (f y) 1) μ x) =
      -lam * so2VectorPotential f μ x := by
  rw [← realFrameConn_apply, so2VectorPotential_eq_neg_realFrameConn_of_diff hf]
  ring

/-- Embed a unitary matrix `B ∈ U(N)` as a square orthonormal frame `finiteOrthonormalFrame ℂ N N`
(Bars–Stoll corner/angle representation, Section 2.2, lines 226–227). -/
def unitaryMatrixFrame {N : ℕ} (B : Matrix.unitaryGroup (Fin N) ℂ) :
    finiteOrthonormalFrame ℂ N N :=
  frameOfIsometryMatrix (B : Matrix (Fin N) (Fin N) ℂ) (by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp B.2)

@[simp]
theorem frameMatrix_unitaryMatrixFrame {N : ℕ} (B : Matrix.unitaryGroup (Fin N) ℂ) :
    frameMatrix (unitaryMatrixFrame B) = (B : Matrix (Fin N) (Fin N) ℂ) := by
  rw [unitaryMatrixFrame, frameMatrix_frameOfIsometryMatrix]

/-- Any `C²` unitary corner/angle field `B : ℝ^d → U(N)` yields `A_μ = i B† ∂_μ B` with
identically vanishing Yang–Mills curvature `F_{μν} = 0` (Section 2.2, lines 184, 226–227). -/
theorem grassmannianConn_unitaryMatrixFrame_pureGauge {d N : ℕ}
    (B : (Fin d → ℝ) → Matrix.unitaryGroup (Fin N) ℂ)
    (hB : ∀ k a, ContDiff ℝ 2 (fun y ↦ (B y : Matrix (Fin N) (Fin N) ℂ) k a))
    (μ ν : Fin d) (x : Fin d → ℝ) :
    grassmannianConn (fun y ↦ unitaryMatrixFrame (B y)) μ x =
        Complex.I • ((B x : Matrix (Fin N) (Fin N) ℂ)ᴴ *
          matPartialDeriv (fun y ↦ (B y : Matrix (Fin N) (Fin N) ℂ)) μ x) ∧
      ymFieldStrength (grassmannianConn (fun y ↦ unitaryMatrixFrame (B y))) μ ν x = 0 := by
  have hf2 : ContDiff ℝ 2 (fun y ↦ (unitaryMatrixFrame (B y)).1) :=
    contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun k ↦ hB k a
  have hBdiff : ∀ k a, DifferentiableAt ℝ (fun y ↦ (B y : Matrix (Fin N) (Fin N) ℂ) k a) x :=
    fun k a ↦ ((hB k a).differentiable (by norm_num)).differentiableAt
  refine ⟨?_, ymFieldStrength_grassmannianConn_eq_zero_of_eq_dim hf2 μ ν x⟩
  exact grassmannianConn_frameOfIsometryMatrix (fun y ↦ (B y : Matrix (Fin N) (Fin N) ℂ))
    (fun y ↦ by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp (B y).2)
    hBdiff

/-! ### 5. Wilczek–Zee Adiabatic Parallel Transport (Section 2.2) -/

private lemma frameProjectorOp_eq_zero_iff_inner {n N : ℕ}
    (f : finiteOrthonormalFrame ℂ n N) (v : EuclideanSpace ℂ (Fin N)) :
    frameProjectorOp f v = 0 ↔ ∀ b : Fin n, inner ℂ (frameVec f b) v = 0 := by
  constructor
  · intro h0 b
    have h := congr_arg (inner ℂ (frameVec f b)) h0
    rw [inner_zero_right, frameProjectorOp_apply, inner_sum] at h
    simpa only [inner_smul_right, inner_frameVec, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using h
  · intro hb
    rw [frameProjectorOp_apply]
    simp [hb]

/-- Direct time-curve Wilczek–Zee adiabatic parallel-transport characterization (Section 2.2,
lines 229–230): for a differentiable frame curve `ψ : ℝ → finiteOrthonormalFrame ℂ n N` and
coefficient curve `c : ℝ → Fin n → ℂ`, the tangential projection of `dΨ/dt` vanishes at `t`
if and only if `dc_b/dt = i ∑_a (i ⟪ψ_b, dψ_a/dt⟫) c_a(t)`. -/
theorem wilczekZee_curve_parallelTransport_iff {n N : ℕ}
    {ψ : ℝ → finiteOrthonormalFrame ℂ n N} {c : ℝ → Fin n → ℂ} {t : ℝ}
    (hψ : DifferentiableAt ℝ (fun s ↦ (ψ s).1) t)
    (hc : ∀ a : Fin n, DifferentiableAt ℝ (fun s ↦ c s a) t) :
    (frameProjectorOp (ψ t) (deriv (fun s ↦ matterField (c s) (ψ s)) t) = 0 ↔
        ∀ b : Fin n, inner ℂ (frameVec (ψ t) b)
          (deriv (fun s ↦ matterField (c s) (ψ s)) t) = 0) ∧
      ((∀ b : Fin n, inner ℂ (frameVec (ψ t) b)
          (deriv (fun s ↦ matterField (c s) (ψ s)) t) = 0) ↔
        ∀ b : Fin n, deriv (fun s ↦ c s b) t =
          Complex.I * ∑ a : Fin n,
            (Complex.I * inner ℂ (frameVec (ψ t) b) (deriv (fun s ↦ frameVec (ψ s) a) t)) *
              c t a) := by
  let toLpCLM : (Fin N → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    ((WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm : (Fin N → ℂ) →ₗ[ℂ] _).restrictScalars ℝ
      |>.toContinuousLinearMap
  have hfa : ∀ a : Fin n, DifferentiableAt ℝ (fun s ↦ frameVec (ψ s) a) t := fun a ↦ by
    have hfn : (fun s ↦ frameVec (ψ s) a) = fun s ↦ toLpCLM ((ψ s).1 a) :=
      funext fun s ↦ frameVec_def _ _
    rw [hfn]
    exact toLpCLM.differentiableAt.comp t (differentiableAt_pi.mp hψ a)
  have hdΨ : HasDerivAt (fun s ↦ matterField (c s) (ψ s))
      (∑ a : Fin n, (c t a • deriv (fun s ↦ frameVec (ψ s) a) t +
        deriv (fun s ↦ c s a) t • frameVec (ψ t) a)) t := by
    have hfun : (fun s ↦ matterField (c s) (ψ s)) =
        fun s ↦ ∑ a : Fin n, c s a • frameVec (ψ s) a :=
      funext fun s ↦ matterField_def (c s) (ψ s)
    rw [hfun]
    exact HasDerivAt.fun_sum fun a _ ↦ (hc a).hasDerivAt.smul (hfa a).hasDerivAt
  have hinner : ∀ b : Fin n,
      inner ℂ (frameVec (ψ t) b) (deriv (fun s ↦ matterField (c s) (ψ s)) t) =
        deriv (fun s ↦ c s b) t +
          ∑ a : Fin n, c t a *
            inner ℂ (frameVec (ψ t) b) (deriv (fun s ↦ frameVec (ψ s) a) t) := by
    intro b
    rw [hdΨ.deriv, inner_sum]
    simp only [inner_add_right, inner_smul_right, Finset.sum_add_distrib, inner_frameVec,
      mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_comm]
  refine ⟨frameProjectorOp_eq_zero_iff_inner (ψ t) _, ?_⟩
  refine forall_congr' fun b ↦ ?_
  rw [hinner b]
  have hsum : Complex.I * ∑ a : Fin n,
      (Complex.I * inner ℂ (frameVec (ψ t) b) (deriv (fun s ↦ frameVec (ψ s) a) t)) *
        c t a =
      -∑ a : Fin n, c t a *
        inner ℂ (frameVec (ψ t) b) (deriv (fun s ↦ frameVec (ψ s) a) t) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc
      Complex.I * ((Complex.I * inner ℂ (frameVec (ψ t) b)
          (deriv (fun s ↦ frameVec (ψ s) a) t)) * c t a)
        = (Complex.I * Complex.I) * (c t a *
            inner ℂ (frameVec (ψ t) b) (deriv (fun s ↦ frameVec (ψ s) a) t)) := by ring
      _ = -(c t a * inner ℂ (frameVec (ψ t) b) (deriv (fun s ↦ frameVec (ψ s) a) t)) := by simp
  rw [hsum]
  constructor
  · intro h; exact eq_neg_of_add_eq_zero_left h
  · intro h; rw [h, neg_add_cancel]

/-- Parameter-space Wilczek–Zee adiabatic parallel-transport equation along a differentiable curve
`γ : ℝ → (Fin d → ℝ)` (Section 2.2, lines 229–230, repaired with `+i` under Eq. (4)'s Hermitian
connection `A_μ = i Eᴴ ∂_μ E`):
`P(γ(t)) dΨ/dt = 0 ↔ ∀ b, dc_b/dt = i ∑_{μ,a} (A_μ(γ(t)))^b_a c_a(t) dγ^μ/dt`. -/
theorem wilczekZee_parallelTransport_iff {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N}
    {γ : ℝ → (Fin d → ℝ)} {c : ℝ → Fin n → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ (f y).1) (γ t))
    (hγ : DifferentiableAt ℝ γ t)
    (hc : ∀ a : Fin n, DifferentiableAt ℝ (fun s ↦ c s a) t) :
    (frameProjectorOp (f (γ t)) (deriv (fun s ↦ matterField (c s) (f (γ s))) t) = 0 ↔
        ∀ b : Fin n, inner ℂ (frameVec (f (γ t)) b)
          (deriv (fun s ↦ matterField (c s) (f (γ s))) t) = 0) ∧
      ((∀ b : Fin n, inner ℂ (frameVec (f (γ t)) b)
          (deriv (fun s ↦ matterField (c s) (f (γ s))) t) = 0) ↔
        ∀ b : Fin n, deriv (fun s ↦ c s b) t =
          Complex.I * ∑ μ : Fin d, ∑ a : Fin n,
            grassmannianConn f μ (γ t) b a * c t a *
              ((deriv (fun s ↦ γ s μ) t : ℝ) : ℂ)) := by
  let toLpCLM : (Fin N → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
    ((WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm : (Fin N → ℂ) →ₗ[ℂ] _).restrictScalars ℝ
      |>.toContinuousLinearMap
  have hcomp : DifferentiableAt ℝ (fun s ↦ (f (γ s)).1) t := hf.comp t hγ
  have hbase := wilczekZee_curve_parallelTransport_iff (ψ := fun s ↦ f (γ s)) hcomp hc
  have hfa : ∀ a : Fin n,
      deriv (fun s ↦ frameVec (f (γ s)) a) t =
        ∑ μ : Fin d, ((deriv (fun s ↦ γ s μ) t : ℝ) : ℂ) •
          partialDeriv (fun y ↦ frameVec (f y) a) μ (γ t) := by
    intro a
    let g : (Fin d → ℝ) → EuclideanSpace ℂ (Fin N) := fun y ↦ frameVec (f y) a
    have hg : DifferentiableAt ℝ g (γ t) := by
      have hfn : g = fun y ↦ toLpCLM ((f y).1 a) := funext fun y ↦ frameVec_def _ _
      rw [hfn]
      exact toLpCLM.differentiableAt.comp (γ t) (differentiableAt_pi.mp hf a)
    have hcomp_g : HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (deriv γ t)) t :=
      hg.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
    have hγ_exp : deriv γ t = ∑ μ : Fin d, deriv (fun s ↦ γ s μ) t • Pi.single μ (1 : ℝ) := by
      ext ν
      let pr : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ν
      have hpr : HasDerivAt (fun s ↦ pr (γ s)) (pr (deriv γ t)) t :=
        pr.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
      change pr (deriv γ t) = (∑ μ : Fin d, deriv (fun s ↦ γ s μ) t • Pi.single μ (1 : ℝ)) ν
      rw [← hpr.deriv]
      simp [pr, Pi.single_apply]
    have hg_deriv : deriv (g ∘ γ) t =
        ∑ μ : Fin d, ((deriv (fun s ↦ γ s μ) t : ℝ) : ℂ) •
          partialDeriv (fun y ↦ frameVec (f y) a) μ (γ t) := by
      rw [hcomp_g.deriv, hγ_exp, map_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [map_smul, Complex.coe_smul, partialDeriv_def]
    exact hg_deriv
  refine ⟨hbase.1, hbase.2.trans (forall_congr' fun b ↦ ?_)⟩
  have hmatch :
      Complex.I * ∑ a : Fin n,
          (Complex.I * inner ℂ (frameVec (f (γ t)) b)
            (deriv (fun s ↦ frameVec (f (γ s)) a) t)) * c t a =
        Complex.I * ∑ μ : Fin d, ∑ a : Fin n,
          grassmannianConn f μ (γ t) b a * c t a *
            ((deriv (fun s ↦ γ s μ) t : ℝ) : ℂ) := by
    congr 1
    simp_rw [hfa, inner_sum, inner_smul_right, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [grassmannianConn_apply]
    ring
  rw [hmatch]

/-! ### 6. Dubois-Violette–Georgelin Identity and Hidden Time Dependence (Section 2.4) -/

private lemma differentiableAt_frameProjectorMat_entry {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N}
    (hf : ContDiff ℝ 2 (fun y ↦ (f y).1)) (x : Fin d → ℝ) (j k : Fin N) :
    DifferentiableAt ℝ (fun y ↦ frameProjectorMat (f y) j k) x := by
  have hE2 : ∀ k' a, ContDiff ℝ 2 (fun y ↦ frameMatrix (f y) k' a) := fun k' a ↦ by
    simpa only [frameMatrix_apply] using (contDiff_pi.mp ((contDiff_pi.mp hf) a)) k'
  have hEdiff : ∀ k' a, DifferentiableAt ℝ (fun y ↦ frameMatrix (f y) k' a) x := fun k' a ↦
    ((hE2 k' a).differentiable (by norm_num)).differentiableAt
  have hEhdiff : ∀ a k', DifferentiableAt ℝ (fun y ↦ (frameMatrix (f y))ᴴ a k') x := fun a k' ↦ by
    simpa only [Matrix.conjTranspose_apply] using differentiableAt_star_comp (hEdiff k' a)
  have hPdef : (fun y ↦ frameProjectorMat (f y) j k) = fun y ↦
      ∑ a : Fin n, frameMatrix (f y) j a * (frameMatrix (f y))ᴴ a k := funext fun y ↦ by
    simp
  rw [hPdef]
  exact DifferentiableAt.fun_sum fun a _ ↦ (hEdiff j a).fun_mul (hEhdiff a k)

private theorem frameProjectorMat_mul_partialDeriv_mul_self {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N}
    (hf : ContDiff ℝ 2 (fun y ↦ (f y).1)) (α : Fin d) (x : Fin d → ℝ) :
    let P := fun y ↦ frameProjectorMat (f y)
    P x * matPartialDeriv P α x * P x = 0 := by
  intro P
  have hPdiff : ∀ j k, DifferentiableAt ℝ (fun y ↦ P y j k) x :=
    differentiableAt_frameProjectorMat_entry hf x
  have hidem : matPartialDeriv P α x =
      matPartialDeriv P α x * P x + P x * matPartialDeriv P α x := by
    have hfn : (fun y ↦ P y * P y) = P := funext fun y ↦ frameProjectorMat_mul_self (f y)
    have hd := matPartialDeriv_mul (μ := α) (x := x) hPdiff hPdiff
    rwa [hfn] at hd
  have hleft := congr_arg (fun M ↦ P x * M) hidem
  rw [Matrix.mul_add, ← Matrix.mul_assoc (P x) (P x), frameProjectorMat_mul_self (f x)] at hleft
  have hsub := congr_arg (fun M ↦ M - P x * matPartialDeriv P α x) hleft
  rw [add_sub_cancel_right, sub_self] at hsub
  simpa [Matrix.mul_assoc] using hsub.symm

/-- Repaired Dubois-Violette–Georgelin identity (Section 2.4, Eq. (10), line 298, with factor `i`
from Eq. (4)'s Hermitian connection):
`E(x) F_{μν}(x) E(x)ᴴ = i P(x) [∂_μ P(x), ∂_ν P(x)]`. -/
theorem duboisVioletteGeorgelin_identity {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N}
    (hf : ContDiff ℝ 2 (fun y ↦ (f y).1)) (μ ν : Fin d) (x : Fin d → ℝ) :
    let P := fun y ↦ frameProjectorMat (f y)
    frameMatrix (f x) * ymFieldStrength (grassmannianConn f) μ ν x * (frameMatrix (f x))ᴴ =
      Complex.I • (P x * (matPartialDeriv P μ x * matPartialDeriv P ν x -
        matPartialDeriv P ν x * matPartialDeriv P μ x)) := by
  intro P
  have hPdiff : ∀ j k, DifferentiableAt ℝ (fun y ↦ P y j k) x :=
    differentiableAt_frameProjectorMat_entry hf x
  have hidem : ∀ α : Fin d, matPartialDeriv P α x =
      matPartialDeriv P α x * P x + P x * matPartialDeriv P α x := fun α ↦ by
    have hfn : (fun y ↦ P y * P y) = P := funext fun y ↦ frameProjectorMat_mul_self (f y)
    have hd := matPartialDeriv_mul (μ := α) (x := x) hPdiff hPdiff
    rwa [hfn] at hd
  have hterm : ∀ α β : Fin d,
      P x * (matPartialDeriv P α x * matPartialDeriv P β x) * P x =
        P x * (matPartialDeriv P α x * matPartialDeriv P β x) := fun α β ↦ by
    have h0α := frameProjectorMat_mul_partialDeriv_mul_self hf α x
    have h0β := frameProjectorMat_mul_partialDeriv_mul_self hf β x
    have h1 : P x * matPartialDeriv P α x = P x * matPartialDeriv P α x * (1 - P x) := by
      rw [Matrix.mul_sub, Matrix.mul_one, h0α, sub_zero]
    have h2 : (1 - P x) * matPartialDeriv P β x = matPartialDeriv P β x * P x := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      nth_rw 1 [hidem β]
      rw [add_sub_cancel_right]
    calc
      P x * (matPartialDeriv P α x * matPartialDeriv P β x) * P x
          = (P x * matPartialDeriv P α x) * (matPartialDeriv P β x * P x) := by
            simp only [Matrix.mul_assoc]
      _ = (P x * matPartialDeriv P α x * (1 - P x)) * ((1 - P x) * matPartialDeriv P β x) := by
            rw [← h1, ← h2]
      _ = P x * matPartialDeriv P α x * ((1 - P x) * (1 - P x)) * matPartialDeriv P β x := by
            simp only [Matrix.mul_assoc]
      _ = P x * matPartialDeriv P α x * (1 - P x) * matPartialDeriv P β x := by
            have hidem1 : (1 - P x) * (1 - P x) = 1 - P x := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
                frameProjectorMat_mul_self (f x)]
              abel
            rw [hidem1]
      _ = P x * (matPartialDeriv P α x * matPartialDeriv P β x) := by
            rw [← h1, Matrix.mul_assoc]
  have hcurv := ymFieldStrength_grassmannianConn_eq_proj_commutator hf μ ν x
  change frameMatrix (f x) * ymFieldStrength (grassmannianConn f) μ ν x * (frameMatrix (f x))ᴴ =
    Complex.I • (P x * (matPartialDeriv P μ x * matPartialDeriv P ν x -
      matPartialDeriv P ν x * matPartialDeriv P μ x))
  calc
    frameMatrix (f x) * ymFieldStrength (grassmannianConn f) μ ν x * (frameMatrix (f x))ᴴ
        = Complex.I • ((frameMatrix (f x) * (frameMatrix (f x))ᴴ) *
            (matPartialDeriv P μ x * matPartialDeriv P ν x -
              matPartialDeriv P ν x * matPartialDeriv P μ x) *
            (frameMatrix (f x) * (frameMatrix (f x))ᴴ)) := by
          rw [hcurv, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          simp only [P, Matrix.mul_assoc]
    _ = Complex.I • (P x * (matPartialDeriv P μ x * matPartialDeriv P ν x -
          matPartialDeriv P ν x * matPartialDeriv P μ x) * P x) := by
          simp only [P, frameProjectorMat_def]
    _ = Complex.I • (P x * (matPartialDeriv P μ x * matPartialDeriv P ν x -
          matPartialDeriv P ν x * matPartialDeriv P μ x)) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hterm μ ν, hterm ν μ, ← Matrix.mul_sub]

/-- Symmetric sandwich form `E F_{μν} Eᴴ = i P [∂_μ P, ∂_ν P] P` of Eq. (10). -/
theorem duboisVioletteGeorgelin_sandwich_identity {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N}
    (hf : ContDiff ℝ 2 (fun y ↦ (f y).1)) (μ ν : Fin d) (x : Fin d → ℝ) :
    let P := fun y ↦ frameProjectorMat (f y)
    frameMatrix (f x) * ymFieldStrength (grassmannianConn f) μ ν x * (frameMatrix (f x))ᴴ =
      Complex.I • (P x * (matPartialDeriv P μ x * matPartialDeriv P ν x -
        matPartialDeriv P ν x * matPartialDeriv P μ x) * P x) := by
  intro P
  have hcurv := ymFieldStrength_grassmannianConn_eq_proj_commutator hf μ ν x
  rw [hcurv, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [P, frameProjectorMat_def, Matrix.mul_assoc]

/-- Hidden time dependence of electric fields in the Grassmannian school (Section 2.4, lines
300–303): if any electric field component `F_{0i}(x) ≠ 0`, then `∂_0 P(x) ≠ 0`, and in every
neighborhood of `x` there exists a point `y` differing only in the time coordinate `y_0` where both
the Grassmannian projector `frameProjectorMat` and the gauge fiber `frameSpan` differ from their
values at `x`. -/
theorem hidden_time_dependence_of_electric_field {d n N : ℕ} [NeZero d]
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N}
    (hf : ContDiff ℝ 2 (fun y ↦ (f y).1)) (i : Fin d) {x : Fin d → ℝ}
    (hE : ymFieldStrength (grassmannianConn f) 0 i x ≠ 0) :
    matPartialDeriv (fun y ↦ frameProjectorMat (f y)) 0 x ≠ 0 ∧
      ∀ U ∈ nhds x, ∃ y ∈ U, (∀ j : Fin d, j ≠ 0 → y j = x j) ∧
        frameProjectorMat (f y) ≠ frameProjectorMat (f x) ∧
        finiteGrassmannian.frameSpan (f y).toFullRankFrame ≠
          finiteGrassmannian.frameSpan (f x).toFullRankFrame := by
  have hd0 : matPartialDeriv (fun y ↦ frameProjectorMat (f y)) 0 x ≠ 0 := by
    intro hzero
    apply hE
    rw [ymFieldStrength_grassmannianConn_eq_proj_commutator hf 0 i x, hzero]
    simp
  refine ⟨hd0, fun U hU ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ → (Fin d → ℝ) := fun s ↦ x + s • Pi.single (0 : Fin d) (1 : ℝ)
  have hconst_P : ∀ s ∈ Metric.ball (0 : ℝ) ε,
      frameProjectorMat (f (δ s)) = frameProjectorMat (f x) := by
    intro s hs
    have hdist : dist (δ s) x < ε := by
      rw [dist_eq_norm, show δ s - x = s • Pi.single (0 : Fin d) (1 : ℝ) from by simp [δ],
        norm_smul, Real.norm_eq_abs]
      have hsingle : ‖(Pi.single (0 : Fin d) (1 : ℝ) : Fin d → ℝ)‖ = 1 := by
        rw [Pi.norm_single, norm_one]
      rw [hsingle, mul_one]
      simpa [Real.dist_eq] using hs
    have hy : ∀ j : Fin d, j ≠ 0 → δ s j = x j := fun j hj ↦ by
      simp [δ, hj]
    by_contra hneq
    exact hneq (frameProjectorMat_eq_of_frameSpan_eq (hnone (δ s) (hball hdist) hy hneq))
  have hPdiff : ∀ j k, DifferentiableAt ℝ (fun y ↦ frameProjectorMat (f y) j k) x :=
    differentiableAt_frameProjectorMat_entry hf x
  have hδ : HasDerivAt δ (Pi.single (0 : Fin d) (1 : ℝ)) 0 := by
    have hl : HasDerivAt (fun s : ℝ ↦ s • (Pi.single (0 : Fin d) (1 : ℝ) : Fin d → ℝ))
        ((1 : ℝ) • (Pi.single (0 : Fin d) (1 : ℝ) : Fin d → ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const _
    simpa [δ, one_smul] using hl.const_add x
  have hd0_zero : matPartialDeriv (fun y ↦ frameProjectorMat (f y)) 0 x = 0 := by
    ext j k
    have hPdiff0 : DifferentiableAt ℝ (fun y ↦ frameProjectorMat (f y) j k) (δ 0) := by
      simpa [δ] using hPdiff j k
    have hc := hPdiff0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hδ
    have hev : (fun s ↦ frameProjectorMat (f (δ s)) j k) =ᶠ[nhds (0 : ℝ)]
        fun _ ↦ frameProjectorMat (f x) j k := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hεpos) fun s hs ↦ ?_
      exact congr_fun (congr_fun (hconst_P s hs) j) k
    have hderiv0 : deriv (fun s ↦ frameProjectorMat (f (δ s)) j k) 0 = 0 := by
      rw [hev.deriv_eq, deriv_const]
    have hδ0 : δ 0 = x := by simp [δ]
    rw [hδ0] at hc
    rw [matPartialDeriv_apply, partialDeriv_def, ← hc.deriv]
    dsimp only [Function.comp_def]
    rw [hderiv0]
    rfl
  exact hd0 hd0_zero

/-- Smooth `4`D `U(1)` (`n = 1 < N = 2`) Grassmannian witness frame on Minkowski coordinate chart
`(t, x, y, z) ↦ (cos x, exp(-i t) sin x)` exhibiting a non-zero electric field `F_{01}`. -/
def electricFieldWitnessFrame (x : Fin 4 → ℝ) : finiteOrthonormalFrame ℂ 1 2 :=
  ⟨fun _ ↦ ![(Real.cos (x 1) : ℂ),
      Complex.exp (-Complex.I * (x 0 : ℂ)) * (Real.sin (x 1) : ℂ)], by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a; fin_cases b
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_mul,
      Complex.conj_ofReal]
    have hexp : starRingEnd ℂ (Complex.exp (-Complex.I * (x 0 : ℂ))) *
        Complex.exp (-Complex.I * (x 0 : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      simp
    have hcs : ((Real.cos (x 1)) ^ 2 : ℂ) + ((Real.sin (x 1)) ^ 2 : ℂ) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (x 1)
    linear_combination ((Real.sin (x 1)) ^ 2 : ℂ) * hexp + hcs⟩

@[simp]
theorem electricFieldWitnessFrame_apply_zero (x : Fin 4 → ℝ) (a : Fin 1) :
    (electricFieldWitnessFrame x).1 a 0 = (Real.cos (x 1) : ℂ) := by
  fin_cases a; rfl

@[simp]
theorem electricFieldWitnessFrame_apply_one (x : Fin 4 → ℝ) (a : Fin 1) :
    (electricFieldWitnessFrame x).1 a 1 =
      Complex.exp (-Complex.I * (x 0 : ℂ)) * (Real.sin (x 1) : ℂ) := by
  fin_cases a; rfl

/-- `electricFieldWitnessFrame` is globally `C^∞` smooth on `ℝ⁴`. -/
theorem contDiff_electricFieldWitnessFrame :
    ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ (electricFieldWitnessFrame x).1) := by
  refine contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun k ↦ ?_
  fin_cases a; fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, electricFieldWitnessFrame_apply_zero]
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)).contDiff)
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, electricFieldWitnessFrame_apply_one]
    have h0 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ -Complex.I * (x 0 : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (0 : Fin 4)).contDiff)
    have h1 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ (Real.sin (x 1) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (1 : Fin 4)).contDiff)
    exact (Complex.contDiff_exp.comp h0).mul h1

/-- Concrete 4D `U(1)` non-vacuity witness for `hidden_time_dependence_of_electric_field`: at
`x₀ = ![0, π / 4, 0, 0]`, `electricFieldWitnessFrame` has electric field `F_{01} = -1 ≠ 0`,
non-vanishing projector time derivative `∂_0 P(x₀) ≠ 0`, and non-constant time-dependent
Grassmannian subspaces in every neighborhood of `x₀`. -/
theorem electricFieldWitness_time_dependence :
    let x₀ : Fin 4 → ℝ := ![0, Real.pi / 4, 0, 0]
    ymFieldStrength (grassmannianConn electricFieldWitnessFrame) 0 1 x₀ 0 0 = -1 ∧
      ymFieldStrength (grassmannianConn electricFieldWitnessFrame) 0 1 x₀ ≠ 0 ∧
      matPartialDeriv (fun y ↦ frameProjectorMat (electricFieldWitnessFrame y)) 0 x₀ ≠ 0 ∧
      ∀ U ∈ nhds x₀, ∃ y ∈ U, (∀ j : Fin 4, j ≠ 0 → y j = x₀ j) ∧
        frameProjectorMat (electricFieldWitnessFrame y) ≠
          frameProjectorMat (electricFieldWitnessFrame x₀) ∧
        finiteGrassmannian.frameSpan (electricFieldWitnessFrame y).toFullRankFrame ≠
          finiteGrassmannian.frameSpan (electricFieldWitnessFrame x₀).toFullRankFrame := by
  let x₀ : Fin 4 → ℝ := ![0, Real.pi / 4, 0, 0]
  have hf_cd : ContDiff ℝ 2 (fun y ↦ (electricFieldWitnessFrame y).1) :=
    contDiff_electricFieldWitnessFrame.of_le (by simp)
  have hf_diff : ∀ y : Fin 4 → ℝ, ∀ a : Fin 1, ∀ k : Fin 2,
      DifferentiableAt ℝ (fun z ↦ (electricFieldWitnessFrame z).1 a k) y := fun y a k ↦
    (((contDiff_pi.mp ((contDiff_pi.mp contDiff_electricFieldWitnessFrame) a)) k).differentiable
      (by simp)).differentiableAt
  have hcexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
      (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)
    have h := (Complex.hasDerivAt_exp (-Complex.I * (t : ℂ))).comp t hlin
    dsimp only [Function.comp_def] at h
    convert h using 1
    ring
  have hp0 : ∀ y : Fin 4 → ℝ, ∀ μ : Fin 4,
      partialDeriv (fun z : Fin 4 → ℝ ↦ (electricFieldWitnessFrame z).1 0 0) μ y =
        if μ = 1 then ((-Real.sin (y 1) : ℝ) : ℂ) else 0 := fun y μ ↦ by
    let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    have hc := ((Real.hasDerivAt_cos (p1 y)).ofReal_comp).hasFDerivAt.comp y p1.hasFDerivAt
    rw [show (fun z : Fin 4 → ℝ ↦ (electricFieldWitnessFrame z).1 0 0) =
      (fun s : ℝ ↦ (Real.cos s : ℂ)) ∘ p1 from rfl, partialDeriv_eq_of_hasFDerivAt hc]
    fin_cases μ <;> simp [p1]
  have hp1 : ∀ y : Fin 4 → ℝ, ∀ μ : Fin 4,
      partialDeriv (fun z : Fin 4 → ℝ ↦ (electricFieldWitnessFrame z).1 0 1) μ y =
        if μ = 0 then
          -Complex.I * Complex.exp (-Complex.I * (y 0 : ℂ)) * (Real.sin (y 1) : ℂ)
        else if μ = 1 then
          Complex.exp (-Complex.I * (y 0 : ℂ)) * (Real.cos (y 1) : ℂ)
        else 0 := fun y μ ↦ by
    let p0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    have hd0 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ Complex.exp (-Complex.I * (z 0 : ℂ))) y :=
      ((hcexp_deriv (p0 y)).hasFDerivAt.comp y p0.hasFDerivAt).differentiableAt
    have hd1 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ (Real.sin (z 1) : ℂ)) y :=
      (((Real.hasDerivAt_sin (p1 y)).ofReal_comp).hasFDerivAt.comp y
        p1.hasFDerivAt).differentiableAt
    have hd_e0 : partialDeriv (fun z : Fin 4 → ℝ ↦ Complex.exp (-Complex.I * (z 0 : ℂ))) μ y =
        if μ = 0 then -Complex.I * Complex.exp (-Complex.I * (y 0 : ℂ)) else 0 := by
      have hc := (hcexp_deriv (p0 y)).hasFDerivAt.comp y p0.hasFDerivAt
      rw [show (fun z : Fin 4 → ℝ ↦ Complex.exp (-Complex.I * (z 0 : ℂ))) =
        (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ))) ∘ p0 from rfl,
        partialDeriv_eq_of_hasFDerivAt hc]
      fin_cases μ <;> simp [p0]
    have hd_s1 : partialDeriv (fun z : Fin 4 → ℝ ↦ (Real.sin (z 1) : ℂ)) μ y =
        if μ = 1 then (Real.cos (y 1) : ℂ) else 0 := by
      have hc := ((Real.hasDerivAt_sin (p1 y)).ofReal_comp).hasFDerivAt.comp y p1.hasFDerivAt
      rw [show (fun z : Fin 4 → ℝ ↦ (Real.sin (z 1) : ℂ)) =
        (fun s : ℝ ↦ (Real.sin s : ℂ)) ∘ p1 from rfl, partialDeriv_eq_of_hasFDerivAt hc]
      fin_cases μ <;> simp [p1]
    rw [show (fun z : Fin 4 → ℝ ↦ (electricFieldWitnessFrame z).1 0 1) =
      fun z ↦ Complex.exp (-Complex.I * (z 0 : ℂ)) * (Real.sin (z 1) : ℂ) from rfl,
      partialDeriv_mul hd0 hd1, hd_e0, hd_s1]
    fin_cases μ <;> simp
  have hA0 : ∀ y : Fin 4 → ℝ,
      grassmannianConn electricFieldWitnessFrame 0 y 0 0 = ((Real.sin (y 1)) ^ 2 : ℂ) := by
    intro y
    rw [grassmannianConn_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, partialDeriv_frameVec_apply (hf_diff y 0) 0,
      partialDeriv_frameVec_apply (hf_diff y 0) 1, hp0 y 0, hp1 y 0]
    simp only [frameVec_apply, Pi.star_apply, electricFieldWitnessFrame_apply_zero,
      electricFieldWitnessFrame_apply_one, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_mul, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
    have hexp : starRingEnd ℂ (Complex.exp (-Complex.I * (y 0 : ℂ))) *
        Complex.exp (-Complex.I * (y 0 : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      simp
    calc
      Complex.I * (-Complex.I * Complex.exp (-Complex.I * (y 0 : ℂ)) * (Real.sin (y 1) : ℂ) *
          (starRingEnd ℂ (Complex.exp (-Complex.I * (y 0 : ℂ))) * (Real.sin (y 1) : ℂ)))
        = -(Complex.I * Complex.I) * ((Real.sin (y 1)) ^ 2 : ℂ) *
            (starRingEnd ℂ (Complex.exp (-Complex.I * (y 0 : ℂ))) *
              Complex.exp (-Complex.I * (y 0 : ℂ))) := by ring
      _ = ((Real.sin (y 1)) ^ 2 : ℂ) := by rw [Complex.I_mul_I, hexp]; ring
  have hA1 : ∀ y : Fin 4 → ℝ,
      grassmannianConn electricFieldWitnessFrame 1 y 0 0 = 0 := by
    intro y
    rw [grassmannianConn_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, partialDeriv_frameVec_apply (hf_diff y 0) 0,
      partialDeriv_frameVec_apply (hf_diff y 0) 1, hp0 y 1, hp1 y 1]
    simp only [frameVec_apply, Pi.star_apply, electricFieldWitnessFrame_apply_zero,
      electricFieldWitnessFrame_apply_one, Fin.isValue, one_ne_zero, ↓reduceIte, Complex.star_def,
      map_mul, Complex.conj_ofReal, Complex.ofReal_neg]
    have hexp : starRingEnd ℂ (Complex.exp (-Complex.I * (y 0 : ℂ))) *
        Complex.exp (-Complex.I * (y 0 : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      simp
    linear_combination Complex.I * (Real.cos (y 1) : ℂ) * (Real.sin (y 1) : ℂ) * hexp
  have hF00 : ymFieldStrength (grassmannianConn electricFieldWitnessFrame) 0 1 x₀ 0 0 = -1 := by
    rw [ymFieldStrength_def]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matPartialDeriv_apply,
      Matrix.mul_apply, Fin.sum_univ_one]
    have hA1_fn : (fun y ↦ grassmannianConn electricFieldWitnessFrame 1 y 0 0) = fun _ ↦ 0 :=
      funext hA1
    have hA0_fn : (fun y ↦ grassmannianConn electricFieldWitnessFrame 0 y 0 0) =
        fun y ↦ ((Real.sin (y 1)) ^ 2 : ℂ) :=
      funext hA0
    rw [hA1_fn, hA0_fn, partialDeriv_const]
    have hs2 : HasDerivAt (fun s : ℝ ↦ ((Real.sin s) ^ 2 : ℂ)) 1 (Real.pi / 4) := by
      have hr : HasDerivAt (fun s : ℝ ↦ (Real.sin s) ^ 2) 1 (Real.pi / 4) := by
        have hp := (Real.hasDerivAt_sin (Real.pi / 4)).pow 2
        convert hp using 1
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
        linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simpa [Complex.ofReal_pow] using hr.ofReal_comp
    let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    have hcomp := hs2.hasFDerivAt.comp x₀ p1.hasFDerivAt
    have hd : partialDeriv (fun y : Fin 4 → ℝ ↦ ((Real.sin (y 1)) ^ 2 : ℂ)) 1 x₀ = 1 := by
      rw [show (fun y : Fin 4 → ℝ ↦ ((Real.sin (y 1)) ^ 2 : ℂ)) =
        (fun s : ℝ ↦ ((Real.sin s) ^ 2 : ℂ)) ∘ p1 from rfl,
        partialDeriv_eq_of_hasFDerivAt hcomp]
      simp [p1]
    rw [hd]; ring
  have hF_ne : ymFieldStrength (grassmannianConn electricFieldWitnessFrame) 0 1 x₀ ≠ 0 := by
    intro h0
    have hz := congr_fun (congr_fun h0 0) 0
    rw [hF00, Matrix.zero_apply] at hz
    simp at hz
  have htd := hidden_time_dependence_of_electric_field hf_cd 1 hF_ne
  exact ⟨hF00, hF_ne, htd.1, htd.2⟩

end

end Papers.arxiv_1308_1092
