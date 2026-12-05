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

public import Papers.arxiv_1308_1092.Defs
public import Papers.arxiv_1308_1092.HaagensenJohnsonSpin
public import Papers.arxiv_1308_1092.NashTetradFrame

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Mapping Hidden-Spatial-Geometry onto the Grassmannian School

Formalizes Equations (18)–(22) of Section 4 (`\label{sec4}`) of Alsid and Serna (2015), *Unifying
Geometrical Representations of Gauge Theory* (`arXiv:1308.1092v1`), proving the general
tetrad–Grassmannian connection correspondence and its `SU(2) / SO(3)` specialization recovering the
Haagensen–Johnson gauge potential.

## Main declarations

- `realFrameConn_transpose`, `realFrameConn_self`, `grassmannianConn_complexifyFrame_apply`:
  skew-symmetry of `realFrameConn` and `i • realFrameConn` identification with `grassmannianConn`.
- `differentiableAt_coordTangents_entry`, `differentiableAt_tetradToFrame_of_nhds`: local
  differentiability of coordinate tangents and neighborhood-matched Grassmannian frames.
- `tetrad_grassmannian_substitution`, `tetrad_grassmannian_inv_eq`,
  `tetrad_grassmannian_realFrameConn_eq_of_eventuallyEq`,
  `tetrad_grassmannian_general_eq_of_eventuallyEq`, `tetrad_grassmannian_realFrameConn_eq`,
  `tetrad_grassmannian_general_eq`: general tetrad–Grassmannian bridge equations (Eqs. (18)–(20)).
- `grassmannianConn_complexifyFrame_so3`, `tetrad_grassmannian_so3_eq`,
  `tetrad_grassmannian_so3_eq_haagensenJohnsonA`: adjoint `SU(2) / SO(3)` expansion (Eqs. (21)–(22))
  and exact recovery of `haagensenJohnsonA`.

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v1`), Section 4
  (`\label{sec4}`, `\label{substitution}`, `\label{temp1}`, `\label{EqTetradGeneral}`,
  `\label{EqHSGGrassmanianVersionTetradExpression}`, Eqs. (18)–(22), lines 421–448).
-/

public section

open scoped ContDiff Matrix Topology
open TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

/-- Skew-symmetry `(ω_μ)ᵀ = -ω_μ` of the real `so(n)` frame connection `realFrameConn`. -/
theorem realFrameConn_transpose {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ b : Fin n, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x) :
    (realFrameConn f μ x)ᵀ = -realFrameConn f μ x := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, realFrameConn_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  have horth : (fun y ↦ ∑ r : Fin N, (f y).1 a r * (f y).1 b r) =
      fun _ ↦ if a = b then (1 : ℝ) else 0 := by
    ext y
    have h := inner_frameVec (f y) a b
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  have hd : partialDeriv (fun y ↦ ∑ r : Fin N, (f y).1 a r * (f y).1 b r) μ x = 0 := by
    rw [horth, partialDeriv_const]
  rw [partialDeriv_sum fun r _ ↦ (hf a r).fun_mul (hf b r)] at hd
  have hsum : (∑ r : Fin N, partialDeriv (fun y ↦ frameVec (f y) a) μ x r * (f x).1 b r) +
      ∑ r : Fin N, (f x).1 a r * partialDeriv (fun y ↦ frameVec (f y) b) μ x r = 0 := by
    rw [← Finset.sum_add_distrib]
    rw [← hd]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [partialDeriv_frameVec_apply (hf a) r, partialDeriv_frameVec_apply (hf b) r,
      partialDeriv_mul (hf a r) (hf b r)]
  have h1 : (∑ r : Fin N, partialDeriv (fun y ↦ frameVec (f y) a) μ x r * frameVec (f x) b r) =
      ∑ r : Fin N, partialDeriv (fun y ↦ frameVec (f y) a) μ x r * (f x).1 b r := by
    simp only [frameVec_apply]
  have h2 : (∑ r : Fin N, partialDeriv (fun y ↦ frameVec (f y) b) μ x r * frameVec (f x) a r) =
      ∑ r : Fin N, (f x).1 a r * partialDeriv (fun y ↦ frameVec (f y) b) μ x r := by
    simp only [frameVec_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  linarith

/-- Diagonal entries of `realFrameConn` vanish for a differentiable real orthonormal frame. -/
theorem realFrameConn_self {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ b : Fin n, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x) (a : Fin n) :
    realFrameConn f μ x a a = 0 := by
  have h := congr_fun (congr_fun (realFrameConn_transpose (f := f) (μ := μ) hf) a) a
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

/-- Relation `grassmannianConn (complexifyFrame ∘ f) = i • realFrameConn f` for differentiable real
orthonormal frames. -/
theorem grassmannianConn_complexifyFrame_apply {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ b : Fin n, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x) (a b : Fin n) :
    grassmannianConn (fun y ↦ complexifyFrame (f y)) μ x a b =
      Complex.I * (realFrameConn f μ x a b : ℂ) := by
  have hfc : ∀ c : Fin n, ∀ r : Fin N,
      DifferentiableAt ℝ (fun y ↦ (complexifyFrame (f y)).1 c r) x := fun c r ↦ by
    simp only [complexifyFrame_apply]
    exact Complex.ofRealCLM.differentiableAt.comp x (hf c r)
  have hofReal : ∀ c : Fin n, ∀ r : Fin N,
      partialDeriv (fun y ↦ ((f y).1 c r : ℂ)) μ x =
        ((partialDeriv (fun y ↦ (f y).1 c r) μ x : ℝ) : ℂ) := fun c r ↦ by
    have hc : HasFDerivAt (fun y ↦ ((f y).1 c r : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (f y).1 c r) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hf c r).hasFDerivAt
    rw [partialDeriv_def, partialDeriv_def, hc.fderiv]
    rfl
  rw [grassmannianConn_apply, realFrameConn_apply]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [partialDeriv_frameVec_apply (hfc b) r, partialDeriv_frameVec_apply (hf b) r]
  have hfc' : partialDeriv (fun y ↦ (complexifyFrame (f y)).1 b r) μ x =
      ((partialDeriv (fun y ↦ (f y).1 b r) μ x : ℝ) : ℂ) := by
    simp only [complexifyFrame_apply]
    exact hofReal b r
  rw [hfc', frameVec_def, frameVec_def]
  change ((partialDeriv (fun y ↦ (f y).1 b r) μ x : ℝ) : ℂ) *
      star ((complexifyFrame (f x)).1 a r) =
    ((partialDeriv (fun y ↦ (f y).1 b r) μ x * star ((f x).1 a r) : ℝ) : ℂ)
  simp only [complexifyFrame_apply, star_trivial, Complex.ofReal_mul]
  rw [show star ((f x).1 a r : ℂ) = ((f x).1 a r : ℂ) from Complex.conj_ofReal _]

private theorem differentiableAt_det {d n : ℕ}
    {u : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin d → ℝ}
    (hu : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x) :
    DifferentiableAt ℝ (fun y ↦ (u y).det) x := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  fun_prop

private theorem differentiableAt_inv_apply {d n : ℕ}
    {u : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ} {x : Fin d → ℝ}
    (hu : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0) (k b : Fin n) :
    DifferentiableAt ℝ (fun y ↦ (u y)⁻¹ k b) x := by
  have hdet_diff : DifferentiableAt ℝ (fun y ↦ (u y).det) x := differentiableAt_det hu
  have hadj : DifferentiableAt ℝ (fun y ↦ (u y).adjugate k b) x := by
    simp_rw [Matrix.adjugate_apply]
    refine differentiableAt_det fun a c ↦ ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiableAt_const _
    · exact hu a c
  have hinv_eq : (fun y ↦ (u y)⁻¹ k b) = fun y ↦ ((u y).det)⁻¹ * (u y).adjugate k b := by
    ext y
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet_diff.inv hu_det).fun_mul hadj

private theorem partialDeriv_mul_inv_add {d n : ℕ}
    {u : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℝ} {j : Fin d} {x : Fin d → ℝ}
    (hu : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0) (a b : Fin n) :
    (∑ k : Fin n, (u x)⁻¹ k b * partialDeriv (fun y ↦ u y a k) j x) +
      ∑ k : Fin n, u x a k * partialDeriv (fun y ↦ (u y)⁻¹ k b) j x = 0 := by
  have hdet_nhds : ∀ᶠ y in 𝓝 x, (u y).det ≠ 0 :=
    (differentiableAt_det hu).continuousAt.eventually_ne hu_det
  have hev : (fun y ↦ ∑ k : Fin n, u y a k * (u y)⁻¹ k b) =ᶠ[𝓝 x]
      fun _ ↦ if a = b then (1 : ℝ) else 0 :=
    hdet_nhds.mono fun y hy ↦ by
      have hmul := congr_fun (congr_fun (mul_inv_of_det_ne_zero hy) a) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  have hd : partialDeriv (fun y ↦ ∑ k : Fin n, u y a k * (u y)⁻¹ k b) j x = 0 := by
    rw [partialDeriv_congr_nhds hev j, partialDeriv_const]
  rw [partialDeriv_sum fun k _ ↦ (hu a k).fun_mul (differentiableAt_inv_apply hu hu_det k b)] at hd
  rw [← Finset.sum_add_distrib, ← hd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_mul (hu a k) (differentiableAt_inv_apply hu hu_det k b)]
  ring

/-- Differentiability at `x` of each coordinate tangent entry `y ↦ coordTangents X y m r` for any
`C²` map `X`. -/
theorem differentiableAt_coordTangents_entry {n N : ℕ} {X : (Fin n → ℝ) → (Fin N → ℝ)}
    {x : Fin n → ℝ} (hX : ContDiffAt ℝ 2 X x) (m : Fin n) (r : Fin N) :
    DifferentiableAt ℝ (fun y ↦ coordTangents X y m r) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ X) x :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ev : ((Fin n → ℝ) →L[ℝ] (Fin N → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) r).comp
      (ContinuousLinearMap.apply ℝ (Fin N → ℝ) (Pi.single m 1))
  have hfun : (fun y ↦ coordTangents X y m r) = fun y ↦ ev (fderiv ℝ X y) := by
    ext y; simp [ev, coordTangents_def, partialDeriv_def]
  rw [hfun]
  exact ev.differentiableAt.comp x hdf

/-- Differentiability at `x` of each frame entry `y ↦ (F y).1 c r` whenever `F` agrees on a
neighborhood of `x` with `tetradToGrassmannianFrame` for a `C²` map `X` and differentiable
nonsingular tetrad `u`. -/
theorem differentiableAt_tetradToFrame_of_nhds {n N : ℕ}
    {X : (Fin n → ℝ) → (Fin N → ℝ)} {u : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {F : (Fin n → ℝ) → finiteOrthonormalFrame ℝ n N} {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (hF : ∀ᶠ y in 𝓝 x, ∀ a r, (F y).1 a r = ∑ i : Fin n, (u y)⁻¹ i a * coordTangents X y i r)
    (c : Fin n) (r : Fin N) :
    DifferentiableAt ℝ (fun y ↦ (F y).1 c r) x := by
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (hF.mono fun y hy ↦ hy c r)
  exact DifferentiableAt.fun_sum fun m _ ↦
    (differentiableAt_inv_apply hu_diff hu_det m c).fun_mul
      (differentiableAt_coordTangents_entry hX m r)

/-- Equation (18) (`\label{substitution}`): expressing the Grassmannian connection
`(A_j)^a_b = grassmannianConn (complexifyFrame ∘ F) j x a b` in terms of tetrads and coordinate
tangent vectors gives `(u^a_i t^i) · ∂_j((u⁻¹)^k_b t_k) = -i (A_j)^a_b`. -/
theorem tetrad_grassmannian_substitution {n N : ℕ}
    {X : (Fin n → ℝ) → (Fin N → ℝ)} {u : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {F : (Fin n → ℝ) → finiteOrthonormalFrame ℝ n N} {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (ht : tangentMetric (coordTangents X x) = tetradMetric (u x))
    (hF : ∀ᶠ y in 𝓝 x, ∀ a r, (F y).1 a r = ∑ i : Fin n, (u y)⁻¹ i a * coordTangents X y i r)
    (j a b : Fin n) :
    (∑ r : Fin N, ((∑ i : Fin n, u x a i * cotangentVec (coordTangents X x) i r : ℝ) : ℂ) *
      ((partialDeriv (fun y ↦ ∑ k : Fin n, (u y)⁻¹ k b * coordTangents X y k r) j x : ℝ) : ℂ)) =
      -Complex.I * grassmannianConn (fun y ↦ complexifyFrame (F y)) j x a b := by
  have hF_diff : ∀ c : Fin n, ∀ r : Fin N, DifferentiableAt ℝ (fun y ↦ (F y).1 c r) x :=
    differentiableAt_tetradToFrame_of_nhds hX hu_diff hu_det hF
  rw [grassmannianConn_complexifyFrame_apply hF_diff a b]
  have hI : -Complex.I * (Complex.I * (realFrameConn F j x a b : ℂ)) =
      (realFrameConn F j x a b : ℂ) := by
    rw [← mul_assoc]
    simp
  rw [hI, realFrameConn_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hFx : (F x).1 a r = ∑ i : Fin n, u x a i * cotangentVec (coordTangents X x) i r := by
    rw [hF.self_of_nhds a r, ← tetradToGrassmannianFrame_apply (coordTangents X x) (u x) ht hu_det,
      tetradToGrassmannianFrame_eq_sum_cotangentVec]
  have hFp : partialDeriv (fun y ↦ frameVec (F y) b) j x r =
      partialDeriv (fun y ↦ ∑ k : Fin n, (u y)⁻¹ k b * coordTangents X y k r) j x := by
    rw [partialDeriv_frameVec_apply (hF_diff b) r]
    exact partialDeriv_congr_nhds (hF.mono fun y hy ↦ hy b r) j
  simp only [star_trivial, frameVec_apply, hFx, hFp, Complex.ofReal_mul]
  ring

/-- Equation (19) (`\label{temp1}`): expanding Eq. (18) by the Leibniz rule and the Gauss
cotangent-Christoffel formula yields
`∑_{i,k} u^a_i δ^i_k ∂_j (u⁻¹)^k_b + i (A_j)^a_b + ∑_{i,k} u^a_i (u⁻¹)^k_b Γ^i_{jk} = 0`. -/
theorem tetrad_grassmannian_inv_eq {n N : ℕ}
    {X : (Fin n → ℝ) → (Fin N → ℝ)} {u : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {F : (Fin n → ℝ) → finiteOrthonormalFrame ℝ n N} {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (ht : tangentMetric (coordTangents X x) = tetradMetric (u x))
    (hg : g =ᶠ[𝓝 x] fun y ↦ tangentMetric (coordTangents X y))
    (hF : ∀ᶠ y in 𝓝 x, ∀ a r, (F y).1 a r = ∑ i : Fin n, (u y)⁻¹ i a * coordTangents X y i r)
    (j a b : Fin n) :
    (∑ i : Fin n, ∑ k : Fin n,
      (u x a i : ℂ) * (if i = k then (1 : ℂ) else 0) *
        ((partialDeriv (fun y ↦ (u y)⁻¹ k b) j x : ℝ) : ℂ)) +
      Complex.I * grassmannianConn (fun y ↦ complexifyFrame (F y)) j x a b +
      ∑ i : Fin n, ∑ k : Fin n,
        (u x a i : ℂ) * ((u x)⁻¹ k b : ℂ) * (christoffelSymbol g i j k x : ℂ) = 0 := by
  have htr_diff : ∀ k : Fin n, ∀ r : Fin N,
      DifferentiableAt ℝ (fun y ↦ coordTangents X y k r) x :=
    differentiableAt_coordTangents_entry hX
  have hg_det : (tangentMetric (coordTangents X x)).det ≠ 0 := by
    rw [ht, det_tetradMetric]
    exact pow_ne_zero 2 hu_det
  have hreal : (∑ r : Fin N, (∑ i : Fin n, u x a i * cotangentVec (coordTangents X x) i r) *
      partialDeriv (fun y ↦ ∑ k : Fin n, (u y)⁻¹ k b * coordTangents X y k r) j x) =
      (∑ i : Fin n, ∑ k : Fin n, u x a i * (if i = k then (1 : ℝ) else 0) *
        partialDeriv (fun y ↦ (u y)⁻¹ k b) j x) +
      ∑ i : Fin n, ∑ k : Fin n, u x a i * (u x)⁻¹ k b * christoffelSymbol g i j k x := by
    have hp : ∀ r : Fin N,
        partialDeriv (fun y ↦ ∑ k : Fin n, (u y)⁻¹ k b * coordTangents X y k r) j x =
          ∑ k : Fin n, (partialDeriv (fun y ↦ (u y)⁻¹ k b) j x * coordTangents X x k r +
            (u x)⁻¹ k b * partialDeriv (fun y ↦ coordTangents X y k r) j x) := fun r ↦ by
      rw [partialDeriv_sum fun k _ ↦
        (differentiableAt_inv_apply hu_diff hu_det k b).fun_mul (htr_diff k r)]
      refine Finset.sum_congr rfl fun k _ ↦
        partialDeriv_mul (differentiableAt_inv_apply hu_diff hu_det k b) (htr_diff k r)
    simp_rw [hp]
    have hsplit : (∑ r : Fin N, (∑ i : Fin n, u x a i * cotangentVec (coordTangents X x) i r) *
        ∑ k : Fin n, (partialDeriv (fun y ↦ (u y)⁻¹ k b) j x * coordTangents X x k r +
          (u x)⁻¹ k b * partialDeriv (fun y ↦ coordTangents X y k r) j x)) =
        (∑ i : Fin n, ∑ k : Fin n, u x a i *
          (∑ r : Fin N, cotangentVec (coordTangents X x) i r * coordTangents X x k r) *
            partialDeriv (fun y ↦ (u y)⁻¹ k b) j x) +
        ∑ i : Fin n, ∑ k : Fin n, u x a i * (u x)⁻¹ k b *
          ∑ r : Fin N, cotangentVec (coordTangents X x) i r *
            partialDeriv (fun y ↦ coordTangents X y k r) j x := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_add]
      congr 1
      · calc
          (∑ r : Fin N, ∑ k : Fin n, ∑ i : Fin n,
              u x a i * cotangentVec (coordTangents X x) i r *
                (partialDeriv (fun y ↦ (u y)⁻¹ k b) j x * coordTangents X x k r)) =
              ∑ k : Fin n, ∑ r : Fin N, ∑ i : Fin n,
                u x a i * cotangentVec (coordTangents X x) i r *
                  (partialDeriv (fun y ↦ (u y)⁻¹ k b) j x * coordTangents X x k r) :=
            Finset.sum_comm
          _ = ∑ k : Fin n, ∑ i : Fin n, ∑ r : Fin N,
                u x a i * (cotangentVec (coordTangents X x) i r * coordTangents X x k r) *
                  partialDeriv (fun y ↦ (u y)⁻¹ k b) j x := by
            congr 1; ext k; rw [Finset.sum_comm]
            congr 1; ext i; congr 1; ext r; ring
          _ = ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin N,
                u x a i * (cotangentVec (coordTangents X x) i r * coordTangents X x k r) *
                  partialDeriv (fun y ↦ (u y)⁻¹ k b) j x := Finset.sum_comm
      · calc
          (∑ r : Fin N, ∑ k : Fin n, ∑ i : Fin n,
              u x a i * cotangentVec (coordTangents X x) i r *
                ((u x)⁻¹ k b * partialDeriv (fun y ↦ coordTangents X y k r) j x)) =
              ∑ k : Fin n, ∑ r : Fin N, ∑ i : Fin n,
                u x a i * cotangentVec (coordTangents X x) i r *
                  ((u x)⁻¹ k b * partialDeriv (fun y ↦ coordTangents X y k r) j x) :=
            Finset.sum_comm
          _ = ∑ k : Fin n, ∑ i : Fin n, ∑ r : Fin N,
                u x a i * (u x)⁻¹ k b *
                  (cotangentVec (coordTangents X x) i r *
                    partialDeriv (fun y ↦ coordTangents X y k r) j x) := by
            congr 1; ext k; rw [Finset.sum_comm]
            congr 1; ext i; congr 1; ext r; ring
          _ = ∑ i : Fin n, ∑ k : Fin n, ∑ r : Fin N,
                u x a i * (u x)⁻¹ k b *
                  (cotangentVec (coordTangents X x) i r *
                    partialDeriv (fun y ↦ coordTangents X y k r) j x) := Finset.sum_comm
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [cotangentVec_dot_tangent hg_det i k]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← gauss_cotangent_christoffel hX i j k, ← christoffelSymbol_congr_nhds hg i j k]
  have hsub := tetrad_grassmannian_substitution hX hu_diff hu_det ht hF j a b
  have hcast :
      (∑ r : Fin N, ((∑ i : Fin n, u x a i * cotangentVec (coordTangents X x) i r : ℝ) : ℂ) *
      ((partialDeriv (fun y ↦ ∑ k : Fin n, (u y)⁻¹ k b * coordTangents X y k r) j x : ℝ) : ℂ)) =
      (∑ i : Fin n, ∑ k : Fin n,
        (u x a i : ℂ) * (if i = k then (1 : ℂ) else 0) *
          ((partialDeriv (fun y ↦ (u y)⁻¹ k b) j x : ℝ) : ℂ)) +
      ∑ i : Fin n, ∑ k : Fin n,
        (u x a i : ℂ) * ((u x)⁻¹ k b : ℂ) * (christoffelSymbol g i j k x : ℂ) := by
    have hc := congr_arg (Complex.ofReal : ℝ → ℂ) hreal
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add] using hc
  rw [add_right_comm _ (Complex.I * _), ← hcast, hsub]
  ring

/-- Real form of Equation (20) (`\label{EqTetradGeneral}`):
`∂_j u^a_k + ∑_b (ω_j)^a_b u^b_k - ∑_i u^a_i Γ^i_{jk} = 0` for `ω = realFrameConn F`. -/
theorem tetrad_grassmannian_realFrameConn_eq_of_eventuallyEq {n N : ℕ}
    {X : (Fin n → ℝ) → (Fin N → ℝ)} {u : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {F : (Fin n → ℝ) → finiteOrthonormalFrame ℝ n N} {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (ht : tangentMetric (coordTangents X x) = tetradMetric (u x))
    (hg : g =ᶠ[𝓝 x] fun y ↦ tangentMetric (coordTangents X y))
    (hF : ∀ᶠ y in 𝓝 x, ∀ a r, (F y).1 a r = ∑ i : Fin n, (u y)⁻¹ i a * coordTangents X y i r)
    (j a k : Fin n) :
    partialDeriv (fun y ↦ u y a k) j x +
      ∑ b : Fin n, realFrameConn F j x a b * u x b k -
      ∑ i : Fin n, u x a i * christoffelSymbol g i j k x = 0 := by
  have hF_diff : ∀ c : Fin n, ∀ r : Fin N, DifferentiableAt ℝ (fun y ↦ (F y).1 c r) x :=
    differentiableAt_tetradToFrame_of_nhds hX hu_diff hu_det hF
  have hinv_u : (u x)⁻¹ * u x = 1 := inv_mul_of_det_ne_zero hu_det
  have hstep : ∀ b : Fin n,
      -(∑ m : Fin n, (u x)⁻¹ m b * partialDeriv (fun y ↦ u y a m) j x) -
        realFrameConn F j x a b +
        ∑ i : Fin n, ∑ m : Fin n, u x a i * (u x)⁻¹ m b * christoffelSymbol g i j m x = 0 := by
    intro b
    have h19 := congr_arg Complex.re (tetrad_grassmannian_inv_eq hX hu_diff hu_det ht hg hF j a b)
    rw [grassmannianConn_complexifyFrame_apply hF_diff a b] at h19
    have hII : Complex.I * (Complex.I * (realFrameConn F j x a b : ℂ)) =
        -(realFrameConn F j x a b : ℂ) := by
      rw [← mul_assoc]
      simp
    rw [hII] at h19
    have hre : (∑ m : Fin n, u x a m * partialDeriv (fun y ↦ (u y)⁻¹ m b) j x) +
        (-realFrameConn F j x a b) +
        ∑ i : Fin n, ∑ m : Fin n, u x a i * (u x)⁻¹ m b * christoffelSymbol g i j m x = 0 := by
      simpa [Complex.add_re, Complex.mul_re] using h19
    linarith [partialDeriv_mul_inv_add hu_diff hu_det a b (j := j), hre]
  have hsum : ∑ b : Fin n, (-u x b k) *
      (-(∑ m : Fin n, (u x)⁻¹ m b * partialDeriv (fun y ↦ u y a m) j x) -
        realFrameConn F j x a b +
        ∑ i : Fin n, ∑ m : Fin n, u x a i * (u x)⁻¹ m b * christoffelSymbol g i j m x) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by rw [hstep b]; ring
  have hterm1 : (∑ b : Fin n, u x b k * ∑ m : Fin n, (u x)⁻¹ m b *
      partialDeriv (fun y ↦ u y a m) j x) = partialDeriv (fun y ↦ u y a k) j x := by
    calc
      (∑ b : Fin n, u x b k * ∑ m : Fin n, (u x)⁻¹ m b * partialDeriv (fun y ↦ u y a m) j x) =
          ∑ m : Fin n, ((u x)⁻¹ * u x) m k * partialDeriv (fun y ↦ u y a m) j x := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = partialDeriv (fun y ↦ u y a k) j x := by simp [hinv_u, Matrix.one_apply]
  have hterm3 : (∑ b : Fin n, u x b k * ∑ i : Fin n, ∑ m : Fin n,
      u x a i * (u x)⁻¹ m b * christoffelSymbol g i j m x) =
      ∑ i : Fin n, u x a i * christoffelSymbol g i j k x := by
    calc
      (∑ b : Fin n, u x b k * ∑ i : Fin n, ∑ m : Fin n,
          u x a i * (u x)⁻¹ m b * christoffelSymbol g i j m x) =
          ∑ i : Fin n, u x a i *
            ∑ m : Fin n, ((u x)⁻¹ * u x) m k * christoffelSymbol g i j m x := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ i : Fin n, u x a i * christoffelSymbol g i j k x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hinv_u, Matrix.one_apply]
  have hexp : ∑ b : Fin n, (-u x b k) *
      (-(∑ m : Fin n, (u x)⁻¹ m b * partialDeriv (fun y ↦ u y a m) j x) -
        realFrameConn F j x a b +
        ∑ i : Fin n, ∑ m : Fin n, u x a i * (u x)⁻¹ m b * christoffelSymbol g i j m x) =
      (∑ b : Fin n, u x b k * ∑ m : Fin n, (u x)⁻¹ m b * partialDeriv (fun y ↦ u y a m) j x) +
        (∑ b : Fin n, realFrameConn F j x a b * u x b k) -
        ∑ b : Fin n, u x b k * ∑ i : Fin n, ∑ m : Fin n,
          u x a i * (u x)⁻¹ m b * christoffelSymbol g i j m x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  linarith [hsum, hexp, hterm1, hterm3]

/-- Equation (20) (`\label{EqTetradGeneral}`): general complex Grassmannian tetrad equation
`∂_j u^a_k - i ∑_b (A_j)^a_b u^b_k - ∑_i u^a_i Γ^i_{jk} = 0`. -/
theorem tetrad_grassmannian_general_eq_of_eventuallyEq {n N : ℕ}
    {X : (Fin n → ℝ) → (Fin N → ℝ)} {u : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {F : (Fin n → ℝ) → finiteOrthonormalFrame ℝ n N} {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (ht : tangentMetric (coordTangents X x) = tetradMetric (u x))
    (hg : g =ᶠ[𝓝 x] fun y ↦ tangentMetric (coordTangents X y))
    (hF : ∀ᶠ y in 𝓝 x, ∀ a r, (F y).1 a r = ∑ i : Fin n, (u y)⁻¹ i a * coordTangents X y i r)
    (j a k : Fin n) :
    ((partialDeriv (fun y ↦ u y a k) j x : ℝ) : ℂ) -
      Complex.I * ∑ b : Fin n, grassmannianConn (fun y ↦ complexifyFrame (F y)) j x a b *
        (u x b k : ℂ) -
      ∑ i : Fin n, (u x a i : ℂ) * (christoffelSymbol g i j k x : ℂ) = 0 := by
  have hF_diff : ∀ c : Fin n, ∀ r : Fin N, DifferentiableAt ℝ (fun y ↦ (F y).1 c r) x :=
    differentiableAt_tetradToFrame_of_nhds hX hu_diff hu_det hF
  have hreal := congr_arg (Complex.ofReal : ℝ → ℂ)
    (tetrad_grassmannian_realFrameConn_eq_of_eventuallyEq hX hu_diff hu_det ht hg hF j a k)
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_zero] at hreal
  simp_rw [grassmannianConn_complexifyFrame_apply hF_diff]
  rw [Finset.mul_sum]
  have hII :
      (∑ b : Fin n, Complex.I * (Complex.I * (realFrameConn F j x a b : ℂ) * (u x b k : ℂ))) =
      -∑ b : Fin n, (realFrameConn F j x a b : ℂ) * (u x b k : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    calc
      Complex.I * (Complex.I * (realFrameConn F j x a b : ℂ) * (u x b k : ℂ)) =
          (Complex.I * Complex.I) * ((realFrameConn F j x a b : ℂ) * (u x b k : ℂ)) := by ring
      _ = -((realFrameConn F j x a b : ℂ) * (u x b k : ℂ)) := by simp
  rw [hII, sub_neg_eq_add]
  exact hreal

/-- Global `tetradToGrassmannianFrame` specialization of `tetrad_grassmannian_realFrameConn_eq`. -/
theorem tetrad_grassmannian_realFrameConn_eq {n N : ℕ}
    {X : (Fin n → ℝ) → (Fin N → ℝ)} {u : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (ht : ∀ y, tangentMetric (coordTangents X y) = tetradMetric (u y))
    (hu_det : ∀ y, (u y).det ≠ 0) (j a k : Fin n) :
    let F : (Fin n → ℝ) → finiteOrthonormalFrame ℝ n N :=
      fun y ↦ tetradToGrassmannianFrame (coordTangents X y) (u y) (ht y) (hu_det y)
    partialDeriv (fun y ↦ u y a k) j x +
      ∑ b : Fin n, realFrameConn F j x a b * u x b k -
      ∑ i : Fin n, u x a i * christoffelSymbol (fun y ↦ tetradMetric (u y)) i j k x = 0 :=
  tetrad_grassmannian_realFrameConn_eq_of_eventuallyEq hX hu_diff (hu_det x) (ht x)
    (Filter.Eventually.of_forall fun y ↦ (ht y).symm)
    (Filter.Eventually.of_forall fun y a r ↦
      tetradToGrassmannianFrame_apply (coordTangents X y) (u y) (ht y) (hu_det y) a r) j a k

/-- Global `tetradToGrassmannianFrame` specialization of `tetrad_grassmannian_general_eq`. -/
theorem tetrad_grassmannian_general_eq {n N : ℕ}
    {X : (Fin n → ℝ) → (Fin N → ℝ)} {u : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin n, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (ht : ∀ y, tangentMetric (coordTangents X y) = tetradMetric (u y))
    (hu_det : ∀ y, (u y).det ≠ 0) (j a k : Fin n) :
    let F : (Fin n → ℝ) → finiteOrthonormalFrame ℝ n N :=
      fun y ↦ tetradToGrassmannianFrame (coordTangents X y) (u y) (ht y) (hu_det y)
    ((partialDeriv (fun y ↦ u y a k) j x : ℝ) : ℂ) -
      Complex.I * ∑ b : Fin n, grassmannianConn (fun y ↦ complexifyFrame (F y)) j x a b *
        (u x b k : ℂ) -
      ∑ i : Fin n, (u x a i : ℂ) *
        (christoffelSymbol (fun y ↦ tetradMetric (u y)) i j k x : ℂ) = 0 :=
  tetrad_grassmannian_general_eq_of_eventuallyEq hX hu_diff (hu_det x) (ht x)
    (Filter.Eventually.of_forall fun y ↦ (ht y).symm)
    (Filter.Eventually.of_forall fun y a r ↦
      tetradToGrassmannianFrame_apply (coordTangents X y) (u y) (ht y) (hu_det y) a r) j a k

/-- Adjoint `SU(2) / SO(3)` Lie-algebra expansion of `grassmannianConn` for any differentiable real
`3`-frame `f` (Eq. (21)): `grassmannianConn (complexifyFrame ∘ f) = ∑_c A^c • su2Gen c` with
`A^c_j = -½ ∑_{a,b} ε^{abc} (realFrameConn f)_j^{ab}`. -/
theorem grassmannianConn_complexifyFrame_so3 {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 3 N} {j : Fin d} {x : Fin d → ℝ}
    (hf : ∀ b : Fin 3, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x) :
    grassmannianConn (fun y ↦ complexifyFrame (f y)) j x =
      ∑ c : Fin 3,
        ((-(1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
          leviCivita3 a b c * realFrameConn f j x a b : ℝ) : ℂ) • su2Gen c := by
  have hself12 : ∀ a c : Fin 3, leviCivita3 a a c = 0 := fun a c ↦ by
    linarith [leviCivita3_swap₁₂ a a c]
  have hself23 : ∀ a b : Fin 3, leviCivita3 a b b = 0 := fun a b ↦ by
    rw [leviCivita3_cycle, hself12]
  have hself13 : ∀ a b : Fin 3, leviCivita3 a b a = 0 := fun a b ↦ by
    rw [leviCivita3_cycle, leviCivita3_cycle, hself12]
  have hskew := realFrameConn_transpose hf (μ := j)
  have h00 := realFrameConn_self hf (μ := j) 0
  have h11 := realFrameConn_self hf (μ := j) 1
  have h22 := realFrameConn_self hf (μ := j) 2
  have h10 : realFrameConn f j x 1 0 = -realFrameConn f j x 0 1 := by
    have h := congr_fun (congr_fun hskew 0) 1
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  have h20 : realFrameConn f j x 2 0 = -realFrameConn f j x 0 2 := by
    have h := congr_fun (congr_fun hskew 0) 2
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  have h21 : realFrameConn f j x 2 1 = -realFrameConn f j x 1 2 := by
    have h := congr_fun (congr_fun hskew 1) 2
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  ext p q
  rw [grassmannianConn_complexifyFrame_apply hf p q]
  have hfin3 : ∀ (P : Fin 3 → Prop), (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨hp0, hp1, hp2⟩ k ↦ by fin_cases k <;> assumption⟩
  revert q; rw [hfin3]
  revert p; rw [hfin3]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      su2Gen_apply, leviCivita3_012, leviCivita3_120, leviCivita3_201, leviCivita3_021,
      leviCivita3_210, leviCivita3_102, hself12, hself23, hself13, h00, h11, h22, h10, h20, h21,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] <;>
    ring

/-- Equation (22) (`\label{EqHSGGrassmanianVersionTetradExpression}`): specializing Eq. (20) to
`SU(2)/SO(3)` (`grassmannianConn = ∑_c A^c_j • su2Gen c`) recovers Eq. (7) (`\label{connect1}`):
`∂_j u^a_k + ∑_{b,c} ε^{abc} A^b_j u^c_k = ∑_i u^a_i Γ^i_{jk}`. -/
theorem tetrad_grassmannian_so3_eq {N : ℕ}
    {X : (Fin 3 → ℝ) → (Fin N → ℝ)} {u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {F : (Fin 3 → ℝ) → finiteOrthonormalFrame ℝ 3 N}
    {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (ht : tangentMetric (coordTangents X x) = tetradMetric (u x))
    (hg : g =ᶠ[𝓝 x] fun y ↦ tangentMetric (coordTangents X y))
    (hF : ∀ᶠ y in 𝓝 x, ∀ a r, (F y).1 a r = ∑ i : Fin 3, (u y)⁻¹ i a * coordTangents X y i r)
    (j : Fin 3)
    (hA : grassmannianConn (fun y ↦ complexifyFrame (F y)) j x =
      ∑ c : Fin 3, (A c j x : ℂ) • su2Gen c)
    (a k : Fin 3) :
    partialDeriv (fun y ↦ u y a k) j x +
      ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A b j x * u x c k =
      ∑ i : Fin 3, u x a i * christoffelSymbol g i j k x := by
  have h20 := tetrad_grassmannian_general_eq_of_eventuallyEq hX hu_diff hu_det ht hg hF j a k
  rw [hA] at h20
  have hterm : -Complex.I * (∑ b : Fin 3,
      (∑ c : Fin 3, (A c j x : ℂ) • su2Gen c) a b * (u x b k : ℂ)) =
      ((∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A b j x * u x c k : ℝ) : ℂ) := by
    have hsu2 : ∀ b : Fin 3, -Complex.I *
        ((∑ c : Fin 3, (A c j x : ℂ) • su2Gen c) a b * (u x b k : ℂ)) =
        ∑ c : Fin 3, -(leviCivita3 a b c : ℂ) * (A c j x : ℂ) * (u x b k : ℂ) := fun b ↦ by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, su2Gen_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      calc
        -Complex.I * ((A c j x : ℂ) * (-Complex.I * (leviCivita3 a b c : ℂ)) * (u x b k : ℂ)) =
            (Complex.I * Complex.I) * (leviCivita3 a b c : ℂ) * (A c j x : ℂ) * (u x b k : ℂ) := by
          ring
        _ = -(leviCivita3 a b c : ℂ) * (A c j x : ℂ) * (u x b k : ℂ) := by simp
    rw [Finset.mul_sum]
    simp_rw [hsu2]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [leviCivita3_swap₂₃ a c b]
    simp [Complex.ofReal_mul]
  have hre : ((partialDeriv (fun y ↦ u y a k) j x : ℝ) : ℂ) +
      ((∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * A b j x * u x c k : ℝ) : ℂ) -
      ∑ i : Fin 3, (u x a i : ℂ) * (christoffelSymbol g i j k x : ℂ) = 0 := by
    rw [sub_eq_add_neg (a := ((partialDeriv (fun y ↦ u y a k) j x : ℝ) : ℂ)),
      ← neg_mul, hterm] at h20
    exact h20
  have hre_val := congr_arg Complex.re hre
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre_val
  have hsum_re : (∑ i : Fin 3, (u x a i : ℂ) * (christoffelSymbol g i j k x : ℂ)).re =
      ∑ i : Fin 3, u x a i * christoffelSymbol g i j k x := by
    have hc : (∑ i : Fin 3, (u x a i : ℂ) * (christoffelSymbol g i j k x : ℂ)) =
        ((∑ i : Fin 3, u x a i * christoffelSymbol g i j k x : ℝ) : ℂ) := by
      simp [Complex.ofReal_sum]
    rw [hc, Complex.ofReal_re]
  linarith

/-- Deduces the exact Haagensen–Johnson inversion formula `A a j x = haagensenJohnsonA u a j x`
directly from the Grassmannian `SU(2)/SO(3)` connection expansion Eq. (22). -/
theorem tetrad_grassmannian_so3_eq_haagensenJohnsonA {N : ℕ}
    {X : (Fin 3 → ℝ) → (Fin N → ℝ)} {u : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {F : (Fin 3 → ℝ) → finiteOrthonormalFrame ℝ 3 N}
    {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (ht : tangentMetric (coordTangents X x) = tetradMetric (u x))
    (hF : ∀ᶠ y in 𝓝 x, ∀ a r, (F y).1 a r = ∑ i : Fin 3, (u y)⁻¹ i a * coordTangents X y i r)
    (hA : ∀ j : Fin 3, grassmannianConn (fun y ↦ complexifyFrame (F y)) j x =
      ∑ c : Fin 3, (A c j x : ℂ) • su2Gen c)
    (a j : Fin 3) :
    A a j x = haagensenJohnsonA u a j x := by
  let g : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦ tangentMetric (coordTangents X y)
  have hspin : satisfiesSpinConstraint u A x := by
    rw [satisfiesSpinConstraint_iff_exists_symm_conn hu_det]
    refine ⟨fun s j' k' ↦ christoffelSymbol g s j' k' x, fun s j' k' ↦ ?_, fun a' j' k' ↦ ?_⟩
    · exact christoffelSymbol_symm (fun y p q ↦ by simp [g, mul_comm]) s j' k' x
    · rw [tetrad_grassmannian_so3_eq hX hu_diff hu_det ht
        (Filter.Eventually.of_forall fun _ ↦ rfl) hF j' (hA j') a' k']
      refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  exact eq_haagensenJohnsonA_of_satisfiesSpinConstraint hu_det hspin a j

end

end Papers.arxiv_1308_1092
