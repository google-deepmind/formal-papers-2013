module

public import Papers.arxiv_1311_6900.Acoustic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Acoustic Wave Equation: Semi-Discrete Lagrangian Stationarity and Discrete Adjoint

Formalization of the Lagrangian variation and state/adjoint stationarity equivalences for the
DG-discretized acoustic wave equation (Section 3.2, lines 1364–1399) of
L. C. Wilcox, G. Stadler, T. Bui-Thanh, and O. Ghattas, *Discretely exact derivatives for
hyperbolic PDE-constrained optimization problems discretized by the discontinuous Galerkin method*
(`arXiv:1311.6900`, `dggradient_clean.tex`; public domain dedication
`http://creativecommons.org/licenses/publicdomain/`).

## Main declarations

- `acoustic_lagrangian_var_adj`: exact directional derivative of `acousticLagrangian` with respect
  to the adjoint variables `(h_h, w_h)`.
- `acoustic_state_stationarity_iff`: equivalence between `IsAcousticStateSolution`
  (Eq. (26)) and vanishing adjoint variation.
- `acoustic_lagrangian_var_state`: exact directional derivative of `acousticLagrangian` with
  respect to the state variables `(e_h, v_h)` via temporal integration by parts and
  `acoustic_face_form_eq_adj_sum`.
- `acoustic_adjoint_stationarity_iff`: equivalence between `IsAcousticAdjointSolution`
  (Eq. (30) plus terminal conditions `h_h(·, T) = 0`, `w_h(·, T) = 0`) and
  vanishing state variation.

## Source correspondence

- `dggradient_clean.tex` (Section 3.2, L1364–1399):
  - Lagrangian variation with respect to `(h_h, w_h)` recovering Eq. (26):
    `acoustic_lagrangian_var_adj`, `acoustic_state_stationarity_iff`.
  - Lagrangian variation with respect to `(e_h, v_h)` deriving Eq. (30) and
    `h_h(x, T) = 0, w_h(x, T) = 0`: `acoustic_lagrangian_var_state`,
    `acoustic_adjoint_stationarity_iff`.

## Formalization Notes

- See `Acoustic.lean` and `AcousticGradient.lean` for Section 3.2 formalization notes.
-/

public section

open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_1311_6900.Acoustic

section Stationarity
noncomputable section

private lemma spatialDiv_const_smul {d : ℕ} (a : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (fun y ↦ a • v y) x = a * spatialDiv v x := by
  by_cases ha : a = 0
  · subst ha; simp [spatialDiv_apply]
  · let _ : Invertible a := invertibleOfNonzero ha
    rw [spatialDiv_apply, show (fun y ↦ a • v y) = a • v from rfl, fderiv_const_smul_of_invertible]
    simp [spatialDiv_apply]

private lemma acousticFaceForm_add_adj {d : ℕ} (c ρ eL eR hL hR hTL hTR s : ℝ)
    (vL vR wL wR wTL wTR n : EuclideanSpace ℝ (Fin d)) : acousticFaceForm c ρ eL eR (hL + s * hTL)
      (hR + s * hTR) vL vR (wL + s • wTL) (wR + s • wTR) n =
    acousticFaceForm c ρ eL eR hL hR vL vR wL wR n +
      s * acousticFaceForm c ρ eL eR hTL hTR vL vR wTL wTR n := by
  simp only [acousticFaceForm_apply, meanScalar_apply, diffScalar_apply, jumpVec_apply,
    meanVec_apply, jumpScalar_apply, inner_add_left, inner_add_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right]; ring

private lemma acousticFaceForm_add_state {d : ℕ} (c ρ eL eR eTL eTR hL hR s : ℝ)
    (vL vR vTL vTR wL wR n : EuclideanSpace ℝ (Fin d)) : acousticFaceForm c ρ (eL + s * eTL)
      (eR + s * eTR) hL hR (vL + s • vTL) (vR + s • vTR) wL wR n =
    acousticFaceForm c ρ eL eR hL hR vL vR wL wR n +
      s * acousticFaceForm c ρ eTL eTR hL hR vTL vTR wL wR n := by
  simp only [acousticFaceForm_apply, meanScalar_apply, diffScalar_apply, jumpVec_apply,
    meanVec_apply, jumpScalar_apply, inner_add_left, inner_add_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right]; ring

private lemma acousticFaceForm_smul_adj {d : ℕ} (c ρ eL eR hL hR φ : ℝ)
    (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) : acousticFaceForm c ρ eL eR (φ * hL) (φ * hR) vL vR
      (φ • wL) (φ • wR) n = φ * acousticFaceForm c ρ eL eR hL hR vL vR wL wR n := by
  simp only [acousticFaceForm_apply, meanScalar_apply, diffScalar_apply, jumpVec_apply,
    meanVec_apply, jumpScalar_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_add_right]; ring

private lemma ae_ne_endpoint (T : ℝ) : ∀ᵐ t ∂MeasureTheory.volume, t ≠ T := by
  rw [MeasureTheory.ae_iff]; simp

private lemma hasDerivAt_integral_affine {T : ℝ} (g₀ g₁ : ℝ → ℝ)
    (hg₀ : IntervalIntegrable g₀ MeasureTheory.volume 0 T)
    (hg₁ : IntervalIntegrable g₁ MeasureTheory.volume 0 T) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, (g₀ t + s * g₁ t))
      (∫ t in (0 : ℝ)..T, g₁ t) 0 := by
  have h_eq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, (g₀ t + s * g₁ t)) = fun s : ℝ ↦
      (∫ t in (0 : ℝ)..T, g₀ t) + s * (∫ t in (0 : ℝ)..T, g₁ t) := by
    ext s
    rw [intervalIntegral.integral_add hg₀ (hg₁.const_mul s), intervalIntegral.integral_const_mul]
  rw [h_eq]; simpa using (hasDerivAt_const (0 : ℝ) (∫ t in (0 : ℝ)..T, g₀ t)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (∫ t in (0 : ℝ)..T, g₁ t))

private lemma intervalIntegrable_quad_sum {ι : Type*} [Fintype ι] {d : ℕ} {T : ℝ}
    (quad : ι → SpatialQuad d) (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (hφ : ∀ i k,
      IntervalIntegrable (fun t ↦ φ i ((quad i).nodes k) t) MeasureTheory.volume 0 T) :
    IntervalIntegrable (fun t ↦ ∑ i : ι, (quad i).eval fun x ↦ φ i x t)
      MeasureTheory.volume 0 T := by
  have h_eq : (fun t ↦ ∑ i : ι, (quad i).eval fun x ↦ φ i x t) =
      ∑ i : ι, ∑ k : Fin (quad i).n, fun t ↦ (quad i).weights k * φ i ((quad i).nodes k) t := by
    ext t; simp [SpatialQuad.eval_apply, Finset.sum_apply]
  rw [h_eq]; exact IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun k _ ↦ (hφ i k).const_mul ((quad i).weights k)

private lemma integral_sum_quad {ι : Type*} [Fintype ι] {d : ℕ} {T : ℝ}
    (quad : ι → SpatialQuad d) (φ : ι → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (hφ : ∀ i k,
      IntervalIntegrable (fun t ↦ φ i ((quad i).nodes k) t) MeasureTheory.volume 0 T) :
    (∫ t in (0 : ℝ)..T, ∑ i : ι, (quad i).eval fun x ↦ φ i x t) =
      ∑ i : ι, ∑ k : Fin (quad i).n,
        (quad i).weights k * ∫ t in (0 : ℝ)..T, φ i ((quad i).nodes k) t := by
  have h_e : ∀ i : ι, IntervalIntegrable (fun t ↦ (quad i).eval fun x ↦ φ i x t)
      MeasureTheory.volume 0 T := fun i ↦ by
    have h_eq : (fun t ↦ (quad i).eval fun x ↦ φ i x t) =
        ∑ k : Fin (quad i).n, fun t ↦ (quad i).weights k * φ i ((quad i).nodes k) t := by
      ext t; simp [SpatialQuad.eval_apply, Finset.sum_apply]
    rw [h_eq]; exact IntervalIntegrable.sum Finset.univ fun k _ ↦
      (hφ i k).const_mul ((quad i).weights k)
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ h_e i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [SpatialQuad.eval_apply, intervalIntegral.integral_finsetSum (s := Finset.univ)
    (fun k _ ↦ (hφ i k).const_mul ((quad i).weights k)), intervalIntegral.integral_const_mul]

private lemma acousticMeshFaceSum_eq {E F B : Type*} {d : ℕ} [Fintype F]
    (m : AcousticMesh E F B d) (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    acousticMeshFaceSum m c ρ e_h h_h v_h w_h t =
      ∑ f' : F, (m.quadF f').eval fun x ↦ acousticFaceForm (c (m.left f') x) (ρ (m.left f') x)
        (e_h (m.left f') x t) (e_h (m.right f') x t) (h_h (m.left f') x t)
        (h_h (m.right f') x t) (v_h (m.left f') x t) (v_h (m.right f') x t)
        (w_h (m.left f') x t) (w_h (m.right f') x t) (m.normal f') := rfl

private lemma acousticAdjFaceSum_eq {E F B : Type*} {d : ℕ} [Fintype F]
    (m : AcousticMesh E F B d) (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (eTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (vTilde : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    acousticAdjFaceSum m c ρ h_h w_h eTilde vTilde t =
      ∑ f : F, (m.quadF f).eval fun x ↦
        acousticAdjBoundaryTerm (c (m.left f) x) (ρ (m.left f) x) (eTilde (m.left f) x)
            (h_h (m.left f) x t) (h_h (m.right f) x t) (vTilde (m.left f) x)
            (w_h (m.left f) x t) (w_h (m.right f) x t) (m.normal f) +
          acousticAdjBoundaryTerm (c (m.right f) x) (ρ (m.right f) x) (eTilde (m.right f) x)
            (h_h (m.right f) x t) (h_h (m.left f) x t) (vTilde (m.right f) x)
            (w_h (m.right f) x t) (w_h (m.left f) x t) (-m.normal f) := rfl

private lemma acousticMeshFaceSum_eq_adj {E F B : Type*} {d : ℕ} [Fintype F]
    (m : AcousticMesh E F B d) (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc_cont : IsFaceContinuous m c) (hρ_cont : IsFaceContinuous m ρ)
    (eTilde : E → EuclideanSpace ℝ (Fin d) → ℝ) (h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (vTilde : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    acousticMeshFaceSum m c ρ (fun e x _ ↦ eTilde e x) h_h (fun e x _ ↦ vTilde e x) w_h t =
      acousticAdjFaceSum m c ρ h_h w_h eTilde vTilde t := by
  simp only [acousticMeshFaceSum_eq, acousticAdjFaceSum_eq, SpatialQuad.eval_apply]
  refine Finset.sum_congr rfl fun f' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [acoustic_face_form_eq_adj_sum, hc_cont f' k, hρ_cont f' k]

/-- Exact variation of `acousticLagrangian` with respect to `(h_h, w_h)`: recovers the
time-integrated residual of `acoustic:strong`. -/
theorem acoustic_lagrangian_var_adj {E F B : Type*} {d : ℕ} [Fintype E] [Fintype F] [Fintype B]
    (m : AcousticMesh E F B d) {T : ℝ} (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc_cont : IsFaceContinuous m c) (hρ_cont : IsFaceContinuous m ρ)
    (f v_h w_h wTilde : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (jΩ jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (e_h h_h hTilde : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (h_int0 : IntervalIntegrable (fun t ↦ (∑ e : E, (m.quadE e).eval fun x ↦
        acousticStateVolIntegrand c ρ f e_h h_h v_h w_h e x t) +
      acousticMeshFaceSum m c ρ e_h h_h v_h w_h t) MeasureTheory.volume 0 T)
    (h_int1 : IntervalIntegrable (fun t ↦ acousticStateStrongLHS m c ρ f v_h e_h
        (fun e x ↦ hTilde e x t) (fun e x ↦ wTilde e x t) t - acousticStateStrongRHS m c ρ e_h v_h
        (fun e x ↦ hTilde e x t) (fun e x ↦ wTilde e x t) t) MeasureTheory.volume 0 T) :
    HasDerivAt (fun s : ℝ ↦ acousticLagrangian m T c ρ f jΩ jΓ r e_h
        (fun e x t ↦ h_h e x t + s * hTilde e x t) v_h (fun e x t ↦ w_h e x t + s • wTilde e x t))
      (∫ t in (0 : ℝ)..T, acousticStateStrongLHS m c ρ f v_h e_h (fun e x ↦ hTilde e x t)
          (fun e x ↦ wTilde e x t) t - acousticStateStrongRHS m c ρ e_h v_h
          (fun e x ↦ hTilde e x t) (fun e x ↦ wTilde e x t) t) 0 := by
  let g₀ : ℝ → ℝ := fun t ↦ (∑ e : E, (m.quadE e).eval fun x ↦ acousticStateVolIntegrand c ρ f e_h
    h_h v_h w_h e x t) + acousticMeshFaceSum m c ρ e_h h_h v_h w_h t
  let g₁ : ℝ → ℝ := fun t ↦ acousticStateStrongLHS m c ρ f v_h e_h (fun e x ↦ hTilde e x t)
    (fun e x ↦ wTilde e x t) t - acousticStateStrongRHS m c ρ e_h v_h
    (fun e x ↦ hTilde e x t) (fun e x ↦ wTilde e x t) t
  have h_decomp : ∀ s t : ℝ, (∑ e : E, (m.quadE e).eval fun x ↦ acousticStateVolIntegrand c ρ f e_h
      (fun e' y τ ↦ h_h e' y τ + s * hTilde e' y τ) v_h (fun e' y τ ↦ w_h e' y τ +
      s • wTilde e' y τ) e x t) + acousticMeshFaceSum m c ρ e_h (fun e' y τ ↦ h_h e' y τ +
      s * hTilde e' y τ) v_h (fun e' y τ ↦ w_h e' y τ + s • wTilde e' y τ) t = g₀ t + s * g₁ t :=
    fun s t ↦ by
      have h_vol : ∀ e k, (m.quadE e).weights k * acousticStateVolIntegrand c ρ f e_h (fun e' y τ ↦
          h_h e' y τ + s * hTilde e' y τ) v_h (fun e' y τ ↦ w_h e' y τ + s • wTilde e' y τ) e
          ((m.quadE e).nodes k) t = (m.quadE e).weights k * acousticStateVolIntegrand c ρ f e_h
          h_h v_h w_h e ((m.quadE e).nodes k) t + s * ((m.quadE e).weights k *
          acousticStateVolIntegrand c ρ f e_h (fun e' y _ ↦ hTilde e' y t) v_h
          (fun e' y _ ↦ wTilde e' y t) e ((m.quadE e).nodes k) t) := fun e k ↦ by
        simp only [acousticStateVolIntegrand_apply, inner_add_right, real_inner_smul_right]; ring
      have h_face : ∀ f' k, let x := (m.quadF f').nodes k
          (m.quadF f').weights k * acousticFaceForm (c (m.left f') x) (ρ (m.left f') x)
            (e_h (m.left f') x t) (e_h (m.right f') x t) (h_h (m.left f') x t +
            s * hTilde (m.left f') x t) (h_h (m.right f') x t + s * hTilde (m.right f') x t)
            (v_h (m.left f') x t) (v_h (m.right f') x t) (w_h (m.left f') x t +
            s • wTilde (m.left f') x t) (w_h (m.right f') x t + s • wTilde (m.right f') x t)
            (m.normal f') = (m.quadF f').weights k * acousticFaceForm (c (m.left f') x)
            (ρ (m.left f') x) (e_h (m.left f') x t) (e_h (m.right f') x t) (h_h (m.left f') x t)
            (h_h (m.right f') x t) (v_h (m.left f') x t) (v_h (m.right f') x t)
            (w_h (m.left f') x t) (w_h (m.right f') x t) (m.normal f') + s * ((m.quadF f').weights
            k * (acousticStrongBoundaryTerm (c (m.left f') x) (ρ (m.left f') x) (e_h (m.left f')
            x t) (e_h (m.right f') x t) (hTilde (m.left f') x t) (v_h (m.left f') x t)
            (v_h (m.right f') x t) (wTilde (m.left f') x t) (m.normal f') +
            acousticStrongBoundaryTerm (c (m.right f') x) (ρ (m.right f') x) (e_h (m.right f') x t)
            (e_h (m.left f') x t) (hTilde (m.right f') x t) (v_h (m.right f') x t)
            (v_h (m.left f') x t) (wTilde (m.right f') x t) (-m.normal f'))) := fun f' k ↦ by
        dsimp only
        rw [acousticFaceForm_add_adj, ← hc_cont f' k, ← hρ_cont f' k,
          acoustic_interior_face_pairing]
        ring
      simp only [g₀, g₁, acousticStateStrongLHS_apply, acousticStateStrongRHS_apply, sub_neg_eq_add,
        acousticMeshFaceSum_eq, SpatialQuad.eval_apply]
      simp_rw [h_vol, h_face, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have h_int_eq : (fun s : ℝ ↦ acousticLagrangian m T c ρ f jΩ jΓ r e_h
      (fun e x t ↦ h_h e x t + s * hTilde e x t) v_h (fun e x t ↦ w_h e x t + s • wTilde e x t)) =
      fun s : ℝ ↦ acousticCost m T c jΩ jΓ r v_h + ∫ t in (0 : ℝ)..T, (g₀ t + s * g₁ t) := by
    ext s; simp only [acousticLagrangian_apply]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ h_decomp s t
  rw [h_int_eq]; simpa only [g₁, zero_add] using (hasDerivAt_const (0 : ℝ)
    (acousticCost m T c jΩ jΓ r v_h)).fun_add (hasDerivAt_integral_affine g₀ g₁ h_int0 h_int1)

/-- Equivalence between `IsAcousticStateSolution` (`acoustic:strong`) and vanishing of the
adjoint-variation integral for all time-modulated test functions `t ↦ φ(t) • (h_test, w_test)`. -/
theorem acoustic_state_stationarity_iff {E F B : Type*} {d : ℕ} [Fintype E] [Fintype F]
    (m : AcousticMesh E F B d) {T : ℝ} (hT : 0 < T)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin d) → ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc_cont : IsFaceContinuous m c) (hρ_cont : IsFaceContinuous m ρ)
    (f v_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (e_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (h_space : ∀ t ∈ Set.Ioo (0 : ℝ) T, (fun e x ↦ e_h e x t) ∈ Ph ∧ (fun e x ↦ v_h e x t) ∈ Qh)
    (h_res_cont : ∀ h_test ∈ Ph, ∀ w_test ∈ Qh, ContinuousOn (fun t ↦
      acousticStateStrongLHS m c ρ f v_h e_h h_test w_test t -
        acousticStateStrongRHS m c ρ e_h v_h h_test w_test t) (Set.Icc 0 T)) :
    IsAcousticStateSolution m T Ph Qh c ρ f v_h e_h ↔
      ∀ h_test ∈ Ph, ∀ w_test ∈ Qh, ∀ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc 0 T) →
        (∫ t in (0 : ℝ)..T, acousticStateStrongLHS m c ρ f v_h e_h
            (fun e x ↦ φ t * h_test e x) (fun e x ↦ φ t • w_test e x) t -
          acousticStateStrongRHS m c ρ e_h v_h (fun e x ↦ φ t * h_test e x)
            (fun e x ↦ φ t • w_test e x) t) = 0 := by
  have h_scale : ∀ h_test w_test (φ : ℝ → ℝ) t, acousticStateStrongLHS m c ρ f v_h e_h
        (fun e x ↦ φ t * h_test e x) (fun e x ↦ φ t • w_test e x) t - acousticStateStrongRHS m c ρ
        e_h v_h (fun e x ↦ φ t * h_test e x) (fun e x ↦ φ t • w_test e x) t = φ t *
      (acousticStateStrongLHS m c ρ f v_h e_h h_test w_test t -
        acousticStateStrongRHS m c ρ e_h v_h h_test w_test t) := fun h_test w_test φ t ↦ by
    have hL : acousticStateStrongLHS m c ρ f v_h e_h (fun e x ↦ φ t * h_test e x)
        (fun e x ↦ φ t • w_test e x) t = φ t * acousticStateStrongLHS m c ρ f v_h e_h h_test
        w_test t := by
      simp only [acousticStateStrongLHS_apply, acousticStateVolIntegrand_apply,
        SpatialQuad.eval_apply, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hR : acousticStateStrongRHS m c ρ e_h v_h (fun e x ↦ φ t * h_test e x)
        (fun e x ↦ φ t • w_test e x) t = φ t * acousticStateStrongRHS m c ρ e_h v_h h_test
        w_test t := by
      simp only [acousticStateStrongRHS_apply, SpatialQuad.eval_apply, mul_neg, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun f' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      set x := (m.quadF f').nodes k
      have hp1 := acoustic_interior_face_pairing (c (m.left f') x) (ρ (m.left f') x)
        (e_h (m.left f') x t) (e_h (m.right f') x t) (h_test (m.left f') x)
        (h_test (m.right f') x) (v_h (m.left f') x t) (v_h (m.right f') x t)
        (w_test (m.left f') x) (w_test (m.right f') x) (m.normal f')
      have hp2 := acoustic_interior_face_pairing (c (m.left f') x) (ρ (m.left f') x)
        (e_h (m.left f') x t) (e_h (m.right f') x t) (φ t * h_test (m.left f') x)
        (φ t * h_test (m.right f') x) (v_h (m.left f') x t) (v_h (m.right f') x t)
        (φ t • w_test (m.left f') x) (φ t • w_test (m.right f') x) (m.normal f')
      rw [← hc_cont f' k, ← hρ_cont f' k, hp2, acousticFaceForm_smul_adj, ← hp1]; ring
    rw [hL, hR]; ring
  constructor
  · rintro ⟨_, hsol⟩ h_test hh w_test hw φ _
    simp_rw [h_scale]; refine (intervalIntegral.integral_congr_ae ?_).trans
      intervalIntegral.integral_zero
    filter_upwards [ae_ne_endpoint T] with t htT htmem
    rw [Set.uIoc_of_le hT.le] at htmem
    rw [hsol t ⟨htmem.1, lt_of_le_of_ne htmem.2 htT⟩ h_test hh w_test hw, sub_self, mul_zero]
  · intro hvar; refine ⟨h_space, fun t ht h_test hh w_test hw ↦ ?_⟩
    let R : ℝ → ℝ := fun τ ↦ acousticStateStrongLHS m c ρ f v_h e_h h_test w_test τ -
      acousticStateStrongRHS m c ρ e_h v_h h_test w_test τ
    have h0 := hvar h_test hh w_test hw R (h_res_cont h_test hh w_test hw)
    simp_rw [h_scale] at h0; by_contra hne
    have hpos : 0 < ∫ τ in (0 : ℝ)..T, R τ * R τ :=
      intervalIntegral.integral_pos hT ((h_res_cont h_test hh w_test hw).mul
        (h_res_cont h_test hh w_test hw)) (fun τ _ ↦ mul_self_nonneg _)
        ⟨t, ⟨ht.1.le, ht.2.le⟩, mul_self_pos.mpr (sub_ne_zero.mpr hne)⟩
    linarith

private lemma continuousOn_add_smul {d : ℕ} {v vT : ℝ → EuclideanSpace ℝ (Fin d)}
    {s : ℝ} {U : Set ℝ} (hv : ContinuousOn v U) (hvT : ContinuousOn vT U) :
    ContinuousOn (fun t ↦ v t + s • vT t) U := fun t ht ↦
  (hv t ht).add ((hvT t ht).const_smul s)

private lemma continuousOn_smul_inner {d : ℕ} (a : ℝ) {u w : ℝ → EuclideanSpace ℝ (Fin d)}
    {U : Set ℝ} (hu : ContinuousOn u U) (hw : ContinuousOn w U) :
    ContinuousOn (fun t ↦ ⟪a • u t, w t⟫_ℝ) U := fun t ht ↦
  ((hu t ht).const_smul a).inner (hw t ht)

private lemma intervalIntegrable_grad_sum {ι E : Type*} [Fintype ι] {d : ℕ} {T : ℝ}
    (elem : ι → E) (quad : ι → SpatialQuad d)
    (j : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (hj : ∀ x, ContDiff ℝ 1 (j x))
    (v_h vTilde : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hv_cont : ∀ e x, ContinuousOn (v_h e x) (Set.uIcc 0 T))
    (hvT_cont : ∀ e x, ContinuousOn (vTilde e x) (Set.uIcc 0 T)) :
    IntervalIntegrable (fun t ↦ ∑ i : ι, (quad i).eval fun x ↦
      ⟪gradient (j x) (v_h (elem i) x t), vTilde (elem i) x t⟫_ℝ) MeasureTheory.volume 0 T :=
  intervalIntegrable_quad_sum quad _ fun i k ↦
    ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((hj ((quad i).nodes k)).continuous_fderiv one_ne_zero)).comp_continuousOn
        (hv_cont (elem i) ((quad i).nodes k))).inner
        (hvT_cont (elem i) ((quad i).nodes k))).intervalIntegrable

private lemma hasDerivAt_single_cost {d : ℕ} {T : ℝ}
    (j : EuclideanSpace ℝ (Fin d) → ℝ) (hj : ContDiff ℝ 1 j)
    (v vT : ℝ → EuclideanSpace ℝ (Fin d))
    (hv : ContinuousOn v (Set.uIcc 0 T)) (hvT : ContinuousOn vT (Set.uIcc 0 T)) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, j (v t + s • vT t))
      (∫ t in (0 : ℝ)..T, ⟪gradient j (v t), vT t⟫_ℝ) 0 := by
  let F : ℝ → ℝ → ℝ := fun s t ↦ j (v t + s • vT t)
  let F' : ℝ → ℝ → ℝ := fun s t ↦ ⟪gradient j (v t + s • vT t), vT t⟫_ℝ
  have h_grad_c : Continuous (gradient j) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (hj.continuous_fderiv one_ne_zero)
  have h_diff : ∀ (t s : ℝ), HasDerivAt (fun σ ↦ F σ t) (F' s t) s := fun t s ↦ by
    have hj_d := (hj.differentiable one_ne_zero (v t + s • vT t)).hasGradientAt
    have h_l : HasDerivAt (fun σ : ℝ ↦ v t + σ • vT t) (vT t) s := by
      have h0 := (hasDerivAt_const s (v t)).fun_add
        ((hasDerivAt_id' s).fun_smul (hasDerivAt_const s (vT t)))
      simpa only [zero_add, one_smul, smul_zero, add_zero] using h0
    have hc := hj_d.hasFDerivAt.comp_hasDerivAt s h_l
    simpa only [F, F', Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
  have h_fst : ContinuousOn (fun q : ℝ × ℝ ↦ q.1) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc 0 T) :=
    continuousOn_fst
  have h_v : ContinuousOn (fun p : ℝ × ℝ ↦ v p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc 0 T) :=
    hv.comp continuousOn_snd Set.mapsTo_snd_prod
  have h_vT : ContinuousOn (fun p : ℝ × ℝ ↦ vT p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc 0 T) :=
    hvT.comp continuousOn_snd Set.mapsTo_snd_prod
  have h_arg : ContinuousOn (fun p : ℝ × ℝ ↦ v p.2 + p.1 • vT p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc 0 T) := h_v.fun_add (h_fst.fun_smul h_vT)
  have hG_c : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc 0 T) := (h_grad_c.comp_continuousOn h_arg).inner h_vT
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hG_c
  have hF_s : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ContinuousOn (F s) (Set.uIcc 0 T) := fun s _ ↦
    hj.continuous.comp_continuousOn (continuousOn_add_smul hv hvT)
  have hG_0 : ContinuousOn (F' 0) (Set.uIcc 0 T) := by
    have h0 : F' 0 = fun t ↦ ⟪gradient j (v t), vT t⟫_ℝ := by ext t; simp [F']
    rw [h0]; exact (h_grad_c.comp_continuousOn hv).inner hvT
  have h_nhs : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have h_meas : ∀ᶠ s in 𝓝 (0 : ℝ), MeasureTheory.AEStronglyMeasurable (F s)
      (MeasureTheory.volume.restrict (Set.uIoc 0 T)) := Filter.Eventually.mono h_nhs fun s hs ↦
    ((hF_s s hs).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have h_int : IntervalIntegrable (F 0) MeasureTheory.volume 0 T :=
    (hF_s 0 ⟨by norm_num, by norm_num⟩).intervalIntegrable
  have h_meas' : MeasureTheory.AEStronglyMeasurable (F' 0)
      (MeasureTheory.volume.restrict (Set.uIoc 0 T)) :=
    ((hG_0.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
  have h_bnd : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 T →
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖F' s t‖ ≤ C :=
    Filter.Eventually.of_forall fun t ht s hs ↦ hC (s, t) ⟨hs, Set.uIoc_subset_uIcc ht⟩
  have h_df : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 T →
      ∀ s ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun σ ↦ F σ t) (F' s t) s :=
    Filter.Eventually.of_forall fun t _ s _ ↦ h_diff t s
  have h_res := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    h_nhs h_meas h_int h_meas' h_bnd continuousOn_const.intervalIntegrable h_df).2
  have hF'_0 : F' 0 = fun t ↦ ⟪gradient j (v t), vT t⟫_ℝ := by ext t; simp [F']
  rw [hF'_0] at h_res; exact h_res

private lemma hasDerivAt_quad_cost {ι E : Type*} [Fintype ι] {d : ℕ} {T : ℝ}
    (elem : ι → E) (quad : ι → SpatialQuad d)
    (j : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (hj : ∀ x, ContDiff ℝ 1 (j x))
    (v_h vTilde : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hv_cont : ∀ e x, ContinuousOn (v_h e x) (Set.uIcc 0 T))
    (hvT_cont : ∀ e x, ContinuousOn (vTilde e x) (Set.uIcc 0 T)) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, ∑ i : ι, (quad i).eval fun x ↦
        j x (v_h (elem i) x t + s • vTilde (elem i) x t))
      (∫ t in (0 : ℝ)..T, ∑ i : ι, (quad i).eval fun x ↦
        ⟪gradient (j x) (v_h (elem i) x t), vTilde (elem i) x t⟫_ℝ) 0 := by
  have h_eq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, ∑ i : ι, (quad i).eval fun x ↦
      j x (v_h (elem i) x t + s • vTilde (elem i) x t)) =
      fun s : ℝ ↦ ∑ i : ι, ∑ k : Fin (quad i).n, (quad i).weights k *
        ∫ t in (0 : ℝ)..T, j ((quad i).nodes k)
          (v_h (elem i) ((quad i).nodes k) t + s • vTilde (elem i) ((quad i).nodes k) t) := by
    ext s; exact integral_sum_quad quad _ fun i k ↦
      ((hj _).continuous.comp_continuousOn (continuousOn_add_smul (hv_cont (elem i) _)
        (hvT_cont (elem i) _))).intervalIntegrable
  rw [h_eq, integral_sum_quad quad _ fun i k ↦
    ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      ((hj _).continuous_fderiv one_ne_zero)).comp_continuousOn
        (hv_cont (elem i) _)).inner (hvT_cont (elem i) _)).intervalIntegrable]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_single_cost (j _) (hj _) (v_h (elem i) _) (vTilde (elem i) _)
      (hv_cont (elem i) _) (hvT_cont (elem i) _)).const_mul _

private lemma quadE_scalar_ibp {E F B : Type*} {d : ℕ} [Fintype E] (m : AcousticMesh E F B d)
    {T : ℝ} (hT : 0 ≤ T) (lam : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (u g : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hu_d : ∀ e x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (u e x) (deriv (u e x) t) t)
    (hg_d : ∀ e x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (g e x) (deriv (g e x) t) t)
    (hu'_c : ∀ e x, ContinuousOn (fun t ↦ deriv (u e x) t) (Set.Icc 0 T))
    (hg'_c : ∀ e x, ContinuousOn (fun t ↦ deriv (g e x) t) (Set.Icc 0 T))
    (hu0 : ∀ e x, u e x 0 = 0) :
    (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦ deriv (u e x) t * (lam e x * g e x t)) =
      (∑ e : E, (m.quadE e).eval fun x ↦ u e x T * (lam e x * g e x T)) + ∫ t in (0 : ℝ)..T,
        ∑ e : E, (m.quadE e).eval fun x ↦ -u e x t * (lam e x * deriv (fun τ ↦ g e x τ) t) := by
  have hu_c : ∀ e x, ContinuousOn (u e x) (Set.Icc 0 T) := fun e x t ht ↦
    (hu_d e x t (Set.uIcc_of_le hT ▸ ht)).continuousAt.continuousWithinAt
  have hg_c : ∀ e x, ContinuousOn (g e x) (Set.Icc 0 T) := fun e x t ht ↦
    (hg_d e x t (Set.uIcc_of_le hT ▸ ht)).continuousAt.continuousWithinAt
  have hi : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc 0 T) →
      IntervalIntegrable φ MeasureTheory.volume 0 T := fun h ↦
    (Set.uIcc_of_le hT ▸ h).intervalIntegrable
  rw [integral_sum_quad m.quadE _ fun e _ ↦
      hi ((hu'_c e _).mul (continuousOn_const.mul (hg_c e _))),
    integral_sum_quad m.quadE _ fun e _ ↦
      hi ((hu_c e _).neg.mul (continuousOn_const.mul (hg'_c e _)))]
  simp only [SpatialQuad.eval_apply]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  set x := (m.quadE e).nodes k
  have hsub : Set.Ioo 0 T ⊆ Set.uIcc 0 T :=
    Set.Ioo_subset_Icc_self.trans (Set.uIcc_of_le hT).symm.subset
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (Set.uIcc_of_le hT ▸ hu_c e x) (Set.uIcc_of_le hT ▸ (continuousOn_const.mul (hg_c e x)))
    (fun t ht ↦ hu_d e x t (hsub (by simpa [min_eq_left hT, max_eq_right hT] using ht)))
    (fun t ht ↦ (hg_d e x t
      (hsub (by simpa [min_eq_left hT, max_eq_right hT] using ht))).const_mul (lam e x))
    (hi (hu'_c e x)) (hi (continuousOn_const.mul (hg'_c e x)))
  have h0 : u e x 0 * (lam e x * g e x 0) = 0 := by simp [hu0 e x]
  have hneg : (∫ t in (0 : ℝ)..T, -u e x t * (lam e x * deriv (g e x) t)) =
      -∫ t in (0 : ℝ)..T, u e x t * (lam e x * deriv (g e x) t) := by
    simp_rw [neg_mul, intervalIntegral.integral_neg]
  rw [show (∫ t in (0 : ℝ)..T, deriv (u e x) t * (lam e x * g e x t)) = u e x T * (lam e x *
    g e x T) + ∫ t in (0 : ℝ)..T, -u e x t * (lam e x * deriv (g e x) t) by linarith]; ring

private lemma quadE_inner_ibp {E F B : Type*} {d : ℕ} [Fintype E] (m : AcousticMesh E F B d)
    {T : ℝ} (hT : 0 ≤ T) (ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (u w : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hu_d : ∀ e x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (u e x) (deriv (u e x) t) t)
    (hw_d : ∀ e x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (w e x) (deriv (w e x) t) t)
    (hu'_c : ∀ e x, ContinuousOn (fun t ↦ deriv (u e x) t) (Set.Icc 0 T))
    (hw'_c : ∀ e x, ContinuousOn (fun t ↦ deriv (w e x) t) (Set.Icc 0 T))
    (hu_c : ∀ e x, ContinuousOn (u e x) (Set.uIcc 0 T)) (hu0 : ∀ e x, u e x 0 = 0) :
    (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦ ⟪ρ e x • deriv (u e x) t, w e x t⟫_ℝ) =
      (∑ e : E, (m.quadE e).eval fun x ↦ ⟪ρ e x • u e x T, w e x T⟫_ℝ) + ∫ t in (0 : ℝ)..T,
        ∑ e : E, (m.quadE e).eval fun x ↦ -⟪ρ e x • u e x t, deriv (fun τ ↦ w e x τ) t⟫_ℝ := by
  have hw_c : ∀ e x, ContinuousOn (w e x) (Set.Icc 0 T) := fun e x t ht ↦
    (hw_d e x t (Set.uIcc_of_le hT ▸ ht)).continuousAt.continuousWithinAt
  have hi : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc 0 T) →
      IntervalIntegrable φ MeasureTheory.volume 0 T := fun h ↦
    (Set.uIcc_of_le hT ▸ h).intervalIntegrable
  rw [integral_sum_quad m.quadE _ fun e k ↦
      hi (continuousOn_smul_inner _ (hu'_c e ((m.quadE e).nodes k)) (hw_c e ((m.quadE e).nodes k))),
    integral_sum_quad m.quadE _ fun e k ↦ hi (continuousOn_smul_inner _
      (Set.uIcc_of_le hT ▸ hu_c e ((m.quadE e).nodes k)) (hw'_c e ((m.quadE e).nodes k))).neg]
  simp only [SpatialQuad.eval_apply]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  set x := (m.quadE e).nodes k
  have i1 := hi ((hu'_c e x).inner (hw_c e x))
  have i2 := hi ((Set.uIcc_of_le hT ▸ hu_c e x).inner (hw'_c e x))
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
    simpa [add_comm] using (hu_d e x t ht).inner ℝ (hw_d e x t ht)) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2] at h_ftc
  have h0 : ⟪u e x 0, w e x 0⟫_ℝ = 0 := by simp [hu0 e x]
  have h_raw : (∫ t in (0 : ℝ)..T, ⟪deriv (u e x) t, w e x t⟫_ℝ) =
      ⟪u e x T, w e x T⟫_ℝ - ∫ t in (0 : ℝ)..T, ⟪u e x t, deriv (w e x) t⟫_ℝ := by linarith
  simp_rw [real_inner_smul_left, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [h_raw]; ring

/-- Exact variation of `acousticLagrangian` with respect to `(e_h, v_h)` in direction
`(eTilde, vTilde)` with `ẽ(0) = 0, ṽ(0) = 0`: time IBP and `acoustic_face_form_eq_adj_sum`
yield the final-time pairing at `T` plus the time-integrated residual of `acoustic:adjweak`. -/
theorem acoustic_lagrangian_var_state {E F B : Type*} {d : ℕ} [Fintype E] [Fintype F] [Fintype B]
    (m : AcousticMesh E F B d) {T : ℝ} (hT : 0 ≤ T) (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc_cont : IsFaceContinuous m c) (hρ_cont : IsFaceContinuous m ρ)
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (jΩ jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hjΩ : ∀ x, ContDiff ℝ 1 (jΩ x)) (hjΓ : ∀ x, ContDiff ℝ 1 (jΓ x))
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (e_h h_h eTilde : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h vTilde : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (heT_diff : ∀ e x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (eTilde e x) (deriv (eTilde e x) t) t)
    (hvT_diff : ∀ e x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (vTilde e x) (deriv (vTilde e x) t) t)
    (hh_diff : ∀ e x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (h_h e x) (deriv (h_h e x) t) t)
    (hw_diff : ∀ e x, ∀ t ∈ Set.uIcc 0 T, HasDerivAt (w_h e x) (deriv (w_h e x) t) t)
    (heT_cont : ∀ e x, ContinuousOn (fun t ↦ deriv (eTilde e x) t) (Set.Icc 0 T))
    (hvT_cont : ∀ e x, ContinuousOn (fun t ↦ deriv (vTilde e x) t) (Set.Icc 0 T))
    (hh_cont : ∀ e x, ContinuousOn (fun t ↦ deriv (h_h e x) t) (Set.Icc 0 T))
    (hw_cont : ∀ e x, ContinuousOn (fun t ↦ deriv (w_h e x) t) (Set.Icc 0 T))
    (hv_cont : ∀ e x, ContinuousOn (v_h e x) (Set.uIcc 0 T))
    (hvT0_cont : ∀ e x, ContinuousOn (vTilde e x) (Set.uIcc 0 T))
    (heT0 : ∀ e x, eTilde e x 0 = 0) (hvT0 : ∀ e x, vTilde e x 0 = 0)
    (h_grad_cont : ∀ e k, ContinuousOn (fun t ↦
      gradient (fun y ↦ (c e y ^ 2 * ρ e y) * eTilde e y t) ((m.quadE e).nodes k)) (Set.Icc 0 T))
    (h_div_cont : ∀ e k, ContinuousOn (fun t ↦
      spatialDiv (fun y ↦ vTilde e y t) ((m.quadE e).nodes k)) (Set.Icc 0 T))
    (h_face_cont : ∀ f' k, ContinuousOn (fun t ↦ acousticFaceForm (c (m.left f')
      ((m.quadF f').nodes k)) (ρ (m.left f') ((m.quadF f').nodes k)) (eTilde (m.left f')
      ((m.quadF f').nodes k) t) (eTilde (m.right f') ((m.quadF f').nodes k) t) (h_h (m.left f')
      ((m.quadF f').nodes k) t) (h_h (m.right f') ((m.quadF f').nodes k) t) (vTilde (m.left f')
      ((m.quadF f').nodes k) t) (vTilde (m.right f') ((m.quadF f').nodes k) t) (w_h (m.left f')
      ((m.quadF f').nodes k) t) (w_h (m.right f') ((m.quadF f').nodes k) t) (m.normal f'))
      (Set.Icc 0 T))
    (h_int0 : IntervalIntegrable (fun t ↦ (∑ e : E, (m.quadE e).eval fun x ↦
        acousticStateVolIntegrand c ρ f e_h h_h v_h w_h e x t) +
      acousticMeshFaceSum m c ρ e_h h_h v_h w_h t) MeasureTheory.volume 0 T)
    (h_grad_e : ∀ e k s t, gradient (fun y ↦ (c e y ^ 2 * ρ e y) * (e_h e y t + s * eTilde e y t))
        ((m.quadE e).nodes k) = gradient (fun y ↦ (c e y ^ 2 * ρ e y) * e_h e y t)
        ((m.quadE e).nodes k) + s • gradient (fun y ↦ (c e y ^ 2 * ρ e y) * eTilde e y t)
        ((m.quadE e).nodes k))
    (h_div_v : ∀ e k s t, spatialDiv (fun y ↦ v_h e y t + s • vTilde e y t) ((m.quadE e).nodes k) =
      spatialDiv (fun y ↦ v_h e y t) ((m.quadE e).nodes k) +
        s * spatialDiv (fun y ↦ vTilde e y t) ((m.quadE e).nodes k))
    (h_deriv_e : ∀ e k s t, deriv (fun τ ↦ e_h e ((m.quadE e).nodes k) τ + s * eTilde e
        ((m.quadE e).nodes k) τ) t = deriv (fun τ ↦ e_h e ((m.quadE e).nodes k) τ) t +
        s * deriv (eTilde e ((m.quadE e).nodes k)) t)
    (h_deriv_v : ∀ e k (s : ℝ) t, deriv (fun τ ↦ v_h e ((m.quadE e).nodes k) τ + s • vTilde e
        ((m.quadE e).nodes k) τ) t = deriv (fun τ ↦ v_h e ((m.quadE e).nodes k) τ) t +
        s • deriv (vTilde e ((m.quadE e).nodes k)) t) :
    HasDerivAt (fun s : ℝ ↦ acousticLagrangian m T c ρ f jΩ jΓ r (fun e x t ↦ e_h e x t +
        s * eTilde e x t) h_h (fun e x t ↦ v_h e x t + s • vTilde e x t) w_h)
      ((∑ e : E, (m.quadE e).eval fun x ↦ eTilde e x T * ((c e x ^ 2 * ρ e x) * h_h e x T) +
          ⟪ρ e x • vTilde e x T, w_h e x T⟫_ℝ) + ∫ t in (0 : ℝ)..T, acousticAdjWeakLHS m c ρ jΩ v_h
          w_h h_h (fun e x ↦ eTilde e x t) (fun e x ↦ vTilde e x t) t - acousticAdjWeakRHS m c ρ jΓ
          v_h w_h h_h (fun e x ↦ eTilde e x t) (fun e x ↦ vTilde e x t) t) 0 := by
  let g₀ : ℝ → ℝ := fun t ↦ (∑ e : E, (m.quadE e).eval fun x ↦ acousticStateVolIntegrand c ρ f e_h
    h_h v_h w_h e x t) + acousticMeshFaceSum m c ρ e_h h_h v_h w_h t
  let volE : ℝ → ℝ := fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
    deriv (eTilde e x) t * ((c e x ^ 2 * ρ e x) * h_h e x t)
  let volV : ℝ → ℝ := fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
    ⟪ρ e x • deriv (vTilde e x) t, w_h e x t⟫_ℝ
  let volH : ℝ → ℝ := fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
    -eTilde e x t * ((c e x ^ 2 * ρ e x) * deriv (fun τ ↦ h_h e x τ) t)
  let volW : ℝ → ℝ := fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
    -⟪ρ e x • vTilde e x t, deriv (fun τ ↦ w_h e x τ) t⟫_ℝ
  let rest : ℝ → ℝ := fun t ↦ (∑ e : E, (m.quadE e).eval fun x ↦ -spatialDiv (fun y ↦ vTilde e y t)
    x * ((c e x ^ 2 * ρ e x) * h_h e x t) - ⟪gradient (fun y ↦ (c e y ^ 2 * ρ e y) * eTilde e y t)
    x, w_h e x t⟫_ℝ) + acousticMeshFaceSum m c ρ eTilde h_h vTilde w_h t
  let g₁_raw : ℝ → ℝ := fun t ↦ (volE t + volV t) + rest t
  have h_eT_c : ∀ e x, ContinuousOn (eTilde e x) (Set.Icc 0 T) := fun e x t ht ↦
    (heT_diff e x t (Set.uIcc_of_le hT ▸ ht)).continuousAt.continuousWithinAt
  have h_h_c : ∀ e x, ContinuousOn (h_h e x) (Set.Icc 0 T) := fun e x t ht ↦
    (hh_diff e x t (Set.uIcc_of_le hT ▸ ht)).continuousAt.continuousWithinAt
  have h_w_c : ∀ e x, ContinuousOn (w_h e x) (Set.Icc 0 T) := fun e x t ht ↦
    (hw_diff e x t (Set.uIcc_of_le hT ▸ ht)).continuousAt.continuousWithinAt
  have h_i : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc 0 T) →
      IntervalIntegrable φ MeasureTheory.volume 0 T := fun h ↦
    (Set.uIcc_of_le hT ▸ h).intervalIntegrable
  have hiE : IntervalIntegrable volE MeasureTheory.volume 0 T :=
    intervalIntegrable_quad_sum m.quadE _ fun e _ ↦
      h_i ((heT_cont e _).fun_mul (continuousOn_const.fun_mul (h_h_c e _)))
  have hiV : IntervalIntegrable volV MeasureTheory.volume 0 T :=
    intervalIntegrable_quad_sum m.quadE _ fun e _ ↦
      h_i (continuousOn_smul_inner _ (hvT_cont e _) (h_w_c e _))
  have hiH : IntervalIntegrable volH MeasureTheory.volume 0 T :=
    intervalIntegrable_quad_sum m.quadE _ fun e _ ↦
      h_i ((h_eT_c e _).neg.fun_mul (continuousOn_const.fun_mul (hh_cont e _)))
  have hiW : IntervalIntegrable volW MeasureTheory.volume 0 T :=
    intervalIntegrable_quad_sum m.quadE _ fun e _ ↦
      h_i (continuousOn_smul_inner _ (Set.uIcc_of_le hT ▸ hvT0_cont e _) (hw_cont e _)).neg
  have hiR : IntervalIntegrable rest MeasureTheory.volume 0 T :=
    (intervalIntegrable_quad_sum m.quadE _ fun e k ↦ h_i (((h_div_cont e k).neg.mul
      (continuousOn_const.mul (h_h_c e _))).sub ((h_grad_cont e k).inner (h_w_c e _)))).add
      (intervalIntegrable_quad_sum m.quadF _ fun f' k ↦ h_i (h_face_cont f' k))
  have h_decomp : ∀ s t : ℝ, (∑ e : E, (m.quadE e).eval fun x ↦ acousticStateVolIntegrand c ρ f
      (fun e' y τ ↦ e_h e' y τ + s * eTilde e' y τ) h_h (fun e' y τ ↦ v_h e' y τ +
      s • vTilde e' y τ) w_h e x t) + acousticMeshFaceSum m c ρ (fun e' y τ ↦ e_h e' y τ +
      s * eTilde e' y τ) h_h (fun e' y τ ↦ v_h e' y τ + s • vTilde e' y τ) w_h t =
      g₀ t + s * g₁_raw t := fun s t ↦ by
    have h_vol : ∀ e k, (m.quadE e).weights k * acousticStateVolIntegrand c ρ f (fun e' y τ ↦
        e_h e' y τ + s * eTilde e' y τ) h_h (fun e' y τ ↦ v_h e' y τ + s • vTilde e' y τ) w_h e
        ((m.quadE e).nodes k) t = (m.quadE e).weights k * acousticStateVolIntegrand c ρ f e_h h_h
        v_h w_h e ((m.quadE e).nodes k) t + s * ((m.quadE e).weights k * ((deriv (eTilde e
        ((m.quadE e).nodes k)) t - spatialDiv (fun y ↦ vTilde e y t) ((m.quadE e).nodes k)) *
        ((c e ((m.quadE e).nodes k) ^ 2 * ρ e ((m.quadE e).nodes k)) * h_h e ((m.quadE e).nodes k)
        t) + ⟪ρ e ((m.quadE e).nodes k) • deriv (vTilde e ((m.quadE e).nodes k)) t - gradient
        (fun y ↦ (c e y ^ 2 * ρ e y) * eTilde e y t) ((m.quadE e).nodes k),
        w_h e ((m.quadE e).nodes k) t⟫_ℝ)) := fun e k ↦ by
      simp only [acousticStateVolIntegrand_apply, h_deriv_e, h_div_v, h_deriv_v, h_grad_e,
        smul_add, inner_add_left, inner_sub_left, real_inner_smul_left]; ring
    have h_f : ∀ f' k, let x := (m.quadF f').nodes k
        (m.quadF f').weights k * acousticFaceForm (c (m.left f') x) (ρ (m.left f') x)
          (e_h (m.left f') x t + s * eTilde (m.left f') x t) (e_h (m.right f') x t + s * eTilde
          (m.right f') x t) (h_h (m.left f') x t) (h_h (m.right f') x t) (v_h (m.left f') x t +
          s • vTilde (m.left f') x t) (v_h (m.right f') x t + s • vTilde (m.right f') x t)
          (w_h (m.left f') x t) (w_h (m.right f') x t) (m.normal f') =
        (m.quadF f').weights k * acousticFaceForm (c (m.left f') x) (ρ (m.left f') x)
          (e_h (m.left f') x t) (e_h (m.right f') x t) (h_h (m.left f') x t) (h_h (m.right f') x t)
          (v_h (m.left f') x t) (v_h (m.right f') x t) (w_h (m.left f') x t) (w_h (m.right f') x t)
          (m.normal f') + s * ((m.quadF f').weights k * acousticFaceForm (c (m.left f') x)
          (ρ (m.left f') x) (eTilde (m.left f') x t) (eTilde (m.right f') x t)
          (h_h (m.left f') x t) (h_h (m.right f') x t) (vTilde (m.left f') x t)
          (vTilde (m.right f') x t) (w_h (m.left f') x t) (w_h (m.right f') x t) (m.normal f')) :=
      fun f' k ↦ by dsimp only; rw [acousticFaceForm_add_state]; ring
    simp only [g₀, g₁_raw, volE, volV, rest, acousticMeshFaceSum_eq, SpatialQuad.eval_apply,
      h_vol, h_f, sub_mul, inner_sub_left, mul_add, mul_sub, mul_neg, neg_mul, Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  have h_lag_eq : (fun s : ℝ ↦ acousticLagrangian m T c ρ f jΩ jΓ r (fun e x t ↦ e_h e x t +
      s * eTilde e x t) h_h (fun e x t ↦ v_h e x t + s • vTilde e x t) w_h) = fun s : ℝ ↦
      ((∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦ jΩ x (v_h e x t + s • vTilde e x t))
        + (∫ t in (0 : ℝ)..T, ∑ b : B, (m.quadB b).eval fun x ↦ jΓ x (v_h (m.elemB b) x t +
        s • vTilde (m.elemB b) x t)) + ∑ e : E, (m.quadE e).eval fun x ↦ r x (c e x)) +
      ∫ t in (0 : ℝ)..T, (g₀ t + s * g₁_raw t) := by
    ext s; simp only [acousticLagrangian_apply, acousticCost_apply]
    rw [intervalIntegral.integral_add (intervalIntegrable_quad_sum m.quadE (fun e x t ↦
      jΩ x (v_h e x t + s • vTilde e x t)) fun e _ ↦ ((hjΩ _).continuous.comp_continuousOn
      (continuousOn_add_smul (hv_cont e _) (hvT0_cont e _))).intervalIntegrable)
      (intervalIntegrable_quad_sum m.quadB (fun b x t ↦ jΓ x (v_h (m.elemB b) x t +
      s • vTilde (m.elemB b) x t)) fun b _ ↦ ((hjΓ _).continuous.comp_continuousOn
      (continuousOn_add_smul (hv_cont (m.elemB b) _)
        (hvT0_cont (m.elemB b) _))).intervalIntegrable),
      intervalIntegral.integral_congr fun t _ ↦ h_decomp s t]
  have h_cost :=
    (((hasDerivAt_quad_cost (fun e ↦ e) m.quadE jΩ hjΩ v_h vTilde hv_cont hvT0_cont).fun_add
      (hasDerivAt_quad_cost m.elemB m.quadB jΓ hjΓ v_h vTilde hv_cont hvT0_cont)).add
      (hasDerivAt_const (0 : ℝ) (∑ e : E, (m.quadE e).eval fun x ↦ r x (c e x)))).fun_add
      (hasDerivAt_integral_affine g₀ g₁_raw h_int0 ((hiE.add hiV).add hiR))
  have hibpE := quadE_scalar_ibp m hT (fun e x ↦ c e x ^ 2 * ρ e x) eTilde h_h
    heT_diff hh_diff heT_cont hh_cont heT0
  have hibpV := quadE_inner_ibp m hT ρ vTilde w_h hvT_diff hw_diff hvT_cont hw_cont hvT0_cont hvT0
  have hiJ := (intervalIntegrable_grad_sum (fun e ↦ e) m.quadE jΩ hjΩ v_h vTilde hv_cont
    hvT0_cont).add (intervalIntegrable_grad_sum m.elemB m.quadB jΓ hjΓ v_h vTilde hv_cont hvT0_cont)
  have h_comb : ((∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦ ⟪gradient (jΩ x)
      (v_h e x t), vTilde e x t⟫_ℝ) +
      (∫ t in (0 : ℝ)..T, ∑ b : B, (m.quadB b).eval fun x ↦
        ⟪gradient (jΓ x) (v_h (m.elemB b) x t), vTilde (m.elemB b) x t⟫_ℝ)) +
      ((∫ t in (0 : ℝ)..T,
      volH t) + (∫ t in (0 : ℝ)..T, volW t) + ∫ t in (0 : ℝ)..T, rest t) =
      ∫ t in (0 : ℝ)..T, acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h (fun e x ↦ eTilde e x t)
        (fun e x ↦ vTilde e x t) t - acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h
        (fun e x ↦ eTilde e x t) (fun e x ↦ vTilde e x t) t := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_grad_sum (fun e ↦ e) m.quadE jΩ hjΩ
        v_h vTilde hv_cont hvT0_cont) (intervalIntegrable_grad_sum m.elemB m.quadB jΓ hjΓ v_h
        vTilde hv_cont hvT0_cont), ← intervalIntegral.integral_add hiH hiW,
      ← intervalIntegral.integral_add (hiH.add hiW) hiR,
      ← intervalIntegral.integral_add hiJ ((hiH.add hiW).add hiR)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [volH, volW, rest, acousticAdjWeakLHS_apply, acousticAdjWeakRHS_apply]
    have h_face_eq : acousticMeshFaceSum m c ρ eTilde h_h vTilde w_h t =
        acousticAdjFaceSum m c ρ h_h w_h (fun e x ↦ eTilde e x t) (fun e x ↦ vTilde e x t) t :=
      acousticMeshFaceSum_eq_adj m c ρ hc_cont hρ_cont
        (fun e x ↦ eTilde e x t) h_h (fun e x ↦ vTilde e x t) w_h t
    rw [h_face_eq]
    simp only [SpatialQuad.eval_apply, mul_add, mul_sub, mul_neg, neg_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
  have h_der_eq : (((∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
        ⟪gradient (jΩ x) (v_h e x t), vTilde e x t⟫_ℝ) + (∫ t in (0 : ℝ)..T, ∑ b : B,
        (m.quadB b).eval fun x ↦ ⟪gradient (jΓ x) (v_h (m.elemB b) x t), vTilde (m.elemB b) x t⟫_ℝ))
        + 0) + (∫ t in (0 : ℝ)..T, g₁_raw t) = (∑ e : E, (m.quadE e).eval fun x ↦
        eTilde e x T * ((c e x ^ 2 * ρ e x) * h_h e x T) + ⟪ρ e x • vTilde e x T, w_h e x T⟫_ℝ) +
      ∫ t in (0 : ℝ)..T, acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h (fun e x ↦ eTilde e x t)
        (fun e x ↦ vTilde e x t) t - acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h
        (fun e x ↦ eTilde e x t) (fun e x ↦ vTilde e x t) t := by
    have hg1 : (∫ t in (0 : ℝ)..T, g₁_raw t) = ((∫ t in (0 : ℝ)..T, volE t) +
        ∫ t in (0 : ℝ)..T, volV t) + ∫ t in (0 : ℝ)..T, rest t := by
      rw [← intervalIntegral.integral_add hiE hiV,
        ← intervalIntegral.integral_add (hiE.add hiV) hiR]
    have h_bd : ((∑ e : E, (m.quadE e).eval fun x ↦ eTilde e x T * ((c e x ^ 2 * ρ e x) *
        h_h e x T)) + (∑ e : E, (m.quadE e).eval fun x ↦ ⟪ρ e x • vTilde e x T, w_h e x T⟫_ℝ)) =
        ∑ e : E, (m.quadE e).eval fun x ↦ eTilde e x T * ((c e x ^ 2 * ρ e x) * h_h e x T) +
          ⟪ρ e x • vTilde e x T, w_h e x T⟫_ℝ := by
      simp only [SpatialQuad.eval_apply, mul_add, Finset.sum_add_distrib]
    change _ + ∫ t in (0 : ℝ)..T, g₁_raw t = _; rw [hg1, hibpE, hibpV, add_zero]
    linarith [h_bd, h_comb]
  rw [h_lag_eq, ← h_der_eq]; exact h_cost

private def quadBump (a b t : ℝ) : ℝ := if a ≤ t ∧ t ≤ b then (t - a) ^ 2 * (b - t) ^ 2 else 0

private lemma quadBump_continuous {a b : ℝ} (hab : a ≤ b) : Continuous (quadBump a b) := by
  have h_eq : quadBump a b = fun t ↦ (max 0 ((t - a) * (b - t))) ^ 2 := by
    ext t; by_cases ht : a ≤ t ∧ t ≤ b
    · simp only [quadBump, ht, and_self, ↓reduceIte, max_eq_right
        (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))]; ring
    · have hnp : (t - a) * (b - t) ≤ 0 := by
        rcases not_and_or.mp ht with h | h
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) (by linarith)
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (le_of_not_ge h))
      simp only [quadBump, ht, ↓reduceIte, max_eq_left hnp, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  rw [h_eq]; fun_prop

private lemma continuous_vanish_of_bump_integral_zero {T : ℝ} (hT : 0 < T) (R : ℝ → ℝ)
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (h_bump : ∀ a b : ℝ, 0 < a → a < b → b < T → (∫ τ in (0 : ℝ)..T, quadBump a b τ * R τ) = 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) : R t = 0 := by
  by_contra hR_ne
  wlog hpos : 0 < R t generalizing R with H
  · exact H (fun τ ↦ -R τ) hR_cont.neg (fun a b ha hab hb ↦ by
      simpa [mul_neg, intervalIntegral.integral_neg] using h_bump a b ha hab hb)
      (neg_ne_zero.mpr hR_ne) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hR_ne))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hR_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos))
  set δ := min (ε / 2) (min (t / 2) ((T - t) / 2))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2)))
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ1 : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (T - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h0 := h_bump (t - δ) (t + δ) (by linarith) (by linarith) (by linarith)
  have h_pos_int : 0 < ∫ τ in (0 : ℝ)..T, quadBump (t - δ) (t + δ) τ * R τ := by
    refine intervalIntegral.integral_pos hT ((quadBump_continuous (by linarith)).continuousOn.mul
      hR_cont) (fun τ _ ↦ ?_) ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
    · by_cases hmem : t - δ ≤ τ ∧ τ ≤ t + δ
      · have hτ_ball : τ ∈ Metric.ball t ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hmem.1, hmem.2, hδ_lt_ε]
        exact mul_nonneg (by simp only [quadBump, hmem, and_self, ↓reduceIte]; positivity)
          (hball hτ_ball).le
      · simp only [quadBump, hmem, ↓reduceIte, zero_mul, le_rfl]
    · simp only [quadBump, show t - δ ≤ t ∧ t ≤ t + δ by constructor <;> linarith,
        and_self, ↓reduceIte]
      rw [show (t - (t - δ)) ^ 2 * (t + δ - t) ^ 2 = δ ^ 2 * δ ^ 2 by ring]
      exact mul_pos (mul_pos (pow_pos hδ 2) (pow_pos hδ 2)) hpos
  linarith

private lemma acoustic_adj_scale {E F B : Type*} {d : ℕ} [Fintype E] [Fintype F] [Fintype B]
    (m : AcousticMesh E F B d) (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc_cont : IsFaceContinuous m c) (hρ_cont : IsFaceContinuous m ρ)
    (jΩ jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (eTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (vTilde : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (φ : ℝ → ℝ) (t : ℝ) :
    acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h (fun e x ↦ φ t * eTilde e x)
        (fun e x ↦ φ t • vTilde e x) t - acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h
        (fun e x ↦ φ t * eTilde e x) (fun e x ↦ φ t • vTilde e x) t =
      φ t * (acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h eTilde vTilde t -
        acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h eTilde vTilde t) := by
  have hL : acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h (fun e x ↦ φ t * eTilde e x)
      (fun e x ↦ φ t • vTilde e x) t = φ t * acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h eTilde
      vTilde t := by
    simp only [acousticAdjWeakLHS_apply, SpatialQuad.eval_apply, real_inner_smul_left,
      real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hg : gradient (fun y ↦ (c e y ^ 2 * ρ e y) * (φ t * eTilde e y))
        ((m.quadE e).nodes k) = φ t • gradient (fun y ↦ (c e y ^ 2 * ρ e y) * eTilde e y)
        ((m.quadE e).nodes k) := by
      have h_eq : (fun y ↦ (c e y ^ 2 * ρ e y) * (φ t * eTilde e y)) =
          fun y ↦ φ t • ((c e y ^ 2 * ρ e y) * eTilde e y) := by
        ext y; simp only [smul_eq_mul]; ring
      rw [h_eq]; apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
      have h_sm : (fun y ↦ φ t • ((c e y ^ 2 * ρ e y) * eTilde e y)) =
          φ t • fun y ↦ (c e y ^ 2 * ρ e y) * eTilde e y := rfl
      simp only [toDual_gradient, map_smul, h_sm, fderiv_const_smul_field]; rfl
    rw [spatialDiv_const_smul (φ t) (vTilde e) ((m.quadE e).nodes k), hg, real_inner_smul_left]
    ring
  have hR : acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h (fun e x ↦ φ t * eTilde e x)
      (fun e x ↦ φ t • vTilde e x) t = φ t * acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h eTilde
      vTilde t := by
    simp only [acousticAdjWeakRHS_apply]
    rw [← acousticMeshFaceSum_eq_adj m c ρ hc_cont hρ_cont,
      ← acousticMeshFaceSum_eq_adj m c ρ hc_cont hρ_cont]
    simp only [acousticMeshFaceSum_eq, SpatialQuad.eval_apply, real_inner_smul_right, mul_sub,
      mul_neg, Finset.mul_sum]
    have h_fsum : ∀ f' k, let x := (m.quadF f').nodes k
        (m.quadF f').weights k * acousticFaceForm (c (m.left f') x) (ρ (m.left f') x)
          (φ t * eTilde (m.left f') x) (φ t * eTilde (m.right f') x) (h_h (m.left f') x t)
          (h_h (m.right f') x t) (φ t • vTilde (m.left f') x) (φ t • vTilde (m.right f') x)
          (w_h (m.left f') x t) (w_h (m.right f') x t) (m.normal f') =
        φ t * ((m.quadF f').weights k * acousticFaceForm (c (m.left f') x) (ρ (m.left f') x)
          (eTilde (m.left f') x) (eTilde (m.right f') x) (h_h (m.left f') x t)
          (h_h (m.right f') x t) (vTilde (m.left f') x) (vTilde (m.right f') x)
          (w_h (m.left f') x t) (w_h (m.right f') x t) (m.normal f')) := fun f' k ↦ by
      dsimp only; simp only [acousticFaceForm_apply, diffScalar_apply, jumpVec_apply,
        jumpScalar_apply, inner_sub_left, real_inner_smul_left]; ring
    simp_rw [h_fsum, mul_left_comm _ (φ t)]
  rw [hL, hR]; ring

/-- Equivalence between `IsAcousticAdjointSolution` (`acoustic:adjweak` and `h_h(T)=0, w_h(T)=0`)
and vanishing of the time-integrated state-variation residual for all time-modulated perturbations
`(φ(t) e₀, φ(t) v₀)` with `φ(0) = 0`. -/
theorem acoustic_adjoint_stationarity_iff {E F B : Type*} {d : ℕ} [Fintype E] [Fintype F]
    [Fintype B] (m : AcousticMesh E F B d) {T : ℝ} (hT : 0 < T)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin d) → ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ) (hc_cont : IsFaceContinuous m c)
    (hρ_cont : IsFaceContinuous m ρ) (hc_ne : ∀ e k, c e ((m.quadE e).nodes k) ≠ 0)
    (hρ_pos : ∀ e k, 0 < ρ e ((m.quadE e).nodes k)) (hw_pos : ∀ e k, 0 < (m.quadE e).weights k)
    (jΩ jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (h_space : ∀ t ∈ Set.Ioo (0 : ℝ) T, (fun e x ↦ h_h e x t) ∈ Ph ∧ (fun e x ↦ w_h e x t) ∈ Qh)
    (h_T_mem : (fun e x ↦ h_h e x T) ∈ Ph ∧ (fun e x ↦ w_h e x T) ∈ Qh)
    (h_res_cont : ∀ eTilde ∈ Ph, ∀ vTilde ∈ Qh, ContinuousOn (fun t ↦
      acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h eTilde vTilde t -
        acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h eTilde vTilde t) (Set.Icc 0 T)) :
    IsAcousticAdjointSolution m T Ph Qh c ρ jΩ jΓ v_h w_h h_h ↔
      ∀ eTilde ∈ Ph, ∀ vTilde ∈ Qh, ∀ φ : ℝ → ℝ, ContinuousOn φ (Set.Icc 0 T) → φ 0 = 0 →
        (∑ e : E, (m.quadE e).eval fun x ↦ (φ T * eTilde e x) * ((c e x ^ 2 * ρ e x) *
            h_h e x T) + ⟪ρ e x • (φ T • vTilde e x), w_h e x T⟫_ℝ) +
          (∫ t in (0 : ℝ)..T, acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h
              (fun e x ↦ φ t * eTilde e x) (fun e x ↦ φ t • vTilde e x) t -
            acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h
              (fun e x ↦ φ t * eTilde e x) (fun e x ↦ φ t • vTilde e x) t) = 0 := by
  constructor
  · rintro ⟨_, h_final, h_adj⟩ eTilde he vTilde hv φ _ _
    have h_bd : (∑ e : E, (m.quadE e).eval fun x ↦ (φ T * eTilde e x) *
        ((c e x ^ 2 * ρ e x) * h_h e x T) + ⟪ρ e x • (φ T • vTilde e x), w_h e x T⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        obtain ⟨hhT, hwT⟩ := h_final e k; simp [hhT, hwT]
    rw [h_bd, zero_add]; simp_rw [acoustic_adj_scale m c ρ hc_cont hρ_cont]
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [ae_ne_endpoint T] with t htT htmem
    rw [Set.uIoc_of_le hT.le] at htmem
    rw [h_adj t ⟨htmem.1, lt_of_le_of_ne htmem.2 htT⟩ eTilde he vTilde hv, sub_self, mul_zero]
  · intro hvar
    have h_adj : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ eTilde ∈ Ph, ∀ vTilde ∈ Qh,
        acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h eTilde vTilde t =
          acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h eTilde vTilde t :=
      fun t ht eTilde he vTilde hv ↦ sub_eq_zero.mp <|
        continuous_vanish_of_bump_integral_zero hT _ (h_res_cont eTilde he vTilde hv)
          (fun a b ha hab hb ↦ by
            have h_q0 : quadBump a b 0 = 0 := by
              simp only [quadBump]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 ha.not_ge
            have h0 := hvar eTilde he vTilde hv (quadBump a b)
              (quadBump_continuous hab.le).continuousOn h_q0
            have hT0 : quadBump a b T = 0 := by
              simp only [quadBump]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_le_of_gt hb)
            simp only [hT0, zero_mul, zero_smul, smul_zero, inner_zero_left, add_zero,
              SpatialQuad.eval_apply, mul_zero, Finset.sum_const_zero] at h0
            simp_rw [acoustic_adj_scale m c ρ hc_cont hρ_cont] at h0; rwa [zero_add] at h0) ht
    have h_final : ∀ e k,
        h_h e ((m.quadE e).nodes k) T = 0 ∧ w_h e ((m.quadE e).nodes k) T = 0 := by
      have h0 := hvar (fun e x ↦ h_h e x T) h_T_mem.1 (fun e x ↦ w_h e x T) h_T_mem.2
        (fun t ↦ t) continuousOn_id rfl
      have h_int_0 : (∫ t in (0 : ℝ)..T, acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h
          (fun e x ↦ t * h_h e x T) (fun e x ↦ t • w_h e x T) t - acousticAdjWeakRHS m c ρ jΓ
          v_h w_h h_h (fun e x ↦ t * h_h e x T) (fun e x ↦ t • w_h e x T) t) = 0 := by
        simp_rw [acoustic_adj_scale m c ρ hc_cont hρ_cont jΩ jΓ v_h w_h h_h
          (fun e x ↦ h_h e x T) (fun e x ↦ w_h e x T) (fun t ↦ t)]
        refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
        filter_upwards [ae_ne_endpoint T] with t htT htmem
        rw [Set.uIoc_of_le hT.le] at htmem
        rw [h_adj t ⟨htmem.1, lt_of_le_of_ne htmem.2 htT⟩ _ h_T_mem.1 _ h_T_mem.2,
          sub_self, mul_zero]
      rw [h_int_0, add_zero] at h0
      have h_nn : ∀ e k, 0 ≤ (T * h_h e ((m.quadE e).nodes k) T) * ((c e ((m.quadE e).nodes k) ^ 2
          * ρ e ((m.quadE e).nodes k)) * h_h e ((m.quadE e).nodes k) T) + ⟪ρ e
          ((m.quadE e).nodes k) • (T • w_h e ((m.quadE e).nodes k) T),
          w_h e ((m.quadE e).nodes k) T⟫_ℝ := fun e k ↦ by
        simp only [real_inner_smul_left, real_inner_self_eq_norm_sq]
        rw [show (T * h_h e _ T) * ((c e _ ^ 2 * ρ e _) * h_h e _ T) =
          T * (c e _ ^ 2 * ρ e _) * h_h e _ T ^ 2 by ring]
        have hρ := (hρ_pos e k).le; positivity
      have h_sum_nn : ∀ e ∈ Finset.univ, 0 ≤ (m.quadE e).eval fun x ↦ (T * h_h e x T) *
          ((c e x ^ 2 * ρ e x) * h_h e x T) + ⟪ρ e x • (T • w_h e x T), w_h e x T⟫_ℝ :=
        fun e _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_pos e k).le (h_nn e k)
      intro e k
      have hk_eq := SpatialQuad.eq_zero_of_eval_eq_zero (m.quadE e) (hw_pos e) (h_nn e)
        ((Finset.sum_eq_zero_iff_of_nonneg h_sum_nn).mp h0 e (Finset.mem_univ e)) k
      simp only [real_inner_smul_left, real_inner_self_eq_norm_sq] at hk_eq
      have h1 : 0 ≤ T * (c e ((m.quadE e).nodes k) ^ 2 * ρ e ((m.quadE e).nodes k)) *
          h_h e ((m.quadE e).nodes k) T ^ 2 := by have hρ := (hρ_pos e k).le; positivity
      have h2 : 0 ≤ ρ e ((m.quadE e).nodes k) * T * ‖w_h e ((m.quadE e).nodes k) T‖ ^ 2 := by
        have hρ := (hρ_pos e k).le; positivity
      exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left
          (mul_pos hT (mul_pos (sq_pos_of_ne_zero (hc_ne e k)) (hρ_pos e k))).ne'),
        norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left
          (mul_pos (hρ_pos e k) hT).ne'))⟩
    exact ⟨h_space, h_final, h_adj⟩

end
end Stationarity

end Papers.arxiv_1311_6900.Acoustic
