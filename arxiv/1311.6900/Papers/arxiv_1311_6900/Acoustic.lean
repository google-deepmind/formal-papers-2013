module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Acoustic Wave Equation: Continuous Formulations, DG Fluxes, and Semi-Discrete Lagrangian

Formalization of Section 3.2 (lines 1243–1399) of L. C. Wilcox,
G. Stadler, T. Bui-Thanh, and O. Ghattas, *Discretely exact derivatives for hyperbolic
PDE-constrained optimization problems discretized by the discontinuous Galerkin method*
(`arXiv:1311.6900v1`, `dggradient_clean.tex`; public domain dedication
`http://creativecommons.org/licenses/publicdomain/`).

## Main declarations

- **Continuous PDE (Eqs. (23), (24), (25), line 1310)**: `spatialDiv`,
  `AcousticFirstOrderEq`, `AcousticPressureVelocityEq`, `AcousticSecondOrderPressureEq`,
  `acousticFirstOrder_iff_pressureVelocity`, `spatialDiv_deriv_time_comm`,
  `acousticPressureVelocity_implies_secondOrder`, `acousticFirstOrder_implies_secondOrder`,
  `acousticSecondOrder_implies_pressureVelocity_of_init`.
- **DG fluxes (Eqs. (27), (28), (31))**: `jumpScalar`, `diffScalar`,
  `meanScalar`, `jumpVec`, `diffVec`, `meanVec`, `acousticFluxVelNormal`, `acousticFluxLamE`,
  `acousticAdjFluxVelNormal`, `acousticAdjFluxLamH`, `acoustic_adjFluxVelNormal_vs_stateFlux`,
  `acoustic_adjFluxLam_vs_stateFlux`, `acousticStrongBoundaryTerm`, `acousticAdjBoundaryTerm`,
  `acousticFaceForm`, `acousticFaceForm_swap`, `acoustic_interior_face_pairing`,
  `acoustic_face_form_eq_adj_sum`.
- **Semi-discrete DG (Eqs. (26), (29), (30))**: `SpatialQuad`,
  `AcousticMesh`, `IsFaceContinuous`, `acousticStateVolIntegrand`, `acousticCost`,
  `acousticStateStrongLHS`, `acousticStateStrongRHS`, `IsAcousticStateSolution`,
  `acousticMeshFaceSum`, `acousticLagrangian`, `acousticAdjWeakLHS`, `acousticAdjFaceSum`,
  `acousticAdjWeakRHS`, `IsAcousticAdjointSolution`.

## Source correspondence

- `dggradient_clean.tex` (L1243–1399):
  - First-order strain-velocity, pressure-velocity, and second-order pressure PDEs
    (Eq. (23), Eq. (24), L1264–1311): `AcousticFirstOrderEq`,
    `AcousticPressureVelocityEq`, `AcousticSecondOrderPressureEq`,
    `acousticFirstOrder_iff_pressureVelocity`, `acousticPressureVelocity_implies_secondOrder`,
    `acousticSecondOrder_implies_pressureVelocity_of_init`.
  - Strong DG discretization (Eq. (26), Eq. (27),
    Eq. (28), L1312–1352): `acousticFluxVelNormal`, `acousticFluxLamE`,
    `acousticFaceForm`, `acoustic_interior_face_pairing`, `IsAcousticStateSolution`.
  - Objective, semi-discrete Lagrangian, and weak adjoint (Eq. (29),
    Eq. (30), Eq. (31), L1353–1399): `acousticCost`,
    `acousticLagrangian`, `acousticAdjFluxVelNormal`, `acousticAdjFluxLamH`,
    `acoustic_face_form_eq_adj_sum`, `IsAcousticAdjointSolution`.

## Formalization Notes

- In Eq. (26) (L1320–1322) and Eq. (30) (L1377–1379), element boundary integrals are written over
  `∂Ω^e` without specifying exterior boundary ghost states, while Eq. (28) (L1349) and Eq. (32)
  (L1428) sum over interior faces `f`. We represent interior faces `F` explicitly and keep the
  boundary cost `j_Γ` on exterior faces `B`.
-/

public section

open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_1311_6900.Acoustic

/-! ### 1. Spatial divergence and continuous acoustic wave equivalence -/

section ContinuousPDE

/-- Spatial divergence `∇ · v(x) = tr(Df(x))` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def spatialDiv {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
theorem spatialDiv_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    spatialDiv v = fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl
@[simp, grind =] theorem spatialDiv_apply {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv v x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl

/-- Coordinate expansion of `spatialDiv` along the standard orthonormal basis of `ℝ^d`. -/
theorem spatialDiv_eq_sum {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : spatialDiv v x = ∑ k : Fin d,
      ⟪EuclideanSpace.single k (1 : ℝ), fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))⟫_ℝ := by
  classical
  rw [spatialDiv_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [EuclideanSpace.basisFun_apply]

theorem spatialDiv_sub {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    spatialDiv (fun y ↦ u y - v y) x = spatialDiv u x - spatialDiv v x := by
  simp only [spatialDiv_apply, fderiv_fun_sub hu hv, ContinuousLinearMap.toLinearMap_sub, map_sub]

theorem spatialDiv_neg {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : spatialDiv (fun y ↦ -v y) x = -spatialDiv v x := by
  simp only [spatialDiv_apply, fderiv_fun_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]

private lemma gradient_fun_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ∇ (fun y ↦ -f y) x = -∇ f x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  simp [toDual_gradient, fderiv_fun_neg]

section ContinuousEqs
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ)
  (ρ c : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))

/-- First-order strain-velocity formulation (Eqs. (23a)–(23b)). -/
@[expose] def AcousticFirstOrderEq (e : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
    DifferentiableAt ℝ (fun τ ↦ e x τ) t ∧
    DifferentiableAt ℝ (fun y ↦ v y t) x ∧
    DifferentiableAt ℝ (fun τ ↦ v x τ) t ∧
    DifferentiableAt ℝ (fun y ↦ (c y ^ 2 * ρ y) * e y t) x ∧
    (deriv (fun τ ↦ e x τ) t - spatialDiv (fun y ↦ v y t) x = 0) ∧
    (ρ x • deriv (fun τ ↦ v x τ) t - ∇ (fun y ↦ (c y ^ 2 * ρ y) * e y t) x = f x t)

/-- Pressure-velocity formulation (Eq. (24)): `p_t + λ ∇ · v = 0` and `ρ v_t + ∇ p = f`. -/
@[expose] def AcousticPressureVelocityEq (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
    DifferentiableAt ℝ (fun τ ↦ p x τ) t ∧
    DifferentiableAt ℝ (fun y ↦ v y t) x ∧
    DifferentiableAt ℝ (fun τ ↦ v x τ) t ∧
    DifferentiableAt ℝ (fun y ↦ p y t) x ∧
    (deriv (fun τ ↦ p x τ) t + (c x ^ 2 * ρ x) * spatialDiv (fun y ↦ v y t) x = 0) ∧
    (ρ x • deriv (fun τ ↦ v x τ) t + ∇ (fun y ↦ p y t) x = f x t)

/-- Second-order pressure wave equation (Eq. (25), line 1310). -/
@[expose] def AcousticSecondOrderPressureEq (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
    DifferentiableAt ℝ (fun τ ↦ p x τ) t ∧
    DifferentiableAt ℝ (fun τ ↦ deriv (fun σ ↦ p x σ) τ) t ∧
    DifferentiableAt ℝ (fun y ↦ p y t) x ∧
    DifferentiableAt ℝ (fun y ↦ (ρ y)⁻¹ • ∇ (fun z ↦ p z t) y) x ∧
    DifferentiableAt ℝ (fun y ↦ (ρ y)⁻¹ • f y t) x ∧
    deriv (fun τ ↦ deriv (fun σ ↦ p x σ) τ) t =
      (c x ^ 2 * ρ x) * spatialDiv (fun y ↦ (ρ y)⁻¹ • ∇ (fun z ↦ p z t) y) x -
        (c x ^ 2 * ρ x) * spatialDiv (fun y ↦ (ρ y)⁻¹ • f y t) x
end ContinuousEqs

/-- Equivalence between Eqs. (23a)–(23b) and Eq. (24) under `p = -λ e`. -/
theorem acousticFirstOrder_iff_pressureVelocity {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : ℝ} {ρ c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ∀ x ∈ Ω, c x ≠ 0) (hρ : ∀ x ∈ Ω, ρ x ≠ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {e : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)} :
    AcousticFirstOrderEq Ω T ρ c f e v ↔
      AcousticPressureVelocityEq Ω T ρ c f (fun x t ↦ -((c x ^ 2 * ρ x) * e x t)) v := by
  constructor <;> intro h x hx t ht
  · obtain ⟨he_t, hv_x, hv_t, he_x, h1, h2⟩ := h x hx t ht
    refine ⟨(he_t.const_mul (c x ^ 2 * ρ x)).neg, hv_x, hv_t, he_x.neg, ?_,
      by rwa [gradient_fun_neg (fun y ↦ (c y ^ 2 * ρ y) * e y t) x, ← sub_eq_add_neg]⟩
    have hd : deriv (fun τ ↦ -((c x ^ 2 * ρ x) * e x τ)) t =
        -(c x ^ 2 * ρ x) * deriv (fun τ ↦ e x τ) t := by simp [neg_mul]
    rw [hd, sub_eq_zero.mp h1]; ring
  · obtain ⟨hp_t, hv_x, hv_t, hp_x, h1, h2⟩ := h x hx t ht
    have he_t : DifferentiableAt ℝ (fun τ ↦ e x τ) t := by
      have hne : -(c x ^ 2 * ρ x) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (hc x hx)) (hρ x hx))
      have heq : (fun τ ↦ e x τ) = fun τ ↦ (-(c x ^ 2 * ρ x))⁻¹ * -((c x ^ 2 * ρ x) * e x τ) :=
        funext fun τ ↦ by field_simp [hc x hx, hρ x hx]
      rw [heq]; exact hp_t.const_mul _
    refine ⟨he_t, hv_x, hv_t, by simpa using hp_x.neg, ?_,
      by rwa [gradient_fun_neg (fun y ↦ (c y ^ 2 * ρ y) * e y t) x, ← sub_eq_add_neg] at h2⟩
    have hd : deriv (fun τ ↦ -((c x ^ 2 * ρ x) * e x τ)) t =
        -(c x ^ 2 * ρ x) * deriv (fun τ ↦ e x τ) t := by simp [neg_mul]
    rw [hd] at h1
    have hfac : -(c x ^ 2 * ρ x) *
        (deriv (fun τ ↦ e x τ) t - spatialDiv (fun y ↦ v y t) x) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hfac).resolve_left
      (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (hc x hx)) (hρ x hx)))

/-- Commutation of time differentiation and spatial divergence for `C²` spacetime fields. -/
theorem spatialDiv_deriv_time_comm {d : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hv : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ v q.1 q.2) (x, t)) :
    HasDerivAt (fun τ ↦ spatialDiv (fun y ↦ v y τ) x)
      (spatialDiv (fun y ↦ deriv (fun τ ↦ v y τ) t) x) t := by
  have hsymm := hv.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  let F : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) := fun q ↦ v q.1 q.2
  have hF_diff : ∀ᶠ q in 𝓝 (x, t), DifferentiableAt ℝ F q :=
    (hv.eventually (by decide)).mono fun q hq ↦ hq.differentiableAt (by decide)
  have hDF_diff : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    (hv.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0
  let e0 : EuclideanSpace ℝ (Fin d) × ℝ := (0, 1)
  have hdx : ∀ᶠ τ in 𝓝 t, fderiv ℝ (fun y ↦ v y τ) x = (fderiv ℝ F (x, τ)).comp L₀ := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hF_diff] with τ hτ
    have hpair : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, τ))
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
    exact (hτ.hasFDerivAt.comp x hpair).fderiv
  have hdt_eq : ∀ᶠ y in 𝓝 x, deriv (fun τ ↦ v y τ) t = fderiv ℝ F (y, t) e0 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hF_diff] with y hy
    exact (hy.hasFDerivAt.comp_hasDerivAt t (by
      simpa [e0] using ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t)).hasDerivAt)).deriv
  have h_df : HasFDerivAt (fun y ↦ deriv (fun τ ↦ v y τ) t)
      (((fderiv ℝ (fderiv ℝ F) (x, t)).comp L₀).flip e0) x :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) e0).hasFDerivAt.comp x
      (hDF_diff.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk
        (hasFDerivAt_const t x)))).congr_of_eventuallyEq hdt_eq
  have h_tf : HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ v y τ) x)
      ((fderiv ℝ (fderiv ℝ F) (x, t) e0).comp L₀) t := by
    let h_lin := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × ℝ) (EuclideanSpace ℝ (Fin d))).flip L₀
    have hc : HasDerivAt (fun τ ↦ (fderiv ℝ F (x, τ)).comp L₀)
        ((fderiv ℝ (fderiv ℝ F) (x, t) e0).comp L₀) t := by
      simpa only [h_lin, Function.comp_def, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply] using h_lin.hasFDerivAt.comp_hasDerivAt t
        (hDF_diff.hasFDerivAt.comp_hasDerivAt t (by
          simpa [e0] using ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt))
    exact hc.congr_of_eventuallyEq hdx
  simp_rw [spatialDiv_eq_sum]; refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hk_ev := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t h_tf
  have hk_sym : (fderiv ℝ (fderiv ℝ F) (x, t) e0).comp L₀ (EuclideanSpace.single k (1 : ℝ)) =
      fderiv ℝ (fun y ↦ deriv (fun τ ↦ v y τ) t) x (EuclideanSpace.single k (1 : ℝ)) := by
    rw [h_df.fderiv]; exact hsymm _ _
  simpa [hk_sym] using (hasDerivAt_const t (EuclideanSpace.single k (1 : ℝ))).inner ℝ hk_ev

private lemma inv_smul_mom_div {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hΩ : IsOpen Ω) (hρ_ne : ∀ x ∈ Ω, ρ x ≠ 0)
    (hρ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ ρ x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {t : ℝ}
    (hf_diff : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hp_grad_diff : DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ p z t) y) x)
    (hmom : ∀ y ∈ Ω, ρ y • deriv (fun τ ↦ v y τ) t + ∇ (fun z ↦ p z t) y = f y t) :
    spatialDiv (fun y ↦ deriv (fun τ ↦ v y τ) t) x = spatialDiv (fun y ↦ (ρ y)⁻¹ • f y t) x -
      spatialDiv (fun y ↦ (ρ y)⁻¹ • ∇ (fun z ↦ p z t) y) x := by
  have h_ev : (fun y ↦ deriv (fun τ ↦ v y τ) t) =ᶠ[𝓝 x]
      fun y ↦ (ρ y)⁻¹ • f y t - (ρ y)⁻¹ • ∇ (fun z ↦ p z t) y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [← one_smul ℝ (deriv (fun τ ↦ v y τ) t), ← inv_mul_cancel₀ (hρ_ne y hy), mul_smul,
      eq_sub_of_add_eq (hmom y hy), smul_sub]
  rw [spatialDiv_apply, h_ev.fderiv_eq, ← spatialDiv_apply]
  exact spatialDiv_sub (((hρ_diff x hx).inv (hρ_ne x hx)).smul hf_diff)
    (((hρ_diff x hx).inv (hρ_ne x hx)).smul hp_grad_diff)

/-- Derivation of `AcousticSecondOrderPressureEq` (Eq. (25), line 1310) from Eq. (24). -/
theorem acousticPressureVelocity_implies_secondOrder {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {T : ℝ} {ρ c : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_ne : ∀ x ∈ Ω, ρ x ≠ 0)
    (hρ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ ρ x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf_diff : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (fun y ↦ f y t) x)
    {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hp_grad_diff : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ p z t) y) x)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_smooth : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ v q.1 q.2) (x, t))
    (hpv : AcousticPressureVelocityEq Ω T ρ c f p v) :
    AcousticSecondOrderPressureEq Ω T ρ c f p := fun x hx t ht ↦ by
  obtain ⟨hp_t, _, _, hp_x, _, _⟩ := hpv x hx t ht
  have h1_ev : (fun τ ↦ deriv (fun σ ↦ p x σ) τ) =ᶠ[𝓝 t]
      fun τ ↦ -((c x ^ 2 * ρ x) * spatialDiv (fun y ↦ v y τ) x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ; linarith [(hpv x hx τ hτ).2.2.2.2.1]
  have hd_pt : HasDerivAt (fun τ ↦ -((c x ^ 2 * ρ x) * spatialDiv (fun y ↦ v y τ) x))
      (-(c x ^ 2 * ρ x) * spatialDiv (fun y ↦ deriv (fun τ ↦ v y τ) t) x) t := by
    simpa [neg_mul] using (spatialDiv_deriv_time_comm (hv_smooth x hx t ht)).const_mul
      (-(c x ^ 2 * ρ x))
  have hd_p : HasDerivAt (fun τ ↦ deriv (fun σ ↦ p x σ) τ)
      (-(c x ^ 2 * ρ x) * spatialDiv (fun y ↦ deriv (fun τ ↦ v y τ) t) x) t :=
    hd_pt.congr_of_eventuallyEq h1_ev
  refine ⟨hp_t, hd_p.differentiableAt, hp_x,
    ((hρ_diff x hx).inv (hρ_ne x hx)).smul (hp_grad_diff x hx t ht),
    ((hρ_diff x hx).inv (hρ_ne x hx)).smul (hf_diff x hx t ht), ?_⟩
  rw [hd_p.deriv, inv_smul_mom_div hΩ hρ_ne hρ_diff hx
    (hf_diff x hx t ht) (hp_grad_diff x hx t ht) (fun y hy ↦ (hpv y hy t ht).2.2.2.2.2)]; ring

/-- Direct derivation of `AcousticSecondOrderPressureEq` from Eqs. (23a)–(23b). -/
theorem acousticFirstOrder_implies_secondOrder {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {T : ℝ} {ρ c : EuclideanSpace ℝ (Fin d) → ℝ} (hc : ∀ x ∈ Ω, c x ≠ 0)
    (hρ_ne : ∀ x ∈ Ω, ρ x ≠ 0) (hρ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ ρ x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf_diff : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (fun y ↦ f y t) x)
    {e : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (he_grad_diff : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ -((c z ^ 2 * ρ z) * e z t)) y) x)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_smooth : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ v q.1 q.2) (x, t))
    (hfo : AcousticFirstOrderEq Ω T ρ c f e v) :
    AcousticSecondOrderPressureEq Ω T ρ c f (fun x t ↦ -((c x ^ 2 * ρ x) * e x t)) :=
  acousticPressureVelocity_implies_secondOrder hΩ hρ_ne hρ_diff hf_diff he_grad_diff hv_smooth
    ((acousticFirstOrder_iff_pressureVelocity hc hρ_ne).mp hfo)

/-- Converse: `AcousticSecondOrderPressureEq` plus `ρ v_t + ∇ p = f` and initial-time
compatibility `p_t(·, t₀) + λ ∇ · v(·, t₀) = 0` yields Eq. (24). -/
theorem acousticSecondOrder_implies_pressureVelocity_of_init {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {T : ℝ}
    {ρ c : EuclideanSpace ℝ (Fin d) → ℝ} (hρ_ne : ∀ x ∈ Ω, ρ x ≠ 0)
    (hρ_diff : ∀ x ∈ Ω, DifferentiableAt ℝ ρ x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf_diff : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T, DifferentiableAt ℝ (fun y ↦ f y t) x)
    {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hp_grad_diff : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      DifferentiableAt ℝ (fun y ↦ ∇ (fun z ↦ p z t) y) x)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_smooth : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ v q.1 q.2) (x, t))
    (hp2 : AcousticSecondOrderPressureEq Ω T ρ c f p) (hmom : ∀ x ∈ Ω, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ρ x • deriv (fun τ ↦ v x τ) t + ∇ (fun y ↦ p y t) x = f x t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) T) (hinit : ∀ x ∈ Ω,
      deriv (fun τ ↦ p x τ) t₀ + (c x ^ 2 * ρ x) * spatialDiv (fun y ↦ v y t₀) x = 0) :
    AcousticPressureVelocityEq Ω T ρ c f p v := fun x hx t ht ↦ by
  obtain ⟨hp_t, _, hp_x, _, _, _⟩ := hp2 x hx t ht
  have hv_diff := (hv_smooth x hx t ht).differentiableAt (by decide)
  have hv_x : DifferentiableAt ℝ (fun y ↦ v y t) x :=
    show DifferentiableAt ℝ ((fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ v q.1 q.2) ∘ fun y ↦ (y, t)) x
      from hv_diff.comp x (differentiableAt_id.prodMk (differentiableAt_const t))
  have hv_t : DifferentiableAt ℝ (fun τ ↦ v x τ) t :=
    show DifferentiableAt ℝ ((fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ v q.1 q.2) ∘ fun τ ↦ (x, τ)) t
      from hv_diff.comp t ((differentiableAt_const x).prodMk differentiableAt_id)
  refine ⟨hp_t, hv_x, hv_t, hp_x, ?_, hmom x hx t ht⟩
  let g : ℝ → ℝ := fun τ ↦ deriv (fun σ ↦ p x σ) τ + (c x ^ 2 * ρ x) * spatialDiv (fun y ↦ v y τ) x
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) T) := fun τ hτ ↦
    ((hp2 x hx τ hτ).2.1.add ((spatialDiv_deriv_time_comm
      (hv_smooth x hx τ hτ)).differentiableAt.const_mul (c x ^ 2 * ρ x))).differentiableWithinAt
  have hg_const : g t = g t₀ :=
    (convex_Ioo (0 : ℝ) T).is_const_of_fderivWithin_eq_zero hg_diff (fun τ hτ ↦ by
      have hτd := (hg_diff τ hτ).differentiableAt (isOpen_Ioo.mem_nhds hτ)
      have hz : deriv g τ = 0 := by
        rw [((hp2 x hx τ hτ).2.1.hasDerivAt.fun_add ((spatialDiv_deriv_time_comm
          (hv_smooth x hx τ hτ)).const_mul (c x ^ 2 * ρ x))).deriv, (hp2 x hx τ hτ).2.2.2.2.2,
          inv_smul_mom_div hΩ hρ_ne hρ_diff hx (hf_diff x hx τ hτ) (hp_grad_diff x hx τ hτ)
          (fun y hy ↦ hmom y hy τ hτ)]; ring
      rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt hτ) hτd]
      ext; simp [hτd.hasDerivAt.hasFDerivAt.fderiv, hz]) ht ht₀
  change g t = 0; rw [hg_const]; exact hinit x hx

example :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let e : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ t - x 0
    let p : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x t ↦ -((1 ^ 2 * 1) * e x t)
    let v : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x t ↦ (x 0 - t) • EuclideanSpace.single (0 : Fin 1) 1
    AcousticFirstOrderEq Ω 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 e v ∧
      AcousticPressureVelocityEq Ω 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 p v ∧
      AcousticSecondOrderPressureEq Ω 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 p := by
  intro Ω e p v
  have hv_smooth : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ t : ℝ,
      ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ v q.1 q.2) (x, t) := fun x t ↦ by
    have h1 : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.1 0 - q.2) :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
        contDiff_fst).sub contDiff_snd
    exact (h1.smul contDiff_const).contDiffAt
  have hfo : AcousticFirstOrderEq Ω 1 (fun _ ↦ 1) (fun _ ↦ 1) 0 e v := fun x _ t _ ↦ by
    have he_t : HasDerivAt (fun τ ↦ e x τ) 1 t := by
      simpa [e] using (hasDerivAt_id t).sub_const (x 0)
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have he_x : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 ^ 2 * 1) * e y t)
        (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := by
      have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 ^ 2 * 1) * e y t) =
          fun y ↦ t - y 0 := funext fun y ↦ by simp [e]
      rw [heq]; simpa using (hasFDerivAt_const t x).fun_sub hproj
    have hv_t : HasDerivAt (fun τ ↦ v x τ) (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t := by
      simpa [v] using ((hasDerivAt_const t (x 0)).sub (hasDerivAt_id t)).smul_const
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hv_x : HasFDerivAt (fun y ↦ v y t)
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) x := by
      simpa [v] using (hproj.fun_sub (hasFDerivAt_const t x)).smul_const
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hdiv : spatialDiv (fun y ↦ v y t) x = 1 := by
      rw [spatialDiv_eq_sum, Fin.sum_univ_one, hv_x.fderiv]
      simp [EuclideanSpace.proj]
    have hgrad : ∇ (fun y ↦ (1 ^ 2 * 1) * e y t) x =
        -EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
      rw [toDual_gradient, he_x.fderiv]
      ext y; simp [EuclideanSpace.proj, PiLp.inner_apply]
    refine ⟨he_t.differentiableAt, hv_x.differentiableAt, hv_t.differentiableAt,
      he_x.differentiableAt, ?_, ?_⟩
    · rw [he_t.deriv, hdiv, sub_self]
    · rw [hv_t.deriv, hgrad]; simp
  have hpv := (acousticFirstOrder_iff_pressureVelocity (fun _ _ ↦ one_ne_zero)
    (fun _ _ ↦ one_ne_zero)).mp hfo
  refine ⟨hfo, hpv, acousticPressureVelocity_implies_secondOrder isOpen_univ
    (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ _ _ ↦ differentiableAt_const _) (fun x _ t _ ↦ ?_) (fun x _ t _ ↦ hv_smooth x t) hpv⟩
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ∇ (fun z ↦ p z t) y) =
      fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext y i
    have hp_eq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ p z t) = fun z ↦ z 0 - t :=
      funext fun z ↦ by simp [p, e]
    have hp_x : HasFDerivAt (fun z ↦ p z t)
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) y := by
      rw [hp_eq]
      simpa using (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.fun_sub (hasFDerivAt_const t y)
    have hg : ∇ (fun z ↦ p z t) y = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
      rw [toDual_gradient, hp_x.fderiv]
      ext z; simp [EuclideanSpace.proj, PiLp.inner_apply]
    rw [hg]
  rw [heq]; exact differentiableAt_const _

end ContinuousPDE

/-! ### 2. DG jumps, differences, means, numerical fluxes, and interior-face duality -/

section NumericalFluxes
noncomputable section

/-- Scalar DG jump `⟦u⟧ = u⁻ n⁻ + u⁺ (-n⁻)` (`lines 944–945`). -/
@[expose]
def jumpScalar {d : ℕ} (uM uP : ℝ) (nM : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  uM • nM + uP • (-nM)
theorem jumpScalar_def {d : ℕ} :
    (jumpScalar (d := d)) = fun uM uP nM ↦ uM • nM + uP • (-nM) := rfl
@[simp, grind =] theorem jumpScalar_apply {d : ℕ} (uM uP : ℝ) (nM : EuclideanSpace ℝ (Fin d)) :
    jumpScalar uM uP nM = (uM - uP) • nM := by simp only [jumpScalar]; module
theorem jumpScalar_swap {d : ℕ} (uM uP : ℝ) (nM : EuclideanSpace ℝ (Fin d)) :
    jumpScalar uP uM (-nM) = jumpScalar uM uP nM := by
  simp only [jumpScalar_apply, smul_neg]; module
@[grind =] theorem jumpScalar_self {d : ℕ} (u : ℝ) (nM : EuclideanSpace ℝ (Fin d)) :
    jumpScalar u u nM = 0 := by simp [jumpScalar_apply]

/-- Scalar DG difference `[u] = u⁻ - u⁺` (`line 945`). -/
@[expose] def diffScalar (uM uP : ℝ) : ℝ := uM - uP
theorem diffScalar_def : diffScalar = fun uM uP ↦ uM - uP := rfl
@[simp, grind =] theorem diffScalar_apply (uM uP : ℝ) : diffScalar uM uP = uM - uP := rfl
theorem diffScalar_swap (uM uP : ℝ) : diffScalar uP uM = -diffScalar uM uP := by simp
@[grind =] theorem diffScalar_self (u : ℝ) : diffScalar u u = 0 := by simp

/-- Scalar DG arithmetic mean `{{u}} = (u⁻ + u⁺) / 2` (`line 946`). -/
@[expose] def meanScalar (uM uP : ℝ) : ℝ := (uM + uP) / 2
theorem meanScalar_def : meanScalar = fun uM uP ↦ (uM + uP) / 2 := rfl
@[simp, grind =] theorem meanScalar_apply (uM uP : ℝ) : meanScalar uM uP = (uM + uP) / 2 := rfl
theorem meanScalar_swap (uM uP : ℝ) : meanScalar uP uM = meanScalar uM uP := by simp [add_comm]
@[grind =] theorem meanScalar_self (u : ℝ) : meanScalar u u = u := by simp

/-- Vector DG normal jump `⟦v⟧ = v⁻ · n⁻ + v⁺ · (-n⁻)` (`line 947`). -/
@[expose] def jumpVec {d : ℕ} (vM vP nM : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪vM, nM⟫_ℝ + ⟪vP, -nM⟫_ℝ
theorem jumpVec_def {d : ℕ} :
    (jumpVec (d := d)) = fun vM vP nM ↦ ⟪vM, nM⟫_ℝ + ⟪vP, -nM⟫_ℝ := rfl
@[simp, grind =] theorem jumpVec_apply {d : ℕ} (vM vP nM : EuclideanSpace ℝ (Fin d)) :
    jumpVec vM vP nM = ⟪vM - vP, nM⟫_ℝ := by
  simp only [jumpVec, inner_sub_left, inner_neg_right]; ring
theorem jumpVec_swap {d : ℕ} (vM vP nM : EuclideanSpace ℝ (Fin d)) :
    jumpVec vP vM (-nM) = jumpVec vM vP nM := by
  simp only [jumpVec_apply, inner_neg_right, inner_sub_left]; ring
@[grind =] theorem jumpVec_self {d : ℕ} (v nM : EuclideanSpace ℝ (Fin d)) :
    jumpVec v v nM = 0 := by simp [jumpVec_apply]

/-- Vector DG difference `[v] = v⁻ - v⁺` (`line 948`). -/
@[expose]
def diffVec {d : ℕ} (vM vP : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := vM - vP
theorem diffVec_def {d : ℕ} : (diffVec (d := d)) = fun vM vP ↦ vM - vP := rfl
@[simp, grind =] theorem diffVec_apply {d : ℕ} (vM vP : EuclideanSpace ℝ (Fin d)) :
    diffVec vM vP = vM - vP := rfl

/-- Vector DG arithmetic mean `{{v}} = (v⁻ + v⁺) / 2` (`line 948`). -/
@[expose] def meanVec {d : ℕ} (vM vP : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / 2 : ℝ) • (vM + vP)
theorem meanVec_def {d : ℕ} : (meanVec (d := d)) = fun vM vP ↦ (1 / 2 : ℝ) • (vM + vP) := rfl
@[simp, grind =] theorem meanVec_apply {d : ℕ} (vM vP : EuclideanSpace ℝ (Fin d)) :
    meanVec vM vP = (1 / 2 : ℝ) • (vM + vP) := rfl
theorem meanVec_swap {d : ℕ} (vM vP : EuclideanSpace ℝ (Fin d)) :
    meanVec vP vM = meanVec vM vP := by simp [meanVec_apply, add_comm]
@[grind =] theorem meanVec_self {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : meanVec v v = v := by
  simp only [meanVec_apply, ← two_smul ℝ v, smul_smul]; norm_num

/-- Acoustic upwind normal velocity flux `n⁻ · v_h^†` (Eq. (27a), line 1332). -/
@[expose]
def acousticFluxVelNormal {d : ℕ} (c eM eP : ℝ) (vM vP nM : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪nM, meanVec vM vP⟫_ℝ - (c / 2) * diffScalar eM eP
theorem acousticFluxVelNormal_def {d : ℕ} : (acousticFluxVelNormal (d := d)) =
    fun c eM eP vM vP nM ↦ ⟪nM, meanVec vM vP⟫_ℝ - (c / 2) * diffScalar eM eP := rfl
@[simp, grind =] theorem acousticFluxVelNormal_apply {d : ℕ} (c eM eP : ℝ)
    (vM vP nM : EuclideanSpace ℝ (Fin d)) : acousticFluxVelNormal c eM eP vM vP nM =
      ⟪nM, meanVec vM vP⟫_ℝ - (c / 2) * diffScalar eM eP := rfl

/-- Acoustic upwind pressure flux `(λ e_h)^†` (Eq. (27b), lines 1333–1334). -/
@[expose] def acousticFluxLamE {d : ℕ} (c ρ eM eP : ℝ) (vM vP nM : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (c ^ 2 * ρ) * meanScalar eM eP - (ρ * c / 2) * jumpVec vM vP nM
theorem acousticFluxLamE_def {d : ℕ} : (acousticFluxLamE (d := d)) = fun c ρ eM eP vM vP nM ↦
    (c ^ 2 * ρ) * meanScalar eM eP - (ρ * c / 2) * jumpVec vM vP nM := rfl
@[simp, grind =] theorem acousticFluxLamE_apply {d : ℕ} (c ρ eM eP : ℝ)
    (vM vP nM : EuclideanSpace ℝ (Fin d)) : acousticFluxLamE c ρ eM eP vM vP nM =
      (c ^ 2 * ρ) * meanScalar eM eP - (ρ * c / 2) * jumpVec vM vP nM := rfl

/-- Adjoint downwind normal velocity flux `n⁻ · w_h^†` (Eq. (31a), line 1385). -/
@[expose]
def acousticAdjFluxVelNormal {d : ℕ} (c hM hP : ℝ) (wM wP nM : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪nM, meanVec wM wP⟫_ℝ + (c / 2) * diffScalar hM hP
theorem acousticAdjFluxVelNormal_def {d : ℕ} : (acousticAdjFluxVelNormal (d := d)) =
    fun c hM hP wM wP nM ↦ ⟪nM, meanVec wM wP⟫_ℝ + (c / 2) * diffScalar hM hP := rfl
@[simp, grind =] theorem acousticAdjFluxVelNormal_apply {d : ℕ} (c hM hP : ℝ)
    (wM wP nM : EuclideanSpace ℝ (Fin d)) : acousticAdjFluxVelNormal c hM hP wM wP nM =
      ⟪nM, meanVec wM wP⟫_ℝ + (c / 2) * diffScalar hM hP := rfl

/-- Adjoint downwind pressure flux `(λ h_h)^†` (Eq. (31b), line 1386). -/
@[expose]
def acousticAdjFluxLamH {d : ℕ} (c ρ hM hP : ℝ) (wM wP nM : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (c ^ 2 * ρ) * meanScalar hM hP + (ρ * c / 2) * jumpVec wM wP nM
theorem acousticAdjFluxLamH_def {d : ℕ} : (acousticAdjFluxLamH (d := d)) = fun c ρ hM hP wM wP nM ↦
    (c ^ 2 * ρ) * meanScalar hM hP + (ρ * c / 2) * jumpVec wM wP nM := rfl
@[simp, grind =] theorem acousticAdjFluxLamH_apply {d : ℕ} (c ρ hM hP : ℝ)
    (wM wP nM : EuclideanSpace ℝ (Fin d)) : acousticAdjFluxLamH c ρ hM hP wM wP nM =
      (c ^ 2 * ρ) * meanScalar hM hP + (ρ * c / 2) * jumpVec wM wP nM := rfl

/-- Upwind-to-downwind sign reversal for normal velocity flux (lines 1393–1396). -/
theorem acoustic_adjFluxVelNormal_vs_stateFlux {d : ℕ} (c uM uP : ℝ)
    (qM qP nM : EuclideanSpace ℝ (Fin d)) :
    (acousticFluxVelNormal c uM uP qM qP nM - ⟪nM, meanVec qM qP⟫_ℝ) =
      -(acousticAdjFluxVelNormal c uM uP qM qP nM - ⟪nM, meanVec qM qP⟫_ℝ) := by
  simp [acousticFluxVelNormal_apply, acousticAdjFluxVelNormal_apply]

/-- Upwind-to-downwind sign reversal for `λ`-weighted scalar flux (lines 1393–1396). -/
theorem acoustic_adjFluxLam_vs_stateFlux {d : ℕ} (c ρ uM uP : ℝ)
    (qM qP nM : EuclideanSpace ℝ (Fin d)) :
    (acousticFluxLamE c ρ uM uP qM qP nM - (c ^ 2 * ρ) * meanScalar uM uP) =
      -(acousticAdjFluxLamH c ρ uM uP qM qP nM - (c ^ 2 * ρ) * meanScalar uM uP) := by
  simp [acousticFluxLamE_apply, acousticAdjFluxLamH_apply]

/-- Element-side strong boundary flux integrand in Eq. (26) (lines 1320–1322). -/
@[expose] def acousticStrongBoundaryTerm {d : ℕ} (c ρ eM eP hM : ℝ)
    (vM vP wM nM : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟪nM, vM⟫_ℝ - acousticFluxVelNormal c eM eP vM vP nM) * ((c ^ 2 * ρ) * hM) +
    ((c ^ 2 * ρ) * eM - acousticFluxLamE c ρ eM eP vM vP nM) * ⟪nM, wM⟫_ℝ
theorem acousticStrongBoundaryTerm_def {d : ℕ} : (acousticStrongBoundaryTerm (d := d)) =
    fun c ρ eM eP hM vM vP wM nM ↦ (⟪nM, vM⟫_ℝ - acousticFluxVelNormal c eM eP vM vP nM) *
      ((c ^ 2 * ρ) * hM) + ((c ^ 2 * ρ) * eM - acousticFluxLamE c ρ eM eP vM vP nM) * ⟪nM, wM⟫_ℝ :=
  rfl
@[simp, grind =] theorem acousticStrongBoundaryTerm_apply {d : ℕ} (c ρ eM eP hM : ℝ)
    (vM vP wM nM : EuclideanSpace ℝ (Fin d)) :
    acousticStrongBoundaryTerm c ρ eM eP hM vM vP wM nM =
      (⟪nM, vM⟫_ℝ - acousticFluxVelNormal c eM eP vM vP nM) * ((c ^ 2 * ρ) * hM) +
        ((c ^ 2 * ρ) * eM - acousticFluxLamE c ρ eM eP vM vP nM) * ⟪nM, wM⟫_ℝ := rfl

/-- Element-side adjoint weak boundary flux integrand in Eq. (30) (lines 1377–1378). -/
@[expose] def acousticAdjBoundaryTerm {d : ℕ} (c ρ eTM hM hP : ℝ)
    (vTM wM wP nM : EuclideanSpace ℝ (Fin d)) : ℝ :=
  acousticAdjFluxVelNormal c hM hP wM wP nM * ((c ^ 2 * ρ) * eTM) +
    acousticAdjFluxLamH c ρ hM hP wM wP nM * ⟪nM, vTM⟫_ℝ
theorem acousticAdjBoundaryTerm_def {d : ℕ} : (acousticAdjBoundaryTerm (d := d)) =
    fun c ρ eTM hM hP vTM wM wP nM ↦ acousticAdjFluxVelNormal c hM hP wM wP nM *
      ((c ^ 2 * ρ) * eTM) + acousticAdjFluxLamH c ρ hM hP wM wP nM * ⟪nM, vTM⟫_ℝ := rfl
@[simp, grind =] theorem acousticAdjBoundaryTerm_apply {d : ℕ} (c ρ eTM hM hP : ℝ)
    (vTM wM wP nM : EuclideanSpace ℝ (Fin d)) :
    acousticAdjBoundaryTerm c ρ eTM hM hP vTM wM wP nM =
      acousticAdjFluxVelNormal c hM hP wM wP nM * ((c ^ 2 * ρ) * eTM) +
        acousticAdjFluxLamH c ρ hM hP wM wP nM * ⟪nM, vTM⟫_ℝ := rfl

/-- Symmetric interior-face bilinear form (Eq. (28), lines 1350–1351). -/
@[expose]
def acousticFaceForm {d : ℕ} (c ρ eL eR hL hR : ℝ) (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) :
    ℝ := (c ^ 2 * ρ) * jumpVec vL vR n * meanScalar hL hR +
  (c * (c ^ 2 * ρ) / 2) * diffScalar eL eR * diffScalar hL hR + (ρ * c / 2) * jumpVec vL vR n *
  jumpVec wL wR n + (c ^ 2 * ρ) * ⟪jumpScalar eL eR n, meanVec wL wR⟫_ℝ
theorem acousticFaceForm_def {d : ℕ} : (acousticFaceForm (d := d)) =
    fun c ρ eL eR hL hR vL vR wL wR n ↦ (c ^ 2 * ρ) * jumpVec vL vR n * meanScalar hL hR +
      (c * (c ^ 2 * ρ) / 2) * diffScalar eL eR * diffScalar hL hR + (ρ * c / 2) * jumpVec vL vR n *
      jumpVec wL wR n + (c ^ 2 * ρ) * ⟪jumpScalar eL eR n, meanVec wL wR⟫_ℝ := rfl
@[simp, grind =] theorem acousticFaceForm_apply {d : ℕ} (c ρ eL eR hL hR : ℝ)
    (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) : acousticFaceForm c ρ eL eR hL hR vL vR wL wR n =
      (c ^ 2 * ρ) * jumpVec vL vR n * meanScalar hL hR + (c * (c ^ 2 * ρ) / 2) * diffScalar eL eR *
        diffScalar hL hR + (ρ * c / 2) * jumpVec vL vR n * jumpVec wL wR n +
        (c ^ 2 * ρ) * ⟪jumpScalar eL eR n, meanVec wL wR⟫_ℝ := rfl

/-- Orientation invariance of `acousticFaceForm`. -/
theorem acousticFaceForm_swap {d : ℕ} (c ρ eL eR hL hR : ℝ)
    (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) : acousticFaceForm c ρ eR eL hR hL vR vL wR wL (-n) =
      acousticFaceForm c ρ eL eR hL hR vL vR wL wR n := by
  simp only [acousticFaceForm_apply, jumpVec_swap, meanScalar_swap, jumpScalar_swap, meanVec_swap]
  rw [diffScalar_swap eL eR, diffScalar_swap hL hR]; ring

/-- Interior-face pairing identity (Eq. (28), lines 1346–1352). -/
theorem acoustic_interior_face_pairing {d : ℕ} (c ρ eL eR hL hR : ℝ)
    (vL vR wL wR n : EuclideanSpace ℝ (Fin d)) :
    acousticStrongBoundaryTerm c ρ eL eR hL vL vR wL n +
        acousticStrongBoundaryTerm c ρ eR eL hR vR vL wR (-n) =
      acousticFaceForm c ρ eL eR hL hR vL vR wL wR n := by
  simp only [acousticStrongBoundaryTerm_apply, acousticFluxVelNormal_apply, acousticFluxLamE_apply,
    acousticFaceForm_apply, meanVec_apply, diffScalar_apply, meanScalar_apply, jumpVec_apply,
    jumpScalar_apply, real_inner_smul_right, real_inner_smul_left, inner_add_right, inner_sub_right,
    inner_neg_left, inner_neg_right, real_inner_comm n]; ring

/-- Adjoint flux duality identity (Eq. (30), lines 1373–1386). -/
theorem acoustic_face_form_eq_adj_sum {d : ℕ} (c ρ eTildeL eTildeR hL hR : ℝ)
    (vTildeL vTildeR wL wR n : EuclideanSpace ℝ (Fin d)) :
    acousticFaceForm c ρ eTildeL eTildeR hL hR vTildeL vTildeR wL wR n =
      acousticAdjBoundaryTerm c ρ eTildeL hL hR vTildeL wL wR n +
        acousticAdjBoundaryTerm c ρ eTildeR hR hL vTildeR wR wL (-n) := by
  simp only [acousticFaceForm_apply, acousticAdjBoundaryTerm_apply, acousticAdjFluxVelNormal_apply,
    acousticAdjFluxLamH_apply, meanVec_apply, diffScalar_apply, meanScalar_apply, jumpVec_apply,
    jumpScalar_apply, real_inner_smul_right, real_inner_smul_left, inner_add_right, inner_sub_right,
    inner_neg_left, inner_neg_right, real_inner_comm n]; ring

end
end NumericalFluxes

/-! ### 3. Semi-discrete DG mesh, quadrature, Lagrangian, and solution predicates -/

section SemiDiscreteDG
noncomputable section

/-- A finite spatial quadrature rule on `EuclideanSpace ℝ (Fin d)`. -/
structure SpatialQuad (d : ℕ) where
  /-- Number of quadrature nodes. -/
  n : ℕ
  /-- Quadrature nodes in `ℝ^d`. -/
  nodes : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Quadrature weights. -/
  weights : Fin n → ℝ

/-- Evaluate a spatial quadrature rule `q` on `φ : ℝ^d → ℝ`. -/
@[expose] def SpatialQuad.eval {d : ℕ} (q : SpatialQuad d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ k : Fin q.n, q.weights k * φ (q.nodes k)
theorem SpatialQuad.eval_def {d : ℕ} (q : SpatialQuad d) :
    q.eval = fun φ ↦ ∑ k : Fin q.n, q.weights k * φ (q.nodes k) := rfl
@[simp, grind =] theorem SpatialQuad.eval_apply {d : ℕ} (q : SpatialQuad d)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : q.eval φ = ∑ k : Fin q.n, q.weights k * φ (q.nodes k) :=
  rfl

/-- If all weights are strictly positive, a vanishing nonnegative sum vanishes at every node. -/
theorem SpatialQuad.eq_zero_of_eval_eq_zero {d : ℕ} (q : SpatialQuad d)
    (hw : ∀ k, 0 < q.weights k) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ k, 0 ≤ φ (q.nodes k)) (hsum : q.eval φ = 0) (k : Fin q.n) :
    φ (q.nodes k) = 0 := by
  have hsum' : ∑ j : Fin q.n, q.weights j * φ (q.nodes j) = 0 := by
    simpa [SpatialQuad.eval_apply] using hsum
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (hw j).le (hφ j))).mp hsum' k (Finset.mem_univ k)
  exact (mul_eq_zero.mp hterm).resolve_left (hw k).ne'

/-- A discontinuous Galerkin mesh on `ℝ^d` with elements `E`, interior faces `F`, exterior
boundary faces `B`, unit face normals, and element/face/boundary quadrature rules. -/
structure AcousticMesh (E F B : Type*) (d : ℕ) where
  /-- Left element adjacent to each interior face. -/
  left : F → E
  /-- Right element adjacent to each interior face. -/
  right : F → E
  /-- Unit normal pointing from `left f` to `right f`. -/
  normal : F → EuclideanSpace ℝ (Fin d)
  /-- Unit-length condition for interior face normals. -/
  normal_norm : ∀ f, ‖normal f‖ = 1
  /-- Volume quadrature rule on each element. -/
  quadE : E → SpatialQuad d
  /-- Surface quadrature rule on each interior face. -/
  quadF : F → SpatialQuad d
  /-- Element adjacent to each exterior boundary face. -/
  elemB : B → E
  /-- Surface quadrature rule on each exterior boundary face. -/
  quadB : B → SpatialQuad d

/-- Continuity of an elementwise scalar field across every interior face quadrature node of `m`. -/
@[expose] def IsFaceContinuous {E F B : Type*} {d : ℕ}
    (m : AcousticMesh E F B d) (u : E → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ f k, u (m.left f) ((m.quadF f).nodes k) = u (m.right f) ((m.quadF f).nodes k)
theorem isFaceContinuous_iff {E F B : Type*} {d : ℕ} (m : AcousticMesh E F B d)
    (u : E → EuclideanSpace ℝ (Fin d) → ℝ) : IsFaceContinuous m u ↔
      ∀ f k, u (m.left f) ((m.quadF f).nodes k) = u (m.right f) ((m.quadF f).nodes k) :=
  (Iff.rfl : (∀ f k, u (m.left f) ((m.quadF f).nodes k) =
    u (m.right f) ((m.quadF f).nodes k)) ↔ _)
theorem isFaceContinuous_of_global {E F B : Type*} {d : ℕ} (m : AcousticMesh E F B d)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : IsFaceContinuous m (fun _ x ↦ u x) :=
  fun f k ↦ (rfl : u ((m.quadF f).nodes k) = u ((m.quadF f).nodes k))

/-- Volume integrand of Eq. (26) (lines 1318–1319) on element `e` at `(x, t)`. -/
@[expose] def acousticStateVolIntegrand {E : Type*} {d : ℕ} (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (e_h h_h : E →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) (e : E) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (deriv (fun τ ↦ e_h e x τ) t - spatialDiv (fun y ↦ v_h e y t) x) * ((c e x ^ 2 * ρ e x) *
    h_h e x t) + ⟪ρ e x • deriv (fun τ ↦ v_h e x τ) t -
      gradient (fun y ↦ (c e y ^ 2 * ρ e y) * e_h e y t) x - f e x t, w_h e x t⟫_ℝ
@[simp, grind =] theorem acousticStateVolIntegrand_apply {E : Type*} {d : ℕ} (c ρ : E →
    EuclideanSpace ℝ (Fin d) → ℝ) (f : E → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (v_h w_h : E →
      EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (e : E)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : acousticStateVolIntegrand c ρ f e_h h_h v_h w_h e x t =
      (deriv (fun τ ↦ e_h e x τ) t - spatialDiv (fun y ↦ v_h e y t) x) * ((c e x ^ 2 * ρ e x) *
        h_h e x t) + ⟪ρ e x • deriv (fun τ ↦ v_h e x τ) t -
          gradient (fun y ↦ (c e y ^ 2 * ρ e y) * e_h e y t) x - f e x t, w_h e x t⟫_ℝ := rfl

section MeshOps
variable {E F B : Type*} {d : ℕ} (m : AcousticMesh E F B d)

/-- Semi-discrete objective functional `𝒥̃(c, v_h)` (Eq. (29), lines 1356–1358). -/
@[expose] def acousticCost [Fintype E] [Fintype B] (T : ℝ) (c : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (jΩ jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ t in (0 : ℝ)..T, (∑ e : E, (m.quadE e).eval fun x ↦ jΩ x (v_h e x t)) +
    (∑ b : B, (m.quadB b).eval fun x ↦ jΓ x (v_h (m.elemB b) x t))) +
    ∑ e : E, (m.quadE e).eval fun x ↦ r x (c e x)
@[simp, grind =] theorem acousticCost_apply [Fintype E] [Fintype B] (T : ℝ)
    (c : E → EuclideanSpace ℝ (Fin d) → ℝ) (jΩ jΓ : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (v_h : E →
      EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : acousticCost m T c jΩ jΓ r v_h =
      (∫ t in (0 : ℝ)..T, (∑ e : E, (m.quadE e).eval fun x ↦ jΩ x (v_h e x t)) +
        (∑ b : B, (m.quadB b).eval fun x ↦ jΓ x (v_h (m.elemB b) x t))) +
        ∑ e : E, (m.quadE e).eval fun x ↦ r x (c e x) := rfl

/-- Left-hand side of Eq. (26) (lines 1318–1319) at time `t`. -/
@[expose] def acousticStateStrongLHS [Fintype E] (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (f v_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (e_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (h_test : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (w_test : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ e : E, (m.quadE e).eval fun x ↦ acousticStateVolIntegrand c ρ f e_h
    (fun e' y _ ↦ h_test e' y) v_h (fun e' y _ ↦ w_test e' y) e x t
@[simp, grind =] theorem acousticStateStrongLHS_apply [Fintype E] (c ρ : E →
    EuclideanSpace ℝ (Fin d) → ℝ) (f v_h : E → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) (e_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (h_test : E → EuclideanSpace ℝ (Fin d) → ℝ) (w_test : E → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)) (t : ℝ) : acousticStateStrongLHS m c ρ f v_h e_h h_test w_test t =
      ∑ e : E, (m.quadE e).eval fun x ↦ acousticStateVolIntegrand c ρ f e_h
        (fun e' y _ ↦ h_test e' y) v_h (fun e' y _ ↦ w_test e' y) e x t := rfl

/-- Right-hand side of Eq. (26) (lines 1320–1322) over interior faces `f : F`. -/
@[expose] def acousticStateStrongRHS [Fintype F] (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (e_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (v_h : E → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) (h_test : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (w_test : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  -∑ f : F, (m.quadF f).eval fun x ↦
    acousticStrongBoundaryTerm (c (m.left f) x) (ρ (m.left f) x) (e_h (m.left f) x t)
        (e_h (m.right f) x t) (h_test (m.left f) x) (v_h (m.left f) x t) (v_h (m.right f) x t)
        (w_test (m.left f) x) (m.normal f) +
      acousticStrongBoundaryTerm (c (m.right f) x) (ρ (m.right f) x) (e_h (m.right f) x t)
        (e_h (m.left f) x t) (h_test (m.right f) x) (v_h (m.right f) x t) (v_h (m.left f) x t)
        (w_test (m.right f) x) (-m.normal f)
@[simp, grind =] theorem acousticStateStrongRHS_apply [Fintype F] (c ρ : E →
    EuclideanSpace ℝ (Fin d) → ℝ) (e_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (v_h : E →
      EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (h_test : E → EuclideanSpace ℝ
      (Fin d) → ℝ) (w_test : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    acousticStateStrongRHS m c ρ e_h v_h h_test w_test t = -∑ f : F, (m.quadF f).eval fun x ↦
      acousticStrongBoundaryTerm (c (m.left f) x) (ρ (m.left f) x) (e_h (m.left f) x t)
          (e_h (m.right f) x t) (h_test (m.left f) x) (v_h (m.left f) x t) (v_h (m.right f) x t)
          (w_test (m.left f) x) (m.normal f) +
        acousticStrongBoundaryTerm (c (m.right f) x) (ρ (m.right f) x) (e_h (m.right f) x t)
          (e_h (m.left f) x t) (h_test (m.right f) x) (v_h (m.right f) x t) (v_h (m.left f) x t)
          (w_test (m.right f) x) (-m.normal f) := rfl

/-- Semi-discrete DG state solution predicate (Eq. (26), lines 1313–1324). -/
@[expose] def IsAcousticStateSolution [Fintype E] [Fintype F] (T : ℝ)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin d) → ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)))
    (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ) (f v_h : E → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) (e_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) T, (fun e x ↦ e_h e x t) ∈ Ph ∧ (fun e x ↦ v_h e x t) ∈ Qh) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ h_test ∈ Ph, ∀ w_test ∈ Qh,
      acousticStateStrongLHS m c ρ f v_h e_h h_test w_test t =
        acousticStateStrongRHS m c ρ e_h v_h h_test w_test t

/-- Sum over interior faces `f : F` of `acousticFaceForm` at time `t`. -/
abbrev acousticMeshFaceSum [Fintype F] (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ f' : F, (m.quadF f').eval fun x ↦ acousticFaceForm (c (m.left f') x) (ρ (m.left f') x)
    (e_h (m.left f') x t) (e_h (m.right f') x t) (h_h (m.left f') x t) (h_h (m.right f') x t)
    (v_h (m.left f') x t) (v_h (m.right f') x t) (w_h (m.left f') x t) (w_h (m.right f') x t)
    (m.normal f')
@[simp] theorem acousticMeshFaceSum_apply [Fintype F]
    (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ) (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    acousticMeshFaceSum m c ρ e_h h_h v_h w_h t =
      ∑ f' : F, (m.quadF f').eval fun x ↦ acousticFaceForm (c (m.left f') x) (ρ (m.left f') x)
        (e_h (m.left f') x t) (e_h (m.right f') x t) (h_h (m.left f') x t) (h_h (m.right f') x t)
        (v_h (m.left f') x t) (v_h (m.right f') x t) (w_h (m.left f') x t) (w_h (m.right f') x t)
        (m.normal f') := rfl

/-- Semi-discrete DG Lagrangian functional (Eq. (28), Eq. (29)). -/
@[expose] def acousticLagrangian [Fintype E] [Fintype F] [Fintype B] (T : ℝ)
    (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ) (f : E → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) (jΩ jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ :=
  acousticCost m T c jΩ jΓ r v_h + ∫ t in (0 : ℝ)..T, (∑ e : E, (m.quadE e).eval fun x ↦
    acousticStateVolIntegrand c ρ f e_h h_h v_h w_h e x t) +
    acousticMeshFaceSum m c ρ e_h h_h v_h w_h t
@[simp, grind =] theorem acousticLagrangian_apply [Fintype E] [Fintype F] [Fintype B] (T : ℝ)
    (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ) (f : E → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) (jΩ jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (e_h h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    acousticLagrangian m T c ρ f jΩ jΓ r e_h h_h v_h w_h = acousticCost m T c jΩ jΓ r v_h +
      ∫ t in (0 : ℝ)..T, (∑ e : E, (m.quadE e).eval fun x ↦
        acousticStateVolIntegrand c ρ f e_h h_h v_h w_h e x t) +
        acousticMeshFaceSum m c ρ e_h h_h v_h w_h t := rfl

/-- Left-hand side of Eq. (30) (lines 1374–1376) at time `t`. -/
@[expose] def acousticAdjWeakLHS [Fintype E] (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (jΩ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (v_h w_h : E →
      EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (h_h : E → EuclideanSpace ℝ
      (Fin d) → ℝ → ℝ) (eTilde : E → EuclideanSpace ℝ (Fin d) → ℝ) (vTilde : E →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ e : E, (m.quadE e).eval fun x ↦ -eTilde e x * ((c e x ^ 2 * ρ e x) *
      deriv (fun τ ↦ h_h e x τ) t) - spatialDiv (vTilde e) x * ((c e x ^ 2 * ρ e x) *
      h_h e x t) - ⟪ρ e x • vTilde e x, deriv (fun τ ↦ w_h e x τ) t⟫_ℝ -
    ⟪gradient (fun y ↦ (c e y ^ 2 * ρ e y) * eTilde e y) x, w_h e x t⟫_ℝ +
    ⟪gradient (jΩ x) (v_h e x t), vTilde e x⟫_ℝ
@[simp, grind =] theorem acousticAdjWeakLHS_apply [Fintype E] (c ρ : E → EuclideanSpace ℝ
    (Fin d) → ℝ) (jΩ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (v_h w_h : E →
      EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (h_h : E → EuclideanSpace ℝ
      (Fin d) → ℝ → ℝ) (eTilde : E → EuclideanSpace ℝ (Fin d) → ℝ) (vTilde : E →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h eTilde vTilde t = ∑ e : E, (m.quadE e).eval fun x ↦
      -eTilde e x * ((c e x ^ 2 * ρ e x) * deriv (fun τ ↦ h_h e x τ) t) -
        spatialDiv (vTilde e) x * ((c e x ^ 2 * ρ e x) * h_h e x t) -
        ⟪ρ e x • vTilde e x, deriv (fun τ ↦ w_h e x τ) t⟫_ℝ -
        ⟪gradient (fun y ↦ (c e y ^ 2 * ρ e y) * eTilde e y) x, w_h e x t⟫_ℝ +
        ⟪gradient (jΩ x) (v_h e x t), vTilde e x⟫_ℝ := rfl

/-- Sum over interior faces `f : F` of `acousticAdjBoundaryTerm` from both sides at time `t`. -/
abbrev acousticAdjFaceSum [Fintype F] (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (h_h : E → EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (w_h : E → EuclideanSpace ℝ (Fin d) → ℝ →
      EuclideanSpace ℝ (Fin d)) (eTilde : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (vTilde : E → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ f : F, (m.quadF f).eval fun x ↦
    acousticAdjBoundaryTerm (c (m.left f) x) (ρ (m.left f) x) (eTilde (m.left f) x)
        (h_h (m.left f) x t) (h_h (m.right f) x t) (vTilde (m.left f) x)
        (w_h (m.left f) x t) (w_h (m.right f) x t) (m.normal f) +
      acousticAdjBoundaryTerm (c (m.right f) x) (ρ (m.right f) x) (eTilde (m.right f) x)
        (h_h (m.right f) x t) (h_h (m.left f) x t) (vTilde (m.right f) x)
        (w_h (m.right f) x t) (w_h (m.left f) x t) (-m.normal f)

/-- Right-hand side of Eq. (30) (lines 1377–1380) at time `t`. -/
@[expose] def acousticAdjWeakRHS [Fintype F] [Fintype B] (c ρ : E → EuclideanSpace ℝ (Fin d) → ℝ)
    (jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (v_h w_h : E →
      EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (h_h : E → EuclideanSpace ℝ
      (Fin d) → ℝ → ℝ) (eTilde : E → EuclideanSpace ℝ (Fin d) → ℝ) (vTilde : E →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  -acousticAdjFaceSum m c ρ h_h w_h eTilde vTilde t - ∑ b : B, (m.quadB b).eval fun x ↦
    ⟪gradient (jΓ x) (v_h (m.elemB b) x t), vTilde (m.elemB b) x⟫_ℝ
@[simp, grind =] theorem acousticAdjWeakRHS_apply [Fintype F] [Fintype B] (c ρ : E →
    EuclideanSpace ℝ (Fin d) → ℝ) (jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v_h w_h : E → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (h_h : E →
      EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (eTilde : E → EuclideanSpace ℝ (Fin d) → ℝ) (vTilde : E →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h eTilde vTilde t =
      -acousticAdjFaceSum m c ρ h_h w_h eTilde vTilde t - ∑ b : B, (m.quadB b).eval fun x ↦
        ⟪gradient (jΓ x) (v_h (m.elemB b) x t), vTilde (m.elemB b) x⟫_ℝ := rfl

/-- Semi-discrete DG adjoint solution predicate (Eq. (30), lines 1367–1388). -/
@[expose] def IsAcousticAdjointSolution [Fintype E] [Fintype F] [Fintype B] (T : ℝ)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin d) → ℝ)) (Qh : Submodule ℝ (E →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) (c ρ : E → EuclideanSpace ℝ (Fin d) →
      ℝ) (jΩ jΓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (v_h w_h : E →
      EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) (h_h : E → EuclideanSpace ℝ
      (Fin d) → ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) T, (fun e x ↦ h_h e x t) ∈ Ph ∧ (fun e x ↦ w_h e x t) ∈ Qh) ∧
    (∀ e k, h_h e ((m.quadE e).nodes k) T = 0 ∧ w_h e ((m.quadE e).nodes k) T = 0) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ eTilde ∈ Ph, ∀ vTilde ∈ Qh,
      acousticAdjWeakLHS m c ρ jΩ v_h w_h h_h eTilde vTilde t =
        acousticAdjWeakRHS m c ρ jΓ v_h w_h h_h eTilde vTilde t

end MeshOps

end
end SemiDiscreteDG

end Papers.arxiv_1311_6900.Acoustic
