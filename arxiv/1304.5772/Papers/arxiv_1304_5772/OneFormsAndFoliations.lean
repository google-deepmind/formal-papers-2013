module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_1304_5772.ParacomplexWeb
public import TauCeti.Analysis.Calculus.DifferentialForm.Exact
public import TauCeti.Analysis.Calculus.DifferentialForm.Plane
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Foliation.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Distribution.Levi
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# Planar `1`-Forms, Rank-One Foliations, and Exact Differential Equations

Foundational differential-geometric infrastructure on open subsets
`U : TopologicalSpace.Opens (ℝ × ℝ)` of the real plane built over `TauCeti.RoughForm`,
`TauCeti.SmoothForm`, and `TauCeti.Foliation`:

1. **Involutivity of rank-one distributions**: every `C^n` (`1 ≤ n`) distribution of rank `1` on a
   manifold is involutive (`isInvolutiveDistribution_of_rank_one`), yielding a canonical
   `TauCeti.Foliation` (`foliationOfRankOne`).
2. **Coordinate `1`-forms on planar open sets**: `planarDx`, `planarDy`, `planarOneForm`,
   `smoothPlanarOneForm`, their wedge product identity (`planarOneForm_wedge_eq`), dual vector
   field `dualVectorField ω₁ ω₂ = (-ω₂, ω₁)`, kernel characterization
   (`ker_planarOneForm_eq_span_dualVectorField`, `ker_planarOneForm_eq_iff_det_eq_zero`), and the
   rank-one foliation `foliationOfPlanarOneForm` (and `foliationOfOneForm` for any nowhere-zero
   smooth `1`-form on `U`).
3. **Exact differential equations**: `IsExactDiffEqOn`, equivalence with closedness
   (`isExactDiffEqOn_iff_mextDeriv_eq_zero`, `isClosed_smoothPlanarOneForm_iff`), local
   primitives via Poincaré's lemma (`exists_local_primitive_of_isExactDiffEqOn`), and the true
   integral-curve implication from `df = ω`.

## Main declarations

* `Papers.arxiv_1304_5772.SingularTwoWeb.isInvolutiveDistribution_of_rank_one`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.foliationOfRankOne`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.planarDx`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.planarDy`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.planarOneForm`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.smoothPlanarOneForm`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.dualVectorField`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.planarOneForm_wedge_eq`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ker_planarOneForm_eq_iff_det_eq_zero`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.foliationOfPlanarOneForm`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.foliationOfOneForm`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.IsExactDiffEqOn`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.isExactDiffEqOn_iff_mextDeriv_eq_zero`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.isClosed_smoothPlanarOneForm_iff`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.exists_local_primitive_of_isExactDiffEqOn`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.planarOneForm_apply_deriv_eq_zero_of_potential`.

## Source correspondence

* `main.tex`:
  - Section 1 (rank-1 distributions are integrable; Pfaffian `1`-forms and dual vector fields);
  - Section 2 (Theorem 2(1) wedge-product formula `ω ∧ η = (ω₁ η₂ - ω₂ η₁) dx ∧ dy`);
  - Section 3 (exact differential equations `∂ω₁/∂y = ∂ω₂/∂x` and integral curves).
-/

@[expose] public section

open Bundle Filter Module Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1304_5772.SingularTwoWeb

/-! ### 1. Involutivity of rank-one distributions -/

section RankOne

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Every `C^n` (`1 ≤ n`) distribution of rank `1` on a `C^2` manifold is automatically involutive,
because the alternating Levi form vanishes on any one-dimensional fiber. -/
theorem isInvolutiveDistribution_of_rank_one [IsManifold I 2 M] {n : ℕ∞ω} (hn : 1 ≤ n)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I n 1 D) :
    IsInvolutiveDistribution I D := by
  rw [isInvolutiveDistribution_iff_distributionLeviForm_eq_zero hD hn]
  intro x
  obtain ⟨v₀, _, hv₀⟩ := finrank_eq_one_iff'.mp (hD.finrank_eq x)
  ext u w
  obtain ⟨a, rfl⟩ := hv₀ u
  obtain ⟨b, rfl⟩ := hv₀ w
  simp only [map_smul, LinearMap.smul_apply, distributionLeviForm_self, smul_zero,
    LinearMap.zero_apply]

/-- A `C^n` (`1 ≤ n`) distribution of rank `1` on a `C^(n+1)` manifold canonically defines a `C^n`
foliation of rank `1`. -/
def foliationOfRankOne {n : ℕ∞ω} (hn : 1 ≤ n) [IsManifold I (n + 1) M]
    (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (hD : let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
      IsContMDiffDistribution I n 1 D) :
    Foliation I n M 1 where
  one_le := hn
  distribution := D
  isContMDiffDistribution := hD
  isInvolutiveDistribution :=
    let _ : IsManifold I 2 M :=
      IsManifold.of_le (n := n + 1)
        (show (2 : ℕ∞ω) ≤ n + 1 by rw [← one_add_one_eq_two]; exact add_le_add hn le_rfl)
    isInvolutiveDistribution_of_rank_one hn hD

@[simp, grind =]
theorem foliationOfRankOne_distribution {n : ℕ∞ω} (hn : 1 ≤ n) [IsManifold I (n + 1) M]
    (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (hD : let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
      IsContMDiffDistribution I n 1 D) :
    (foliationOfRankOne hn D hD).distribution = D :=
  rfl

end RankOne

/-! ### 2. Planar coordinate `1`-forms, wedge products, and kernels -/

section PlanarForms

/-- The smooth coordinate `1`-form `dx` restricted to an open subset `U ⊆ ℝ × ℝ`. -/
def planarDx (U : Opens (ℝ × ℝ)) : SmoothForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : U → ℝ × ℝ) contMDiff_subtype_val
    (SmoothForm.const (_root_.Prod.realPlaneDx (0, 0)))

/-- The smooth coordinate `1`-form `dy` restricted to an open subset `U ⊆ ℝ × ℝ`. -/
def planarDy (U : Opens (ℝ × ℝ)) : SmoothForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : U → ℝ × ℝ) contMDiff_subtype_val
    (SmoothForm.const (_root_.Prod.realPlaneDy (0, 0)))

/-- Evaluating `planarDx U` on a tangent vector reads its first coordinate. -/
@[simp, grind =]
theorem planarDx_apply (U : Opens (ℝ × ℝ)) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (planarDx U).1 p ![v] = (openPlaneTangentEquiv p v).1 := by
  rw [planarDx, SmoothForm.coe_mpullback, mpullback_apply, SmoothForm.const_apply]
  simp only [Matrix.cons_val_zero, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.mfderiv_subtype_val, _root_.Prod.realPlaneDx_apply]
  rfl

/-- Evaluating `planarDy U` on a tangent vector reads its second coordinate. -/
@[simp, grind =]
theorem planarDy_apply (U : Opens (ℝ × ℝ)) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (planarDy U).1 p ![v] = (openPlaneTangentEquiv p v).2 := by
  rw [planarDy, SmoothForm.coe_mpullback, mpullback_apply, SmoothForm.const_apply]
  simp only [Matrix.cons_val_zero, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.mfderiv_subtype_val, _root_.Prod.realPlaneDy_apply]
  rfl

/-- The coordinate `2`-form `dx ∧ dy` on `U` evaluates to the `2 × 2` determinant
`v₁ w₂ - w₁ v₂`. -/
theorem planarDx_wedge_planarDy_apply (U : Opens (ℝ × ℝ)) (p : U)
    (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    RoughForm.wedge (planarDx U).1 (planarDy U).1 p ![v, w] =
      (openPlaneTangentEquiv p v).1 * (openPlaneTangentEquiv p w).2 -
        (openPlaneTangentEquiv p w).1 * (openPlaneTangentEquiv p v).2 := by
  rw [RoughForm.wedge_apply_one_one, planarDx_apply, planarDy_apply, planarDx_apply,
    planarDy_apply]

/-- The rough planar `1`-form `ω₁ dx + ω₂ dy` on an open subset `U ⊆ ℝ × ℝ`. -/
def planarOneForm (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ) :
    RoughForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 :=
  fun p ↦ ω₁ p.1 • (planarDx U).1 p + ω₂ p.1 • (planarDy U).1 p

/-- Definitional unfolding of `planarOneForm`. -/
theorem planarOneForm_def (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ) (p : U) :
    planarOneForm U ω₁ ω₂ p = ω₁ p.1 • (planarDx U).1 p + ω₂ p.1 • (planarDy U).1 p :=
  rfl

/-- Pointwise evaluation of `planarOneForm U ω₁ ω₂` on a single tangent vector `v`. -/
@[simp, grind =]
theorem planarOneForm_apply (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    planarOneForm U ω₁ ω₂ p ![v] =
      ω₁ p.1 * (openPlaneTangentEquiv p v).1 + ω₂ p.1 * (openPlaneTangentEquiv p v).2 := by
  simp [planarOneForm_def, smul_eq_mul]

/-- A planar `1`-form with `C^∞` coefficients on `U` is a smooth `1`-form on `U`. -/
theorem isSmoothForm_planarOneForm {U : Opens (ℝ × ℝ)} {ω₁ ω₂ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U) :
    IsSmoothForm 𝓘(ℝ, ℝ × ℝ) ∞ (planarOneForm U ω₁ ω₂) := by
  have hc₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : U ↦ ω₁ p.1) := fun x ↦
    ((h₁.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt).comp x
      contMDiff_subtype_val.contMDiffAt
  have hc₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : U ↦ ω₂ p.1) := fun x ↦
    ((h₂.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt).comp x
      contMDiff_subtype_val.contMDiffAt
  let g₁ : C^∞⟮𝓘(ℝ, ℝ × ℝ), U; ℝ⟯ := ⟨fun p : U ↦ ω₁ p.1, hc₁⟩
  let g₂ : C^∞⟮𝓘(ℝ, ℝ × ℝ), U; ℝ⟯ := ⟨fun p : U ↦ ω₂ p.1, hc₂⟩
  let f₁ : SmoothForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 := SmoothForm.funSMulₗ g₁ (planarDx U)
  let f₂ : SmoothForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 := SmoothForm.funSMulₗ g₂ (planarDy U)
  have heq : planarOneForm U ω₁ ω₂ = (f₁ + f₂).1 := by
    funext p
    ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, planarOneForm_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply]
    dsimp only [f₁, f₂]
    rw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, smul_eq_mul, planarDx_apply, planarDy_apply]
    rfl
  rw [heq]
  exact (f₁ + f₂).isSmoothForm

/-- Bundled smooth planar `1`-form `ω₁ dx + ω₂ dy` on `U`. -/
def smoothPlanarOneForm (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ)
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U) :
    SmoothForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 :=
  ⟨planarOneForm U ω₁ ω₂, (isSmoothForm_planarOneForm h₁ h₂).mem_smoothBundleForms⟩

@[simp, grind =]
theorem coe_smoothPlanarOneForm (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ)
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U) :
    (smoothPlanarOneForm U ω₁ ω₂ h₁ h₂).1 = planarOneForm U ω₁ ω₂ :=
  rfl

/-- Wedge product identity for planar coordinate `1`-forms:
`(ω₁ dx + ω₂ dy) ∧ (η₁ dx + η₂ dy) = (ω₁ η₂ - ω₂ η₁) dx ∧ dy`. -/
theorem planarOneForm_wedge_eq (U : Opens (ℝ × ℝ)) (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) :
    RoughForm.wedge (planarOneForm U ω₁ ω₂) (planarOneForm U η₁ η₂) =
      fun p ↦ (ω₁ p.1 * η₂ p.1 - ω₂ p.1 * η₁ p.1) •
        (RoughForm.wedge (planarDx U).1 (planarDy U).1 p) := by
  funext p
  ext v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, RoughForm.wedge_apply_one_one, ContinuousAlternatingMap.smul_apply,
    planarDx_wedge_planarDy_apply, planarOneForm_apply, planarOneForm_apply,
    planarOneForm_apply, planarOneForm_apply, smul_eq_mul]
  ring

/-- A planar `1`-form `ω₁ dx + ω₂ dy` vanishes at `p` if and only if both coefficients vanish. -/
@[simp, grind =]
theorem planarOneForm_eq_zero_iff (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ) (p : U) :
    planarOneForm U ω₁ ω₂ p = 0 ↔ ω₁ p.1 = 0 ∧ ω₂ p.1 = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun α : TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ ↦
      α ![(openPlaneTangentEquiv p).symm (1, 0)]) h
    have h2 := congrArg (fun α : TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ ↦
      α ![(openPlaneTangentEquiv p).symm (0, 1)]) h
    simp only [planarOneForm_apply, ContinuousLinearEquiv.apply_symm_apply, mul_one, mul_zero,
      add_zero, zero_add, ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, planarOneForm_apply, h1, h2]
    simp

/-- The dual tangent vector field `X_ω = (-ω₂, ω₁)` annihilated by `ω = ω₁ dx + ω₂ dy`. -/
def dualVectorField (ω₁ ω₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-ω₂ p, ω₁ p)

/-- Definitional unfolding of `dualVectorField`. -/
theorem dualVectorField_def (ω₁ ω₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dualVectorField ω₁ ω₂ p = (-ω₂ p, ω₁ p) :=
  rfl

@[simp, grind =]
theorem dualVectorField_fst (ω₁ ω₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (dualVectorField ω₁ ω₂ p).1 = -ω₂ p :=
  rfl

@[simp, grind =]
theorem dualVectorField_snd (ω₁ ω₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (dualVectorField ω₁ ω₂ p).2 = ω₁ p :=
  rfl

/-- Membership in the kernel of `planarOneForm U ω₁ ω₂` at `p`. -/
theorem mem_ker_planarOneForm_iff (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    v ∈ RoughForm.ker (planarOneForm U ω₁ ω₂) p ↔
      ω₁ p.1 * (openPlaneTangentEquiv p v).1 + ω₂ p.1 * (openPlaneTangentEquiv p v).2 = 0 := by
  rw [RoughForm.mem_ker, planarOneForm_apply]

/-- The dual vector field lies in `ker ω` everywhere. -/
theorem dualVectorField_mem_ker (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ) (p : U) :
    (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1) ∈
      RoughForm.ker (planarOneForm U ω₁ ω₂) p := by
  rw [mem_ker_planarOneForm_iff, ContinuousLinearEquiv.apply_symm_apply,
    dualVectorField_fst, dualVectorField_snd]
  ring

/-- When `(ω₁ p, ω₂ p) ≠ (0, 0)`, the kernel of `ω₁ dx + ω₂ dy` at `p` is the one-dimensional
subspace spanned by `dualVectorField ω₁ ω₂ p`. -/
theorem ker_planarOneForm_eq_span_dualVectorField (U : Opens (ℝ × ℝ))
    (ω₁ ω₂ : ℝ × ℝ → ℝ) {p : U} (hp : ω₁ p.1 ≠ 0 ∨ ω₂ p.1 ≠ 0) :
    RoughForm.ker (planarOneForm U ω₁ ω₂) p =
      Submodule.span ℝ {(openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1)} := by
  refine le_antisymm ?_
    (Submodule.span_le.mpr (by rintro _ rfl; exact dualVectorField_mem_ker _ _ _ _))
  intro v hv
  rw [mem_ker_planarOneForm_iff] at hv
  rw [Submodule.mem_span_singleton]
  rcases hp with h1 | h2
  · refine ⟨(openPlaneTangentEquiv p v).2 / ω₁ p.1, (openPlaneTangentEquiv p).injective ?_⟩
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_eq_mul, dualVectorField_fst]
      field_simp [h1]
      linarith
    · simp only [Prod.smul_snd, smul_eq_mul, dualVectorField_snd]
      exact div_mul_cancel₀ _ h1
  · refine ⟨-((openPlaneTangentEquiv p v).1 / ω₂ p.1), (openPlaneTangentEquiv p).injective ?_⟩
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_eq_mul, dualVectorField_fst]
      field_simp [h2]
    · simp only [Prod.smul_snd, smul_eq_mul, dualVectorField_snd]
      field_simp [h2]
      linarith

/-- For two nonvanishing `1`-forms `ω` and `η` at `p`, their kernels coincide if and only if
`ω₁ p * η₂ p - ω₂ p * η₁ p = 0` (equivalently `(ω ∧ η) p = 0`). -/
theorem ker_planarOneForm_eq_iff_det_eq_zero (U : Opens (ℝ × ℝ))
    (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) {p : U}
    (hω : ω₁ p.1 ≠ 0 ∨ ω₂ p.1 ≠ 0) (hη : η₁ p.1 ≠ 0 ∨ η₂ p.1 ≠ 0) :
    RoughForm.ker (planarOneForm U ω₁ ω₂) p = RoughForm.ker (planarOneForm U η₁ η₂) p ↔
      ω₁ p.1 * η₂ p.1 - ω₂ p.1 * η₁ p.1 = 0 := by
  constructor
  · intro hker
    have hmem : (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1) ∈
        RoughForm.ker (planarOneForm U η₁ η₂) p := by
      rw [← hker]
      exact dualVectorField_mem_ker U ω₁ ω₂ p
    rw [mem_ker_planarOneForm_iff, ContinuousLinearEquiv.apply_symm_apply,
      dualVectorField_fst, dualVectorField_snd] at hmem
    linarith
  · intro hdet
    have hmem1 : (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1) ∈
        RoughForm.ker (planarOneForm U η₁ η₂) p := by
      rw [mem_ker_planarOneForm_iff, ContinuousLinearEquiv.apply_symm_apply,
        dualVectorField_fst, dualVectorField_snd]
      linarith
    have hmem2 : (openPlaneTangentEquiv p).symm (dualVectorField η₁ η₂ p.1) ∈
        RoughForm.ker (planarOneForm U ω₁ ω₂) p := by
      rw [mem_ker_planarOneForm_iff, ContinuousLinearEquiv.apply_symm_apply,
        dualVectorField_fst, dualVectorField_snd]
      linarith
    refine le_antisymm ?_ ?_
    · rw [ker_planarOneForm_eq_span_dualVectorField U ω₁ ω₂ hω, Submodule.span_le]
      rintro _ rfl
      exact hmem1
    · rw [ker_planarOneForm_eq_span_dualVectorField U η₁ η₂ hη, Submodule.span_le]
      rintro _ rfl
      exact hmem2

/-- For two nonvanishing `1`-forms at `p`, their kernels are complementary in `T_p U` if and only
if `ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0`. -/
theorem isCompl_ker_planarOneForm_iff_det_ne_zero (U : Opens (ℝ × ℝ))
    (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) {p : U}
    (hω : ω₁ p.1 ≠ 0 ∨ ω₂ p.1 ≠ 0) (hη : η₁ p.1 ≠ 0 ∨ η₂ p.1 ≠ 0) :
    IsCompl (RoughForm.ker (planarOneForm U ω₁ ω₂) p)
        (RoughForm.ker (planarOneForm U η₁ η₂) p) ↔
      ω₁ p.1 * η₂ p.1 - ω₂ p.1 * η₁ p.1 ≠ 0 := by
  constructor
  · intro hc hdet
    have hker := (ker_planarOneForm_eq_iff_det_eq_zero U ω₁ ω₂ η₁ η₂ hω hη).mpr hdet
    have hmem : (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1) ∈
        RoughForm.ker (planarOneForm U ω₁ ω₂) p ⊓
          RoughForm.ker (planarOneForm U η₁ η₂) p :=
      ⟨dualVectorField_mem_ker _ _ _ _, hker ▸ dualVectorField_mem_ker _ _ _ _⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hmem
    have hz : dualVectorField ω₁ ω₂ p.1 = (0 : ℝ × ℝ) := by
      simpa only [map_zero, ContinuousLinearEquiv.apply_symm_apply] using
        congrArg (openPlaneTangentEquiv p) hmem
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [dualVectorField_fst, dualVectorField_snd, neg_eq_zero, Prod.fst_zero,
      Prod.snd_zero] at h1 h2
    rcases hω with h | h <;> simp_all
  · intro hdet
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      ext v
      simp only [Submodule.mem_inf, mem_ker_planarOneForm_iff, Submodule.mem_bot]
      refine ⟨fun ⟨hv1, hv2⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
      apply (openPlaneTangentEquiv p).injective
      rw [map_zero]
      apply Prod.ext
      · have hmul : (ω₁ p.1 * η₂ p.1 - ω₂ p.1 * η₁ p.1) * (openPlaneTangentEquiv p v).1 = 0 := by
          linear_combination η₂ p.1 * hv1 - ω₂ p.1 * hv2
        exact (mul_eq_zero.mp hmul).resolve_left hdet
      · have hmul : (ω₁ p.1 * η₂ p.1 - ω₂ p.1 * η₁ p.1) * (openPlaneTangentEquiv p v).2 = 0 := by
          linear_combination -η₁ p.1 * hv1 + ω₁ p.1 * hv2
        exact (mul_eq_zero.mp hmul).resolve_left hdet
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      let w := openPlaneTangentEquiv p v
      set Δ : ℝ := ω₁ p.1 * η₂ p.1 - ω₂ p.1 * η₁ p.1
      have hΔ : Δ ≠ 0 := hdet
      let α := (η₁ p.1 * w.1 + η₂ p.1 * w.2) / Δ
      let β := (-ω₁ p.1 * w.1 - ω₂ p.1 * w.2) / Δ
      have hα : α • (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1) ∈
          RoughForm.ker (planarOneForm U ω₁ ω₂) p :=
        Submodule.smul_mem _ _ (dualVectorField_mem_ker _ _ _ _)
      have hβ : β • (openPlaneTangentEquiv p).symm (dualVectorField η₁ η₂ p.1) ∈
          RoughForm.ker (planarOneForm U η₁ η₂) p :=
        Submodule.smul_mem _ _ (dualVectorField_mem_ker _ _ _ _)
      have hsum : α • (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1) +
          β • (openPlaneTangentEquiv p).symm (dualVectorField η₁ η₂ p.1) = v := by
        apply (openPlaneTangentEquiv p).injective
        rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, dualVectorField_fst]
          dsimp [α, β, w]
          field_simp [hΔ]
          dsimp [Δ]
          ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, dualVectorField_snd]
          dsimp [α, β, w]
          field_simp [hΔ]
          dsimp [Δ]
          ring
      rw [← hsum]
      exact Submodule.add_mem_sup hα hβ

/-- The kernel distribution of a smooth nowhere-zero planar `1`-form `ω₁ dx + ω₂ dy` on `U` is a
smooth rank-`1` distribution on `U`. -/
theorem isContMDiffDistribution_ker_planarOneForm {U : Opens (ℝ × ℝ)} {ω₁ ω₂ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0) :
    IsContMDiffDistribution 𝓘(ℝ, ℝ × ℝ) ∞ 1 (RoughForm.ker (planarOneForm U ω₁ ω₂)) := by
  let X : Fin 1 → Π p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
    fun _ p ↦ (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1)
  refine IsDistributionFrameOn.isContMDiffDistribution (X := X)
    ⟨fun _ ↦ ?_, fun {p} _ ↦ ?_, fun {p} _ ↦ ?_⟩
  · rw [contMDiffOn_univ]
    intro p
    have hX : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : U ↦ dualVectorField ω₁ ω₂ q.1) p := by
      have hω1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : U ↦ ω₁ q.1) p :=
        ((h₁.contDiffAt (U.isOpen.mem_nhds p.2)).contMDiffAt).comp p
          contMDiff_subtype_val.contMDiffAt
      have hω2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun q : U ↦ ω₂ q.1) p :=
        ((h₂.contDiffAt (U.isOpen.mem_nhds p.2)).contMDiffAt).comp p
          contMDiff_subtype_val.contMDiffAt
      exact hω2.neg.prodMk_space hω1
    rw [contMDiffAt_section_iff]
    have heq : (fun q : U ↦ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) p
        ⟨q, X 0 q⟩).2) =ᶠ[𝓝 p] fun q : U ↦ dualVectorField ω₁ ω₂ q.1 := by
      let e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) p
      filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ p),
        symmL_trivializationAt_eventuallyEq p] with q hqU hsymm
      have hXsymm : X 0 q = e.symm q (dualVectorField ω₁ ω₂ q.1) := by
        dsimp [X]
        rw [← hsymm (dualVectorField ω₁ ω₂ q.1), e.symmL_apply (R := ℝ) hqU]
      rw [hXsymm]
      exact congrArg Prod.snd (e.apply_mk_symm hqU (dualVectorField ω₁ ω₂ q.1))
    exact hX.congr_of_eventuallyEq heq
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have hc' := congrArg (openPlaneTangentEquiv p) hc
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      map_smul, map_zero, X, ContinuousLinearEquiv.apply_symm_apply] at hc'
    have hX0 : dualVectorField ω₁ ω₂ p.1 ≠ (0 : ℝ × ℝ) := by
      intro hz
      have hfst := congrArg Prod.fst hz
      have hsnd := congrArg Prod.snd hz
      simp only [dualVectorField_fst, dualVectorField_snd, neg_eq_zero, Prod.fst_zero,
        Prod.snd_zero] at hfst hsnd
      rcases hne p.1 p.2 with h | h <;> simp_all
    exact (smul_eq_zero.mp hc').resolve_right hX0
  · have hsp : Set.range (fun i : Fin 1 ↦ X i p) =
        {(openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1)} := by
      ext v
      simp [X]
    rw [hsp, ← ker_planarOneForm_eq_span_dualVectorField U ω₁ ω₂ (hne p.1 p.2)]

/-- The rank-`1` foliation on `U ⊆ ℝ × ℝ` defined by a smooth nowhere-zero planar `1`-form
`ω₁ dx + ω₂ dy`. -/
def foliationOfPlanarOneForm (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ)
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0) :
    Foliation 𝓘(ℝ, ℝ × ℝ) ∞ U 1 :=
  foliationOfRankOne (n := ∞) (by norm_num : (1 : ℕ∞ω) ≤ ∞)
    (RoughForm.ker (planarOneForm U ω₁ ω₂))
    (isContMDiffDistribution_ker_planarOneForm h₁ h₂ hne)

@[simp, grind =]
theorem foliationOfPlanarOneForm_distribution (U : Opens (ℝ × ℝ)) (ω₁ ω₂ : ℝ × ℝ → ℝ)
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0) :
    (foliationOfPlanarOneForm U ω₁ ω₂ h₁ h₂ hne).distribution =
      RoughForm.ker (planarOneForm U ω₁ ω₂) :=
  rfl

/-- Two planar `1`-forms with identical kernel distributions induce the same foliation. -/
theorem foliationOfPlanarOneForm_eq_of_ker_eq {U : Opens (ℝ × ℝ)} {α₁ α₂ β₁ β₂ : ℝ × ℝ → ℝ}
    (hα₁ : ContDiffOn ℝ ∞ α₁ U) (hα₂ : ContDiffOn ℝ ∞ α₂ U)
    (hαne : ∀ p ∈ U, α₁ p ≠ 0 ∨ α₂ p ≠ 0)
    (hβ₁ : ContDiffOn ℝ ∞ β₁ U) (hβ₂ : ContDiffOn ℝ ∞ β₂ U)
    (hβne : ∀ p ∈ U, β₁ p ≠ 0 ∨ β₂ p ≠ 0)
    (hker : RoughForm.ker (planarOneForm U α₁ α₂) = RoughForm.ker (planarOneForm U β₁ β₂)) :
    foliationOfPlanarOneForm U α₁ α₂ hα₁ hα₂ hαne =
      foliationOfPlanarOneForm U β₁ β₂ hβ₁ hβ₂ hβne := by
  simp only [foliationOfPlanarOneForm, foliationOfRankOne]
  congr 1

/-- Smoothness on `U` of the coordinate evaluation of a smooth `1`-form against a constant vector
`v₀ : ℝ × ℝ`. -/
theorem contDiffOn_smoothForm_eval_const (U : Opens (ℝ × ℝ))
    (α : SmoothForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1) (v₀ : ℝ × ℝ) (f : ℝ × ℝ → ℝ)
    (hf : ∀ q : U, f q.1 = α.1 q ![(openPlaneTangentEquiv q).symm v₀]) :
    ContDiffOn ℝ ∞ f U := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  rw [← contMDiffAt_iff_contDiffAt]
  let p₀ : U := ⟨x, hx⟩
  change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ f p₀.1
  rw [← contMDiffAt_subtype_iff]
  have hs := ((SmoothForm.degreeOneEquiv α).contMDiff p₀)
  rw [contMDiffAt_hom_bundle] at hs
  have happ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
      (fun q : U ↦ ContinuousLinearMap.inCoordinates (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) ℝ
        (Trivial U ℝ) p₀ q p₀ q (SmoothForm.degreeOneEquiv α q) v₀) p₀ :=
    hs.2.clm_apply contMDiffAt_const
  refine happ.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)
      p₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ p₀),
    symmL_trivializationAt_eventuallyEq p₀] with q _hqU hsymm
  simp only [hf q, ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply, hsymm v₀,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Any smooth nowhere-zero `1`-form `α` on `U ⊆ ℝ × ℝ` defines a smooth rank-`1` foliation via
its kernel distribution `RoughForm.ker α.1`. -/
def foliationOfOneForm (U : Opens (ℝ × ℝ)) (α : SmoothForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1)
    (hne : ∀ p : U, α.1 p ≠ 0) : Foliation 𝓘(ℝ, ℝ × ℝ) ∞ U 1 := by
  classical
  let ω₁ : ℝ × ℝ → ℝ := fun q ↦
    if hq : q ∈ U then α.1 ⟨q, hq⟩ ![(openPlaneTangentEquiv ⟨q, hq⟩).symm (1, 0)] else 0
  let ω₂ : ℝ × ℝ → ℝ := fun q ↦
    if hq : q ∈ U then α.1 ⟨q, hq⟩ ![(openPlaneTangentEquiv ⟨q, hq⟩).symm (0, 1)] else 0
  have hωeq : α.1 = planarOneForm U ω₁ ω₂ := by
    funext p
    ext v
    have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
    rw [hv, planarOneForm_apply]
    have hv0 : v 0 =
        (openPlaneTangentEquiv p (v 0)).1 • (openPlaneTangentEquiv p).symm (1, 0) +
          (openPlaneTangentEquiv p (v 0)).2 • (openPlaneTangentEquiv p).symm (0, 1) := by
      apply (openPlaneTangentEquiv p).injective
      rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
      apply Prod.ext <;> simp
    have hmap : α.1 p ![v 0] =
        (openPlaneTangentEquiv p (v 0)).1 * α.1 p ![(openPlaneTangentEquiv p).symm (1, 0)] +
          (openPlaneTangentEquiv p (v 0)).2 * α.1 p ![(openPlaneTangentEquiv p).symm (0, 1)] := by
      rw [← SmoothForm.degreeOneEquiv_apply_apply_vec]
      conv_lhs => rw [hv0]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec]
    rw [hmap]
    simp only [ω₁, ω₂, dite_eq_left p.2]
    ring
  have hsmooth₁ : ContDiffOn ℝ ∞ ω₁ U :=
    contDiffOn_smoothForm_eval_const U α (1, 0) ω₁ (fun q ↦ dite_eq_left q.2)
  have hsmooth₂ : ContDiffOn ℝ ∞ ω₂ U :=
    contDiffOn_smoothForm_eval_const U α (0, 1) ω₂ (fun q ↦ dite_eq_left q.2)
  have hne' : ∀ q ∈ U, ω₁ q ≠ 0 ∨ ω₂ q ≠ 0 := by
    intro q hq
    by_contra! hboth
    apply hne ⟨q, hq⟩
    rw [hωeq, planarOneForm_eq_zero_iff]
    exact hboth
  exact foliationOfRankOne (n := ∞) (by norm_num : (1 : ℕ∞ω) ≤ ∞) (RoughForm.ker α.1)
    (by rw [hωeq]; exact isContMDiffDistribution_ker_planarOneForm hsmooth₁ hsmooth₂ hne')

end PlanarForms

/-! ### 3. Exact differential equations on open subsets of `ℝ × ℝ` -/

section ExactDiffEq

/-- A planar `1`-form `ω₁ dx + ω₂ dy` defines an **exact differential equation** on `U` when
`∂ω₁/∂y = ∂ω₂/∂x` everywhere on `U`. -/
def IsExactDiffEqOn (ω₁ ω₂ : ℝ × ℝ → ℝ) (U : Opens (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U, fderiv ℝ ω₁ p (0, 1) = fderiv ℝ ω₂ p (1, 0)

/-- Definitional unfolding of `IsExactDiffEqOn`. -/
theorem isExactDiffEqOn_def (ω₁ ω₂ : ℝ × ℝ → ℝ) (U : Opens (ℝ × ℝ)) :
    IsExactDiffEqOn ω₁ ω₂ U ↔ ∀ p ∈ U, fderiv ℝ ω₁ p (0, 1) = fderiv ℝ ω₂ p (1, 0) :=
  Iff.rfl

private theorem alternatingTwo_eq_zero_iff_basis {U : Opens (ℝ × ℝ)} {p : U}
    (A : TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℝ) :
    A = 0 ↔ A ![(openPlaneTangentEquiv p).symm (1, 0),
      (openPlaneTangentEquiv p).symm (0, 1)] = 0 := by
  let e₁ := (openPlaneTangentEquiv p).symm (1, 0)
  let e₂ := (openPlaneTangentEquiv p).symm (0, 1)
  have map_add_fst (x x' y : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      A ![x + x', y] = A ![x, y] + A ![x', y] := by
    have h1 : Function.update ![x, y] 0 (x + x') = ![x + x', y] :=
      funext fun i ↦ by fin_cases i <;> rfl
    have h2 : Function.update ![x, y] 0 x = ![x, y] :=
      funext fun i ↦ by fin_cases i <;> rfl
    have h3 : Function.update ![x, y] 0 x' = ![x', y] :=
      funext fun i ↦ by fin_cases i <;> rfl
    simpa only [h1, h2, h3] using A.map_update_add ![x, y] 0 x x'
  have map_add_snd (x y y' : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      A ![x, y + y'] = A ![x, y] + A ![x, y'] := by
    have h1 : Function.update ![x, y] 1 (y + y') = ![x, y + y'] :=
      funext fun i ↦ by fin_cases i <;> rfl
    have h2 : Function.update ![x, y] 1 y = ![x, y] :=
      funext fun i ↦ by fin_cases i <;> rfl
    have h3 : Function.update ![x, y] 1 y' = ![x, y'] :=
      funext fun i ↦ by fin_cases i <;> rfl
    simpa only [h1, h2, h3] using A.map_update_add ![x, y] 1 y y'
  have map_smul_fst (c : ℝ) (x y : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      A ![c • x, y] = c * A ![x, y] := by
    have h1 : Function.update ![x, y] 0 (c • x) = ![c • x, y] :=
      funext fun i ↦ by fin_cases i <;> rfl
    have h2 : Function.update ![x, y] 0 x = ![x, y] :=
      funext fun i ↦ by fin_cases i <;> rfl
    simpa only [h1, h2, smul_eq_mul] using A.map_update_smul ![x, y] 0 c x
  have map_smul_snd (c : ℝ) (x y : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      A ![x, c • y] = c * A ![x, y] := by
    have h1 : Function.update ![x, y] 1 (c • y) = ![x, c • y] :=
      funext fun i ↦ by fin_cases i <;> rfl
    have h2 : Function.update ![x, y] 1 y = ![x, y] :=
      funext fun i ↦ by fin_cases i <;> rfl
    simpa only [h1, h2, smul_eq_mul] using A.map_update_smul ![x, y] 1 c y
  constructor
  · intro h
    simp [h]
  · intro h
    ext v
    have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    have hv0 : v 0 = (openPlaneTangentEquiv p (v 0)).1 • e₁ +
        (openPlaneTangentEquiv p (v 0)).2 • e₂ := by
      apply (openPlaneTangentEquiv p).injective
      rw [map_add, map_smul, map_smul]
      simp only [e₁, e₂, ContinuousLinearEquiv.apply_symm_apply]
      apply Prod.ext <;> simp
    have hv1 : v 1 = (openPlaneTangentEquiv p (v 1)).1 • e₁ +
        (openPlaneTangentEquiv p (v 1)).2 • e₂ := by
      apply (openPlaneTangentEquiv p).injective
      rw [map_add, map_smul, map_smul]
      simp only [e₁, e₂, ContinuousLinearEquiv.apply_symm_apply]
      apply Prod.ext <;> simp
    have h11 : A ![e₁, e₁] = 0 :=
      A.map_eq_zero_of_eq (i := 0) (j := 1) ![e₁, e₁] rfl (by decide)
    have h22 : A ![e₂, e₂] = 0 :=
      A.map_eq_zero_of_eq (i := 0) (j := 1) ![e₂, e₂] rfl (by decide)
    have h21 : A ![e₂, e₁] = -A ![e₁, e₂] := by
      have hs := A.map_swap ![e₁, e₂] (i := 0) (j := 1) (by decide)
      simpa [Function.swap] using hs
    have h12 : A ![e₁, e₂] = 0 := h
    rw [hv, hv0, hv1]
    simp only [map_add_fst, map_add_snd, map_smul_fst, map_smul_snd, h11, h22, h21, h12]
    simp

private theorem mvfderiv_comp_subtype_val_symm {U : Opens (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : U}
    (hf : DifferentiableAt ℝ f p.1) (v : ℝ × ℝ) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ (Subtype.val : U → ℝ × ℝ)) p ((openPlaneTangentEquiv p).symm v) =
      fderiv ℝ f p.1 v := by
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hf
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)]
  have hm : mvfderiv 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) p ((openPlaneTangentEquiv p).symm v) =
      v := by
    rw [mvfderiv, ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
    change (openPlaneTangentEquiv p) ((openPlaneTangentEquiv p).symm v) = v
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  rw [hm]

/-- A smooth planar `1`-form `ω₁ dx + ω₂ dy` defines an exact differential equation on `U` if and
only if its exterior derivative vanishes everywhere on `U`. -/
theorem isExactDiffEqOn_iff_mextDeriv_eq_zero {U : Opens (ℝ × ℝ)} {ω₁ ω₂ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U) :
    IsExactDiffEqOn ω₁ ω₂ U ↔ ∀ p : U, mextDeriv (planarOneForm U ω₁ ω₂) p = 0 := by
  let α : SmoothForm 𝓘(ℝ, ℝ × ℝ) U ℝ 1 := smoothPlanarOneForm U ω₁ ω₂ h₁ h₂
  have hval (p : U) :
      mextDeriv (planarOneForm U ω₁ ω₂) p
          ![(openPlaneTangentEquiv p).symm (1, 0), (openPlaneTangentEquiv p).symm (0, 1)] =
        fderiv ℝ ω₂ p.1 (1, 0) - fderiv ℝ ω₁ p.1 (0, 1) := by
    let e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) p
    let V : Π y : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) y := fun y ↦ e.symm y (1, 0)
    let W : Π y : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) y := fun y ↦ e.symm y (0, 1)
    have hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
        (fun y ↦ (V y : TangentBundle 𝓘(ℝ, ℝ × ℝ) U)) p :=
      TangentBundle.mdifferentiableAt_trivializationAt_symm_apply p (1, 0)
    have hW : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
        (fun y ↦ (W y : TangentBundle 𝓘(ℝ, ℝ × ℝ) U)) p :=
      TangentBundle.mdifferentiableAt_trivializationAt_symm_apply p (0, 1)
    have hbr : VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) V W p = 0 :=
      TauCeti.Manifold.mlieBracket_symm_trivializationAt p (mem_extChartAt_source p) (1, 0) (0, 1)
    have hVeq : ∀ᶠ y in 𝓝 p, V y = (openPlaneTangentEquiv y).symm (1, 0) := by
      filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ p),
        symmL_trivializationAt_eventuallyEq p] with y hy hsymm
      dsimp only [V, e]
      rw [← hsymm (1, 0), Trivialization.symmL_apply (R := ℝ) _ hy]
    have hWeq : ∀ᶠ y in 𝓝 p, W y = (openPlaneTangentEquiv y).symm (0, 1) := by
      filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ p),
        symmL_trivializationAt_eventuallyEq p] with y hy hsymm
      dsimp only [W, e]
      rw [← hsymm (0, 1), Trivialization.symmL_apply (R := ℝ) _ hy]
    have hVp : V p = (openPlaneTangentEquiv p).symm (1, 0) := hVeq.self_of_nhds
    have hWp : W p = (openPlaneTangentEquiv p).symm (0, 1) := hWeq.self_of_nhds
    have hfW : (fun y : U ↦ planarOneForm U ω₁ ω₂ y ![W y]) =ᶠ[𝓝 p]
        (ω₂ ∘ (Subtype.val : U → ℝ × ℝ)) := by
      filter_upwards [hWeq] with y hy
      simp only [hy, planarOneForm_apply, ContinuousLinearEquiv.apply_symm_apply,
        Function.comp_apply]
      ring
    have hfV : (fun y : U ↦ planarOneForm U ω₁ ω₂ y ![V y]) =ᶠ[𝓝 p]
        (ω₁ ∘ (Subtype.val : U → ℝ × ℝ)) := by
      filter_upwards [hVeq] with y hy
      simp only [hy, planarOneForm_apply, ContinuousLinearEquiv.apply_symm_apply,
        Function.comp_apply]
      ring
    have hfm := SmoothForm.mextDeriv_apply_one (φ := α) hV hW
    simp only [α, coe_smoothPlanarOneForm, hVp, hWp, hbr] at hfm
    have hα0 : planarOneForm U ω₁ ω₂ p ![0] = 0 := by
      simp only [planarOneForm_apply, map_zero, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
    rw [hα0, sub_zero, hfW.mvfderiv_eq, hfV.mvfderiv_eq] at hfm
    have hd1 : DifferentiableAt ℝ ω₁ p.1 :=
      (h₁.contDiffAt (U.isOpen.mem_nhds p.2)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ ω₂ p.1 :=
      (h₂.contDiffAt (U.isOpen.mem_nhds p.2)).differentiableAt (by simp)
    rw [hfm, mvfderiv_comp_subtype_val_symm hd2 (1, 0),
      mvfderiv_comp_subtype_val_symm hd1 (0, 1)]
  constructor
  · intro hex p
    rw [alternatingTwo_eq_zero_iff_basis, hval p, hex p.1 p.2, sub_self]
  · intro h p hp
    have h0 := (alternatingTwo_eq_zero_iff_basis _).mp (h ⟨p, hp⟩)
    rw [hval ⟨p, hp⟩] at h0
    linarith

/-- A smooth planar `1`-form `smoothPlanarOneForm` is closed if and only if it defines an exact
differential equation on `U`. -/
theorem isClosed_smoothPlanarOneForm_iff {U : Opens (ℝ × ℝ)} {ω₁ ω₂ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U) :
    (smoothPlanarOneForm U ω₁ ω₂ h₁ h₂).IsClosed ↔ IsExactDiffEqOn ω₁ ω₂ U := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero, coe_smoothPlanarOneForm,
    isExactDiffEqOn_iff_mextDeriv_eq_zero h₁ h₂]

/-- By Poincaré's lemma, every smooth planar `1`-form satisfying `IsExactDiffEqOn ω₁ ω₂ U` admits
a local `C^∞` potential `G` near every point `p₀ ∈ U` satisfying `∂G/∂x = ω₁` and `∂G/∂y = ω₂`. -/
theorem exists_local_primitive_of_isExactDiffEqOn {U : Opens (ℝ × ℝ)} {ω₁ ω₂ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hexact : IsExactDiffEqOn ω₁ ω₂ U) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V ⊆ U ∧ p₀ ∈ V ∧
      ∃ G : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ G V ∧
        (∀ p ∈ V, fderiv ℝ G p (1, 0) = ω₁ p) ∧
        (∀ p ∈ V, fderiv ℝ G p (0, 1) = ω₂ p) := by
  classical
  have hclosed : mextDeriv (planarOneForm U ω₁ ω₂) = 0 :=
    funext fun p ↦ (isExactDiffEqOn_iff_mextDeriv_eq_zero h₁ h₂).mp hexact p
  obtain ⟨g, hg, W, hp₀W, hgW⟩ := exists_contMDiff_isPrimitiveOn (I := 𝓘(ℝ, ℝ × ℝ)) (M := U)
    (F := ℝ) le_top (isSmoothForm_planarOneForm h₁ h₂) hclosed ⟨p₀, hp₀⟩
  let V : Set (ℝ × ℝ) := Subtype.val '' W
  have hVopen : IsOpen V := U.isOpen.isOpenMap_subtype_val W hgW.isOpen
  have hVU : V ⊆ U := by
    rintro _ ⟨q, _, rfl⟩
    exact q.2
  have hp₀V : p₀ ∈ V := ⟨⟨p₀, hp₀⟩, hp₀W, rfl⟩
  let G : ℝ × ℝ → ℝ := fun q ↦ if hq : q ∈ U then g ⟨q, hq⟩ else 0
  have hGcomp : G ∘ (Subtype.val : U → ℝ × ℝ) = g :=
    funext fun q ↦ dite_eq_left q.2
  have hGsmooth : ContDiffOn ℝ ∞ G V := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    rw [← contMDiffAt_iff_contDiffAt]
    have hqU : q ∈ U := hVU hq
    change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ G (⟨q, hqU⟩ : U).1
    rw [← contMDiffAt_subtype_iff]
    change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (G ∘ Subtype.val) ⟨q, hqU⟩
    rw [hGcomp]
    exact hg ⟨q, hqU⟩
  have hGdiff (q : ℝ × ℝ) (hq : q ∈ V) : DifferentiableAt ℝ G q :=
    (hGsmooth.contDiffAt (hVopen.mem_nhds hq)).differentiableAt (by simp)
  have hderiv (q : ℝ × ℝ) (hq : q ∈ V) (v : ℝ × ℝ) :
      fderiv ℝ G q v =
        planarOneForm U ω₁ ω₂ ⟨q, hVU hq⟩ ![(openPlaneTangentEquiv ⟨q, hVU hq⟩).symm v] := by
    obtain ⟨q', hq'W, rfl⟩ := hq
    have hq' := hgW.mextDeriv_eq q' hq'W
    have hv := congrArg (fun α : TangentSpace 𝓘(ℝ, ℝ × ℝ) q' [⋀^Fin 1]→L[ℝ] ℝ ↦
      α ![(openPlaneTangentEquiv q').symm v]) hq'
    rw [mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply, ← hGcomp,
      mvfderiv_comp_subtype_val_symm (hGdiff q'.1 ⟨q', hq'W, rfl⟩) v] at hv
    have hqeq : (⟨q'.1, hVU ⟨q', hq'W, rfl⟩⟩ : U) = q' := Subtype.ext rfl
    rw [hqeq]
    exact hv
  refine ⟨V, hVopen, hVU, hp₀V, G, hGsmooth, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hderiv q hq (1, 0), planarOneForm_apply, ContinuousLinearEquiv.apply_symm_apply]
    ring
  · rw [hderiv q hq (0, 1), planarOneForm_apply, ContinuousLinearEquiv.apply_symm_apply]
    ring

/-- Along any level curve `γ(t)` of a potential `G` satisfying `∂G/∂x = ω₁` and `∂G/∂y = ω₂` on `U`,
the velocity vector `γ'(t)` lies in `ker(ω₁ dx + ω₂ dy)`. -/
theorem planarOneForm_apply_deriv_eq_zero_of_potential {U : Opens (ℝ × ℝ)}
    {ω₁ ω₂ G : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {c : ℝ} {t₀ : ℝ}
    (hGx : ∀ p ∈ U, fderiv ℝ G p (1, 0) = ω₁ p)
    (hGy : ∀ p ∈ U, fderiv ℝ G p (0, 1) = ω₂ p)
    (hGU : γ t₀ ∈ U) (hGdiff : DifferentiableAt ℝ G (γ t₀))
    (hγdiff : DifferentiableAt ℝ γ t₀)
    (hlevel : (fun t ↦ G (γ t)) =ᶠ[𝓝 t₀] fun _ ↦ c) :
    ω₁ (γ t₀) * (deriv γ t₀).1 + ω₂ (γ t₀) * (deriv γ t₀).2 = 0 := by
  have hcomp : HasDerivAt (fun t ↦ G (γ t)) (fderiv ℝ G (γ t₀) (deriv γ t₀)) t₀ :=
    hGdiff.hasFDerivAt.comp_hasDerivAt t₀ hγdiff.hasDerivAt
  have h0 : fderiv ℝ G (γ t₀) (deriv γ t₀) = 0 :=
    hcomp.unique ((hasDerivAt_const t₀ c).congr_of_eventuallyEq hlevel)
  have hsplit : deriv γ t₀ = (deriv γ t₀).1 • (1, 0) + (deriv γ t₀).2 • (0, 1) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hGx _ hGU, hGy _ hGU] at h0
  linarith

end ExactDiffEq

end Papers.arxiv_1304_5772.SingularTwoWeb
