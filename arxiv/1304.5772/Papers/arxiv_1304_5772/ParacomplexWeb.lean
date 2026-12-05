module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth Almost Paracomplex Structures and Planar `(1, 1)`-Tensor Fields

Smooth almost paracomplex structures on smooth manifolds (`SmoothAlmostParacomplexStructure`),
defined as smooth sections of the tangent endomorphism bundle `End(TM)` squaring to the identity,
together with their `±1` eigendistributions, uniqueness with prescribed complementary
eigenspaces, and explicit coordinate `(1, 1)`-tensor fields on open subsets of `ℝ × ℝ`.

## Main declarations

* `Papers.arxiv_1304_5772.SingularTwoWeb.SmoothAlmostParacomplexStructure`: smooth tangent
  endomorphism field with `F² = id`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.SmoothAlmostParacomplexStructure.posEigenSubmodule` and
  `Papers.arxiv_1304_5772.SingularTwoWeb.SmoothAlmostParacomplexStructure.negEigenSubmodule`: the
  `+1` and `-1` eigensubmodules in each tangent space, proved complementary
  (`isCompl_eigenSubmodules`).
* `Papers.arxiv_1304_5772.SingularTwoWeb.SmoothAlmostParacomplexStructure.eq_of_eigenSubmodules`:
  uniqueness of an involution realizing a given ordered splitting of the tangent space.
* `Papers.arxiv_1304_5772.SingularTwoWeb.no_paracomplex_of_non_disjoint`: non-existence of a
  linear involution acting as `+1` on `D₁` and `-1` on `D₂` whenever `D₁ ∩ D₂ ≠ ⊥`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.openPlaneTangentEquiv`: canonical identification of
  `TangentSpace 𝓘(ℝ, ℝ × ℝ) p` with `ℝ × ℝ` on planar open sets `U : Opens (ℝ × ℝ)`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.planarTensorMatrix` and
  `Papers.arxiv_1304_5772.SingularTwoWeb.planarTensorField`: coordinate `(1, 1)`-tensor fields on
  open subsets of `ℝ × ℝ` and their smoothness criterion.
* `Papers.arxiv_1304_5772.SingularTwoWeb.webParacomplexMatrix` and
  `Papers.arxiv_1304_5772.SingularTwoWeb.paracomplexOfPlanarCoeffs`: the explicit `(1, 1)`-tensor
  field associated to two planar `1`-forms off their determinant locus, its invariance under
  nonvanishing scalar rescaling of the forms, and sign flip on swapping them.

## Source correspondence

* `main.tex` (Sections 1–2): paracomplex structure `F` with
  `F² = I`, eigenspaces associated to `±1`, and the explicit coordinate matrix formula of Theorem 2.
-/

@[expose] public section

open Bundle TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1304_5772.SingularTwoWeb

/-! ### Smooth almost paracomplex structures on manifolds -/

section ManifoldParacomplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A smooth almost paracomplex structure on a smooth manifold `M` is a smooth section `F` of the
tangent endomorphism bundle `End(TM)` satisfying `F² = id` at every point. -/
structure SmoothAlmostParacomplexStructure (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth section of the tangent endomorphism bundle. -/
  toEndomorphism :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
  /-- The defining involutive identity `F² = id` on every tangent fiber. -/
  square_id : ∀ x, (toEndomorphism x).comp (toEndomorphism x) = ContinuousLinearMap.id ℝ _

namespace SmoothAlmostParacomplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Extensionality for `SmoothAlmostParacomplexStructure`: equality is determined by pointwise
action on tangent vectors. -/
@[ext]
theorem ext {F G : SmoothAlmostParacomplexStructure I M}
    (h : ∀ x (v : TangentSpace I x), F.toEndomorphism x v = G.toEndomorphism x v) : F = G := by
  rcases F with ⟨F, hF⟩
  rcases G with ⟨G, hG⟩
  congr 1
  ext x v
  exact h x v

/-- Application coercion `F x v` evaluating the endomorphism `F` at `x` on `v`. -/
instance : CoeFun (SmoothAlmostParacomplexStructure I M)
    fun _ ↦ (x : M) → TangentSpace I x → TangentSpace I x :=
  ⟨fun F x ↦ F.toEndomorphism x⟩

/-- Evaluation of the coercion equals evaluating `toEndomorphism`. -/
@[simp, grind =]
theorem coe_apply (F : SmoothAlmostParacomplexStructure I M) (x : M) (v : TangentSpace I x) :
    F x v = F.toEndomorphism x v :=
  rfl

/-- Applying `F x` twice returns the original tangent vector. -/
@[simp, grind =]
theorem apply_apply (F : SmoothAlmostParacomplexStructure I M) (x : M) (v : TangentSpace I x) :
    F x (F x v) = v := by
  have h := congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A v) (F.square_id x)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h

/-- The negative `-F` of a smooth almost paracomplex structure is again a smooth almost
paracomplex structure. -/
def neg (F : SmoothAlmostParacomplexStructure I M) : SmoothAlmostParacomplexStructure I M where
  toEndomorphism := -F.toEndomorphism
  square_id x := by
    ext v
    simp only [ContMDiffSection.coe_neg, Pi.neg_apply, ContinuousLinearMap.comp_apply,
      neg_apply, map_neg, neg_neg, ContinuousLinearMap.id_apply]
    exact F.apply_apply x v

@[simp, grind =]
theorem neg_apply (F : SmoothAlmostParacomplexStructure I M) (x : M) (v : TangentSpace I x) :
    F.neg x v = -(F x v) :=
  rfl

/-- The `+1`-eigensubmodule `ker (F x - id)` in the tangent space at `x`. -/
def posEigenSubmodule (F : SmoothAlmostParacomplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker ((F.toEndomorphism x).toLinearMap - LinearMap.id)

/-- Definitional unfolding of `posEigenSubmodule`. -/
theorem posEigenSubmodule_def (F : SmoothAlmostParacomplexStructure I M) (x : M) :
    F.posEigenSubmodule x = LinearMap.ker ((F.toEndomorphism x).toLinearMap - LinearMap.id) :=
  rfl

/-- Characterization of membership in `posEigenSubmodule`. -/
@[simp, grind =]
theorem mem_posEigenSubmodule_iff (F : SmoothAlmostParacomplexStructure I M) (x : M)
    (v : TangentSpace I x) : v ∈ F.posEigenSubmodule x ↔ F x v = v := by
  rw [posEigenSubmodule_def, LinearMap.mem_ker, LinearMap.sub_apply,
    ContinuousLinearMap.coe_coe, LinearMap.id_apply, sub_eq_zero, coe_apply]

/-- The `-1`-eigensubmodule `ker (F x + id)` in the tangent space at `x`. -/
def negEigenSubmodule (F : SmoothAlmostParacomplexStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker ((F.toEndomorphism x).toLinearMap + LinearMap.id)

/-- Definitional unfolding of `negEigenSubmodule`. -/
theorem negEigenSubmodule_def (F : SmoothAlmostParacomplexStructure I M) (x : M) :
    F.negEigenSubmodule x = LinearMap.ker ((F.toEndomorphism x).toLinearMap + LinearMap.id) :=
  rfl

/-- Characterization of membership in `negEigenSubmodule`. -/
@[simp, grind =]
theorem mem_negEigenSubmodule_iff (F : SmoothAlmostParacomplexStructure I M) (x : M)
    (v : TangentSpace I x) : v ∈ F.negEigenSubmodule x ↔ F x v = -v := by
  rw [negEigenSubmodule_def, LinearMap.mem_ker, LinearMap.add_apply,
    ContinuousLinearMap.coe_coe, LinearMap.id_apply, add_eq_zero_iff_eq_neg, coe_apply]

/-- The `+1` and `-1` eigensubmodules of `-F` swap those of `F`. -/
@[simp]
theorem posEigenSubmodule_neg (F : SmoothAlmostParacomplexStructure I M) (x : M) :
    F.neg.posEigenSubmodule x = F.negEigenSubmodule x := by
  ext v
  simp [neg_eq_iff_eq_neg, eq_comm]

/-- The `-1` eigensubmodule of `-F` equals the `+1` eigensubmodule of `F`. -/
@[simp]
theorem negEigenSubmodule_neg (F : SmoothAlmostParacomplexStructure I M) (x : M) :
    F.neg.negEigenSubmodule x = F.posEigenSubmodule x := by
  ext v
  simp [eq_comm]

/-- At every point `x`, the `+1` and `-1` eigenspaces of `F` are complementary in
`TangentSpace I x`. -/
theorem isCompl_eigenSubmodules (F : SmoothAlmostParacomplexStructure I M) (x : M) :
    IsCompl (F.posEigenSubmodule x) (F.negEigenSubmodule x) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, mem_posEigenSubmodule_iff, mem_negEigenSubmodule_iff,
      Submodule.mem_bot]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hv : v = -v := h1.symm.trans h2
    have hv2 : (2 : ℝ) • v = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact hv
    exact (smul_eq_zero_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)).mp hv2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    let vPos : TangentSpace I x := (2 : ℝ)⁻¹ • (v + F x v)
    let vNeg : TangentSpace I x := (2 : ℝ)⁻¹ • (v - F x v)
    have hvPos : vPos ∈ F.posEigenSubmodule x := by
      rw [mem_posEigenSubmodule_iff]
      simp only [vPos, coe_apply, map_smul, map_add]
      have hsq : F.toEndomorphism x (F.toEndomorphism x v) = v := F.apply_apply x v
      rw [hsq, add_comm]
    have hvNeg : vNeg ∈ F.negEigenSubmodule x := by
      rw [mem_negEigenSubmodule_iff]
      simp only [vNeg, coe_apply, map_smul, map_sub]
      have hsq : F.toEndomorphism x (F.toEndomorphism x v) = v := F.apply_apply x v
      rw [hsq, ← smul_neg, neg_sub]
    have hv : vPos + vNeg = v := by
      simp only [vPos, vNeg, ← smul_add]
      rw [show (v + F x v) + (v - F x v) = (2 : ℝ) • v by rw [two_smul]; abel,
        smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
    rw [← hv]
    exact Submodule.add_mem_sup hvPos hvNeg

/-- A smooth almost paracomplex structure is uniquely determined by its `+1` and `-1`
eigendistributions. -/
theorem eq_of_eigenSubmodules {F G : SmoothAlmostParacomplexStructure I M}
    (hPos : ∀ x, F.posEigenSubmodule x = G.posEigenSubmodule x)
    (hNeg : ∀ x, F.negEigenSubmodule x = G.negEigenSubmodule x) : F = G := by
  ext x v
  have hv := (F.isCompl_eigenSubmodules x).codisjoint
  rw [codisjoint_iff, eq_top_iff] at hv
  have hvmem : v ∈ F.posEigenSubmodule x ⊔ F.negEigenSubmodule x := hv Submodule.mem_top
  obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hvmem
  rw [← hsum]
  have huF := (F.mem_posEigenSubmodule_iff x u).mp hu
  have huG := (G.mem_posEigenSubmodule_iff x u).mp (hPos x ▸ hu)
  have hwF := (F.mem_negEigenSubmodule_iff x w).mp hw
  have hwG := (G.mem_negEigenSubmodule_iff x w).mp (hNeg x ▸ hw)
  simp only [coe_apply, map_add] at huF huG hwF hwG ⊢
  rw [huF, hwF, huG, hwG]

end SmoothAlmostParacomplexStructure

/-- No linear operator on a real vector space can act as `+id` on `S₁` and `-id` on `S₂` if
`S₁` and `S₂` share a nonzero vector. In particular, a paracomplex structure cannot be defined at
any point of the polar curve. -/
theorem no_paracomplex_of_non_disjoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S₁ S₂ : Submodule ℝ V} {v : V} (hv0 : v ≠ 0) (hv₁ : v ∈ S₁) (hv₂ : v ∈ S₂) :
    ¬ ∃ T : V →ₗ[ℝ] V, (∀ u ∈ S₁, T u = u) ∧ (∀ u ∈ S₂, T u = -u) := by
  rintro ⟨T, h₁, h₂⟩
  have heq : v = -v := (h₁ v hv₁).symm.trans (h₂ v hv₂)
  have hv2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr heq
  exact hv0 ((smul_eq_zero_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)).mp hv2)

end ManifoldParacomplex

/-! ### Coordinate `(1, 1)`-tensor fields on open subsets of `ℝ × ℝ` -/

section PlanarTensors

/-- Canonical continuous linear equivalence identifying the tangent space at a point `p` of an
open planar subset `U : Opens (ℝ × ℝ)` with `ℝ × ℝ`. -/
def openPlaneTangentEquiv {U : Opens (ℝ × ℝ)} (p : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p ≃L[ℝ] ℝ × ℝ :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv p).trans (NormedSpace.fromTangentSpace (p : ℝ × ℝ))

/-- Near `x : U`, the inverse tangent-bundle trivialization on `U` agrees with
`(openPlaneTangentEquiv y).symm`. -/
theorem symmL_trivializationAt_eventuallyEq {U : Opens (ℝ × ℝ)} (x : U) :
    ∀ᶠ y in nhds x, ∀ v : ℝ × ℝ,
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) x).symmL ℝ y v =
        (openPlaneTangentEquiv y).symm v := by
  filter_upwards [
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, ℝ × ℝ)) x] with y hy v
  have hs := hy v
  rw [TangentBundle.symmL_model_space] at hs
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) y).injective
  refine hs.trans ?_
  rw [openPlaneTangentEquiv, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The continuous linear endomorphism of `ℝ × ℝ` represented by the `2 × 2` matrix
`[[a, b], [c, d]]` in the standard basis. -/
def planarTensorMatrix (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional unfolding of `planarTensorMatrix`. -/
theorem planarTensorMatrix_def (a b c d : ℝ) :
    planarTensorMatrix a b c d =
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
  rfl

/-- Pointwise evaluation of `planarTensorMatrix`. -/
@[simp, grind =]
theorem planarTensorMatrix_apply (a b c d : ℝ) (v : ℝ × ℝ) :
    planarTensorMatrix a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  simp [planarTensorMatrix, smul_eq_mul]

/-- The `(1, 1)`-tensor field on an open planar domain `U` with matrix entries `a, b, c, d`. -/
def planarTensorField (U : Opens (ℝ × ℝ)) (a b c d : ℝ × ℝ → ℝ) :
    (p : U) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  fun p ↦
    (openPlaneTangentEquiv p).symm.toContinuousLinearMap ∘L
      planarTensorMatrix (a p.1) (b p.1) (c p.1) (d p.1) ∘L
      (openPlaneTangentEquiv p).toContinuousLinearMap

/-- Definitional unfolding of `planarTensorField`. -/
theorem planarTensorField_def (U : Opens (ℝ × ℝ)) (a b c d : ℝ × ℝ → ℝ) (p : U) :
    planarTensorField U a b c d p =
      (openPlaneTangentEquiv p).symm.toContinuousLinearMap ∘L
        planarTensorMatrix (a p.1) (b p.1) (c p.1) (d p.1) ∘L
        (openPlaneTangentEquiv p).toContinuousLinearMap :=
  rfl

/-- Pointwise evaluation of `planarTensorField` read via `openPlaneTangentEquiv`. -/
@[simp, grind =]
theorem openPlaneTangentEquiv_planarTensorField (U : Opens (ℝ × ℝ)) (a b c d : ℝ × ℝ → ℝ)
    (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    openPlaneTangentEquiv p (planarTensorField U a b c d p v) =
      planarTensorMatrix (a p.1) (b p.1) (c p.1) (d p.1) (openPlaneTangentEquiv p v) := by
  simp [planarTensorField]

/-- Pointwise evaluation of `planarTensorField` on `(openPlaneTangentEquiv p).symm v`. -/
@[simp]
theorem planarTensorField_symm_apply (U : Opens (ℝ × ℝ)) (a b c d : ℝ × ℝ → ℝ)
    (p : U) (v : ℝ × ℝ) :
    planarTensorField U a b c d p ((openPlaneTangentEquiv p).symm v) =
      (openPlaneTangentEquiv p).symm (planarTensorMatrix (a p.1) (b p.1) (c p.1) (d p.1) v) := by
  simp [planarTensorField]

/-- Smoothness of the ambient matrix-valued map `(a, b, c, d) ↦ planarTensorMatrix a b c d`
on a set where all four coefficient functions are `C^∞`. -/
theorem contDiffOn_planarTensorMatrix {s : Set (ℝ × ℝ)} {a b c d : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s)
    (hc : ContDiffOn ℝ ∞ c s) (hd : ContDiffOn ℝ ∞ d s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ planarTensorMatrix (a p) (b p) (c p) (d p)) s := by
  let L₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let inl : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  let inr : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have heq : (fun p : ℝ × ℝ ↦ planarTensorMatrix (a p) (b p) (c p) (d p)) =
      fun p ↦ inl.comp (a p • L₁ + b p • L₂) + inr.comp (c p • L₁ + d p • L₂) := by
    funext p
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext <;> simp [inl, inr, L₁, L₂, smul_eq_mul]
  rw [heq]
  have h1 : ContDiffOn ℝ ∞ (fun p ↦ a p • L₁ + b p • L₂) s :=
    (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)
  have h2 : ContDiffOn ℝ ∞ (fun p ↦ c p • L₁ + d p • L₂) s :=
    (hc.smul contDiffOn_const).add (hd.smul contDiffOn_const)
  let compL := ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ (ℝ × ℝ)
  exact ((compL.contDiff.comp_contDiffOn contDiffOn_const).clm_apply h1).add
    ((compL.contDiff.comp_contDiffOn contDiffOn_const).clm_apply h2)

/-- The coordinate `(1, 1)`-tensor field of smooth entries on `U` is a smooth section of the
tangent endomorphism bundle of `U`. -/
theorem contMDiff_planarTensorField {U : Opens (ℝ × ℝ)} {a b c d : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) ∞
      (fun p : U ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p (planarTensorField U a b c d p)) := by
  intro x
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have hmat : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ planarTensorMatrix (a q) (b q) (c q) (d q)) U :=
    contDiffOn_planarTensorMatrix ha hb hc hd
  have hsub : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∞
      (fun y : U ↦ planarTensorMatrix (a y.1) (b y.1) (c y.1) (d y.1)) x :=
    (hmat.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt.comp x
      (contMDiff_subtype_val.contMDiffAt)
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [
    (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) x),
    symmL_trivializationAt_eventuallyEq x] with y hyU hsymm
  apply ContinuousLinearMap.ext
  intro v
  have hclm : ∀ u : ℝ × ℝ,
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) x).continuousLinearMapAt
        ℝ y ((openPlaneTangentEquiv y).symm u) = u := fun u ↦ by
    calc (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) x).continuousLinearMapAt
          ℝ y ((openPlaneTangentEquiv y).symm u)
        = (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)
            x).continuousLinearMapAt ℝ y
            ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _) x).symmL ℝ y u) := by
          rw [hsymm u]
      _ = u :=
          (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : U → Type _)
            x).continuousLinearMapAt_symmL hyU u
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply, hsymm v,
    planarTensorField_symm_apply, hclm]

/-- The coordinate `(1, 1)`-matrix endomorphism associated to planar `1`-forms `ω₁ dx + ω₂ dy`
and `η₁ dx + η₂ dy` at a point `p`:
`(-ω₂ η₁ + ω₁ η₂)⁻¹ • [[-η₁ ω₂ - ω₁ η₂, -2 ω₂ η₂], [2 ω₁ η₁, η₂ ω₁ + ω₂ η₁]]`. -/
def webParacomplexMatrix (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let det := -ω₂ p * η₁ p + ω₁ p * η₂ p
  planarTensorMatrix
    ((-η₁ p * ω₂ p - ω₁ p * η₂ p) / det)
    ((-2 * ω₂ p * η₂ p) / det)
    ((2 * ω₁ p * η₁ p) / det)
    ((η₂ p * ω₁ p + ω₂ p * η₁ p) / det)

/-- Definitional unfolding of `webParacomplexMatrix`. -/
theorem webParacomplexMatrix_def (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    webParacomplexMatrix ω₁ ω₂ η₁ η₂ p =
      let det := -ω₂ p * η₁ p + ω₁ p * η₂ p
      planarTensorMatrix
        ((-η₁ p * ω₂ p - ω₁ p * η₂ p) / det)
        ((-2 * ω₂ p * η₂ p) / det)
        ((2 * ω₁ p * η₁ p) / det)
        ((η₂ p * ω₁ p + ω₂ p * η₁ p) / det) :=
  rfl

/-- Pointwise evaluation of `webParacomplexMatrix`. -/
@[simp, grind =]
theorem webParacomplexMatrix_apply (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) (p v : ℝ × ℝ) :
    webParacomplexMatrix ω₁ ω₂ η₁ η₂ p v =
      (let det := -ω₂ p * η₁ p + ω₁ p * η₂ p
       (((-η₁ p * ω₂ p - ω₁ p * η₂ p) / det) * v.1 + ((-2 * ω₂ p * η₂ p) / det) * v.2,
        ((2 * ω₁ p * η₁ p) / det) * v.1 + ((η₂ p * ω₁ p + ω₂ p * η₁ p) / det) * v.2)) :=
  planarTensorMatrix_apply _ _ _ _ v

/-- Whenever `ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0`, `webParacomplexMatrix` squares to the identity. -/
theorem webParacomplexMatrix_sq (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hdet : ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0) :
    (webParacomplexMatrix ω₁ ω₂ η₁ η₂ p).comp (webParacomplexMatrix ω₁ ω₂ η₁ η₂ p) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    webParacomplexMatrix_apply, webParacomplexMatrix_apply]
  set d : ℝ := -ω₂ p * η₁ p + ω₁ p * η₂ p
  have hd : d ≠ 0 := by intro h; apply hdet; dsimp [d] at h; linear_combination h
  apply Prod.ext <;> dsimp only <;> field_simp [hd] <;> dsimp [d] <;> ring

/-- On the kernel generator `(-ω₂ p, ω₁ p)` of `ω`, `webParacomplexMatrix` acts as `+1`. -/
theorem webParacomplexMatrix_apply_dual_omega (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hdet : ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0) :
    webParacomplexMatrix ω₁ ω₂ η₁ η₂ p (-ω₂ p, ω₁ p) = (-ω₂ p, ω₁ p) := by
  rw [webParacomplexMatrix_apply]
  set d : ℝ := -ω₂ p * η₁ p + ω₁ p * η₂ p
  have hd : d ≠ 0 := by intro h; apply hdet; dsimp [d] at h; linear_combination h
  apply Prod.ext <;> dsimp only <;> field_simp [hd] <;> dsimp [d] <;> ring

/-- On the kernel generator `(-η₂ p, η₁ p)` of `η`, `webParacomplexMatrix` acts as `-1`. -/
theorem webParacomplexMatrix_apply_dual_eta (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hdet : ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0) :
    webParacomplexMatrix ω₁ ω₂ η₁ η₂ p (-η₂ p, η₁ p) = -(-η₂ p, η₁ p) := by
  rw [webParacomplexMatrix_apply]
  set d : ℝ := -ω₂ p * η₁ p + ω₁ p * η₂ p
  have hd : d ≠ 0 := by intro h; apply hdet; dsimp [d] at h; linear_combination h
  apply Prod.ext <;> dsimp only <;> simp only [Prod.fst_neg, Prod.snd_neg] <;>
    field_simp [hd] <;> dsimp [d] <;> ring

/-- Gauge invariance of `webParacomplexMatrix`: multiplying `ω` and `η` by nonvanishing scalar
functions `f` and `g` leaves `webParacomplexMatrix` invariant. -/
theorem webParacomplexMatrix_smul (f g ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hf : f p ≠ 0) (hg : g p ≠ 0) :
    webParacomplexMatrix (fun q ↦ f q * ω₁ q) (fun q ↦ f q * ω₂ q)
        (fun q ↦ g q * η₁ q) (fun q ↦ g q * η₂ q) p =
      webParacomplexMatrix ω₁ ω₂ η₁ η₂ p := by
  have hfg : f p * g p ≠ 0 := mul_ne_zero hf hg
  apply ContinuousLinearMap.ext
  intro v
  rw [webParacomplexMatrix_apply, webParacomplexMatrix_apply]
  set d : ℝ := -ω₂ p * η₁ p + ω₁ p * η₂ p
  set d' : ℝ := -(f p * ω₂ p) * (g p * η₁ p) + (f p * ω₁ p) * (g p * η₂ p)
  by_cases hd : d = 0
  · have hd' : d' = 0 := by dsimp [d, d'] at hd ⊢; linear_combination (f p * g p) * hd
    apply Prod.ext <;> dsimp only <;> rw [hd, hd'] <;> simp only [div_zero, zero_mul, add_zero]
  · have hd' : d' ≠ 0 := by
      intro h
      apply hd
      have hmul : (f p * g p) * d = 0 := by dsimp [d, d'] at h ⊢; linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left hfg
    apply Prod.ext <;> dsimp only <;> field_simp [hd, hd'] <;> dsimp [d, d'] <;> ring

/-- Swapping `ω` and `η` negates `webParacomplexMatrix`. -/
theorem webParacomplexMatrix_swap (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    webParacomplexMatrix η₁ η₂ ω₁ ω₂ p = -webParacomplexMatrix ω₁ ω₂ η₁ η₂ p := by
  apply ContinuousLinearMap.ext
  intro v
  rw [webParacomplexMatrix_apply, neg_apply, webParacomplexMatrix_apply]
  set d : ℝ := -ω₂ p * η₁ p + ω₁ p * η₂ p
  set d' : ℝ := -η₂ p * ω₁ p + η₁ p * ω₂ p
  by_cases hd : d = 0
  · have hd' : d' = 0 := by dsimp [d, d'] at hd ⊢; linear_combination -hd
    apply Prod.ext <;> dsimp only <;> rw [hd, hd'] <;>
      simp only [Prod.fst_neg, Prod.snd_neg, div_zero, zero_mul, add_zero, neg_zero]
  · have hd' : d' ≠ 0 := fun h ↦ hd (by dsimp [d, d'] at h ⊢; linear_combination -h)
    apply Prod.ext <;> dsimp only <;> simp only [Prod.fst_neg, Prod.snd_neg] <;>
      field_simp [hd, hd'] <;> dsimp [d, d'] <;> ring

/-- Smoothness of the paracomplex `(1, 1)`-endomorphism field associated to `ω` and `η` on any
open planar set `U` where `ω₁ η₂ - ω₂ η₁ ≠ 0`. -/
theorem contMDiff_webParacomplexField (U : Opens (ℝ × ℝ)) (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hdet : ∀ p ∈ U, ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) ∞
      (fun p : U ↦ TotalSpace.mk' ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p
        (planarTensorField U
          (fun p ↦ (-η₁ p * ω₂ p - ω₁ p * η₂ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
          (fun p ↦ (-2 * ω₂ p * η₂ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
          (fun p ↦ (2 * ω₁ p * η₁ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
          (fun p ↦ (η₂ p * ω₁ p + ω₂ p * η₁ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p)) p)) := by
  let det : ℝ × ℝ → ℝ := fun p ↦ -ω₂ p * η₁ p + ω₁ p * η₂ p
  have hdet' : ∀ p ∈ (U : Set (ℝ × ℝ)), det p ≠ 0 := fun p hp h0 ↦ by
    apply hdet p hp
    dsimp [det] at h0
    linear_combination h0
  have hdetSmooth : ContDiffOn ℝ ∞ det U := (hω₂.neg.mul hη₁).add (hω₁.mul hη₂)
  have h11 : ContDiffOn ℝ ∞ (fun p ↦ (-η₁ p * ω₂ p - ω₁ p * η₂ p) / det p) U :=
    ((hη₁.neg.mul hω₂).sub (hω₁.mul hη₂)).div hdetSmooth hdet'
  have h12 : ContDiffOn ℝ ∞ (fun p ↦ (-2 * ω₂ p * η₂ p) / det p) U :=
    (((contDiffOn_const (c := (-2 : ℝ))).mul hω₂).mul hη₂).div hdetSmooth hdet'
  have h21 : ContDiffOn ℝ ∞ (fun p ↦ (2 * ω₁ p * η₁ p) / det p) U :=
    (((contDiffOn_const (c := (2 : ℝ))).mul hω₁).mul hη₁).div hdetSmooth hdet'
  have h22 : ContDiffOn ℝ ∞ (fun p ↦ (η₂ p * ω₁ p + ω₂ p * η₁ p) / det p) U :=
    ((hη₂.mul hω₁).add (hω₂.mul hη₁)).div hdetSmooth hdet'
  exact contMDiff_planarTensorField h11 h12 h21 h22

/-- Smooth section of `End(TU)` with coordinate entries `a, b, c, d` that are `C^∞` on `U`. -/
def planarTensorSection (U : Opens (ℝ × ℝ)) (a b c d : ℝ × ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U) :
    ContMDiffSection 𝓘(ℝ, ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∞
      (fun p : U ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
  ⟨planarTensorField U a b c d, contMDiff_planarTensorField ha hb hc hd⟩

@[simp]
theorem openPlaneTangentEquiv_planarTensorSection (U : Opens (ℝ × ℝ)) (a b c d : ℝ × ℝ → ℝ)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hc : ContDiffOn ℝ ∞ c U) (hd : ContDiffOn ℝ ∞ d U)
    (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    openPlaneTangentEquiv p (planarTensorSection U a b c d ha hb hc hd p v) =
      planarTensorMatrix (a p.1) (b p.1) (c p.1) (d p.1) (openPlaneTangentEquiv p v) :=
  openPlaneTangentEquiv_planarTensorField U a b c d p v

/-- The smooth section of `End(TU)` realizing `webParacomplexMatrix` on `U`. -/
def webParacomplexSection (U : Opens (ℝ × ℝ)) (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hdet : ∀ p ∈ U, ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0) :
    ContMDiffSection 𝓘(ℝ, ℝ × ℝ) ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ∞
      (fun p : U ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
  ⟨planarTensorField U
    (fun p ↦ (-η₁ p * ω₂ p - ω₁ p * η₂ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
    (fun p ↦ (-2 * ω₂ p * η₂ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
    (fun p ↦ (2 * ω₁ p * η₁ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
    (fun p ↦ (η₂ p * ω₁ p + ω₂ p * η₁ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p)),
    contMDiff_webParacomplexField U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet⟩

@[simp]
theorem openPlaneTangentEquiv_webParacomplexSection (U : Opens (ℝ × ℝ))
    (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hdet : ∀ p ∈ U, ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0)
    (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    openPlaneTangentEquiv p
        (webParacomplexSection U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet p v) =
      webParacomplexMatrix ω₁ ω₂ η₁ η₂ p.1 (openPlaneTangentEquiv p v) := by
  change openPlaneTangentEquiv p (planarTensorField U
    (fun p ↦ (-η₁ p * ω₂ p - ω₁ p * η₂ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
    (fun p ↦ (-2 * ω₂ p * η₂ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
    (fun p ↦ (2 * ω₁ p * η₁ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
    (fun p ↦ (η₂ p * ω₁ p + ω₂ p * η₁ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p)) p v) =
    webParacomplexMatrix ω₁ ω₂ η₁ η₂ p.1 (openPlaneTangentEquiv p v)
  rw [openPlaneTangentEquiv_planarTensorField, webParacomplexMatrix_def]

/-- The smooth almost paracomplex structure on an open planar set `U` where `ω₁ η₂ - ω₂ η₁ ≠ 0`
and all four coefficients are `C^∞`. -/
def paracomplexOfPlanarCoeffs (U : Opens (ℝ × ℝ)) (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hdet : ∀ p ∈ U, ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0) :
    SmoothAlmostParacomplexStructure 𝓘(ℝ, ℝ × ℝ) U where
  toEndomorphism := webParacomplexSection U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet
  square_id p := by
    apply ContinuousLinearMap.ext
    intro v
    apply (openPlaneTangentEquiv p).injective
    have hsq := congrArg (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ A (openPlaneTangentEquiv p v))
      (webParacomplexMatrix_sq ω₁ ω₂ η₁ η₂ (hdet p.1 p.2))
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      openPlaneTangentEquiv_webParacomplexSection] using hsq

@[simp, grind =]
theorem openPlaneTangentEquiv_paracomplexOfPlanarCoeffs (U : Opens (ℝ × ℝ))
    (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hdet : ∀ p ∈ U, ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0)
    (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    openPlaneTangentEquiv p
        (paracomplexOfPlanarCoeffs U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet p v) =
      webParacomplexMatrix ω₁ ω₂ η₁ η₂ p.1 (openPlaneTangentEquiv p v) :=
  openPlaneTangentEquiv_webParacomplexSection U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet p v

end PlanarTensors

end Papers.arxiv_1304_5772.SingularTwoWeb
