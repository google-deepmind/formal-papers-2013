/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "Weakly convex biharmonic
   hypersurfaces in nonpositive curvature space forms are minimal", arXiv:1305.7198,
   https://arxiv.org/abs/1305.7198v2, DOI: https://doi.org/10.1007/s00025-013-0328-4. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1305_7198.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Biharmonic Equations and Bochner Identities in Constant-Curvature Space Forms

Formalizes the constant-curvature tangential--normal biharmonicity system of Yong Luo
(`arXiv:1305.7198`, Section 1 `equ3`, and Section 3 `equ1`, `equ2`, `equ4`, `equ5`),
deducing the Codazzi trace identity for the shape-operator divergence of the mean curvature vector
field and proving the two Bochner identities for `laplaceBeltrami I (fun y ↦ ‖V y‖ ^ 2)` along
normal and pullback connections.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
open PaperLib.Geometry.Riemannian
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_1305_7198

section SpaceFormEquations

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-! ### 1. Bilinear traces, local parallel orthonormal frames, and ambient curvature terms -/

private lemma sum_bilin_eq_sum_bilin {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] (B : U →ₗ[ℝ] U →ₗ[ℝ] W)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ U) (b₂ : OrthonormalBasis ι₂ ℝ U) :
    ∑ i, B (b₁ i) (b₁ i) = ∑ j, B (b₂ j) (b₂ j) := by
  classical
  have hexp : ∀ i, B (b₁ i) (b₁ i) =
      ∑ j, ∑ k, (inner ℝ (b₂ j) (b₁ i) * inner ℝ (b₂ k) (b₁ i)) • B (b₂ j) (b₂ k) := by
    intro i
    have hrep : b₁ i = ∑ j, inner ℝ (b₂ j) (b₁ i) • b₂ j := (b₂.sum_repr' (b₁ i)).symm
    have h1 : B (b₁ i) = ∑ j, inner ℝ (b₂ j) (b₁ i) • B (b₂ j) := by
      conv_lhs => rw [hrep, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_smul B _ _
    rw [h1, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply]
    have h2 : B (b₂ j) (b₁ i) = ∑ k, inner ℝ (b₂ k) (b₁ i) • B (b₂ j) (b₂ k) := by
      conv_lhs => rw [hrep, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul (B (b₂ j)) _ _
    rw [h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k, (∑ i, (inner ℝ (b₂ j) (b₁ i) * inner ℝ (b₂ k) (b₁ i)) • B (b₂ j) (b₂ k)) =
      if j = k then B (b₂ j) (b₂ k) else 0 := by
    intro k
    rw [← Finset.sum_smul]
    have hsum : ∑ i, inner ℝ (b₂ j) (b₁ i) * inner ℝ (b₂ k) (b₁ i) =
        inner ℝ (b₂ j) (b₂ k) := by
      simpa only [real_inner_comm (b₂ k)] using b₁.sum_inner_mul_inner (b₂ j) (b₂ k)
    rw [hsum, orthonormal_iff_ite.mp b₂.orthonormal j k]
    split_ifs with h <;> simp [h]
  simp_rw [hinner]
  simp

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space N] in
private lemma normalCovDeriv_finsetSum {K : Type*} [FunLike K M N] [ContinuousMapClass K M N]
    (φ : K) {ι : Type*} (s : Finset ι) (σ : ι → Π y : M, TangentSpace J (φ y)) {x : M}
    (hσ : ∀ i ∈ s, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (σ i y)) x)
    (u : TangentSpace I x) :
    TauCeti.Manifold.normalCovDeriv I J φ (fun y ↦ ∑ i ∈ s, σ i y) x u =
      ∑ i ∈ s, TauCeti.Manifold.normalCovDeriv I J φ (σ i) x u := by
  classical
  let cov := (leviCivitaConnection J N).pullback I φ
  have hcov := cov.isCovariantDerivativeOnUniv
  let σ' : ι → Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := σ
  have hpb_all : ∀ t : Finset ι, (∀ i ∈ t, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (σ' i y))
      x) →
      cov (fun y ↦ ∑ i ∈ t, σ' i y) x = ∑ i ∈ t, cov (σ' i) x := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hcov.zero
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_d := ht a (Finset.mem_insert_self a t)
      have ht_d : ∀ i ∈ t, MDifferentiableAt I (I.prod 𝓘(ℝ, F))
          (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
            (σ' i y)) x :=
        fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have hsum_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
          (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
            (∑ i ∈ t, σ' i y)) x :=
        MDifferentiableAt.sum_section ht_d
      have hadd := hcov.add ha_d hsum_d
      change cov (fun y ↦ σ' a y + ∑ i ∈ t, σ' i y) x =
        cov (σ' a) x + cov (fun y ↦ ∑ i ∈ t, σ' i y) x at hadd
      rw [hadd, ih ht_d]
  have hpb := hpb_all s hσ
  have hpb_u : TauCeti.Manifold.pullbackCovDeriv I J φ (fun y ↦ ∑ i ∈ s, σ i y) x u =
      ∑ i ∈ s, TauCeti.Manifold.pullbackCovDeriv I J φ (σ i) x u := by
    simp_rw [TauCeti.Manifold.pullbackCovDeriv_def]
    have h1 : cov (fun y ↦ ∑ i ∈ s, σ' i y) x u = (∑ i ∈ s, cov (σ' i) x) u :=
      congrArg (· u) hpb
    rw [FunLike.coe_sum, Finset.sum_apply] at h1
    exact h1
  rw [TauCeti.Manifold.normalCovDeriv_def, hpb_u, map_sum]
  simp_rw [← TauCeti.Manifold.normalCovDeriv_def]

private lemma exists_local_parallel_orthonormalFrame (k : ℕ) (hk : Module.finrank ℝ E = k + 1)
    (x : M) :
    ∃ (b : OrthonormalBasis (Fin (k + 1)) ℝ (TangentSpace I x))
      (Y : Fin (k + 1) → Π y : M, TangentSpace I y),
      (∀ i, CMDiff ∞ (T% (Y i))) ∧
      (∀ i, Y i x = b i) ∧
      (∀ i, leviCivitaConnection I M (Y i) x = 0) ∧
      (∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ Y i y)) := by
  have hdim_x : Module.finrank ℝ (TangentSpace I x) = k + 1 := by
    rw [TauCeti.finrank_tangentSpace, hk]
  let b : OrthonormalBasis (Fin (k + 1)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim_x)
  obtain ⟨r, hr, hdom⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) x
  let U := riemannianExp I M x '' Metric.ball 0 r
  have hU : IsOpen U := hdom.isOpen_image
  have hxU : x ∈ U := hdom.self_mem_image
  obtain ⟨ρ, hρ_supp, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hU.mem_nhds hxU)).mem_iff.mp
      (hU.mem_nhds hxU)
  let Y : Fin (k + 1) → Π y : M, TangentSpace I y :=
    fun i ↦ (ρ : M → ℝ) • normalOrthonormalFrame I M x (Metric.ball 0 r) b i
  have hY_smooth : ∀ i, CMDiff ∞ (T% (Y i)) := fun i ↦
    ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ_supp
      (hdom.contMDiffOn_normalOrthonormalFrame b i)
  have hYx : ∀ i, Y i x = b i := fun i ↦ by
    have hρx : ρ x = 1 := ρ.eventuallyEq_one.self_of_nhds
    change ρ x • normalOrthonormalFrame I M x (Metric.ball 0 r) b i x = b i
    rw [hρx, one_smul, hdom.normalOrthonormalFrame_self b i]
  have hY_nab : ∀ i, leviCivitaConnection I M (Y i) x = 0 := fun i ↦ by
    have hev : ∀ᶠ y in 𝓝 x, Y i y = normalOrthonormalFrame I M x (Metric.ball 0 r) b i y := by
      filter_upwards [ρ.eventuallyEq_one] with y hy
      have hy' : (ρ : M → ℝ) y = 1 := hy
      change (ρ : M → ℝ) y • normalOrthonormalFrame I M x (Metric.ball 0 r) b i y = _
      rw [hy', one_smul]
    have hYi_d : MDiffAt (T% (Y i)) x := (hY_smooth i).mdifferentiable (by simp) x
    have hfr_d : MDiffAt (T% (normalOrthonormalFrame I M x (Metric.ball 0 r) b i)) x :=
      ((hdom.contMDiffOn_normalOrthonormalFrame b i x hxU).contMDiffAt
        (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
    rw [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hYi_d hfr_d Filter.univ_mem hev]
    exact hdom.leviCivitaConnection_normalOrthonormalFrame_self b i
  have hY_on : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ Y i y) := by
    filter_upwards [ρ.eventuallyEq_one, hU.mem_nhds hxU] with y hy1 hyU
    have hy' : (ρ : M → ℝ) y = 1 := hy1
    have heq : (fun i ↦ Y i y) = fun i ↦ normalOrthonormalFrame I M x (Metric.ball 0 r) b i y := by
      funext i
      change (ρ : M → ℝ) y • normalOrthonormalFrame I M x (Metric.ball 0 r) b i y = _
      rw [hy', one_smul]
    rw [heq]
    exact hdom.orthonormal_normalOrthonormalFrame b hyU
  exact ⟨b, Y, hY_smooth, hYx, hY_nab, hY_on⟩

omit [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On a Riemannian manifold `N` of constant sectional curvature `c`, the curvature trace operator
`mapCurvatureOperator` acts on any vector `v` normal to `dφ_x(T_x M)` as scalar multiplication
by `c * dim M`. -/
theorem mapCurvatureOperator_eq_smul_of_mem_orthogonal {c : ℝ}
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ) {x : M} {v : TangentSpace J (φ x)}
    (hv : v ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) :
    TauCeti.Manifold.mapCurvatureOperator I J φ x v =
      (c * (Module.finrank ℝ E : ℝ)) • v := by
  have : IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsec := hcurv.hasSectionalCurvatureAt (φ x)
  have htor := CovariantDerivative.torsion_leviCivitaConnection_eq_zero J (M := N)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [TauCeti.Manifold.mapCurvatureOperator_eq_sum _ _ _ b]
  have hterm : ∀ i, (leviCivitaConnection J N).curvatureTensor (φ x) v
      (mfderiv I J φ x (b i)) (mfderiv I J φ x (b i)) = c • v := by
    intro i
    rw [hsec.curvatureTensor_eq_smul_inner_sub htor]
    have h1 : inner ℝ (mfderiv I J φ x (b i)) (mfderiv I J φ x (b i)) = 1 := by
      rw [hφ.inner_mfderiv x (b i) (b i), real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    have h2 : inner ℝ v (mfderiv I J φ x (b i)) = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hv
    rw [h1, h2, one_smul, zero_smul, sub_zero]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    TauCeti.finrank_tangentSpace, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_comm (Module.finrank ℝ E : ℝ) c]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- In constant sectional curvature `c`, `R^N(dφ u, dφ v)(dφ w)` is orthogonal to every normal
vector `ν ∈ (range dφ_x)ᗮ`. -/
theorem inner_curvatureTensor_mfderiv_normal_eq_zero_of_hasConstantSectionalCurvature {c : ℝ}
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    {φ : M → N} {x : M} (u v w : TangentSpace I x) {ν : TangentSpace J (φ x)}
    (hν : ν ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ) :
    inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
      (mfderiv I J φ x u) (mfderiv I J φ x v) (mfderiv I J φ x w)) ν = 0 := by
  have : IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsec := hcurv.hasSectionalCurvatureAt (φ x)
  have htor := CovariantDerivative.torsion_leviCivitaConnection_eq_zero J (M := N)
  rw [hsec.curvatureTensor_eq_smul_inner_sub htor]
  have hu : inner ℝ (mfderiv I J φ x u) ν = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν
  have hv : inner ℝ (mfderiv I J φ x v) ν = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _) hν
  rw [inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left, hu, hv]
  ring

/-! ### 2. Codazzi trace symmetry and constant-curvature biharmonic equations -/

omit [T2Space N] in
/-- Tracing the covariant derivative of the second fundamental form against a locally orthonormal
frame parallel at `x` yields `dim M • ∇^⊥_{Z(x)} \vec{H}`. -/
theorem sum_covDerivSecondFundamentalForm_eq_finrank_smul_normalCovDeriv [J.Boundaryless]
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ) {x : M}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {Y : ι → Π y : M, TangentSpace I y}
    (hY : ∀ i, CMDiff ∞ (T% (Y i)))
    (hY_nab : ∀ i, leviCivitaConnection I M (Y i) x = 0)
    (hY_on : ∀ᶠ y in 𝓝 x, Orthonormal ℝ (fun i ↦ Y i y))
    (Z : Π y : M, TangentSpace I y) :
    ∑ i, TauCeti.Manifold.covDerivSecondFundamentalForm I J φ Z (Y i) (Y i) x =
      (Module.finrank ℝ E : ℝ) •
        TauCeti.Manifold.normalCovDeriv I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x (Z x) := by
  have hφ2x : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  have hterm : ∀ i, TauCeti.Manifold.covDerivSecondFundamentalForm I J φ Z (Y i) (Y i) x =
      TauCeti.Manifold.normalCovDeriv I J φ
        (fun y ↦ TauCeti.Manifold.manifoldSecondFundamentalForm I J φ y (Y i y) (Y i y))
        x (Z x) := by
    intro i
    rw [TauCeti.Manifold.covDerivSecondFundamentalForm_def, hY_nab i, zero_apply,
      TauCeti.Manifold.manifoldSecondFundamentalForm_zero_left hφ2x,
      TauCeti.Manifold.manifoldSecondFundamentalForm_zero_right hφ2x, sub_zero, sub_zero]
  simp_rw [hterm]
  have hII_d : ∀ i ∈ (Finset.univ : Finset ι), MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
        (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ y (Y i y) (Y i y))) x :=
    fun i _ ↦ ((TauCeti.Manifold.contMDiffOn_manifoldSecondFundamentalForm_apply hφ isOpen_univ
      (hY i).contMDiffOn (hY i).contMDiffOn x (Set.mem_univ x)).contMDiffAt
      Filter.univ_mem).mdifferentiableAt (by simp)
  rw [← normalCovDeriv_finsetSum φ Finset.univ _ hII_d (Z x)]
  let S : Π y : M, TangentSpace J (φ y) :=
    fun y ↦ ∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I J φ y (Y i y) (Y i y)
  have hS_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (S y)) x :=
    ((ContMDiff.sum_section (s := Finset.univ) fun i _ ↦
      contMDiffOn_univ.mp (TauCeti.Manifold.contMDiffOn_manifoldSecondFundamentalForm_apply
        hφ isOpen_univ (hY i).contMDiffOn (hY i).contMDiffOn)).mdifferentiable (by simp) x)
  have hmH_smooth := (contMDiff_meanCurvatureVector φ).const_smul_section
    (a := (Module.finrank ℝ E : ℝ))
  let H_scaled : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ (Module.finrank ℝ E : ℝ) • TauCeti.Manifold.meanCurvatureVector I J φ y
  have hmH_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (H_scaled y))
      x :=
    hmH_smooth.mdifferentiable (by simp) x
  have hcard : Fintype.card ι = Module.finrank ℝ E := by
    rw [← Module.finrank_eq_card_basis b.toBasis, TauCeti.finrank_tangentSpace]
  have hev0 : ∀ᶠ y in 𝓝 x,
      S y = (Module.finrank ℝ E : ℝ) • TauCeti.Manifold.meanCurvatureVector I J φ y := by
    filter_upwards [hY_on] with y hy
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range (fun i ↦ Y i y)) := by
      refine (hy.linearIndependent.span_eq_top_of_card_eq_finrank' ?_).ge
      rw [hcard, TauCeti.finrank_tangentSpace]
    let by_onb : OrthonormalBasis ι ℝ (TangentSpace I y) := OrthonormalBasis.mk hy hsp
    have hby : ∀ i, by_onb i = Y i y := fun i ↦ by
      change (OrthonormalBasis.mk hy hsp) i = Y i y
      rw [OrthonormalBasis.coe_mk]
    dsimp only [S]
    simp_rw [← hby]
    rw [← TauCeti.Manifold.tensionField_eq_sum_secondFundamentalForm (hφ.of_le (by simp)) y by_onb]
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hm0 | hm_pos
    · have hdim_y : Module.finrank ℝ (TangentSpace I y) = 0 := by
        rw [TauCeti.finrank_tangentSpace, hm0]
      have hcard0 : Fintype.card ι = 0 := hcard.trans hm0
      have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
      rw [TauCeti.Manifold.tensionField_eq_sum_secondFundamentalForm (hφ.of_le (by simp)) y by_onb,
        Finset.univ_eq_empty, Finset.sum_empty, hm0, Nat.cast_zero, zero_smul]
    · rw [TauCeti.Manifold.meanCurvatureVector_def, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), one_smul]
  let S_pb : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y := S
  have hev : ∀ᶠ y in 𝓝 x, S_pb y = H_scaled y := hev0
  let H_pb : Π y : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    TauCeti.Manifold.meanCurvatureVector I J φ
  let cov := (leviCivitaConnection J N).pullback I φ
  have hcov : cov S_pb x = cov H_scaled x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hS_d hmH_d Filter.univ_mem hev
  have hsmul : cov H_scaled x = (Module.finrank ℝ E : ℝ) • cov H_pb x :=
    cov.isCovariantDerivativeOnUniv.smul_const
      (Module.finrank ℝ E : ℝ) ((contMDiff_meanCurvatureVector φ).mdifferentiable (by simp) x)
  have hcov_u : TauCeti.Manifold.pullbackCovDeriv I J φ S x (Z x) =
      (Module.finrank ℝ E : ℝ) •
        TauCeti.Manifold.pullbackCovDeriv I J φ (TauCeti.Manifold.meanCurvatureVector I J φ) x
          (Z x) := by
    rw [TauCeti.Manifold.pullbackCovDeriv_def, TauCeti.Manifold.pullbackCovDeriv_def]
    have h1 : cov S_pb x (Z x) = ((Module.finrank ℝ E : ℝ) • cov H_pb x) (Z x) :=
      congrArg (· (Z x)) (hcov.trans hsmul)
    rw [smul_apply] at h1
    exact h1
  rw [TauCeti.Manifold.normalCovDeriv_def, TauCeti.Manifold.normalCovDeriv_def, hcov_u,
    map_smul]

/-- **Codazzi trace identity for the shape-operator divergence**: in an ambient manifold of
constant sectional curvature `c`,
`shapeOperatorDiv H x = (m / 2) • mgradient (‖H‖^2) x + ∑ i, A_{∇^⊥_{b_i} H}(b_i)`. -/
theorem shapeOperatorDiv_meanCurvature_eq_of_hasConstantSectionalCurvature [J.Boundaryless]
    {c : ℝ}
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsIsometricImmersion I J ∞ φ) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    TauCeti.Manifold.shapeOperatorDiv I J φ (TauCeti.Manifold.meanCurvatureVector I J φ) x =
      ((Module.finrank ℝ E : ℝ) / 2) •
        mgradient I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) x +
      ∑ i, TauCeti.Manifold.immersionShapeOperator I J φ x
        (TauCeti.Manifold.normalCovDeriv I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x (b i)) (b i) := by
  have hφ2x : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨b0, Y, hY_smooth, hYx, hY_nab, hY_on⟩ :=
    exists_local_parallel_orthonormalFrame (I := I) k hk x
  let B_A : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    LinearMap.mk₂ ℝ
      (fun u w ↦ TauCeti.Manifold.immersionShapeOperator I J φ x
        (TauCeti.Manifold.normalCovDeriv I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x w) u)
      (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
      (fun _ _ _ ↦ by
        rw [TauCeti.Manifold.normalCovDeriv_add_dir,
          TauCeti.Manifold.immersionShapeOperator_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by
        rw [TauCeti.Manifold.normalCovDeriv_smul_dir,
          TauCeti.Manifold.immersionShapeOperator_smul, LinearMap.smul_apply])
  have hsum_onb : ∑ i, TauCeti.Manifold.immersionShapeOperator I J φ x
      (TauCeti.Manifold.normalCovDeriv I J φ
        (TauCeti.Manifold.meanCurvatureVector I J φ) x (b i)) (b i) =
      ∑ i, TauCeti.Manifold.immersionShapeOperator I J φ x
        (TauCeti.Manifold.normalCovDeriv I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x (b0 i)) (b0 i) :=
    sum_bilin_eq_sum_bilin B_A b b0
  rw [hsum_onb]
  have hH_smooth := contMDiff_meanCurvatureVector φ
  have hH_norm : ∀ y : M, TauCeti.Manifold.meanCurvatureVector I J φ y ∈
      (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ :=
    fun y ↦ meanCurvatureVector_mem_orthogonal hφ y
  rw [TauCeti.Manifold.shapeOperatorDiv_eq_sum hφ hH_smooth hH_norm isOpen_univ
    (Set.mem_univ x) b0 (fun i ↦ (hY_smooth i).contMDiffOn) hYx]
  apply ext_inner_right ℝ
  intro u
  obtain ⟨Z, hZ_smooth, hZx⟩ := exists_contMDiff_section_eq I E ∞ u
  have hZ_d : MDiffAt (T% Z) x := (hZ_smooth.mdifferentiable (by simp)) x
  have hmetric_M := isMetricCompatible_leviCivitaConnection I (M := M)
  have hterm : ∀ i, inner ℝ (leviCivitaConnection I M
      (fun y ↦ TauCeti.Manifold.immersionShapeOperator I J φ y
        (TauCeti.Manifold.meanCurvatureVector I J φ y) (Y i y)) x (b0 i) -
      TauCeti.Manifold.immersionShapeOperator I J φ x
        (TauCeti.Manifold.meanCurvatureVector I J φ x)
        (leviCivitaConnection I M (Y i) x (b0 i))) u =
      inner ℝ (TauCeti.Manifold.covDerivSecondFundamentalForm I J φ Z (Y i) (Y i) x)
        (TauCeti.Manifold.meanCurvatureVector I J φ x) +
      inner ℝ (TauCeti.Manifold.immersionShapeOperator I J φ x
        (TauCeti.Manifold.normalCovDeriv I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x (b0 i)) (b0 i)) u := by
    intro i
    rw [hY_nab i, zero_apply, map_zero, sub_zero]
    let AY : Π y : M, TangentSpace I y :=
      fun y ↦ TauCeti.Manifold.immersionShapeOperator I J φ y
        (TauCeti.Manifold.meanCurvatureVector I J φ y) (Y i y)
    have hAY_smooth : CMDiff ∞ (T% AY) :=
      contMDiffOn_univ.mp (TauCeti.Manifold.contMDiffOn_immersionShapeOperator_apply hφ isOpen_univ
        hH_smooth.contMDiffOn (hY_smooth i).contMDiffOn)
    have hAY_d : MDiffAt (T% AY) x := (hAY_smooth.mdifferentiable (by simp)) x
    have hLHS := hmetric_M.mvfderiv_inner_eq (fun _ ↦ b0 i) hAY_d hZ_d
    dsimp only at hLHS
    rw [hZx] at hLHS
    have heq_fn : (fun y ↦ inner ℝ (AY y) (Z y)) =
        fun y ↦ inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ y (Y i y) (Z y))
          (TauCeti.Manifold.meanCurvatureVector I J φ y) := by
      funext y
      exact TauCeti.Manifold.inner_immersionShapeOperator_apply
        (φ.contMDiff.contMDiffAt.of_le (by simp)) _ _ _
    have hII_smooth : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ y (Y i y) (Z y))) :=
      contMDiffOn_univ.mp (TauCeti.Manifold.contMDiffOn_manifoldSecondFundamentalForm_apply hφ
        isOpen_univ (hY_smooth i).contMDiffOn hZ_smooth.contMDiffOn)
    have hII_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ y (Y i y) (Z y))) x :=
      (hII_smooth.mdifferentiable (by simp)) x
    have hH_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          (TauCeti.Manifold.meanCurvatureVector I J φ y)) x :=
      (hH_smooth.mdifferentiable (by simp)) x
    have hRHS := mvfderiv_inner_eq_normalCovDeriv hφ hII_d hH_d
      (Filter.Eventually.of_forall fun y ↦
        TauCeti.Manifold.manifoldSecondFundamentalForm_mem_orthogonal φ y _ _)
      (Filter.Eventually.of_forall hH_norm) (b0 i)
    rw [← heq_fn, hLHS, hYx i, hZx] at hRHS
    have hA_term : inner ℝ (AY x) (leviCivitaConnection I M Z x (b0 i)) =
        inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x (b0 i)
          (leviCivitaConnection I M Z x (b0 i)))
          (TauCeti.Manifold.meanCurvatureVector I J φ x) := by
      dsimp only [AY]
      rw [hYx i, TauCeti.Manifold.inner_immersionShapeOperator_apply hφ2x]
    have hS_term : inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x (b0 i) u)
        (TauCeti.Manifold.normalCovDeriv I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x (b0 i)) =
        inner ℝ (TauCeti.Manifold.immersionShapeOperator I J φ x
          (TauCeti.Manifold.normalCovDeriv I J φ
            (TauCeti.Manifold.meanCurvatureVector I J φ) x (b0 i)) (b0 i)) u :=
      (TauCeti.Manifold.inner_immersionShapeOperator_apply hφ2x _ _ _).symm
    have hcod_symm : TauCeti.Manifold.covDerivSecondFundamentalForm I J φ (Y i) (Y i) Z x =
        TauCeti.Manifold.covDerivSecondFundamentalForm I J φ (Y i) Z (Y i) x := by
      rw [TauCeti.Manifold.covDerivSecondFundamentalForm_def,
        TauCeti.Manifold.covDerivSecondFundamentalForm_def, hYx i, hY_nab i,
        zero_apply, TauCeti.Manifold.manifoldSecondFundamentalForm_zero_left
          hφ2x,
        TauCeti.Manifold.manifoldSecondFundamentalForm_zero_right hφ2x, sub_zero, sub_zero,
        TauCeti.Manifold.manifoldSecondFundamentalForm_symm hφ2x (b0 i)]
      congr 2
      funext y
      exact TauCeti.Manifold.manifoldSecondFundamentalForm_symm
        (φ.contMDiff.contMDiffAt.of_le (by simp)) (Y i y) (Z y)
    have hcod := TauCeti.Manifold.inner_curvatureTensor_eq_inner_codazzi hφ isOpen_univ
      (Set.mem_univ x) (hY_smooth i).contMDiffOn hZ_smooth.contMDiffOn
      (hY_smooth i).contMDiffOn (hH_norm x)
    have hcurv0 := inner_curvatureTensor_mfderiv_normal_eq_zero_of_hasConstantSectionalCurvature
      hcurv (Y i x) (Z x) (Y i x) (hH_norm x)
    rw [hcurv0, inner_sub_left] at hcod
    have hcod_eq : inner ℝ (TauCeti.Manifold.covDerivSecondFundamentalForm I J φ (Y i) (Y i) Z x)
        (TauCeti.Manifold.meanCurvatureVector I J φ x) =
        inner ℝ (TauCeti.Manifold.covDerivSecondFundamentalForm I J φ Z (Y i) (Y i) x)
          (TauCeti.Manifold.meanCurvatureVector I J φ x) := by
      rw [hcod_symm]
      linarith
    rw [← hcod_eq, TauCeti.Manifold.covDerivSecondFundamentalForm_def, hYx i, hY_nab i,
      zero_apply, TauCeti.Manifold.manifoldSecondFundamentalForm_zero_left
        hφ2x,
      sub_zero, inner_sub_left]
    rw [hA_term, hS_term] at hRHS
    linarith
  rw [sum_inner]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← sum_inner, sum_covDerivSecondFundamentalForm_eq_finrank_smul_normalCovDeriv hφ b0 hY_smooth
    hY_nab hY_on Z, hZx, real_inner_smul_left, inner_add_left, ← sum_inner,
    real_inner_smul_left, TauCeti.Manifold.inner_mgradient,
    mvfderiv_norm_sq_eq_two_inner_normalCovDeriv hφ
      ((hH_smooth.mdifferentiable (by simp)) x) (Filter.Eventually.of_forall hH_norm) u]
  ring

/-- **Tangential--normal biharmonic equations in a space form of constant sectional curvature `c`**
(`main.tex` `(3.6)` / `\label{equ4}` and `(3.7)` / `\label{equ5}`). -/
theorem isBiharmonicMapAt_iff_spaceForm_equations [J.Boundaryless] {c : ℝ}
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsIsometricImmersion I J ∞ φ) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    TauCeti.Manifold.IsBiharmonicMapAt I J φ x ↔
      (-TauCeti.Manifold.normalRoughLaplacian I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x -
        ∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x
          (TauCeti.Manifold.immersionShapeOperator I J φ x
            (TauCeti.Manifold.meanCurvatureVector I J φ x) (b i)) (b i) +
        (c * (Module.finrank ℝ E : ℝ)) •
          TauCeti.Manifold.meanCurvatureVector I J φ x = 0) ∧
      ((Module.finrank ℝ E : ℝ) •
          mgradient I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) x +
        (4 : ℝ) • ∑ i, TauCeti.Manifold.immersionShapeOperator I J φ x
          (TauCeti.Manifold.normalCovDeriv I J φ
            (TauCeti.Manifold.meanCurvatureVector I J φ) x (b i)) (b i) = 0) := by
  rw [TauCeti.Manifold.isBiharmonicMapAt_iff_meanCurvature_tangential_and_normal hm hφ x b,
    and_comm]
  have hH_orth : TauCeti.Manifold.meanCurvatureVector I J φ x ∈
      (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ :=
    meanCurvatureVector_mem_orthogonal hφ x
  have hcurv_eq : TauCeti.Manifold.mapCurvatureOperator I J φ x
      (TauCeti.Manifold.meanCurvatureVector I J φ x) =
      (c * (Module.finrank ℝ E : ℝ)) • TauCeti.Manifold.meanCurvatureVector I J φ x :=
    mapCurvatureOperator_eq_smul_of_mem_orthogonal hcurv (hφ.of_le (by simp)) hH_orth
  have hcurv_orth : (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ.starProjection
      (TauCeti.Manifold.mapCurvatureOperator I J φ x
        (TauCeti.Manifold.meanCurvatureVector I J φ x)) =
      (c * (Module.finrank ℝ E : ℝ)) • TauCeti.Manifold.meanCurvatureVector I J φ x := by
    rw [hcurv_eq]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.smul_mem _ _ hH_orth)
  have hcurv_tan : (LinearMap.range (mfderiv I J φ x).toLinearMap).starProjection
      (TauCeti.Manifold.mapCurvatureOperator I J φ x
        (TauCeti.Manifold.meanCurvatureVector I J φ x)) = 0 := by
    rw [hcurv_eq]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
      fun w hw ↦ by
        rw [sub_zero]
        exact (Submodule.mem_orthogonal' _ _).mp (Submodule.smul_mem _ _ hH_orth) w hw
  rw [hcurv_orth, hcurv_tan, sub_zero,
    shapeOperatorDiv_meanCurvature_eq_of_hasConstantSectionalCurvature hcurv hm hφ x b]
  refine and_congr ?_ ?_
  · rw [← neg_eq_zero]
    exact Iff.of_eq (congrArg (· = 0) (by abel))
  · constructor
    · intro h
      have h0 : ((Module.finrank ℝ E : ℝ) / 2) •
            mgradient I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) x +
          (2 : ℝ) • ∑ i, TauCeti.Manifold.immersionShapeOperator I J φ x
            (TauCeti.Manifold.normalCovDeriv I J φ
              (TauCeti.Manifold.meanCurvatureVector I J φ) x (b i)) (b i) = 0 := by
        have hinj := (hφ.mfderiv_injective x) (h.trans (map_zero _).symm)
        rw [add_assoc, ← two_smul ℝ] at hinj
        exact hinj
      have h2 := congrArg (fun v : TangentSpace I x ↦ (2 : ℝ) • v) h0
      simp only [smul_add, smul_smul, smul_zero] at h2
      rw [mul_div_cancel₀ _ two_ne_zero] at h2
      norm_num at h2
      exact h2
    · intro h
      have h0 : ((Module.finrank ℝ E : ℝ) / 2) •
            mgradient I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) x +
          (2 : ℝ) • ∑ i, TauCeti.Manifold.immersionShapeOperator I J φ x
            (TauCeti.Manifold.normalCovDeriv I J φ
              (TauCeti.Manifold.meanCurvatureVector I J φ) x (b i)) (b i) = 0 := by
        have hhalf := congrArg (fun v : TangentSpace I x ↦ (2 : ℝ)⁻¹ • v) h
        simp only [smul_add, smul_smul, smul_zero] at hhalf
        rw [show (2 : ℝ)⁻¹ * (Module.finrank ℝ E : ℝ) = (Module.finrank ℝ E : ℝ) / 2 by ring,
          show (2 : ℝ)⁻¹ * (4 : ℝ) = 2 by norm_num] at hhalf
        exact hhalf
      rw [add_assoc, ← two_smul ℝ, h0, map_zero]

/-- **Euclidean biharmonic hypersurface equations** (`main.tex` `(3.1)` / `\label{equ1}` and
`(3.2)` / `\label{equ2}`): specialization of `isBiharmonicMapAt_iff_spaceForm_equations` to
constant sectional curvature `0`. -/
theorem isBiharmonicMapAt_iff_euclidean_equations [J.Boundaryless]
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) 0)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsIsometricImmersion I J ∞ φ) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    TauCeti.Manifold.IsBiharmonicMapAt I J φ x ↔
      (-TauCeti.Manifold.normalRoughLaplacian I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) x -
        ∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x
          (TauCeti.Manifold.immersionShapeOperator I J φ x
            (TauCeti.Manifold.meanCurvatureVector I J φ x) (b i)) (b i) = 0) ∧
      ((Module.finrank ℝ E : ℝ) •
          mgradient I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) x +
        (4 : ℝ) • ∑ i, TauCeti.Manifold.immersionShapeOperator I J φ x
          (TauCeti.Manifold.normalCovDeriv I J φ
            (TauCeti.Manifold.meanCurvatureVector I J φ) x (b i)) (b i) = 0) := by
  simpa only [zero_mul, zero_smul, add_zero] using
    isBiharmonicMapAt_iff_spaceForm_equations hcurv hm hφ x b

/-! ### 3. Bochner formulas for squared norms along normal and pullback connections -/

omit [T2Space N] in
/-- **Bochner identity for a smooth normal section**:
`Δ ‖V‖² = 2 ∑_i ‖∇^⊥_{b_i} V‖² - 2 ⟪normalRoughLaplacian V, V⟫`
(equivalently `2 |∇^⊥ V|² + 2 ⟪V, Δ^⊥_Luo V⟫`, matching `main.tex:201`). -/
theorem laplaceBeltrami_norm_sq_normal {φ : C^∞⟮I, M; J, N⟯}
    (hφ : IsIsometricImmersion I J ∞ φ) {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (hV_norm : ∀ y : M, V y ∈ (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I (fun y ↦ ‖V y‖ ^ 2) x =
      2 * ∑ i, ‖TauCeti.Manifold.normalCovDeriv I J φ V x (b i)‖ ^ 2 -
        2 * inner ℝ (TauCeti.Manifold.normalRoughLaplacian I J φ V x) (V x) := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hm0 | hm_pos
  · have hdim_x : Module.finrank ℝ (TangentSpace I x) = 0 := by
      rw [TauCeti.finrank_tangentSpace, hm0]
    have hcard : Fintype.card ι = 0 := by
      rw [← Module.finrank_eq_card_basis b.toBasis, hdim_x]
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hlap0 : laplaceBeltrami I (fun y ↦ ‖V y‖ ^ 2) x = 0 := by
      rw [laplaceBeltrami_eq_sum_hessian I _ x b, Finset.univ_eq_empty, Finset.sum_empty]
    let b0 := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hFin_empty : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I x))) :=
      ⟨fun i ↦ Fin.elim0 (hdim_x ▸ i)⟩
    let Y0 : Fin (Module.finrank ℝ (TangentSpace I x)) → Π y : M, TangentSpace I y :=
      fun i ↦ hFin_empty.elim i
    have hrough0 : TauCeti.Manifold.normalRoughLaplacian I J φ V x = 0 := by
      rw [TauCeti.Manifold.normalRoughLaplacian_eq_sum hφ hV hV_norm isOpen_univ
        (Set.mem_univ x) b0 (Y := Y0)
        (fun i ↦ hFin_empty.elim i) (fun i ↦ hFin_empty.elim i)]
      simp [Finset.sum_eq_zero fun i _ ↦ hFin_empty.elim i]
    rw [hlap0, Finset.univ_eq_empty, Finset.sum_empty, hrough0, inner_zero_left]
    ring
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    obtain ⟨b0, Y, hY_smooth, hYx, hY_nab, -⟩ :=
      exists_local_parallel_orthonormalFrame (I := I) k hk x
    let B_N : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ
        (fun u w ↦ inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V x u)
          (TauCeti.Manifold.normalCovDeriv I J φ V x w))
        (fun _ _ _ ↦ by rw [TauCeti.Manifold.normalCovDeriv_add_dir, inner_add_left])
        (fun _ _ _ ↦ by
          rw [TauCeti.Manifold.normalCovDeriv_smul_dir, real_inner_smul_left, smul_eq_mul])
        (fun _ _ _ ↦ by rw [TauCeti.Manifold.normalCovDeriv_add_dir, inner_add_right])
        (fun _ _ _ ↦ by
          rw [TauCeti.Manifold.normalCovDeriv_smul_dir, real_inner_smul_right, smul_eq_mul])
    have hsum_onb : ∑ i, ‖TauCeti.Manifold.normalCovDeriv I J φ V x (b i)‖ ^ 2 =
        ∑ i, ‖TauCeti.Manifold.normalCovDeriv I J φ V x (b0 i)‖ ^ 2 := by
      have heq := sum_bilin_eq_sum_bilin B_N b b0
      simpa only [B_N, LinearMap.mk₂_apply, real_inner_self_eq_norm_sq] using heq
    rw [hsum_onb, laplaceBeltrami_eq_sum_hessian I _ x b0]
    have hsq2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖V y‖ ^ 2) x :=
      ((contMDiff_norm_sq_pullback φ hV).of_le (by simp)) x
    have hV_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x :=
      (hV.mdifferentiable (by simp)) x
    have hhess : ∀ i, hessian I (fun y ↦ ‖V y‖ ^ 2) x (b0 i) (b0 i) =
        2 * ‖TauCeti.Manifold.normalCovDeriv I J φ V x (b0 i)‖ ^ 2 +
        2 * inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ
          (fun y ↦ TauCeti.Manifold.normalCovDeriv I J φ V y (Y i y)) x (b0 i)) (V x) := by
      intro i
      have h1 := hessian_apply_eq_mvfderiv_sub x hsq2 (Y i) (Y i)
        ((hY_smooth i).mdifferentiable (by simp) x)
      rw [hYx i, hY_nab i, zero_apply, map_zero, sub_zero] at h1
      have hfn : (fun y ↦ mvfderiv I (fun z ↦ ‖V z‖ ^ 2) y (Y i y)) =
          fun y ↦ (2 : ℝ) • inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V y (Y i y)) (V y) := by
        funext y
        rw [smul_eq_mul]
        exact mvfderiv_norm_sq_eq_two_inner_normalCovDeriv hφ
          ((hV.mdifferentiable (by simp)) y) (Filter.Eventually.of_forall hV_norm) (Y i y)
      have hNV_smooth : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
          (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
            (TauCeti.Manifold.normalCovDeriv I J φ V y (Y i y))) :=
        contMDiffOn_univ.mp (TauCeti.Manifold.contMDiffOn_normalCovDeriv_apply hφ isOpen_univ
          hV.contMDiffOn (fun y _ ↦ hV_norm y) (hY_smooth i).contMDiffOn)
      have hNV_d := (hNV_smooth.mdifferentiable (by simp)) x
      have hinner_cd : MDifferentiableAt I 𝓘(ℝ)
          (fun y ↦ inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ V y (Y i y)) (V y)) x :=
        ((contMDiff_inner_pullback φ hNV_smooth hV).mdifferentiable (by simp)) x
      rw [h1, hfn, mvfderiv_const_smul (𝕜 := ℝ) (c := (2 : ℝ)) hinner_cd,
        smul_apply, smul_eq_mul,
        mvfderiv_inner_eq_normalCovDeriv hφ hNV_d hV_d
          (Filter.Eventually.of_forall fun y ↦
            TauCeti.Manifold.normalCovDeriv_mem_orthogonal φ V y (Y i y))
          (Filter.Eventually.of_forall hV_norm) (b0 i),
        hYx i, real_inner_self_eq_norm_sq]
      ring
    simp_rw [hhess, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner]
    have hrough : TauCeti.Manifold.normalRoughLaplacian I J φ V x =
        -∑ i, TauCeti.Manifold.normalCovDeriv I J φ
          (fun y ↦ TauCeti.Manifold.normalCovDeriv I J φ V y (Y i y)) x (b0 i) := by
      rw [TauCeti.Manifold.normalRoughLaplacian_eq_sum hφ hV hV_norm isOpen_univ
        (Set.mem_univ x) b0 (fun i ↦ (hY_smooth i).contMDiffOn) hYx]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hY_nab i, zero_apply,
        TauCeti.Manifold.normalCovDeriv_zero_dir, sub_zero]
    rw [hrough, inner_neg_left]
    ring

omit [T2Space N] in
/-- **Bochner identity for a smooth pullback section**:
`Δ ‖V‖² = 2 ∑_i ‖pullbackCovDeriv V x (b_i)‖² - 2 ⟪pullbackRoughLaplacian V x, V x⟫`
(matching `main.tex:221`). -/
theorem laplaceBeltrami_norm_sq_pullback (φ : C^∞⟮I, M; J, N⟯)
    {V : Π y : M, TangentSpace J (φ y)}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I (fun y ↦ ‖V y‖ ^ 2) x =
      2 * ∑ i, ‖TauCeti.Manifold.pullbackCovDeriv I J φ V x (b i)‖ ^ 2 -
        2 * inner ℝ (TauCeti.Manifold.pullbackRoughLaplacian I J φ V x) (V x) := by
  have : ContMDiffVectorBundle ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.pullback F (TangentSpace J : N → Type _) I φ
  have : IsContMDiffRiemannianBundle I ∞ F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) :=
    Bundle.Pullback.isContMDiffRiemannianBundle φ φ.contMDiff
  have : IsContMDiffRiemannianBundle I 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 F ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let cov := (leviCivitaConnection J N).pullback I φ
  have hmetric := (isMetricCompatible_leviCivitaConnection J).pullback φ
    (φ.contMDiff.mdifferentiable (by simp))
  have hcovPb := cov.contMDiffCovariantDerivativeOn_of_isOpen (n := (⊤ : ℕ∞)) isOpen_univ
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hm0 | hm_pos
  · have hdim_x : Module.finrank ℝ (TangentSpace I x) = 0 := by
      rw [TauCeti.finrank_tangentSpace, hm0]
    have hcard : Fintype.card ι = 0 := by
      rw [← Module.finrank_eq_card_basis b.toBasis, hdim_x]
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hlap0 : laplaceBeltrami I (fun y ↦ ‖V y‖ ^ 2) x = 0 := by
      rw [laplaceBeltrami_eq_sum_hessian I _ x b, Finset.univ_eq_empty, Finset.sum_empty]
    let b0 := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hFin_empty : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I x))) :=
      ⟨fun i ↦ Fin.elim0 (hdim_x ▸ i)⟩
    have hrough0 : TauCeti.Manifold.pullbackRoughLaplacian I J φ V x = 0 := by
      rw [TauCeti.Manifold.pullbackRoughLaplacian_eq_sum φ V x b0,
        Finset.sum_eq_zero fun i _ ↦ hFin_empty.elim i, neg_zero]
    rw [hlap0, Finset.univ_eq_empty, Finset.sum_empty, hrough0, inner_zero_left]
    ring
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    obtain ⟨b0, Y, hY_smooth, hYx, hY_nab, -⟩ :=
      exists_local_parallel_orthonormalFrame (I := I) k hk x
    let B_P : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ
        (fun u w ↦ inner ℝ (TauCeti.Manifold.pullbackCovDeriv I J φ V x u)
          (TauCeti.Manifold.pullbackCovDeriv I J φ V x w))
        (fun _ _ _ ↦ by rw [TauCeti.Manifold.pullbackCovDeriv_add_dir, inner_add_left])
        (fun _ _ _ ↦ by
          rw [TauCeti.Manifold.pullbackCovDeriv_smul_dir, real_inner_smul_left, smul_eq_mul])
        (fun _ _ _ ↦ by rw [TauCeti.Manifold.pullbackCovDeriv_add_dir, inner_add_right])
        (fun _ _ _ ↦ by
          rw [TauCeti.Manifold.pullbackCovDeriv_smul_dir, real_inner_smul_right, smul_eq_mul])
    have hsum_onb : ∑ i, ‖TauCeti.Manifold.pullbackCovDeriv I J φ V x (b i)‖ ^ 2 =
        ∑ i, ‖TauCeti.Manifold.pullbackCovDeriv I J φ V x (b0 i)‖ ^ 2 := by
      have heq := sum_bilin_eq_sum_bilin B_P b b0
      simpa only [B_P, LinearMap.mk₂_apply, real_inner_self_eq_norm_sq] using heq
    rw [hsum_onb, laplaceBeltrami_eq_sum_hessian I _ x b0]
    have hsq2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖V y‖ ^ 2) x :=
      ((contMDiff_norm_sq_pullback φ hV).of_le (by simp)) x
    have hV_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y (V y)) x :=
      (hV.mdifferentiable (by simp)) x
    have hhess : ∀ i, hessian I (fun y ↦ ‖V y‖ ^ 2) x (b0 i) (b0 i) =
        2 * ‖TauCeti.Manifold.pullbackCovDeriv I J φ V x (b0 i)‖ ^ 2 +
        2 * inner ℝ (TauCeti.Manifold.pullbackSecondCovDeriv I J φ V x (b0 i) (b0 i)) (V x) := by
      intro i
      have h1 := hessian_apply_eq_mvfderiv_sub x hsq2 (Y i) (Y i)
        ((hY_smooth i).mdifferentiable (by simp) x)
      rw [hYx i, hY_nab i, zero_apply, map_zero, sub_zero] at h1
      have hfn : (fun y ↦ mvfderiv I (fun z ↦ ‖V z‖ ^ 2) y (Y i y)) =
          fun y ↦ (2 : ℝ) • inner ℝ (TauCeti.Manifold.pullbackCovDeriv I J φ V y (Y i y)) (V y) :=
      by
        funext y
        have heq_sq : (fun z ↦ ‖V z‖ ^ 2) = fun z ↦ inner ℝ (V z) (V z) :=
          funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
        let V_pb : Π z : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) z := V
        have hV_pb_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
            (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) z
              (V_pb z)) y := (hV.mdifferentiable (by simp)) y
        have hm1 := hmetric.mvfderiv_inner_eq (Y i) hV_pb_d hV_pb_d
        dsimp only at hm1
        have hm1' : mvfderiv I (fun z ↦ inner ℝ (V z) (V z)) y (Y i y) =
            inner ℝ (TauCeti.Manifold.pullbackCovDeriv I J φ V y (Y i y)) (V y) +
              inner ℝ (V y) (TauCeti.Manifold.pullbackCovDeriv I J φ V y (Y i y)) := by
          rw [TauCeti.Manifold.pullbackCovDeriv_def]
          exact hm1
        rw [heq_sq, hm1', real_inner_comm (V y), smul_eq_mul]
        ring
      let V_pb : Π z : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) z := V
      have hV_pb_smooth : ContMDiffOn I (I.prod 𝓘(ℝ, F)) (∞ + 1)
          (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
            (V_pb y)) Set.univ := by
        simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hV.contMDiffOn
      have hPV0 := (hcovPb.contMDiff hV_pb_smooth).clm_bundle_apply (hY_smooth i).contMDiffOn
      have hPV_smooth : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
          (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
            (TauCeti.Manifold.pullbackCovDeriv I J φ V y (Y i y))) :=
        contMDiffOn_univ.mp (hPV0.congr fun y _ ↦
          congrArg (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y)
            (TauCeti.Manifold.pullbackCovDeriv_def φ V y (Y i y)))
      have hPV_d := (hPV_smooth.mdifferentiable (by simp)) x
      have hinner_cd : MDifferentiableAt I 𝓘(ℝ)
          (fun y ↦ inner ℝ (TauCeti.Manifold.pullbackCovDeriv I J φ V y (Y i y)) (V y)) x :=
        ((contMDiff_inner_pullback φ hPV_smooth hV).mdifferentiable (by simp)) x
      let PV_pb : Π z : M, ((φ : M → N) *ᵖ (TangentSpace J : N → Type _)) z :=
        fun z ↦ TauCeti.Manifold.pullbackCovDeriv I J φ V z (Y i z)
      have hPV_pb_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
          (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) z
            (PV_pb z)) x := hPV_d
      have hV_pb_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
          (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) z
            (V_pb z)) x := hV_d
      have hm2 := hmetric.mvfderiv_inner_eq (fun _ ↦ b0 i) hPV_pb_d hV_pb_d
      dsimp only at hm2
      have hm2' : mvfderiv I (fun y ↦
            inner ℝ (TauCeti.Manifold.pullbackCovDeriv I J φ V y (Y i y)) (V y)) x (b0 i) =
          inner ℝ (TauCeti.Manifold.pullbackCovDeriv I J φ
              (fun y ↦ TauCeti.Manifold.pullbackCovDeriv I J φ V y (Y i y)) x (b0 i)) (V x) +
            inner ℝ (TauCeti.Manifold.pullbackCovDeriv I J φ V x (Y i x))
              (TauCeti.Manifold.pullbackCovDeriv I J φ V x (b0 i)) := by
        rw [TauCeti.Manifold.pullbackCovDeriv_def φ PV_pb,
          TauCeti.Manifold.pullbackCovDeriv_def φ V x (b0 i)]
        exact hm2
      have hV_pb_cd : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
          (fun z ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) z
            (V_pb z)) := hV
      have hsec0 := cov.secondCovariantDerivative_apply (leviCivitaConnection I M) hV_pb_cd x
        (hY_smooth i) (b0 i)
      have hPV_eq : PV_pb = fun y ↦ cov V_pb y (Y i y) :=
        funext fun y ↦ TauCeti.Manifold.pullbackCovDeriv_def φ V y (Y i y)
      have hsec : TauCeti.Manifold.pullbackSecondCovDeriv I J φ V x (b0 i) (Y i x) =
          TauCeti.Manifold.pullbackCovDeriv I J φ
              (fun y ↦ TauCeti.Manifold.pullbackCovDeriv I J φ V y (Y i y)) x (b0 i) -
            TauCeti.Manifold.pullbackCovDeriv I J φ V x
              (leviCivitaConnection I M (Y i) x (b0 i)) := by
        rw [TauCeti.Manifold.pullbackSecondCovDeriv_def,
          TauCeti.Manifold.pullbackCovDeriv_def φ PV_pb,
          TauCeti.Manifold.pullbackCovDeriv_def φ V x,
          hPV_eq]
        exact hsec0
      rw [hYx i, hY_nab i, zero_apply, TauCeti.Manifold.pullbackCovDeriv_zero_dir,
        sub_zero] at hsec
      rw [h1, hfn, mvfderiv_const_smul (𝕜 := ℝ) (c := (2 : ℝ)) hinner_cd,
        smul_apply, smul_eq_mul, hm2', hYx i, hsec,
        real_inner_comm (TauCeti.Manifold.pullbackCovDeriv I J φ V x (b0 i)),
        real_inner_self_eq_norm_sq]
      ring
    simp_rw [hhess, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner]
    rw [TauCeti.Manifold.pullbackRoughLaplacian_eq_sum φ V x b0, inner_neg_left]
    ring

end SpaceFormEquations

end Papers.arxiv_1305_7198

end
