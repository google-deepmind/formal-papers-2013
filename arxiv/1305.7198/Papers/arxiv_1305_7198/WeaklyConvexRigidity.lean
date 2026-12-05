/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "Weakly convex biharmonic
   hypersurfaces in nonpositive curvature space forms are minimal", arXiv:1305.7198,
   https://arxiv.org/abs/1305.7198v1, DOI: https://doi.org/10.1007/s00025-013-0328-4. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SpaceForm
public import Papers.arxiv_1305_7198.SpaceFormEquations

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Connected.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Minimality of Weakly Convex Biharmonic Hypersurfaces in Nonpositive Space Forms

Formalizes Step 1, Step 2, Theorem 1, and Theorem 2 of Yong Luo
(`arXiv:1305.7198`, Section 1 and Section 3), along with concrete Euclidean and hyperbolic-model
specializations and explicit flat hyperplane / round sphere witnesses.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set
open PaperLib.Geometry.Riemannian
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_1305_7198

section Rigidity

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

/-! ### 1. Local constancy of `‖\vec{H}‖` on the non-minimal locus (Step 1) -/

omit [I.Boundaryless] [T2Space M] in
private lemma laplaceBeltrami_eq_zero_of_eventuallyEq_const {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {p : M} {c : ℝ} (hfg : f =ᶠ[𝓝 p] fun _ ↦ c) :
    laplaceBeltrami I f p = 0 := by
  have h1 : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let g : M → ℝ := fun _ ↦ c
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := contMDiff_const
  have hgrad_ev : mgradient I f =ᶠ[𝓝 p] mgradient I g := by
    filter_upwards [eventually_eventually_nhds.mpr hfg] with y hy
    rw [TauCeti.Manifold.mgradient_def, TauCeti.Manifold.mgradient_def,
      Filter.EventuallyEq.mvfderiv_eq hy]
  have hGf : MDiffAt (T% (mgradient I f)) p :=
    (TauCeti.Manifold.contMDiffAt_mgradient (n := (1 : ℕ∞ω))
      ((hf.of_le (by simp)) p)).mdifferentiableAt one_ne_zero
  have hGg : MDiffAt (T% (mgradient I g)) p :=
    (TauCeti.Manifold.contMDiffAt_mgradient (n := (1 : ℕ∞ω))
      ((hg.of_le (by simp)) p)).mdifferentiableAt one_ne_zero
  have hcov :=
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hGf hGg Filter.univ_mem hgrad_ev
  rw [TauCeti.Manifold.laplaceBeltrami_def, TauCeti.Manifold.divergence_def, hcov,
    ← TauCeti.Manifold.divergence_def, ← TauCeti.Manifold.laplaceBeltrami_def,
    TauCeti.Manifold.laplaceBeltrami_const]

/-- **Step 1 (pointwise derivative of `‖\vec{H}‖`)**: on a weakly convex biharmonic hypersurface
in a space form of constant sectional curvature `c`, `d(‖\vec{H}‖)(p) = 0` at every non-minimal
point `p ∈ nonMinimalLocus φ` (`main.tex:162-186` and `main.tex:217`). -/
theorem mfderiv_meanCurvatureNorm_eq_zero [J.Boundaryless] {c : ℝ}
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ) {p : M}
    (hp : p ∈ nonMinimalLocus (I := I) (J := J) φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMapAt I J φ p) :
    mfderiv I 𝓘(ℝ) (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖) p = 0 := by
  rcases (isWeaklyConvexHypersurface_def (I := I) (J := J) φ).mp hwc with ⟨hφ, hcodim, -⟩
  have hφ2p : ContMDiffAt I J 2 φ p := φ.contMDiff.contMDiffAt.of_le (by simp)
  have hH_orth : ∀ y : M, TauCeti.Manifold.meanCurvatureVector I J φ y ∈
      (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ :=
    fun y ↦ meanCurvatureVector_mem_orthogonal hφ y
  have hp_ne : TauCeti.Manifold.meanCurvatureVector I J φ p ≠ 0 :=
    (mem_nonMinimalLocus_iff (I := I) (J := J) φ p).mp hp
  obtain ⟨hν_mem, hν_norm, hν_pos⟩ :=
    nonneg_inner_secondFundamentalForm_unitMeanCurvatureNormal hm hwc hp_ne
  let ν : TangentSpace J (φ p) :=
    (‖TauCeti.Manifold.meanCurvatureVector I J φ p‖)⁻¹ •
      TauCeti.Manifold.meanCurvatureVector I J φ p
  let A := TauCeti.Manifold.immersionShapeOperator I J φ p ν
  have hA : A.IsSymmetric :=
    fun u w ↦ TauCeti.Manifold.inner_immersionShapeOperator_comm hφ2p ν u w
  let hn : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (I := I) p
  let b := hA.eigenvectorBasis hn
  have hspec : ∀ k, A (b k) = (hA.eigenvalues hn k) • b k :=
    fun k ↦ hA.apply_eigenvectorBasis hn k
  have heig_nn : ∀ k, 0 ≤ hA.eigenvalues hn k :=
    (isWeaklyConvexAt_iff_nonneg_eigenvalues hφ2p ν).mp hν_pos
  have heq := (isBiharmonicMapAt_iff_spaceForm_equations hcurv hm hφ p b).mp hbi
  have hcodim1 : Module.finrank ℝ (LinearMap.range (mfderiv I J φ p).toLinearMap)ᗮ = 1 :=
    (TauCeti.Manifold.finrank_orthogonal_range_mfderiv_eq_one_iff hφ p).mpr hcodim
  let Hnorm : M → ℝ := fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖
  have hH_pos : 0 < Hnorm p := norm_pos_iff.mpr hp_ne
  have hm_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hm
  have hbasis_zero : ∀ k, mvfderiv I Hnorm p (b k) = 0 := by
    intro k
    have hinner := congrArg (fun w : TangentSpace I p ↦ inner ℝ w (b k)) heq.2
    rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      mgradient_norm_sq_meanCurvature_eq_smul φ hp,
      real_inner_smul_left, TauCeti.Manifold.inner_mgradient] at hinner
    have hsum : ∑ i, inner ℝ (TauCeti.Manifold.immersionShapeOperator I J φ p
          (TauCeti.Manifold.normalCovDeriv I J φ
            (TauCeti.Manifold.meanCurvatureVector I J φ) p (b i)) (b i)) (b k) =
        hA.eigenvalues hn k * mvfderiv I Hnorm p (b k) := by
      have hterm : ∀ i, inner ℝ (TauCeti.Manifold.immersionShapeOperator I J φ p
            (TauCeti.Manifold.normalCovDeriv I J φ
              (TauCeti.Manifold.meanCurvatureVector I J φ) p (b i)) (b i)) (b k) =
          if i = k then hA.eigenvalues hn k * mvfderiv I Hnorm p (b k) else 0 := by
        intro i
        rw [TauCeti.Manifold.inner_immersionShapeOperator_apply hφ2p]
        have hII : TauCeti.Manifold.manifoldSecondFundamentalForm I J φ p (b i) (b k) =
            inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ p (b i) (b k)) ν •
              ν :=
          TauCeti.Manifold.eq_inner_smul_of_finrank_orthogonal_eq_one hcodim1 hν_mem hν_norm
            (TauCeti.Manifold.manifoldSecondFundamentalForm_mem_orthogonal φ p _ _)
        have hcoeff : inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ p
              (b i) (b k)) ν = if i = k then hA.eigenvalues hn k else 0 := by
          rw [← TauCeti.Manifold.inner_immersionShapeOperator_apply hφ2p ν (b i) (b k)]
          change inner ℝ (A (b i)) (b k) = _
          rw [hspec i, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal i k]
          split_ifs with hik <;> simp [hik]
        rw [hII, hcoeff]
        split_ifs with hik
        · subst hik
          rw [real_inner_smul_left]
          dsimp only [ν, Hnorm]
          rw [real_inner_comm, ← mvfderiv_norm_eq_inner_normalCovDeriv hφ
            (contMDiff_meanCurvatureVector φ) hH_orth hp_ne (b i)]
        · simp
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [sum_inner, hsum] at hinner
    have hfac : (2 * (Module.finrank ℝ E : ℝ) * Hnorm p + 4 * hA.eigenvalues hn k) *
        mvfderiv I Hnorm p (b k) = 0 := by
      linarith
    have hcoeff_pos : 0 < 2 * (Module.finrank ℝ E : ℝ) * Hnorm p + 4 * hA.eigenvalues hn k := by
      have h1 : 0 < 2 * (Module.finrank ℝ E : ℝ) * Hnorm p := by positivity
      have h2 : 0 ≤ 4 * hA.eigenvalues hn k := mul_nonneg (by norm_num) (heig_nn k)
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left hcoeff_pos.ne'
  rw [← TauCeti.mvfderiv_eq_zero_iff]
  ext u
  rw [zero_apply, ← b.sum_repr' u, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [map_smul, hbasis_zero k, smul_zero]

/-- **Step 1 (gradient of `‖\vec{H}‖`)**: `mgradient I (fun y ↦ ‖\vec{H}(y)‖) p = 0` at every
`p ∈ nonMinimalLocus φ`. -/
theorem mgradient_meanCurvatureNorm_eq_zero [J.Boundaryless] {c : ℝ}
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ) {p : M}
    (hp : p ∈ nonMinimalLocus (I := I) (J := J) φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMapAt I J φ p) :
    mgradient I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖) p = 0 := by
  rw [TauCeti.Manifold.mgradient_eq_zero_iff, TauCeti.mvfderiv_eq_zero_iff]
  exact mfderiv_meanCurvatureNorm_eq_zero hcurv hm hwc hp hbi

/-- **Step 1 (`H` is constant on every connected component `B₁` of `B = nonMinimalLocus φ`)**
(`main.tex:160-191`, `main.tex:217`). -/
theorem meanCurvatureNorm_eq_const_on_connectedComponentIn [J.Boundaryless] {c : ℝ}
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMap I J φ)
    {p q : M} (hp : p ∈ nonMinimalLocus (I := I) (J := J) φ)
    (hq : q ∈ connectedComponentIn (nonMinimalLocus (I := I) (J := J) φ) p) :
    ‖TauCeti.Manifold.meanCurvatureVector I J φ q‖ =
      ‖TauCeti.Manifold.meanCurvatureVector I J φ p‖ := by
  let B := nonMinimalLocus (I := I) (J := J) φ
  let Hnorm : M → ℝ := fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖
  have hB_open : IsOpen B := isOpen_nonMinimalLocus φ
  have hmd : MDifferentiableOn I 𝓘(ℝ) Hnorm B :=
    ((contMDiffOn_meanCurvatureNorm φ).mdifferentiableOn (by simp))
  have hzero : ∀ y ∈ B, mfderiv I 𝓘(ℝ) Hnorm y = 0 := fun y hy ↦
    mfderiv_meanCurvatureNorm_eq_zero hcurv hm hwc hy
      ((TauCeti.Manifold.isBiharmonicMap_iff_forall_isBiharmonicMapAt.mp hbi) y)
  let U : Set M := {y ∈ B | Hnorm y = Hnorm p}
  let V : Set M := {y ∈ B | Hnorm y ≠ Hnorm p}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hev := hmd.eventuallyEq_const_of_mfderiv_eq_zero hB_open hzero hy.1
    filter_upwards [hB_open.mem_nhds hy.1, hev] with z hzB hzy
    exact ⟨hzB, hzy.trans hy.2⟩
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hev := hmd.eventuallyEq_const_of_mfderiv_eq_zero hB_open hzero hy.1
    filter_upwards [hB_open.mem_nhds hy.1, hev] with z hzB hzy
    exact ⟨hzB, fun hzp ↦ hy.2 (hzy.symm.trans hzp)⟩
  have hsub : connectedComponentIn B p ⊆ U ∪ V := by
    intro y hy
    have hyB : y ∈ B := connectedComponentIn_subset B p hy
    by_cases h : Hnorm y = Hnorm p
    · exact Or.inl ⟨hyB, h⟩
    · exact Or.inr ⟨hyB, h⟩
  have hpU : p ∈ connectedComponentIn B p ∩ U := ⟨mem_connectedComponentIn hp, hp, rfl⟩
  have hqB : q ∈ B := connectedComponentIn_subset B p hq
  by_contra hne
  obtain ⟨y, -, hyU, hyV⟩ :=
    isPreconnected_connectedComponentIn U V hU_open hV_open hsub ⟨p, hpU⟩ ⟨q, hq, hqB, hne⟩
  exact hyV.2 hyU.2

/-- **Equation `(3.4)` / `\label{eq1}`** (`main.tex:197`, `main.tex:217`): at every point `p`
of the non-minimal locus `B` of a weakly convex biharmonic hypersurface in constant curvature `c`,
`Δ ‖\vec{H}‖²(p) = 0`. -/
theorem laplaceBeltrami_norm_sq_meanCurvature_eq_zero [J.Boundaryless] {c : ℝ}
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMap I J φ)
    {p : M} (hp : p ∈ nonMinimalLocus (I := I) (J := J) φ) :
    laplaceBeltrami I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) p = 0 := by
  let Hnorm : M → ℝ := fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖
  have hmd : MDifferentiableOn I 𝓘(ℝ) Hnorm (nonMinimalLocus (I := I) (J := J) φ) :=
    (contMDiffOn_meanCurvatureNorm φ).mdifferentiableOn (by simp)
  have hev_norm : Hnorm =ᶠ[𝓝 p] fun _ ↦ Hnorm p :=
    hmd.eventuallyEq_const_of_mfderiv_eq_zero (isOpen_nonMinimalLocus φ)
      (fun y hy ↦ mfderiv_meanCurvatureNorm_eq_zero hcurv hm hwc hy
        ((TauCeti.Manifold.isBiharmonicMap_iff_forall_isBiharmonicMapAt.mp hbi) y))
      hp
  have hev_sq : (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) =ᶠ[𝓝 p]
      fun _ ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ p‖ ^ 2 := by
    filter_upwards [hev_norm] with y hy
    change Hnorm y ^ 2 = Hnorm p ^ 2
    rw [hy]
  exact laplaceBeltrami_eq_zero_of_eventuallyEq_const
    (contMDiff_norm_sq_pullback φ (contMDiff_meanCurvatureVector φ)) hev_sq

/-! ### 2. Theorem 1: Euclidean / flat space-form rigidity -/

/-- **Inequality `(3.5)` / `\label{ine2}`** (`main.tex:201-205`): on a weakly convex biharmonic
hypersurface in a zero-curvature space form (`c = 0`), at any non-minimal point `p`,
`2 m ‖\vec{H}(p)‖⁴ ≤ Δ ‖\vec{H}‖²(p)`. (In `main.tex:205`, the author writes `n` for the
hypersurface dimension `m`.) -/
theorem laplaceBeltrami_norm_sq_meanCurvature_ge_of_flat [J.Boundaryless]
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) 0)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ) {p : M}
    (hp : p ∈ nonMinimalLocus (I := I) (J := J) φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMapAt I J φ p) :
    2 * (Module.finrank ℝ E : ℝ) * ‖TauCeti.Manifold.meanCurvatureVector I J φ p‖ ^ 4 ≤
      laplaceBeltrami I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) p := by
  have hφ := ((isWeaklyConvexHypersurface_def (I := I) (J := J) φ).mp hwc).1
  have hφ2p : ContMDiffAt I J 2 φ p := φ.contMDiff.contMDiffAt.of_le (by simp)
  have hH_orth : ∀ y : M, TauCeti.Manifold.meanCurvatureVector I J φ y ∈
      (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ :=
    fun y ↦ meanCurvatureVector_mem_orthogonal hφ y
  have hp_ne : TauCeti.Manifold.meanCurvatureVector I J φ p ≠ 0 :=
    (mem_nonMinimalLocus_iff (I := I) (J := J) φ p).mp hp
  obtain ⟨hν_mem, hν_norm, hν_pos⟩ :=
    nonneg_inner_secondFundamentalForm_unitMeanCurvatureNormal hm hwc hp_ne
  let Hvec := TauCeti.Manifold.meanCurvatureVector I J φ p
  let ν : TangentSpace J (φ p) := (‖Hvec‖)⁻¹ • Hvec
  have hH_pos : 0 < ‖Hvec‖ := norm_pos_iff.mpr hp_ne
  have hH_smul : Hvec = ‖Hvec‖ • ν := by
    dsimp only [ν]
    rw [smul_smul, mul_inv_cancel₀ hH_pos.ne', one_smul]
  let A := TauCeti.Manifold.immersionShapeOperator I J φ p ν
  have hA : A.IsSymmetric :=
    fun u w ↦ TauCeti.Manifold.inner_immersionShapeOperator_comm hφ2p ν u w
  let hn : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (I := I) p
  let b := hA.eigenvectorBasis hn
  have hspec : ∀ k, A (b k) = (hA.eigenvalues hn k) • b k :=
    fun k ↦ hA.apply_eigenvectorBasis hn k
  have hboch := laplaceBeltrami_norm_sq_normal hφ (contMDiff_meanCurvatureVector φ) hH_orth p b
  have heq1 := (isBiharmonicMapAt_iff_euclidean_equations hcurv hm hφ p b).mp hbi |>.1
  have hneg_lap : -TauCeti.Manifold.normalRoughLaplacian I J φ
        (TauCeti.Manifold.meanCurvatureVector I J φ) p =
      ∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I J φ p
        (TauCeti.Manifold.immersionShapeOperator I J φ p Hvec (b i)) (b i) :=
    sub_eq_zero.mp heq1
  have hinner_lap : -inner ℝ (TauCeti.Manifold.normalRoughLaplacian I J φ
        (TauCeti.Manifold.meanCurvatureVector I J φ) p) Hvec =
      ∑ i, ‖TauCeti.Manifold.immersionShapeOperator I J φ p Hvec (b i)‖ ^ 2 := by
    rw [← inner_neg_left, hneg_lap, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TauCeti.Manifold.inner_immersionShapeOperator_apply hφ2p Hvec _ (b i),
      TauCeti.Manifold.inner_immersionShapeOperator_comm hφ2p Hvec _ (b i),
      real_inner_self_eq_norm_sq]
  have hshape_norm : ∀ i,
      ‖TauCeti.Manifold.immersionShapeOperator I J φ p Hvec (b i)‖ ^ 2 =
        ‖Hvec‖ ^ 2 * (hA.eigenvalues hn i) ^ 2 := by
    intro i
    conv_lhs => rw [hH_smul, TauCeti.Manifold.immersionShapeOperator_smul, LinearMap.smul_apply]
    change ‖‖Hvec‖ • A (b i)‖ ^ 2 = _
    rw [hspec i, smul_smul, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one,
      sq_abs, mul_pow]
  have hsum_eig : ∑ i, hA.eigenvalues hn i = (Module.finrank ℝ E : ℝ) * ‖Hvec‖ := by
    have htr : ∑ i, hA.eigenvalues hn i =
        inner ℝ (∑ i, TauCeti.Manifold.manifoldSecondFundamentalForm I J φ p (b i) (b i)) ν := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← TauCeti.Manifold.inner_immersionShapeOperator_apply hφ2p ν (b i) (b i)]
      change hA.eigenvalues hn i = inner ℝ (A (b i)) (b i)
      rw [hspec i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
        mul_one]
    rw [htr, ← TauCeti.Manifold.tensionField_eq_sum_secondFundamentalForm (hφ.of_le (by simp)) p b]
    have htens : TauCeti.Manifold.tensionField I J φ p = (Module.finrank ℝ E : ℝ) • Hvec := by
      dsimp only [Hvec]
      rw [TauCeti.Manifold.meanCurvatureVector_def, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul]
    rw [htens, real_inner_smul_left]
    conv_lhs => rhs; rw [hH_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm,
      one_pow, mul_one]
  have hcs : (∑ i, hA.eigenvalues hn i) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * ∑ i, (hA.eigenvalues hn i) ^ 2 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
        (f := fun i ↦ hA.eigenvalues hn i))
  rw [hsum_eig] at hcs
  have hm_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hm
  have hnorm_sq_eig : (Module.finrank ℝ E : ℝ) * ‖Hvec‖ ^ 2 ≤
      ∑ i, (hA.eigenvalues hn i) ^ 2 := by
    nlinarith [sq_nonneg ‖Hvec‖]
  have hgrad_nn : 0 ≤ 2 * ∑ i, ‖TauCeti.Manifold.normalCovDeriv I J φ
      (TauCeti.Manifold.meanCurvatureVector I J φ) p (b i)‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hboch_eq : laplaceBeltrami I (fun y ↦ ‖TauCeti.Manifold.meanCurvatureVector I J φ y‖ ^ 2) p =
      2 * ∑ i, ‖TauCeti.Manifold.normalCovDeriv I J φ
        (TauCeti.Manifold.meanCurvatureVector I J φ) p (b i)‖ ^ 2 +
      2 * (‖Hvec‖ ^ 2 * ∑ i, (hA.eigenvalues hn i) ^ 2) := by
    have h2 : 2 * -inner ℝ (TauCeti.Manifold.normalRoughLaplacian I J φ
          (TauCeti.Manifold.meanCurvatureVector I J φ) p) Hvec =
        2 * (‖Hvec‖ ^ 2 * ∑ i, (hA.eigenvalues hn i) ^ 2) := by
      rw [hinner_lap]
      simp_rw [hshape_norm, ← Finset.mul_sum]
    dsimp only [Hvec] at h2 ⊢
    rw [hboch, sub_eq_add_neg, ← mul_neg, h2]
  have hineq2 : 2 * (Module.finrank ℝ E : ℝ) * ‖Hvec‖ ^ 4 ≤
      2 * (‖Hvec‖ ^ 2 * ∑ i, (hA.eigenvalues hn i) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq_eig (sq_nonneg ‖Hvec‖)
    nlinarith
  linarith

/-- **Theorem 1** (`\label{thm}`, `main.tex:91-94`, general zero-curvature ambient space form):
every weakly convex biharmonic hypersurface in a Riemannian manifold of constant sectional
curvature `0` is minimal (`\vec{H} = 0`). -/
theorem weaklyConvex_biharmonic_spaceForm_zero_isMinimal [J.Boundaryless]
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) 0)
    {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMap I J φ) (x : M) :
    TauCeti.Manifold.meanCurvatureVector I J φ x = 0 := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hm0 | hm_pos
  · exact meanCurvatureVector_eq_zero_of_finrank_eq_zero
      (((isWeaklyConvexHypersurface_def (I := I) (J := J) φ).mp hwc).1.of_le (by simp)) hm0 x
  · by_contra hx
    have hxB : x ∈ nonMinimalLocus (I := I) (J := J) φ :=
      (mem_nonMinimalLocus_iff (I := I) (J := J) φ x).mpr hx
    have hlap0 := laplaceBeltrami_norm_sq_meanCurvature_eq_zero hcurv hm_pos hwc hbi hxB
    have hlap_ge := laplaceBeltrami_norm_sq_meanCurvature_ge_of_flat hcurv hm_pos hwc hxB
      ((TauCeti.Manifold.isBiharmonicMap_iff_forall_isBiharmonicMapAt.mp hbi) x)
    have hpos : 0 < 2 * (Module.finrank ℝ E : ℝ) *
        ‖TauCeti.Manifold.meanCurvatureVector I J φ x‖ ^ 4 := by
      have hm_r : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hm_pos
      have hnorm_pos : 0 < ‖TauCeti.Manifold.meanCurvatureVector I J φ x‖ := norm_pos_iff.mpr hx
      positivity
    linarith

/-- **Theorem 1 (Euclidean specialization `M^m → ℝ^{m+1}`)** (`main.tex:91-94`): every weakly
convex biharmonic hypersurface in `EuclideanSpace ℝ (Fin (m + 1))` is minimal (and harmonic for
`0 < m`). -/
theorem weaklyConvex_biharmonic_euclidean_isMinimal (m : ℕ)
    {φ : C^∞⟮I, M; 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))), EuclideanSpace ℝ (Fin (m + 1))⟯}
    (hwc : IsWeaklyConvexHypersurface I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMap I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ) :
    (∀ x : M, TauCeti.Manifold.meanCurvatureVector I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ x = 0) ∧
    (0 < Module.finrank ℝ E →
      TauCeti.Manifold.IsHarmonicMap I 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ) := by
  have hmin : ∀ x : M, TauCeti.Manifold.meanCurvatureVector I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ x = 0 :=
    weaklyConvex_biharmonic_spaceForm_zero_isMinimal
      (TauCeti.hasConstantSectionalCurvature_euclideanSpace m) hwc hbi
  exact ⟨hmin, fun hm ↦ (isHarmonicMap_iff_meanCurvatureVector_eq_zero hm φ).mpr hmin⟩

/-! ### 3. Theorem 2: Nonpositive space-form rigidity (`c ≤ 0`) -/

/-- **Step 2 of Theorem 2 (`∇ \vec{H}(p) = 0`)** (`main.tex:221-226`): at any non-minimal point `p`
of a weakly convex biharmonic hypersurface in constant sectional curvature `c ≤ 0`, the pullback
covariant derivative of `\vec{H}` vanishes. -/
theorem pullbackCovDeriv_meanCurvature_eq_zero_of_nonpos [J.Boundaryless] {c : ℝ} (hc : c ≤ 0)
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMap I J φ)
    {p : M} (hp : p ∈ nonMinimalLocus (I := I) (J := J) φ)
    (u : TangentSpace I p) :
    TauCeti.Manifold.pullbackCovDeriv I J φ
      (TauCeti.Manifold.meanCurvatureVector I J φ) p u = 0 := by
  have hφ := ((isWeaklyConvexHypersurface_def (I := I) (J := J) φ).mp hwc).1
  have hlap0 := laplaceBeltrami_norm_sq_meanCurvature_eq_zero hcurv hm hwc hbi hp
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  have hboch := laplaceBeltrami_norm_sq_pullback φ (contMDiff_meanCurvatureVector φ) p b
  have hbi_p := (TauCeti.Manifold.isBiharmonicMap_iff_forall_isBiharmonicMapAt.mp hbi) p
  have hrough := (isBiharmonicMapAt_iff_pullbackRoughLaplacian_eq_mapCurvatureOperator hm φ p).mp
    hbi_p
  have hcurv_eq := mapCurvatureOperator_eq_smul_of_mem_orthogonal hcurv (hφ.of_le (by simp))
    (meanCurvatureVector_mem_orthogonal hφ p)
  have hinner_rough : inner ℝ (TauCeti.Manifold.pullbackRoughLaplacian I J φ
        (TauCeti.Manifold.meanCurvatureVector I J φ) p)
      (TauCeti.Manifold.meanCurvatureVector I J φ p) =
      c * (Module.finrank ℝ E : ℝ) *
        ‖TauCeti.Manifold.meanCurvatureVector I J φ p‖ ^ 2 := by
    rw [hrough, hcurv_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [hlap0, hinner_rough] at hboch
  have hgrad_nn : 0 ≤ 2 * ∑ i, ‖TauCeti.Manifold.pullbackCovDeriv I J φ
      (TauCeti.Manifold.meanCurvatureVector I J φ) p (b i)‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcurv_nn : 0 ≤ -(2 * (c * (Module.finrank ℝ E : ℝ) *
      ‖TauCeti.Manifold.meanCurvatureVector I J φ p‖ ^ 2)) := by
    have hnonpos : c * (Module.finrank ℝ E : ℝ) *
        ‖TauCeti.Manifold.meanCurvatureVector I J φ p‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hc (Nat.cast_nonneg _)) (sq_nonneg _)
    linarith
  have hsum_zero : ∑ i, ‖TauCeti.Manifold.pullbackCovDeriv I J φ
      (TauCeti.Manifold.meanCurvatureVector I J φ) p (b i)‖ ^ 2 = 0 := by
    linarith
  have hterm_zero : ∀ i, TauCeti.Manifold.pullbackCovDeriv I J φ
      (TauCeti.Manifold.meanCurvatureVector I J φ) p (b i) = 0 := fun i ↦
    norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sq_nonneg _).mp hsum_zero i (Finset.mem_univ i)))
  have hu : u = ∑ i, inner ℝ (b i) u • b i := (b.sum_repr' u).symm
  have hlin : ∀ s : Finset (Fin (Module.finrank ℝ (TangentSpace I p))),
      TauCeti.Manifold.pullbackCovDeriv I J φ
        (TauCeti.Manifold.meanCurvatureVector I J φ) p (∑ i ∈ s, inner ℝ (b i) u • b i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [TauCeti.Manifold.pullbackCovDeriv_zero_dir]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, TauCeti.Manifold.pullbackCovDeriv_add_dir,
        TauCeti.Manifold.pullbackCovDeriv_smul_dir, hterm_zero a, smul_zero, zero_add, ih]
  rw [hu]
  exact hlin Finset.univ

/-- **Theorem 2** (`\label{thm2}`, `main.tex:99-102`): every weakly convex biharmonic hypersurface
in a Riemannian manifold `N` of constant sectional curvature `c ≤ 0` is minimal (`\vec{H} = 0`). -/
theorem weaklyConvex_biharmonic_spaceForm_nonpos_isMinimal [J.Boundaryless] {c : ℝ} (hc : c ≤ 0)
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMap I J φ) (x : M) :
    TauCeti.Manifold.meanCurvatureVector I J φ x = 0 := by
  have hφ := ((isWeaklyConvexHypersurface_def (I := I) (J := J) φ).mp hwc).1
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hm0 | hm_pos
  · exact meanCurvatureVector_eq_zero_of_finrank_eq_zero (hφ.of_le (by simp)) hm0 x
  · by_contra hx
    have hxB : x ∈ nonMinimalLocus (I := I) (J := J) φ :=
      (mem_nonMinimalLocus_iff (I := I) (J := J) φ x).mpr hx
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hnab0 := fun i ↦ pullbackCovDeriv_meanCurvature_eq_zero_of_nonpos hc hcurv hm_pos hwc
      hbi hxB (b i)
    have hH_d : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
        (fun y ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) y
          (TauCeti.Manifold.meanCurvatureVector I J φ y)) x :=
      ((contMDiff_meanCurvatureVector φ).mdifferentiable (by simp)) x
    have hH_orth : ∀ᶠ y in 𝓝 x, TauCeti.Manifold.meanCurvatureVector I J φ y ∈
        (LinearMap.range (mfderiv I J φ y).toLinearMap)ᗮ :=
      Filter.Eventually.of_forall fun y ↦ meanCurvatureVector_mem_orthogonal hφ y
    have hdiag : ∀ i, inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm I J φ x (b i) (b i))
        (TauCeti.Manifold.meanCurvatureVector I J φ x) = 0 := by
      intro i
      have h0 := congrArg (fun w : TangentSpace J (φ x) ↦ inner ℝ w (mfderiv I J φ x (b i)))
        (hnab0 i)
      have hperp : inner ℝ (TauCeti.Manifold.normalCovDeriv I J φ
            (TauCeti.Manifold.meanCurvatureVector I J φ) x (b i))
          (mfderiv I J φ x (b i)) = 0 := by
        rw [real_inner_comm]
        exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ _)
          (TauCeti.Manifold.normalCovDeriv_mem_orthogonal φ _ x (b i))
      rw [inner_zero_left, TauCeti.Manifold.pullback_leviCivitaConnection_normal_eq_weingarten hφ
        hH_d hH_orth (b i), inner_add_left, inner_neg_left, hperp, add_zero, neg_eq_zero,
        hφ.inner_mfderiv x, TauCeti.Manifold.inner_immersionShapeOperator_apply
          (φ.contMDiff.contMDiffAt.of_le (by simp))] at h0
      exact h0
    have htrace : (Module.finrank ℝ E : ℝ) *
        ‖TauCeti.Manifold.meanCurvatureVector I J φ x‖ ^ 2 = 0 := by
      have htens : TauCeti.Manifold.tensionField I J φ x =
          (Module.finrank ℝ E : ℝ) • TauCeti.Manifold.meanCurvatureVector I J φ x := by
        rw [TauCeti.Manifold.meanCurvatureVector_def, smul_smul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), one_smul]
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← htens,
        TauCeti.Manifold.tensionField_eq_sum_secondFundamentalForm (hφ.of_le (by simp)) x b,
        sum_inner]
      exact Finset.sum_eq_zero fun i _ ↦ hdiag i
    have hm_r : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hm_pos
    have hnorm_sq_pos : 0 < ‖TauCeti.Manifold.meanCurvatureVector I J φ x‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hx) 2
    nlinarith

/-- **Theorem 2 (`IsHarmonicMap` form)** (`main.tex:99-102`): for `0 < dim M`, every weakly convex
biharmonic hypersurface in a space form of constant sectional curvature `c ≤ 0` is harmonic. -/
theorem weaklyConvex_biharmonic_spaceForm_nonpos_isHarmonicMap [J.Boundaryless] {c : ℝ}
    (hc : c ≤ 0)
    (hcurv : (leviCivitaConnection J N).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection J) c)
    (hm : 0 < Module.finrank ℝ E) {φ : C^∞⟮I, M; J, N⟯}
    (hwc : IsWeaklyConvexHypersurface I J φ)
    (hbi : TauCeti.Manifold.IsBiharmonicMap I J φ) :
    TauCeti.Manifold.IsHarmonicMap I J φ :=
  (isHarmonicMap_iff_meanCurvatureVector_eq_zero hm φ).mpr
    (weaklyConvex_biharmonic_spaceForm_nonpos_isMinimal hc hcurv hwc hbi)

/-- **Theorem 2 (Hyperbolic upper-half-space specialization)** (`main.tex:99-102`): every weakly
convex biharmonic hypersurface in `(UpperHalfSpace (ℝ^m), hyperbolicModelMetric m b)` with
constant sectional curvature `b < 0` is minimal. -/
theorem weaklyConvex_biharmonic_hyperbolicModel_isMinimal (m : ℕ) {b : ℝ} (hb : b < 0) :
    let _ : RiemannianBundle (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin m)) ↦
        TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) x) :=
      ⟨(TauCeti.hyperbolicModelMetric m hb).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) ∞
        (WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ))
        (fun x : UpperHalfSpace (EuclideanSpace ℝ (Fin m)) ↦
          TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) x) :=
      Bundle.instIsContMDiffRiemannianBundle (TauCeti.hyperbolicModelMetric m hb)
    ∀ (φ : C^∞⟮I, M; 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)),
        UpperHalfSpace (EuclideanSpace ℝ (Fin m))⟯),
      IsWeaklyConvexHypersurface I 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) φ →
      TauCeti.Manifold.IsBiharmonicMap I 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) φ →
      ∀ x : M, TauCeti.Manifold.meanCurvatureVector I
        𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin m) × ℝ)) φ x = 0 := by
  intro _ _ φ hwc hbi x
  exact weaklyConvex_biharmonic_spaceForm_nonpos_isMinimal hb.le
    (TauCeti.hasConstantSectionalCurvature_hyperbolicModel m hb) hwc hbi x

end Rigidity

/-! ### 4. Joint non-vacuity and concrete curved-hypersurface witnesses -/

section ConcreteWitnesses

/-- **Flat hyperplane witness (`ℝ^m ↪ ℝ^{m+1}`)**: for every `m : ℕ`, the standard linear
isometric embedding `euclideanSpaceIncl m (m + 1)` jointly satisfies `IsWeaklyConvexHypersurface`,
`IsBiharmonicMap`, and minimality (`meanCurvatureVector = 0`). -/
theorem flatHyperplane_weaklyConvex_biharmonic_isMinimal (m : ℕ) :
    let φ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m);
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))), EuclideanSpace ℝ (Fin (m + 1))⟯ :=
      ⟨euclideanSpaceIncl m (m + 1),
        (isIsometricEmbedding_euclideanSpaceIncl (Nat.le_succ m)).contMDiff⟩
    IsWeaklyConvexHypersurface 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ ∧
      TauCeti.Manifold.IsBiharmonicMap 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ ∧
      ∀ x : EuclideanSpace ℝ (Fin m),
        TauCeti.Manifold.meanCurvatureVector 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ x = 0 := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := euclideanSpaceIncl m (m + 1)
        map_add' := fun a b ↦ by
          ext i
          simp only [euclideanSpaceIncl_apply, PiLp.add_apply]
          split_ifs <;> simp
        map_smul' := fun (c : ℝ) a ↦ by
          ext i
          simp only [euclideanSpaceIncl_apply, PiLp.smul_apply, RingHom.id_apply,
            smul_eq_mul]
          split_ifs <;> simp }
  let φ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin m)), EuclideanSpace ℝ (Fin m);
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))), EuclideanSpace ℝ (Fin (m + 1))⟯ :=
    ⟨euclideanSpaceIncl m (m + 1),
      (isIsometricEmbedding_euclideanSpaceIncl (Nat.le_succ m)).contMDiff⟩
  have hφ : IsIsometricImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ φ :=
    (isIsometricEmbedding_euclideanSpaceIncl (Nat.le_succ m)).isIsometricImmersion
  have hII0 : ∀ (x : EuclideanSpace ℝ (Fin m))
      (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x),
      TauCeti.Manifold.manifoldSecondFundamentalForm 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ x u v = 0 := by
    intro x u v
    let V : Π y : EuclideanSpace ℝ (Fin m), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) y :=
      fun _ ↦ v
    have hV : MDiffAt (T% V) x :=
      ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
        (V := V)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
    rw [show v = V x from rfl, TauCeti.Manifold.manifoldSecondFundamentalForm_eq_of_section
      ((hφ.contMDiff.of_le (by simp)) x) hV u]
    let C : Π y : EuclideanSpace ℝ (Fin (m + 1)),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) y :=
      fun _ ↦ L (NormedSpace.fromTangentSpace x v)
    have hconst : ∀ y : EuclideanSpace ℝ (Fin m),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
          (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))) y (V y) = C (φ y) := by
      intro y
      rw [mfderiv_eq_fderiv, show (φ : EuclideanSpace ℝ (Fin m) →
        EuclideanSpace ℝ (Fin (m + 1))) = L from rfl, L.hasFDerivAt.fderiv]
      rfl
    set γ := maximalGeodesic 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) x u
    have hcurve_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
        ((φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))) ∘ γ) 0 :=
      (hφ.mdifferentiableAt (by simp) _).comp 0
        ((isGeodesicCurveOnFrom_maximalGeodesic (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x u
          ).hasMFDerivAt_zero
            (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).mdifferentiableAt
    have hsec_md : MDiffAt (T% C) ((φ ∘ γ) 0) :=
      ((contMDiffAt_vectorSpace_iff_contDiffAt (n := (1 : ℕ∞ω))
        (V := C)).2 contDiffAt_const).mdifferentiableAt one_ne_zero
    have hamb : TauCeti.Manifold.ambientCovDerivAlong 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ V x u = 0 := by
      rw [TauCeti.Manifold.ambientCovDerivAlong_def]
      have hfun : (fun t ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
          (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)))
          (γ t) (V (γ t))) = fun t ↦ C ((φ ∘ γ) t) :=
        funext fun _ ↦ hconst _
      have h0 : CovariantDerivative.alongCurve
          (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) _)
          (φ ∘ γ) (fun t ↦ C ((φ ∘ γ) t)) 0 = 0 := by
        rw [CovariantDerivative.alongCurve_pullback
            (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) _)
            (φ ∘ γ) C (hasMFDerivAt_curveVelocity hcurve_md) hsec_md,
          leviCivitaConnection_const_model_space, zero_apply]
      change CovariantDerivative.alongCurve
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) _) (φ ∘ γ) _ 0 = 0
      rw [hfun]
      exact h0
    rw [hamb, map_zero]
  let e_last : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1
  let ν : Π x : EuclideanSpace ℝ (Fin m),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (φ x) :=
    fun x ↦ (NormedSpace.fromTangentSpace (φ x)).symm e_last
  have hν_orth : ∀ x, ν x ∈ (LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ x).toLinearMap)ᗮ := by
    intro x
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    change inner ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))) x w) (ν x) = 0
    rw [mfderiv_eq_fderiv, show (φ : EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))) = L from rfl, L.hasFDerivAt.fderiv]
    change inner ℝ (L (NormedSpace.fromTangentSpace x w)) e_last = 0
    rw [EuclideanSpace.inner_single_right, one_mul]
    simp only [starRingEnd_apply, star_trivial]
    change euclideanSpaceIncl m (m + 1)
      (NormedSpace.fromTangentSpace x w) (Fin.last m) = 0
    rw [euclideanSpaceIncl_apply]
    split_ifs with h
    · simp at h
    · rfl
  have hν_norm : ∀ x, ‖ν x‖ = 1 := fun x ↦ by
    rw [norm_tangentSpace_vectorSpace]
    dsimp only [ν, e_last]
    rw [ContinuousLinearEquiv.apply_symm_apply, norm_eq_sqrt_real_inner,
      EuclideanSpace.inner_single_right]
    simp
  have hcodim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    simp only [finrank_euclideanSpace_fin]
  have hwc : IsWeaklyConvexHypersurface 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ :=
    isWeaklyConvexHypersurface_of_normal hφ hcodim ν hν_orth hν_norm
      fun x u ↦ by rw [hII0 x u u, inner_zero_left]
  have hH0 : ∀ x, TauCeti.Manifold.meanCurvatureVector 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ x = 0 := by
    intro x
    rw [TauCeti.Manifold.meanCurvatureVector_def,
      TauCeti.Manifold.tensionField_eq_sum_secondFundamentalForm (hφ.of_le (by simp)) x
        (stdOrthonormalBasis ℝ _)]
    simp [hII0]
  have hbi : TauCeti.Manifold.IsBiharmonicMap 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [TauCeti.Manifold.isBiharmonicMap_iff]
      intro x
      have hdim0 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x) = 0 := by
        simp [TauCeti.finrank_tangentSpace]
      have hcard0 : Fintype.card (Fin 0) = 0 := by simp
      let b0 := (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x)).reindex
        (finCongr hdim0)
      have htens0 : TauCeti.Manifold.tensionField 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) φ = 0 := by
        funext y
        rw [TauCeti.Manifold.tensionField_eq_sum_secondFundamentalForm (hφ.of_le (by simp)) y
          (stdOrthonormalBasis ℝ _)]
        simp [hII0]
      rw [TauCeti.Manifold.bitensionField_def, htens0, TauCeti.Manifold.jacobiOperator_zero]
    · have hm_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
        simpa [finrank_euclideanSpace_fin] using hm
      exact ((isHarmonicMap_iff_meanCurvatureVector_eq_zero hm_pos φ).mpr hH0).isBiharmonicMap
  exact ⟨hwc, hbi, hH0⟩

/-- **Spherical curved non-biharmonic witness (`S^m ↪ ℝ^{m+1}`, `1 ≤ m`)**: the round unit sphere
with its inward unit normal `-sphereOutwardNormal m p` is a weakly convex hypersurface with
everywhere nonzero mean curvature (`‖\vec{H}‖ = 1`), hence is not biharmonic. -/
theorem roundSphere_weaklyConvex_not_biharmonic (m : ℕ) (hm : 1 ≤ m) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let hι : ContMDiff (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
          EuclideanSpace ℝ (Fin (m + 1))) :=
      (isIsometricEmbedding_coe_sphere_euclideanSpace m).contMDiff.of_le le_top
    let φ : C^∞⟮𝓡 m, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1;
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))), EuclideanSpace ℝ (Fin (m + 1))⟯ :=
      ⟨Subtype.val, hι⟩
    IsWeaklyConvexHypersurface (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        TauCeti.Manifold.meanCurvatureVector (𝓡 m)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ p ≠ 0) ∧
      ¬ TauCeti.Manifold.IsBiharmonicMap (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hφ : IsIsometricImmersion (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) :=
    (isIsometricEmbedding_coe_sphere_euclideanSpace m).isIsometricImmersion.of_le le_top
  let φ : C^∞⟮𝓡 m, Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1;
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))), EuclideanSpace ℝ (Fin (m + 1))⟯ :=
    ⟨Subtype.val, hφ.contMDiff⟩
  have hcodim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    simp only [finrank_euclideanSpace_fin]
  have hwc : IsWeaklyConvexHypersurface (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ := by
    refine isWeaklyConvexHypersurface_of_normal hφ hcodim
      (fun p ↦ -TauCeti.Manifold.sphereOutwardNormal m p)
      (fun p ↦ Submodule.neg_mem _ (TauCeti.Manifold.sphereOutwardNormal_mem_orthogonal m p))
      (fun p ↦ by rw [norm_neg, TauCeti.Manifold.norm_sphereOutwardNormal])
      (fun p u ↦ ?_)
    change 0 ≤ inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm (𝓡 m)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) Subtype.val p u u)
      (-TauCeti.Manifold.sphereOutwardNormal m p)
    rw [inner_neg_right, ← TauCeti.Manifold.scalarSecondFundamentalForm_def,
      TauCeti.Manifold.scalarSecondFundamentalForm_sphere, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hφ_coe : IsIsometricImmersion (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
        EuclideanSpace ℝ (Fin (m + 1))) := hφ
  have hH_ne : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      TauCeti.Manifold.meanCurvatureVector (𝓡 m)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ p ≠ 0 := by
    intro p hH0
    let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 m) p)
    have hinner : inner ℝ (TauCeti.Manifold.meanCurvatureVector (𝓡 m)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) φ p)
        (TauCeti.Manifold.sphereOutwardNormal m p) = -1 := by
      rw [TauCeti.Manifold.meanCurvatureVector_def, real_inner_smul_left,
        TauCeti.Manifold.tensionField_eq_sum_secondFundamentalForm (hφ_coe.of_le (by simp)) p b,
        sum_inner]
      have hneg : ∑ i, inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm (𝓡 m)
            𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (φ : _ → _) p (b i) (b i))
          (TauCeti.Manifold.sphereOutwardNormal m p) =
          -TauCeti.Manifold.scalarMeanCurvature (𝓡 m)
            𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) Subtype.val p
            (TauCeti.Manifold.sphereOutwardNormal m p) := by
        rw [TauCeti.Manifold.scalarMeanCurvature_def, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TauCeti.Manifold.scalarSecondFundamentalForm_def, neg_neg]
        rfl
      change (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ)⁻¹ *
        ∑ i, inner ℝ (TauCeti.Manifold.manifoldSecondFundamentalForm (𝓡 m)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (φ : _ → _) p (b i) (b i))
        (TauCeti.Manifold.sphereOutwardNormal m p) = -1
      rw [hneg, TauCeti.Manifold.scalarMeanCurvature_sphere, finrank_euclideanSpace_fin]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hm_ne]
    rw [hH0, inner_zero_left] at hinner
    norm_num at hinner
  refine ⟨hwc, hH_ne, fun hbi ↦ ?_⟩
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  exact hH_ne p₀ ((weaklyConvex_biharmonic_euclidean_isMinimal m hwc hbi).1 p₀)

end ConcreteWitnesses

end Papers.arxiv_1305_7198

end
