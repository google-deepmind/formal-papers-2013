module

public import PaperLib.MeasureTheory.MeasurableSpace.TensorClosed
public import PaperLib.Probability.Kernel.PerfectDisintegration
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Conditioning
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Processes, Joint Normal Disintegration, and Bayesian Function Models

Formalizes Sections 6.2, 6.3, and 7 of Culbertson and Sturtz,
*Bayesian Machine Learning via Category Theory* (`arXiv:1312.1445v1`, December 2013, Public Domain):

1. **Function-Space Restriction and Gaussian Processes (Section 6.2, Definition 13)**:
   `restrictSubset`, `restrictFinset`, `restrictSubsetEquivFin`, `IsGaussianProcessOnFunc`,
   `gaussianProcessOnFunc`, coordinate marginals/means/covariances, path-law uniqueness
   (`eq_gaussianProcessOnFunc_of_isGaussianProcessOnFunc`), and covariance-kernel erratum witnesses.
2. **Gaussian Processes via Joint Normal Distributions (Section 6.3)**:
   `jointNormalMeasure`, block Gaussian disintegration `compProd_gaussianCondKernel_eq_jointNormal`,
   marginals, invertible Schur-complement specialization `gaussianCondKernel_eq_of_isUnit`, and
   mutual Bayesian inversion `jointNormal_isBayesianInverse`.
3. **Nonparametric and Parametric Bayesian Models (Section 7, Examples 14 and 15)**:
   `tensorSlicePrior`, `nonparamNoiseFreeSampling`, `whiteNoiseCov`, `whiteNoiseGPKernel`,
   `nonparamNoisySampling`, `affineParametricMap`, `ellipticParametricMap`, and `paramSampling`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1312_1445`:
- `restrictSubset`, `restrictFinset`, `restrictSubsetEquivFin`
- `IsGaussianProcessOnFunc`, `gaussianProcessOnFunc`,
  `isGaussianProcessOnFunc_gaussianProcessOnFunc`, `map_evalAt_isGaussianProcessOnFunc`,
  `integral_evalAt_isGaussianProcessOnFunc`, `covariance_evalAt_isGaussianProcessOnFunc`,
  `eq_gaussianProcessOnFunc_of_isGaussianProcessOnFunc`, `exists_isCovarianceKernel_neg_entry`,
  `exists_nonneg_symm_twoMinor_not_isCovarianceKernel`
- `jointNormalMeasure`, `compProd_gaussianCondKernel_eq_jointNormal`, `jointNormal_fst`,
  `jointNormal_snd`, `gaussianCondKernel_comp_marginal`, `gaussianCondKernel_eq_of_isUnit`,
  `jointNormal_isBayesianInverse`
- `tensorSlicePrior`, `nonparamNoiseFreeSampling`,
  `nonparamNoiseFreeSampling_comp_tensorSlicePrior`, `whiteNoiseCov`,
  `isCovarianceKernel_whiteNoiseCov`, `whiteNoiseGPKernel`, `evalAt_comp_whiteNoiseGPKernel`,
  `whiteNoiseGPKernel_comp_gaussianProcessOnFunc`, `nonparamNoisySampling`,
  `nonparamNoisySampling_comp_tensorSlicePrior`, `affineParametricMap`, `ellipticParametricMap`,
  `paramSampling`

## Source correspondence

- `bmlvct.tex`:
  - Section 6.2 (Gaussian processes, Definition 13, inclusion/GP diagrams, mean and covariance
    equations): `restrictSubset`, `IsGaussianProcessOnFunc`, `gaussianProcessOnFunc`,
    `integral_evalAt_isGaussianProcessOnFunc`, `covariance_evalAt_isGaussianProcessOnFunc`.
  - Section 6.3 (joint normal distributions and conditional disintegration):
    `jointNormalMeasure`, `compProd_gaussianCondKernel_eq_jointNormal`,
    `gaussianCondKernel_eq_of_isUnit`, `jointNormal_isBayesianInverse`.
  - Section 7 (sampling distributions, Examples 14 and 15, nonparametric noise-free/noisy and
    parametric Bayesian models): `tensorSlicePrior`, `nonparamNoiseFreeSampling`,
    `whiteNoiseGPKernel`, `nonparamNoisySampling`, `affineParametricMap`, `ellipticParametricMap`,
    `paramSampling`.

## Formalization notes

- **Section 6.2 covariance assumptions**: the source requires `k(x, z) ≥ 0`, symmetry, and
  `k(x, x) k(z, z) - k(x, z)^2 ≥ 0` for all `x, z ∈ X`. Nonnegativity is not necessary
  (`exists_isCovarianceKernel_neg_entry`: `k(x, z) = x * z` has `k(-1, 1) = -1 < 0`), and all
  three conditions together are not sufficient for `3 × 3` positive semidefiniteness
  (`exists_nonneg_symm_twoMinor_not_isCovarianceKernel`). All GP results use
  `ProbabilityTheory.IsCovarianceKernel`.
- **Section 7.1.1 intermediate graph space & Section 7.1.2 `1_X ⊗ N`**: because `x ↦ (x, x)` is
  not measurable into `TensorProd ℝ ℝ` (`not_measurable_diag_tensorProd_real`),
  `nonparamNoiseFreeSampling` factors through `MeasurableFunc X (X × Y)`, and
  `nonparamNoisySampling` maps `TensorProd X (MeasurableFunc X ℝ)` directly to `X × ℝ`.
- **Section 7.1.2 display equation**: the normalization factor `k(f(x), f(x))` in `bmlvct.tex`
  is corrected to `k(x, x)`.
-/

@[expose] public section

namespace Papers.arxiv_1312_1445

open Complex Finset Matrix MeasureTheory ProbabilityTheory MeasurableSpace Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Function-Space Restriction Maps (Section 6.2) -/

section Restrictions

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Restriction of a measurable function `f : MeasurableFunc X Y` to a subset `X₀ ⊆ X` equipped
with the subtype σ-algebra (`Y^ι : Y^X → Y^{X₀}`). -/
def restrictSubset (X₀ : Set X) (f : MeasurableFunc X Y) : MeasurableFunc X₀ Y :=
  ⟨f ∘ Subtype.val, f.measurable.comp measurable_subtype_coe⟩

/-- Definitional expansion of `restrictSubset`. -/
theorem restrictSubset_def (X₀ : Set X) (f : MeasurableFunc X Y) :
    restrictSubset X₀ f = ⟨f ∘ Subtype.val, f.measurable.comp measurable_subtype_coe⟩ := rfl

/-- Evaluation of `restrictSubset X₀ f` at `x : X₀`. -/
@[simp, grind =]
theorem restrictSubset_apply (X₀ : Set X) (f : MeasurableFunc X Y) (x : X₀) :
    restrictSubset X₀ f x = f x.1 := rfl

/-- The restriction map `restrictSubset X₀ : MeasurableFunc X Y → MeasurableFunc X₀ Y` is
measurable. -/
@[fun_prop]
theorem measurable_restrictSubset (X₀ : Set X) :
    Measurable (restrictSubset X₀ : MeasurableFunc X Y → MeasurableFunc X₀ Y) :=
  MeasurableFunc.measurable_toMeasurableFunc_iff.mpr fun x ↦ MeasurableFunc.measurable_evalAt x.1

/-- Restriction of a measurable function to a finite subset `I : Finset X` as an element of
`I → Y`. -/
def restrictFinset (I : Finset X) (f : MeasurableFunc X Y) : I → Y :=
  fun i ↦ f i.1

/-- Definitional expansion of `restrictFinset`. -/
theorem restrictFinset_def (I : Finset X) (f : MeasurableFunc X Y) :
    restrictFinset I f = fun i ↦ f i.1 := rfl

/-- Evaluation of `restrictFinset I f` at `i : I`. -/
@[simp, grind =]
theorem restrictFinset_apply (I : Finset X) (f : MeasurableFunc X Y) (i : I) :
    restrictFinset I f i = f i.1 := rfl

/-- The finite-coordinate restriction map `restrictFinset I : MeasurableFunc X Y → (I → Y)` is
measurable. -/
@[fun_prop]
theorem measurable_restrictFinset (I : Finset X) :
    Measurable (restrictFinset I : MeasurableFunc X Y → (I → Y)) :=
  measurable_pi_iff.mpr fun i ↦ MeasurableFunc.measurable_evalAt i.1

/-- Substitution commutativity (`ev_x ∘ Y^ι = ev_{ι x}`): evaluating `restrictSubset X₀ f` at
`x : X₀` equals evaluating `f` at `x.1`. -/
theorem evalAt_comp_restrictSubset (X₀ : Set X) (x : X₀) :
    (MeasurableFunc.evalAt x : MeasurableFunc X₀ Y → Y) ∘ restrictSubset X₀ =
      MeasurableFunc.evalAt x.1 := rfl

/-- Deterministic kernel commutativity for restriction and point evaluation. -/
theorem deterministic_evalAt_comp_restrictSubset (X₀ : Set X) (x : X₀) :
    Kernel.deterministic (MeasurableFunc.evalAt x : MeasurableFunc X₀ Y → Y)
          (MeasurableFunc.measurable_evalAt x) ∘ₖ
        Kernel.deterministic (restrictSubset X₀) (measurable_restrictSubset X₀) =
      Kernel.deterministic (MeasurableFunc.evalAt x.1 : MeasurableFunc X Y → Y)
        (MeasurableFunc.measurable_evalAt x.1) := by
  rw [Kernel.deterministic_comp_deterministic]; rfl

/-- When `X` has measurable singletons, `MeasurableFunc (I : Set X) Y` is canonically measurably
equivalent to `I → Y` for every `I : Finset X`. -/
noncomputable def restrictSubsetEquivFin [MeasurableSingletonClass X] (I : Finset X) :
    MeasurableFunc (I : Set X) Y ≃ᵐ (I → Y) where
  toFun f (i : I) := f (⟨i.1, i.2⟩ : (I : Set X))
  invFun g := ⟨fun (x : (I : Set X)) ↦ g (⟨x.1, x.2⟩ : I), by
    intro s _
    have hsingle : ∀ u : (I : Set X), MeasurableSet ({u} : Set (I : Set X)) := fun u ↦ by
      have heq : ({u} : Set (I : Set X)) = Subtype.val ⁻¹' ({u.1} : Set X) := by
        ext v
        exact ⟨fun hv ↦ congrArg Subtype.val hv, fun hv ↦ Subtype.ext hv⟩
      rw [heq]; exact measurable_subtype_coe (measurableSet_singleton u.1)
    have _ : MeasurableSingletonClass (I : Set X) := ⟨hsingle⟩
    have _ : Finite (I : Set X) := I.finite_toSet.to_subtype
    exact (Set.toFinite _).measurableSet⟩
  left_inv f := by ext x; rfl
  right_inv g := rfl
  measurable_toFun := measurable_pi_iff.mpr fun (i : I) ↦
    MeasurableFunc.measurable_evalAt (⟨i.1, i.2⟩ : (I : Set X))
  measurable_invFun := MeasurableFunc.measurable_toMeasurableFunc_iff.mpr fun (x : (I : Set X)) ↦
    measurable_pi_apply (⟨x.1, x.2⟩ : I)

/-- Evaluation of `restrictSubsetEquivFin`. -/
theorem restrictSubsetEquivFin_apply [MeasurableSingletonClass X] (I : Finset X)
    (f : MeasurableFunc (I : Set X) Y) (i : I) :
    restrictSubsetEquivFin I f i = f (⟨i.1, i.2⟩ : (I : Set X)) := rfl

/-- Evaluation of `(restrictSubsetEquivFin I).symm`. -/
theorem restrictSubsetEquivFin_symm_apply [MeasurableSingletonClass X] (I : Finset X)
    (g : I → Y) (x : (I : Set X)) :
    (restrictSubsetEquivFin I).symm g x = g (⟨x.1, x.2⟩ : I) := rfl

/-- Compatibility between `restrictSubset` and `restrictFinset` through
`restrictSubsetEquivFin`. -/
theorem restrictSubsetEquivFin_comp_restrictSubset [MeasurableSingletonClass X] (I : Finset X) :
    (restrictSubsetEquivFin (Y := Y) I ∘ restrictSubset (I : Set X)) = restrictFinset I := rfl

end Restrictions

/-! ### 2. Gaussian Processes on Measurable Function Spaces and Covariance Errata (Section 6.2) -/

section GaussianProcessesOnFunc

variable {X : Type*} [MeasurableSpace X]

/-- A probability measure `P` on `MeasurableFunc X ℝ` is a **Gaussian process** `GP(m, K)` if
every finite-dimensional coordinate pushforward along `restrictFinset I` is
`gaussianProjectiveFamily m K I`. -/
def IsGaussianProcessOnFunc (m : X → ℝ) (K : X → X → ℝ)
    (P : Measure (MeasurableFunc X ℝ)) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ I : Finset X, P.map (restrictFinset I) = gaussianProjectiveFamily m K I

/-- Definitional expansion of `IsGaussianProcessOnFunc`. -/
theorem isGaussianProcessOnFunc_def (m : X → ℝ) (K : X → X → ℝ)
    (P : Measure (MeasurableFunc X ℝ)) :
    IsGaussianProcessOnFunc m K P =
      (IsProbabilityMeasure P ∧
        ∀ I : Finset X, P.map (restrictFinset I) = gaussianProjectiveFamily m K I) :=
  rfl

/-- Equivalence characterization of `IsGaussianProcessOnFunc`. -/
@[simp, grind =]
theorem isGaussianProcessOnFunc_iff {m : X → ℝ} {K : X → X → ℝ}
    {P : Measure (MeasurableFunc X ℝ)} :
    IsGaussianProcessOnFunc m K P ↔
      IsProbabilityMeasure P ∧
        ∀ I : Finset X, P.map (restrictFinset I) = gaussianProjectiveFamily m K I :=
  Iff.rfl

/-- Canonical Gaussian process law on `MeasurableFunc X ℝ` realized via thick-subset transfer from
`gaussianProcessLaw m K hK` when `[MeasurableSingletonClass X]`. -/
noncomputable def gaussianProcessOnFunc [MeasurableSingletonClass X] (m : X → ℝ)
    {K : X → X → ℝ} (hK : IsCovarianceKernel K) : Measure (MeasurableFunc X ℝ) :=
  (gaussianProcessLaw m K hK).toMeasurableFunc

/-- Definitional expansion of `gaussianProcessOnFunc`. -/
theorem gaussianProcessOnFunc_def [MeasurableSingletonClass X] (m : X → ℝ)
    {K : X → X → ℝ} (hK : IsCovarianceKernel K) :
    gaussianProcessOnFunc m hK = (gaussianProcessLaw m K hK).toMeasurableFunc := rfl

/-- `gaussianProcessOnFunc m hK` is a probability measure on `MeasurableFunc X ℝ`. -/
instance instIsProbabilityMeasureGaussianProcessOnFunc [MeasurableSingletonClass X] (m : X → ℝ)
    {K : X → X → ℝ} (hK : IsCovarianceKernel K) :
    IsProbabilityMeasure (gaussianProcessOnFunc m hK) := by
  rw [gaussianProcessOnFunc_def]; infer_instance

/-- Pushing `gaussianProcessOnFunc m hK` forward to `X → ℝ` recovers `gaussianProcessLaw m K hK`.
-/
@[simp]
theorem map_coe_gaussianProcessOnFunc [MeasurableSingletonClass X] (m : X → ℝ)
    {K : X → X → ℝ} (hK : IsCovarianceKernel K) :
    (gaussianProcessOnFunc m hK).map (fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ)) =
      gaussianProcessLaw m K hK :=
  Measure.map_coe_toMeasurableFunc _

/-- Pushing `gaussianProcessOnFunc m hK` forward along `restrictFinset I` recovers
`gaussianProjectiveFamily m K I`. -/
@[simp, grind =]
theorem map_restrictFinset_gaussianProcessOnFunc [MeasurableSingletonClass X] (m : X → ℝ)
    {K : X → X → ℝ} (hK : IsCovarianceKernel K) (I : Finset X) :
    (gaussianProcessOnFunc m hK).map (restrictFinset I) =
      gaussianProjectiveFamily m K I := by
  have hcomp : (restrictFinset I : MeasurableFunc X ℝ → I → ℝ) =
      I.restrict ∘ (fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ)) := rfl
  rw [hcomp, ← Measure.map_map (Finset.measurable_restrict I) MeasurableFunc.measurable_coe,
    map_coe_gaussianProcessOnFunc, map_restrict_gaussianProcessLaw]

/-- `gaussianProcessOnFunc m hK` satisfies `IsGaussianProcessOnFunc m K`. -/
theorem isGaussianProcessOnFunc_gaussianProcessOnFunc [MeasurableSingletonClass X] (m : X → ℝ)
    {K : X → X → ℝ} (hK : IsCovarianceKernel K) :
    IsGaussianProcessOnFunc m K (gaussianProcessOnFunc m hK) :=
  ⟨inferInstance, map_restrictFinset_gaussianProcessOnFunc m hK⟩

/-- Pushing `gaussianProcessOnFunc m hK` forward along `restrictSubset (I : Set X)` yields
`(gaussianProjectiveFamily m K I).map (restrictSubsetEquivFin I).symm`. -/
theorem map_restrictSubset_gaussianProcessOnFunc [MeasurableSingletonClass X] (m : X → ℝ)
    {K : X → X → ℝ} (hK : IsCovarianceKernel K) (I : Finset X) :
    (gaussianProcessOnFunc m hK).map (restrictSubset (I : Set X)) =
      (gaussianProjectiveFamily m K I).map
        (restrictSubsetEquivFin (Y := ℝ) I).symm := by
  let e := restrictSubsetEquivFin (X := X) (Y := ℝ) I
  have hcomp : (⇑e.symm ∘ restrictFinset I) =
      restrictSubset (I : Set X) := by
    ext f x; rfl
  rw [← map_restrictFinset_gaussianProcessOnFunc m hK I,
    Measure.map_map e.symm.measurable (measurable_restrictFinset I), hcomp]

/-- Any Gaussian process `P` on `MeasurableFunc X ℝ` with covariance kernel `K` has one-dimensional
marginal `P.map (evalAt x) = gaussianReal (m x) (K x x).toNNReal`. -/
theorem map_evalAt_isGaussianProcessOnFunc {m : X → ℝ} {K : X → X → ℝ}
    (hK : IsCovarianceKernel K) {P : Measure (MeasurableFunc X ℝ)}
    (hP : IsGaussianProcessOnFunc m K P) (x : X) :
    P.map (MeasurableFunc.evalAt x) = gaussianReal (m x) (K x x).toNNReal := by
  let s₀ : ({x} : Finset X) := ⟨x, Finset.mem_singleton_self x⟩
  have hcomp : (MeasurableFunc.evalAt x : MeasurableFunc X ℝ → ℝ) =
      (fun v : ({x} : Finset X) → ℝ ↦ v s₀) ∘ restrictFinset {x} := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply s₀)
      (measurable_restrictFinset {x}),
    (hP.2 {x}), map_eval_gaussianProjectiveFamily m (hK {x})]

/-- Pointwise expectation formula: for any `IsGaussianProcessOnFunc m K P` with covariance kernel
`K`, `∫ f, f x ∂P = m x`. -/
theorem integral_evalAt_isGaussianProcessOnFunc {m : X → ℝ} {K : X → X → ℝ}
    (hK : IsCovarianceKernel K) {P : Measure (MeasurableFunc X ℝ)}
    (hP : IsGaussianProcessOnFunc m K P) (x : X) :
    ∫ f, MeasurableFunc.evalAt x f ∂P = m x := by
  change ∫ f, id (MeasurableFunc.evalAt x f) ∂P = m x
  rw [← integral_map (MeasurableFunc.measurable_evalAt x).aemeasurable
      measurable_id.aestronglyMeasurable,
    map_evalAt_isGaussianProcessOnFunc hK hP x]
  exact integral_id_gaussianReal

/-- Pointwise covariance formula: for any `IsGaussianProcessOnFunc m K P` with covariance kernel
`K`, `cov[evalAt x, evalAt x'; P] = K x x'`. -/
theorem covariance_evalAt_isGaussianProcessOnFunc {m : X → ℝ} {K : X → X → ℝ}
    (hK : IsCovarianceKernel K) {P : Measure (MeasurableFunc X ℝ)}
    (hP : IsGaussianProcessOnFunc m K P) (x x' : X) :
    cov[MeasurableFunc.evalAt x, MeasurableFunc.evalAt x'; P] = K x x' := by
  classical
  let I : Finset X := {x, x'}
  have hx : x ∈ I := Finset.mem_insert_self x {x'}
  have hx' : x' ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self x')
  have h1 : (MeasurableFunc.evalAt x : MeasurableFunc X ℝ → ℝ) =
      (fun v : I → ℝ ↦ v ⟨x, hx⟩) ∘ restrictFinset I := rfl
  have h2 : (MeasurableFunc.evalAt x' : MeasurableFunc X ℝ → ℝ) =
      (fun v : I → ℝ ↦ v ⟨x', hx'⟩) ∘ restrictFinset I := rfl
  rw [h1, h2, ← covariance_map (measurable_pi_apply _).aestronglyMeasurable
    (measurable_pi_apply _).aestronglyMeasurable
    (measurable_restrictFinset I).aemeasurable,
    hP.2 I, covariance_eval_gaussianProjectiveFamily m (hK I)]

/-- Uniqueness of Gaussian processes on `MeasurableFunc X ℝ` when `[MeasurableSingletonClass X]`:
every `P` satisfying `IsGaussianProcessOnFunc m K` equals `gaussianProcessOnFunc m hK`. -/
theorem eq_gaussianProcessOnFunc_of_isGaussianProcessOnFunc [MeasurableSingletonClass X]
    {m : X → ℝ} {K : X → X → ℝ} (hK : IsCovarianceKernel K)
    {P : Measure (MeasurableFunc X ℝ)} (hP : IsGaussianProcessOnFunc m K P) :
    P = gaussianProcessOnFunc m hK := by
  refine Measure.toMeasurableFunc_unique ?_
  refine projectiveLimit_eq_of_isProjectiveLimit
    (isProjectiveMeasureFamily_gaussianProjectiveFamily m hK) fun I ↦ ?_
  rw [Measure.map_map (Finset.measurable_restrict I) MeasurableFunc.measurable_coe]
  exact hP.2 I

/-- Counterexample to pointwise nonnegativity of covariance kernels: `K(x, z) = x * z` is a genuine
covariance kernel on `ℝ`, yet `K (-1) 1 = -1 < 0`. -/
theorem exists_isCovarianceKernel_neg_entry :
    ∃ (K : ℝ → ℝ → ℝ) (x z : ℝ), IsCovarianceKernel K ∧ K x z < 0 := by
  refine ⟨fun x z ↦ x * z, -1, 1, ?_, by norm_num⟩
  simpa [mul_comm] using isCovarianceKernel_inner (id : ℝ → ℝ)

private noncomputable def badThreePointKernel (x z : ℝ) : ℝ :=
  if x = z then 1
  else if (x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0) ∨ (x = 1 ∧ z = 2) ∨ (x = 2 ∧ z = 1) then 1
  else 0

/-- Counterexample to pairwise-minor sufficiency for covariance kernels: there exists a kernel on
`ℝ` satisfying `K x z ≥ 0`, `K x z = K z x`, and `K x x * K z z - K x z ^ 2 ≥ 0` everywhere that
is nevertheless not positive semidefinite on `{0, 1, 2}` (`¬ IsCovarianceKernel K`). -/
theorem exists_nonneg_symm_twoMinor_not_isCovarianceKernel :
    ∃ K : ℝ → ℝ → ℝ,
      (∀ x z, 0 ≤ K x z) ∧ (∀ x z, K x z = K z x) ∧
      (∀ x z, 0 ≤ K x x * K z z - K x z ^ 2) ∧ ¬ IsCovarianceKernel K := by
  refine ⟨badThreePointKernel, ?_, ?_, ?_, ?_⟩
  · intro x z; dsimp only [badThreePointKernel]; split_ifs <;> norm_num
  · intro x z; dsimp only [badThreePointKernel]
    by_cases hxz : x = z
    · subst hxz; simp
    · by_cases h1 : (x = 0 ∧ z = 1) ∨ (x = 1 ∧ z = 0) ∨ (x = 1 ∧ z = 2) ∨ (x = 2 ∧ z = 1)
      · have h2 : (z = 0 ∧ x = 1) ∨ (z = 1 ∧ x = 0) ∨ (z = 1 ∧ x = 2) ∨ (z = 2 ∧ x = 1) := by
          tauto
        simp [hxz, Ne.symm hxz, h1, h2]
      · have h2 : ¬((z = 0 ∧ x = 1) ∨ (z = 1 ∧ x = 0) ∨ (z = 1 ∧ x = 2) ∨ (z = 2 ∧ x = 1)) := by
          tauto
        simp [hxz, Ne.symm hxz, h1, h2]
  · intro x z
    have hdiag : ∀ u : ℝ, badThreePointKernel u u = 1 := fun u ↦ by simp [badThreePointKernel]
    have h01 : ∀ u v : ℝ, badThreePointKernel u v = 0 ∨ badThreePointKernel u v = 1 := fun u v ↦ by
      dsimp only [badThreePointKernel]; split_ifs <;> simp
    rw [hdiag x, hdiag z]
    rcases h01 x z with h | h <;> rw [h] <;> norm_num
  · intro hK
    let I : Finset ℝ := {0, 1, 2}
    let x₀ : I := ⟨0, by simp [I]⟩
    let x₁ : I := ⟨1, by simp [I]⟩
    let x₂ : I := ⟨2, by simp [I]⟩
    have h01 : x₀ ≠ x₁ := by simp [x₀, x₁, Subtype.ext_iff]
    have h02 : x₀ ≠ x₂ := by simp [x₀, x₂, Subtype.ext_iff]
    have h12 : x₁ ≠ x₂ := by simp [x₁, x₂, Subtype.ext_iff]
    have hI : (Finset.univ : Finset I) = {x₀, x₁, x₂} := by
      ext ⟨y, hy⟩
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp [x₀, x₁, x₂]
    let v : I → ℝ := fun u ↦ if u = x₁ then -1 else 1
    have hv₀ : v x₀ = 1 := by simp [v, h01]
    have hv₁ : v x₁ = -1 := by simp [v]
    have hv₂ : v x₂ = 1 := by simp [v, h12.symm]
    have hv := (hK I).dotProduct_mulVec_nonneg v
    have hsum : star v ⬝ᵥ ((Matrix.of fun i j : I ↦ badThreePointKernel i j) *ᵥ v) = -1 := by
      have hk00 : badThreePointKernel 0 0 = 1 := by simp [badThreePointKernel]
      have hk11 : badThreePointKernel 1 1 = 1 := by simp [badThreePointKernel]
      have hk22 : badThreePointKernel 2 2 = 1 := by simp [badThreePointKernel]
      have hk01 : badThreePointKernel 0 1 = 1 := by norm_num [badThreePointKernel]
      have hk10 : badThreePointKernel 1 0 = 1 := by norm_num [badThreePointKernel]
      have hk12 : badThreePointKernel 1 2 = 1 := by norm_num [badThreePointKernel]
      have hk21 : badThreePointKernel 2 1 = 1 := by norm_num [badThreePointKernel]
      have hk02 : badThreePointKernel 0 2 = 0 := by norm_num [badThreePointKernel]
      have hk20 : badThreePointKernel 2 0 = 0 := by norm_num [badThreePointKernel]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, hI,
        Finset.sum_insert (show x₀ ∉ ({x₁, x₂} : Finset I) by simp [h01, h02]),
        Finset.sum_insert (show x₁ ∉ ({x₂} : Finset I) by simp [h12]), Finset.sum_singleton,
        hv₀, hv₁, hv₂, show x₀.1 = 0 from rfl, show x₁.1 = 1 from rfl, show x₂.1 = 2 from rfl,
        hk00, hk11, hk22, hk01, hk10, hk12, hk21, hk02, hk20]
      norm_num
    linarith

end GaussianProcessesOnFunc

/-! ### 3. Gaussian Processes via Joint Normal Distributions (Section 6.3) -/

section JointNormalModel

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Joint normal probability distribution on `EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂`
with block mean `(μ₁, μ₂)` and block covariance `Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂`. -/
noncomputable def jointNormalMeasure (μ₁ : EuclideanSpace ℝ ι₁) (μ₂ : EuclideanSpace ℝ ι₂)
    (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ) (S₂₁ : Matrix ι₂ ι₁ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) : Measure (EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) :=
  (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
    (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)).map EuclideanSpace.sumEquivProd

/-- Definitional expansion of `jointNormalMeasure`. -/
theorem jointNormalMeasure_def (μ₁ : EuclideanSpace ℝ ι₁) (μ₂ : EuclideanSpace ℝ ι₂)
    (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ) (S₂₁ : Matrix ι₂ ι₁ ℝ)
    (S₂₂ : Matrix ι₂ ι₂ ℝ) :
    jointNormalMeasure μ₁ μ₂ S₁₁ S₁₂ S₂₁ S₂₂ =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
        (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)).map EuclideanSpace.sumEquivProd := rfl

/-- `jointNormalMeasure` is a probability measure. -/
instance instIsProbabilityMeasureJointNormalMeasure (μ₁ : EuclideanSpace ℝ ι₁)
    (μ₂ : EuclideanSpace ℝ ι₂) (S₁₁ : Matrix ι₁ ι₁ ℝ) (S₁₂ : Matrix ι₁ ι₂ ℝ)
    (S₂₁ : Matrix ι₂ ι₁ ℝ) (S₂₂ : Matrix ι₂ ι₂ ℝ) :
    IsProbabilityMeasure (jointNormalMeasure μ₁ μ₂ S₁₁ S₁₂ S₂₁ S₂₂) := by
  rw [jointNormalMeasure_def]; infer_instance

omit [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] in
private lemma fromBlocks_swap_posSemidef {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ}
    {S₂₁ : Matrix ι₂ ι₁ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) :
    (Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁).PosSemidef := by
  have heq : Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁ =
      (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).submatrix
        (Equiv.sumComm ι₂ ι₁) (Equiv.sumComm ι₂ ι₁) := by
    ext a b; cases a <;> cases b <;> rfl
  exact heq ▸ hS.submatrix (Equiv.sumComm ι₂ ι₁)

private lemma map_swap_sum_multivariateGaussian (μ₁ : EuclideanSpace ℝ ι₁)
    (μ₂ : EuclideanSpace ℝ ι₂) {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ}
    {S₂₁ : Matrix ι₂ ι₁ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) :
    (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₂, μ₁))
        (Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁)).map
      (fun x : EuclideanSpace ℝ (ι₂ ⊕ ι₁) ↦
        ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) =
      jointNormalMeasure μ₁ μ₂ S₁₁ S₁₂ S₂₁ S₂₂ := by
  let A : Matrix (ι₁ ⊕ ι₂) (ι₂ ⊕ ι₁) ℝ :=
    Matrix.of fun a b ↦ if Equiv.sumComm ι₁ ι₂ a = b then 1 else 0
  have hmapA : (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₂, μ₁))
      (Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁)).map (fun z ↦ Matrix.toEuclideanLin A z + 0) =
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
        (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂) := by
    rw [TauCeti.Probability.map_affine_multivariateGaussian _ (fromBlocks_swap_posSemidef hS) A 0]
    congr 1
    · ext a
      simp only [add_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      cases a <;> rfl
    · ext a b
      simp only [A, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
      cases a <;> cases b <;> rfl
  have hcomp_eq : (fun x : EuclideanSpace ℝ (ι₂ ⊕ ι₁) ↦
      ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) =
      ⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)) ∘
        (fun z : EuclideanSpace ℝ (ι₂ ⊕ ι₁) ↦ Matrix.toEuclideanLin A z + 0) := by
    ext x
    · simp only [Function.comp_apply, add_zero, Matrix.toLpLin_apply, A, Equiv.sumComm_apply]
      simp [Matrix.mulVec, dotProduct]
    · simp only [Function.comp_apply, add_zero, Matrix.toLpLin_apply, A, Equiv.sumComm_apply]
      simp [Matrix.mulVec, dotProduct]
  rw [hcomp_eq, ← Measure.map_map EuclideanSpace.sumEquivProd.continuous.measurable (by fun_prop),
    hmapA, jointNormalMeasure_def]

/-- **Joint Normal Disintegration**: when `Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂` is positive
semidefinite, `(multivariateGaussian μ₁ S₁₁) ⊗ₘ gaussianCondKernel ...` equals
`jointNormalMeasure`. -/
theorem compProd_gaussianCondKernel_eq_jointNormal (μ₁ : EuclideanSpace ℝ ι₁)
    (μ₂ : EuclideanSpace ℝ ι₂) {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ}
    {S₂₁ : Matrix ι₂ ι₁ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) :
    (multivariateGaussian μ₁ S₁₁) ⊗ₘ
        (EuclideanSpace.sumEquivProd.symm (μ₂, μ₁)).gaussianCondKernel
          (Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁) =
      jointNormalMeasure μ₁ μ₂ S₁₁ S₁₂ S₂₁ S₂₂ := by
  let m_swap : EuclideanSpace ℝ (ι₂ ⊕ ι₁) := EuclideanSpace.sumEquivProd.symm (μ₂, μ₁)
  have hfac := EuclideanSpace.map_snd_fst_multivariateGaussian m_swap
    (fromBlocks_swap_posSemidef hS)
  have hm₂ : (EuclideanSpace.sumEquivProd m_swap).2 = μ₁ := by simp [m_swap]
  have hS₂₂ : (Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁).submatrix Sum.inr Sum.inr = S₁₁ := by
    ext i j; rfl
  rw [map_swap_sum_multivariateGaussian μ₁ μ₂ hS, hm₂, hS₂₂] at hfac
  exact hfac.symm

/-- Pushing the canonical conditional kernel `EuclideanSpace.gaussianCondKernel` forward along
`multivariateGaussian μ₁ S₁₁` yields the second marginal `multivariateGaussian μ₂ S₂₂`. -/
theorem gaussianCondKernel_comp_marginal (μ₁ : EuclideanSpace ℝ ι₁) (μ₂ : EuclideanSpace ℝ ι₂)
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₁ : Matrix ι₂ ι₁ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) :
    (EuclideanSpace.sumEquivProd.symm (μ₂, μ₁)).gaussianCondKernel
        (Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁) ∘ₘ multivariateGaussian μ₁ S₁₁ =
      multivariateGaussian μ₂ S₂₂ := by
  rw [← Measure.snd_compProd, compProd_gaussianCondKernel_eq_jointNormal μ₁ μ₂ hS,
    jointNormalMeasure_def, Measure.snd,
    Measure.map_map measurable_snd EuclideanSpace.sumEquivProd.continuous.measurable]
  let A : Matrix ι₂ (ι₁ ⊕ ι₂) ℝ := Matrix.fromCols 0 1
  have hcomp : Prod.snd ∘ ⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)) =
      fun z : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ Matrix.toEuclideanLin A z + 0 := by
    ext z j
    simp only [Function.comp_apply, add_zero, A]
    have hm : (Matrix.toEuclideanLin (Matrix.fromCols (0 : Matrix ι₂ ι₁ ℝ) (1 : Matrix ι₂ ι₂ ℝ))
        z).ofLp = Matrix.mulVec (Matrix.fromCols 0 1) z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A z
    change ((EuclideanSpace.sumEquivProd z).2).ofLp j =
      (Matrix.toEuclideanLin (Matrix.fromCols (0 : Matrix ι₂ ι₁ ℝ) (1 : Matrix ι₂ ι₂ ℝ))
        z).ofLp j
    rw [hm, Matrix.fromCols_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
    rfl
  have hmean : Matrix.toEuclideanLin A (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂)) + 0 = μ₂ := by
    have h0 := congrFun hcomp (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
    simpa using h0.symm
  have hcov : A * Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂ * A.transpose = S₂₂ := by
    simp [A, Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows]
  rw [hcomp, TauCeti.Probability.map_affine_multivariateGaussian _ hS A 0, hmean, hcov]

/-- When `S₁₁` is invertible (`IsUnit S₁₁`), `EuclideanSpace.gaussianCondKernel` specializes via
`gaussianCondMean_of_posDef` and `gaussianCondCov_of_posDef` to the explicit inverse
Schur-complement formulas `(μ₂ + (S₂₁ * S₁₁⁻¹).toEuclideanLin (x₁ - μ₁), S₂₂ - S₂₁ * S₁₁⁻¹ * S₁₂)`.
-/
theorem gaussianCondKernel_eq_of_isUnit (μ₁ : EuclideanSpace ℝ ι₁) (μ₂ : EuclideanSpace ℝ ι₂)
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₁ : Matrix ι₂ ι₁ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) (hS₁₁ : IsUnit S₁₁)
    (x₁ : EuclideanSpace ℝ ι₁) :
    (EuclideanSpace.sumEquivProd.symm (μ₂, μ₁)).gaussianCondKernel
        (Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁) x₁ =
      multivariateGaussian (μ₂ + (S₂₁ * S₁₁⁻¹).toEuclideanLin (x₁ - μ₁))
        (S₂₂ - S₂₁ * S₁₁⁻¹ * S₁₂) := by
  let S_swap : Matrix (ι₂ ⊕ ι₁) (ι₂ ⊕ ι₁) ℝ := Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁
  have hS₁₁_psd : S₁₁.PosSemidef := by
    have heq : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).submatrix Sum.inl Sum.inl = S₁₁ := by
      ext i j; rfl
    exact heq ▸ hS.submatrix Sum.inl
  have hsub_pd : (S_swap.submatrix Sum.inr Sum.inr).PosDef := by
    have heq : S_swap.submatrix Sum.inr Sum.inr = S₁₁ := by ext i j; rfl
    exact heq ▸ hS₁₁_psd.posDef_iff_isUnit.mpr hS₁₁
  rw [EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef _ hsub_pd x₁,
    Matrix.gaussianCondCov_of_posDef hsub_pd]
  have h12 : S_swap.submatrix Sum.inl Sum.inr = S₂₁ := by ext i j; rfl
  have h21 : S_swap.submatrix Sum.inr Sum.inl = S₁₂ := by ext i j; rfl
  have h11 : S_swap.submatrix Sum.inl Sum.inl = S₂₂ := by ext i j; rfl
  have h22 : S_swap.submatrix Sum.inr Sum.inr = S₁₁ := by ext i j; rfl
  have hm1 : (EuclideanSpace.sumEquivProd
      (EuclideanSpace.sumEquivProd.symm (μ₂, μ₁))).1 = μ₂ := by simp
  have hm2 : (EuclideanSpace.sumEquivProd
      (EuclideanSpace.sumEquivProd.symm (μ₂, μ₁))).2 = μ₁ := by simp
  rw [hm1, hm2, h12, h21, h11, h22]

/-- First marginal of `jointNormalMeasure` is `multivariateGaussian μ₁ S₁₁`. -/
theorem jointNormal_fst (μ₁ : EuclideanSpace ℝ ι₁) (μ₂ : EuclideanSpace ℝ ι₂)
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₁ : Matrix ι₂ ι₁ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) :
    (jointNormalMeasure μ₁ μ₂ S₁₁ S₁₂ S₂₁ S₂₂).fst = multivariateGaussian μ₁ S₁₁ := by
  rw [← compProd_gaussianCondKernel_eq_jointNormal μ₁ μ₂ hS, Measure.fst_compProd]

/-- Second marginal of `jointNormalMeasure` is `multivariateGaussian μ₂ S₂₂`. -/
theorem jointNormal_snd (μ₁ : EuclideanSpace ℝ ι₁) (μ₂ : EuclideanSpace ℝ ι₂)
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₁ : Matrix ι₂ ι₁ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) :
    (jointNormalMeasure μ₁ μ₂ S₁₁ S₁₂ S₂₁ S₂₂).snd = multivariateGaussian μ₂ S₂₂ := by
  rw [← compProd_gaussianCondKernel_eq_jointNormal μ₁ μ₂ hS, Measure.snd_compProd,
    gaussianCondKernel_comp_marginal μ₁ μ₂ hS]

/-- Mutual Bayesian inversion for joint normal distributions: whenever the joint block matrix
`Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂` is positive semidefinite, the canonical conditional Gaussian
kernels `EuclideanSpace.gaussianCondKernel` in both directions form a Bayesian inverse pair. -/
theorem jointNormal_isBayesianInverse (μ₁ : EuclideanSpace ℝ ι₁) (μ₂ : EuclideanSpace ℝ ι₂)
    {S₁₁ : Matrix ι₁ ι₁ ℝ} {S₁₂ : Matrix ι₁ ι₂ ℝ} {S₂₁ : Matrix ι₂ ι₁ ℝ} {S₂₂ : Matrix ι₂ ι₂ ℝ}
    (hS : (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂).PosSemidef) :
    IsBayesianInverse (multivariateGaussian μ₁ S₁₁)
      ((EuclideanSpace.sumEquivProd.symm (μ₂, μ₁)).gaussianCondKernel
        (Matrix.fromBlocks S₂₂ S₂₁ S₁₂ S₁₁))
      ((EuclideanSpace.sumEquivProd.symm (μ₁, μ₂)).gaussianCondKernel
        (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)) := by
  rw [isBayesianInverse_iff_compProd_eq, gaussianCondKernel_comp_marginal μ₁ μ₂ hS,
    compProd_gaussianCondKernel_eq_jointNormal μ₁ μ₂ hS,
    compProd_gaussianCondKernel_eq_jointNormal μ₂ μ₁ (fromBlocks_swap_posSemidef hS),
    jointNormalMeasure_def, Measure.map_map measurable_swap
      EuclideanSpace.sumEquivProd.continuous.measurable]
  exact map_swap_sum_multivariateGaussian μ₁ μ₂ hS

end JointNormalModel

/-! ### 4. Bayesian Models for Function Estimation (Section 7) -/

section NonparametricAndParametricModels

open MeasurableSpace

section NoiseFree

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Dirac-tensor prior `Γ_P(· | x) = δ_x ⊗ P` on `TensorProd X (MeasurableFunc X Y)` obtained by
pushing `P` forward along `TensorProd.sliceLeft x`. -/
noncomputable def tensorSlicePrior (x : X) (P : Measure (MeasurableFunc X Y)) :
    Measure (TensorProd X (MeasurableFunc X Y)) :=
  P.map (TensorProd.sliceLeft x)

/-- Definitional expansion of `tensorSlicePrior`. -/
theorem tensorSlicePrior_def (x : X) (P : Measure (MeasurableFunc X Y)) :
    tensorSlicePrior x P = P.map (TensorProd.sliceLeft x) := rfl

/-- Evaluation of `tensorSlicePrior x P` on a measurable set `U` in
`TensorProd X (MeasurableFunc X Y)`. -/
@[simp, grind =]
theorem tensorSlicePrior_apply (x : X) (P : Measure (MeasurableFunc X Y))
    {U : Set (TensorProd X (MeasurableFunc X Y))} (hU : MeasurableSet U) :
    tensorSlicePrior x P U = P (TensorProd.sliceLeft x ⁻¹' U) :=
  Measure.map_apply (TensorProd.measurable_sliceLeft x) hU

/-- `tensorSlicePrior x P` is a probability measure whenever `P` is. -/
instance instIsProbabilityMeasureTensorSlicePrior (x : X) (P : Measure (MeasurableFunc X Y))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (tensorSlicePrior x P) := by
  rw [tensorSlicePrior_def]; infer_instance

/-- Left and right Dirac-tensor integrals coincide on `TensorProd X (MeasurableFunc X Y)`
(`δ_x ⧀ P = δ_x ⧂ P = Γ_P(· | x)`). -/
theorem tensorSlicePrior_eq_dirac_ltensor_rtensor [MeasurableSingletonClass X] (x : X)
    (P : Measure (MeasurableFunc X Y)) {U : Set (TensorProd X (MeasurableFunc X Y))}
    (hU : MeasurableSet U) :
    ∫⁻ f, (Measure.dirac x) (TensorProd.sliceRight f ⁻¹' U) ∂P = tensorSlicePrior x P U ∧
      ∫⁻ u, P (TensorProd.sliceLeft u ⁻¹' U) ∂(Measure.dirac x) = tensorSlicePrior x P U := by
  have hL : (fun f : MeasurableFunc X Y ↦ (Measure.dirac x) (TensorProd.sliceRight f ⁻¹' U)) =
      (TensorProd.sliceLeft x ⁻¹' U).indicator 1 := by
    ext f
    rw [Measure.dirac_apply' x ((TensorProd.measurableSet_iff.mp hU).2 f)]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hL, lintegral_indicator_one ((TensorProd.measurableSet_iff.mp hU).1 x),
      tensorSlicePrior_apply x P hU]
  · rw [lintegral_dirac, tensorSlicePrior_apply x P hU]

/-- Nonparametric noise-free sampling distribution `S_{nf} : TensorProd X (MeasurableFunc X Y) →
X × Y`, factoring as `1_X ⊗ δ_{Γ}` into `TensorProd X (MeasurableFunc X (X × Y))` followed by
evaluation `δ_{ev}`. -/
noncomputable def nonparamNoiseFreeSampling :
    Kernel (TensorProd X (MeasurableFunc X Y)) (X × Y) :=
  Kernel.deterministic (fun p : TensorProd X (MeasurableFunc X (X × Y)) ↦ p.snd p.fst)
    (TensorProd.measurable_iff.mpr
      ⟨fun x ↦ MeasurableFunc.measurable_evalAt x, fun g ↦ g.measurable⟩)
    ∘ₖ Kernel.deterministic (TensorProd.map id MeasurableFunc.graphMap)
      (TensorProd.measurable_map measurable_id MeasurableFunc.measurable_graphMap)

/-- Deterministic simplification of `nonparamNoiseFreeSampling` as `(x, f) ↦ δ_{(x, f x)}`. -/
theorem nonparamNoiseFreeSampling_eq_deterministic :
    (nonparamNoiseFreeSampling : Kernel (TensorProd X (MeasurableFunc X Y)) (X × Y)) =
      Kernel.deterministic (fun p : TensorProd X (MeasurableFunc X Y) ↦ (p.fst, p.snd p.fst))
        (TensorProd.measurable_fst.prodMk MeasurableFunc.measurable_eval) := by
  rw [nonparamNoiseFreeSampling, Kernel.deterministic_comp_deterministic]; rfl

/-- `nonparamNoiseFreeSampling` is a Markov kernel. -/
instance instIsMarkovKernelNonparamNoiseFreeSampling :
    IsMarkovKernel
      (nonparamNoiseFreeSampling : Kernel (TensorProd X (MeasurableFunc X Y)) (X × Y)) := by
  rw [nonparamNoiseFreeSampling_eq_deterministic]; infer_instance

/-- Rectangle likelihood under `nonparamNoiseFreeSampling` (`(x, f) ↦ 1_A(x) * 1_B(f x)`). -/
@[simp, grind =]
theorem nonparamNoiseFreeSampling_apply_prod (x : X) (f : MeasurableFunc X Y)
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    nonparamNoiseFreeSampling ⟨x, f⟩ (A ×ˢ B) = A.indicator 1 x * B.indicator 1 (f x) := by
  rw [nonparamNoiseFreeSampling_eq_deterministic, Kernel.deterministic_apply' _ _ (hA.prod hB)]
  by_cases hx : x ∈ A <;> by_cases hy : f x ∈ B <;> simp [hx, hy]

/-- Noise-free prior-sampling composition: composing `nonparamNoiseFreeSampling` with
`tensorSlicePrior x P` yields `(Measure.dirac x).prod (P.map (evalAt x))`. -/
theorem nonparamNoiseFreeSampling_comp_tensorSlicePrior (x : X)
    (P : Measure (MeasurableFunc X Y)) [IsProbabilityMeasure P] :
    nonparamNoiseFreeSampling ∘ₘ tensorSlicePrior x P =
      (Measure.dirac x).prod (P.map (MeasurableFunc.evalAt x)) := by
  rw [nonparamNoiseFreeSampling_eq_deterministic, tensorSlicePrior_def,
    Measure.deterministic_comp_eq_map,
    Measure.map_map (TensorProd.measurable_fst.prodMk MeasurableFunc.measurable_eval)
      (TensorProd.measurable_sliceLeft x)]
  ext s hs
  rw [Measure.map_apply
      ((TensorProd.measurable_fst.prodMk MeasurableFunc.measurable_eval).comp
        (TensorProd.measurable_sliceLeft x)) hs,
    Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    Measure.map_apply (MeasurableFunc.measurable_evalAt x) (measurable_prodMk_left hs)]
  rfl

/-- Under `P = gaussianProcessOnFunc m hK`, the noise-free joint law at `x` is
`(Measure.dirac x).prod (gaussianReal (m x) (K x x).toNNReal)`. -/
theorem nonparamNoiseFreeSampling_comp_gaussianProcessOnFunc [MeasurableSingletonClass X]
    (m : X → ℝ) {K : X → X → ℝ} (hK : IsCovarianceKernel K) (x : X) :
    nonparamNoiseFreeSampling ∘ₘ tensorSlicePrior x (gaussianProcessOnFunc m hK) =
      (Measure.dirac x).prod (gaussianReal (m x) (K x x).toNNReal) := by
  rw [nonparamNoiseFreeSampling_comp_tensorSlicePrior,
    map_evalAt_isGaussianProcessOnFunc hK (isGaussianProcessOnFunc_gaussianProcessOnFunc m hK) x]

/-- Expectation and variance of the output coordinate under `nonparamNoiseFreeSampling` and
`gaussianProcessOnFunc m hK` equal `m x` and `K x x`. -/
theorem integral_and_variance_nonparamNoiseFreeSampling [MeasurableSingletonClass X]
    (m : X → ℝ) {K : X → X → ℝ} (hK : IsCovarianceKernel K) (x : X) :
    ∫ p : X × ℝ, p.2 ∂(nonparamNoiseFreeSampling ∘ₘ
        tensorSlicePrior x (gaussianProcessOnFunc m hK)) = m x ∧
      Var[Prod.snd; nonparamNoiseFreeSampling ∘ₘ
        tensorSlicePrior x (gaussianProcessOnFunc m hK)] = K x x := by
  rw [nonparamNoiseFreeSampling_comp_gaussianProcessOnFunc m hK x]
  have hsnd : ((Measure.dirac x).prod (gaussianReal (m x) (K x x).toNNReal)).map Prod.snd =
      gaussianReal (m x) (K x x).toNNReal := Measure.snd_prod
  refine ⟨?_, ?_⟩
  · change ∫ p : X × ℝ, id (Prod.snd p)
        ∂((Measure.dirac x).prod (gaussianReal (m x) (K x x).toNNReal)) = m x
    rw [← integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable, hsnd]
    exact integral_id_gaussianReal
  · rw [← variance_id_map measurable_snd.aemeasurable, hsnd, variance_id_gaussianReal,
      Real.coe_toNNReal (K x x) (hK.diag_nonneg x)]

end NoiseFree

section WhiteNoiseCov

variable {X : Type*}

/-- Diagonal white-noise covariance kernel `k_N(x, x') = σ^2` if `x = x'` else `0`. -/
noncomputable def whiteNoiseCov (σ : ℝ≥0) (x x' : X) : ℝ :=
  let _ := Classical.decEq X
  if x = x' then (σ : ℝ) ^ 2 else 0

/-- Definitional expansion of `whiteNoiseCov`. -/
theorem whiteNoiseCov_def [DecidableEq X] (σ : ℝ≥0) (x x' : X) :
    whiteNoiseCov σ x x' = if x = x' then (σ : ℝ) ^ 2 else 0 := by
  dsimp [whiteNoiseCov]; congr 2

/-- Evaluation of `whiteNoiseCov` on the diagonal. -/
@[simp, grind =]
theorem whiteNoiseCov_self (σ : ℝ≥0) (x : X) : whiteNoiseCov σ x x = (σ : ℝ) ^ 2 := by
  classical
  rw [whiteNoiseCov_def]
  split_ifs <;> simp_all

/-- Evaluation of `whiteNoiseCov` off the diagonal. -/
@[simp]
theorem whiteNoiseCov_of_ne (σ : ℝ≥0) {x x' : X} (h : x ≠ x') : whiteNoiseCov σ x x' = 0 := by
  classical
  rw [whiteNoiseCov_def]
  split_ifs <;> simp_all

/-- `whiteNoiseCov σ` is a positive-semidefinite covariance kernel on any space `X`. -/
theorem isCovarianceKernel_whiteNoiseCov (σ : ℝ≥0) :
    IsCovarianceKernel (whiteNoiseCov (X := X) σ) := fun I ↦ by
  classical
  have hmat : (Matrix.of fun i j : I ↦ whiteNoiseCov σ i.1 j.1) = ((σ : ℝ) ^ 2) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hne]
  rw [hmat]
  exact Matrix.PosSemidef.one.smul (sq_nonneg _)

end WhiteNoiseCov

section AdditiveGaussianNoise

open MeasurableSpace

variable {X : Type*} [MeasurableSpace X]

/-- Measurability of `f ↦ gaussianProcessOnFunc (f : X → ℝ) (isCovarianceKernel_whiteNoiseCov σ)`
on `MeasurableFunc X ℝ` via Dynkin's `π`-`λ` criterion on `separatedCylinders X ℝ`. -/
theorem measurable_gaussianProcessOnFunc_whiteNoise [MeasurableSingletonClass X] (σ : ℝ≥0) :
    Measurable (fun f : MeasurableFunc X ℝ ↦
      gaussianProcessOnFunc (f : X → ℝ) (isCovarianceKernel_whiteNoiseCov (X := X) σ)) := by
  classical
  refine _root_.Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_separatedCylinders.symm isPiSystem_separatedCylinders fun S hS ↦ ?_
  rcases hS with rfl | ⟨I, A, _, _, hA, rfl⟩
  · simp only [measure_empty]; exact measurable_const
  · let T : Set (I → ℝ) := {v | ∀ i : I, v i ∈ A i.1}
    have hT : MeasurableSet T := by
      have heq : T = ⋂ i : I, (fun v : I → ℝ ↦ v i) ⁻¹' A i.1 := by
        ext v; simp [T]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (hA i.1 i.2).1
    have hpre : (⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' A i) =
        (fun g : MeasurableFunc X ℝ ↦ (g : X → ℝ)) ⁻¹' cylinder I T := by
      ext g
      simp only [mem_iInter, Set.mem_preimage]
      exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
    have hstep : ∀ f : MeasurableFunc X ℝ,
        gaussianProcessOnFunc (f : X → ℝ) (isCovarianceKernel_whiteNoiseCov (X := X) σ)
          (⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' A i) =
        gaussianProjectiveFamily (f : X → ℝ) (whiteNoiseCov σ) I T := fun f ↦ by
      rw [hpre, gaussianProcessOnFunc_def,
        Measure.toMeasurableFunc_preimage _ (hT.cylinder I),
        gaussianProcessLaw_cylinder _ _ _ I hT]
    simp_rw [hstep]
    have hmean : Measurable (fun f : MeasurableFunc X ℝ ↦ toLp 2 (I.restrict (f : X → ℝ))) :=
      (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ MeasurableFunc.measurable_evalAt i.1)
    have hmeas_gp : ∀ f : MeasurableFunc X ℝ,
        gaussianProjectiveFamily (f : X → ℝ) (whiteNoiseCov σ) I T =
        multivariateGaussian (toLp 2 (I.restrict (f : X → ℝ)))
          (Matrix.of fun i j : I ↦ whiteNoiseCov σ i.1 j.1)
          ((MeasurableEquiv.toLp 2 (I → ℝ)).symm ⁻¹' T) := fun f ↦ by
      rw [gaussianProjectiveFamily_def,
        Measure.map_apply (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable hT]
    simp_rw [hmeas_gp]
    exact (Measure.measurable_coe
      ((MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable hT)).comp
        (measurable_multivariateGaussian.comp (hmean.prodMk measurable_const))

/-- Additive Gaussian white-noise Markov kernel `N : MeasurableFunc X ℝ → MeasurableFunc X ℝ`
sending `f` to `GP(f, k_N)`. -/
noncomputable def whiteNoiseGPKernel [MeasurableSingletonClass X] (σ : ℝ≥0) :
    Kernel (MeasurableFunc X ℝ) (MeasurableFunc X ℝ) :=
  Kernel.mk (α := MeasurableFunc X ℝ) (β := MeasurableFunc X ℝ)
    (fun f ↦ gaussianProcessOnFunc (f : X → ℝ) (isCovarianceKernel_whiteNoiseCov (X := X) σ))
    (measurable_gaussianProcessOnFunc_whiteNoise σ)

/-- Definitional expansion of `whiteNoiseGPKernel`. -/
theorem whiteNoiseGPKernel_def [MeasurableSingletonClass X] (σ : ℝ≥0) :
    whiteNoiseGPKernel (X := X) σ =
      Kernel.mk (α := MeasurableFunc X ℝ) (β := MeasurableFunc X ℝ)
        (fun f ↦ gaussianProcessOnFunc (f : X → ℝ) (isCovarianceKernel_whiteNoiseCov (X := X) σ))
        (measurable_gaussianProcessOnFunc_whiteNoise σ) := rfl

/-- Pointwise evaluation of `whiteNoiseGPKernel σ` at `f : MeasurableFunc X ℝ`. -/
@[simp, grind =]
theorem whiteNoiseGPKernel_apply [MeasurableSingletonClass X] (σ : ℝ≥0)
    (f : MeasurableFunc X ℝ) :
    whiteNoiseGPKernel σ f =
      gaussianProcessOnFunc (f : X → ℝ) (isCovarianceKernel_whiteNoiseCov (X := X) σ) := rfl

/-- `whiteNoiseGPKernel σ` is a Markov kernel. -/
instance instIsMarkovKernelWhiteNoiseGPKernel [MeasurableSingletonClass X] (σ : ℝ≥0) :
    IsMarkovKernel (whiteNoiseGPKernel (X := X) σ) where
  isProbabilityMeasure f := by rw [whiteNoiseGPKernel_apply]; infer_instance

/-- Coordinate evaluation commutativity: `δ_{ev_x} ∘ N = M ∘ δ_{ev_x}` where
`M = additiveGaussRealKernel (σ ^ 2)`. -/
theorem evalAt_comp_whiteNoiseGPKernel [MeasurableSingletonClass X] (σ : ℝ≥0) (x : X) :
    Kernel.deterministic (MeasurableFunc.evalAt x : MeasurableFunc X ℝ → ℝ)
        (MeasurableFunc.measurable_evalAt x) ∘ₖ whiteNoiseGPKernel σ =
      additiveGaussRealKernel (σ ^ 2) ∘ₖ
        Kernel.deterministic (MeasurableFunc.evalAt x : MeasurableFunc X ℝ → ℝ)
          (MeasurableFunc.measurable_evalAt x) := by
  ext f s hs
  rw [Kernel.deterministic_comp_eq_map,
    Kernel.map_apply' _ (MeasurableFunc.measurable_evalAt x) _ hs,
    whiteNoiseGPKernel_apply, ← Measure.map_apply (MeasurableFunc.measurable_evalAt x) hs,
    map_evalAt_isGaussianProcessOnFunc (isCovarianceKernel_whiteNoiseCov σ)
      (isGaussianProcessOnFunc_gaussianProcessOnFunc (f : X → ℝ)
        (isCovarianceKernel_whiteNoiseCov σ)) x,
    Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, additiveGaussRealKernel_apply]
  have hnn : (whiteNoiseCov σ x x).toNNReal = σ ^ 2 := by
    ext; simp [NNReal.coe_pow]
  rw [hnn]; rfl

/-- Noise-corrupted GP composition (`N ∘ P ~ GP(m, k + k_N)`): composing `whiteNoiseGPKernel σ`
with `gaussianProcessOnFunc m hK` yields
`gaussianProcessOnFunc m (hK.add (isCovarianceKernel_whiteNoiseCov σ))`. -/
theorem whiteNoiseGPKernel_comp_gaussianProcessOnFunc [MeasurableSingletonClass X]
    (m : X → ℝ) {K : X → X → ℝ} (hK : IsCovarianceKernel K) (σ : ℝ≥0) :
    whiteNoiseGPKernel σ ∘ₘ gaussianProcessOnFunc m hK =
      gaussianProcessOnFunc m (hK.add (isCovarianceKernel_whiteNoiseCov σ)) := by
  classical
  refine Measure.toMeasurableFunc_unique ?_
  refine projectiveLimit_eq_of_isProjectiveLimit
    (isProjectiveMeasureFamily_gaussianProjectiveFamily m
      (hK.add (isCovarianceKernel_whiteNoiseCov σ))) fun I ↦ ?_
  rw [Measure.map_map (Finset.measurable_restrict I) MeasurableFunc.measurable_coe]
  have hcomp_restrict : (Finset.restrict I ∘ (fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ))) =
      restrictFinset I := rfl
  rw [hcomp_restrict]
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  have hmLp : Measurable (⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘ restrictFinset I) :=
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp (measurable_restrictFinset I)
  rw [Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
    (measurable_restrictFinset I)]
  have hRHS : (gaussianProjectiveFamily m (fun s t ↦ K s t + whiteNoiseCov σ s t) I).map
      (MeasurableEquiv.toLp 2 (I → ℝ)) =
      multivariateGaussian (toLp 2 (I.restrict m))
        (Matrix.of fun i j : I ↦ K i.1 j.1 + whiteNoiseCov σ i.1 j.1) := by
    rw [gaussianProjectiveFamily_def, Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
      (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable]
    have hid : ((MeasurableEquiv.toLp 2 (I → ℝ)) ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) = id := by
      ext v; simp
    rw [hid, Measure.map_id]
  rw [hRHS]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hmLp.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    charFun_multivariateGaussian ((hK.add (isCovarianceKernel_whiteNoiseCov σ)) I)]
  have hint : Integrable (fun g : MeasurableFunc X ℝ ↦
      cexp (⟪toLp 2 (restrictFinset I g), t⟫ * Complex.I))
      (whiteNoiseGPKernel σ ∘ₘ gaussianProcessOnFunc m hK) :=
    (integrable_const (1 : ℝ)).mono (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ ↦ by simp)
  have hbind : ∫ g, cexp (⟪toLp 2 (restrictFinset I g), t⟫ * Complex.I)
      ∂(whiteNoiseGPKernel σ ∘ₘ gaussianProcessOnFunc m hK) =
      ∫ f, (∫ g, cexp (⟪toLp 2 (restrictFinset I g), t⟫ * Complex.I)
        ∂whiteNoiseGPKernel σ f) ∂gaussianProcessOnFunc m hK := by
    have hint_cp : Integrable (fun p : MeasurableFunc X ℝ × MeasurableFunc X ℝ ↦
        cexp (⟪toLp 2 (restrictFinset I p.2), t⟫ * Complex.I))
        (gaussianProcessOnFunc m hK ⊗ₘ whiteNoiseGPKernel σ) :=
      (integrable_const (1 : ℝ)).mono (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun _ ↦ by simp)
    rw [← Measure.snd_compProd, Measure.snd,
      integral_map measurable_snd.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      Measure.integral_compProd hint_cp]
  have hinner : ∀ f : MeasurableFunc X ℝ,
      ∫ g, cexp (⟪toLp 2 (restrictFinset I g), t⟫ * Complex.I)
        ∂whiteNoiseGPKernel σ f =
      cexp (-((t.ofLp ⬝ᵥ (Matrix.of fun i j : I ↦ whiteNoiseCov σ i.1 j.1) *ᵥ t.ofLp : ℝ) : ℂ) /
          2) *
        cexp (⟪toLp 2 (restrictFinset I f), t⟫ * Complex.I) := fun f ↦ by
    have hlaw : (whiteNoiseGPKernel σ f).map
        (⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘ restrictFinset I) =
        multivariateGaussian (toLp 2 (I.restrict (f : X → ℝ)))
          (Matrix.of fun i j : I ↦ whiteNoiseCov σ i.1 j.1) := by
      rw [← Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
          (measurable_restrictFinset I),
        whiteNoiseGPKernel_apply, map_restrictFinset_gaussianProcessOnFunc,
        gaussianProjectiveFamily_def,
        Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
          (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable]
      have hid :
          ((MeasurableEquiv.toLp 2 (I → ℝ)) ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) = id := by
        ext v; simp
      rw [hid, Measure.map_id]
    have heq_int : (∫ g, cexp (⟪toLp 2 (restrictFinset I g), t⟫ * Complex.I)
        ∂whiteNoiseGPKernel σ f) =
        ∫ v, cexp (⟪v, t⟫ * Complex.I)
          ∂((whiteNoiseGPKernel σ f).map
            (⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘ restrictFinset I)) := by
      rw [integral_map hmLp.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]; rfl
    rw [heq_int, hlaw, ← charFun_apply,
      charFun_multivariateGaussian ((isCovarianceKernel_whiteNoiseCov σ) I), ← Complex.exp_add]
    congr 1
    rw [real_inner_comm]
    change ((⟪toLp 2 (restrictFinset I f), t⟫ : ℝ) : ℂ) * Complex.I - _ = _
    ring
  have hbind_app : (∫ x, cexp (⟪(⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘
        restrictFinset I) x, t⟫ * Complex.I)
      ∂(whiteNoiseGPKernel σ ∘ₘ gaussianProcessOnFunc m hK)) =
      ∫ g, cexp (⟪toLp 2 (restrictFinset I g), t⟫ * Complex.I)
        ∂(whiteNoiseGPKernel σ ∘ₘ gaussianProcessOnFunc m hK) := rfl
  rw [hbind_app, hbind]
  simp_rw [hinner]
  rw [integral_const_mul]
  have hlawP : (gaussianProcessOnFunc m hK).map
      (⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘ restrictFinset I) =
      multivariateGaussian (toLp 2 (I.restrict m)) (Matrix.of fun i j : I ↦ K i.1 j.1) := by
    rw [← Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
        (measurable_restrictFinset I),
      map_restrictFinset_gaussianProcessOnFunc, gaussianProjectiveFamily_def,
      Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
        (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable]
    have hid : ((MeasurableEquiv.toLp 2 (I → ℝ)) ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) = id := by
      ext v; simp
    rw [hid, Measure.map_id]
  have heq_intP : (∫ f, cexp (⟪toLp 2 (restrictFinset I f), t⟫ * Complex.I)
      ∂gaussianProcessOnFunc m hK) =
      ∫ v, cexp (⟪v, t⟫ * Complex.I)
        ∂((gaussianProcessOnFunc m hK).map
          (⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘ restrictFinset I)) := by
    rw [integral_map hmLp.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]; rfl
  rw [heq_intP, hlawP, ← charFun_apply, charFun_multivariateGaussian (hK I), ← Complex.exp_add]
  congr 1
  have hquad : t.ofLp ⬝ᵥ (Matrix.of fun i j : I ↦ K i.1 j.1 + whiteNoiseCov σ i.1 j.1) *ᵥ t.ofLp =
      t.ofLp ⬝ᵥ (Matrix.of fun i j : I ↦ K i.1 j.1) *ᵥ t.ofLp +
        t.ofLp ⬝ᵥ (Matrix.of fun i j : I ↦ whiteNoiseCov σ i.1 j.1) *ᵥ t.ofLp := by
    have hmat : (Matrix.of fun i j : I ↦ K i.1 j.1 + whiteNoiseCov σ i.1 j.1) =
        (Matrix.of fun i j : I ↦ K i.1 j.1) +
          (Matrix.of fun i j : I ↦ whiteNoiseCov σ i.1 j.1) := by
      ext i j; rfl
    rw [hmat, Matrix.add_mulVec, dotProduct_add]
  rw [hquad]; push_cast; ring

/-- Nonparametric Gaussian additive noise sampling distribution `S_n : TensorProd X
(MeasurableFunc X ℝ) → X × ℝ`. -/
noncomputable def nonparamNoisySampling (σ : ℝ≥0) :
    Kernel (TensorProd X (MeasurableFunc X ℝ)) (X × ℝ) :=
  (Kernel.id ∥ₖ additiveGaussRealKernel (σ ^ 2)).comap
    (fun p : TensorProd X (MeasurableFunc X ℝ) ↦ (p.fst, p.snd p.fst))
    (TensorProd.measurable_fst.prodMk MeasurableFunc.measurable_eval)

/-- Definitional expansion of `nonparamNoisySampling`. -/
theorem nonparamNoisySampling_def (σ : ℝ≥0) :
    nonparamNoisySampling (X := X) σ =
      (Kernel.id ∥ₖ additiveGaussRealKernel (σ ^ 2)).comap
        (fun p : TensorProd X (MeasurableFunc X ℝ) ↦ (p.fst, p.snd p.fst))
        (TensorProd.measurable_fst.prodMk MeasurableFunc.measurable_eval) := rfl

/-- `nonparamNoisySampling σ` is a Markov kernel. -/
instance instIsMarkovKernelNonparamNoisySampling (σ : ℝ≥0) :
    IsMarkovKernel (nonparamNoisySampling (X := X) σ) := by
  rw [nonparamNoisySampling_def]; infer_instance

/-- Fiber evaluation `S_n(· | (x, f)) = δ_x × N(f(x), σ^2)`. -/
@[simp, grind =]
theorem nonparamNoisySampling_apply (σ : ℝ≥0) (x : X) (f : MeasurableFunc X ℝ) :
    nonparamNoisySampling σ ⟨x, f⟩ = (Measure.dirac x).prod (gaussianReal (f x) (σ ^ 2)) := by
  rw [nonparamNoisySampling_def, Kernel.comap_apply, Kernel.parallelComp_apply,
    Kernel.id_apply, additiveGaussRealKernel_apply]

/-- Identification of `nonparamNoisySampling σ ⟨x, f⟩` with the pushforward of
`whiteNoiseGPKernel σ f` along `g ↦ (x, g x)`. -/
theorem nonparamNoisySampling_eq_map_whiteNoiseGPKernel [MeasurableSingletonClass X] (σ : ℝ≥0)
    (x : X) (f : MeasurableFunc X ℝ) :
    nonparamNoisySampling σ ⟨x, f⟩ =
      (whiteNoiseGPKernel σ f).map (fun g : MeasurableFunc X ℝ ↦ (x, g x)) := by
  rw [nonparamNoisySampling_apply]
  ext s hs
  have hm : Measurable (fun g : MeasurableFunc X ℝ ↦ (x, g x)) :=
    measurable_const.prodMk (MeasurableFunc.measurable_evalAt x)
  rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    Measure.map_apply hm hs]
  have hpre : (fun g : MeasurableFunc X ℝ ↦ (x, g x)) ⁻¹' s =
      MeasurableFunc.evalAt x ⁻¹' (Prod.mk x ⁻¹' s) := rfl
  rw [hpre, ← Measure.map_apply (MeasurableFunc.measurable_evalAt x) (measurable_prodMk_left hs),
    whiteNoiseGPKernel_apply,
    map_evalAt_isGaussianProcessOnFunc (isCovarianceKernel_whiteNoiseCov σ)
      (isGaussianProcessOnFunc_gaussianProcessOnFunc (f : X → ℝ)
        (isCovarianceKernel_whiteNoiseCov σ)) x]
  have hnn : (whiteNoiseCov σ x x).toNNReal = σ ^ 2 := by
    ext; simp [NNReal.coe_pow]
  rw [hnn]

/-- Rectangle likelihood under `nonparamNoisySampling σ`: `S_n(A × B | (x, f)) = δ_x(A) *
N(f x, σ^2)(B)`. -/
theorem nonparamNoisySampling_apply_prod (σ : ℝ≥0) (x : X) (f : MeasurableFunc X ℝ)
    (A : Set X) (B : Set ℝ) :
    nonparamNoisySampling σ ⟨x, f⟩ (A ×ˢ B) =
      (Measure.dirac x A) * gaussianReal (f x) (σ ^ 2) B := by
  rw [nonparamNoisySampling_apply, Measure.prod_prod]

/-- Noisy prior-sampling composition: composing `nonparamNoisySampling σ` with
`tensorSlicePrior x (gaussianProcessOnFunc m hK)` equals both the noise-free sampling applied to
the noise-corrupted GP prior and `(δ_x) × N(m x, K x x + σ^2)`. -/
theorem nonparamNoisySampling_comp_tensorSlicePrior [MeasurableSingletonClass X] (m : X → ℝ)
    {K : X → X → ℝ} (hK : IsCovarianceKernel K) (σ : ℝ≥0) (x : X) :
    nonparamNoisySampling σ ∘ₘ tensorSlicePrior x (gaussianProcessOnFunc m hK) =
      nonparamNoiseFreeSampling ∘ₘ
        tensorSlicePrior x (whiteNoiseGPKernel σ ∘ₘ gaussianProcessOnFunc m hK) ∧
      nonparamNoisySampling σ ∘ₘ tensorSlicePrior x (gaussianProcessOnFunc m hK) =
        (Measure.dirac x).prod (gaussianReal (m x) ((K x x).toNNReal + σ ^ 2)) := by
  have h2 : nonparamNoisySampling σ ∘ₘ tensorSlicePrior x (gaussianProcessOnFunc m hK) =
      (Measure.dirac x).prod (gaussianReal (m x) ((K x x).toNNReal + σ ^ 2)) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), tensorSlicePrior_def,
      lintegral_map ((nonparamNoisySampling σ).measurable_coe hs)
        (TensorProd.measurable_sliceLeft x)]
    simp_rw [TensorProd.sliceLeft_apply, nonparamNoisySampling_apply,
      Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
    have hbind : (∫⁻ a : MeasurableFunc X ℝ, gaussianReal (a x) (σ ^ 2) (Prod.mk x ⁻¹' s)
        ∂gaussianProcessOnFunc m hK) =
        (additiveGaussRealKernel (σ ^ 2) ∘ₘ
          ((gaussianProcessOnFunc m hK).map (MeasurableFunc.evalAt x))) (Prod.mk x ⁻¹' s) := by
      rw [Measure.bind_apply (measurable_prodMk_left hs) (Kernel.aemeasurable _),
        lintegral_map ((additiveGaussRealKernel (σ ^ 2)).measurable_coe (measurable_prodMk_left hs))
          (MeasurableFunc.measurable_evalAt x)]
      rfl
    rw [hbind, map_evalAt_isGaussianProcessOnFunc hK
        (isGaussianProcessOnFunc_gaussianProcessOnFunc m hK) x,
      additiveGaussRealKernel_comp_gaussianReal]
  have h1 : nonparamNoiseFreeSampling ∘ₘ
      tensorSlicePrior x (whiteNoiseGPKernel σ ∘ₘ gaussianProcessOnFunc m hK) =
      (Measure.dirac x).prod (gaussianReal (m x) ((K x x).toNNReal + σ ^ 2)) := by
    rw [whiteNoiseGPKernel_comp_gaussianProcessOnFunc,
      nonparamNoiseFreeSampling_comp_gaussianProcessOnFunc]
    have hnn : (K x x + whiteNoiseCov σ x x).toNNReal = (K x x).toNNReal + σ ^ 2 := by
      ext
      simp only [whiteNoiseCov_self, NNReal.coe_add, Real.coe_toNNReal', NNReal.coe_pow]
      rw [max_eq_left (add_nonneg (hK.diag_nonneg x) (sq_nonneg _)),
        max_eq_left (hK.diag_nonneg x)]
    rw [hnn]
  exact ⟨h2.trans h1.symm, h2⟩

/-- Expectation and variance of the output coordinate under `nonparamNoisySampling σ` and
`gaussianProcessOnFunc m hK` equal `m x` and `K x x + σ^2`. -/
theorem integral_and_variance_nonparamNoisySampling [MeasurableSingletonClass X] (m : X → ℝ)
    {K : X → X → ℝ} (hK : IsCovarianceKernel K) (σ : ℝ≥0) (x : X) :
    ∫ p : X × ℝ, p.2 ∂(nonparamNoisySampling σ ∘ₘ
        tensorSlicePrior x (gaussianProcessOnFunc m hK)) = m x ∧
      Var[Prod.snd; nonparamNoisySampling σ ∘ₘ
        tensorSlicePrior x (gaussianProcessOnFunc m hK)] = K x x + (σ : ℝ) ^ 2 := by
  rw [(nonparamNoisySampling_comp_tensorSlicePrior m hK σ x).2]
  have hsnd : ((Measure.dirac x).prod
      (gaussianReal (m x) ((K x x).toNNReal + σ ^ 2))).map Prod.snd =
      gaussianReal (m x) ((K x x).toNNReal + σ ^ 2) := Measure.snd_prod
  refine ⟨?_, ?_⟩
  · change ∫ p : X × ℝ, id (Prod.snd p)
        ∂((Measure.dirac x).prod (gaussianReal (m x) ((K x x).toNNReal + σ ^ 2))) = m x
    rw [← integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable, hsnd]
    exact integral_id_gaussianReal
  · rw [← variance_id_map measurable_snd.aemeasurable, hsnd, variance_id_gaussianReal]
    simp [Real.coe_toNNReal (K x x) (hK.diag_nonneg x)]

end AdditiveGaussianNoise

section ParametricModels

open MeasurableSpace

/-- Affine parametric model: maps `a : Fin (n + 1) → ℝ` to the affine function
`x ↦ ∑ j : Fin n, a j.castSucc * x j + a (Fin.last n)` in `MeasurableFunc (Fin n → ℝ) ℝ`. -/
def affineParametricMap (n : ℕ) (a : Fin (n + 1) → ℝ) : MeasurableFunc (Fin n → ℝ) ℝ :=
  ⟨fun x ↦ (∑ j : Fin n, a j.castSucc * x j) + a (Fin.last n), by fun_prop⟩

/-- Evaluation of `affineParametricMap`. -/
@[simp, grind =]
theorem affineParametricMap_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (x : Fin n → ℝ) :
    affineParametricMap n a x = (∑ j : Fin n, a j.castSucc * x j) + a (Fin.last n) := rfl

/-- `affineParametricMap n` is measurable into `MeasurableFunc (Fin n → ℝ) ℝ`. -/
@[fun_prop]
theorem measurable_affineParametricMap (n : ℕ) : Measurable (affineParametricMap n) :=
  MeasurableFunc.measurable_toMeasurableFunc_iff.mpr fun x ↦ by
    simp only [affineParametricMap_apply]; fun_prop

/-- `affineParametricMap n` is injective. -/
theorem affineParametricMap_injective (n : ℕ) : Function.Injective (affineParametricMap n) := by
  intro a b hab
  have h0 : a (Fin.last n) = b (Fin.last n) := by
    have hval := DFunLike.congr_fun hab 0
    simpa using hval
  ext i
  refine Fin.lastCases h0 (fun j ↦ ?_) i
  let e : Fin n → ℝ := fun k ↦ if k = j then 1 else 0
  have hval := DFunLike.congr_fun hab e
  simp only [affineParametricMap_apply, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, h0] at hval
  linarith

/-- Elliptic / quadratic parametric model: maps `a : Fin (n * n + n + 1) → ℝ` to the quadratic
polynomial `x ↦ ∑ j, a_j x_j + ∑ j k, a_{n + n j + k} x_j x_k + a_{n^2 + n}` in
`MeasurableFunc (Fin n → ℝ) ℝ`. -/
def ellipticParametricMap (n : ℕ) (a : Fin (n * n + n + 1) → ℝ) :
    MeasurableFunc (Fin n → ℝ) ℝ :=
  ⟨fun x ↦
    (∑ j : Fin n, a ⟨j.1, by omega⟩ * x j) +
      (∑ j : Fin n, ∑ k : Fin n,
        a ⟨n + n * j.1 + k.1, by
          have hj : j.1 + 1 ≤ n := j.2
          have hk : k.1 < n := k.2
          have hmul : n * j.1 + n ≤ n * n := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n hj
          omega⟩ * x j * x k) +
      a ⟨n * n + n, by omega⟩, by fun_prop⟩

/-- `ellipticParametricMap n` is measurable into `MeasurableFunc (Fin n → ℝ) ℝ`. -/
@[fun_prop]
theorem measurable_ellipticParametricMap (n : ℕ) : Measurable (ellipticParametricMap n) :=
  MeasurableFunc.measurable_toMeasurableFunc_iff.mpr fun x ↦ by
    dsimp only [ellipticParametricMap, MeasurableFunc.coe_mk]
    fun_prop

/-- Parametric sampling distribution: composes `nonparamNoisySampling σ` with `1_X ⊗ δ_i` for any
measurable parametric map `i : (Fin p → ℝ) → MeasurableFunc X ℝ`. -/
noncomputable def paramSampling {X : Type*} [MeasurableSpace X] {p : ℕ}
    (i : (Fin p → ℝ) → MeasurableFunc X ℝ) (hi : Measurable i) (σ : ℝ≥0) :
    Kernel (TensorProd X (Fin p → ℝ)) (X × ℝ) :=
  nonparamNoisySampling σ ∘ₖ
    Kernel.deterministic (TensorProd.map id i) (TensorProd.measurable_map measurable_id hi)

/-- `paramSampling` is a Markov kernel. -/
instance instIsMarkovKernelParamSampling {X : Type*} [MeasurableSpace X] {p : ℕ}
    (i : (Fin p → ℝ) → MeasurableFunc X ℝ) (hi : Measurable i) (σ : ℝ≥0) :
    IsMarkovKernel (paramSampling i hi σ) := by
  rw [paramSampling]; infer_instance

/-- Fiber law of `paramSampling i hi σ` at `(x, a)` is `δ_x × N(i a x, σ^2)`. -/
@[simp, grind =]
theorem paramSampling_apply {X : Type*} [MeasurableSpace X] {p : ℕ}
    (i : (Fin p → ℝ) → MeasurableFunc X ℝ) (hi : Measurable i) (σ : ℝ≥0)
    (x : X) (a : Fin p → ℝ) :
    paramSampling i hi σ ⟨x, a⟩ = (Measure.dirac x).prod (gaussianReal (i a x) (σ ^ 2)) := by
  rw [paramSampling, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply,
    TensorProd.map_apply, id_eq, nonparamNoisySampling_apply]

/-- Rectangle likelihood of `paramSampling i hi σ`:
`S(A × B | (x, a)) = δ_x(A) * N(i a x, σ^2)(B)`. -/
theorem paramSampling_apply_prod {X : Type*} [MeasurableSpace X] {p : ℕ}
    (i : (Fin p → ℝ) → MeasurableFunc X ℝ) (hi : Measurable i) (σ : ℝ≥0)
    (x : X) (a : Fin p → ℝ) (A : Set X) (B : Set ℝ) :
    paramSampling i hi σ ⟨x, a⟩ (A ×ˢ B) =
      (Measure.dirac x A) * gaussianReal (i a x) (σ ^ 2) B := by
  rw [paramSampling_apply, Measure.prod_prod]

end ParametricModels

end NonparametricAndParametricModels

end Papers.arxiv_1312_1445
