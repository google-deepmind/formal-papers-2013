module

public import PaperLib.MeasureTheory.MeasurableSpace.TensorClosed
public import PaperLib.Probability.Kernel.PerfectDisintegration
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Conditioning

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Bayesian Inference Maps for Nonparametric and Parametric Gaussian Models

Formalizes Section 8 of Culbertson and Sturtz,
*Bayesian Machine Learning via Category Theory* (`arXiv:1312.1445v1`, December 2013, Public Domain):

1. **Noise-Free GP Inference Map (Section 8.1)**:
   `gpCondKernelFunc`, `noiseFree_isBayesianInverse`, `noiseFree_isBayesianInverse_func`,
   sequential-versus-batch equivalence `gpSeq_eq_gpBatch_summary`, SMwCC pointwise posterior
   marginals, and the mean-shift formula discrepancy witness (`erratum_condMean_eval_discrepancy`).
2. **Noisy GP Inference Map and Discrepancies (Section 8.2)**:
   counterexample disproving `I_* = δ_{Id}` for additive Gaussian noise
   (`erratum_noisy_identity_not_isBayesianInverse`), variance discrepancy of the `κ^1` covariance
   formula (`erratum_noisy_kappa_one_discrepancy`), and the repaired Bayesian-inverse theorems
   `noisy_gp_isBayesianInverse` and `noisy_gp_isBayesianInverse_func`.
3. **Parametric Inference Maps (Section 8.3, Lemma 16)**:
   pushforward GP theorem (`linearParamCov`, `isCovarianceKernel_linearParamCov`,
   `map_linearParam_multivariateGaussian`, `linearParamMap`,
   `map_linearParam_multivariateGaussian_func`), non-measurability of an arbitrary linear dual
   functional (`erratum_nonMeasurable_linearFunctional`), finite evaluation-set left inverse
   (`exists_evalMatrix_isUnit_of_linearIndependent`, `parametricLeftInverse`,
   `parametricLeftInverseFunc`, `parametric_star_isBayesianInverse`,
   `parametric_star_isBayesianInverse_func`), exact-form parametric posterior
   (`parametric_noisy_isBayesianInverse`, `parametric_noisy_isBayesianInverse_func`,
   `parametric_noisy_posterior_law`, `parametric_noisy_posterior_law_func`), and the line 3032
   posterior formula discrepancy witness (`erratum_parametric_posterior_line3032_discrepancy`).

## Main declarations

All declarations live in `namespace Papers.arxiv_1312_1445`:
- `gpCondKernelFunc`, `noiseFree_isBayesianInverse`, `noiseFree_isBayesianInverse_func`,
  `gpCondKernel_map_eval`, `erratum_condMean_eval_discrepancy`
- `erratum_noisy_identity_not_isBayesianInverse`, `kappaOneCov`,
  `erratum_noisy_kappa_one_discrepancy`, `noisy_gp_isBayesianInverse`,
  `noisy_gp_isBayesianInverse_func`
- `linearParamMean`, `linearParamCov`, `isCovarianceKernel_linearParamCov`,
  `map_linearParam_multivariateGaussian`, `linearParamMap`,
  `map_linearParam_multivariateGaussian_func`, `erratum_nonMeasurable_linearFunctional`,
  `exists_evalMatrix_isUnit_of_linearIndependent`, `parametricLeftInverse`,
  `parametricLeftInverseFunc`, `parametric_star_isBayesianInverse`,
  `parametric_star_isBayesianInverse_func`, `paramPostMean`, `paramPostCov`,
  `parametric_noisy_isBayesianInverse`, `parametric_noisy_isBayesianInverse_func`,
  `parametric_noisy_posterior_law`, `parametric_noisy_posterior_law_func`,
  `erratum_parametric_posterior_line3032_discrepancy`

## Source correspondence

- `bmlvct.tex`:
  - Section 8.1 (noise-free GP inference, conditional mean/covariance updates, SMwCC diagram):
    `gpCondKernelFunc`, `noiseFree_isBayesianInverse`, `noiseFree_isBayesianInverse_func`,
    `gpCondKernel_map_eval`.
  - Section 8.2 (noisy Gaussian-additive GP inference): `noisy_gp_isBayesianInverse`,
    `erratum_noisy_identity_not_isBayesianInverse`, `erratum_noisy_kappa_one_discrepancy`.
  - Section 8.3 (parametric inference, Lemma 16, inference and pushforward diagrams):
    `map_linearParam_multivariateGaussian`, `map_linearParam_multivariateGaussian_func`,
    `parametric_star_isBayesianInverse`, `parametric_star_isBayesianInverse_func`,
    `parametric_noisy_isBayesianInverse`, `parametric_noisy_isBayesianInverse_func`,
    `parametric_noisy_posterior_law`, `parametric_noisy_posterior_law_func`.

## Formalization notes

- **Section 8.1 mean-shift display discrepancies (`bmlvct.tex` lines 2600 and 2720)**: line 2600
  prints `m(\xv)` instead of `m(\zv)` in the leading term of `m^1(\zv)`, and line 2720 prints
  `(y - \xv)` instead of `(y - m(\xv))` in the expanded integral
  (`erratum_condMean_eval_discrepancy`).
- **Section 8.2 `I_* = δ_{Id}` and `κ^1` (`bmlvct.tex` lines 2797–2806)**: the claim that
  `I_* = δ_{Id}` is a Bayesian inverse for the additive Gaussian noise kernel `N` fails whenever
  `σ > 0` (`erratum_noisy_identity_not_isBayesianInverse`). Furthermore, `κ^1` formed from
  `κ = k + k_N` gives `0` at the observed point `x` and adds a spurious `+ σ^2` to the diagonal
  variance at unobserved points `w ≠ x` (`erratum_noisy_kappa_one_discrepancy`). Using
  `gpCondKernel` directly yields the exact Bayesian inverse (`noisy_gp_isBayesianInverse`).
- **Section 8.3 dual functionals and parametric posterior (`bmlvct.tex` lines 2960–3034)**: an
  arbitrary algebraic extension of a dual basis `{f_j^*}` to `Y^X` need not be measurable with
  respect to the cylindrical σ-algebra (`erratum_nonMeasurable_linearFunctional`). Choosing `p`
  linearly independent evaluation points (`exists_evalMatrix_isUnit_of_linearIndependent`) gives a
  measurable finite-evaluation left inverse `parametricLeftInverse` / `parametricLeftInverseFunc`,
  yielding the exact multivariate Gaussian posterior `multivariateGaussian paramPostMean
  paramPostCov` (`parametric_noisy_posterior_law`, `parametric_noisy_posterior_law_func`),
  resolving the omitted `M^{-1}` step at lines 3012–3029 and the `κ^1` and `m^T x` errors at
  line 3032 (`erratum_parametric_posterior_line3032_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_1312_1445

open Complex Finset MeasurableSpace Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Noise-Free GP Inference Map (Section 8.1) -/

section NoiseFreeInference

/-- Measurability of `y ↦ (gpCondKernel m K hK x τ hτ hpos y).toMeasurableFunc` into
`Measure (MeasurableFunc X ℝ)` via Dynkin's `π`-`λ` theorem on `separatedCylinders X ℝ`. -/
theorem measurable_toMeasurableFunc_gpCond {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (m : X → ℝ) (K : X → X → ℝ) (hK : IsCovarianceKernel K)
    (x : X) (τ : ℝ) (hτ : 0 ≤ τ) (hpos : 0 < K x x + τ) :
    Measurable (fun y : ℝ ↦
      (gpCondKernel m K hK x τ hτ hpos y).toMeasurableFunc) := by
  classical
  refine _root_.Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_separatedCylinders.symm isPiSystem_separatedCylinders fun S hS ↦ ?_
  rcases hS with rfl | ⟨I, A, _, _, hA, rfl⟩
  · simp only [measure_empty]; exact measurable_const
  · let T : Set (I → ℝ) := {v | ∀ i : I, v i ∈ A i.1}
    have hT : MeasurableSet T := by
      have heq : T = ⋂ i : I, (fun v : I → ℝ ↦ v i) ⁻¹' A i.1 := by ext v; simp [T]
      rw [heq]; exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (hA i.1 i.2).1
    have hpre : (⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' A i) =
        (fun g : MeasurableFunc X ℝ ↦ (g : X → ℝ)) ⁻¹' cylinder I T := by
      ext g; simp only [mem_iInter, Set.mem_preimage]
      exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
    have hstep : ∀ y : ℝ,
        (gpCondKernel m K hK x τ hτ hpos y).toMeasurableFunc
          (⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' A i) =
        gpCondKernel m K hK x τ hτ hpos y (cylinder I T) := fun y ↦ by
      rw [hpre, Measure.toMeasurableFunc_preimage _ (hT.cylinder I)]
    simp_rw [hstep]
    exact ((gpCondKernel m K hK x τ hτ hpos).measurable_coe (hT.cylinder I))

/-- Posterior Gaussian-process Markov kernel on `MeasurableFunc X ℝ` obtained by transferring
`gpCondKernel` via `Measure.toMeasurableFunc`. -/
noncomputable def gpCondKernelFunc {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (m : X → ℝ) (K : X → X → ℝ) (hK : IsCovarianceKernel K) (x : X) (τ : ℝ) (hτ : 0 ≤ τ)
    (hpos : 0 < K x x + τ) : Kernel ℝ (MeasurableFunc X ℝ) :=
  Kernel.mk (α := ℝ) (β := MeasurableFunc X ℝ)
    (fun y ↦ (gpCondKernel m K hK x τ hτ hpos y).toMeasurableFunc)
    (measurable_toMeasurableFunc_gpCond m K hK x τ hτ hpos)

/-- Definitional expansion of `gpCondKernelFunc`. -/
theorem gpCondKernelFunc_def {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (m : X → ℝ) (K : X → X → ℝ) (hK : IsCovarianceKernel K) (x : X) (τ : ℝ) (hτ : 0 ≤ τ)
    (hpos : 0 < K x x + τ) :
    gpCondKernelFunc m K hK x τ hτ hpos =
      Kernel.mk (α := ℝ) (β := MeasurableFunc X ℝ)
        (fun y ↦ (gpCondKernel m K hK x τ hτ hpos y).toMeasurableFunc)
        (measurable_toMeasurableFunc_gpCond m K hK x τ hτ hpos) := rfl

/-- Evaluation of `gpCondKernelFunc` at `y : ℝ`. -/
@[simp, grind =]
theorem gpCondKernelFunc_apply {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (m : X → ℝ) (K : X → X → ℝ) (hK : IsCovarianceKernel K) (x : X) (τ : ℝ) (hτ : 0 ≤ τ)
    (hpos : 0 < K x x + τ) (y : ℝ) :
    gpCondKernelFunc m K hK x τ hτ hpos y =
      (gpCondKernel m K hK x τ hτ hpos y).toMeasurableFunc := rfl

/-- `gpCondKernelFunc` is a Markov kernel. -/
instance instIsMarkovKernelGpCondKernelFunc {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (m : X → ℝ) (K : X → X → ℝ) (hK : IsCovarianceKernel K)
    (x : X) (τ : ℝ) (hτ : 0 ≤ τ) (hpos : 0 < K x x + τ) :
    IsMarkovKernel (gpCondKernelFunc m K hK x τ hτ hpos) where
  isProbabilityMeasure y := by rw [gpCondKernelFunc_apply]; infer_instance

/-- Noise-free GP inference map on path space: when `0 < K x x`, `gpCondKernel m K hK x 0 le_rfl _`
is a Bayesian inverse for `gaussianProcessLaw m K hK` and deterministic evaluation
`Kernel.deterministic (fun g : X → ℝ ↦ g x)`. -/
theorem noiseFree_isBayesianInverse {X : Type*} (m : X → ℝ) {K : X → X → ℝ}
    (hK : IsCovarianceKernel K) (x : X) (hpos : 0 < K x x) :
    IsBayesianInverse (gaussianProcessLaw m K hK)
      (Kernel.deterministic (fun g : X → ℝ ↦ g x) (measurable_pi_apply x))
      (gpCondKernel m K hK x 0 le_rfl (by simpa using hpos)) := by
  rw [isBayesianInverse_iff_setLIntegral_eq]
  intro A B hA hB
  rw [Measure.deterministic_comp_eq_map, map_eval_gaussianProcessLaw]
  exact lintegral_deterministic_eval_gaussianProcessLaw m hK x hpos hA hB

/-- Noise-free GP inference map on `MeasurableFunc X ℝ`: when `[MeasurableSingletonClass X]` and
`0 < K x x`, `gpCondKernelFunc m K hK x 0 le_rfl _` is a Bayesian inverse for
`(gaussianProcessLaw m K hK).toMeasurableFunc` and `δ_{ev_x}`. -/
theorem noiseFree_isBayesianInverse_func {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (m : X → ℝ) {K : X → X → ℝ} (hK : IsCovarianceKernel K)
    (x : X) (hpos : 0 < K x x) :
    IsBayesianInverse (gaussianProcessLaw m K hK).toMeasurableFunc
      (Kernel.deterministic (MeasurableFunc.evalAt x : MeasurableFunc X ℝ → ℝ)
        (MeasurableFunc.measurable_evalAt x))
      (gpCondKernelFunc m K hK x 0 le_rfl (by simpa using hpos)) := by
  rw [isBayesianInverse_iff_setLIntegral_eq]
  intro A B hA hB
  have hA' : MeasurableSet[MeasurableSpace.comap
      (fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ)) inferInstance] A := by
    rwa [MeasurableFunc.comap_coe_eq]
  rcases MeasurableSpace.measurableSet_comap.mp hA' with ⟨C, hC, rfl⟩
  have hmap_eval : ((gaussianProcessLaw m K hK).toMeasurableFunc).map
      (MeasurableFunc.evalAt x) = gaussianReal (m x) (K x x).toNNReal := by
    have hcomp : (MeasurableFunc.evalAt x : MeasurableFunc X ℝ → ℝ) =
        (fun g : X → ℝ ↦ g x) ∘ (fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply x) MeasurableFunc.measurable_coe,
      Measure.map_coe_toMeasurableFunc, map_eval_gaussianProcessLaw]
  rw [Measure.deterministic_comp_eq_map, hmap_eval]
  have hL : ∫⁻ f in (fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ)) ⁻¹' C,
        Kernel.deterministic (MeasurableFunc.evalAt x : MeasurableFunc X ℝ → ℝ)
          (MeasurableFunc.measurable_evalAt x) f B
        ∂(gaussianProcessLaw m K hK).toMeasurableFunc =
      ∫⁻ g in C, Kernel.deterministic (fun g : X → ℝ ↦ g x) (measurable_pi_apply x) g B
        ∂gaussianProcessLaw m K hK := by
    have h_eq : ∀ f : MeasurableFunc X ℝ,
        Kernel.deterministic (MeasurableFunc.evalAt x : MeasurableFunc X ℝ → ℝ)
          (MeasurableFunc.measurable_evalAt x) f B =
        Kernel.deterministic (fun g : X → ℝ ↦ g x) (measurable_pi_apply x) (f : X → ℝ) B :=
      fun f ↦ by
        rw [Kernel.deterministic_apply' _ _ hB, Kernel.deterministic_apply' _ _ hB]; rfl
    simp_rw [h_eq]
    rw [← setLIntegral_map hC ((Kernel.deterministic _ _).measurable_coe hB)
        MeasurableFunc.measurable_coe,
      Measure.map_coe_toMeasurableFunc]
  have hR : ∫⁻ y in B, gpCondKernelFunc m K hK x 0 le_rfl (by simpa using hpos) y
        ((fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ)) ⁻¹' C)
        ∂gaussianReal (m x) (K x x).toNNReal =
      ∫⁻ y in B, gpCondKernel m K hK x 0 le_rfl (by simpa using hpos) y C
        ∂gaussianReal (m x) (K x x).toNNReal := by
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    rw [gpCondKernelFunc_apply, Measure.toMeasurableFunc_preimage _ hC]
  rw [hL, hR]
  exact lintegral_deterministic_eval_gaussianProcessLaw m hK x hpos hC hB

/-- Parameterized evaluation transpose of the posterior GP kernel: evaluating
`gpCondKernel m K hK x τ hτ hpos y` at any coordinate `z` yields
`gaussianReal (gpCondMean ...) (gpCondCov ... z z).toNNReal`. -/
theorem gpCondKernel_map_eval {X : Type*} (m : X → ℝ) {K : X → X → ℝ} (hK : IsCovarianceKernel K)
    (x : X) (τ : ℝ) (hτ : 0 ≤ τ) (hpos : 0 < K x x + τ) (y : ℝ) (z : X) :
    (gpCondKernel m K hK x τ hτ hpos y).map (fun g : X → ℝ ↦ g z) =
      gaussianReal (gpCondMean m K x τ y z) (gpCondCov K x τ z z).toNNReal := by
  rw [gpCondKernel_apply, map_eval_gaussianProcessLaw]

/-- Sequential-versus-batch GP conditioning: equivalence of recursive rank-one updates
`(gpSeqMean, gpSeqCov)` and batch matrix updates `(gpBatchMean, gpBatchCov)`. -/
theorem gpSeq_eq_gpBatch_summary {X : Type*} {n : ℕ} (m : X → ℝ) {K : X → X → ℝ}
    (hK : IsCovarianceKernel K) (xs : Fin n → X) (ys : Fin n → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hpos : ((Matrix.of fun i j : Fin n ↦ K (xs i) (xs j)) + τ • 1).PosDef) :
    (∀ z, gpSeqMean m K xs ys τ z = gpBatchMean m K xs ys τ z) ∧
      (∀ w z, gpSeqCov K xs τ w z = gpBatchCov K xs τ w z) :=
  ⟨fun z ↦ gpSeqMean_eq_gpBatchMean m hK xs ys hτ hpos z,
    fun w z ↦ gpSeqCov_eq_gpBatchCov hK xs hτ hpos w z⟩

/-- Witness showing that the GP conditional mean `m z + (K z x / K x x) * (y - m x)` differs from
`m z + (K z x / K x x) * (y - x)` when `m x ≠ x`. -/
theorem erratum_condMean_eval_discrepancy :
    let m : ℝ → ℝ := fun _ ↦ 2
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    gpCondMean m K 0 0 5 1 = 5 ∧
      m 1 + (K 1 0 / K 0 0) * (5 - (0 : ℝ)) = 7 := by
  norm_num [gpCondMean_def]

end NoiseFreeInference

/-! ### 2. Noisy Measurement Inference Map and Discrepancies (Section 8.2) -/

section NoisyInferenceAndErrata

private lemma gaussianReal_set_pos {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ}
    (hvol : volume s ≠ 0) : 0 < gaussianReal μ v s := by
  by_contra hle
  rw [not_lt, nonpos_iff_eq_zero] at hle
  exact hvol (gaussianReal_absolutelyContinuous' μ hv hle)

/-- Counterexample showing that on `ℝ`, the identity Markov kernel `Kernel.id` is not a Bayesian
inverse for prior `gaussianReal 0 1` and additive Gaussian noise `additiveGaussRealKernel 1`. -/
theorem erratum_noisy_identity_not_isBayesianInverse :
    ¬ IsBayesianInverse (gaussianReal 0 1) (additiveGaussRealKernel 1) Kernel.id := by
  intro h
  have hrect := (isBayesianInverse_iff_setLIntegral_eq _ _ _).mp h (Set.Iic 0) (Set.Ioi 0)
    measurableSet_Iic measurableSet_Ioi
  have hR : ∫⁻ y in Set.Ioi (0 : ℝ), (Kernel.id : Kernel ℝ ℝ) y (Set.Iic 0)
      ∂(additiveGaussRealKernel 1 ∘ₘ gaussianReal 0 1) = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ioi fun y hy ↦ ?_
    have hnot : y ∉ Set.Iic (0 : ℝ) := by
      simp only [Set.mem_Ioi] at hy; simp only [Set.mem_Iic, not_le]; exact hy
    simp [Kernel.id_apply, Measure.dirac_apply' _ measurableSet_Iic, hnot]
  rw [hR] at hrect
  have hpos_integrand : ∀ a ∈ Set.Iic (0 : ℝ), 0 < additiveGaussRealKernel 1 a (Set.Ioi 0) :=
    fun a _ ↦ by
      rw [additiveGaussRealKernel_apply]
      exact gaussianReal_set_pos one_ne_zero (by simp)
  have hmu : (gaussianReal 0 1) (Set.Iic 0) ≠ 0 :=
    (gaussianReal_set_pos one_ne_zero (by simp)).ne'
  by_contra hnot_pos
  have h0 : ∫⁻ a in Set.Iic (0 : ℝ), additiveGaussRealKernel 1 a (Set.Ioi 0)
      ∂gaussianReal 0 1 = 0 := hrect
  have hae0 : ∀ᵐ a ∂(gaussianReal 0 1).restrict (Set.Iic 0),
      additiveGaussRealKernel 1 a (Set.Ioi 0) = 0 :=
    (lintegral_eq_zero_iff ((additiveGaussRealKernel 1).measurable_coe measurableSet_Ioi)).mp h0
  have hae_pos : ∀ᵐ a ∂(gaussianReal 0 1).restrict (Set.Iic 0),
      0 < additiveGaussRealKernel 1 a (Set.Ioi 0) :=
    (ae_restrict_iff' measurableSet_Iic).mpr (ae_of_all _ hpos_integrand)
  have hfalse : ∀ᵐ (_ : ℝ) ∂(gaussianReal 0 1).restrict (Set.Iic 0), False := by
    filter_upwards [hae0, hae_pos] with a ha0 hapos
    exact hapos.ne' ha0
  rw [ae_iff, not_false_eq_true] at hfalse
  have hzero_set : (gaussianReal 0 1) (Set.Iic 0) = 0 := by
    simpa [Measure.restrict_apply MeasurableSet.univ] using hfalse
  exact hmu hzero_set

/-- The `κ^1` posterior covariance formed by applying the noise-free update to
`κ(u, v) = K u v + (if u = v then σ^2 else 0)`. -/
noncomputable def kappaOneCov {X : Type*} (K : X → X → ℝ) (x : X) (σ : ℝ≥0) (w z : X) : ℝ :=
  let _ := Classical.decEq X
  let κ := fun u v ↦ K u v + if u = v then (σ : ℝ) ^ 2 else 0
  gpCondCov κ x 0 w z

/-- Discrepancy witness for `kappaOneCov`: for any `0 < σ` and `0 < K x x`, `kappaOneCov K x σ`
vanishes at `(x, x)` (`0 < gpCondCov K x (σ^2) x x`), strictly exceeds `gpCondCov K x (σ^2) w w`
by `(σ : ℝ)^2` at every unobserved diagonal point `w ≠ x`, and agrees with `gpCondCov K x (σ^2) w z`
on distinct points `w ≠ z`, `w ≠ x`, `z ≠ x`. -/
theorem erratum_noisy_kappa_one_discrepancy {X : Type*} (K : X → X → ℝ) {x : X} {σ : ℝ≥0}
    (hKxx : 0 < K x x) (hσ : 0 < (σ : ℝ)) :
    (kappaOneCov K x σ x x = 0 ∧ 0 < gpCondCov K x (σ ^ 2) x x) ∧
      (∀ w, w ≠ x → kappaOneCov K x σ w w = gpCondCov K x (σ ^ 2) w w + (σ : ℝ) ^ 2) ∧
      (∀ w z, w ≠ z → w ≠ x → z ≠ x → kappaOneCov K x σ w z = gpCondCov K x (σ ^ 2) w z) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [kappaOneCov, gpCondCov_def]
    simp
  · exact (gpCondCov_self_pos_of_pos hKxx (sq_pos_of_pos hσ)).1
  · intro w hwx
    dsimp only [kappaOneCov, gpCondCov_def]
    simp [hwx, hwx.symm]; ring
  · intro w z hwz hwx hzx
    dsimp only [kappaOneCov, gpCondCov_def]
    simp [hwz, hwx, hzx.symm]

/-- Noisy GP inference map on path space: `gpCondKernel m K hK x v _ _` is a Bayesian inverse for
`gaussianProcessLaw m K hK` and `additiveGaussEvalKernel x v` whenever `0 < K x x + v`. -/
theorem noisy_gp_isBayesianInverse {X : Type*} (m : X → ℝ) {K : X → X → ℝ}
    (hK : IsCovarianceKernel K) (x : X) (v : ℝ≥0) (hpos : 0 < K x x + (v : ℝ)) :
    IsBayesianInverse (gaussianProcessLaw m K hK) (additiveGaussEvalKernel x v)
      (gpCondKernel m K hK x v v.coe_nonneg hpos) := by
  rw [isBayesianInverse_iff_setLIntegral_eq]
  intro A B hA hB
  rw [additiveGaussEvalKernel_comp_gaussianProcessLaw m hK x v]
  exact lintegral_additiveGaussEvalKernel_gaussianProcessLaw m hK x v hpos hA hB

/-- Noisy GP inference map on `MeasurableFunc X ℝ`: when `[MeasurableSingletonClass X]` and
`0 < K x x + v`, `gpCondKernelFunc m K hK x v _ _` is a Bayesian inverse for
`(gaussianProcessLaw m K hK).toMeasurableFunc` and the noisy coordinate evaluation kernel
`(additiveGaussRealKernel v).comap (MeasurableFunc.evalAt x) _`. -/
theorem noisy_gp_isBayesianInverse_func {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (m : X → ℝ) {K : X → X → ℝ} (hK : IsCovarianceKernel K)
    (x : X) (v : ℝ≥0) (hpos : 0 < K x x + (v : ℝ)) :
    IsBayesianInverse (gaussianProcessLaw m K hK).toMeasurableFunc
      ((additiveGaussRealKernel v).comap (MeasurableFunc.evalAt x)
        (MeasurableFunc.measurable_evalAt x))
      (gpCondKernelFunc m K hK x v v.coe_nonneg hpos) := by
  rw [isBayesianInverse_iff_setLIntegral_eq]
  intro A B hA hB
  have hA' : MeasurableSet[MeasurableSpace.comap
      (fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ)) inferInstance] A := by
    rwa [MeasurableFunc.comap_coe_eq]
  rcases MeasurableSpace.measurableSet_comap.mp hA' with ⟨C, hC, rfl⟩
  have h_eq : ∀ f : MeasurableFunc X ℝ,
      ((additiveGaussRealKernel v).comap (MeasurableFunc.evalAt x)
        (MeasurableFunc.measurable_evalAt x)) f = additiveGaussEvalKernel x v (f : X → ℝ) :=
    fun _ ↦ rfl
  have hcomp_eval : ((additiveGaussRealKernel v).comap (MeasurableFunc.evalAt x)
        (MeasurableFunc.measurable_evalAt x)) ∘ₘ (gaussianProcessLaw m K hK).toMeasurableFunc =
      gaussianReal (m x) ((K x x).toNNReal + v) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp_rw [h_eq]
    rw [← lintegral_map ((additiveGaussEvalKernel x v).measurable_coe hs)
        MeasurableFunc.measurable_coe,
      Measure.map_coe_toMeasurableFunc,
      ← Measure.bind_apply hs (Kernel.aemeasurable _),
      additiveGaussEvalKernel_comp_gaussianProcessLaw m hK x v]
  have hL : ∫⁻ f in (fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ)) ⁻¹' C,
        (additiveGaussRealKernel v).comap (MeasurableFunc.evalAt x)
          (MeasurableFunc.measurable_evalAt x) f B
        ∂(gaussianProcessLaw m K hK).toMeasurableFunc =
      ∫⁻ g in C, additiveGaussEvalKernel x v g B ∂gaussianProcessLaw m K hK := by
    simp_rw [h_eq]
    rw [← setLIntegral_map hC ((additiveGaussEvalKernel x v).measurable_coe hB)
        MeasurableFunc.measurable_coe,
      Measure.map_coe_toMeasurableFunc]
  have hR : ∫⁻ y in B, gpCondKernelFunc m K hK x v v.coe_nonneg hpos y
        ((fun f : MeasurableFunc X ℝ ↦ (f : X → ℝ)) ⁻¹' C)
        ∂gaussianReal (m x) ((K x x).toNNReal + v) =
      ∫⁻ y in B, gpCondKernel m K hK x v v.coe_nonneg hpos y C
        ∂gaussianReal (m x) ((K x x).toNNReal + v) := by
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    rw [gpCondKernelFunc_apply, Measure.toMeasurableFunc_preimage _ hC]
  rw [hcomp_eval, hL, hR]
  exact lintegral_additiveGaussEvalKernel_gaussianProcessLaw m hK x v hpos hC hB

end NoisyInferenceAndErrata

/-! ### 3. Inference Map for Parametric Models (Section 8.3) -/

section ParametricInference

/-- Pushforward mean `x ↦ ∑ j, μ.ofLp j * f j x` of a linear parametric family `f : Fin p → X → ℝ`
under mean vector `μ : EuclideanSpace ℝ (Fin p)`. -/
def linearParamMean {X : Type*} {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (f : Fin p → X → ℝ) (x : X) : ℝ :=
  ∑ j : Fin p, μ.ofLp j * f j x

/-- Definitional expansion of `linearParamMean`. -/
theorem linearParamMean_def {X : Type*} {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (f : Fin p → X → ℝ) (x : X) :
    linearParamMean μ f x = ∑ j : Fin p, μ.ofLp j * f j x := rfl

/-- Pushforward covariance kernel `K̂(w, z) = (f · w) ⬝ᵥ S *ᵥ (f · z)` (`u^T k v`). -/
def linearParamCov {X : Type*} {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (f : Fin p → X → ℝ) (w z : X) : ℝ :=
  (fun j ↦ f j w) ⬝ᵥ S *ᵥ (fun j ↦ f j z)

/-- Definitional expansion of `linearParamCov`. -/
theorem linearParamCov_def {X : Type*} {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (f : Fin p → X → ℝ) (w z : X) :
    linearParamCov S f w z = (fun j ↦ f j w) ⬝ᵥ S *ᵥ (fun j ↦ f j z) := rfl

/-- When `S` is positive semidefinite, `linearParamCov S f` is a covariance kernel on `X`. -/
theorem isCovarianceKernel_linearParamCov {X : Type*} {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (f : Fin p → X → ℝ) : IsCovarianceKernel (linearParamCov S f) := by
  intro I
  classical
  let A : Matrix I (Fin p) ℝ := Matrix.of fun i j ↦ f j i.1
  have heq : (Matrix.of fun i j : I ↦ linearParamCov S f i.1 j.1) = A * S * Aᵀ := by
    ext i j
    simp only [A, linearParamCov_def, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A

/-- Parametric Gaussian pushforward: pushing `multivariateGaussian μ S` forward along
`a ↦ (x ↦ ∑ j, a.ofLp j * f j x)` yields
`gaussianProcessLaw (linearParamMean μ f) (linearParamCov S f) _`. -/
theorem map_linearParam_multivariateGaussian {X : Type*} {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (f : Fin p → X → ℝ) :
    (multivariateGaussian μ S).map (fun (a : EuclideanSpace ℝ (Fin p)) (x : X) ↦
        ∑ j : Fin p, a.ofLp j * f j x) =
      gaussianProcessLaw (linearParamMean μ f) (linearParamCov S f)
        (isCovarianceKernel_linearParamCov hS f) := by
  classical
  refine projectiveLimit_eq_of_isProjectiveLimit
    (isProjectiveMeasureFamily_gaussianProjectiveFamily (linearParamMean μ f)
      (isCovarianceKernel_linearParamCov hS f)) fun I ↦ ?_
  let iMap : EuclideanSpace ℝ (Fin p) → X → ℝ := fun a x ↦ ∑ j : Fin p, a.ofLp j * f j x
  have hiMap : Measurable iMap := measurable_pi_iff.mpr fun x ↦ by
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.mul measurable_const
  rw [Measure.map_map (Finset.measurable_restrict I) hiMap]
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  let A : Matrix I (Fin p) ℝ := Matrix.of fun i j ↦ f j i.1
  have hcomp : ((⇑(MeasurableEquiv.toLp 2 (I → ℝ))) ∘ I.restrict ∘ iMap) =
      fun a ↦ Matrix.toEuclideanLin A a + 0 := by
    ext a i
    simp [iMap, A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hmean : Matrix.toEuclideanLin A μ + 0 = toLp 2 (I.restrict (linearParamMean μ f)) := by
    ext i
    simp [A, linearParamMean, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hcov : A * S * Aᵀ = Matrix.of fun i j : I ↦ linearParamCov S f i.1 j.1 := by
    ext i j
    simp only [A, linearParamCov, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
      ((Finset.measurable_restrict I).comp hiMap),
    hcomp, TauCeti.Probability.map_affine_multivariateGaussian μ hS A 0, hmean, hcov,
    gaussianProjectiveFamily_def,
    Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
      (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable]
  have hid : ((MeasurableEquiv.toLp 2 (I → ℝ)) ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) = id := by
    ext v; simp
  rw [hid, Measure.map_id]

/-- Non-measurable algebraic dual functional: there exists a linear functional
`ψ : (ℝ → ℝ) →ₗ[ℝ] ℝ` sending `1` to `1` and vanishing on all functions with countable support
whose restriction to `MeasurableFunc ℝ ℝ` is not measurable with respect to the cylindrical
σ-algebra. -/
theorem erratum_nonMeasurable_linearFunctional :
    ∃ ψ : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      ψ (fun _ ↦ 1) = 1 ∧ (∀ g : ℝ → ℝ, (Function.support g).Countable → ψ g = 0) ∧
        ¬ Measurable (fun f : MeasurableFunc ℝ ℝ ↦ ψ f) := by
  let U : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {g : ℝ → ℝ | (Function.support g).Countable}
      add_mem' := fun {f g} hf hg ↦ (hf.union hg).mono (Function.support_add f g)
      zero_mem' := by simp
      smul_mem' := fun c {f} hf ↦ hf.mono fun x (hx : (c • f) x ≠ 0) ↦
        show f x ≠ 0 from fun hfx ↦ hx (by simp [hfx]) }
  let x₀ : (ℝ → ℝ) ⧸ U := Submodule.Quotient.mk (fun _ : ℝ ↦ (1 : ℝ))
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    have hcount : (Set.univ : Set ℝ).Countable := by
      simpa [U, Function.support_const (one_ne_zero : (1 : ℝ) ≠ 0)] using h0
    have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 := by
      rw [← Cardinal.mk_univ]; exact Cardinal.mk_le_aleph0_iff.mpr hcount
    exact not_lt_of_ge (Cardinal.mk_real ▸ hle) Cardinal.aleph0_lt_continuum
  let S₀ : Submodule ℝ ((ℝ → ℝ) ⧸ U) := Submodule.span ℝ {x₀}
  obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S₀
  let eSW : ((ℝ → ℝ) ⧸ U) ≃ₗ[ℝ] S₀ × W := (Submodule.prodEquivOfIsCompl S₀ W hSW).symm
  have hx₀_S₀ : x₀ ∈ S₀ := Submodule.subset_span (Set.mem_singleton x₀)
  let x_S₀ : S₀ := ⟨x₀, hx₀_S₀⟩
  have hx_ne : x_S₀ ≠ 0 := fun h ↦ hx₀ (congrArg Subtype.val h)
  have hspan_top : Submodule.span ℝ ({x_S₀} : Set S₀) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  let b : Module.Basis (Unit) ℝ S₀ := Module.Basis.mk
    (linearIndependent_unique_iff.mpr hx_ne)
    (by rw [Set.range_const]; exact hspan_top.ge)
  let φ : ((ℝ → ℝ) ⧸ U) →ₗ[ℝ] ℝ :=
    (b.equivFun.toLinearMap.comp (LinearMap.fst ℝ S₀ W |>.comp eSW.toLinearMap)) |>
      fun L ↦ (LinearMap.proj ()).comp L
  let ψ : (ℝ → ℝ) →ₗ[ℝ] ℝ := φ.comp U.mkQ
  have hψ1 : ψ (fun _ ↦ 1) = 1 := by
    change (b.equivFun (eSW x₀).1) () = 1
    have he : eSW x₀ = (x_S₀, 0) := by
      apply (Submodule.prodEquivOfIsCompl S₀ W hSW).injective
      change (Submodule.prodEquivOfIsCompl S₀ W hSW) (eSW x₀) = _
      rw [LinearEquiv.apply_symm_apply]
      change x₀ = (S₀.subtype.coprod W.subtype) (x_S₀, 0)
      simp [x_S₀]
    rw [he]
    have hx_eq : x_S₀ = b () := by simp [b]
    rw [hx_eq, b.equivFun_self]
    simp
  have hψU : ∀ g : ℝ → ℝ, (Function.support g).Countable → ψ g = 0 := fun g hg ↦ by
    change φ (U.mkQ g) = 0
    have hq : U.mkQ g = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hg
    rw [hq, map_zero]
  refine ⟨ψ, hψ1, hψU, fun hmeas ↦ ?_⟩
  have hker_meas : MeasurableSet {f : MeasurableFunc ℝ ℝ | ψ f = 0} :=
    hmeas (measurableSet_singleton 0)
  have hker' : MeasurableSet[MeasurableSpace.comap
      (fun f : MeasurableFunc ℝ ℝ ↦ (f : ℝ → ℝ)) inferInstance]
      {f : MeasurableFunc ℝ ℝ | ψ f = 0} := by
    rwa [MeasurableFunc.comap_coe_eq]
  obtain ⟨C, hC, hCeq⟩ := MeasurableSpace.measurableSet_comap.mp hker'
  obtain ⟨S, hScount, hSdep⟩ := exists_countable_coord_support_of_measurableSet_pi hC
  let g₁ : MeasurableFunc ℝ ℝ := ⟨fun _ ↦ 1, measurable_const⟩
  let gS : MeasurableFunc ℝ ℝ :=
    ⟨S.indicator (fun _ ↦ (1 : ℝ)), measurable_const.indicator hScount.measurableSet⟩
  have hg₁_mem : (g₁ : ℝ → ℝ) ∈ C ↔ ψ g₁ = 0 := by
    have := Set.ext_iff.mp hCeq g₁
    simpa [g₁] using this
  have hgS_mem : (gS : ℝ → ℝ) ∈ C ↔ ψ gS = 0 := by
    have := Set.ext_iff.mp hCeq gS
    simpa [gS] using this
  have hagree : ∀ x ∈ S, (g₁ : ℝ → ℝ) x = (gS : ℝ → ℝ) x := fun x hx ↦ by
    simp [g₁, gS, hx]
  have hsupp : (Function.support (gS : ℝ → ℝ)).Countable :=
    hScount.mono (fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [gS, hnot]))
  have h0 : ψ g₁ = 0 := hg₁_mem.mp ((hSdep g₁ gS hagree).mpr (hgS_mem.mpr (hψU gS hsupp)))
  exact one_ne_zero (hψ1.symm.trans h0)

private lemma exists_fin_eval_ker_bot {X : Type*} {p : ℕ} (f : Fin p → X → ℝ)
    (hf : LinearIndependent ℝ f) :
    ∀ (d : ℕ) (S : Submodule ℝ (Fin p → ℝ)), Module.finrank ℝ S = d →
      ∃ xs : Fin d → X, ∀ a ∈ S, (∀ k : Fin d, ∑ j : Fin p, a j * f j (xs k) = 0) → a = 0 := by
  intro d
  induction d with
  | zero =>
    intro S hS
    refine ⟨Fin.elim0, fun a ha _ ↦ ?_⟩
    have hbot : S = ⊥ := Submodule.finrank_eq_zero.mp hS
    rwa [hbot, Submodule.mem_bot] at ha
  | succ k ih =>
    intro S hS
    have hSne : S ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hS; exact Nat.zero_ne_add_one k hS
    obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSne
    have hΦa₀ : (fun x : X ↦ ∑ j : Fin p, a₀ j * f j x) ≠ 0 := fun hzero ↦ by
      apply ha₀_ne
      have hlin := Fintype.linearIndependent_iff.mp hf a₀ (by
        ext x; simp [Finset.sum_apply, smul_eq_mul, congrFun hzero x])
      ext j; exact hlin j
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, ∑ j : Fin p, a₀ j * f j x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hΦa₀ (funext hall)
    let ev₀ : S →ₗ[ℝ] ℝ :=
      { toFun := fun a ↦ ∑ j : Fin p, a.1 j * f j x₀
        map_add' := fun a b ↦ by
          simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
            Finset.mul_sum] }
    have hev₀_top : LinearMap.range ev₀ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨(r * (ev₀ ⟨a₀, ha₀_mem⟩)⁻¹) • ⟨a₀, ha₀_mem⟩, ?_⟩
      have hx₀' : ev₀ ⟨a₀, ha₀_mem⟩ ≠ 0 := hx₀
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀', mul_one]
    have hker_dim : Module.finrank ℝ (LinearMap.ker ev₀) = k := by
      have hrk := LinearMap.finrank_range_add_finrank_ker ev₀
      rw [hev₀_top, finrank_top, Module.finrank_self, hS] at hrk
      omega
    let S' : Submodule ℝ (Fin p → ℝ) := (LinearMap.ker ev₀).map S.subtype
    have hS'_dim : Module.finrank ℝ S' = k := by
      rw [← hker_dim]
      exact (LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective S.subtype S.injective_subtype (LinearMap.ker ev₀))).symm
    obtain ⟨xs', hxs'⟩ := ih S' hS'_dim
    refine ⟨Fin.cons x₀ xs', fun a haS hvan ↦ ?_⟩
    have ha_ker : (⟨a, haS⟩ : S) ∈ LinearMap.ker ev₀ := by
      simpa [LinearMap.mem_ker, ev₀] using hvan 0
    have ha_S' : a ∈ S' := ⟨⟨a, haS⟩, ha_ker, rfl⟩
    exact hxs' a ha_S' fun i ↦ hvan i.succ

/-- Invertible finite evaluation matrix: for any linearly independent family `f : Fin p → X → ℝ`,
there exists a finite evaluation tuple `xs : Fin p → X` whose evaluation matrix
`(f j (xs k))_{k, j}` is invertible (`IsUnit`). -/
theorem exists_evalMatrix_isUnit_of_linearIndependent {X : Type*} {p : ℕ} (f : Fin p → X → ℝ)
    (hf : LinearIndependent ℝ f) :
    ∃ xs : Fin p → X, IsUnit (Matrix.of fun k j : Fin p ↦ f j (xs k)) := by
  have htop : Module.finrank ℝ (⊤ : Submodule ℝ (Fin p → ℝ)) = p := by
    simp [finrank_top]
  obtain ⟨xs, hxs⟩ := exists_fin_eval_ker_bot f hf p ⊤ htop
  refine ⟨xs, Matrix.mulVec_injective_iff_isUnit.mp ?_⟩
  intro a b hab
  have hdiff : (Matrix.of fun k j : Fin p ↦ f j (xs k)) *ᵥ (a - b) = 0 := by
    rw [Matrix.mulVec_sub, hab, sub_self]
  have hvan : ∀ k : Fin p, ∑ j : Fin p, (a - b) j * f j (xs k) = 0 := fun k ↦ by
    have hk := congrFun hdiff k
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
  exact sub_eq_zero.mp (hxs (a - b) trivial hvan)

/-- Measurable finite-evaluation left inverse `ρ : (X → ℝ) → EuclideanSpace ℝ (Fin p)`
associated with feature family `f : Fin p → X → ℝ` and evaluation points `xs : Fin p → X`. -/
noncomputable def parametricLeftInverse {X : Type*} {p : ℕ} (f : Fin p → X → ℝ)
    (xs : Fin p → X) (g : X → ℝ) : EuclideanSpace ℝ (Fin p) :=
  toLp 2 ((Matrix.of fun k j : Fin p ↦ f j (xs k))⁻¹ *ᵥ fun k ↦ g (xs k))

/-- Definitional expansion of `parametricLeftInverse`. -/
theorem parametricLeftInverse_def {X : Type*} {p : ℕ} (f : Fin p → X → ℝ) (xs : Fin p → X)
    (g : X → ℝ) :
    parametricLeftInverse f xs g =
      toLp 2 ((Matrix.of fun k j : Fin p ↦ f j (xs k))⁻¹ *ᵥ fun k ↦ g (xs k)) := rfl

/-- Measurability of `parametricLeftInverse f xs` on `(X → ℝ) → EuclideanSpace ℝ (Fin p)`. -/
@[fun_prop]
theorem measurable_parametricLeftInverse {X : Type*} {p : ℕ}
    (f : Fin p → X → ℝ) (xs : Fin p → X) :
    Measurable (parametricLeftInverse f xs) := by
  refine (MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurable.comp (measurable_pi_iff.mpr fun j ↦ ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun k _ ↦
    measurable_const.mul (measurable_pi_apply (xs k))

/-- When the evaluation matrix `(f j (xs k))` is invertible (`IsUnit`), `parametricLeftInverse f xs`
is a left inverse of `a ↦ (x ↦ ∑ j, a.ofLp j * f j x)`. -/
theorem parametricLeftInverse_leftInverse {X : Type*} {p : ℕ} {f : Fin p → X → ℝ}
    {xs : Fin p → X} (hM : IsUnit (Matrix.of fun k j : Fin p ↦ f j (xs k))) :
    Function.LeftInverse (parametricLeftInverse f xs)
      (fun (a : EuclideanSpace ℝ (Fin p)) (x : X) ↦ ∑ j : Fin p, a.ofLp j * f j x) := by
  intro a
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k j ↦ f j (xs k)
  have hvec : (fun k : Fin p ↦ ∑ j : Fin p, a.ofLp j * f j (xs k)) = M *ᵥ a.ofLp := by
    ext k; simp [M, Matrix.mulVec, dotProduct, mul_comm]
  rw [parametricLeftInverse_def, hvec, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (M.isUnit_iff_isUnit_det.mp hM), Matrix.one_mulVec, toLp_ofLp]

/-- Deterministic parametric Bayesian inverse: `Kernel.deterministic (parametricLeftInverse f xs) _`
is a Bayesian inverse for any prior `P` on `EuclideanSpace ℝ (Fin p)` and
`Kernel.deterministic i hi` whenever the evaluation matrix is invertible. -/
theorem parametric_star_isBayesianInverse {X : Type*} {p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin p))) [SFinite P] (f : Fin p → X → ℝ) (xs : Fin p → X)
    (hM : IsUnit (Matrix.of fun k j : Fin p ↦ f j (xs k))) :
    let i : EuclideanSpace ℝ (Fin p) → X → ℝ := fun a x ↦ ∑ j : Fin p, a.ofLp j * f j x
    have hi : Measurable i := measurable_pi_iff.mpr fun _ ↦
      Finset.measurable_sum _ fun j _ ↦
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.mul measurable_const
    IsBayesianInverse P (Kernel.deterministic i hi)
      (Kernel.deterministic (parametricLeftInverse f xs)
        (measurable_parametricLeftInverse f xs)) :=
  IsBayesianInverse.of_leftInverse P _ _ (parametricLeftInverse_leftInverse hM)

/-- Closed-form parametric posterior mean vector on `EuclideanSpace ℝ (Fin p)` given prior mean
`μ`, prior covariance `S`, feature vector `u = (f j x)_j`, noise variance `τ`, and observation
`y`. -/
noncomputable def paramPostMean {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (S : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ) (τ y : ℝ) : EuclideanSpace ℝ (Fin p) :=
  μ + toLp 2 (((u ⬝ᵥ S *ᵥ u + τ)⁻¹ * (y - μ.ofLp ⬝ᵥ u)) • (S *ᵥ u))

/-- Closed-form parametric posterior covariance matrix `S - (u ⬝ᵥ S *ᵥ u + τ)⁻¹ • (S u)(S u)ᵀ`.
-/
noncomputable def paramPostCov {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (u : Fin p → ℝ) (τ : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  S - (u ⬝ᵥ S *ᵥ u + τ)⁻¹ • Matrix.vecMulVec (S *ᵥ u) (S *ᵥ u)

/-- Parametric noisy Bayesian inversion: composing
`Kernel.deterministic (parametricLeftInverse f xs)` with `gpCondKernel` gives a Bayesian inverse
for the parametric noisy sampling kernel `additiveGaussEvalKernel x v ∘ₖ Kernel.deterministic i hi`
under `multivariateGaussian μ S`. -/
theorem parametric_noisy_isBayesianInverse {X : Type*} {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (f : Fin p → X → ℝ) (xs : Fin p → X)
    (hM : IsUnit (Matrix.of fun k j : Fin p ↦ f j (xs k)))
    (x : X) (v : ℝ≥0) (hpos : 0 < linearParamCov S f x x + (v : ℝ)) :
    let i : EuclideanSpace ℝ (Fin p) → X → ℝ := fun a z ↦ ∑ j : Fin p, a.ofLp j * f j z
    have hi : Measurable i := measurable_pi_iff.mpr fun _ ↦
      Finset.measurable_sum _ fun j _ ↦
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.mul measurable_const
    IsBayesianInverse (multivariateGaussian μ S)
      (additiveGaussEvalKernel x v ∘ₖ Kernel.deterministic i hi)
      (Kernel.deterministic (parametricLeftInverse f xs)
          (measurable_parametricLeftInverse f xs) ∘ₖ
        gpCondKernel (linearParamMean μ f) (linearParamCov S f)
          (isCovarianceKernel_linearParamCov hS f) x v v.coe_nonneg hpos) := by
  intro i hi
  have h1 := parametric_star_isBayesianInverse (multivariateGaussian μ S) f xs hM
  have h2 := noisy_gp_isBayesianInverse (linearParamMean μ f)
    (isCovarianceKernel_linearParamCov hS f) x v hpos
  have hmap : Kernel.deterministic i hi ∘ₘ multivariateGaussian μ S =
      gaussianProcessLaw (linearParamMean μ f) (linearParamCov S f)
        (isCovarianceKernel_linearParamCov hS f) := by
    rw [Measure.deterministic_comp_eq_map]
    exact map_linearParam_multivariateGaussian μ hS f
  rw [← hmap] at h2
  exact h1.comp h2

/-- Closed-form parametric Gaussian posterior: for every observation `y : ℝ` at `x`, pushing the
posterior GP `gpCondKernel (linearParamMean μ f) (linearParamCov S f) _ x v` back through
`parametricLeftInverse f xs` yields the exact multivariate Gaussian
`multivariateGaussian (paramPostMean μ S (fun j ↦ f j x) v y) (paramPostCov S (fun j ↦ f j x) v)`.
-/
theorem parametric_noisy_posterior_law {X : Type*} {p : ℕ}
    (μ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (f : Fin p → X → ℝ) (xs : Fin p → X)
    (hM : IsUnit (Matrix.of fun k j : Fin p ↦ f j (xs k)))
    (x : X) (v : ℝ≥0) (hpos : 0 < linearParamCov S f x x + (v : ℝ)) (y : ℝ) :
    (Kernel.deterministic (parametricLeftInverse f xs)
        (measurable_parametricLeftInverse f xs) ∘ₖ
      gpCondKernel (linearParamMean μ f) (linearParamCov S f)
        (isCovarianceKernel_linearParamCov hS f) x v v.coe_nonneg hpos) y =
      multivariateGaussian (paramPostMean μ S (fun j ↦ f j x) v y)
        (paramPostCov S (fun j ↦ f j x) v) := by
  classical
  let M : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k j ↦ f j (xs k)
  let u : Fin p → ℝ := fun j ↦ f j x
  let m' := gpCondMean (linearParamMean μ f) (linearParamCov S f) x v y
  let K' := gpCondCov (linearParamCov S f) x v
  let hK' := isCovarianceKernel_gpCondCov (isCovarianceKernel_linearParamCov hS f) v.coe_nonneg hpos
  rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply _ (measurable_parametricLeftInverse f xs),
    gpCondKernel_apply]
  let I : Finset X := Finset.univ.image xs
  let A : Matrix (Fin p) I ℝ := Matrix.of fun k (i : I) ↦ if i.1 = xs k then 1 else 0
  have hcov_A : A * (Matrix.of fun i j : I ↦ K' i.1 j.1) * Aᵀ =
      Matrix.of fun k l : Fin p ↦ K' (xs k) (xs l) := by
    ext k l
    have hmk : xs k ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hml : xs l ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ l)
    simp only [A, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨xs l, hml⟩
      (fun i _ hi ↦ by
        have hne : i.1 ≠ xs l := fun h ↦ hi (Subtype.ext h)
        simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single ⟨xs k, hmk⟩
      (fun i _ hi ↦ by
        have hne : i.1 ≠ xs k := fun h ↦ hi (Subtype.ext h)
        simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  have hproj_law : (gaussianProcessLaw m' K' hK').map
      (fun g : X → ℝ ↦ toLp 2 (fun k : Fin p ↦ g (xs k))) =
      multivariateGaussian (toLp 2 (fun k : Fin p ↦ m' (xs k)))
        (Matrix.of fun k l : Fin p ↦ K' (xs k) (xs l)) := by
    have hstep : (fun g : X → ℝ ↦ toLp 2 (fun k : Fin p ↦ g (xs k))) =
        (fun w : EuclideanSpace ℝ I ↦ Matrix.toEuclideanLin A w + 0) ∘
          ⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘ Finset.restrict (π := fun _ : X ↦ ℝ) I := by
      ext g k
      have hmem : xs k ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ k)
      simp only [Function.comp_apply, MeasurableEquiv.coe_toLp, add_zero, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, A, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        WithLp.ofLp_toLp]
      rw [Finset.sum_eq_single ⟨xs k, hmem⟩
        (fun i _ hi ↦ by
          have hne : i.1 ≠ xs k := fun h ↦ hi (Subtype.ext h)
          simp [hne])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
    have hm1 : Measurable (⇑(MeasurableEquiv.toLp 2 (I → ℝ)) ∘
        Finset.restrict (π := fun _ : X ↦ ℝ) I) :=
      (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.comp
        (Finset.measurable_restrict I)
    rw [hstep, ← Measure.map_map (by fun_prop) hm1,
      ← Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
        (Finset.measurable_restrict I),
      map_restrict_gaussianProcessLaw, gaussianProjectiveFamily_def,
      Measure.map_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
        (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable]
    have hid : ((MeasurableEquiv.toLp 2 (I → ℝ)) ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) = id := by
      ext v; simp
    rw [hid, Measure.map_id, TauCeti.Probability.map_affine_multivariateGaussian _ (hK' I) A 0,
      hcov_A]
    congr 1
    ext k
    have hmem : xs k ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    simp only [add_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, WithLp.ofLp_toLp, Finset.restrict_def]
    rw [Finset.sum_eq_single ⟨xs k, hmem⟩
      (fun i _ hi ↦ by
        have hne : i.1 ≠ xs k := fun h ↦ hi (Subtype.ext h)
        simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  have hleft_eq : parametricLeftInverse f xs =
      (fun z : EuclideanSpace ℝ (Fin p) ↦ Matrix.toEuclideanLin M⁻¹ z + 0) ∘
        (fun g : X → ℝ ↦ toLp 2 (fun k : Fin p ↦ g (xs k))) := by
    ext g j; dsimp only [M]; simp [parametricLeftInverse_def, Matrix.toLpLin_apply]
  have hm_eval : Measurable (fun g : X → ℝ ↦ toLp 2 (fun k : Fin p ↦ g (xs k))) :=
    (MeasurableEquiv.toLp 2 (Fin p → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (xs k))
  have hK'mat_psd : (Matrix.of fun k l : Fin p ↦ K' (xs k) (xs l)).PosSemidef := by
    rw [← hcov_A]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hK' I).mul_mul_conjTranspose_same A
  rw [hleft_eq, ← Measure.map_map (by fun_prop) hm_eval, hproj_law,
    TauCeti.Probability.map_affine_multivariateGaussian _ hK'mat_psd M⁻¹ 0, add_zero]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM)
  have hM_unit_T : IsUnit Mᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]; exact M.isUnit_iff_isUnit_det.mp hM
  have hMTinv : Mᵀ * (M⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hMinvM, Matrix.transpose_one]
  have hS_symm : Sᵀ = S := hS.isHermitian.isSymm.eq
  have hmean_eq : Matrix.toEuclideanLin M⁻¹ (toLp 2 (fun k : Fin p ↦ m' (xs k))) =
      paramPostMean μ S u v y := by
    have hm'_vec : (fun k : Fin p ↦ m' (xs k)) =
        M *ᵥ μ.ofLp + ((u ⬝ᵥ S *ᵥ u + v)⁻¹ * (y - μ.ofLp ⬝ᵥ u)) • (M *ᵥ (S *ᵥ u)) := by
      ext k
      have h1 : linearParamMean μ f (xs k) = (M *ᵥ μ.ofLp) k := by
        simp [M, linearParamMean, Matrix.mulVec, dotProduct, mul_comm]
      have h2 : linearParamCov S f (xs k) x = (M *ᵥ (S *ᵥ u)) k := by
        simp [M, u, linearParamCov, Matrix.mulVec, dotProduct]
      have h3 : linearParamCov S f x x = u ⬝ᵥ S *ᵥ u := rfl
      have h4 : linearParamMean μ f x = μ.ofLp ⬝ᵥ u := by
        simp [u, linearParamMean, dotProduct]
      simp only [m', gpCondMean_def, h1, h2, h3, h4, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        div_eq_mul_inv]
      ring
    ext j
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, hm'_vec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hMinvM, Matrix.one_mul,
      Matrix.one_mulVec, paramPostMean, WithLp.ofLp_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcov_eq : M⁻¹ * (Matrix.of fun k l : Fin p ↦ K' (xs k) (xs l)) * (M⁻¹)ᵀ =
      paramPostCov S u v := by
    have hK'_mat : (Matrix.of fun k l : Fin p ↦ K' (xs k) (xs l)) =
        M * S * Mᵀ - (u ⬝ᵥ S *ᵥ u + v)⁻¹ • Matrix.vecMulVec (M *ᵥ (S *ᵥ u)) (M *ᵥ (S *ᵥ u)) := by
      ext k l
      have h1 : linearParamCov S f (xs k) (xs l) = (M * S * Mᵀ) k l := by
        simp only [M, linearParamCov_def, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
          dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      have h2 : linearParamCov S f (xs k) x = (M *ᵥ (S *ᵥ u)) k := by
        simp [M, u, linearParamCov, Matrix.mulVec, dotProduct]
      have h3 : linearParamCov S f x (xs l) = (M *ᵥ (S *ᵥ u)) l := by
        rw [linearParamCov_def, dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm,
          dotProduct_comm]
        simp [M, u, Matrix.mulVec, dotProduct]
      simp only [K', gpCondCov_def, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, h1, h2, h3, div_eq_mul_inv]
      change (M * S * Mᵀ) k l - (M *ᵥ (S *ᵥ u)) k * (M *ᵥ (S *ᵥ u)) l * (u ⬝ᵥ S *ᵥ u + v)⁻¹ =
        (M * S * Mᵀ) k l - (u ⬝ᵥ S *ᵥ u + v)⁻¹ * ((M *ᵥ (S *ᵥ u)) k * (M *ᵥ (S *ᵥ u)) l)
      ring
    rw [hK'_mat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hleft : M⁻¹ * (M * S * Mᵀ) * (M⁻¹)ᵀ = S := by
      calc M⁻¹ * (M * S * Mᵀ) * (M⁻¹)ᵀ
          = (M⁻¹ * M) * S * (Mᵀ * (M⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 * S * 1 := by rw [hMinvM, hMTinv]
        _ = S := by simp
    have hright : M⁻¹ * Matrix.vecMulVec (M *ᵥ (S *ᵥ u)) (M *ᵥ (S *ᵥ u)) * (M⁻¹)ᵀ =
        Matrix.vecMulVec (S *ᵥ u) (S *ᵥ u) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
      have ha : ∑ c : Fin p, M⁻¹ a c * (M *ᵥ (S *ᵥ u)) c = (S *ᵥ u) a := by
        have h := congrFun (by rw [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec] :
          M⁻¹ *ᵥ (M *ᵥ (S *ᵥ u)) = S *ᵥ u) a
        simpa [Matrix.mulVec, dotProduct] using h
      have hb : ∑ c : Fin p, (M *ᵥ (S *ᵥ u)) c * M⁻¹ b c = (S *ᵥ u) b := by
        have h := congrFun (by rw [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec] :
          M⁻¹ *ᵥ (M *ᵥ (S *ᵥ u)) = S *ᵥ u) b
        simpa [Matrix.mulVec, dotProduct, mul_comm] using h
      calc ∑ x_1 : Fin p,
            (∑ x_2 : Fin p, M⁻¹ a x_2 * ((M *ᵥ (S *ᵥ u)) x_2 * (M *ᵥ (S *ᵥ u)) x_1)) *
              M⁻¹ b x_1
          = ∑ x_1 : Fin p,
              ((∑ x_2 : Fin p, M⁻¹ a x_2 * (M *ᵥ (S *ᵥ u)) x_2) * (M *ᵥ (S *ᵥ u)) x_1) *
                M⁻¹ b x_1 := by
            refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
            refine congrArg (· * M⁻¹ b x_1) ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun x_2 _ ↦ by ring
        _ = (S *ᵥ u) a * ∑ x_1 : Fin p, (M *ᵥ (S *ᵥ u)) x_1 * M⁻¹ b x_1 := by
            rw [ha, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
        _ = (S *ᵥ u) a * (S *ᵥ u) b := by rw [hb]
    rw [hleft, hright]; rfl
  rw [hmean_eq, hcov_eq]

/-- Linear parametric embedding `a ↦ (x ↦ ∑ j, a.ofLp j * f j x)` into `MeasurableFunc X ℝ`
when each basis feature `f j : X → ℝ` is measurable. -/
def linearParamMap {X : Type*} [MeasurableSpace X] {p : ℕ} (f : Fin p → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (a : EuclideanSpace ℝ (Fin p)) : MeasurableFunc X ℝ :=
  ⟨fun x ↦ ∑ j : Fin p, a.ofLp j * f j x,
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hf j)⟩

/-- Pointwise evaluation of `linearParamMap f hf a`. -/
@[simp, grind =]
theorem linearParamMap_apply {X : Type*} [MeasurableSpace X] {p : ℕ} (f : Fin p → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (a : EuclideanSpace ℝ (Fin p)) (x : X) :
    linearParamMap f hf a x = ∑ j : Fin p, a.ofLp j * f j x := rfl

/-- Measurability of `linearParamMap f hf : EuclideanSpace ℝ (Fin p) → MeasurableFunc X ℝ`. -/
@[fun_prop]
theorem measurable_linearParamMap {X : Type*} [MeasurableSpace X] {p : ℕ} (f : Fin p → X → ℝ)
    (hf : ∀ j, Measurable (f j)) : Measurable (linearParamMap f hf) :=
  MeasurableFunc.measurable_toMeasurableFunc_iff.mpr fun x ↦ by
    have hsum : (fun z : EuclideanSpace ℝ (Fin p) ↦ linearParamMap f hf z x) =
        fun z ↦ ∑ j : Fin p, z.ofLp j * f j x := rfl
    rw [hsum]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ by fun_prop

/-- Parametric Gaussian pushforward on `MeasurableFunc X ℝ` (Lemma 16): pushing
`multivariateGaussian μ S` along `linearParamMap f hf` yields
`(gaussianProcessLaw (linearParamMean μ f) (linearParamCov S f) _).toMeasurableFunc`. -/
theorem map_linearParam_multivariateGaussian_func {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (f : Fin p → X → ℝ)
    (hf : ∀ j, Measurable (f j)) :
    (multivariateGaussian μ S).map (linearParamMap f hf) =
      (gaussianProcessLaw (linearParamMean μ f) (linearParamCov S f)
        (isCovarianceKernel_linearParamCov hS f)).toMeasurableFunc := by
  refine Measure.toMeasurableFunc_unique ?_
  rw [Measure.map_map MeasurableFunc.measurable_coe (measurable_linearParamMap f hf)]
  exact map_linearParam_multivariateGaussian μ hS f

/-- Measurable finite-evaluation left inverse `MeasurableFunc X ℝ → EuclideanSpace ℝ (Fin p)`
associated with feature family `f : Fin p → X → ℝ` and evaluation points `xs : Fin p → X`. -/
noncomputable def parametricLeftInverseFunc {X : Type*} [MeasurableSpace X] {p : ℕ}
    (f : Fin p → X → ℝ) (xs : Fin p → X) (g : MeasurableFunc X ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  parametricLeftInverse f xs (g : X → ℝ)

/-- Definitional expansion of `parametricLeftInverseFunc`. -/
theorem parametricLeftInverseFunc_def {X : Type*} [MeasurableSpace X] {p : ℕ} (f : Fin p → X → ℝ)
    (xs : Fin p → X) (g : MeasurableFunc X ℝ) :
    parametricLeftInverseFunc f xs g = parametricLeftInverse f xs (g : X → ℝ) := rfl

/-- Measurability of `parametricLeftInverseFunc f xs` on `MeasurableFunc X ℝ`. -/
@[fun_prop]
theorem measurable_parametricLeftInverseFunc {X : Type*} [MeasurableSpace X] {p : ℕ}
    (f : Fin p → X → ℝ) (xs : Fin p → X) : Measurable (parametricLeftInverseFunc f xs) :=
  (measurable_parametricLeftInverse f xs).comp MeasurableFunc.measurable_coe

/-- When the evaluation matrix `(f j (xs k))` is invertible (`IsUnit`),
`parametricLeftInverseFunc f xs` is a left inverse of `linearParamMap f hf`. -/
theorem parametricLeftInverseFunc_leftInverse {X : Type*} [MeasurableSpace X] {p : ℕ}
    {f : Fin p → X → ℝ} (hf : ∀ j, Measurable (f j)) {xs : Fin p → X}
    (hM : IsUnit (Matrix.of fun k j : Fin p ↦ f j (xs k))) :
    Function.LeftInverse (parametricLeftInverseFunc f xs) (linearParamMap f hf) :=
  fun a ↦ parametricLeftInverse_leftInverse hM a

/-- Deterministic parametric Bayesian inverse on `MeasurableFunc X ℝ`:
`Kernel.deterministic (parametricLeftInverseFunc f xs) _` is a Bayesian inverse for any prior
`P` and `Kernel.deterministic (linearParamMap f hf) _` whenever `(f j (xs k))` is invertible. -/
theorem parametric_star_isBayesianInverse_func {X : Type*} [MeasurableSpace X] {p : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin p))) [SFinite P] (f : Fin p → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (xs : Fin p → X)
    (hM : IsUnit (Matrix.of fun k j : Fin p ↦ f j (xs k))) :
    IsBayesianInverse P
      (Kernel.deterministic (linearParamMap f hf) (measurable_linearParamMap f hf))
      (Kernel.deterministic (parametricLeftInverseFunc f xs)
        (measurable_parametricLeftInverseFunc f xs)) :=
  IsBayesianInverse.of_leftInverse P _ _ (parametricLeftInverseFunc_leftInverse hf hM)

/-- Parametric noisy Bayesian inversion on `MeasurableFunc X ℝ`: composing
`Kernel.deterministic (parametricLeftInverseFunc f xs)` with `gpCondKernelFunc` gives a Bayesian
inverse for noisy coordinate evaluation composed with `Kernel.deterministic (linearParamMap f hf)`
under `multivariateGaussian μ S`. -/
theorem parametric_noisy_isBayesianInverse_func {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (f : Fin p → X → ℝ)
    (hf : ∀ j, Measurable (f j)) (xs : Fin p → X)
    (hM : IsUnit (Matrix.of fun k j : Fin p ↦ f j (xs k)))
    (x : X) (v : ℝ≥0) (hpos : 0 < linearParamCov S f x x + (v : ℝ)) :
    IsBayesianInverse (multivariateGaussian μ S)
      (((additiveGaussRealKernel v).comap (MeasurableFunc.evalAt x)
          (MeasurableFunc.measurable_evalAt x)) ∘ₖ
        Kernel.deterministic (linearParamMap f hf) (measurable_linearParamMap f hf))
      (Kernel.deterministic (parametricLeftInverseFunc f xs)
          (measurable_parametricLeftInverseFunc f xs) ∘ₖ
        gpCondKernelFunc (linearParamMean μ f) (linearParamCov S f)
          (isCovarianceKernel_linearParamCov hS f) x v v.coe_nonneg hpos) := by
  have h1 := parametric_star_isBayesianInverse_func (multivariateGaussian μ S) f hf xs hM
  have h2 := noisy_gp_isBayesianInverse_func (linearParamMean μ f)
    (isCovarianceKernel_linearParamCov hS f) x v hpos
  have hmap : Kernel.deterministic (linearParamMap f hf) (measurable_linearParamMap f hf) ∘ₘ
        multivariateGaussian μ S =
      (gaussianProcessLaw (linearParamMean μ f) (linearParamCov S f)
        (isCovarianceKernel_linearParamCov hS f)).toMeasurableFunc := by
    rw [Measure.deterministic_comp_eq_map]
    exact map_linearParam_multivariateGaussian_func μ hS f hf
  rw [← hmap] at h2
  exact h1.comp h2

/-- Closed-form parametric Gaussian posterior via `MeasurableFunc X ℝ`: pushing
`gpCondKernelFunc (linearParamMean μ f) (linearParamCov S f) _ x v` back through
`parametricLeftInverseFunc f xs` yields
`multivariateGaussian (paramPostMean μ S (fun j ↦ f j x) v y) (paramPostCov S (fun j ↦ f j x) v)`.
-/
theorem parametric_noisy_posterior_law_func {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef) (f : Fin p → X → ℝ) (xs : Fin p → X)
    (hM : IsUnit (Matrix.of fun k j : Fin p ↦ f j (xs k)))
    (x : X) (v : ℝ≥0) (hpos : 0 < linearParamCov S f x x + (v : ℝ)) (y : ℝ) :
    (Kernel.deterministic (parametricLeftInverseFunc f xs)
        (measurable_parametricLeftInverseFunc f xs) ∘ₖ
      gpCondKernelFunc (linearParamMean μ f) (linearParamCov S f)
        (isCovarianceKernel_linearParamCov hS f) x v v.coe_nonneg hpos) y =
      multivariateGaussian (paramPostMean μ S (fun j ↦ f j x) v y)
        (paramPostCov S (fun j ↦ f j x) v) := by
  have hcomp : parametricLeftInverseFunc f xs =
      parametricLeftInverse f xs ∘ (fun g : MeasurableFunc X ℝ ↦ (g : X → ℝ)) := rfl
  rw [Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (measurable_parametricLeftInverseFunc f xs), gpCondKernelFunc_apply, hcomp,
    ← Measure.map_map (measurable_parametricLeftInverse f xs) MeasurableFunc.measurable_coe,
    Measure.map_coe_toMeasurableFunc]
  simpa [Kernel.deterministic_comp_eq_map,
    Kernel.map_apply _ (measurable_parametricLeftInverse f xs), gpCondKernel_apply] using
    parametric_noisy_posterior_law μ hS f xs hM x v hpos y

/-- Discrepancy witness for `bmlvct.tex` Section 8.3 lines 3025–3032: for the invertible 1D
linear parametric model `f 0 x = 2 * x`, `μ = 1`, `S = !![1]`, `xs = ![1]`, `x = 1`, `v = 1`,
`y = 2`, the true Bayesian posterior mean and variance are `1` and `1 / 5`, whereas evaluating the
un-inverted GP mean (line 3025) or the line 3032 formula gives `2` and `kappaOneCov` gives `0`. -/
theorem erratum_parametric_posterior_line3032_discrepancy :
    let f : Fin 1 → ℝ → ℝ := fun _ x ↦ 2 * x
    let μ : EuclideanSpace ℝ (Fin 1) := toLp 2 ![1]
    let S : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let xs : Fin 1 → ℝ := ![1]
    let x : ℝ := 1; let v : ℝ≥0 := 1; let y : ℝ := 2
    let κ : ℝ → ℝ → ℝ := fun w z ↦
      linearParamCov S f w z + if w = z then (v : ℝ) ^ 2 else 0
    IsUnit (Matrix.of fun k j : Fin 1 ↦ f j (xs k)) ∧
      (paramPostMean μ S (fun j ↦ f j x) v y).ofLp 0 = 1 ∧
      paramPostCov S (fun j ↦ f j x) v 0 0 = 1 / 5 ∧
      gpCondMean (linearParamMean μ f) (linearParamCov S f) x v y (xs 0) = 2 ∧
      μ.ofLp 0 + (κ (xs 0) x / κ x x) * (y - μ.ofLp 0 * x) = 2 ∧
      kappaOneCov (linearParamCov S f) x v (xs 0) (xs 0) = 0 := by
  intro f μ S xs x v y κ
  have hM : IsUnit (Matrix.of fun k j : Fin 1 ↦ f j (xs k)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    simp [f, xs]
  refine ⟨hM, ?_, ?_, ?_, ?_, ?_⟩
  · simp [paramPostMean, f, μ, S, x, v, y, dotProduct, Matrix.mulVec]
  · simp [paramPostCov, f, S, x, v, dotProduct, Matrix.mulVec, Matrix.vecMulVec]; norm_num
  · simp [gpCondMean_def, linearParamMean, linearParamCov, f, μ, S, xs, x, v, y,
      dotProduct, Matrix.mulVec]
  · simp [κ, linearParamCov, f, μ, S, xs, x, v, y, dotProduct, Matrix.mulVec]; norm_num
  · simp [kappaOneCov, gpCondCov_def, linearParamCov, f, S, xs, x, v, dotProduct, Matrix.mulVec]

end ParametricInference

end Papers.arxiv_1312_1445
