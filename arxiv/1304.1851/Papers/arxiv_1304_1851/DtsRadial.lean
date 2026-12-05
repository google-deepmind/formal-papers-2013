module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhong, Wenyi Zhang, Martin Haenggi,
   "Managing Interference Correlation Through Random Medium Access", arXiv:1304.1851 (v1),
   https://arxiv.org/abs/1304.1851, DOI: https://doi.org/10.1109/TWC.2013.122313.131613.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1304_1851.Defs
public import PaperLib.Probability.StochasticGeometry.GeneratingFunctional
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Distributions.Geometric.Measurability
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Delay Till Success (DTS), Two-Stage Palm Local Delay Laws, and Radial Power-Law Integrals

Constructs the shifted geometric Delay Till Success (`1 + geometricMeasure q`) and its `N`-slot
sum (`dtsSumMeasure`), defines the two-stage Palm packet local delay probability laws
`fhmaLocalDelayMeasure`, `alohaLocalDelayMeasure`, and `boundedFhmaLocalDelayMeasure`, relates
their first and second moments to conditional success probability moments on
`palmPoissonConfigMeasure`, and computes the Euclidean radial power-law integrals yielding
`C(δ) = Γ(1 + δ) Γ(1 - δ)` and the second-moment exponents.

## Main declarations

- Conditional geometric DTS law (`Δ_Φ ∈ ℕ`, `1 + geometricMeasure q`) and `N`-tuple sum:
  `dtsMeasure`, `dtsMeasure_real_eq` (Eq. 7), `integral_dtsMeasure`, `variance_dtsMeasure`,
  `integral_sq_dtsMeasure`, `dtsTupleMeasure`, `dtsSumMeasure`, `integral_dtsSumMeasure`,
  `variance_dtsSumMeasure`, `integral_sq_dtsSumMeasure`, `integral_prod_dtsTupleMeasure_ne`.
- Two-stage Palm packet local delay measures (mixture over `palmPoissonConfigMeasure` and
  `dtsSumMeasure` / `dtsMeasure`):
  `dtsKernel`, `dtsSumKernel`, `fhmaLocalDelayMeasure`, `alohaLocalDelayMeasure`,
  `boundedFhmaLocalDelayMeasure`, `integral_fhmaLocalDelayMeasure_eq`,
  `integral_sq_fhmaLocalDelayMeasure_eq`, `integral_alohaLocalDelayMeasure_eq`,
  `integral_sq_alohaLocalDelayMeasure_eq`, `integral_boundedFhmaLocalDelayMeasure_eq`,
  `integral_sq_boundedFhmaLocalDelayMeasure_eq`.
- Euclidean radial power-law integrals on `ℝ^d`:
  `integral_inv_norm_rpow_add`, `integral_inv_sq_norm_rpow_add`,
  `lintegral_inv_norm_rpow_eq_top`.

## Source correspondence

- `paper.tex`, Section III-A-1 (Eqs. 5, 7, `\label{equ:pdfdelta}`,
  L297–333): `dtsMeasure`, `dtsMeasure_real_eq`, `integral_dtsMeasure`,
  `fhmaLocalDelayMeasure`, `integral_fhmaLocalDelayMeasure_eq`,
  `integral_inv_norm_rpow_add`, `lintegral_inv_norm_rpow_eq_top`.
- Section III-A-2 (Eqs. 11–13, L412–463): `dtsSumMeasure`, `variance_dtsMeasure`,
  `variance_dtsSumMeasure`, `integral_sq_fhmaLocalDelayMeasure_eq`,
  `integral_inv_sq_norm_rpow_add`.
- Section III-B (Eqs. 14–19, L501–547): `alohaLocalDelayMeasure`,
  `integral_alohaLocalDelayMeasure_eq`, `integral_sq_alohaLocalDelayMeasure_eq`.
- Section III-E (Eqs. 29–30, L654–683): `boundedFhmaLocalDelayMeasure`,
  `integral_boundedFhmaLocalDelayMeasure_eq`, `integral_sq_boundedFhmaLocalDelayMeasure_eq`.
-/


noncomputable section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1304_1851

/-! ### 1. Conditional geometric DTS law and `N`-slot packet sum -/

/-- Conditional Delay Till Success (DTS) distribution `Δ_Φ` on `ℕ`:
`1 + K` where `K ~ geometricMeasure q` has failure parameter `1 - q` (Eq. 7). -/
@[expose] public def dtsMeasure (q : unitInterval) : Measure ℕ :=
  (geometricMeasure q).map (fun n : ℕ ↦ n + 1)

/-- Definitional expansion of `dtsMeasure`. -/
public theorem dtsMeasure_def (q : unitInterval) :
    dtsMeasure q = (geometricMeasure q).map (fun n : ℕ ↦ n + 1) :=
  rfl

/-- `dtsMeasure q` is a probability measure for every `q : unitInterval`. -/
public instance instIsProbabilityMeasureDtsMeasure (q : unitInterval) :
    IsProbabilityMeasure (dtsMeasure q) := by
  rw [dtsMeasure_def]
  infer_instance

/-- Measurability of `q ↦ dtsMeasure q`. -/
public theorem measurable_dtsMeasure : Measurable dtsMeasure := by
  change Measurable fun q : unitInterval ↦ (geometricMeasure q).map (fun n : ℕ ↦ n + 1)
  exact (Measure.measurable_map _ (Measurable.of_discrete : Measurable fun n : ℕ ↦ n + 1)).comp
    TauCeti.Probability.measurable_geometricMeasure

/-- Exact PMF `ℙ(Δ_Φ = k) = (1 - q)^{k - 1} q` for `q ≠ 0` and `1 ≤ k` (Eq. 7). -/
public theorem dtsMeasure_real_eq {q : unitInterval} (hq : q ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    (dtsMeasure q).real {k} = (1 - (q : ℝ)) ^ (k - 1) * (q : ℝ) := by
  have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' ({k} : Set ℕ) = {k - 1} := by
    ext n
    simp only [mem_preimage, mem_singleton_iff]
    omega
  rw [dtsMeasure_def, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton k), hpre,
    geometricMeasure_singleton hq, ENNReal.toReal_ofReal (geometricMeasure_nonneg q (k - 1))]

/-- Almost sure positivity `1 ≤ k` under `dtsMeasure q`: `{0}` carries zero mass. -/
public theorem dtsMeasure_zero (q : unitInterval) : dtsMeasure q {0} = 0 := by
  rw [dtsMeasure_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have : (fun n : ℕ ↦ n + 1) ⁻¹' ({0} : Set ℕ) = ∅ := by
    ext n; simp
  rw [this, measure_empty]

private lemma integrable_cast_of_map_add_one {μ : Measure ℕ} [IsFiniteMeasure μ]
    (h : Integrable (Nat.cast : ℕ → ℝ) μ) :
    Integrable (Nat.cast : ℕ → ℝ) (μ.map (fun n : ℕ ↦ n + 1)) := by
  refine (integrable_map_measure
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
    (Measurable.of_discrete (f := fun n : ℕ ↦ n + 1)).aemeasurable).mpr ?_
  have heq : ((Nat.cast : ℕ → ℝ) ∘ fun n : ℕ ↦ n + 1) = fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n; simp [Function.comp_apply]
  rw [heq]
  exact h.add (integrable_const 1)

/-- Integrability of `(Nat.cast : ℕ → ℝ)` under `dtsMeasure q` for every `q : unitInterval`. -/
public theorem integrable_cast_dtsMeasure (q : unitInterval) :
    Integrable (Nat.cast : ℕ → ℝ) (dtsMeasure q) :=
  integrable_cast_of_map_add_one TauCeti.Probability.integrable_cast_geometricMeasure

/-- Integrability of `n ↦ (n : ℝ) ^ 2` under `dtsMeasure q` when `q ≠ 0`. -/
public theorem integrable_sq_cast_dtsMeasure {q : unitInterval} (hq : q ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (dtsMeasure q) := by
  have hlt : 1 - (q : ℝ) < 1 := by
    have hp0 : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 (Subtype.coe_ne_coe.mpr hq).symm
    linarith
  have ht : (0 : ℝ) ∈
      interior (integrableExpSet id ((geometricMeasure q).map (Nat.cast : ℕ → ℝ))) := by
    rw [TauCeti.Probability.integrableExpSet_id_map_cast_geometricMeasure hq]
    have hopen : IsOpen {t : ℝ | (1 - (q : ℝ)) * Real.exp t < 1} :=
      isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
    rw [hopen.interior_eq]
    simpa using hlt
  have hpow : Integrable (fun x : ℝ ↦ x ^ 2) ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) := by
    simpa using integrable_pow_of_mem_interior_integrableExpSet ht 2
  have hgeo_sq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (geometricMeasure q) :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).mp hpow
  refine (integrable_map_measure
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
    (Measurable.of_discrete (f := fun n : ℕ ↦ n + 1)).aemeasurable).mpr ?_
  have heq : ((fun n : ℕ ↦ (n : ℝ) ^ 2) ∘ fun n : ℕ ↦ n + 1) =
      fun n : ℕ ↦ (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by
    ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  rw [heq]
  exact (hgeo_sq.add (TauCeti.Probability.integrable_cast_geometricMeasure.const_mul 2)).add
    (integrable_const 1)

/-- Conditional expectation `𝔼[Δ_Φ] = 1 / q` for `q ≠ 0`. -/
public theorem integral_dtsMeasure {q : unitInterval} (hq : q ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ∂dtsMeasure q = 1 / (q : ℝ) := by
  have hp0 : (q : ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hq
  rw [dtsMeasure_def,
    integral_map (Measurable.of_discrete (f := fun n : ℕ ↦ n + 1)).aemeasurable
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable]
  have heq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) = fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n; push_cast; rfl
  change ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ∂geometricMeasure q = _
  rw [heq, integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1)]
  have hgeo_int : ∫ n : ℕ, (n : ℝ) ∂geometricMeasure q = (1 - (q : ℝ)) / (q : ℝ) := by
    have h := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := q)
    change ∫ x : ℝ, (id x : ℝ) ∂((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) =
      (1 - (q : ℝ)) / (q : ℝ) at h
    rw [integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
      measurable_id.aestronglyMeasurable] at h
    simpa using h
  rw [hgeo_int, integral_const, probReal_univ, one_smul]
  field_simp [hp0]
  ring

/-- Conditional variance `Var[Δ_Φ] = (1 - q) / q^2` for `q : unitInterval`. -/
public theorem variance_dtsMeasure (q : unitInterval) :
    variance (Nat.cast : ℕ → ℝ) (dtsMeasure q) = (1 - (q : ℝ)) / (q : ℝ) ^ 2 := by
  have hgeo_var : variance (Nat.cast : ℕ → ℝ) (geometricMeasure q) =
      (1 - (q : ℝ)) / (q : ℝ) ^ 2 := by
    rw [← TauCeti.Probability.variance_id_map_cast_geometricMeasure (p := q), variance_map]
    · rfl
    · exact measurable_id.aemeasurable
    · exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
  rw [dtsMeasure_def, variance_map]
  · have hcast : ((Nat.cast : ℕ → ℝ) ∘ fun n : ℕ ↦ n + 1) = fun n : ℕ ↦ (n : ℝ) + 1 := by
      ext n; simp [Function.comp_apply]
    rw [hcast, variance_add_const, hgeo_var]
    exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
  · exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
  · exact (Measurable.of_discrete (f := fun n : ℕ ↦ n + 1)).aemeasurable

/-- Conditional second moment `𝔼[Δ_Φ^2] = (2 - q) / q^2` for `q ≠ 0`. -/
public theorem integral_sq_dtsMeasure {q : unitInterval} (hq : q ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂dtsMeasure q = (2 - (q : ℝ)) / (q : ℝ) ^ 2 := by
  have hp0 : (q : ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hq
  have hsq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (dtsMeasure q) :=
    integrable_sq_cast_dtsMeasure hq
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 (dtsMeasure q) :=
    (memLp_two_iff_integrable_sq
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable).mpr hsq
  have hv := variance_eq_sub hmem
  rw [variance_dtsMeasure q, integral_dtsMeasure hq] at hv
  simp only [Pi.pow_apply] at hv
  linarith [show (1 - (q : ℝ)) / (q : ℝ) ^ 2 + (1 / (q : ℝ)) ^ 2 = (2 - (q : ℝ)) / (q : ℝ) ^ 2 by
    field_simp [hp0]; ring]

/-- Conditional `N`-tuple of i.i.d. DTS realizations `(Δ_1, ..., Δ_N)` given single-slot success
probability `q`. -/
@[expose] public def dtsTupleMeasure (N : ℕ) (q : unitInterval) : Measure (Fin N → ℕ) :=
  Measure.pi fun _ : Fin N ↦ dtsMeasure q

/-- Definitional expansion of `dtsTupleMeasure`. -/
public theorem dtsTupleMeasure_def (N : ℕ) (q : unitInterval) :
    dtsTupleMeasure N q = Measure.pi fun _ : Fin N ↦ dtsMeasure q :=
  rfl

/-- `dtsTupleMeasure N q` is a probability measure. -/
public instance instIsProbabilityMeasureDtsTupleMeasure (N : ℕ) (q : unitInterval) :
    IsProbabilityMeasure (dtsTupleMeasure N q) := by
  rw [dtsTupleMeasure_def]
  infer_instance

/-- Conditional local delay sum `∑_{i=1}^N Δ_i` for an `N`-sub-band FHMA packet transmission. -/
@[expose] public def dtsSumMeasure (N : ℕ) (q : unitInterval) : Measure ℕ :=
  (dtsTupleMeasure N q).map fun Δ ↦ ∑ i : Fin N, Δ i

/-- Definitional expansion of `dtsSumMeasure`. -/
public theorem dtsSumMeasure_def (N : ℕ) (q : unitInterval) :
    dtsSumMeasure N q = (dtsTupleMeasure N q).map fun Δ ↦ ∑ i : Fin N, Δ i :=
  rfl

/-- `dtsSumMeasure N q` is a probability measure. -/
public instance instIsProbabilityMeasureDtsSumMeasure (N : ℕ) (q : unitInterval) :
    IsProbabilityMeasure (dtsSumMeasure N q) := by
  rw [dtsSumMeasure_def]
  infer_instance

private lemma dtsTupleMeasure_singleton (N : ℕ) (q : unitInterval) (Δ : Fin N → ℕ) :
    dtsTupleMeasure N q {Δ} = ∏ i : Fin N, dtsMeasure q {Δ i} := by
  have heq : ({Δ} : Set (Fin N → ℕ)) = Set.univ.pi (fun i ↦ {Δ i}) := by
    ext x; simp [funext_iff]
  rw [dtsTupleMeasure_def, heq, Measure.pi_pi]

/-- Explicit `Measure.sum` representation of `dtsTupleMeasure N q` over countable `Fin N → ℕ`. -/
public theorem dtsTupleMeasure_eq_sum (N : ℕ) (q : unitInterval) :
    dtsTupleMeasure N q =
      Measure.sum fun Δ : Fin N → ℕ ↦ (∏ i : Fin N, dtsMeasure q {Δ i}) • Measure.dirac Δ := by
  refine Measure.ext_of_singleton fun Δ ↦ ?_
  rw [Measure.sum_apply _ (measurableSet_singleton Δ)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton Δ)]
  rw [tsum_eq_single Δ]
  · simp [dtsTupleMeasure_singleton]
  · intro Δ' hne
    rw [Set.indicator_of_notMem (by simp [hne])]
    simp

/-- Measurability of `q ↦ dtsTupleMeasure N q`. -/
public theorem measurable_dtsTupleMeasure (N : ℕ) : Measurable (dtsTupleMeasure N) := by
  simp_rw [show dtsTupleMeasure N = fun q : unitInterval ↦
    Measure.sum fun Δ : Fin N → ℕ ↦ (∏ i : Fin N, dtsMeasure q {Δ i}) • Measure.dirac Δ from
      funext (dtsTupleMeasure_eq_sum N)]
  have hpi : ∀ Δ : Fin N → ℕ, Measurable fun q : unitInterval ↦
      ∏ i : Fin N, dtsMeasure q {Δ i} := fun Δ ↦
    Finset.measurable_prod Finset.univ fun i _ ↦
      (Measure.measurable_coe (measurableSet_singleton (Δ i))).comp measurable_dtsMeasure
  have hsmul : ∀ Δ : Fin N → ℕ, Measurable fun q : unitInterval ↦
      (∏ i : Fin N, dtsMeasure q {Δ i}) • Measure.dirac Δ := fun Δ ↦
    (hpi Δ).smul_measure (Measure.dirac Δ)
  exact Measure.measurable_sum.comp (measurable_pi_iff.mpr hsmul)

/-- Measurability of `q ↦ dtsSumMeasure N q`. -/
public theorem measurable_dtsSumMeasure (N : ℕ) : Measurable (dtsSumMeasure N) :=
  (Measure.measurable_map _ (Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_pi_apply i)).comp (measurable_dtsTupleMeasure N)

/-- Markov kernel from `unitInterval` to `ℕ` representing the conditional DTS law. -/
@[expose] public def dtsKernel : Kernel unitInterval ℕ :=
  ⟨dtsMeasure, measurable_dtsMeasure⟩

/-- Markov kernel from `unitInterval` to `ℕ` representing the conditional `N`-slot FHMA delay
sum. -/
@[expose] public def dtsSumKernel (N : ℕ) : Kernel unitInterval ℕ :=
  ⟨dtsSumMeasure N, measurable_dtsSumMeasure N⟩

public instance instIsMarkovKernelDtsKernel : IsMarkovKernel dtsKernel :=
  ⟨fun q ↦ instIsProbabilityMeasureDtsMeasure q⟩

public instance instIsMarkovKernelDtsSumKernel (N : ℕ) : IsMarkovKernel (dtsSumKernel N) :=
  ⟨fun q ↦ instIsProbabilityMeasureDtsSumMeasure N q⟩

private lemma measurable_sum_fin (N : ℕ) :
    Measurable fun Δ : Fin N → ℕ ↦ ∑ i : Fin N, Δ i :=
  Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i

private lemma integral_eval_dtsTupleMeasure (N : ℕ) {q : unitInterval} (hq : q ≠ 0) (i : Fin N) :
    ∫ Δ : Fin N → ℕ, (Δ i : ℝ) ∂dtsTupleMeasure N q = 1 / (q : ℝ) := by
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ dtsMeasure q) i
  have hmap : ∫ n : ℕ, (n : ℝ) ∂(dtsTupleMeasure N q).map (Function.eval i) =
      ∫ Δ : Fin N → ℕ, (Δ i : ℝ) ∂dtsTupleMeasure N q :=
    integral_map hmp.measurable.aemeasurable
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
  rw [← hmap, dtsTupleMeasure_def, hmp.map_eq, integral_dtsMeasure hq]

private lemma integrable_coord_dtsTupleMeasure (N : ℕ) (q : unitInterval) (i : Fin N) :
    Integrable (fun Δ : Fin N → ℕ ↦ (Δ i : ℝ)) (dtsTupleMeasure N q) := by
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ dtsMeasure q) i
  refine (integrable_map_measure
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
    hmp.aemeasurable).mp ?_
  rw [hmp.map_eq]
  exact integrable_cast_dtsMeasure q

private lemma integrable_sq_coord_dtsTupleMeasure (N : ℕ) {q : unitInterval} (hq : q ≠ 0)
    (i : Fin N) :
    Integrable (fun Δ : Fin N → ℕ ↦ (Δ i : ℝ) ^ 2) (dtsTupleMeasure N q) := by
  have hmp := measurePreserving_eval (fun _ : Fin N ↦ dtsMeasure q) i
  refine (integrable_map_measure
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
    hmp.aemeasurable).mp ?_
  rw [hmp.map_eq]
  exact integrable_sq_cast_dtsMeasure hq

private lemma memLp_coord_dtsTupleMeasure (N : ℕ) {q : unitInterval} (hq : q ≠ 0) (i : Fin N) :
    MemLp (fun Δ : Fin N → ℕ ↦ (Δ i : ℝ)) 2 (dtsTupleMeasure N q) :=
  (memLp_two_iff_integrable_sq
    (Measurable.of_discrete (f := fun Δ : Fin N → ℕ ↦ (Δ i : ℝ))).aestronglyMeasurable).mpr
    (integrable_sq_coord_dtsTupleMeasure N hq i)

/-- Integrability of `(Nat.cast : ℕ → ℝ)` under `dtsSumMeasure N q` for every `q : unitInterval`. -/
public theorem integrable_cast_dtsSumMeasure (N : ℕ) (q : unitInterval) :
    Integrable (Nat.cast : ℕ → ℝ) (dtsSumMeasure N q) := by
  rw [dtsSumMeasure_def]
  refine (integrable_map_measure
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable
    (measurable_sum_fin N).aemeasurable).mpr ?_
  have heq : ((Nat.cast : ℕ → ℝ) ∘ fun Δ : Fin N → ℕ ↦ ∑ i : Fin N, Δ i) =
      fun Δ : Fin N → ℕ ↦ ∑ i : Fin N, (Δ i : ℝ) := by
    ext Δ; simp [Function.comp_apply]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_coord_dtsTupleMeasure N q i

/-- Integrability of `n ↦ (n : ℝ) ^ 2` under `dtsSumMeasure N q` when `q ≠ 0`. -/
public theorem integrable_sq_cast_dtsSumMeasure (N : ℕ) {q : unitInterval} (hq : q ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (dtsSumMeasure N q) := by
  rw [dtsSumMeasure_def]
  refine (integrable_map_measure
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
    (measurable_sum_fin N).aemeasurable).mpr ?_
  have hmem : MemLp (fun Δ : Fin N → ℕ ↦ ∑ i : Fin N, (Δ i : ℝ)) 2 (dtsTupleMeasure N q) := by
    simpa [Finset.sum_apply] using
      memLp_finsetSum Finset.univ fun i _ ↦ memLp_coord_dtsTupleMeasure N hq i
  have hsq : Integrable (fun Δ : Fin N → ℕ ↦ (∑ i : Fin N, (Δ i : ℝ)) ^ 2)
      (dtsTupleMeasure N q) :=
    hmem.integrable_sq
  have heq : ((fun n : ℕ ↦ (n : ℝ) ^ 2) ∘ fun Δ : Fin N → ℕ ↦ ∑ i : Fin N, Δ i) =
      fun Δ : Fin N → ℕ ↦ (∑ i : Fin N, (Δ i : ℝ)) ^ 2 := by
    ext Δ; simp
  rwa [heq]

/-- Conditional expectation `𝔼[∑_{i=1}^N Δ_i] = N / q` for `q ≠ 0`. -/
public theorem integral_dtsSumMeasure (N : ℕ) {q : unitInterval} (hq : q ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ∂dtsSumMeasure N q = (N : ℝ) / (q : ℝ) := by
  rw [dtsSumMeasure_def, integral_map (measurable_sum_fin N).aemeasurable
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable]
  have heq : (fun Δ : Fin N → ℕ ↦ ((∑ i : Fin N, Δ i : ℕ) : ℝ)) =
      fun Δ ↦ ∑ i : Fin N, (Δ i : ℝ) := by
    ext Δ; push_cast; rfl
  change ∫ Δ : Fin N → ℕ, ((∑ i : Fin N, Δ i : ℕ) : ℝ) ∂dtsTupleMeasure N q = _
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ integrable_coord_dtsTupleMeasure N q i]
  simp_rw [integral_eval_dtsTupleMeasure N hq]
  simp [div_eq_mul_inv]

/-- Conditional variance `Var[∑_{i=1}^N Δ_i] = N * (1 - q) / q^2` for `q ≠ 0`. -/
public theorem variance_dtsSumMeasure (N : ℕ) {q : unitInterval} (hq : q ≠ 0) :
    variance (Nat.cast : ℕ → ℝ) (dtsSumMeasure N q) =
      (N : ℝ) * (1 - (q : ℝ)) / (q : ℝ) ^ 2 := by
  rw [dtsSumMeasure_def, variance_map]
  · have hcast : ((Nat.cast : ℕ → ℝ) ∘ fun Δ : Fin N → ℕ ↦ ∑ i : Fin N, Δ i) =
        ∑ i : Fin N, fun Δ : Fin N → ℕ ↦ (Δ i : ℝ) := by
      ext Δ; simp
    rw [hcast, dtsTupleMeasure_def]
    have hmem : ∀ i : Fin N, MemLp (Nat.cast : ℕ → ℝ) 2 (dtsMeasure q) := fun _ ↦
      (memLp_two_iff_integrable_sq
        (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable).mpr
        (integrable_sq_cast_dtsMeasure hq)
    simpa [variance_dtsMeasure q, mul_div_assoc] using
      variance_sum_pi (X := fun _ : Fin N ↦ (Nat.cast : ℕ → ℝ)) hmem
  · exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
  · exact (measurable_sum_fin N).aemeasurable

/-- Conditional second moment `𝔼[(∑_{i=1}^N Δ_i)^2] = N (N + 1) / q^2 - N / q` for `q ≠ 0`
(Eq. 12). -/
public theorem integral_sq_dtsSumMeasure (N : ℕ) {q : unitInterval} (hq : q ≠ 0) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂dtsSumMeasure N q =
      (N : ℝ) * ((N : ℝ) + 1) / (q : ℝ) ^ 2 - (N : ℝ) / (q : ℝ) := by
  have hp0 : (q : ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hq
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 (dtsSumMeasure N q) :=
    (memLp_two_iff_integrable_sq
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aestronglyMeasurable).mpr
      (integrable_sq_cast_dtsSumMeasure N hq)
  have hv := variance_eq_sub hmem
  rw [variance_dtsSumMeasure N hq, integral_dtsSumMeasure N hq] at hv
  simp only [Pi.pow_apply] at hv
  linarith [show (N : ℝ) * (1 - (q : ℝ)) / (q : ℝ) ^ 2 + ((N : ℝ) / (q : ℝ)) ^ 2 =
      (N : ℝ) * ((N : ℝ) + 1) / (q : ℝ) ^ 2 - (N : ℝ) / (q : ℝ) by
    field_simp [hp0]; ring]

/-- Conditional cross moment `𝔼[Δ_i * Δ_j] = 1 / q^2` for `i ≠ j` (used directly in Eq. 12). -/
public theorem integral_prod_dtsTupleMeasure_ne (N : ℕ) {q : unitInterval} (hq : q ≠ 0)
    {i j : Fin N} (hij : i ≠ j) :
    ∫ Δ : Fin N → ℕ, (Δ i : ℝ) * (Δ j : ℝ) ∂dtsTupleMeasure N q = 1 / (q : ℝ) ^ 2 := by
  have hindep :
      (fun Δ : Fin N → ℕ ↦ (Δ i : ℝ)) ⟂ᵢ[dtsTupleMeasure N q]
        (fun Δ : Fin N → ℕ ↦ (Δ j : ℝ)) := by
    have hi : iIndepFun (fun k (Δ : Fin N → ℕ) ↦ (Δ k : ℝ)) (dtsTupleMeasure N q) := by
      simpa [dtsTupleMeasure_def] using
        (iIndepFun_pi (μ := fun _ : Fin N ↦ dtsMeasure q)
          (fun _ ↦ (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable))
    exact hi.indepFun hij
  have hm_i : AEStronglyMeasurable (fun Δ : Fin N → ℕ ↦ (Δ i : ℝ)) (dtsTupleMeasure N q) :=
    (Measurable.of_discrete (f := fun Δ : Fin N → ℕ ↦ (Δ i : ℝ))).aestronglyMeasurable
  have hm_j : AEStronglyMeasurable (fun Δ : Fin N → ℕ ↦ (Δ j : ℝ)) (dtsTupleMeasure N q) :=
    (Measurable.of_discrete (f := fun Δ : Fin N → ℕ ↦ (Δ j : ℝ))).aestronglyMeasurable
  have hmul := hindep.integral_mul_eq_mul_integral hm_i hm_j
  have hfn : (fun Δ : Fin N → ℕ ↦ (Δ i : ℝ) * (Δ j : ℝ)) =
      (fun Δ : Fin N → ℕ ↦ (Δ i : ℝ)) * (fun Δ : Fin N → ℕ ↦ (Δ j : ℝ)) := rfl
  rw [hfn, hmul, integral_eval_dtsTupleMeasure N hq i, integral_eval_dtsTupleMeasure N hq j]
  ring

/-! ### 2. Two-stage Palm packet local delay probability measures -/

private lemma measurable_erasePt_const {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (x₀ : S) :
    Measurable (PointConfig.erasePt x₀) :=
  measurable_erasePt_pair.comp (measurable_const.prodMk measurable_id)

/-- Clamps an `ℝ≥0∞` success probability into `unitInterval`. -/
@[expose] public def clampUnitInterval (x : ℝ≥0∞) : unitInterval :=
  ⟨min x.toReal 1, le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩

/-- Definitional expansion of `clampUnitInterval`. -/
public theorem clampUnitInterval_def (x : ℝ≥0∞) :
    clampUnitInterval x =
      ⟨min x.toReal 1, le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩ :=
  rfl

private lemma measurable_clampUnitInterval : Measurable clampUnitInterval :=
  (measurable_id.ennreal_toReal.min measurable_const).subtype_mk

private lemma clampUnitInterval_eq_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) :
    (clampUnitInterval x : ℝ) = x.toReal :=
  min_eq_left (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx))

private lemma clampUnitInterval_ne_zero_of_ne_zero {x : ℝ≥0∞} (hx0 : x ≠ 0) (hx1 : x ≤ 1) :
    clampUnitInterval x ≠ 0 := by
  intro h
  have hr : (clampUnitInterval x : ℝ) = 0 := congrArg Subtype.val h
  rw [clampUnitInterval_eq_of_le_one hx1] at hr
  have hne : x ≠ ⊤ := (hx1.trans_lt (by simp)).ne
  exact hx0 ((ENNReal.toReal_eq_zero_iff x).mp hr |>.resolve_right hne)

private lemma measurable_tprodPts_ofReal_cond {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hf1 : ∀ x, f x ≤ 1) :
    Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ∏' x : ω.pts, ENNReal.ofReal (f x.1) := by
  simpa [PointConfig.tprodPts_def] using
    measurable_tprodPts_of_le_one hf.ennreal_ofReal fun x ↦ ENNReal.ofReal_le_one.mpr (hf1 x)

/-- Measurability of `fhmaCondSuccessProb` on `PointConfig (ℝ^d)` (`N ≥ 1`, `α > 0`, `r₀ > 0`,
`θ ≥ 0`). -/
public theorem measurable_fhmaCondSuccessProb {d : ℕ} (N : ℕ) [NeZero N] {α r₀ θ : ℝ}
    (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fhmaCondSuccessProb d N α r₀ θ W N₀ x₀) := by
  have hprod : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ∏' x : ω.pts, ENNReal.ofReal (fhmaInterfererFactor N α r₀ θ x.1) :=
    measurable_tprodPts_ofReal_cond (measurable_fhmaInterfererFactor N hα r₀ θ)
      fun x ↦ (fhmaInterfererFactor_mem_Icc N hr₀ hθ x).2
  exact measurable_const.mul (hprod.comp (measurable_erasePt_const x₀))

/-- Measurability of `alohaCondSuccessProb` on `PointConfig (ℝ^d)` (`α > 0`, `r₀ > 0`, `θ ≥ 0`,
`p ∈ [0, 1]`). -/
public theorem measurable_alohaCondSuccessProb {d : ℕ} {α r₀ θ p : ℝ}
    (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (alohaCondSuccessProb d α r₀ θ W N₀ p x₀) := by
  have hprod : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ∏' x : ω.pts, ENNReal.ofReal (alohaInterfererFactor α r₀ θ p x.1) :=
    measurable_tprodPts_ofReal_cond (measurable_alohaInterfererFactor hα r₀ θ p)
      fun x ↦ (alohaInterfererFactor_mem_Icc hr₀ hθ hp0 hp1 x).2
  exact measurable_const.mul (hprod.comp (measurable_erasePt_const x₀))

/-- Measurability of `boundedFhmaCondSuccessProb` on `PointConfig (ℝ^d)` (`N ≥ 1`, `α > 0`,
`ε > 0`, `r₀ ≥ 0`, `θ ≥ 0`). -/
public theorem measurable_boundedFhmaCondSuccessProb {d : ℕ} (N : ℕ) [NeZero N]
    {α ε r₀ θ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀) := by
  have hprod : Measurable fun ω : PointConfig (EuclideanSpace ℝ (Fin d)) ↦
      ∏' x : ω.pts, ENNReal.ofReal (boundedFhmaInterfererFactor N α ε r₀ θ x.1) :=
    measurable_tprodPts_ofReal_cond (measurable_boundedFhmaInterfererFactor N hα ε r₀ θ)
      fun x ↦ (boundedFhmaInterfererFactor_pos_and_le_one N hα hε hr₀ hθ x).2
  exact measurable_const.mul (hprod.comp (measurable_erasePt_const x₀))

/-- Two-stage Palm packet local delay distribution `∑_{i=1}^N Δ_i` for FHMA with unbounded path
loss: conditional `dtsSumKernel N` mixed over the Palm spatial PPP law via
`fhmaCondSuccessProb`. -/
@[expose] public def fhmaLocalDelayMeasure (d N : ℕ) (lam : ℝ≥0) (α r₀ θ W N₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Measure ℕ :=
  dtsSumKernel N ∘ₘ
    ((palmPoissonConfigMeasure d lam x₀).map
      (fun ω ↦ clampUnitInterval (fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω)))

/-- Definitional expansion of `fhmaLocalDelayMeasure`. -/
public theorem fhmaLocalDelayMeasure_def (d N : ℕ) (lam : ℝ≥0) (α r₀ θ W N₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀ =
      dtsSumKernel N ∘ₘ
        ((palmPoissonConfigMeasure d lam x₀).map
          (fun ω ↦ clampUnitInterval (fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω))) :=
  rfl

/-- Two-stage Palm packet local delay distribution `Δ` for slotted ALOHA: conditional `dtsKernel`
mixed over the Palm spatial PPP law via `alohaCondSuccessProb`. -/
@[expose] public def alohaLocalDelayMeasure (d : ℕ) (lam : ℝ≥0) (α r₀ θ W N₀ p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Measure ℕ :=
  dtsKernel ∘ₘ
    ((palmPoissonConfigMeasure d lam x₀).map
      (fun ω ↦ clampUnitInterval (alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω)))

/-- Definitional expansion of `alohaLocalDelayMeasure`. -/
public theorem alohaLocalDelayMeasure_def (d : ℕ) (lam : ℝ≥0) (α r₀ θ W N₀ p : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀ =
      dtsKernel ∘ₘ
        ((palmPoissonConfigMeasure d lam x₀).map
          (fun ω ↦ clampUnitInterval (alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω))) :=
  rfl

/-- Two-stage Palm packet local delay distribution for FHMA under bounded path loss `l_ε(r)`. -/
@[expose] public def boundedFhmaLocalDelayMeasure (d N : ℕ) (lam : ℝ≥0) (α ε r₀ θ W N₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Measure ℕ :=
  dtsSumKernel N ∘ₘ
    ((palmPoissonConfigMeasure d lam x₀).map
      (fun ω ↦ clampUnitInterval (boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)))

/-- Definitional expansion of `boundedFhmaLocalDelayMeasure`. -/
public theorem boundedFhmaLocalDelayMeasure_def (d N : ℕ) (lam : ℝ≥0) (α ε r₀ θ W N₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀ =
      dtsSumKernel N ∘ₘ
        ((palmPoissonConfigMeasure d lam x₀).map
          (fun ω ↦ clampUnitInterval (boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω))) :=
  rfl

public instance instIsProbabilityMeasureFhmaLocalDelayMeasure (d N : ℕ) (lam : ℝ≥0)
    (α r₀ θ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀) := by
  rw [fhmaLocalDelayMeasure_def]
  infer_instance

public instance instIsProbabilityMeasureAlohaLocalDelayMeasure (d : ℕ) (lam : ℝ≥0)
    (α r₀ θ W N₀ p : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀) := by
  rw [alohaLocalDelayMeasure_def]
  infer_instance

public instance instIsProbabilityMeasureBoundedFhmaLocalDelayMeasure (d N : ℕ) (lam : ℝ≥0)
    (α ε r₀ θ W N₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀) := by
  rw [boundedFhmaLocalDelayMeasure_def]
  infer_instance

private lemma lintegral_comp_dts_eq {d : ℕ}
    {μ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (K : Kernel unitInterval ℕ)
    {Q : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hQ_meas : Measurable Q) (hQ_le : ∀ ω, Q ω ≤ 1) (hQ_ne : ∀ᵐ ω ∂μ, Q ω ≠ 0)
    (g : ℕ → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ n, 0 ≤ g n) (G : unitInterval → ℝ)
    (hK_int : ∀ q : unitInterval, q ≠ 0 → Integrable g (K q))
    (hK_val : ∀ q : unitInterval, q ≠ 0 → ∫ n : ℕ, g n ∂K q = G q)
    (hG_int : Integrable (fun ω ↦ G (clampUnitInterval (Q ω))) μ) :
    Integrable g (K ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) ∧
      ∫ n : ℕ, g n ∂(K ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) =
        ∫ ω, G (clampUnitInterval (Q ω)) ∂μ := by
  let φ := fun ω ↦ clampUnitInterval (Q ω)
  have hφ : Measurable φ := measurable_clampUnitInterval.comp hQ_meas
  let κ : Kernel (PointConfig (EuclideanSpace ℝ (Fin d))) ℕ := K.comap φ hφ
  have hcomp : K ∘ₘ (μ.map φ) = κ ∘ₘ μ := by
    ext s hs
    rw [Measure.bind_apply hs K.aemeasurable, Measure.bind_apply hs κ.aemeasurable,
      MeasureTheory.lintegral_map (K.measurable_coe hs) hφ]
    simp only [κ, Kernel.comap_apply]
  have hκ_int : ∀ᵐ ω ∂μ, Integrable g (κ ω) := by
    filter_upwards [hQ_ne] with ω hω0
    exact hK_int (φ ω) (clampUnitInterval_ne_zero_of_ne_zero hω0 (hQ_le ω))
  have hnorm_eq : (fun ω ↦ ∫ n : ℕ, ‖g n‖ ∂κ ω) =ᵐ[μ] fun ω ↦ G (φ ω) := by
    filter_upwards [hQ_ne] with ω hω0
    have hq0 : φ ω ≠ 0 := clampUnitInterval_ne_zero_of_ne_zero hω0 (hQ_le ω)
    simp_rw [Real.norm_of_nonneg (hg_nn _)]
    exact hK_val (φ ω) hq0
  have hnorm_int : Integrable (fun ω ↦ ∫ n : ℕ, ‖g n‖ ∂κ ω) μ :=
    hG_int.congr hnorm_eq.symm
  have haes : AEStronglyMeasurable g (κ ∘ₘ μ) := hg_meas.aestronglyMeasurable
  have hint_comp : Integrable g (κ ∘ₘ μ) :=
    (Measure.integrable_comp_iff haes).mpr ⟨hκ_int, hnorm_int⟩
  refine ⟨hcomp ▸ hint_comp, ?_⟩
  have h_eq := ProbabilityTheory.Kernel.integral_comp (a := ()) (κ := Kernel.const Unit μ)
    (η := κ) (f := g) (by rwa [← Measure.comp_eq_comp_const_apply])
  simp only [Kernel.const_apply] at h_eq
  rw [← Measure.comp_eq_comp_const_apply] at h_eq
  rw [hcomp, h_eq]
  refine integral_congr_ae ?_
  filter_upwards [hQ_ne] with ω hω0
  have hq0 : φ ω ≠ 0 := clampUnitInterval_ne_zero_of_ne_zero hω0 (hQ_le ω)
  exact hK_val (φ ω) hq0

private lemma integrable_sq_of_integrable_inv_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {Q : α → ℝ≥0∞}
    (hQ_meas : Measurable Q) (hQ2_int : Integrable (fun ω ↦ ((Q ω)⁻¹ ^ 2).toReal) μ) :
    Integrable (fun ω ↦ ((Q ω)⁻¹).toReal) μ := by
  refine Integrable.mono' (hQ2_int.add (integrable_const 1)) ?_ (ae_of_all _ fun ω ↦ ?_)
  · exact ((hQ_meas.inv).ennreal_toReal).aestronglyMeasurable
  · have hnn : 0 ≤ ((Q ω)⁻¹).toReal := ENNReal.toReal_nonneg
    have hsq : ((Q ω)⁻¹ ^ 2).toReal = ((Q ω)⁻¹).toReal ^ 2 := by
      rw [sq, ENNReal.toReal_mul, ← sq]
    change ‖((Q ω)⁻¹).toReal‖ ≤ ((Q ω)⁻¹ ^ 2).toReal + 1
    rw [Real.norm_of_nonneg hnn, hsq]
    nlinarith [sq_nonneg (((Q ω)⁻¹).toReal - 1)]

private lemma toReal_inv_sq_eq {x : ℝ≥0∞} :
    (x⁻¹ ^ 2).toReal = (x⁻¹).toReal ^ 2 := by
  rw [sq, ENNReal.toReal_mul, ← sq]

private lemma integral_dtsSum_first_moment {d : ℕ}
    {μ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    (N : ℕ) {Q : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hQ_meas : Measurable Q) (hQ_le : ∀ ω, Q ω ≤ 1) (hQ_ne : ∀ᵐ ω ∂μ, Q ω ≠ 0)
    (hQ_int : Integrable (fun ω ↦ ((Q ω)⁻¹).toReal) μ) :
    Integrable (Nat.cast : ℕ → ℝ)
        (dtsSumKernel N ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) ∧
      ∫ n : ℕ, (n : ℝ) ∂(dtsSumKernel N ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) =
        (N : ℝ) * ∫ ω, ((Q ω)⁻¹).toReal ∂μ := by
  let G : unitInterval → ℝ := fun q ↦ (N : ℝ) / (q : ℝ)
  have hG_eq : (fun ω ↦ G (clampUnitInterval (Q ω))) = fun ω ↦ (N : ℝ) * ((Q ω)⁻¹).toReal := by
    ext ω
    simp only [G, div_eq_mul_inv, clampUnitInterval_eq_of_le_one (hQ_le ω), ENNReal.toReal_inv]
  have hres := lintegral_comp_dts_eq (dtsSumKernel N) hQ_meas hQ_le hQ_ne
    (Nat.cast : ℕ → ℝ) Measurable.of_discrete (fun n ↦ Nat.cast_nonneg n) G
    (fun q _ ↦ integrable_cast_dtsSumMeasure N q)
    (fun q hq ↦ integral_dtsSumMeasure N hq)
    (hG_eq ▸ hQ_int.const_mul (N : ℝ))
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [hG_eq, integral_const_mul]

private lemma integral_dtsSum_second_moment {d : ℕ}
    {μ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ]
    (N : ℕ) {Q : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hQ_meas : Measurable Q) (hQ_le : ∀ ω, Q ω ≤ 1) (hQ_ne : ∀ᵐ ω ∂μ, Q ω ≠ 0)
    (hQ2_int : Integrable (fun ω ↦ ((Q ω)⁻¹ ^ 2).toReal) μ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2)
        (dtsSumKernel N ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) ∧
      ∫ n : ℕ, (n : ℝ) ^ 2 ∂(dtsSumKernel N ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) =
        (N : ℝ) * ((N : ℝ) + 1) * ∫ ω, ((Q ω)⁻¹ ^ 2).toReal ∂μ -
          (N : ℝ) * ∫ ω, ((Q ω)⁻¹).toReal ∂μ := by
  have hQ_int := integrable_sq_of_integrable_inv_sq hQ_meas hQ2_int
  let G : unitInterval → ℝ := fun q ↦
    (N : ℝ) * ((N : ℝ) + 1) / (q : ℝ) ^ 2 - (N : ℝ) / (q : ℝ)
  have hG_eq : (fun ω ↦ G (clampUnitInterval (Q ω))) =
      fun ω ↦ (N : ℝ) * ((N : ℝ) + 1) * ((Q ω)⁻¹ ^ 2).toReal -
        (N : ℝ) * ((Q ω)⁻¹).toReal := by
    ext ω
    simp only [G, div_eq_mul_inv, clampUnitInterval_eq_of_le_one (hQ_le ω), ENNReal.toReal_inv,
      toReal_inv_sq_eq, inv_pow]
  have hG_int : Integrable (fun ω ↦ G (clampUnitInterval (Q ω))) μ := by
    rw [hG_eq]
    exact (hQ2_int.const_mul ((N : ℝ) * ((N : ℝ) + 1))).sub (hQ_int.const_mul (N : ℝ))
  have hres := lintegral_comp_dts_eq (dtsSumKernel N) hQ_meas hQ_le hQ_ne
    (fun n : ℕ ↦ (n : ℝ) ^ 2) Measurable.of_discrete (fun n ↦ sq_nonneg (n : ℝ)) G
    (fun q hq ↦ integrable_sq_cast_dtsSumMeasure N hq)
    (fun q hq ↦ integral_sq_dtsSumMeasure N hq)
    hG_int
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [hG_eq, integral_sub (hQ2_int.const_mul _) (hQ_int.const_mul _),
    integral_const_mul, integral_const_mul]

private lemma integral_dts_first_moment {d : ℕ}
    {μ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))}
    {Q : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hQ_meas : Measurable Q) (hQ_le : ∀ ω, Q ω ≤ 1) (hQ_ne : ∀ᵐ ω ∂μ, Q ω ≠ 0)
    (hQ_int : Integrable (fun ω ↦ ((Q ω)⁻¹).toReal) μ) :
    Integrable (Nat.cast : ℕ → ℝ)
        (dtsKernel ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) ∧
      ∫ n : ℕ, (n : ℝ) ∂(dtsKernel ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) =
        ∫ ω, ((Q ω)⁻¹).toReal ∂μ := by
  let G : unitInterval → ℝ := fun q ↦ 1 / (q : ℝ)
  have hG_eq : (fun ω ↦ G (clampUnitInterval (Q ω))) = fun ω ↦ ((Q ω)⁻¹).toReal := by
    ext ω
    simp only [G, one_div, clampUnitInterval_eq_of_le_one (hQ_le ω), ENNReal.toReal_inv]
  have hres := lintegral_comp_dts_eq dtsKernel hQ_meas hQ_le hQ_ne
    (Nat.cast : ℕ → ℝ) Measurable.of_discrete (fun n ↦ Nat.cast_nonneg n) G
    (fun q _ ↦ integrable_cast_dtsMeasure q)
    (fun q hq ↦ integral_dtsMeasure hq)
    (hG_eq ▸ hQ_int)
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [hG_eq]

private lemma integral_dts_second_moment {d : ℕ}
    {μ : Measure (PointConfig (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure μ]
    {Q : PointConfig (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞}
    (hQ_meas : Measurable Q) (hQ_le : ∀ ω, Q ω ≤ 1) (hQ_ne : ∀ᵐ ω ∂μ, Q ω ≠ 0)
    (hQ2_int : Integrable (fun ω ↦ ((Q ω)⁻¹ ^ 2).toReal) μ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2)
        (dtsKernel ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) ∧
      ∫ n : ℕ, (n : ℝ) ^ 2 ∂(dtsKernel ∘ₘ (μ.map (fun ω ↦ clampUnitInterval (Q ω)))) =
        2 * ∫ ω, ((Q ω)⁻¹ ^ 2).toReal ∂μ - ∫ ω, ((Q ω)⁻¹).toReal ∂μ := by
  have hQ_int := integrable_sq_of_integrable_inv_sq hQ_meas hQ2_int
  let G : unitInterval → ℝ := fun q ↦ (2 - (q : ℝ)) / (q : ℝ) ^ 2
  have hG_eq : (fun ω ↦ G (clampUnitInterval (Q ω))) =
      fun ω ↦ 2 * ((Q ω)⁻¹ ^ 2).toReal - ((Q ω)⁻¹).toReal := by
    ext ω
    simp only [G]
    by_cases h0 : Q ω = 0
    · simp [clampUnitInterval_def, h0]
    · have hq0 : clampUnitInterval (Q ω) ≠ 0 :=
        clampUnitInterval_ne_zero_of_ne_zero h0 (hQ_le ω)
      have hc0 : (clampUnitInterval (Q ω) : ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hq0
      rw [toReal_inv_sq_eq, clampUnitInterval_eq_of_le_one (hQ_le ω), ENNReal.toReal_inv]
      rw [clampUnitInterval_eq_of_le_one (hQ_le ω)] at hc0
      field_simp [hc0]
  have hG_int : Integrable (fun ω ↦ G (clampUnitInterval (Q ω))) μ := by
    rw [hG_eq]
    exact (hQ2_int.const_mul 2).sub hQ_int
  have hres := lintegral_comp_dts_eq dtsKernel hQ_meas hQ_le hQ_ne
    (fun n : ℕ ↦ (n : ℝ) ^ 2) Measurable.of_discrete (fun n ↦ sq_nonneg (n : ℝ)) G
    (fun q hq ↦ integrable_sq_cast_dtsMeasure hq)
    (fun q hq ↦ integral_sq_dtsMeasure hq)
    hG_int
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [hG_eq, integral_sub (hQ2_int.const_mul 2) hQ_int, integral_const_mul]

/-- First moment of the two-stage FHMA local delay law equals
`N * 𝔼^{x₀}[1 / ℙ^{x₀}(C_Φ)]` (Eq. 5 / L305–312). -/
public theorem integral_fhmaLocalDelayMeasure_eq {d N : ℕ} [NeZero N] (lam : ℝ≥0)
    {α r₀ θ W N₀ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hne : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω ≠ 0)
    (hint : Integrable (fun ω ↦ ((fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω)⁻¹).toReal)
      (palmPoissonConfigMeasure d lam x₀)) :
    Integrable (Nat.cast : ℕ → ℝ) (fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀) ∧
      ∫ n : ℕ, (n : ℝ) ∂fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀ =
        (N : ℝ) * ∫ ω, ((fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω)⁻¹).toReal
          ∂palmPoissonConfigMeasure d lam x₀ :=
  integral_dtsSum_first_moment N (measurable_fhmaCondSuccessProb N hα hr₀ hθ W N₀ x₀)
    (fhmaCondSuccessProb_le_one N hr₀ hθ hW hN₀ x₀) hne hint

/-- Second moment of the two-stage FHMA local delay law equals
`N (N + 1) 𝔼^{x₀}[1 / ℙ^{x₀}(C_Φ)^2] - N 𝔼^{x₀}[1 / ℙ^{x₀}(C_Φ)]` (Eq. 12 / L427–435). -/
public theorem integral_sq_fhmaLocalDelayMeasure_eq {d N : ℕ} [NeZero N] (lam : ℝ≥0)
    {α r₀ θ W N₀ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hne : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω ≠ 0)
    (hint2 : Integrable (fun ω ↦ ((fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω)⁻¹ ^ 2).toReal)
      (palmPoissonConfigMeasure d lam x₀)) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀) ∧
      ∫ n : ℕ, (n : ℝ) ^ 2 ∂fhmaLocalDelayMeasure d N lam α r₀ θ W N₀ x₀ =
        (N : ℝ) * ((N : ℝ) + 1) *
            ∫ ω, ((fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω)⁻¹ ^ 2).toReal
              ∂palmPoissonConfigMeasure d lam x₀ -
          (N : ℝ) * ∫ ω, ((fhmaCondSuccessProb d N α r₀ θ W N₀ x₀ ω)⁻¹).toReal
            ∂palmPoissonConfigMeasure d lam x₀ :=
  integral_dtsSum_second_moment N (measurable_fhmaCondSuccessProb N hα hr₀ hθ W N₀ x₀)
    (fhmaCondSuccessProb_le_one N hr₀ hθ hW hN₀ x₀) hne hint2

/-- First moment of the two-stage ALOHA local delay law equals
`𝔼^{x₀}[1 / ℙ^{x₀}(C_Φ)]` (Eq. 14 / L503). -/
public theorem integral_alohaLocalDelayMeasure_eq {d : ℕ} (lam : ℝ≥0)
    {α r₀ θ W N₀ p : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : EuclideanSpace ℝ (Fin d))
    (hne : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω ≠ 0)
    (hint : Integrable (fun ω ↦ ((alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω)⁻¹).toReal)
      (palmPoissonConfigMeasure d lam x₀)) :
    Integrable (Nat.cast : ℕ → ℝ) (alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀) ∧
      ∫ n : ℕ, (n : ℝ) ∂alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀ =
        ∫ ω, ((alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω)⁻¹).toReal
          ∂palmPoissonConfigMeasure d lam x₀ :=
  integral_dts_first_moment (measurable_alohaCondSuccessProb hα hr₀ hθ hp0 hp1 W N₀ x₀)
    (alohaCondSuccessProb_le_one hr₀ hθ hW hN₀ hp0 hp1 x₀) hne hint

/-- Second moment of the two-stage ALOHA local delay law equals
`2 𝔼^{x₀}[1 / ℙ^{x₀}(C_Φ)^2] - 𝔼^{x₀}[1 / ℙ^{x₀}(C_Φ)]` (Eq. 18 / L530–534). -/
public theorem integral_sq_alohaLocalDelayMeasure_eq {d : ℕ} (lam : ℝ≥0)
    {α r₀ θ W N₀ p : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) (hθ : 0 ≤ θ) (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x₀ : EuclideanSpace ℝ (Fin d))
    (hne : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω ≠ 0)
    (hint2 : Integrable (fun ω ↦ ((alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω)⁻¹ ^ 2).toReal)
      (palmPoissonConfigMeasure d lam x₀)) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀) ∧
      ∫ n : ℕ, (n : ℝ) ^ 2 ∂alohaLocalDelayMeasure d lam α r₀ θ W N₀ p x₀ =
        2 * ∫ ω, ((alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω)⁻¹ ^ 2).toReal
            ∂palmPoissonConfigMeasure d lam x₀ -
          ∫ ω, ((alohaCondSuccessProb d α r₀ θ W N₀ p x₀ ω)⁻¹).toReal
            ∂palmPoissonConfigMeasure d lam x₀ :=
  integral_dts_second_moment (measurable_alohaCondSuccessProb hα hr₀ hθ hp0 hp1 W N₀ x₀)
    (alohaCondSuccessProb_le_one hr₀ hθ hW hN₀ hp0 hp1 x₀) hne hint2

/-- First moment of the two-stage bounded-path-loss FHMA local delay law (Eq. 29). -/
public theorem integral_boundedFhmaLocalDelayMeasure_eq {d N : ℕ} [NeZero N] (lam : ℝ≥0)
    {α ε r₀ θ W N₀ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d))
    (hne : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω ≠ 0)
    (hint : Integrable (fun ω ↦ ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal)
      (palmPoissonConfigMeasure d lam x₀)) :
    Integrable (Nat.cast : ℕ → ℝ) (boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀) ∧
      ∫ n : ℕ, (n : ℝ) ∂boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀ =
        (N : ℝ) * ∫ ω, ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal
          ∂palmPoissonConfigMeasure d lam x₀ :=
  integral_dtsSum_first_moment N
    (measurable_boundedFhmaCondSuccessProb N hα hε hr₀ hθ W N₀ x₀)
    (boundedFhmaCondSuccessProb_le_one N hα hε hr₀ hθ hW hN₀ x₀) hne hint

/-- Second moment of the two-stage bounded-path-loss FHMA local delay law (Eq. 30). -/
public theorem integral_sq_boundedFhmaLocalDelayMeasure_eq {d N : ℕ} [NeZero N] (lam : ℝ≥0)
    {α ε r₀ θ W N₀ : ℝ} (hα : 0 < α) (hε : 0 < ε) (hr₀ : 0 ≤ r₀) (hθ : 0 ≤ θ)
    (hW : 0 ≤ W) (hN₀ : 0 ≤ N₀) (x₀ : EuclideanSpace ℝ (Fin d))
    (hne : ∀ᵐ ω ∂palmPoissonConfigMeasure d lam x₀,
      boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω ≠ 0)
    (hint2 : Integrable (fun ω ↦
      ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹ ^ 2).toReal)
      (palmPoissonConfigMeasure d lam x₀)) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀) ∧
      ∫ n : ℕ, (n : ℝ) ^ 2 ∂boundedFhmaLocalDelayMeasure d N lam α ε r₀ θ W N₀ x₀ =
        (N : ℝ) * ((N : ℝ) + 1) *
            ∫ ω, ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹ ^ 2).toReal
              ∂palmPoissonConfigMeasure d lam x₀ -
          (N : ℝ) * ∫ ω, ((boundedFhmaCondSuccessProb d N α ε r₀ θ W N₀ x₀ ω)⁻¹).toReal
            ∂palmPoissonConfigMeasure d lam x₀ :=
  integral_dtsSum_second_moment N
    (measurable_boundedFhmaCondSuccessProb N hα hε hr₀ hθ W N₀ x₀)
    (boundedFhmaCondSuccessProb_le_one N hα hε hr₀ hθ hW hN₀ x₀) hne hint2

/-! ### 3. Euclidean radial power-law integrals on `ℝ^d` -/

private lemma rpow_sub_one_natCast_eq {d : ℕ} [NeZero d] {α y : ℝ}
    (hα : 0 < α) (hy : 0 < y) :
    y ^ (α - 1) * (y ^ α) ^ (pathLossRatio d α - 1) = y ^ (d - 1) := by
  rw [← Real.rpow_mul hy.le, ← Real.rpow_add hy]
  have hexp : α - 1 + α * (pathLossRatio d α - 1) = ((d - 1 : ℕ) : ℝ) := by
    rw [pathLossRatio_def, Nat.cast_pred (Nat.pos_of_ne_zero (NeZero.ne d))]
    field_simp [hα.ne']
    ring
  rw [hexp, Real.rpow_natCast]

private lemma integrableOn_radial_rpow_of_u {d : ℕ} [NeZero d] {α : ℝ}
    (hα : 0 < α) {g : ℝ → ℝ}
    (hg : IntegrableOn (fun u : ℝ ↦ u ^ (pathLossRatio d α - 1) / g u) (Ioi 0)) :
    IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) / g (y ^ α)) (Ioi 0) := by
  have hy_aux : IntegrableOn (fun y : ℝ ↦
      y ^ (α - 1) * ((y ^ α) ^ (pathLossRatio d α - 1) / g (y ^ α))) (Ioi 0) := by
    simpa [smul_eq_mul] using
      (integrableOn_Ioi_comp_rpow_iff'
        (fun u : ℝ ↦ u ^ (pathLossRatio d α - 1) / g u) hα.ne').mpr hg
  refine IntegrableOn.congr_fun hy_aux (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
  calc
    y ^ (α - 1) * ((y ^ α) ^ (pathLossRatio d α - 1) / g (y ^ α))
        = (y ^ (α - 1) * (y ^ α) ^ (pathLossRatio d α - 1)) / g (y ^ α) := by ring
    _ = y ^ (d - 1) / g (y ^ α) := by rw [rpow_sub_one_natCast_eq hα hy]

private lemma integral_radial_rpow_of_u {d : ℕ} [NeZero d] {α : ℝ}
    (hα : 0 < α) (g : ℝ → ℝ) :
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / g (y ^ α) =
      α⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (pathLossRatio d α - 1) / g u := by
  have hchg := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ (pathLossRatio d α - 1) / g u) hα
  have hleft : ∫ y in Ioi (0 : ℝ), (α * y ^ (α - 1)) •
      ((y ^ α) ^ (pathLossRatio d α - 1) / g (y ^ α)) =
      α * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / g (y ^ α) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [smul_eq_mul]
    calc
      α * y ^ (α - 1) * ((y ^ α) ^ (pathLossRatio d α - 1) / g (y ^ α))
          = α * ((y ^ (α - 1) * (y ^ α) ^ (pathLossRatio d α - 1)) / g (y ^ α)) := by ring
      _ = α * (y ^ (d - 1) / g (y ^ α)) := by rw [rpow_sub_one_natCast_eq hα hy]
  rw [hleft] at hchg
  calc
    ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / g (y ^ α)
        = α⁻¹ * (α * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / g (y ^ α)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
    _ = α⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (pathLossRatio d α - 1) / g u := by rw [hchg]

/-- First-moment Euclidean radial power-law integral on `ℝ^d` (`d ≥ 1`, `d < α`, `c > 0`):
`∫ x : ℝ^d, (c * ‖x‖^α + 1)⁻¹ = c_d * c^{-δ} * C(δ)`. -/
public theorem integral_inv_norm_rpow_add (d : ℕ) [NeZero d] {α c : ℝ}
    (hdα : (d : ℝ) < α) (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (c * ‖x‖ ^ α + 1)⁻¹) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), (c * ‖x‖ ^ α + 1)⁻¹ =
        unitBallVolume d * c ^ (-(pathLossRatio d α)) * sincFactor (pathLossRatio d α) := by
  have := nontrivial_euclideanSpace_of_neZero d
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < pathLossRatio d α := pathLossRatio_pos d hα
  have hδ1 : pathLossRatio d α < 1 := pathLossRatio_lt_one d hdα
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (pathLossRatio d α - 1) / (u + c⁻¹)) (Ioi 0) :=
    TauCeti.integrableOn_rpow_div_add (pathLossRatio d α) c⁻¹ hδ0 hδ1 (inv_pos.mpr hc)
  have hint_y : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) • (c * y ^ α + 1)⁻¹) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_radial_rpow_of_u hα hint_u).const_mul c⁻¹)
      (fun y _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul]
    field_simp [hc.ne']
  have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (c * ‖x‖ ^ α + 1)⁻¹) :=
    (integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun r : ℝ ↦ (c * r ^ α + 1)⁻¹)).mpr (by simpa [finrank_euclideanSpace_fin] using hint_y)
  refine ⟨hint_x, ?_⟩
  have hhaar := integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := fun r : ℝ ↦ (c * r ^ α + 1)⁻¹)
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← unitBallVolume_def] at hhaar
  rw [hhaar]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * (c * y ^ α + 1)⁻¹ =
      c⁻¹ * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (y ^ α + c⁻¹) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    field_simp [hc.ne']
  have hmel := TauCeti.integral_rpow_div_add (pathLossRatio d α) c⁻¹ hδ0 hδ1 (inv_pos.mpr hc)
  rw [hrad, integral_radial_rpow_of_u hα (fun u ↦ u + c⁻¹), hmel,
    sincFactor_eq_pi_mul_div_sin hδ0 hδ1, Real.inv_rpow hc.le, Real.rpow_sub hc, Real.rpow_one,
    Real.rpow_neg hc.le]
  have hpi : Real.pi / Real.sin (Real.pi * pathLossRatio d α) =
      (Real.pi * pathLossRatio d α / Real.sin (Real.pi * pathLossRatio d α)) /
        pathLossRatio d α := by
    field_simp [hδ0.ne']
  rw [hpi, pathLossRatio_def]
  field_simp [hc.ne', hd0.ne', hα.ne']

private lemma integral_rpow_div_add_sq {s a : ℝ} (hs : 0 < s) (hs1 : s < 1) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) / (x + a) ^ 2) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + a) ^ 2 =
        (1 - s) * a ^ (s - 2) * (Real.pi / Real.sin (Real.pi * s)) := by
  have hb : 0 < 2 - s := by linarith
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) / (x + a) ^ 2) (Ioi 0) := by
    have h1 := (TauCeti.integrableOn_rpow_div_add s a hs hs1 ha).const_mul a⁻¹
    refine h1.mono' ?_ ?_
    · refine ((Measurable.pow_const measurable_id _).div
        ((measurable_id.add measurable_const).pow_const 2)).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have hx0 : 0 ≤ x ^ (s - 1) := Real.rpow_nonneg hx.le _
      have hxa : 0 < x + a := add_pos hx ha
      change ‖x ^ (s - 1) / (x + a) ^ 2‖ ≤ a⁻¹ * (x ^ (s - 1) / (x + a))
      rw [Real.norm_of_nonneg (div_nonneg hx0 (sq_nonneg _)), div_eq_mul_inv, sq, mul_inv,
        ← mul_assoc, div_eq_mul_inv, mul_comm (x ^ (s - 1) * (x + a)⁻¹) (x + a)⁻¹]
      refine mul_le_mul_of_nonneg_right (inv_anti₀ ha (le_add_of_nonneg_left hx.le)) ?_
      exact mul_nonneg hx0 (inv_nonneg.mpr hxa.le)
  refine ⟨hint, ?_⟩
  have hbase : ∫ u in Ioi (0 : ℝ), u ^ (s - 1) / (u + 1) ^ 2 =
      (1 - s) * (Real.pi / Real.sin (Real.pi * s)) := by
    have hbeta := TauCeti.integral_rpow_mul_one_add_rpow hs hb
    have hcongr : EqOn (fun u : ℝ ↦ u ^ (s - 1) * (1 + u) ^ (-(s + (2 - s))))
        (fun u : ℝ ↦ u ^ (s - 1) / (u + 1) ^ 2) (Ioi 0) := by
      intro u (hu : 0 < u)
      dsimp only
      have hp : -(s + (2 - s)) = -(2 : ℝ) := by ring
      rw [hp, Real.rpow_neg (by linarith), Real.rpow_two, div_eq_mul_inv, add_comm 1 u]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at hbeta
    have hsimp : beta s (2 - s) = (1 - s) * beta s (1 - s) := by
      have hcomm1 : beta s (2 - s) = beta (2 - s) s := ProbabilityTheory.beta_comm s (2 - s)
      have hstep : beta (2 - s) s = (1 - s) / 1 * beta (1 - s) s := by
        simpa [show (1 - s) + 1 = 2 - s by ring, show (1 - s) + s = 1 by ring] using
          ProbabilityTheory.beta_add_one_left (a := 1 - s) (b := s) (by linarith) (by linarith)
      rw [hcomm1, hstep, div_one, ProbabilityTheory.beta_comm (1 - s) s]
    rw [hsimp, ProbabilityTheory.beta, show s + (1 - s) = 1 by ring, Real.Gamma_one, div_one,
      Real.Gamma_mul_Gamma_one_sub] at hbeta
    exact hbeta
  have h := integral_comp_mul_left_Ioi (fun x : ℝ ↦ x ^ (s - 1) / (x + a) ^ 2) 0 ha
  rw [mul_zero, smul_eq_mul] at h
  have hscaled : ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + a) ^ 2 =
      a * ∫ x in Ioi (0 : ℝ), (a * x) ^ (s - 1) / (a * x + a) ^ 2 := by
    calc
      ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + a) ^ 2
          = a * (a⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + a) ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
      _ = a * ∫ x in Ioi (0 : ℝ), (a * x) ^ (s - 1) / (a * x + a) ^ 2 := by rw [← h]
  have hs2 : a ^ (s - 2) = a * a ^ (s - 1) * (a ^ 2)⁻¹ := by
    rw [show s - 2 = s - 1 - 1 by ring, Real.rpow_sub_one ha.ne']
    field_simp [ha.ne']
  rw [hscaled]
  calc
    a * ∫ x in Ioi (0 : ℝ), (a * x) ^ (s - 1) / (a * x + a) ^ 2
        = a * (a ^ (s - 1) * (a ^ 2)⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + 1) ^ 2) := by
          congr 1
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
          rw [Real.mul_rpow ha.le hx.le]
          field_simp [ha.ne']
    _ = a ^ (s - 2) * ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (x + 1) ^ 2 := by
          rw [hs2]; ring
    _ = (1 - s) * a ^ (s - 2) * (Real.pi / Real.sin (Real.pi * s)) := by
          rw [hbase]; ring

/-- Second-moment Euclidean radial power-law integral on `ℝ^d` (`d ≥ 1`, `d < α`, `c > 0`):
`∫ x : ℝ^d, (c * ‖x‖^α + 1)⁻¹ ^ 2 = c_d * (1 - δ) * c^{-δ} * C(δ)`. -/
public theorem integral_inv_sq_norm_rpow_add (d : ℕ) [NeZero d] {α c : ℝ}
    (hdα : (d : ℝ) < α) (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ((c * ‖x‖ ^ α + 1)⁻¹) ^ 2) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ((c * ‖x‖ ^ α + 1)⁻¹) ^ 2 =
        unitBallVolume d * (1 - pathLossRatio d α) * c ^ (-(pathLossRatio d α)) *
          sincFactor (pathLossRatio d α) := by
  have := nontrivial_euclideanSpace_of_neZero d
  have hα : 0 < α := (Nat.cast_nonneg d).trans_lt hdα
  have hδ0 : 0 < pathLossRatio d α := pathLossRatio_pos d hα
  have hδ1 : pathLossRatio d α < 1 := pathLossRatio_lt_one d hdα
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨hint_u, hval_u⟩ := integral_rpow_div_add_sq hδ0 hδ1 (inv_pos.mpr hc)
  have hint_y : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) • ((c * y ^ α + 1)⁻¹) ^ 2) (Ioi 0) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_radial_rpow_of_u hα hint_u).const_mul (c ^ 2)⁻¹)
      (fun y _ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul]
    field_simp [hc.ne']
  have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ((c * ‖x‖ ^ α + 1)⁻¹) ^ 2) :=
    (integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun r : ℝ ↦ ((c * r ^ α + 1)⁻¹) ^ 2)).mpr
        (by simpa [finrank_euclideanSpace_fin] using hint_y)
  refine ⟨hint_x, ?_⟩
  have hhaar := integral_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (f := fun r : ℝ ↦ ((c * r ^ α + 1)⁻¹) ^ 2)
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← unitBallVolume_def] at hhaar
  rw [hhaar]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) * ((c * y ^ α + 1)⁻¹) ^ 2 =
      (c ^ 2)⁻¹ * ∫ y in Ioi (0 : ℝ), y ^ (d - 1) / (y ^ α + c⁻¹) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    field_simp [hc.ne']
  rw [hrad, integral_radial_rpow_of_u hα (fun u ↦ (u + c⁻¹) ^ 2), hval_u,
    sincFactor_eq_pi_mul_div_sin hδ0 hδ1, Real.inv_rpow hc.le, Real.rpow_sub hc, Real.rpow_two,
    Real.rpow_neg hc.le]
  have hpi : Real.pi / Real.sin (Real.pi * pathLossRatio d α) =
      (Real.pi * pathLossRatio d α / Real.sin (Real.pi * pathLossRatio d α)) /
        pathLossRatio d α := by
    field_simp [hδ0.ne']
  rw [hpi, pathLossRatio_def]
  field_simp [hc.ne', hd0.ne', hα.ne']

/-- Divergence of the `ℝ≥0∞` spatial integral `∫⁻ x : ℝ^d, ENNReal.ofReal (c * ‖x‖^{-α}) = ∞`
when `d ≥ 1` and `c > 0` (used for `D(1) = ∞` via `lintegral_inv_tprodPts`). -/
public theorem lintegral_inv_norm_rpow_eq_top (d : ℕ) [NeZero d] (α : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (c * ‖x‖ ^ (-α)) = ∞ := by
  have := nontrivial_euclideanSpace_of_neZero d
  by_contra hne
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ c * ‖x‖ ^ (-α) :=
    measurable_const.mul (continuous_norm.measurable.pow_const (-α))
  have hnn : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ c * ‖x‖ ^ (-α) := fun x ↦
    mul_nonneg hc.le (Real.rpow_nonneg (norm_nonneg x) _)
  have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ c * ‖x‖ ^ (-α)) := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simpa [Real.eNorm_eq_ofReal (hnn _)] using lt_top_iff_ne_top.mpr hne
  have hint_rad : IntegrableOn (fun y : ℝ ↦ y ^ (d - 1) * (c * y ^ (-α))) (Ioi 0) := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := fun r : ℝ ↦ c * r ^ (-α))] at hint_x
    simpa [finrank_euclideanSpace_fin, smul_eq_mul] using hint_x
  have h1 : IntegrableOn (fun y : ℝ ↦ y ^ ((d : ℝ) - 1 - α)) (Ioi 0) := by
    have hdiv := hint_rad.const_mul c⁻¹
    refine IntegrableOn.congr_fun hdiv (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    have hpow : y ^ ((d : ℝ) - 1 - α) = y ^ (d - 1) * y ^ (-α) := by
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_pred (Nat.pos_of_ne_zero (NeZero.ne d))]
      rw [← Real.rpow_natCast y (d - 1), ← Real.rpow_add hy, hd1]
      ring_nf
    rw [hpow]
    field_simp [hc.ne']
  exact not_integrableOn_Ioi_rpow ((d : ℝ) - 1 - α) h1

end Papers.arxiv_1304_1851

