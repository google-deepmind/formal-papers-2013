module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, "From Discrete Time Quantum
   Walk to Continuous Time Quantum Walk in Limit Distribution", arXiv:1307.3384 (v1),
   https://arxiv.org/abs/1307.3384v1, DOI: https://doi.org/10.1166/jctn.2013.3097. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Appendix A: Classical Stochastic Processes, Random Walks, and Central Limit Theorems

Formalization of Appendix A ("Classical stochastic process") of Yutaka Shikano, "From Discrete
Time Quantum Walk to Continuous Time Quantum Walk in Limit Distribution" (`arXiv:1307.3384v1`,
standard Lean axioms only).

## Main declarations

* `Papers.arxiv_1307_3384.IsOneDimRWLaw`, `Papers.arxiv_1307_3384.rwSum`,
  `Papers.arxiv_1307_3384.rwSumZ`: 1D random walk Chapman–Kolmogorov transition recursion on `ℤ`
  and partial sums of i.i.d. `±1` increments, with realization (`rwSum_map_succ`,
  `isOneDimRWLaw_rwSumZ`) and non-vacuity (`exists_oneDimRW_space`).
* `Papers.arxiv_1307_3384.tendstoInMeasure_implies_tendstoInDistribution`,
  `Papers.arxiv_1307_3384.weakConvergence_not_implies_tendstoInMeasure`: implication from
  convergence in probability to weak convergence in distribution, and Rademacher counterexample
  refuting the converse equivalence.
* `Papers.arxiv_1307_3384.integral_bernoulliSum`,
  `Papers.arxiv_1307_3384.variance_bernoulliSum`,
  `Papers.arxiv_1307_3384.bernoulli_central_limit`: mean, variance, and de Moivre–Laplace CLT
  for i.i.d. `{0, 1}` Bernoulli partial sums.
* `Papers.arxiv_1307_3384.integral_rwSum`, `Papers.arxiv_1307_3384.variance_rwSum`,
  `Papers.arxiv_1307_3384.rwSum_centered_div_sqrt_tendstoInDistribution`,
  `Papers.arxiv_1307_3384.rwSum_unbiased_div_sqrt_tendstoInDistribution`,
  `Papers.arxiv_1307_3384.not_tendstoInDistribution_rwSum_div_sqrt_of_ne_half`: mean, variance,
  repaired centered CLT, unbiased `p = 1 / 2` CLT, and refutation of the uncentered `p ≠ 1 / 2`
  limit claim.

## Source correspondence

* `shikano3.tex`, Appendix A (`shikano3.tex:843-954`):
  * Definition A.1 (Stochastic process, Equation (74), `shikano3.tex:845-852`): `X : ℕ → Ω → E`.
  * Definition A.2 (Time- and space-homogeneous 1D random walk, Equation (75),
    `shikano3.tex:855-863`): `IsOneDimRWLaw`, `rwSum`, `rwSumZ`, `rwSum_map_succ`,
    `isOneDimRWLaw_rwSumZ`, `exists_oneDimRW_space`.
  * Definition A.3 (Weak convergence, Equations (76)–(78), `shikano3.tex:868-884`):
    `tendstoInMeasure_implies_tendstoInDistribution`,
    `weakConvergence_not_implies_tendstoInMeasure`, `not_tendsto_strict_rademacher`.
  * Theorem A.1 (Equations (79)–(83), `shikano3.tex:887-909`):
    `integral_bernoulliSum`, `variance_bernoulliSum`, `bernoulli_central_limit`.
  * Corollary A.2 (Equations (86)–(89), `shikano3.tex:934-954`): `integral_rwSum`,
    `variance_rwSum`, `rwSum_centered_div_sqrt_tendstoInDistribution`,
    `rwSum_unbiased_div_sqrt_tendstoInDistribution`,
    `not_tendstoInDistribution_rwSum_div_sqrt_of_ne_half`.

## Formalization notes

* Definition A.3, Equations (77)–(78) (`shikano3.tex:868-884`): the source manuscript defines weak
  convergence `X_n ⇒ Y` as convergence in probability `Pr[|X_n - Y| > ε] → 0` (Equation (77)),
  whereas Equation (78) uses weak convergence of pushforward probability measures
  (`TendstoInDistribution`). Convergence in probability implies convergence in distribution
  (`tendstoInMeasure_implies_tendstoInDistribution`), but the converse is false
  (`weakConvergence_not_implies_tendstoInMeasure`, `not_tendsto_strict_rademacher`).
* Corollary A.2, Equation (86) (`shikano3.tex:934-943`): Corollary A.2 omits the drift
  centering `- t (2p - 1)` in Equation (86), claiming `X_t / √t ⇒ N(2p - 1, 4p(1 - p))`. This fails
  for every `p ≠ 1 / 2` (`not_tendstoInDistribution_rwSum_div_sqrt_of_ne_half`); the sharp repair
  is `(X_t - t (2p - 1)) / √t ⇒ N(0, 4p(1 - p))`
  (`rwSum_centered_div_sqrt_tendstoInDistribution`), while at `p = 1 / 2` the uncentered claim
  (Equation (87)) holds (`rwSum_unbiased_div_sqrt_tendstoInDistribution`).
* Minor source typos: Definition A.2 (`shikano3.tex:857`) calls `X_t` i.i.d. rather than its
  increments `W_k`; Theorem A.1, Equation (79) (`shikano3.tex:893`) prints `\Pr[Y_n = 1] = 1 - p`
  instead of `\Pr[Y_n = 0] = 1 - p`; Theorem A.1, Equation (81) (`shikano3.tex:902`) writes
  `\Pr[N(\mu,\nu) = x]` for the Gaussian density (`gaussianPDFReal`); Corollary A.2 proof,
  Equation (89) (`shikano3.tex:951`) omits outer parentheses around the summand
  `[p + (1 - p)] - (2p - 1)^2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_1307_3384

/-! ### One-Dimensional Random Walk Law and I.I.D. Realization -/

/-- A discrete-time `ℤ`-valued process `X` satisfies the one-dimensional homogeneous random walk
law with right-jump parameter `p` if it starts at `0` almost surely and obeys the one-step
transition identity `P(X_{t+1} = x) = p P(X_t = x - 1) + (1 - p) P(X_t = x + 1)`. -/
def IsOneDimRWLaw {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval)
    (X : ℕ → Ω → ℤ) (P : Measure Ω) : Prop :=
  (∀ t x, (P.map (X (t + 1))).real {x} =
    (p : ℝ) * (P.map (X t)).real {x - 1} +
      (1 - (p : ℝ)) * (P.map (X t)).real {x + 1}) ∧
  (∀ x, (P.map (X 0)).real {x} = if x = 0 then 1 else 0)

/-- Unfolding formula for `IsOneDimRWLaw`. -/
theorem isOneDimRWLaw_def {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval)
    (X : ℕ → Ω → ℤ) (P : Measure Ω) :
    IsOneDimRWLaw p X P =
      ((∀ t x, (P.map (X (t + 1))).real {x} =
        (p : ℝ) * (P.map (X t)).real {x - 1} +
          (1 - (p : ℝ)) * (P.map (X t)).real {x + 1}) ∧
      (∀ x, (P.map (X 0)).real {x} = if x = 0 then 1 else 0)) := by
  rfl

/-- Characterization of `IsOneDimRWLaw` by its transition step and initial distribution. -/
theorem isOneDimRWLaw_iff {Ω : Type*} [MeasurableSpace Ω] {p : unitInterval}
    {X : ℕ → Ω → ℤ} {P : Measure Ω} :
    IsOneDimRWLaw p X P ↔
      (∀ t x, (P.map (X (t + 1))).real {x} =
        (p : ℝ) * (P.map (X t)).real {x - 1} +
          (1 - (p : ℝ)) * (P.map (X t)).real {x + 1}) ∧
      (∀ x, (P.map (X 0)).real {x} = if x = 0 then 1 else 0) := by
  rfl

/-- Transition identity of a process satisfying `IsOneDimRWLaw`. -/
theorem IsOneDimRWLaw.step {Ω : Type*} [MeasurableSpace Ω] {p : unitInterval}
    {X : ℕ → Ω → ℤ} {P : Measure Ω} (h : IsOneDimRWLaw p X P) (t : ℕ) (x : ℤ) :
    (P.map (X (t + 1))).real {x} =
      (p : ℝ) * (P.map (X t)).real {x - 1} +
        (1 - (p : ℝ)) * (P.map (X t)).real {x + 1} :=
  h.1 t x

/-- Initial distribution of a process satisfying `IsOneDimRWLaw`. -/
theorem IsOneDimRWLaw.init {Ω : Type*} [MeasurableSpace Ω] {p : unitInterval}
    {X : ℕ → Ω → ℤ} {P : Measure Ω} (h : IsOneDimRWLaw p X P) (x : ℤ) :
    (P.map (X 0)).real {x} = if x = 0 then 1 else 0 :=
  h.2 x

/-- Real-valued `t`-step partial sum of random increments `W`. -/
def rwSum {Ω : Type*} (W : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range t, W k ω

/-- Unfolding formula for `rwSum`. -/
theorem rwSum_def {Ω : Type*} (W : ℕ → Ω → ℝ) :
    rwSum W = fun t ω ↦ ∑ k ∈ Finset.range t, W k ω := by
  rfl

/-- Evaluation formula for `rwSum`. -/
@[simp]
theorem rwSum_apply {Ω : Type*} (W : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    rwSum W t ω = ∑ k ∈ Finset.range t, W k ω := by
  rfl

/-- At time `0`, `rwSum W 0 ω = 0`. -/
theorem rwSum_zero {Ω : Type*} (W : ℕ → Ω → ℝ) (ω : Ω) : rwSum W 0 ω = 0 := by
  simp

/-- One-step recurrence for `rwSum`. -/
theorem rwSum_succ {Ω : Type*} (W : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    rwSum W (t + 1) ω = rwSum W t ω + W t ω := by
  simp [Finset.sum_range_succ]

/-- Integer-valued `t`-step partial sum of random increments `W`. -/
def rwSumZ {Ω : Type*} (W : ℕ → Ω → ℤ) (t : ℕ) (ω : Ω) : ℤ :=
  ∑ k ∈ Finset.range t, W k ω

/-- Unfolding formula for `rwSumZ`. -/
theorem rwSumZ_def {Ω : Type*} (W : ℕ → Ω → ℤ) :
    rwSumZ W = fun t ω ↦ ∑ k ∈ Finset.range t, W k ω := by
  rfl

/-- Evaluation formula for `rwSumZ`. -/
@[simp]
theorem rwSumZ_apply {Ω : Type*} (W : ℕ → Ω → ℤ) (t : ℕ) (ω : Ω) :
    rwSumZ W t ω = ∑ k ∈ Finset.range t, W k ω := by
  rfl

/-- At time `0`, `rwSumZ W 0 ω = 0`. -/
theorem rwSumZ_zero {Ω : Type*} (W : ℕ → Ω → ℤ) (ω : Ω) : rwSumZ W 0 ω = 0 := by
  simp

/-- One-step recurrence for `rwSumZ`. -/
theorem rwSumZ_succ {Ω : Type*} (W : ℕ → Ω → ℤ) (t : ℕ) (ω : Ω) :
    rwSumZ W (t + 1) ω = rwSumZ W t ω + W t ω := by
  simp [Finset.sum_range_succ]

private theorem sum_map_zero_real {Ω M : Type*} [MeasurableSpace Ω] [AddCommGroup M]
    [DecidableEq M] [MeasurableSpace M] [MeasurableSingletonClass M] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : ℕ → Ω → M) (x : M) :
    (P.map (fun ω ↦ ∑ k ∈ Finset.range 0, W k ω)).real {x} = if x = 0 then 1 else 0 := by
  simp only [Finset.range_zero, Finset.sum_empty, Measure.map_const, measure_univ, one_smul,
    measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply, eq_comm]
  split_ifs <;> simp

private theorem sum_map_succ_real {Ω M : Type*} [MeasurableSpace Ω] [AddCommGroup M] [One M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [MeasurableAdd₂ M] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {W : ℕ → Ω → M} (hindep : iIndepFun W P)
    (hW : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : M) (-1) p) P) (t : ℕ) (x : M) :
    (P.map (fun ω ↦ ∑ k ∈ Finset.range (t + 1), W k ω)).real {x} =
      (p : ℝ) * (P.map (fun ω ↦ ∑ k ∈ Finset.range t, W k ω)).real {x - 1} +
        (1 - (p : ℝ)) * (P.map (fun ω ↦ ∑ k ∈ Finset.range t, W k ω)).real {x + 1} := by
  let S : Ω → M := ∑ k ∈ Finset.range t, W k
  have hS_fun : S = fun ω ↦ ∑ k ∈ Finset.range t, W k ω := by
    ext ω; simp [S]
  have hS_meas : AEMeasurable S P :=
    Finset.aemeasurable_sum (Finset.range t) fun k _ ↦ (hW k).aemeasurable
  have hS_law : HasLaw S (P.map S) P := hasLaw_map hS_meas
  have hSW_ind : IndepFun S (W t) P :=
    hindep.indepFun_sum_range_succ₀ (fun k ↦ (hW k).aemeasurable) t
  have h_add : HasLaw (fun ω ↦ S ω + W t ω)
      ((P.map S) ∗ (bernoulliMeasure (1 : M) (-1) p)) P :=
    hSW_ind.hasLaw_fun_add hS_law (hW t)
  have hsum_eq : (fun ω ↦ ∑ k ∈ Finset.range (t + 1), W k ω) = fun ω ↦ S ω + W t ω := by
    ext ω; simp [S, Finset.sum_range_succ]
  have : IsProbabilityMeasure (P.map S) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hS_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hsmul : ∀ (c : ℝ≥0) (μ ν : Measure M), [SFinite ν] → (c • μ) ∗ ν = (c : ℝ≥0∞) • (μ ∗ ν) :=
    fun c μ ν _ ↦ Measure.conv_smul_left μ ν (c : ℝ≥0∞)
  have h_conv : (P.map S) ∗ (bernoulliMeasure (1 : M) (-1) p) =
      (unitInterval.toNNReal p : ℝ≥0∞) • ((P.map S).map (fun y ↦ (1 : M) + y)) +
        (unitInterval.toNNReal (σ p) : ℝ≥0∞) • ((P.map S).map (fun y ↦ (-1 : M) + y)) := by
    rw [Measure.conv_comm, bernoulliMeasure_def, Measure.add_conv,
      hsmul, hsmul, Measure.dirac_conv, Measure.dirac_conv]
  have h_map_eval : P.map (fun ω ↦ ∑ k ∈ Finset.range (t + 1), W k ω) {x} =
      (unitInterval.toNNReal p : ℝ≥0∞) * (P.map S) {x - 1} +
        (unitInterval.toNNReal (σ p) : ℝ≥0∞) * (P.map S) {x + 1} := by
    rw [hsum_eq, h_add.map_eq, h_conv, add_apply, smul_apply, smul_apply,
      Measure.map_apply (measurable_const_add 1) (measurableSet_singleton x),
      Measure.map_apply (measurable_const_add (-1)) (measurableSet_singleton x),
      smul_eq_mul, smul_eq_mul]
    congr 2
    · congr 1; ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
    · congr 1; ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
  rw [measureReal_def, h_map_eval, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, ← hS_fun]
  rfl

/-- At time `0`, the real-valued random walk sum `rwSum W 0` is concentrated at `0`. -/
theorem rwSum_map_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℝ) (x : ℝ) :
    (P.map (rwSum W 0)).real {x} = if x = 0 then 1 else 0 := by
  simpa [rwSum_def] using sum_map_zero_real (P := P) W x

/-- Real-valued partial sums of i.i.d. `±1` Bernoulli steps satisfy the 1D random walk
transition identity. -/
theorem rwSum_map_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : unitInterval} {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P) (t : ℕ) (x : ℝ) :
    (P.map (rwSum W (t + 1))).real {x} =
      (p : ℝ) * (P.map (rwSum W t)).real {x - 1} +
        (1 - (p : ℝ)) * (P.map (rwSum W t)).real {x + 1} := by
  simpa [rwSum_def] using sum_map_succ_real (P := P) hindep hW t x

/-- Integer-valued partial sums of i.i.d. `±1` Bernoulli steps satisfy `IsOneDimRWLaw`. -/
theorem isOneDimRWLaw_rwSumZ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {WZ : ℕ → Ω → ℤ} (hindep : iIndepFun WZ P)
    (hW : ∀ k, HasLaw (WZ k) (bernoulliMeasure (1 : ℤ) (-1) p) P) :
    IsOneDimRWLaw p (rwSumZ WZ) P :=
  ⟨fun t x ↦ by simpa [rwSumZ_def] using sum_map_succ_real (P := P) hindep hW t x,
    fun x ↦ by simpa [rwSumZ_def] using sum_map_zero_real (P := P) WZ x⟩

/-- Canonical infinite-product realization of i.i.d. real `±1` random walk increments. -/
theorem iIndepFun_eval_infinitePi_bernoulli (p : unitInterval) :
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℝ) (-1) p) ∧
      iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k)
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℝ) (-1) p) ∧
      ∀ k, HasLaw (fun ω : ℕ → ℝ ↦ ω k) (bernoulliMeasure (1 : ℝ) (-1) p)
        (Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure (1 : ℝ) (-1) p) := by
  let μs : ℕ → Measure ℝ := fun _ ↦ bernoulliMeasure (1 : ℝ) (-1) p
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ ω k) (Measure.infinitePi μs) :=
    iIndepFun_infinitePi (Ω := fun _ : ℕ ↦ ℝ) (P := μs) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  refine ⟨inferInstance, hind, fun k ↦ ?_⟩
  exact ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval μs k⟩

/-- Non-vacuity witness for `IsOneDimRWLaw` and real i.i.d. `±1` increments simultaneously. -/
theorem exists_oneDimRW_space (p : unitInterval) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W : ℕ → Ω → ℝ) (X : ℕ → Ω → ℤ),
      iIndepFun W P ∧
      (∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P) ∧
      IsOneDimRWLaw p X P ∧
      ∀ t ω, (X t ω : ℝ) = rwSum W t ω := by
  let μ : Measure ℤ := bernoulliMeasure (1 : ℤ) (-1) p
  let μs : ℕ → Measure ℤ := fun _ ↦ μ
  let P : Measure (ℕ → ℤ) := Measure.infinitePi μs
  let WZ : ℕ → (ℕ → ℤ) → ℤ := fun k ω ↦ ω k
  let W : ℕ → (ℕ → ℤ) → ℝ := fun k ω ↦ (ω k : ℝ)
  have hindZ : iIndepFun WZ P :=
    iIndepFun_infinitePi (Ω := fun _ : ℕ ↦ ℤ) (P := μs) (X := fun _ z ↦ z)
      (fun _ ↦ measurable_id)
  have hWZ : ∀ k, HasLaw (WZ k) μ P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval μs k⟩
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
  have hindR : iIndepFun W P := hindZ.comp (fun _ z ↦ (z : ℝ)) (fun _ ↦ hcast)
  have hWR : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P := fun k ↦ by
    have hlaw : HasLaw (Int.cast ∘ WZ k) (μ.map Int.cast) P :=
      (hasLaw_map hcast.aemeasurable).comp (hWZ k)
    simpa [W, WZ, Function.comp_def, μ, map_bernoulliMeasure' _ _ hcast] using hlaw
  refine ⟨ℕ → ℤ, inferInstance, P, inferInstance, W, rwSumZ WZ, hindR, hWR,
    isOneDimRWLaw_rwSumZ hindZ hWZ, fun t ω ↦ by simp [rwSumZ, rwSum, W, WZ]⟩

/-! ### Weak Convergence versus Convergence in Probability -/

/-- Convergence in probability (`TendstoInMeasure`) implies convergence in distribution
(`TendstoInDistribution`). -/
theorem tendstoInMeasure_implies_tendstoInDistribution {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [PseudoEMetricSpace E] [BorelSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : Ω → E}
    (h : TendstoInMeasure P X atTop Y) (hX : ∀ n, AEMeasurable (X n) P) :
    TendstoInDistribution X atTop Y (fun _ ↦ P) P :=
  h.tendstoInDistribution hX

private theorem rademacher_alternating_map_eq (n : ℕ) :
    TauCeti.Probability.rademacherMeasure.map (fun ω : ℝ ↦ (-1 : ℝ) ^ n * ω) =
      TauCeti.Probability.rademacherMeasure := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [show (fun ω : ℝ ↦ (-1 : ℝ) ^ n * ω) = id from funext fun ω ↦ by simp [hn.neg_one_pow],
      Measure.map_id]
  · rw [show (fun ω : ℝ ↦ (-1 : ℝ) ^ n * ω) = fun ω ↦ -ω from
      funext fun ω ↦ by simp [hn.neg_one_pow], TauCeti.Probability.rademacherMeasure_map_neg]

private theorem rademacherMeasure_pair_eq_one :
    TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ) = 1 := by
  rw [show ({(-1 : ℝ), 1} : Set ℝ) = {-1} ∪ {1} by ext x; simp [or_comm],
    measure_union (Set.disjoint_singleton.mpr (by norm_num)) (measurableSet_singleton 1),
    TauCeti.Probability.rademacherMeasure_singleton,
    TauCeti.Probability.rademacherMeasure_singleton]
  simp [ENNReal.inv_two_add_inv_two]

private lemma rademacher_odd_strict_measure_one (k : ℕ) :
    TauCeti.Probability.rademacherMeasure
      {ω : ℝ | (1 : ℝ) < |(-1 : ℝ) ^ (2 * k + 1) * ω - ω|} = 1 := by
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
  have hsub_set : ({(-1 : ℝ), 1} : Set ℝ) ⊆
      {ω : ℝ | (1 : ℝ) < |(-1 : ℝ) ^ (2 * k + 1) * ω - ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hω ⊢
    rcases hω with rfl | rfl <;> norm_num [hpow]
  exact le_antisymm (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)
    (rademacherMeasure_pair_eq_one.symm.trans_le (measure_mono hsub_set))

/-- **Formalization note (Definition A.3, Equations (77)–(78))**: convergence in distribution
(`TendstoInDistribution`) does not imply convergence in probability (`TendstoInMeasure`). On the
Rademacher space, `X_n(ω) = (-1)^n ω` has the same law as `Y(ω) = ω` for every `n`, yet
`|X_{2k+1}(ω) - Y(ω)| = 2` almost surely. -/
theorem weakConvergence_not_implies_tendstoInMeasure :
    TendstoInDistribution (fun (n : ℕ) (ω : ℝ) ↦ (-1 : ℝ) ^ n * ω) atTop (fun ω : ℝ ↦ ω)
      (fun _ ↦ TauCeti.Probability.rademacherMeasure) TauCeti.Probability.rademacherMeasure ∧
    ¬ TendstoInMeasure TauCeti.Probability.rademacherMeasure
        (fun (n : ℕ) (ω : ℝ) ↦ (-1 : ℝ) ^ n * ω) atTop (fun ω : ℝ ↦ ω) := by
  refine ⟨⟨fun _ ↦ by fun_prop, by fun_prop, ?_⟩, ?_⟩
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    ext1; simp [rademacher_alternating_map_eq n]
  · intro htm
    have h1 := (tendstoInMeasure_iff_norm.mp htm) 1 zero_lt_one
    have hsub : Tendsto (fun k : ℕ ↦ TauCeti.Probability.rademacherMeasure
        {ω : ℝ | (1 : ℝ) ≤ ‖(-1 : ℝ) ^ (2 * k + 1) * ω - ω‖}) atTop (𝓝 0) :=
      h1.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
    have hconst : (fun k : ℕ ↦ TauCeti.Probability.rademacherMeasure
        {ω : ℝ | (1 : ℝ) ≤ ‖(-1 : ℝ) ^ (2 * k + 1) * ω - ω‖}) = fun _ ↦ 1 := by
      ext k
      have hsub_set : {ω : ℝ | (1 : ℝ) < |(-1 : ℝ) ^ (2 * k + 1) * ω - ω|} ⊆
          {ω : ℝ | (1 : ℝ) ≤ ‖(-1 : ℝ) ^ (2 * k + 1) * ω - ω‖} :=
        fun _ hω ↦ hω.le.trans_eq (Real.norm_eq_abs _).symm
      exact le_antisymm (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)
        ((rademacher_odd_strict_measure_one k).symm.trans_le (measure_mono hsub_set))
    rw [hconst] at hsub
    exact one_ne_zero (tendsto_const_nhds_iff.mp hsub)

/-- Strict-inequality refutation matching `Pr[|X_n - Y| > ε] → 0` on the Rademacher witness. -/
theorem not_tendsto_strict_rademacher :
    ¬ ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦
      TauCeti.Probability.rademacherMeasure.real {ω : ℝ | ε < |(-1 : ℝ) ^ n * ω - ω|})
      atTop (𝓝 0) := by
  intro h
  have hsub : Tendsto (fun k : ℕ ↦ TauCeti.Probability.rademacherMeasure.real
      {ω : ℝ | (1 : ℝ) < |(-1 : ℝ) ^ (2 * k + 1) * ω - ω|}) atTop (𝓝 0) :=
    (h 1 zero_lt_one).comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hconst : (fun k : ℕ ↦ TauCeti.Probability.rademacherMeasure.real
      {ω : ℝ | (1 : ℝ) < |(-1 : ℝ) ^ (2 * k + 1) * ω - ω|}) = fun _ ↦ 1 := by
    ext k
    simp [measureReal_def, rademacher_odd_strict_measure_one k]
  rw [hconst] at hsub
  exact one_ne_zero (tendsto_const_nhds_iff.mp hsub)

/-! ### De Moivre–Laplace Central Limit Theorem -/

/-- Non-vacuity witness for i.i.d. `{0, 1}` Bernoulli random variables. -/
theorem exists_bernoulli_iid_space (p : unitInterval) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℝ),
      iIndepFun Y P ∧ ∀ k, HasLaw (Y k) (bernoulliMeasure (1 : ℝ) 0 p) P := by
  let μs : ℕ → Measure ℝ := fun _ ↦ bernoulliMeasure (1 : ℝ) 0 p
  refine ⟨ℕ → ℝ, inferInstance, Measure.infinitePi μs, inferInstance, fun k ω ↦ ω k,
    iIndepFun_infinitePi (Ω := fun _ : ℕ ↦ ℝ) (P := μs) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id),
    fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval μs k⟩⟩

private lemma memLp_two_of_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b : ℝ} {p : unitInterval} {X : Ω → ℝ} (hX : HasLaw X (bernoulliMeasure a b p) P) :
    MemLp X 2 P :=
  hX.memLp ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (integrable_bernoulliMeasure a b p _))

/-- Expectation of the partial sum of `m` i.i.d. `{0, 1}` Bernoulli random variables. -/
theorem integral_bernoulliSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {Y : ℕ → Ω → ℝ}
    (hY : ∀ k, HasLaw (Y k) (bernoulliMeasure (1 : ℝ) 0 p) P) (m : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range m, Y k ω) ∂P = (m : ℝ) * (p : ℝ) := by
  have hint : ∀ k ∈ Finset.range m, Integrable (Y k) P := fun k _ ↦
    (hY k).integrable (integrable_bernoulliMeasure (1 : ℝ) 0 p _)
  rw [integral_finsetSum _ hint]
  simp only [Finset.sum_congr rfl fun k _ ↦
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hY k),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Variance of the partial sum of `m` i.i.d. `{0, 1}` Bernoulli random variables. -/
theorem variance_bernoulliSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ k, HasLaw (Y k) (bernoulliMeasure (1 : ℝ) 0 p) P) (m : ℕ) :
    Var[fun ω ↦ ∑ k ∈ Finset.range m, Y k ω; P] = (m : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hmem : ∀ k ∈ Finset.range m, MemLp (Y k) 2 P := fun k _ ↦
    memLp_two_of_hasLaw_bernoulli (hY k)
  have hsum_fn : (fun ω ↦ ∑ k ∈ Finset.range m, Y k ω) = ∑ k ∈ Finset.range m, Y k := by
    ext ω; simp
  rw [hsum_fn, IndepFun.variance_sum hmem (fun i _ j _ hij ↦ hindep.indepFun hij)]
  simp only [Finset.sum_congr rfl fun k _ ↦
    TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hY k), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- **De Moivre–Laplace central limit theorem**: the standardized sum of i.i.d. `{0, 1}`
Bernoulli random variables with `0 < p < 1` converges in distribution to `N(0, 1)`. -/
theorem bernoulli_central_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hY : ∀ k, HasLaw (Y k) (bernoulliMeasure (1 : ℝ) 0 p) P) :
    TendstoInDistribution
      (fun m ω ↦ ((∑ k ∈ Finset.range (m + 1), Y k ω) - (m + 1 : ℝ) * (p : ℝ)) /
        √((m + 1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
      atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  let v₀ : ℝ := (p : ℝ) * (1 - (p : ℝ))
  have hv₀_pos : 0 < v₀ := mul_pos hp0 (sub_pos.mpr hp1)
  have hμ₀ : ∫ ω, Y 0 ω ∂P = (p : ℝ) :=
    TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hY 0)
  have hv₀ : ∫ ω, (Y 0 ω - (p : ℝ)) ^ 2 ∂P = v₀ := by
    rw [← hμ₀, ← variance_eq_integral (hY 0).aemeasurable]
    exact TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hY 0)
  have hint3 : Integrable (fun ω ↦ |Y 0 ω - (p : ℝ)| ^ (2 + (1 : ℝ))) P :=
    (hY 0).integrable_comp (f := fun x : ℝ ↦ |x - (p : ℝ)| ^ (2 + (1 : ℝ)))
      (integrable_bernoulliMeasure (1 : ℝ) 0 p _)
  have hlyap : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) *
      v₀ ^ (-(2 + (1 : ℝ)) / 2) * ∫ ω, |Y 0 ω - (p : ℝ)| ^ (2 + (1 : ℝ)) ∂P)
      atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [neg_div, zero_mul] using (hpow.mul tendsto_const_nhds).mul tendsto_const_nhds
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub_of_lyapunov
    (Y := fun (_ : ℕ) ↦ Y) (m := fun n ↦ n + 1) (P := fun _ ↦ P) (P' := gaussianReal 0 1)
    (Z := id) (μ := fun _ ↦ (p : ℝ)) (v := fun _ ↦ v₀) (δ := 1)
    (fun n ↦ Nat.succ_pos n) one_pos
    (fun n ↦ hindep.restrict (Finset.range (n + 1)))
    (fun n j _ ↦ (hY j).identDistrib (hY 0))
    (fun _ ↦ hμ₀) (fun _ ↦ hv₀) (fun _ ↦ hv₀_pos) (fun _ ↦ hint3) hlyap HasLaw.id
  refine hclt.congr (fun m ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  dsimp only [v₀]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  simp_rw [div_eq_inv_mul, mul_assoc]

/-! ### 1D Random Walk CLT, Sharp Repair, and Uncentered Refutation -/

private lemma hasLaw_bernoulli_zero_one_of_pm_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {W : Ω → ℝ} (hW : HasLaw W (bernoulliMeasure (1 : ℝ) (-1) p) P) :
    HasLaw (fun ω ↦ (W ω + 1) / 2) (bernoulliMeasure (1 : ℝ) 0 p) P := by
  have hf : Measurable (fun x : ℝ ↦ (x + 1) / 2) := by fun_prop
  simpa [Function.comp_def, map_bernoulliMeasure' _ _ hf] using
    (hasLaw_map hf.aemeasurable).comp hW

private lemma rwSum_eq_two_mul_bernoulliSum {Ω : Type*} (W : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    rwSum W t ω = 2 * (∑ k ∈ Finset.range t, (W k ω + 1) / 2) - (t : ℝ) := by
  simp only [rwSum_apply, Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.range t, 2 * ((W k ω + 1) / 2) = W k ω + 1 := fun k _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, add_sub_cancel_right]

/-- Expectation of the `t`-step 1D random walk with i.i.d. `±1` increments. -/
theorem integral_rwSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : unitInterval} {W : ℕ → Ω → ℝ}
    (hW : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P) (t : ℕ) :
    ∫ ω, rwSum W t ω ∂P = (t : ℝ) * (2 * (p : ℝ) - 1) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (W k ω + 1) / 2
  have hY : ∀ k, HasLaw (Y k) (bernoulliMeasure (1 : ℝ) 0 p) P := fun k ↦
    hasLaw_bernoulli_zero_one_of_pm_one (hW k)
  have hint : Integrable (fun ω ↦ ∑ k ∈ Finset.range t, Y k ω) P :=
    integrable_finsetSum _ fun k _ ↦ (hY k).integrable (integrable_bernoulliMeasure _ _ _ _)
  have hrew : rwSum W t = fun ω ↦ 2 * (∑ k ∈ Finset.range t, Y k ω) - (t : ℝ) :=
    funext (rwSum_eq_two_mul_bernoulliSum W t)
  rw [hrew, integral_sub (hint.const_mul 2) (integrable_const _), integral_const_mul,
    integral_bernoulliSum hY t, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Variance of the `t`-step 1D random walk with i.i.d. `±1` increments. -/
theorem variance_rwSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : unitInterval} {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P) (t : ℕ) :
    Var[rwSum W t; P] = 4 * (t : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (W k ω + 1) / 2
  have hindY : iIndepFun Y P := hindep.comp (fun _ x ↦ (x + 1) / 2) (fun _ ↦ by fun_prop)
  have hY : ∀ k, HasLaw (Y k) (bernoulliMeasure (1 : ℝ) 0 p) P := fun k ↦
    hasLaw_bernoulli_zero_one_of_pm_one (hW k)
  have hS_meas : AEStronglyMeasurable (fun ω ↦ 2 * ∑ k ∈ Finset.range t, Y k ω) P :=
    ((Finset.aemeasurable_fun_sum (Finset.range t) fun k _ ↦
      (hY k).aemeasurable).const_mul 2).aestronglyMeasurable
  have hrew : rwSum W t = fun ω ↦ 2 * (∑ k ∈ Finset.range t, Y k ω) - (t : ℝ) :=
    funext (rwSum_eq_two_mul_bernoulliSum W t)
  rw [hrew, variance_sub_const hS_meas (t : ℝ), variance_const_mul,
    variance_bernoulliSum hindY hY t]
  ring

/-- **Repaired Corollary A.2**: for `0 < p < 1`, the centered and `√(t + 1)`-scaled 1D
random walk converges in distribution to `N(0, 4p(1 - p))`. -/
theorem rwSum_centered_div_sqrt_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P) :
    TendstoInDistribution
      (fun t ω ↦ (rwSum W (t + 1) ω - (t + 1 : ℝ) * (2 * (p : ℝ) - 1)) / √(t + 1 : ℝ))
      atTop id (fun _ ↦ P)
      (gaussianReal 0 (.mk (4 * (p : ℝ) * (1 - (p : ℝ)))
        (mul_nonneg (mul_nonneg zero_le_four p.2.1) (sub_nonneg.mpr p.2.2)))) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ (W k ω + 1) / 2
  have hindY : iIndepFun Y P := hindep.comp (fun _ x ↦ (x + 1) / 2) (fun _ ↦ by fun_prop)
  have hY : ∀ k, HasLaw (Y k) (bernoulliMeasure (1 : ℝ) 0 p) P := fun k ↦
    hasLaw_bernoulli_zero_one_of_pm_one (hW k)
  let σ₀ : ℝ := √(4 * (p : ℝ) * (1 - (p : ℝ)))
  have hclt := (bernoulli_central_limit hp0 hp1 hindY hY).continuous_comp
    (g := fun x : ℝ ↦ σ₀ * x) (continuous_const.mul continuous_id)
  have hvar_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hσ₀_eq : σ₀ = 2 * √((p : ℝ) * (1 - (p : ℝ))) := by
    dsimp only [σ₀]
    rw [mul_assoc, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq (by norm_num)]
  have h_ae : ∀ t : ℕ, (fun ω ↦ σ₀ * (((∑ k ∈ Finset.range (t + 1), Y k ω) -
      (t + 1 : ℝ) * (p : ℝ)) / √((t + 1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))))) =ᵐ[P]
      fun ω ↦ (rwSum W (t + 1) ω - (t + 1 : ℝ) * (2 * (p : ℝ) - 1)) / √(t + 1 : ℝ) := by
    intro t
    refine .of_forall fun ω ↦ ?_
    have hsqrt_t : √((t + 1 : ℝ) * (p : ℝ) * (1 - (p : ℝ))) =
        √(t + 1 : ℝ) * √((p : ℝ) * (1 - (p : ℝ))) := by
      rw [mul_assoc, Real.sqrt_mul (by positivity)]
    have hsqrt_p_ne : √((p : ℝ) * (1 - (p : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hvar_pos).ne'
    have hsum_W : rwSum W (t + 1) ω = 2 * (∑ k ∈ Finset.range (t + 1), Y k ω) - (t + 1 : ℝ) := by
      simpa [Y, Nat.cast_add, Nat.cast_one] using rwSum_eq_two_mul_bernoulliSum W (t + 1) ω
    dsimp only
    rw [hσ₀_eq, hsqrt_t, hsum_W]
    field_simp [hsqrt_p_ne]
    ring
  refine ⟨fun t ↦ (hclt.forall_aemeasurable t).congr (h_ae t), measurable_id.aemeasurable, ?_⟩
  have hmap_eq : (gaussianReal 0 1).map (fun x : ℝ ↦ σ₀ * x) =
      gaussianReal 0 (.mk (4 * (p : ℝ) * (1 - (p : ℝ)))
        (mul_nonneg (mul_nonneg zero_le_four p.2.1) (sub_nonneg.mpr p.2.2))) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext1
    exact Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_four p.2.1) (sub_nonneg.mpr p.2.2))
  have hlim : (⟨(gaussianReal 0 (.mk (4 * (p : ℝ) * (1 - (p : ℝ)))
      (mul_nonneg (mul_nonneg zero_le_four p.2.1) (sub_nonneg.mpr p.2.2)))).map id,
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map ((fun x : ℝ ↦ σ₀ * x) ∘ id), inferInstance⟩ :=
    Subtype.ext (by simp [Measure.map_id, hmap_eq])
  rw [hlim]
  exact hclt.tendsto.congr fun n ↦ Subtype.ext (Measure.map_congr (h_ae n))

/-- **Unbiased Corollary A.2 (Equation (87))**: when `p = 1 / 2`, the uncentered
`√(t + 1)`-scaled 1D random walk converges in distribution to `N(0, 1)`. -/
theorem rwSum_unbiased_div_sqrt_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} (hp : (p : ℝ) = 1 / 2)
    {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P) :
    TendstoInDistribution (fun t ω ↦ rwSum W (t + 1) ω / √(t + 1 : ℝ))
      atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
  have hp0 : 0 < (p : ℝ) := by linarith
  have hp1 : (p : ℝ) < 1 := by linarith
  have h := rwSum_centered_div_sqrt_tendstoInDistribution hp0 hp1 hindep hW
  have hv1 : (.mk (4 * (p : ℝ) * (1 - (p : ℝ)))
      (mul_nonneg (mul_nonneg zero_le_four p.2.1) (sub_nonneg.mpr p.2.2)) : ℝ≥0) = 1 := by
    ext1; simp [hp]; norm_num
  rw [hv1] at h
  refine h.congr (fun t ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  simp [hp]

private lemma exists_step_crossing {θ : ℕ → ℝ} (hmono : ∀ ⦃i j : ℕ⦄, i ≤ j → θ i ≤ θ j)
    (htop : Tendsto θ atTop atTop) {M : ℕ} {c : ℝ} (hc : θ M < c)
    (hstep : ∀ t, M ≤ t → θ (t + 1) - θ t < 1) :
    ∃ t, M < t ∧ c ≤ θ t ∧ θ t - c < 1 := by
  have hP : ∃ t, c ≤ θ t :=
    let ⟨t₀, ht₀⟩ := eventually_atTop.mp (htop.eventually_ge_atTop c); ⟨t₀, ht₀ t₀ le_rfl⟩
  let t : ℕ := Nat.find hP
  have ht_ge : c ≤ θ t := Nat.find_spec hP
  have ht_gt_M : M < t := by
    by_contra hle; exact hc.not_ge (ht_ge.trans (hmono (not_lt.mp hle)))
  have ht_pred_lt : θ (t - 1) < c :=
    not_le.mp (Nat.find_min hP (Nat.sub_lt (Nat.zero_lt_of_lt ht_gt_M) one_pos))
  have ht_step : θ t - θ (t - 1) < 1 := by
    simpa [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt ht_gt_M))] using
      hstep (t - 1) (Nat.le_sub_one_of_lt ht_gt_M)
  exact ⟨t, ht_gt_M, ht_ge, by linarith⟩

private lemma not_tendsto_cexp_sqrt_mul_I {a : ℝ} (ha : a ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun t : ℕ ↦ Complex.exp ((√(t + 1 : ℝ) * a : ℝ) * Complex.I))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let θ : ℕ → ℝ := fun t ↦ √(t + 1 : ℝ) * |a|
  have hθ_cos : Tendsto (fun t ↦ Real.cos (θ t)) atTop (𝓝 L.re) := by
    have hLre : Tendsto (fun t : ℕ ↦ (Complex.exp ((√(t + 1 : ℝ) * a : ℝ) * Complex.I)).re)
        atTop (𝓝 L.re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hL
    refine hLre.congr fun t ↦ ?_
    dsimp only [θ]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · rw [abs_of_neg ha_neg, mul_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [abs_of_pos ha_pos, Complex.exp_ofReal_mul_I_re]
  have habs_pos : 0 < |a| := abs_pos.mpr ha
  have hθ_top : Tendsto θ atTop atTop :=
    (tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_mul_const habs_pos
  have hdiff_zero : Tendsto (fun t : ℕ ↦ θ (t + 1) - θ t) atTop (𝓝 0) := by
    have hrew : (fun t : ℕ ↦ θ (t + 1) - θ t) =
        fun t : ℕ ↦ |a| / (√((t : ℝ) + 1 + 1) + √((t : ℝ) + 1)) := by
      ext t; dsimp only [θ]; push_cast
      have hne : √((t : ℝ) + 1 + 1) + √((t : ℝ) + 1) ≠ 0 := by positivity
      have hsq : (√((t : ℝ) + 1 + 1) - √((t : ℝ) + 1)) *
          (√((t : ℝ) + 1 + 1) + √((t : ℝ) + 1)) = 1 := by
        rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      rw [← sub_mul, eq_div_iff hne]
      linear_combination |a| * hsq
    rw [hrew]
    exact tendsto_const_nhds.div_atTop <|
      tendsto_atTop_mono (fun t ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _)) <|
        tendsto_sqrt_atTop.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
            tendsto_const_nhds)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp hdiff_zero).2 1 zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hθ_cos (1 / 2) (by norm_num))
  let M : ℕ := max T N
  obtain ⟨k, hk⟩ := exists_nat_gt (θ M / (2 * Real.pi))
  have hk_bound : θ M < 2 * (k : ℝ) * Real.pi := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk; linarith
  have hθ_mono : ∀ ⦃i j : ℕ⦄, i ≤ j → θ i ≤ θ j := fun i j hij ↦
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast Nat.add_le_add_right hij 1))
      habs_pos.le
  have hstep : ∀ t, M ≤ t → θ (t + 1) - θ t < 1 := fun t ht ↦ hT t ((le_max_left T N).trans ht)
  obtain ⟨t₁, ht₁_M, ht₁_ge, ht₁_lt⟩ := exists_step_crossing hθ_mono hθ_top hk_bound hstep
  obtain ⟨t₂, ht₂_M, ht₂_ge, ht₂_lt⟩ :=
    exists_step_crossing hθ_mono hθ_top (by linarith [Real.pi_pos] : θ M < (2 * (k : ℝ) + 1) *
      Real.pi) hstep
  have hcos_half : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → 1 / 2 ≤ Real.cos u := fun {u} hu0 hu1 ↦ by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_gt_three])
  have hcos_t₁ : 1 / 2 ≤ Real.cos (θ t₁) := by
    have hθ_eq : θ t₁ = (θ t₁ - 2 * (k : ℝ) * Real.pi) + (k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hθ_eq, Real.cos_add_int_mul_two_pi]
    exact hcos_half (sub_nonneg.mpr ht₁_ge) ht₁_lt.le
  have hcos_t₂ : Real.cos (θ t₂) ≤ -(1 / 2) := by
    have hθ_eq : θ t₂ = ((θ t₂ - (2 * (k : ℝ) + 1) * Real.pi) + Real.pi) +
        (k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hθ_eq, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    linarith [hcos_half (sub_nonneg.mpr ht₂_ge) ht₂_lt.le]
  have hdist₁ := abs_lt.mp (by
    simpa [Real.dist_eq] using hN t₁ ((le_max_right T N).trans ht₁_M.le))
  have hdist₂ := abs_lt.mp (by
    simpa [Real.dist_eq] using hN t₂ ((le_max_right T N).trans ht₂_M.le))
  linarith

private lemma charFun_centered_rwSum_tendsto_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p : unitInterval) {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P) :
    Tendsto (fun t : ℕ ↦ charFun (P.map fun ω ↦
      (rwSum W (t + 1) ω - (t + 1 : ℝ) * (2 * (p : ℝ) - 1)) / √(t + 1 : ℝ)) 1)
      atTop (𝓝 (Complex.exp (-(4 * (p : ℝ) * (1 - (p : ℝ))) / 2))) := by
  have hconst : (∀ k, W k =ᵐ[P] fun _ ↦ 2 * (p : ℝ) - 1) →
      (p : ℝ) * (1 - (p : ℝ)) = 0 →
      Tendsto (fun t : ℕ ↦ charFun (P.map fun ω ↦
        (rwSum W (t + 1) ω - (t + 1 : ℝ) * (2 * (p : ℝ) - 1)) / √(t + 1 : ℝ)) 1)
        atTop (𝓝 (Complex.exp (-(4 * (p : ℝ) * (1 - (p : ℝ))) / 2))) :=
    fun hW_ae hp_prod ↦ by
      refine tendsto_const_nhds.congr fun t ↦ ?_
      symm
      have h_ae_zero : (fun ω ↦
          (rwSum W (t + 1) ω - (t + 1 : ℝ) * (2 * (p : ℝ) - 1)) / √(t + 1 : ℝ)) =ᵐ[P]
          fun _ ↦ (0 : ℝ) := by
        have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (t + 1), W k ω = 2 * (p : ℝ) - 1 :=
          (ae_ball_iff (Finset.range (t + 1)).countable_toSet).mpr fun k _ ↦ hW_ae k
        filter_upwards [hall] with ω hω
        rw [rwSum_apply, Finset.sum_congr rfl hω, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sub_self, zero_div]
      have h0 : (4 : ℂ) * (p : ℝ) * (1 - (p : ℝ)) = 0 := by
        exact_mod_cast (show 4 * (p : ℝ) * (1 - (p : ℝ)) = 0 by linear_combination 4 * hp_prod)
      rw [Measure.map_congr h_ae_zero, Measure.map_const, measure_univ, one_smul, charFun_dirac,
        h0]
      simp
  by_cases hp0 : (p : ℝ) = 0
  · refine hconst (fun k ↦ ?_) (by simp [hp0])
    have hk := (hW k).map_eq
    rw [show p = 0 from Subtype.ext hp0, bernoulliMeasure_zero] at hk
    simpa [show (2 : ℝ) * (p : ℝ) - 1 = -1 by linarith] using
      hasLaw_dirac_iff.mp ⟨(hW k).aemeasurable, hk⟩
  · by_cases hp1 : (p : ℝ) = 1
    · refine hconst (fun k ↦ ?_) (by simp [hp1])
      have hk := (hW k).map_eq
      rw [show p = 1 from Subtype.ext hp1, bernoulliMeasure_one] at hk
      simpa [show (2 : ℝ) * (p : ℝ) - 1 = 1 by linarith] using
        hasLaw_dirac_iff.mp ⟨(hW k).aemeasurable, hk⟩
    · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp0)
      have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
      have ht :=
        (rwSum_centered_div_sqrt_tendstoInDistribution hp_pos hp_lt hindep hW).tendsto_charFun 1
      simpa [Measure.map_id, charFun_gaussianReal, neg_div] using ht

/-- **Formalization note (Corollary A.2, Equation (86) — general impossibility)**:
for any `p ≠ 1 / 2`, the uncentered scaled walk `X_{t+1} / √(t + 1)` does not converge
in distribution to any limiting probability law. -/
theorem not_tendstoInDistribution_rwSum_div_sqrt_of_ne_half_any {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} (hp : (p : ℝ) ≠ 1 / 2)
    {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (Z : Ω' → ℝ) :
    ¬ TendstoInDistribution (fun t ω ↦ rwSum W (t + 1) ω / √(t + 1 : ℝ)) atTop Z (fun _ ↦ P)
      P' := by
  intro hconv
  have hcf := hconv.tendsto_charFun 1
  have hcent := charFun_centered_rwSum_tendsto_one p hindep hW
  have hcf_prod : ∀ t : ℕ, charFun (P.map fun ω ↦ rwSum W (t + 1) ω / √(t + 1 : ℝ)) 1 =
      charFun (P.map fun ω ↦ (rwSum W (t + 1) ω - (t + 1 : ℝ) * (2 * (p : ℝ) - 1)) /
        √(t + 1 : ℝ)) 1 *
      Complex.exp ((√(t + 1 : ℝ) * (2 * (p : ℝ) - 1) : ℝ) * Complex.I) := fun t ↦ by
    have hmeas : AEMeasurable (fun ω ↦
        (rwSum W (t + 1) ω - (t + 1 : ℝ) * (2 * (p : ℝ) - 1)) / √(t + 1 : ℝ)) P :=
      ((Finset.aemeasurable_fun_sum (Finset.range (t + 1)) fun k _ ↦
        (hW k).aemeasurable).sub_const _).div_const _
    have hmap : P.map (fun ω ↦ rwSum W (t + 1) ω / √(t + 1 : ℝ)) =
        (P.map fun ω ↦ (rwSum W (t + 1) ω - (t + 1 : ℝ) * (2 * (p : ℝ) - 1)) / √(t + 1 : ℝ)).map
          (· + √(t + 1 : ℝ) * (2 * (p : ℝ) - 1)) := by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_add_const _).aemeasurable hmeas]
      refine Measure.map_congr (.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_def]
      field_simp [(Real.sqrt_pos.mpr (by positivity) : 0 < √(t + 1 : ℝ)).ne']
      ring_nf; rw [Real.sq_sqrt (by positivity)]; ring
    rw [hmap, charFun_map_add_const]
    simp only [RCLike.inner_apply, conj_trivial, one_mul]
  have h_osc : Tendsto (fun t : ℕ ↦
      Complex.exp ((√(t + 1 : ℝ) * (2 * (p : ℝ) - 1) : ℝ) * Complex.I)) atTop
      (𝓝 (charFun (P'.map Z) 1 / Complex.exp (-(4 * (p : ℝ) * (1 - (p : ℝ))) / 2))) := by
    refine (hcf.div hcent (Complex.exp_ne_zero _)).congr' ?_
    filter_upwards [hcent.eventually_ne (Complex.exp_ne_zero _)] with t ht
    rw [Pi.div_apply, hcf_prod t, mul_div_cancel_left₀ _ ht]
  exact not_tendsto_cexp_sqrt_mul_I (show 2 * (p : ℝ) - 1 ≠ 0 by intro h0; apply hp; linarith)
    ⟨_, h_osc⟩

/-- **Refutation of the uncentered walk limit**: whenever `p ≠ 1 / 2`, the uncentered scaled walk
`X_{t+1} / √(t + 1)` does not converge in distribution to `N(2p - 1, 4p(1 - p))`. -/
theorem not_tendstoInDistribution_rwSum_div_sqrt_of_ne_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : unitInterval} (hp : (p : ℝ) ≠ 1 / 2)
    {W : ℕ → Ω → ℝ} (hindep : iIndepFun W P)
    (hW : ∀ k, HasLaw (W k) (bernoulliMeasure (1 : ℝ) (-1) p) P) :
    ¬ TendstoInDistribution (fun t ω ↦ rwSum W (t + 1) ω / √(t + 1 : ℝ)) atTop id (fun _ ↦ P)
      (gaussianReal (2 * (p : ℝ) - 1) (.mk (4 * (p : ℝ) * (1 - (p : ℝ)))
        (mul_nonneg (mul_nonneg zero_le_four p.2.1) (sub_nonneg.mpr p.2.2)))) :=
  not_tendstoInDistribution_rwSum_div_sqrt_of_ne_half_any hp hindep hW id

end Papers.arxiv_1307_3384
