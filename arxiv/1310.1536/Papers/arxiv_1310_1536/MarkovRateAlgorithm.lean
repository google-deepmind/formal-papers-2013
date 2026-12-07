module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Ma, Lei Lin, Chulong Liang, Xiujie
   Huang, Baoming Bai, "An information spectrum approach to the capacity region of GIFC",
   arXiv:1310.1536 (v1), https://arxiv.org/abs/1310.1536. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1310_1536.Defs
public import PaperLib.Dynamics.Ergodic.ProductErgodicity
public import PaperLib.Probability.Ergodic.MarkovErgodic
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Stationary Memoryless Interference Channels, Joint Ergodicity, and the BCJR Algorithm

Formalizes Section III.B (Eqs. (18)–(19)) of Xiao Ma, Lei Lin, Chulong Liang, Xiujie
Huang, and Baoming Bai, *"An Information-Spectrum Approach to the Capacity Region of the
Interference Channel"* (`arXiv:1310.1536v1`):

- Stationary discrete memoryless two-user interference channel
  $W^n({\bf y}_1, {\bf y}_2 \mid {\bf x}_1, {\bf x}_2) = \prod_{i=1}^n W(y_{1,i}, y_{2,i} \mid
  x_{1,i}, x_{2,i})$ (`stationaryMemorylessIC`, Section III.B assumption 1).
- Repaired mutual-information-rate convergence theorem
  $\underline{I}({\bf X}_1; {\bf Y}_1) = \lim_{n \to \infty} \frac{1}{n} I(X_1^n; Y_1^n)$
  and $\underline{I}({\bf X}_2; {\bf Y}_2) = \lim_{n \to \infty} \frac{1}{n} I(X_2^n; Y_2^n)$
  under joint shift-ergodicity of the independent input processes (and sufficient weak-mixing
  corollary), together with a closed-form counterexample showing that individual stationarity and
  ergodicity of two independent Markov sources does not suffice when joint shift-ergodicity fails.
- Time-invariant Markov source trellises (`MarkovSourceTrellis`), product trellises
  (`productTrellis`), BCJR forward recursion ($\rho$, $\gamma_t$, $c_t$, $\alpha_t$), Algorithm 1
  empirical entropy-rate estimation, and exact hidden-Markov-model posterior and likelihood
  identities for both $H(Y_1^n)$ and $H(Y_1^n \mid X_1^n)$.

## Formalization notes

In Section III.B (Eqs. (18)–(19)), the paper asserts that whenever the interference
channel is stationary and memoryless and the independent input processes ${\bf X}_1, {\bf X}_2$
are stationary and ergodic discrete Markov processes, $\underline{I}({\bf X}_k; {\bf Y}_k) =
\lim_{n \to \infty} \frac{1}{n} I(X_k^n; Y_k^n)$ holds. Because the product of two shift-ergodic
Markov processes need not be jointly shift-ergodic (for example, two independent period-$2$
chains), $\underline{I}({\bf X}_1; {\bf Y}_1)$ can be strictly smaller than $\lim_{n \to \infty}
\frac{1}{n} I(X_1^n; Y_1^n)$ (see
`exists_independent_ergodic_markov_spectralInfMutualInfo_lt_limit_mutualInfo`). Adding joint
shift-ergodicity of $(\mu_1 \otimes \mu_2)$ (or weak mixing of one input) restores the identity
(`tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_jointErgodic`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory TauCeti.Probability

namespace Papers.arxiv_1310_1536

section StationaryMemorylessIC

/-- A stationary discrete memoryless two-user interference channel
$W^n({\bf y}_1, {\bf y}_2 \mid {\bf x}_1, {\bf x}_2) =
\prod_{i=1}^n W(y_{1,i}, y_{2,i} \mid x_{1,i}, x_{2,i})$ induced by a single-letter channel
`w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)` (Section III.B, assumption 1,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:497-498`). -/
def stationaryMemorylessIC {X₁ X₂ Y₁ Y₂ : Type*}
    (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) :
    GeneralInterferenceChannel X₁ X₂ Y₁ Y₂ :=
  fun n ↦ dmcExtend n w

/-- Definitional unfolding of `stationaryMemorylessIC`. -/
lemma stationaryMemorylessIC_def {X₁ X₂ Y₁ Y₂ : Type*}
    (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) :
    stationaryMemorylessIC w = fun n ↦ dmcExtend n w := by rfl

/-- Product transition formula for a stationary memoryless interference channel (Section III.B,
assumption 1). -/
@[simp] theorem stationaryMemorylessIC_apply {X₁ X₂ Y₁ Y₂ : Type*}
    (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂)) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y₁ : Fin n → Y₁) (y₂ : Fin n → Y₂) :
    stationaryMemorylessIC w n (fun i ↦ (x₁ i, x₂ i)) (fun i ↦ (y₁ i, y₂ i)) =
      ∏ i : Fin n, w (x₁ i, x₂ i) (y₁ i, y₂ i) := by
  rw [stationaryMemorylessIC_def]
  dsimp only
  rw [dmcExtend_apply, PMF.pi_apply]

/-- Canonical measurable equivalence `(ℕ → X₁) × (ℕ → X₂) ≃ᵐ (ℕ → X₁ × X₂)` pairing two
infinite trajectories coordinatewise. -/
def pathProdEquiv (X₁ X₂ : Type*) [MeasurableSpace X₁] [MeasurableSpace X₂] :
    (ℕ → X₁) × (ℕ → X₂) ≃ᵐ (ℕ → X₁ × X₂) where
  toFun := fun pq t ↦ (pq.1 t, pq.2 t)
  invFun := fun ω ↦ (fun t ↦ (ω t).1, fun t ↦ (ω t).2)
  left_inv pq := by ext <;> rfl
  right_inv ω := by ext t <;> rfl
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro t
    exact ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  measurable_invFun :=
    (Measurable.of_eval (α := (ℕ → X₁ × X₂)) fun t ↦
      measurable_fst.comp (measurable_pi_apply t)).prodMk
      (Measurable.of_eval (α := (ℕ → X₁ × X₂)) fun t ↦
        measurable_snd.comp (measurable_pi_apply t))

@[simp] theorem pathProdEquiv_apply {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (pq : (ℕ → X₁) × (ℕ → X₂)) (t : ℕ) :
    pathProdEquiv X₁ X₂ pq t = (pq.1 t, pq.2 t) := by
  simp [pathProdEquiv]

@[simp] theorem pathProdEquiv_symm_apply {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (ω : ℕ → X₁ × X₂) :
    (pathProdEquiv X₁ X₂).symm ω = (fun t ↦ (ω t).1, fun t ↦ (ω t).2) := by
  simp [pathProdEquiv]

private lemma processPrefixPMF_map_pathProdEquiv {X₁ X₂ : Type*}
    [Countable X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [Countable X₂] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    (μ₁ : Measure (ℕ → X₁)) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure (ℕ → X₂)) [IsProbabilityMeasure μ₂]
    (n : ℕ) (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    processPrefixPMF ((μ₁.prod μ₂).map (pathProdEquiv X₁ X₂)) n (fun i ↦ (x₁ i, x₂ i)) =
      processPrefixPMF μ₁ n x₁ * processPrefixPMF μ₂ n x₂ := by
  let μ₁₂ := (μ₁.prod μ₂).map (pathProdEquiv X₁ X₂)
  have _ : IsProbabilityMeasure μ₁₂ :=
    (Measure.isProbabilityMeasure_map_iff (pathProdEquiv X₁ X₂).measurable.aemeasurable).mpr
      inferInstance
  rw [processPrefixPMF_apply, processPrefixPMF_apply, processPrefixPMF_apply]
  have hpre : pathProdEquiv X₁ X₂ ⁻¹' (prefixProj (X₁ × X₂) n ⁻¹' {fun i ↦ (x₁ i, x₂ i)}) =
      (prefixProj X₁ n ⁻¹' {x₁}) ×ˢ (prefixProj X₂ n ⁻¹' {x₂}) := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_preimage, pathProdEquiv_apply, Set.mem_singleton_iff, Set.mem_prod,
      funext_iff, prefixProj_apply, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
  rw [Measure.map_apply (pathProdEquiv X₁ X₂).measurable
    ((measurable_prefixProj n) (measurableSet_singleton _)), hpre, Measure.prod_prod]

private lemma effectiveChannel₁_joint_eq_processPrefixPMF {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Finite X₂] [Finite Y₁] [Finite Y₂]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (μ₁ : Measure (ℕ → X₁)) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure (ℕ → X₂)) [IsProbabilityMeasure μ₂] :
    let μ₁₂ := (μ₁.prod μ₂).map (pathProdEquiv X₁ X₂)
    let Q := channelJointProcessMeasure μ₁₂ w
    let P₁ := Q.map (fun ω t ↦ ((ω t).1.1, (ω t).2.1))
    have _ : IsProbabilityMeasure μ₁₂ :=
      (Measure.isProbabilityMeasure_map_iff (pathProdEquiv X₁ X₂).measurable.aemeasurable).mpr
        inferInstance
    have _ : IsProbabilityMeasure P₁ :=
      ⟨by
        have hm :
            Measurable (fun ω : ℕ → (X₁ × X₂) × (Y₁ × Y₂) ↦ fun t ↦ ((ω t).1.1, (ω t).2.1)) :=
          Measurable.of_eval fun t ↦
            (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
              (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)))
        rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    ∀ (n : ℕ) (x₁ : Fin n → X₁) (y₁ : Fin n → Y₁),
      channelJointPMF (processPrefixPMF μ₁ n)
        (effectiveChannel₁ (stationaryMemorylessIC w) (processPrefixPMF μ₂) n) (x₁, y₁) =
      processPrefixPMF P₁ n (fun i ↦ (x₁ i, y₁ i)) := by
  classical
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  intro μ₁₂ Q P₁ _ _ n x₁ y₁
  have hproj_meas :
      Measurable (fun ω : ℕ → (X₁ × X₂) × (Y₁ × Y₂) ↦ fun t ↦ ((ω t).1.1, (ω t).2.1)) :=
    Measurable.of_eval fun t ↦
      (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)))
  rw [processPrefixPMF_apply, Measure.map_apply hproj_meas
    ((measurable_prefixProj n) (measurableSet_singleton _))]
  have hpre :
      (fun ω : ℕ → (X₁ × X₂) × (Y₁ × Y₂) ↦ fun t ↦ ((ω t).1.1, (ω t).2.1)) ⁻¹'
        (prefixProj (X₁ × Y₁) n ⁻¹' {fun i ↦ (x₁ i, y₁ i)}) =
      ⋃ p ∈ (Finset.univ : Finset ((Fin n → X₂) × (Fin n → Y₂))),
        prefixProj ((X₁ × X₂) × (Y₁ × Y₂)) n ⁻¹'
          {fun i ↦ ((x₁ i, p.1 i), (y₁ i, p.2 i))} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
      exists_prop, true_and, funext_iff, prefixProj_apply, Prod.ext_iff]
    refine ⟨fun h ↦ ⟨(fun i ↦ (ω i.val).1.2, fun i ↦ (ω i.val).2.2), fun i ↦ ?_⟩, ?_⟩
    · exact ⟨⟨(h i).1, rfl⟩, ⟨(h i).2, rfl⟩⟩
    · rintro ⟨p, hp⟩ i
      exact ⟨(hp i).1.1, (hp i).2.1⟩
  have hdisj :
      ((Finset.univ : Finset ((Fin n → X₂) × (Fin n → Y₂))) :
        Set ((Fin n → X₂) × (Fin n → Y₂))).PairwiseDisjoint
        fun p ↦ prefixProj ((X₁ × X₂) × (Y₁ × Y₂)) n ⁻¹'
          {fun i ↦ ((x₁ i, p.1 i), (y₁ i, p.2 i))} := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext i
    · exact (congrArg (fun z ↦ (z i).1.2) h1).symm.trans (congrArg (fun z ↦ (z i).1.2) h2)
    · exact (congrArg (fun z ↦ (z i).2.2) h1).symm.trans (congrArg (fun z ↦ (z i).2.2) h2)
  rw [hpre, measure_biUnion_finset hdisj
    fun _ _ ↦ (measurable_prefixProj n) (measurableSet_singleton _),
    Fintype.sum_prod_type]
  rw [channelJointPMF_apply, effectiveChannel₁_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
  rw [← processPrefixPMF_apply Q n, processPrefixPMF_channelJointProcessMeasure μ₁₂ w n,
    channelJointPMF_apply, processPrefixPMF_map_pathProdEquiv, stationaryMemorylessIC_def,
    mul_assoc]

private lemma effectiveChannel₂_joint_eq_processPrefixPMF {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Finite X₂] [Finite Y₁] [Finite Y₂]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (μ₁ : Measure (ℕ → X₁)) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure (ℕ → X₂)) [IsProbabilityMeasure μ₂] :
    let μ₁₂ := (μ₁.prod μ₂).map (pathProdEquiv X₁ X₂)
    let Q := channelJointProcessMeasure μ₁₂ w
    let P₂ := Q.map (fun ω t ↦ ((ω t).1.2, (ω t).2.2))
    have _ : IsProbabilityMeasure μ₁₂ :=
      (Measure.isProbabilityMeasure_map_iff (pathProdEquiv X₁ X₂).measurable.aemeasurable).mpr
        inferInstance
    have _ : IsProbabilityMeasure P₂ :=
      ⟨by
        have hm :
            Measurable (fun ω : ℕ → (X₁ × X₂) × (Y₁ × Y₂) ↦ fun t ↦ ((ω t).1.2, (ω t).2.2)) :=
          Measurable.of_eval fun t ↦
            (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
              (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))
        rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    ∀ (n : ℕ) (x₂ : Fin n → X₂) (y₂ : Fin n → Y₂),
      channelJointPMF (processPrefixPMF μ₂ n)
        (effectiveChannel₂ (stationaryMemorylessIC w) (processPrefixPMF μ₁) n) (x₂, y₂) =
      processPrefixPMF P₂ n (fun i ↦ (x₂ i, y₂ i)) := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  intro μ₁₂ Q P₂ _ _ n x₂ y₂
  have hproj_meas :
      Measurable (fun ω : ℕ → (X₁ × X₂) × (Y₁ × Y₂) ↦ fun t ↦ ((ω t).1.2, (ω t).2.2)) :=
    Measurable.of_eval fun t ↦
      (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))
  rw [processPrefixPMF_apply, Measure.map_apply hproj_meas
    ((measurable_prefixProj n) (measurableSet_singleton _))]
  have hpre :
      (fun ω : ℕ → (X₁ × X₂) × (Y₁ × Y₂) ↦ fun t ↦ ((ω t).1.2, (ω t).2.2)) ⁻¹'
        (prefixProj (X₂ × Y₂) n ⁻¹' {fun i ↦ (x₂ i, y₂ i)}) =
      ⋃ p ∈ (Finset.univ : Finset ((Fin n → X₁) × (Fin n → Y₁))),
        prefixProj ((X₁ × X₂) × (Y₁ × Y₂)) n ⁻¹'
          {fun i ↦ ((p.1 i, x₂ i), (p.2 i, y₂ i))} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_univ,
      exists_prop, true_and, funext_iff, prefixProj_apply, Prod.ext_iff]
    refine ⟨fun h ↦ ⟨(fun i ↦ (ω i.val).1.1, fun i ↦ (ω i.val).2.1), fun i ↦ ?_⟩, ?_⟩
    · exact ⟨⟨rfl, (h i).1⟩, ⟨rfl, (h i).2⟩⟩
    · rintro ⟨p, hp⟩ i
      exact ⟨(hp i).1.2, (hp i).2.2⟩
  have hdisj :
      ((Finset.univ : Finset ((Fin n → X₁) × (Fin n → Y₁))) :
        Set ((Fin n → X₁) × (Fin n → Y₁))).PairwiseDisjoint
        fun p ↦ prefixProj ((X₁ × X₂) × (Y₁ × Y₂)) n ⁻¹'
          {fun i ↦ ((p.1 i, x₂ i), (p.2 i, y₂ i))} := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext i
    · exact (congrArg (fun z ↦ (z i).1.1) h1).symm.trans (congrArg (fun z ↦ (z i).1.1) h2)
    · exact (congrArg (fun z ↦ (z i).2.1) h1).symm.trans (congrArg (fun z ↦ (z i).2.1) h2)
  rw [hpre, measure_biUnion_finset hdisj
    fun _ _ ↦ (measurable_prefixProj n) (measurableSet_singleton _),
    Fintype.sum_prod_type]
  rw [channelJointPMF_apply, effectiveChannel₂_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [← processPrefixPMF_apply Q n, processPrefixPMF_channelJointProcessMeasure μ₁₂ w n,
    channelJointPMF_apply, processPrefixPMF_map_pathProdEquiv, stationaryMemorylessIC_def]
  ring

/-- **Repaired Mutual-Information-Rate Identity for User 1** (Section III.B, eq. (18),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:494-505`):
when the two-user interference channel is stationary and memoryless (`stationaryMemorylessIC w`)
and the independent input processes `μ₁, μ₂` are jointly shift-ergodic on `ℕ → X₁ × X₂`,
the normalized block mutual information $\frac{1}{n} I(X_1^n; Y_1^n)$ converges to the spectral
inf-mutual information rate $\underline{I}({\bf X}_1; {\bf Y}_1)$. -/
theorem tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_jointErgodic
    {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Finite X₂] [Fintype Y₁] [Finite Y₂]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (μ₁ : Measure (ℕ → X₁)) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure (ℕ → X₂)) [IsProbabilityMeasure μ₂]
    (herg : Ergodic (shift (X₁ × X₂)) ((μ₁.prod μ₂).map (pathProdEquiv X₁ X₂))) :
    Tendsto
      (fun n : ℕ ↦
        channelMutualInfoNat (processPrefixPMF μ₁ n)
          (effectiveChannel₁ (stationaryMemorylessIC w) (processPrefixPMF μ₂) n) / (n : ℝ))
      atTop
      (𝓝 (spectralInfMutualInfo₁ (stationaryMemorylessIC w)
        (processPrefixPMF μ₁) (processPrefixPMF μ₂))) := by
  let μ₁₂ := (μ₁.prod μ₂).map (pathProdEquiv X₁ X₂)
  have _ : IsProbabilityMeasure μ₁₂ :=
    (Measure.isProbabilityMeasure_map_iff (pathProdEquiv X₁ X₂).measurable.aemeasurable).mpr
      inferInstance
  let Q := channelJointProcessMeasure μ₁₂ w
  let proj₁ : (ℕ → (X₁ × X₂) × (Y₁ × Y₂)) → (ℕ → X₁ × Y₁) :=
    fun ω t ↦ ((ω t).1.1, (ω t).2.1)
  have hproj₁_meas : Measurable proj₁ :=
    Measurable.of_eval fun t ↦
      (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t)))
  let P₁ := Q.map proj₁
  have _ : IsProbabilityMeasure P₁ :=
    ⟨by rw [Measure.map_apply hproj₁_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP₁_erg : Ergodic (shift (X₁ × Y₁)) P₁ :=
    MeasurePreserving.ergodic_of_ergodic_semiconj
      ⟨hproj₁_meas, rfl⟩ (ergodic_channelJointProcessMeasure μ₁₂ herg w) measurable_shift
      fun _ ↦ by ext t <;> simp [proj₁, shift_apply]
  rw [spectralInfMutualInfo₁_def]
  exact tendsto_channelMutualInfoNat_div_eq_spectralInfMutualInfo P₁ hP₁_erg
    (effectiveChannel₁ (stationaryMemorylessIC w) (processPrefixPMF μ₂))
    (processPrefixPMF μ₁)
    (effectiveChannel₁_joint_eq_processPrefixPMF w μ₁ μ₂)

/-- **Repaired Mutual-Information-Rate Identity for User 2** (Section III.B, eq. (19),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:494-505`):
symmetric counterpart of `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_jointErgodic`. -/
theorem tendsto_mutualInfoRate_eq_spectralInfMutualInfo₂_of_jointErgodic
    {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Fintype X₂] [Finite Y₁] [Fintype Y₂]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (μ₁ : Measure (ℕ → X₁)) [IsProbabilityMeasure μ₁]
    (μ₂ : Measure (ℕ → X₂)) [IsProbabilityMeasure μ₂]
    (herg : Ergodic (shift (X₁ × X₂)) ((μ₁.prod μ₂).map (pathProdEquiv X₁ X₂))) :
    Tendsto
      (fun n : ℕ ↦
        channelMutualInfoNat (processPrefixPMF μ₂ n)
          (effectiveChannel₂ (stationaryMemorylessIC w) (processPrefixPMF μ₁) n) / (n : ℝ))
      atTop
      (𝓝 (spectralInfMutualInfo₂ (stationaryMemorylessIC w)
        (processPrefixPMF μ₁) (processPrefixPMF μ₂))) := by
  let μ₁₂ := (μ₁.prod μ₂).map (pathProdEquiv X₁ X₂)
  have _ : IsProbabilityMeasure μ₁₂ :=
    (Measure.isProbabilityMeasure_map_iff (pathProdEquiv X₁ X₂).measurable.aemeasurable).mpr
      inferInstance
  let Q := channelJointProcessMeasure μ₁₂ w
  let proj₂ : (ℕ → (X₁ × X₂) × (Y₁ × Y₂)) → (ℕ → X₂ × Y₂) :=
    fun ω t ↦ ((ω t).1.2, (ω t).2.2)
  have hproj₂_meas : Measurable proj₂ :=
    Measurable.of_eval fun t ↦
      (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))
  let P₂ := Q.map proj₂
  have _ : IsProbabilityMeasure P₂ :=
    ⟨by rw [Measure.map_apply hproj₂_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP₂_erg : Ergodic (shift (X₂ × Y₂)) P₂ :=
    MeasurePreserving.ergodic_of_ergodic_semiconj
      ⟨hproj₂_meas, rfl⟩ (ergodic_channelJointProcessMeasure μ₁₂ herg w) measurable_shift
      fun _ ↦ by ext t <;> simp [proj₂, shift_apply]
  rw [spectralInfMutualInfo₂_def]
  exact tendsto_channelMutualInfoNat_div_eq_spectralInfMutualInfo P₂ hP₂_erg
    (effectiveChannel₂ (stationaryMemorylessIC w) (processPrefixPMF μ₁))
    (processPrefixPMF μ₂)
    (effectiveChannel₂_joint_eq_processPrefixPMF w μ₁ μ₂)

/-- **Weak-Mixing Corollary for User 1**: if `μ₁` is shift-ergodic and `μ₂` is weakly mixing
with respect to the one-sided shift, then the independent product process is automatically jointly
shift-ergodic and $\frac{1}{n} I(X_1^n; Y_1^n) \to \underline{I}({\bf X}_1; {\bf Y}_1)$. -/
theorem tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_isWeaklyMixing
    {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Finite X₂] [Fintype Y₁] [Finite Y₂]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (μ₁ : Measure (ℕ → X₁)) [IsProbabilityMeasure μ₁] (hμ₁ : Ergodic (shift X₁) μ₁)
    (μ₂ : Measure (ℕ → X₂)) [IsProbabilityMeasure μ₂] (hμ₂ : IsWeaklyMixing (shift X₂) μ₂) :
    Tendsto
      (fun n : ℕ ↦
        channelMutualInfoNat (processPrefixPMF μ₁ n)
          (effectiveChannel₁ (stationaryMemorylessIC w) (processPrefixPMF μ₂) n) / (n : ℝ))
      atTop
      (𝓝 (spectralInfMutualInfo₁ (stationaryMemorylessIC w)
        (processPrefixPMF μ₁) (processPrefixPMF μ₂))) := by
  have hprod : Ergodic (Prod.map (shift X₁) (shift X₂)) (μ₁.prod μ₂) :=
    hμ₁.ergodic_prod_of_isWeaklyMixing hμ₂
  have herg : Ergodic (shift (X₁ × X₂)) ((μ₁.prod μ₂).map (pathProdEquiv X₁ X₂)) :=
    MeasurePreserving.ergodic_of_ergodic_semiconj
      ⟨(pathProdEquiv X₁ X₂).measurable, rfl⟩ hprod measurable_shift
      fun _ ↦ by ext t <;> simp [shift_apply]
  exact tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_jointErgodic w μ₁ μ₂ herg

/-- **Weak-Mixing Corollary for User 2**: if `μ₁` is weakly mixing and `μ₂` is shift-ergodic,
then $\frac{1}{n} I(X_2^n; Y_2^n) \to \underline{I}({\bf X}_2; {\bf Y}_2)$. -/
theorem tendsto_mutualInfoRate_eq_spectralInfMutualInfo₂_of_isWeaklyMixing
    {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Fintype X₂] [Finite Y₁] [Fintype Y₂]
    [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
    (μ₁ : Measure (ℕ → X₁)) [IsProbabilityMeasure μ₁] (hμ₁ : IsWeaklyMixing (shift X₁) μ₁)
    (μ₂ : Measure (ℕ → X₂)) [IsProbabilityMeasure μ₂] (hμ₂ : Ergodic (shift X₂) μ₂) :
    Tendsto
      (fun n : ℕ ↦
        channelMutualInfoNat (processPrefixPMF μ₂ n)
          (effectiveChannel₂ (stationaryMemorylessIC w) (processPrefixPMF μ₁) n) / (n : ℝ))
      atTop
      (𝓝 (spectralInfMutualInfo₂ (stationaryMemorylessIC w)
        (processPrefixPMF μ₁) (processPrefixPMF μ₂))) := by
  have hprod : Ergodic (Prod.map (shift X₁) (shift X₂)) (μ₁.prod μ₂) :=
    hμ₁.ergodic_prod hμ₂
  have herg : Ergodic (shift (X₁ × X₂)) ((μ₁.prod μ₂).map (pathProdEquiv X₁ X₂)) :=
    MeasurePreserving.ergodic_of_ergodic_semiconj
      ⟨(pathProdEquiv X₁ X₂).measurable, rfl⟩ hprod measurable_shift
      fun _ ↦ by ext t <;> simp [shift_apply]
  exact tendsto_mutualInfoRate_eq_spectralInfMutualInfo₂_of_jointErgodic w μ₁ μ₂ herg

end StationaryMemorylessIC

section PeriodTwoCounterexample

private def phaseFlipStepPMF (s : Bool × Bool) : PMF (Bool × Bool) :=
  (PMF.uniformFintype Bool).map fun b ↦ (!s.1, b)

private lemma phaseFlipStepPMF_apply (s t : Bool × Bool) :
    phaseFlipStepPMF s t = if t.1 = !s.1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [phaseFlipStepPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  rcases s with ⟨s1, s2⟩
  rcases t with ⟨t1, t2⟩
  cases s1 <;> cases t1 <;> cases t2 <;> simp [PMF.uniformFintype_apply]

private def phaseFlipKernel : Kernel (Bool × Bool) (Bool × Bool) :=
  ⟨fun s ↦ (phaseFlipStepPMF s).toMeasure, measurable_of_countable _⟩

private instance instIsMarkovKernelPhaseFlipKernel : IsMarkovKernel phaseFlipKernel :=
  ⟨fun s ↦ PMF.toMeasure.isProbabilityMeasure (phaseFlipStepPMF s)⟩

private lemma phaseFlipKernel_apply_singleton (s t : Bool × Bool) :
    phaseFlipKernel s {t} = if t.1 = !s.1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  change (phaseFlipStepPMF s).toMeasure {t} = _
  rw [(phaseFlipStepPMF s).toMeasure_apply_singleton t (measurableSet_singleton t),
    phaseFlipStepPMF_apply]

private def phaseFlipUniformInit : Measure (Bool × Bool) :=
  (PMF.uniformFintype (Bool × Bool)).toMeasure

private instance instIsProbabilityMeasurePhaseFlipUniformInit :
    IsProbabilityMeasure phaseFlipUniformInit :=
  PMF.toMeasure.isProbabilityMeasure (PMF.uniformFintype (Bool × Bool))

private lemma phaseFlipUniformInit_apply_singleton (s : Bool × Bool) :
    phaseFlipUniformInit {s} = (4 : ℝ≥0∞)⁻¹ := by
  rw [phaseFlipUniformInit,
    (PMF.uniformFintype (Bool × Bool)).toMeasure_apply_singleton s (measurableSet_singleton s),
    PMF.uniformFintype_apply]
  norm_num

private lemma invariant_phaseFlipKernel : phaseFlipKernel.Invariant phaseFlipUniformInit := by
  refine Measure.ext_iff_singleton.mpr fun t ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton t) phaseFlipKernel.aemeasurable,
    lintegral_fintype]
  simp_rw [phaseFlipKernel_apply_singleton, phaseFlipUniformInit_apply_singleton]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases t.1 <;> cases t.2 <;>
    simp only [Bool.not_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_mul,
      add_zero, Bool.not_false, zero_add]
  all_goals
    rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]

private instance instIsIrreducibleCountPhaseFlipKernel :
    phaseFlipKernel.IsIrreducible Measure.count := by
  refine Kernel.isIrreducible_count_iff_forall_reaches.mpr fun s t ↦ ?_
  by_cases h1 : t.1 = !s.1
  · refine Kernel.reaches_of_pos ?_
    rw [phaseFlipKernel_apply_singleton]
    simp only [h1, ite_true]
    norm_num
  · have ht1 : t.1 = !(!s.1) := by cases hs : s.1 <;> cases ht : t.1 <;> simp_all
    refine (Kernel.reaches_of_pos (y := (!s.1, false)) ?_).trans (Kernel.reaches_of_pos ?_)
    · rw [phaseFlipKernel_apply_singleton]
      simp only [ite_true]
      norm_num
    · rw [phaseFlipKernel_apply_singleton]
      simp only [ht1, ite_true]
      norm_num

private def phaseFlipLaw : Measure (ℕ → Bool × Bool) :=
  markovChainLaw phaseFlipUniformInit phaseFlipKernel

private instance instIsProbabilityMeasurePhaseFlipLaw : IsProbabilityMeasure phaseFlipLaw :=
  inferInstanceAs (IsProbabilityMeasure (markovChainLaw phaseFlipUniformInit phaseFlipKernel))

private def altPhase {m : ℕ} (b : Bool) (i : Fin m) : Bool :=
  if Even i.val then b else !b

private def isAltPhase {m : ℕ} (p : Fin m → Bool) : Prop :=
  p = altPhase false ∨ p = altPhase true

private instance {m : ℕ} (p : Fin m → Bool) : Decidable (isAltPhase p) :=
  inferInstanceAs (Decidable (p = altPhase false ∨ p = altPhase true))

private lemma altPhase_false_ne_true (n : ℕ) :
    (altPhase (m := n + 1) false) ≠ altPhase true := by
  intro h
  have h0 := congrFun h 0
  simp [altPhase] at h0

private lemma forall_succ_phase_iff_isAltPhase (n : ℕ) (x : Fin (n + 1) → Bool × Bool) :
    (∀ i : Fin n, (x i.succ).1 = !(x i.castSucc).1) ↔ isAltPhase (fun i ↦ (x i).1) := by
  constructor
  · intro hstep
    have hidx : ∀ (k : ℕ) (hk : k < n + 1),
        (x ⟨k, hk⟩).1 = altPhase (x 0).1 ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; simp [altPhase]
      | succ k ih =>
          intro hk
          have hk' : k < n := Nat.lt_of_succ_lt_succ hk
          have hs := hstep ⟨k, hk'⟩
          have ihk := ih (Nat.lt_succ_of_lt hk')
          change (x ⟨k + 1, hk⟩).1 = !(x ⟨k, Nat.lt_succ_of_lt hk'⟩).1 at hs
          rw [hs, ihk]
          simp only [altPhase, Nat.even_add_one]
          by_cases he : Even k <;> simp [he]
    cases hx0 : (x 0).1
    · left; ext i; rw [hidx i.val i.isLt, hx0]
    · right; ext i; rw [hidx i.val i.isLt, hx0]
  · rintro (h | h) i
    · have hi1 : (x i.succ).1 = altPhase false i.succ := congrFun h i.succ
      have hi0 : (x i.castSucc).1 = altPhase false i.castSucc := congrFun h i.castSucc
      rw [hi1, hi0]
      simp only [altPhase, Fin.val_succ, Fin.val_castSucc, Nat.even_add_one]
      by_cases he : Even i.val <;> simp [he]
    · have hi1 : (x i.succ).1 = altPhase true i.succ := congrFun h i.succ
      have hi0 : (x i.castSucc).1 = altPhase true i.castSucc := congrFun h i.castSucc
      rw [hi1, hi0]
      simp only [altPhase, Fin.val_succ, Fin.val_castSucc, Nat.even_add_one]
      by_cases he : Even i.val <;> simp [he]

private lemma processPrefixPMF_phaseFlipLaw_succ (n : ℕ) (x : Fin (n + 1) → Bool × Bool) :
    processPrefixPMF phaseFlipLaw (n + 1) x =
      if isAltPhase (fun i ↦ (x i).1)
      then (4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n
      else 0 := by
  rw [processPrefixPMF_apply]
  have heq :
      phaseFlipLaw (prefixProj (Bool × Bool) (n + 1) ⁻¹' {x}) =
        ((markovChainLaw phaseFlipUniformInit phaseFlipKernel).map
          fun ω (i : Fin (n + 1)) ↦ ω i.1) {x} := by
    dsimp [phaseFlipLaw]
    exact (Measure.map_apply (measurable_prefixProj (n + 1)) (measurableSet_singleton x)).symm
  rw [heq, markovChainLaw_map_prefix_apply_singleton, phaseFlipUniformInit_apply_singleton]
  simp_rw [phaseFlipKernel_apply_singleton]
  by_cases halt : isAltPhase (fun i ↦ (x i).1)
  · simp only [halt, ite_true]
    have hstep := (forall_succ_phase_iff_isAltPhase n x).mpr halt
    have hprod :
        (∏ i : Fin n, if (x i.succ).1 = !(x i.castSucc).1 then (2 : ℝ≥0∞)⁻¹ else 0) =
          ((2 : ℝ≥0∞)⁻¹) ^ n := by
      simp [hstep]
    rw [hprod]
  · simp only [halt, ite_false]
    have hnot : ¬ ∀ i : Fin n, (x i.succ).1 = !(x i.castSucc).1 :=
      fun h ↦ halt ((forall_succ_phase_iff_isAltPhase n x).mp h)
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hzero :
        (∏ i : Fin n, if (x i.succ).1 = !(x i.castSucc).1 then (2 : ℝ≥0∞)⁻¹ else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hzero, mul_zero]

private def phaseCollimatedIC :
    DiscreteChannel ((Bool × Bool) × (Bool × Bool)) (Bool × Bool) :=
  fun x ↦ if x.1.1 = x.2.1 then PMF.pure (x.1.2, false)
          else (PMF.uniformFintype Bool).map fun y₁ ↦ (y₁, false)

private lemma phaseCollimatedIC_apply (x₁ x₂ : Bool × Bool) (y₁ y₂ : Bool) :
    phaseCollimatedIC (x₁, x₂) (y₁, y₂) =
      if y₂ = false then
        if x₁.1 = x₂.1 then (if y₁ = x₁.2 then 1 else 0) else (2 : ℝ≥0∞)⁻¹
      else 0 := by
  cases hx1 : x₁.1 <;> cases hx2 : x₁.2 <;> cases hz1 : x₂.1 <;> cases hz2 : x₂.2 <;>
    cases hy1 : y₁ <;> cases hy2 : y₂ <;>
    simp [phaseCollimatedIC, hx1, hx2, hz1, PMF.map_apply, tsum_fintype,
      PMF.uniformFintype_apply]

private lemma marginalChannel₁_phaseCollimatedIC (n : ℕ)
    (x₁ x₂ : Fin (n + 1) → Bool × Bool) (y₁ : Fin (n + 1) → Bool) :
    marginalChannel₁ (stationaryMemorylessIC phaseCollimatedIC) (n + 1) x₁ x₂ y₁ =
      ∏ i : Fin (n + 1),
        if (x₁ i).1 = (x₂ i).1 then (if y₁ i = (x₁ i).2 then 1 else 0) else (2 : ℝ≥0∞)⁻¹ := by
  rw [marginalChannel₁_apply]
  simp_rw [stationaryMemorylessIC_apply, phaseCollimatedIC_apply]
  rw [Finset.sum_eq_single (fun _ ↦ false)]
  · simp
  · intro y₂ _ hy₂
    have hex : ∃ i : Fin (n + 1), y₂ i ≠ false := by
      by_contra hall
      push Not at hall
      exact hy₂ (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  · intro h; exact False.elim (h (Finset.mem_univ _))

private def splitBoolPairTuple (m : ℕ) :
    (Fin m → Bool × Bool) ≃ (Fin m → Bool) × (Fin m → Bool) where
  toFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  invFun pu i := (pu.1 i, pu.2 i)
  left_inv x := by ext i <;> rfl
  right_inv pu := by ext <;> rfl

private lemma effectiveChannel₁_phaseCollimatedIC_of_isAltPhase (n : ℕ)
    {x₁ : Fin (n + 1) → Bool × Bool} (hx₁ : isAltPhase (fun i ↦ (x₁ i).1))
    (y₁ : Fin (n + 1) → Bool) :
    effectiveChannel₁ (stationaryMemorylessIC phaseCollimatedIC)
      (processPrefixPMF phaseFlipLaw) (n + 1) x₁ y₁ =
      (2 : ℝ≥0∞)⁻¹ * (if y₁ = fun i ↦ (x₁ i).2 then 1 else 0) +
        ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) := by
  rw [effectiveChannel₁_def, PMF.bind_apply, tsum_fintype,
    ← (splitBoolPairTuple (n + 1)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [processPrefixPMF_phaseFlipLaw_succ, marginalChannel₁_phaseCollimatedIC,
    splitBoolPairTuple, Equiv.coe_fn_symm_mk]
  have hsum_p : ∀ (p₂ : Fin (n + 1) → Bool),
      (∑ u₂ : Fin (n + 1) → Bool,
        (if isAltPhase p₂ then (4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n else 0) *
          ∏ i : Fin (n + 1),
            if (x₁ i).1 = p₂ i then (if y₁ i = (x₁ i).2 then 1 else 0) else (2 : ℝ≥0∞)⁻¹) =
      if isAltPhase p₂ then
        (2 : ℝ≥0∞)⁻¹ *
          ∏ i : Fin (n + 1),
            if (x₁ i).1 = p₂ i then (if y₁ i = (x₁ i).2 then 1 else 0) else (2 : ℝ≥0∞)⁻¹
      else 0 := by
    intro p₂
    by_cases hp₂ : isAltPhase p₂
    · simp only [hp₂, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      have hcard : ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * ((4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n) =
          (2 : ℝ≥0∞)⁻¹ := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have h2 : (2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞)⁻¹) ^ n = 1 := by
          rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_pow]
        have h4 : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
            ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
        calc ((2 : ℝ≥0∞) ^ n * 2) * ((4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n)
            = ((2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞)⁻¹) ^ n) * ((2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹) := by ring
          _ = 1 * (2 : ℝ≥0∞)⁻¹ := by rw [h2, h4]
          _ = (2 : ℝ≥0∞)⁻¹ := one_mul _
      rw [← mul_assoc, hcard]
    · simp [hp₂]
  simp_rw [hsum_p]
  have hsupp :
      (∑ p₂ : Fin (n + 1) → Bool,
        if isAltPhase p₂ then
          (2 : ℝ≥0∞)⁻¹ *
            ∏ i : Fin (n + 1),
              if (x₁ i).1 = p₂ i then (if y₁ i = (x₁ i).2 then 1 else 0) else (2 : ℝ≥0∞)⁻¹
        else 0) =
      ((2 : ℝ≥0∞)⁻¹ *
        ∏ i : Fin (n + 1),
          if (x₁ i).1 = altPhase false i
          then (if y₁ i = (x₁ i).2 then 1 else 0) else (2 : ℝ≥0∞)⁻¹) +
      ((2 : ℝ≥0∞)⁻¹ *
        ∏ i : Fin (n + 1),
          if (x₁ i).1 = altPhase true i
          then (if y₁ i = (x₁ i).2 then 1 else 0) else (2 : ℝ≥0∞)⁻¹) := by
    rw [← Finset.sum_filter,
      show Finset.univ.filter isAltPhase = {altPhase false, altPhase true} by
        ext p; simp [isAltPhase],
      Finset.sum_pair (altPhase_false_ne_true n)]
  rw [hsupp]
  have hsame : ∀ (b : Bool),
      (fun i ↦ (x₁ i).1) = altPhase b →
        (∏ i : Fin (n + 1),
          if (x₁ i).1 = altPhase b i
          then (if y₁ i = (x₁ i).2 then 1 else 0) else (2 : ℝ≥0∞)⁻¹) =
        if y₁ = fun i ↦ (x₁ i).2 then 1 else 0 := by
    intro b hb
    have hpt : ∀ i : Fin (n + 1), (x₁ i).1 = altPhase b i := congrFun hb
    simp_rw [hpt, ite_true]
    by_cases hy : y₁ = fun i ↦ (x₁ i).2
    · simp [hy]
    · simp only [hy, ite_false]
      have hex : ∃ i : Fin (n + 1), y₁ i ≠ (x₁ i).2 := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  have hopp : ∀ (b : Bool),
      (fun i ↦ (x₁ i).1) = altPhase b →
        (∏ i : Fin (n + 1),
          if (x₁ i).1 = altPhase (!b) i
          then (if y₁ i = (x₁ i).2 then 1 else 0) else (2 : ℝ≥0∞)⁻¹) =
        ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
    intro b hb
    have hne : ∀ i : Fin (n + 1), (x₁ i).1 ≠ altPhase (!b) i := by
      intro i
      rw [congrFun hb i]
      simp only [altPhase]
      by_cases he : Even i.val <;> cases b <;> simp [he]
    simp [hne]
  rcases hx₁ with hfalse | htrue
  · have hopp' := hopp false hfalse
    simp only [Bool.not_false] at hopp'
    rw [hsame false hfalse, hopp', ← pow_succ']
  · have hopp' := hopp true htrue
    simp only [Bool.not_true] at hopp'
    rw [hopp', hsame true htrue, add_comm, ← pow_succ']

private lemma channelOutputPMF_phaseCollimatedIC (n : ℕ) (y₁ : Fin (n + 1) → Bool) :
    channelOutputPMF (processPrefixPMF phaseFlipLaw (n + 1))
      (effectiveChannel₁ (stationaryMemorylessIC phaseCollimatedIC)
        (processPrefixPMF phaseFlipLaw) (n + 1)) y₁ =
      ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := by
  rw [channelOutputPMF_apply_fintype, ← (splitBoolPairTuple (n + 1)).symm.sum_comp,
    Fintype.sum_prod_type]
  have hinner : ∀ p₁ : Fin (n + 1) → Bool,
      (∑ u₁ : Fin (n + 1) → Bool,
        processPrefixPMF phaseFlipLaw (n + 1) ((splitBoolPairTuple (n + 1)).symm (p₁, u₁)) *
        effectiveChannel₁ (stationaryMemorylessIC phaseCollimatedIC)
          (processPrefixPMF phaseFlipLaw) (n + 1)
          ((splitBoolPairTuple (n + 1)).symm (p₁, u₁)) y₁) =
      if isAltPhase p₁ then (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) else 0 := by
    intro p₁
    by_cases hp₁ : isAltPhase p₁
    · simp only [hp₁, ite_true]
      have hterm : ∀ u₁ : Fin (n + 1) → Bool,
          processPrefixPMF phaseFlipLaw (n + 1) ((splitBoolPairTuple (n + 1)).symm (p₁, u₁)) *
          effectiveChannel₁ (stationaryMemorylessIC phaseCollimatedIC)
            (processPrefixPMF phaseFlipLaw) (n + 1)
            ((splitBoolPairTuple (n + 1)).symm (p₁, u₁)) y₁ =
          ((4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n) *
            ((2 : ℝ≥0∞)⁻¹ * (if y₁ = u₁ then 1 else 0) + ((2 : ℝ≥0∞)⁻¹) ^ (n + 2)) := by
        intro u₁
        have hp₁' : isAltPhase (fun i ↦ ((splitBoolPairTuple (n + 1)).symm (p₁, u₁) i).1) := hp₁
        rw [processPrefixPMF_phaseFlipLaw_succ,
          effectiveChannel₁_phaseCollimatedIC_of_isAltPhase n hp₁' y₁]
        simp only [hp₁', ite_true]
        rfl
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_ind : (∑ u₁ : Fin (n + 1) → Bool, (if y₁ = u₁ then (1 : ℝ≥0∞) else 0)) = 1 := by
        rw [Finset.sum_eq_single y₁]
        · simp
        · intro u₁ _ hu₁
          simp [Ne.symm hu₁]
        · intro h
          exact False.elim (h (Finset.mem_univ y₁))
      have hsum_const : (∑ _u₁ : Fin (n + 1) → Bool, ((2 : ℝ≥0∞)⁻¹) ^ (n + 2)) =
          (2 : ℝ≥0∞)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [show n + 2 = n + 1 + 1 by omega, pow_succ, pow_succ, pow_succ,
          show (2 : ℝ≥0∞) ^ n * 2 * (((2 : ℝ≥0∞)⁻¹) ^ n * (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) =
            ((2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞)⁻¹) ^ n) *
              ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ by ring,
          ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_pow,
          one_mul, one_mul]
      rw [hsum_ind, mul_one, hsum_const]
      have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]
      rw [hhalf, mul_one, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
        mul_assoc, pow_succ']
    · simp only [hp₁, ite_false]
      refine Finset.sum_eq_zero fun u₁ _ ↦ ?_
      have hp₁' : ¬ isAltPhase (fun i ↦ ((splitBoolPairTuple (n + 1)).symm (p₁, u₁) i).1) := hp₁
      rw [processPrefixPMF_phaseFlipLaw_succ]
      simp only [hp₁', ite_false, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_filter,
    show Finset.univ.filter isAltPhase = {altPhase false, altPhase true} by
      ext p; simp [isAltPhase],
    Finset.sum_pair (altPhase_false_ne_true n), ← two_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]

private lemma toReal_half_pow (k : ℕ) :
    (((2 : ℝ≥0∞)⁻¹) ^ k).toReal = (2⁻¹ : ℝ) ^ k := by
  rw [ENNReal.toReal_pow]
  norm_num

private lemma log_half_pow (k : ℕ) :
    Real.log ((2⁻¹ : ℝ) ^ k) = -(k : ℝ) * Real.log 2 := by
  rw [Real.log_pow, Real.log_inv]
  ring

private lemma spectralInfMutualInfo₁_phaseCollimatedIC_eq_zero :
    spectralInfMutualInfo₁ (stationaryMemorylessIC phaseCollimatedIC)
      (processPrefixPMF phaseFlipLaw) (processPrefixPMF phaseFlipLaw) = 0 := by
  let W_eff := effectiveChannel₁ (stationaryMemorylessIC phaseCollimatedIC)
    (processPrefixPMF phaseFlipLaw)
  let p := processPrefixPMF phaseFlipLaw
  rw [spectralInfMutualInfo₁_def]
  refine le_antisymm ?_ (spectralInfMutualInfo_nonneg W_eff p)
  let mTop : ∀ n : ℕ, MeasurableSpace ((Fin n → Bool × Bool) × (Fin n → Bool)) := fun _ ↦ ⊤
  rw [spectralInfMutualInfo_def]
  change @ProbabilityTheory.probLiminf _ mTop
    (fun n ↦ @PMF.toMeasure _ (mTop n) (channelJointPMF (p n) (W_eff n)))
    (generalInfoDensity W_eff p) ≤ 0
  refine le_of_forall_pos_le_add fun β hβ ↦ ?_
  rw [zero_add]
  refine @ProbabilityTheory.probLiminf_le_of_not_tendsto _ mTop
    (fun n ↦ @PMF.toMeasure _ (mTop n) (channelJointPMF (p n) (W_eff n)))
    (fun n ↦ inferInstanceAs (IsFiniteMeasure (@PMF.toMeasure _ (mTop n) _)))
    (generalInfoDensity W_eff p)
    ⟨-1, ?_⟩ β ?_
  · refine squeeze_zero (g := fun m : ℕ ↦ Real.exp (-(m : ℝ) * 1))
      (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) ?_
    · cases m with
      | zero =>
          simp
      | succ k =>
          have _ : MeasurableSingletonClass
              ((Fin (k + 1) → Bool × Bool) × (Fin (k + 1) → Bool)) := ⟨fun _ ↦ trivial⟩
          rw [measureReal_channelJointPMF_eq_sum]
          have hsub :
              (∑ z : (Fin (k + 1) → Bool × Bool) × (Fin (k + 1) → Bool),
                {z | generalInfoDensity W_eff p (k + 1) z < -1}.indicator
                  (fun z ↦ (channelJointPMF (p (k + 1)) (W_eff (k + 1)) z).toReal) z) ≤
              ∑ z : (Fin (k + 1) → Bool × Bool) × (Fin (k + 1) → Bool),
                if generalInfoDensity W_eff p (k + 1) z < -1
                then (channelJointPMF (p (k + 1)) (W_eff (k + 1)) z).toReal else 0 := by
            refine Finset.sum_le_sum fun z _ ↦ ?_
            by_cases hz : generalInfoDensity W_eff p (k + 1) z < -1 <;> simp [hz]
          exact hsub.trans (prob_generalInfoDensity_lt_neg_le (Nat.succ_pos k))
    · exact (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).congr fun m ↦ by
          simp [mul_one]
  · intro htend
    have hge : ∀ k : ℕ, 1 ≤ k →
        (4⁻¹ : ℝ) ≤
          (@PMF.toMeasure _ (mTop (k + 1))
            (channelJointPMF (p (k + 1)) (W_eff (k + 1)))).real
            {z | generalInfoDensity W_eff p (k + 1) z < β} := by
      intro k hk
      have _ : MeasurableSingletonClass
          ((Fin (k + 1) → Bool × Bool) × (Fin (k + 1) → Bool)) := ⟨fun _ ↦ trivial⟩
      rw [measureReal_channelJointPMF_eq_sum, Fintype.sum_prod_type]
      have hterm_ge : ∀ x₁ : Fin (k + 1) → Bool × Bool,
          (p (k + 1) x₁).toReal * 4⁻¹ ≤
            ∑ y₁ : Fin (k + 1) → Bool,
              {z : (Fin (k + 1) → Bool × Bool) × (Fin (k + 1) → Bool) |
                generalInfoDensity W_eff p (k + 1) z < β}.indicator
                (fun z ↦ (channelJointPMF (p (k + 1)) (W_eff (k + 1)) z).toReal) (x₁, y₁) := by
        intro x₁
        by_cases hx₁ : isAltPhase (fun i ↦ (x₁ i).1)
        · have hy_sum :
              (∑ y₁ : Fin (k + 1) → Bool,
                {z : (Fin (k + 1) → Bool × Bool) × (Fin (k + 1) → Bool) |
                  generalInfoDensity W_eff p (k + 1) z < β}.indicator
                  (fun z ↦ (channelJointPMF (p (k + 1)) (W_eff (k + 1)) z).toReal) (x₁, y₁)) ≥
              ∑ y₁ : Fin (k + 1) → Bool,
                if y₁ ≠ (fun i ↦ (x₁ i).2)
                then (p (k + 1) x₁).toReal * ((2⁻¹ : ℝ) ^ (k + 2)) else 0 := by
            refine Finset.sum_le_sum fun y₁ _ ↦ ?_
            split_ifs with hy₁
            · have hdens : generalInfoDensity W_eff p (k + 1) (x₁, y₁) < β := by
                rw [generalInfoDensity_def]
                have hw_eval : (W_eff (k + 1) x₁ y₁).toReal = (2⁻¹ : ℝ) ^ (k + 2) := by
                  dsimp [W_eff]
                  rw [effectiveChannel₁_phaseCollimatedIC_of_isAltPhase k hx₁ y₁]
                  simp only [hy₁, ite_false, mul_zero, zero_add, toReal_half_pow]
                have hq_eval : (channelOutputPMF (p (k + 1)) (W_eff (k + 1)) y₁).toReal =
                    (2⁻¹ : ℝ) ^ (k + 1) := by
                  dsimp [W_eff, p]
                  rw [channelOutputPMF_phaseCollimatedIC, toReal_half_pow]
                rw [hw_eval, hq_eval, pow_succ, mul_div_cancel_left₀ _ (by positivity)]
                have hneg : Real.log (2⁻¹ : ℝ) < 0 := by
                  rw [Real.log_inv]
                  exact neg_lt_zero.mpr (Real.log_pos one_lt_two)
                have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
                exact (mul_neg_of_pos_of_neg hpos hneg).trans hβ
              rw [Set.indicator_of_mem hdens, channelJointPMF_apply, ENNReal.toReal_mul]
              have hw_eval : (W_eff (k + 1) x₁ y₁).toReal = (2⁻¹ : ℝ) ^ (k + 2) := by
                dsimp [W_eff]
                rw [effectiveChannel₁_phaseCollimatedIC_of_isAltPhase k hx₁ y₁]
                simp only [hy₁, ite_false, mul_zero, zero_add, toReal_half_pow]
              rw [hw_eval]
            · exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
          have hcard_ne :
              (∑ y₁ : Fin (k + 1) → Bool,
                if y₁ ≠ (fun i ↦ (x₁ i).2)
                then (p (k + 1) x₁).toReal * ((2⁻¹ : ℝ) ^ (k + 2)) else 0) =
              (p (k + 1) x₁).toReal * (((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2))) := by
            rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_ne',
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
              Nat.cast_one]
            ring
          have hquarter : (4⁻¹ : ℝ) ≤ ((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2)) := by
            have hpow_le : (2⁻¹ : ℝ) ^ (k + 2) ≤ (2⁻¹ : ℝ) ^ 3 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hpow : (2 : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (k + 2) = 2⁻¹ := by
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (2⁻¹ : ℝ), ← mul_assoc, ← mul_pow]
              norm_num
            have hsimp : ((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2)) =
                2⁻¹ - (2⁻¹ : ℝ) ^ (k + 2) := by
              rw [sub_mul, one_mul, hpow]
            rw [hsimp]
            norm_num at hpow_le
            linarith
          exact (mul_le_mul_of_nonneg_left hquarter ENNReal.toReal_nonneg).trans
            (hcard_ne ▸ hy_sum)
        · have hp0 : (p (k + 1) x₁).toReal = 0 := by
            dsimp [p]
            rw [processPrefixPMF_phaseFlipLaw_succ]
            simp only [hx₁, ite_false, ENNReal.toReal_zero]
          rw [hp0, zero_mul]
          exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
      calc (4⁻¹ : ℝ) = (∑ x₁ : Fin (k + 1) → Bool × Bool, (p (k + 1) x₁).toReal) * 4⁻¹ := by
            rw [PMF.sum_toReal_eq_one (p (k + 1)), one_mul]
        _ = ∑ x₁ : Fin (k + 1) → Bool × Bool, (p (k + 1) x₁).toReal * 4⁻¹ := Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun x₁ _ ↦ hterm_ge x₁
    have hshift :
        Tendsto (fun k : ℕ ↦
          (@PMF.toMeasure _ (mTop (k + 1))
            (channelJointPMF (p (k + 1)) (W_eff (k + 1)))).real
            {z | generalInfoDensity W_eff p (k + 1) z < β}) atTop (𝓝 0) :=
      htend.comp (tendsto_add_atTop_nat 1)
    have h14 : (4⁻¹ : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hshift fun k ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have _ : MeasurableSingletonClass
              ((Fin 1 → Bool × Bool) × (Fin 1 → Bool)) := ⟨fun _ ↦ trivial⟩
          rw [measureReal_channelJointPMF_eq_sum, Fintype.sum_prod_type]
          calc (4⁻¹ : ℝ) = (∑ x₁ : Fin 1 → Bool × Bool, (p 1 x₁).toReal) * 4⁻¹ := by
                rw [PMF.sum_toReal_eq_one (p 1), one_mul]
            _ = ∑ x₁ : Fin 1 → Bool × Bool, (p 1 x₁).toReal * 4⁻¹ := Finset.sum_mul _ _ _
            _ ≤ _ := Finset.sum_le_sum fun x₁ _ ↦ by
                by_cases hx₁ : isAltPhase (fun i ↦ (x₁ i).1)
                · refine (mul_le_mul_of_nonneg_left (show (4⁻¹ : ℝ) ≤
                      ((2 : ℝ) ^ 1 - 1) * ((2⁻¹ : ℝ) ^ 2) by norm_num)
                    ENNReal.toReal_nonneg).trans ?_
                  have hcard_ne :
                      (p 1 x₁).toReal * (((2 : ℝ) ^ 1 - 1) * ((2⁻¹ : ℝ) ^ 2)) =
                      ∑ y₁ : Fin 1 → Bool,
                        if y₁ ≠ (fun i ↦ (x₁ i).2)
                        then (p 1 x₁).toReal * ((2⁻¹ : ℝ) ^ 2) else 0 := by
                    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_ne',
                      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
                    norm_num
                  rw [hcard_ne]
                  refine Finset.sum_le_sum fun y₁ _ ↦ ?_
                  split_ifs with hy₁
                  · have hdens : generalInfoDensity W_eff p 1 (x₁, y₁) < β := by
                      rw [generalInfoDensity_def]
                      have hw_eval : (W_eff 1 x₁ y₁).toReal = (2⁻¹ : ℝ) ^ 2 := by
                        dsimp [W_eff]
                        rw [effectiveChannel₁_phaseCollimatedIC_of_isAltPhase 0 hx₁ y₁]
                        simp only [hy₁, ite_false, mul_zero, zero_add, toReal_half_pow]
                      have hq_eval : (channelOutputPMF (p 1) (W_eff 1) y₁).toReal =
                          (2⁻¹ : ℝ) ^ 1 := by
                        dsimp [W_eff, p]
                        rw [channelOutputPMF_phaseCollimatedIC, toReal_half_pow]
                      rw [hw_eval, hq_eval]
                      norm_num
                      rw [one_div, Real.log_inv]
                      linarith [Real.log_pos one_lt_two]
                    rw [Set.indicator_of_mem hdens, channelJointPMF_apply, ENNReal.toReal_mul]
                    have hw_eval : (W_eff 1 x₁ y₁).toReal = (2⁻¹ : ℝ) ^ 2 := by
                      dsimp [W_eff]
                      rw [effectiveChannel₁_phaseCollimatedIC_of_isAltPhase 0 hx₁ y₁]
                      simp only [hy₁, ite_false, mul_zero, zero_add, toReal_half_pow]
                    rw [hw_eval]
                  · exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
                · have hp0 : (p 1 x₁).toReal = 0 := by
                    dsimp [p]
                    rw [processPrefixPMF_phaseFlipLaw_succ]
                    simp only [hx₁, ite_false, ENNReal.toReal_zero]
                  rw [hp0, zero_mul]
                  exact Finset.sum_nonneg fun _ _ ↦
                    Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
        · exact hge k hk
    norm_num at h14

private lemma tendsto_mutualInfoRate_phaseCollimatedIC :
    Tendsto
      (fun n : ℕ ↦
        channelMutualInfoNat (processPrefixPMF phaseFlipLaw n)
          (effectiveChannel₁ (stationaryMemorylessIC phaseCollimatedIC)
            (processPrefixPMF phaseFlipLaw) n) / (n : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.log 2)) := by
  let W_eff := effectiveChannel₁ (stationaryMemorylessIC phaseCollimatedIC)
    (processPrefixPMF phaseFlipLaw)
  let p := processPrefixPMF phaseFlipLaw
  rw [← tendsto_add_atTop_iff_nat 1]
  change Tendsto
    (fun k : ℕ ↦ channelMutualInfoNat (p (k + 1)) (W_eff (k + 1)) / ((k + 1 : ℕ) : ℝ))
    atTop (𝓝 ((1 / 2 : ℝ) * Real.log 2))
  have hformula : ∀ k : ℕ,
      channelMutualInfoNat (p (k + 1)) (W_eff (k + 1)) / ((k + 1 : ℕ) : ℝ) =
        Real.log 2 +
          ((2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) * Real.log (2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) +
            ((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2) * Real.log ((2⁻¹ : ℝ) ^ (k + 2)))) /
            ((k + 1 : ℕ) : ℝ) := by
    intro k
    rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
    have hH_out : pmfShannonEntropyReal (channelOutputPMF (p (k + 1)) (W_eff (k + 1))) =
        ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [pmfShannonEntropyReal_def]
      have hterm : ∀ y₁ : Fin (k + 1) → Bool,
          Real.negMulLog ((channelOutputPMF (p (k + 1)) (W_eff (k + 1)) y₁).toReal) =
            -((2⁻¹ : ℝ) ^ (k + 1) * (-(k + 1 : ℕ) * Real.log 2)) := by
        intro y₁
        dsimp [W_eff, p]
        rw [channelOutputPMF_phaseCollimatedIC, toReal_half_pow, Real.negMulLog, log_half_pow]
        ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : ((2 : ℝ) ^ (k + 1)) * ((2⁻¹ : ℝ) ^ (k + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      calc ((2 : ℝ) ^ (k + 1)) * -((2⁻¹ : ℝ) ^ (k + 1) * (-((k + 1 : ℕ) : ℝ) * Real.log 2))
          = (((2 : ℝ) ^ (k + 1)) * ((2⁻¹ : ℝ) ^ (k + 1))) * (((k + 1 : ℕ) : ℝ) * Real.log 2) := by
            ring
        _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by rw [h2, one_mul]
    have hH_cond : ∀ x₁ : Fin (k + 1) → Bool × Bool,
        isAltPhase (fun i ↦ (x₁ i).1) →
          pmfShannonEntropyReal (W_eff (k + 1) x₁) =
            -((2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) * Real.log (2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) +
              ((2 : ℝ) ^ (k + 1) - 1) *
                ((2⁻¹ : ℝ) ^ (k + 2) * Real.log ((2⁻¹ : ℝ) ^ (k + 2)))) := by
      intro x₁ hx₁
      rw [pmfShannonEntropyReal_def]
      let u₁ : Fin (k + 1) → Bool := fun i ↦ (x₁ i).2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₁)]
      have hself : Real.negMulLog ((W_eff (k + 1) x₁ u₁).toReal) =
          -((2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) * Real.log (2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2))) := by
        have hu₁_eq :
            (if u₁ = fun i ↦ (x₁ i).2 then (1 : ℝ≥0∞) else 0) = 1 := by
          simp [u₁]
        dsimp [W_eff]
        rw [effectiveChannel₁_phaseCollimatedIC_of_isAltPhase k hx₁ u₁, hu₁_eq, mul_one,
          ENNReal.toReal_add (by norm_num) (ENNReal.pow_ne_top (by norm_num)),
          toReal_half_pow, Real.negMulLog]
        norm_num
        ring
      have hrest :
          (∑ y₁ ∈ Finset.univ.erase u₁, Real.negMulLog ((W_eff (k + 1) x₁ y₁).toReal)) =
          -((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2) * Real.log ((2⁻¹ : ℝ) ^ (k + 2))) := by
        have hpt : ∀ y₁ ∈ Finset.univ.erase u₁,
            Real.negMulLog ((W_eff (k + 1) x₁ y₁).toReal) =
              -((2⁻¹ : ℝ) ^ (k + 2) * Real.log ((2⁻¹ : ℝ) ^ (k + 2))) := by
          intro y₁ hy₁
          have hne : y₁ ≠ fun i ↦ (x₁ i).2 := (Finset.mem_erase.mp hy₁).1
          have hy₁_eq : (if y₁ = fun i ↦ (x₁ i).2 then (1 : ℝ≥0∞) else 0) = 0 := by simp [hne]
          dsimp [W_eff]
          rw [effectiveChannel₁_phaseCollimatedIC_of_isAltPhase k hx₁ y₁, hy₁_eq,
            mul_zero, zero_add, toReal_half_pow, Real.negMulLog]
          ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]
        ring
      rw [hself, hrest]
      ring
    have hsum_cond :
        (∑ x₁ : Fin (k + 1) → Bool × Bool,
          (p (k + 1) x₁).toReal * pmfShannonEntropyReal (W_eff (k + 1) x₁)) =
        -((2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) * Real.log (2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) +
          ((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2) * Real.log ((2⁻¹ : ℝ) ^ (k + 2)))) := by
      have hpt : ∀ x₁ : Fin (k + 1) → Bool × Bool,
          (p (k + 1) x₁).toReal * pmfShannonEntropyReal (W_eff (k + 1) x₁) =
          (p (k + 1) x₁).toReal *
            (-((2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) * Real.log (2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) +
              ((2 : ℝ) ^ (k + 1) - 1) *
                ((2⁻¹ : ℝ) ^ (k + 2) * Real.log ((2⁻¹ : ℝ) ^ (k + 2))))) := by
        intro x₁
        by_cases hx₁ : isAltPhase (fun i ↦ (x₁ i).1)
        · rw [hH_cond x₁ hx₁]
        · have hp0 : (p (k + 1) x₁).toReal = 0 := by
            dsimp [p]
            rw [processPrefixPMF_phaseFlipLaw_succ]
            simp only [hx₁, ite_false, ENNReal.toReal_zero]
          rw [hp0, zero_mul, zero_mul]
      simp_rw [hpt, ← Finset.sum_mul, PMF.sum_toReal_eq_one (p (k + 1)), one_mul]
    rw [hH_out, hsum_cond]
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk_ne]
    ring
  simp_rw [hformula]
  have hpow0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  have hterm1 :
      Tendsto (fun k : ℕ ↦
        ((2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) * Real.log (2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2))) /
          ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnum :
        Tendsto (fun k : ℕ ↦
          (2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)) * Real.log (2⁻¹ + (2⁻¹ : ℝ) ^ (k + 2)))
          atTop (𝓝 ((2⁻¹ + 0) * Real.log (2⁻¹ + 0))) := by
      have hlog : ContinuousAt Real.log ((2⁻¹ : ℝ) + 0) :=
        Real.continuousAt_log (by norm_num)
      exact (tendsto_const_nhds.add hpow0).mul
        (hlog.tendsto.comp (tendsto_const_nhds.add hpow0))
    have hden : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact hnum.div_atTop hden
  have hterm2 :
      Tendsto (fun k : ℕ ↦
        (((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2) * Real.log ((2⁻¹ : ℝ) ^ (k + 2)))) /
          ((k + 1 : ℕ) : ℝ)) atTop (𝓝 (-(1 / 2 : ℝ) * Real.log 2)) := by
    have hrew : ∀ k : ℕ,
        (((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2) * Real.log ((2⁻¹ : ℝ) ^ (k + 2)))) /
          ((k + 1 : ℕ) : ℝ) =
        -(2⁻¹ - (2⁻¹ : ℝ) ^ (k + 2)) *
          ((((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) * Real.log 2 := by
      intro k
      rw [log_half_pow]
      have hpow : (2 : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (k + 2) = 2⁻¹ := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ (2⁻¹ : ℝ), ← mul_assoc, ← mul_pow]
        norm_num
      have h2 : ((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2)) =
          2⁻¹ - (2⁻¹ : ℝ) ^ (k + 2) := by
        rw [sub_mul, one_mul, hpow]
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      calc (((2 : ℝ) ^ (k + 1) - 1) *
              ((2⁻¹ : ℝ) ^ (k + 2) * (-(((k + 1 : ℕ) : ℝ) + 1) * Real.log 2))) /
              ((k + 1 : ℕ) : ℝ)
          = -(((2 : ℝ) ^ (k + 1) - 1) * ((2⁻¹ : ℝ) ^ (k + 2))) *
              ((((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) * Real.log 2 := by ring
        _ = -(2⁻¹ - (2⁻¹ : ℝ) ^ (k + 2)) *
              ((((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) * Real.log 2 := by rw [h2]
    simp_rw [hrew]
    have hratio :
        Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hsplit : ∀ k : ℕ,
          (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) = 1 + 1 / ((k + 1 : ℕ) : ℝ) := fun k ↦ by
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk]
      simp_rw [hsplit]
      have hinv0 : Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using tendsto_const_nhds.add hinv0
    have hlim := (((tendsto_const_nhds (x := (2⁻¹ : ℝ))).sub hpow0).neg.mul hratio).mul_const
      (Real.log 2)
    simpa [one_div] using hlim
  have htot := (tendsto_const_nhds (x := Real.log 2)).add (hterm1.add hterm2)
  have hlim : Real.log 2 + (0 + -(1 / 2 : ℝ) * Real.log 2) = (1 / 2 : ℝ) * Real.log 2 := by ring
  rw [hlim] at htot
  exact htot.congr fun k ↦ by ring

/-- **Counterexample to Unrepaired Section III.B Eqs. (18)–(19)**
(`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:494-505`):
there exist finite alphabets, a stationary memoryless two-user interference channel
`stationaryMemorylessIC w`, and two independent stationary shift-ergodic Markov chains `μ₁, μ₂`
(each a period-$2$ phase-alternating chain with i.i.d. uniform payload bits on `Bool × Bool`)
such that the spectral inf-mutual information rate $\underline{I}({\bf X}_1; {\bf Y}_1) = 0$ is
strictly smaller than the normalized mutual-information rate limit
$\lim_{n \to \infty} \frac{1}{n} I(X_1^n; Y_1^n) = \frac{1}{2} \log 2$. -/
theorem exists_independent_ergodic_markov_spectralInfMutualInfo_lt_limit_mutualInfo :
    ∃ (X₁ X₂ Y₁ Y₂ : Type)
      (_ : Fintype X₁) (_ : Fintype X₂) (_ : Fintype Y₁) (_ : Fintype Y₂)
      (_ : MeasurableSpace X₁) (_ : MeasurableSingletonClass X₁)
      (_ : MeasurableSpace X₂) (_ : MeasurableSingletonClass X₂)
      (_ : MeasurableSpace Y₁) (_ : MeasurableSingletonClass Y₁)
      (_ : MeasurableSpace Y₂) (_ : MeasurableSingletonClass Y₂)
      (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
      (π₁ : Measure X₁) (_ : IsProbabilityMeasure π₁)
      (K₁ : Kernel X₁ X₁) (_ : IsMarkovKernel K₁)
      (π₂ : Measure X₂) (_ : IsProbabilityMeasure π₂)
      (K₂ : Kernel X₂ X₂) (_ : IsMarkovKernel K₂),
      K₁.Invariant π₁ ∧ K₂.Invariant π₂ ∧
      MeasurePreserving (shift X₁) (markovChainLaw π₁ K₁) (markovChainLaw π₁ K₁) ∧
      MeasurePreserving (shift X₂) (markovChainLaw π₂ K₂) (markovChainLaw π₂ K₂) ∧
      Ergodic (shift X₁) (markovChainLaw π₁ K₁) ∧
      Ergodic (shift X₂) (markovChainLaw π₂ K₂) ∧
      ∃ L : ℝ,
        Tendsto
          (fun n : ℕ ↦
            channelMutualInfoNat (processPrefixPMF (markovChainLaw π₁ K₁) n)
              (effectiveChannel₁ (stationaryMemorylessIC w)
                (processPrefixPMF (markovChainLaw π₂ K₂)) n) / (n : ℝ))
          atTop (𝓝 L) ∧
        spectralInfMutualInfo₁ (stationaryMemorylessIC w)
          (processPrefixPMF (markovChainLaw π₁ K₁))
          (processPrefixPMF (markovChainLaw π₂ K₂)) < L := by
  have herg : Ergodic (shift (Bool × Bool)) phaseFlipLaw :=
    invariant_phaseFlipKernel.ergodic_markovChainLaw_of_isIrreducible
  refine ⟨Bool × Bool, Bool × Bool, Bool, Bool,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    phaseCollimatedIC,
    phaseFlipUniformInit, instIsProbabilityMeasurePhaseFlipUniformInit,
    phaseFlipKernel, instIsMarkovKernelPhaseFlipKernel,
    phaseFlipUniformInit, instIsProbabilityMeasurePhaseFlipUniformInit,
    phaseFlipKernel, instIsMarkovKernelPhaseFlipKernel,
    invariant_phaseFlipKernel, invariant_phaseFlipKernel,
    herg.toMeasurePreserving, herg.toMeasurePreserving,
    herg, herg,
    (1 / 2 : ℝ) * Real.log 2,
    tendsto_mutualInfoRate_phaseCollimatedIC, ?_⟩
  change spectralInfMutualInfo₁ (stationaryMemorylessIC phaseCollimatedIC)
    (processPrefixPMF phaseFlipLaw) (processPrefixPMF phaseFlipLaw) <
    (1 / 2 : ℝ) * Real.log 2
  rw [spectralInfMutualInfo₁_phaseCollimatedIC_eq_zero]
  exact mul_pos (by norm_num) (Real.log_pos one_lt_two)

/-- **Explicit Negation of Unrepaired Section III.B Eqs. (18)–(19)**: it is false that
for every stationary memoryless interference channel and every pair of independent stationary
shift-ergodic Markov chains, the normalized mutual information rate converges to the spectral
inf-mutual information rate. -/
theorem not_forall_independent_ergodic_markov_spectralInfMutualInfo_eq_limit_mutualInfo :
    ¬ (∀ (X₁ X₂ Y₁ Y₂ : Type)
      [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
      [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
      [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
      [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
      [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
      (w : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂))
      (π₁ : Measure X₁) [IsProbabilityMeasure π₁]
      (K₁ : Kernel X₁ X₁) [IsMarkovKernel K₁]
      (π₂ : Measure X₂) [IsProbabilityMeasure π₂]
      (K₂ : Kernel X₂ X₂) [IsMarkovKernel K₂],
      K₁.Invariant π₁ → K₂.Invariant π₂ →
      MeasurePreserving (shift X₁) (markovChainLaw π₁ K₁) (markovChainLaw π₁ K₁) →
      MeasurePreserving (shift X₂) (markovChainLaw π₂ K₂) (markovChainLaw π₂ K₂) →
      Ergodic (shift X₁) (markovChainLaw π₁ K₁) →
      Ergodic (shift X₂) (markovChainLaw π₂ K₂) →
      Tendsto
        (fun n : ℕ ↦
          channelMutualInfoNat (processPrefixPMF (markovChainLaw π₁ K₁) n)
            (effectiveChannel₁ (stationaryMemorylessIC w)
              (processPrefixPMF (markovChainLaw π₂ K₂)) n) / (n : ℝ))
        atTop
        (𝓝 (spectralInfMutualInfo₁ (stationaryMemorylessIC w)
          (processPrefixPMF (markovChainLaw π₁ K₁))
          (processPrefixPMF (markovChainLaw π₂ K₂))))) := by
  intro hAll
  obtain ⟨X₁, X₂, Y₁, Y₂, _, _, _, _, _, _, _, _, _, _, _, _,
    w, π₁, _, K₁, _, π₂, _, K₂, _, hInv₁, hInv₂, hMP₁, hMP₂, hErg₁, hErg₂,
    L, hTend, hLt⟩ :=
    exists_independent_ergodic_markov_spectralInfMutualInfo_lt_limit_mutualInfo
  have hEq := tendsto_nhds_unique hTend
    (hAll X₁ X₂ Y₁ Y₂ w π₁ K₁ π₂ K₂ hInv₁ hInv₂ hMP₁ hMP₂ hErg₁ hErg₂)
  linarith

end PeriodTwoCounterexample

section RepairedMarkovNonVacuity

private def iidUniformBoolKernel : Kernel Bool Bool :=
  Kernel.const Bool MeasureTheory.uniformBoolMeasure

private instance instIsMarkovKernelIIDUniformBoolKernel :
    IsMarkovKernel iidUniformBoolKernel :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure MeasureTheory.uniformBoolMeasure)⟩

private lemma invariant_iidUniformBoolKernel :
    iidUniformBoolKernel.Invariant MeasureTheory.uniformBoolMeasure := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton b) iidUniformBoolKernel.aemeasurable]
  simp only [iidUniformBoolKernel, Kernel.const_apply, MeasureTheory.lintegral_const,
    measure_univ, mul_one]

private lemma markovChainLaw_iidUniformBoolKernel_eq_infinitePi :
    markovChainLaw MeasureTheory.uniformBoolMeasure iidUniformBoolKernel =
      Measure.infinitePi (fun _ : ℕ ↦ MeasureTheory.uniformBoolMeasure) := by
  let μ_iid : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ MeasureTheory.uniformBoolMeasure
  have hX_meas : ∀ n : ℕ, AEMeasurable (fun (ω : ℕ → Bool) ↦ ω n) μ_iid :=
    fun n ↦ (measurable_pi_apply n).aemeasurable
  have hLaw : HasLaw (fun (ω : ℕ → Bool) (n : ℕ) ↦ ω n)
      (markovChainLaw MeasureTheory.uniformBoolMeasure iidUniformBoolKernel) μ_iid := by
    refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (ν := MeasureTheory.uniformBoolMeasure) (κ := iidUniformBoolKernel)
      (X := fun n (ω : ℕ → Bool) ↦ ω n) (μ := μ_iid) hX_meas).mpr fun n w ↦ ?_
    have hmeas_eval : Measurable (fun (ω : ℕ → Bool) (i : Fin (n + 1)) ↦ ω i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    rw [prefixLaw_def, blockLaw_def, Measure.map_apply hmeas_eval (measurableSet_singleton w)]
    have hpre : ((fun (ω : ℕ → Bool) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {w}) =
        (Finset.range (n + 1) : Set ℕ).pi
          (fun j ↦ if h : j < n + 1 then {w ⟨j, h⟩} else Set.univ) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range, funext_iff]
      refine ⟨fun h j hj ↦ ?_, fun h ⟨j, hj⟩ ↦ ?_⟩
      · rw [dite_eq_left hj, Set.mem_singleton_iff]
        exact h ⟨j, hj⟩
      · have h1 := h j hj
        rwa [dite_eq_left hj, Set.mem_singleton_iff] at h1
    have hmeas_cyl : ∀ j ∈ (Finset.range (n + 1) : Set ℕ),
        MeasurableSet (if h : j < n + 1 then {w ⟨j, h⟩} else Set.univ) := by
      intro j hj
      rw [dite_eq_left (Finset.mem_range.mp hj)]
      exact measurableSet_singleton _
    rw [hpre, Measure.infinitePi_pi _ hmeas_cyl, ← Fin.prod_univ_eq_prod_range]
    have hprod_lhs : (∏ i : Fin (n + 1),
        MeasureTheory.uniformBoolMeasure
          (if h : i.1 < n + 1 then {w ⟨i.1, h⟩} else Set.univ)) =
        ∏ i : Fin (n + 1), MeasureTheory.uniformBoolMeasure {w i} := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [dite_eq_left i.isLt]
    rw [hprod_lhs, Fin.prod_univ_succ]
    simp [iidUniformBoolKernel]
  exact hLaw.map_eq.symm.trans Measure.map_id

/-- **Non-vacuity witness for repaired Section III.B convergence**: exhibits an explicit stationary
Markov chain on `Bool` (`markovChainLaw MeasureTheory.uniformBoolMeasure iidUniformBoolKernel`)
and a stationary memoryless interference channel satisfying all hypotheses of
`tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_isWeaklyMixing`,
`tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_jointErgodic`, and their User 2 counterparts
simultaneously. -/
theorem nonvacuity_repaired_markovRate_weaklyMixing :
    ∃ (w : DiscreteChannel (Bool × Bool) (Bool × Bool))
      (π : Measure Bool) (_ : IsProbabilityMeasure π)
      (K : Kernel Bool Bool) (_ : IsMarkovKernel K),
      K.Invariant π ∧
      Ergodic (shift Bool) (markovChainLaw π K) ∧
      IsWeaklyMixing (shift Bool) (markovChainLaw π K) ∧
      Tendsto
        (fun n : ℕ ↦
          channelMutualInfoNat (processPrefixPMF (markovChainLaw π K) n)
            (effectiveChannel₁ (stationaryMemorylessIC w)
              (processPrefixPMF (markovChainLaw π K)) n) / (n : ℝ))
        atTop
        (𝓝 (spectralInfMutualInfo₁ (stationaryMemorylessIC w)
          (processPrefixPMF (markovChainLaw π K))
          (processPrefixPMF (markovChainLaw π K)))) := by
  have hwm : IsWeaklyMixing (shift Bool)
      (markovChainLaw MeasureTheory.uniformBoolMeasure iidUniformBoolKernel) := by
    rw [markovChainLaw_iidUniformBoolKernel_eq_infinitePi]
    exact Measure.isWeaklyMixing_shift_infinitePi_const MeasureTheory.uniformBoolMeasure
  have herg : Ergodic (shift Bool)
      (markovChainLaw MeasureTheory.uniformBoolMeasure iidUniformBoolKernel) := hwm.ergodic
  let w : DiscreteChannel (Bool × Bool) (Bool × Bool) := fun x ↦ PMF.pure x
  refine ⟨w, MeasureTheory.uniformBoolMeasure, inferInstance, iidUniformBoolKernel,
    instIsMarkovKernelIIDUniformBoolKernel, invariant_iidUniformBoolKernel, herg, hwm,
    tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_isWeaklyMixing w
      (markovChainLaw MeasureTheory.uniformBoolMeasure iidUniformBoolKernel) herg
      (markovChainLaw MeasureTheory.uniformBoolMeasure iidUniformBoolKernel) hwm⟩

end RepairedMarkovNonVacuity

end Papers.arxiv_1310_1536
