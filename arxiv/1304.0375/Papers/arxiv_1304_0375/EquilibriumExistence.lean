module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Existence of equilibrium
   for an abstract economy with private information and a countable space of actions",
   arXiv:1304.0375, https://arxiv.org/abs/1304.0375. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.Atomless
public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Papers.arxiv_1304_0375.AbstractEconomy
public import Papers.arxiv_1304_0375.SelectionDistributions

/-!
# Equilibrium Existence for Abstract Economies with Private Information

This module formalizes Section 5 (Theorems 3 and 4) of Monica Patriche, *Existence of equilibrium
for an abstract economy with private information and a countable space of actions*
(`arXiv:1304.0375`), under standard Lean axioms, together with formal refutations of the literal
inconsistent hypotheses in the source paper and sharp repaired existence theorems.

## Main declarations

- `Papers.«arxiv-1304.0375».exists_measurableSet_mem_measure_zero_of_isAtomless`,
  `Papers.«arxiv-1304.0375».exists_marginal_mem_measurableSet_measure_zero_of_isAtomless_pi`:
  existence of measurable null sets containing a point under atomless finite measures and
  finite-product atomless probability measures.
- `Papers.«arxiv-1304.0375».literal_theorem4_inconsistent`,
  `Papers.«arxiv-1304.0375».literal_theorem3_inconsistent`: formal inconsistency proofs for the
  literal hypotheses of Theorems 3 and 4 on atomless spaces.
- `Papers.«arxiv-1304.0375».upperHemicontinuousOn_univ_pi`,
  `Papers.«arxiv-1304.0375».upperHemicontinuousOn_piecewise_of_subset`: finite-product upper
  hemicontinuity for compact-valued correspondences and refined piecewise pasting.
- `Papers.«arxiv-1304.0375».exists_selectionDistFixedPoint`: general fixed-point and measurable
  selection existence for correspondences of selection distributions over atomless marginals.
- `Papers.«arxiv-1304.0375».exists_equilibrium_of_selector`,
  `Papers.«arxiv-1304.0375».exists_equilibrium_of_upperHemicontinuous`: repaired equilibrium
  existence theorems corresponding to Theorems 4 and 3.
-/

public section

namespace Papers.arxiv_1304_0375

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction Papers.arxiv_1304_0375

section AtomlessNullSets

private lemma exists_measurableSet_subset_mem_measure_zero_of_isAtomless
    {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν] [IsAtomless ν]
    {E : Set Z} (hE_meas : MeasurableSet E) {z₀ : Z} (hz₀ : z₀ ∈ E) :
    ∃ S : Set Z, MeasurableSet S ∧ S ⊆ E ∧ z₀ ∈ S ∧ ν S = 0 := by
  classical
  let c : ℝ≥0∞ := ν E
  let P : ℕ → Type _ := fun n ↦
    {B : Set Z // MeasurableSet B ∧ B ⊆ E ∧ z₀ ∈ B ∧ ν B = (2⁻¹ : ℝ≥0∞) ^ n * c}
  let chain : ∀ n : ℕ, P n := Nat.rec
    ⟨E, hE_meas, Subset.rfl, hz₀, by simp [c]⟩
    fun n ⟨B, hBm, hBE, hz₀B, hνB⟩ ↦ by
      have hpow_le : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * c ≤ ν B := by
        rw [hνB, pow_succ]
        calc (2⁻¹ : ℝ≥0∞) ^ n * 2⁻¹ * c
            ≤ (2⁻¹ : ℝ≥0∞) ^ n * 1 * c := by gcongr; norm_num
          _ = (2⁻¹ : ℝ≥0∞) ^ n * c := by rw [mul_one]
      have hstep := IsAtomless.exists_subset_measure_eq hBm hpow_le
      let C : Set Z := Classical.choose hstep
      have hC := Classical.choose_spec hstep
      refine ⟨if z₀ ∈ C then C else B \ C, ?_, ?_, ?_, ?_⟩
      · by_cases hz₀C : z₀ ∈ C
        · simp only [hz₀C, ↓reduceIte]; exact hC.1
        · simp only [hz₀C, ↓reduceIte]; exact hBm.diff hC.1
      · by_cases hz₀C : z₀ ∈ C
        · simp only [hz₀C, ↓reduceIte]; exact hC.2.1.trans hBE
        · simp only [hz₀C, ↓reduceIte]; exact Set.sdiff_subset.trans hBE
      · by_cases hz₀C : z₀ ∈ C
        · simp only [hz₀C, ↓reduceIte]
        · simp only [hz₀C, ↓reduceIte]; exact ⟨hz₀B, hz₀C⟩
      · by_cases hz₀C : z₀ ∈ C
        · simp only [hz₀C, ↓reduceIte]; exact hC.2.2
        · simp only [hz₀C, ↓reduceIte]
          rw [measure_sdiff hC.2.1 hC.1.nullMeasurableSet (measure_ne_top ν C), hνB, hC.2.2]
          have hsplit : (2⁻¹ : ℝ≥0∞) ^ n * c =
              (2⁻¹ : ℝ≥0∞) ^ (n + 1) * c + (2⁻¹ : ℝ≥0∞) ^ (n + 1) * c := by
            rw [← add_mul, pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
          rw [hsplit]
          exact ENNReal.add_sub_cancel_right
            (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (measure_ne_top ν E))
  let S : Set Z := ⋂ n : ℕ, (chain n).1
  refine ⟨S, MeasurableSet.iInter fun n ↦ (chain n).2.1,
    Set.iInter_subset_of_subset 0 (chain 0).2.2.1,
    Set.mem_iInter.mpr fun n ↦ (chain n).2.2.2.1, ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n * c) atTop (𝓝 0) := by
    have h0 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ≥0∞)) (by norm_num)
    simpa [zero_mul] using ENNReal.Tendsto.mul_const h0 (Or.inr (measure_ne_top ν E))
  have hle : ν S ≤ 0 := ge_of_tendsto htend (Eventually.of_forall fun n ↦ by
    calc (2⁻¹ : ℝ≥0∞) ^ n * c
        = ν (chain n).1 := (chain n).2.2.2.2.symm
      _ ≥ ν S := measure_mono (Set.iInter_subset _ n))
  exact le_bot_iff.mp hle

/-- Under an atomless finite measure, every point belongs to a measurable set of measure zero. -/
theorem exists_measurableSet_mem_measure_zero_of_isAtomless
    {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν] [IsAtomless ν]
    (z₀ : Z) :
    ∃ S : Set Z, MeasurableSet S ∧ z₀ ∈ S ∧ ν S = 0 := by
  obtain ⟨S, hS_meas, -, hz₀S, hS_zero⟩ :=
    exists_measurableSet_subset_mem_measure_zero_of_isAtomless
      ν MeasurableSet.univ (Set.mem_univ z₀)
  exact ⟨S, hS_meas, hz₀S, hS_zero⟩

@[instance_reducible]
private def atomSubMeasurableSpace {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : Set X) : MeasurableSpace X where
  MeasurableSet' T := MeasurableSet T ∧ (μ (R ∩ T) = 0 ∨ μ (R \ T) = 0)
  measurableSet_empty := ⟨MeasurableSet.empty, Or.inl (by simp)⟩
  measurableSet_compl T hT :=
    ⟨hT.1.compl, by
      have h1 : R ∩ Tᶜ = R \ T := by ext ω; simp
      have h2 : R \ Tᶜ = R ∩ T := by ext ω; simp
      rw [h1, h2]
      exact hT.2.symm⟩
  measurableSet_iUnion f hf := by
    refine ⟨MeasurableSet.iUnion fun n ↦ (hf n).1, ?_⟩
    by_cases hall : ∀ n, μ (R ∩ f n) = 0
    · left
      rw [Set.inter_iUnion]
      exact measure_iUnion_null hall
    · push Not at hall
      obtain ⟨n, hn⟩ := hall
      right
      have hRn : μ (R \ f n) = 0 := (hf n).2.resolve_left hn
      exact measure_mono_null (Set.sdiff_subset_sdiff_right (Set.subset_iUnion f n)) hRn

/-- Under an atomless probability measure on a finite product space $\prod_{i \in I} Z_i$,
at least one coordinate marginal $\mu \circ \tau_i^{-1}$ admits a measurable set of measure
zero containing some point $z_0 \in Z_i$. -/
theorem exists_marginal_mem_measurableSet_measure_zero_of_isAtomless_pi
    {I : Type*} [Finite I] {Z : I → Type*} [∀ i, MeasurableSpace (Z i)]
    (μ : Measure (∀ i, Z i)) [IsProbabilityMeasure μ] [IsAtomless μ] :
    ∃ (i : I) (S : Set (Z i)) (z₀ : Z i),
      MeasurableSet S ∧ z₀ ∈ S ∧ (μ.map fun ω : ∀ j, Z j ↦ ω i) S = 0 := by
  classical
  let ν : ∀ i, Measure (Z i) := fun i ↦ μ.map fun ω : ∀ j, Z j ↦ ω i
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  by_cases h : ∃ i : I, (ν i).atomlessPart ≠ 0
  · obtain ⟨i, hi⟩ := h
    let E : Set (Z i) := (ν i).purelyAtomicSupportᶜ
    have hE_meas : MeasurableSet E := (Measure.measurableSet_purelyAtomicSupport (ν i)).compl
    have hE_ne : E.Nonempty := by
      by_contra hE_empty
      rw [Set.not_nonempty_iff_eq_empty] at hE_empty
      apply hi
      change (ν i).restrict E = 0
      rw [hE_empty, Measure.restrict_empty]
    obtain ⟨z₀, hz₀⟩ := hE_ne
    have : IsAtomless (ν i).atomlessPart := Measure.instIsAtomlessAtomlessPart (ν i)
    have : IsFiniteMeasure (ν i).atomlessPart :=
      isFiniteMeasure_restrict.mpr (measure_ne_top _ _)
    obtain ⟨S, hS_meas, hSE, hz₀S, hS_zero⟩ :=
      exists_measurableSet_subset_mem_measure_zero_of_isAtomless (ν i).atomlessPart hE_meas hz₀
    have hS_nu : ν i S = 0 := by
      have h_eq := Measure.atomlessPart_apply (μ := ν i) hS_meas
      rw [Set.inter_eq_left.mpr hSE] at h_eq
      exact h_eq.symm.trans hS_zero
    exact ⟨i, S, z₀, hS_meas, hz₀S, hS_nu⟩
  · push Not at h
    have hcompl_zero : ∀ i : I, ν i (ν i).purelyAtomicSupportᶜ = 0 := fun i ↦ by
      have h1 := Measure.atomlessPart_apply (μ := ν i)
        (Measure.measurableSet_purelyAtomicSupport (ν i)).compl
      rw [h i, FunLike.coe_zero, Pi.zero_apply, Set.inter_self] at h1
      exact h1.symm
    have hseq : ∀ i : I, ∃ A : ℕ → Set (Z i), Pairwise (fun m n ↦ Disjoint (A m) (A n)) ∧
        (∀ n, A n = ∅ ∨ ((ν i).IsAtom (A n) ∧ ν i (A n) < ∞)) ∧
        (ν i).purelyAtomicSupport = ⋃ n, A n :=
      fun i ↦ Measure.exists_seq_atoms_purelyAtomicSupport (ν i)
    choose A _ hA_spec hA_eq using hseq
    have hcov_compl : (⋃ k : I → ℕ, Set.pi Set.univ fun i ↦ A i (k i))ᶜ =
        ⋃ i : I, (fun ω : ∀ j, Z j ↦ ω i) ⁻¹' (ν i).purelyAtomicSupportᶜ := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_preimage, not_exists, not_forall]
      constructor
      · intro hnot
        have hnot' : ¬ ∀ i : I, ∃ n : ℕ, ω i ∈ A i n := fun hall ↦ by
          obtain ⟨k, hk⟩ := Classical.skolem.mp hall
          obtain ⟨i, hi⟩ := hnot k
          exact hi (hk i)
        rw [not_forall] at hnot'
        obtain ⟨i, hi⟩ := hnot'
        refine ⟨i, ?_⟩
        rw [hA_eq i, Set.mem_iUnion]
        exact hi
      · rintro ⟨i, hi⟩ k
        refine ⟨i, fun hmem ↦ hi ?_⟩
        rw [hA_eq i, Set.mem_iUnion]
        exact ⟨k i, hmem⟩
    have hcompl_null : μ (⋃ k : I → ℕ, Set.pi Set.univ fun i ↦ A i (k i))ᶜ = 0 := by
      rw [hcov_compl]
      refine measure_iUnion_null fun i ↦ ?_
      rw [← Measure.map_apply (measurable_pi_apply i)
        (Measure.measurableSet_purelyAtomicSupport (ν i)).compl]
      exact hcompl_zero i
    have hunion_ne_zero : μ (⋃ k : I → ℕ, Set.pi Set.univ fun i ↦ A i (k i)) ≠ 0 := by
      intro h0
      have h1 : μ Set.univ ≤ μ (⋃ k : I → ℕ, Set.pi Set.univ fun i ↦ A i (k i)) +
          μ (⋃ k : I → ℕ, Set.pi Set.univ fun i ↦ A i (k i))ᶜ := by
        rw [← Set.union_compl_self (⋃ k : I → ℕ, Set.pi Set.univ fun i ↦ A i (k i))]
        exact measure_union_le _ _
      rw [h0, hcompl_null, zero_add, measure_univ] at h1
      exact absurd h1 (by simp)
    have hex_k : ∃ k : I → ℕ, μ (Set.pi Set.univ fun i ↦ A i (k i)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hunion_ne_zero (measure_iUnion_null hall)
    obtain ⟨k, hk_ne⟩ := hex_k
    let R : Set (∀ i, Z i) := Set.pi Set.univ fun i ↦ A i (k i)
    have hAi_atom : ∀ i : I, (ν i).IsAtom (A i (k i)) := fun i ↦ by
      refine ((hA_spec i (k i)).resolve_left fun h0 ↦ ?_).1
      apply hk_ne
      have hR_empty : R = ∅ := by
        ext ω
        simp only [R, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_empty_iff_false,
          iff_false, not_forall]
        exact ⟨i, by simp [h0]⟩
      change μ R = 0
      rw [hR_empty, measure_empty]
    have hAi_meas : ∀ i : I, MeasurableSet (A i (k i)) := fun i ↦ by
      obtain ⟨hmeas, -, -⟩ := hAi_atom i
      exact hmeas
    have hR_meas : MeasurableSet R := MeasurableSet.univ_pi hAi_meas
    have hpi_le : MeasurableSpace.pi ≤ atomSubMeasurableSpace μ R := by
      refine iSup_le fun i ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun B hB ↦ ?_
      refine ⟨measurable_pi_apply i hB, ?_⟩
      obtain ⟨-, -, hle⟩ := hAi_atom i
      have hB_atom : ν i (A i (k i) ∩ B) = 0 ∨ ν i (A i (k i) ∩ B) = ν i (A i (k i)) :=
        hle (A i (k i) ∩ B) Set.inter_subset_left ((hAi_meas i).inter hB)
      rcases hB_atom with h0 | heq
      · left
        refine measure_mono_null (t := (fun ω : ∀ j, Z j ↦ ω i) ⁻¹' (A i (k i) ∩ B))
          (fun ω hω ↦ ⟨hω.1 i trivial, hω.2⟩) ?_
        rw [← Measure.map_apply (measurable_pi_apply i) ((hAi_meas i).inter hB)]
        exact h0
      · right
        have hdiff_zero : ν i (A i (k i) \ B) = 0 := by
          have h_eq : A i (k i) \ B = A i (k i) \ (A i (k i) ∩ B) := by ext z; simp
          rw [h_eq, measure_sdiff Set.inter_subset_left ((hAi_meas i).inter hB).nullMeasurableSet
            (measure_ne_top _ _), heq, tsub_self]
        refine measure_mono_null (t := (fun ω : ∀ j, Z j ↦ ω i) ⁻¹' (A i (k i) \ B))
          (fun ω hω ↦ ⟨hω.1 i trivial, hω.2⟩) ?_
        rw [← Measure.map_apply (measurable_pi_apply i) ((hAi_meas i).diff hB)]
        exact hdiff_zero
    have hR_atom : μ.IsAtom R := by
      refine ⟨hR_meas, ?_, fun T hTR hTm ↦ ?_⟩
      · exact pos_iff_ne_zero.mpr hk_ne
      rcases (hpi_le T hTm).2 with h0 | hdiff
      · left; rwa [Set.inter_eq_right.mpr hTR] at h0
      · right
        have h_add : μ T + μ (R \ T) = μ R := by
          rw [measure_sdiff hTR hTm.nullMeasurableSet (measure_ne_top _ _)]
          exact add_tsub_cancel_of_le (measure_mono hTR)
        rw [hdiff, add_zero] at h_add
        exact h_add
    exact absurd hR_atom IsAtomless.not_isAtom

end AtomlessNullSets

section LiteralInconsistencies

/-- **Inconsistency of literal Theorem 4**: on an abstract economy $\Gamma$ with atomless joint
measure $\mu$ on $\prod_i Z_i$, nonempty measurable feasible correspondences $D_i$, and a selector
$G_i$, requiring $G_i(z_i, \lambda)$ to be nonempty for every $(z_i, \lambda) \in Z_i \times
\prod_j \mathcal{D}_{D_j}$ contradicts the literal irreflexivity assumption
$g_i(z_i) \notin G_i(z_i, (\mu \circ \tau_1^{-1}) g_1^{-1}, \dots,
(\mu \circ \tau_n^{-1}) g_n^{-1})$ for all measurable strategy profiles $g$. -/
theorem literal_theorem4_inconsistent {I : Type*} [Fintype I]
    (Γ : AbstractEconomyWithPrivateInfo I) [IsProbabilityMeasure Γ.μ] [IsAtomless Γ.μ]
    (G : ∀ i, Γ.Z i → (∀ j, ProbabilityMeasure (Γ.A j)) → Set (Γ.A i))
    (hD_ne : ∀ i z, (Γ.D i z).Nonempty)
    (hD_meas : ∀ i, IsClosedMeasurable (Γ.D i))
    (hG_ne : ∀ i z lam,
      (∀ j, lam j ∈ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j) (Γ.D j)) →
      (G i z lam).Nonempty)
    (hG_irrefl : ∀ (i : I) (z : Γ.Z i) (g : ∀ j, Γ.Z j → Γ.A j) (hg : ∀ j, Measurable (g j)),
      g i z ∉ G i z (fun j ↦ strategyActionDist Γ.μ j (g j) (hg j))) :
    False := by
  classical
  obtain ⟨i, S, z₀, hS_meas, hz₀S, hS_zero⟩ :=
    exists_marginal_mem_measurableSet_measure_zero_of_isAtomless_pi Γ.μ
  let ν : ∀ j, Measure (Γ.Z j) := fun j ↦ Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j
  have hν_prob : ∀ j, IsProbabilityMeasure (ν j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply j).aemeasurable).mpr inferInstance
  have hex_sel : ∀ j : I, ∃ g_j : Γ.Z j → Γ.A j,
      MeasureTheory.IsEverywhereMeasurableSelection (Γ.D j) g_j := fun j ↦ by
    obtain ⟨μ_j, hμ_j⟩ := selectionDistSet_nonempty (ν j) (hD_ne j) (hD_meas j)
    obtain ⟨g_j, hg_j, _⟩ := (mem_selectionDistSet_iff_exists_everywhereMeasurableSelection
      (hD_ne j) (hD_meas j) μ_j).mp hμ_j
    exact ⟨g_j, hg_j⟩
  choose g hg_sel using hex_sel
  let lam : ∀ j, ProbabilityMeasure (Γ.A j) :=
    fun j ↦ strategyActionDist Γ.μ j (g j) (hg_sel j).1
  have hlam_mem : ∀ j, lam j ∈ selectionDistSet (ν j) (Γ.D j) := fun j ↦
    map_mem_selectionDistSet_of_isEverywhereMeasurableSelection (ν j) (hg_sel j)
  obtain ⟨b, hb⟩ := hG_ne i z₀ lam hlam_mem
  let g' : ∀ j, Γ.Z j → Γ.A j := Function.update g i (fun z ↦ if z ∈ S then b else g i z)
  have hg' : ∀ j, Measurable (g' j) := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      simp only [g', Function.update_self]
      exact Measurable.ite hS_meas measurable_const (hg_sel j).1
    · simp only [g', Function.update_of_ne hj]
      exact (hg_sel j).1
  have hlam_eq : ∀ j, strategyActionDist Γ.μ j (g' j) (hg' j) = lam j := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      apply ProbabilityMeasure.toMeasure_injective
      rw [coe_strategyActionDist, coe_strategyActionDist]
      apply Measure.map_congr
      have hae : ∀ᵐ z ∂(ν j), z ∉ S := ae_iff.mpr (by simpa using hS_zero)
      filter_upwards [hae] with z hz
      simp [g', hz]
    · apply ProbabilityMeasure.toMeasure_injective
      simp [g', Function.update_of_ne hj, lam]
  have hcontra := hG_irrefl i z₀ g' hg'
  have hfun_eq : (fun j ↦ strategyActionDist Γ.μ j (g' j) (hg' j)) = lam := funext hlam_eq
  rw [hfun_eq] at hcontra
  have hg'z₀ : g' i z₀ = b := by simp [g', hz₀S]
  rw [hg'z₀] at hcontra
  exact hcontra hb

/-- **Inconsistency of literal Theorem 3**: on an abstract economy $\Gamma$ with atomless joint
measure $\mu$ on $\prod_i Z_i$ and nonempty measurable feasible correspondences $D_i$, requiring
the preference values $P_i(z_i, \lambda)$ to be nonempty for every $(z_i, \lambda) \in Z_i
\times \prod_j \mathcal{D}_{D_j}$ contradicts the literal irreflexivity assumption
$g_i(z_i) \notin P_i(z_i, (\mu \circ \tau_1^{-1}) g_1^{-1}, \dots,
(\mu \circ \tau_n^{-1}) g_n^{-1})$ for all measurable strategy profiles $g$. -/
theorem literal_theorem3_inconsistent {I : Type*} [Fintype I]
    (Γ : AbstractEconomyWithPrivateInfo I) [IsProbabilityMeasure Γ.μ] [IsAtomless Γ.μ]
    (hD_ne : ∀ i z, (Γ.D i z).Nonempty)
    (hD_meas : ∀ i, IsClosedMeasurable (Γ.D i))
    (hP_ne : ∀ i z lam,
      (∀ j, lam j ∈ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j) (Γ.D j)) →
      (Γ.P i z lam).Nonempty)
    (hP_irrefl : ∀ (i : I) (z : Γ.Z i) (g : ∀ j, Γ.Z j → Γ.A j) (hg : ∀ j, Measurable (g j)),
      g i z ∉ Γ.P i z (fun j ↦ strategyActionDist Γ.μ j (g j) (hg j))) :
    False :=
  literal_theorem4_inconsistent Γ Γ.P hD_ne hD_meas hP_ne hP_irrefl

end LiteralInconsistencies

section CorrespondenceLemmas

private lemma upperHemicontinuousOn_prod {E Y₁ Y₂ : Type*}
    [TopologicalSpace E] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {K : Set E} {Φ₁ : E → Set Y₁} {Φ₂ : E → Set Y₂}
    (h₁ : UpperHemicontinuousOn Φ₁ K) (h₂ : UpperHemicontinuousOn Φ₂ K)
    (hcpt₁ : ∀ x ∈ K, IsCompact (Φ₁ x)) (hcpt₂ : ∀ x ∈ K, IsCompact (Φ₂ x)) :
    UpperHemicontinuousOn (fun x ↦ Φ₁ x ×ˢ Φ₂ x) K := by
  rw [upperHemicontinuousOn_iff_forall_isOpen] at h₁ h₂ ⊢
  intro x hxK W hW hsub
  obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hU_sub⟩ :=
    generalized_tube_lemma (hcpt₁ x hxK) (hcpt₂ x hxK) hW hsub
  filter_upwards [h₁ x hxK U₁ hU₁ hsub₁, h₂ x hxK U₂ hU₂ hsub₂] with y hy₁ hy₂
  exact (Set.prod_mono hy₁ hy₂).trans hU_sub

private lemma upperHemicontinuousOn_univ_pi_fin {E : Type*} [TopologicalSpace E]
    (n : ℕ) {Y : Fin n → Type*} [∀ i, TopologicalSpace (Y i)]
    {K : Set E} {Φ : ∀ i, E → Set (Y i)}
    (hΦ_uhc : ∀ i, UpperHemicontinuousOn (Φ i) K)
    (hΦ_cpt : ∀ i, ∀ x ∈ K, IsCompact (Φ i x)) :
    UpperHemicontinuousOn (fun x ↦ Set.pi Set.univ fun i ↦ Φ i x) K := by
  induction n with
  | zero =>
    rw [upperHemicontinuousOn_iff_forall_isOpen]
    intro x _ V hV hsub
    have huniv : (Set.pi Set.univ fun i : Fin 0 ↦ Φ i x) = Set.univ := by
      ext f; simp
    rw [huniv, Set.univ_subset_iff] at hsub
    exact Filter.Eventually.of_forall fun y ↦ by rw [hsub]; exact Set.subset_univ _
  | succ n ih =>
    let tailΦ : E → Set (∀ i : Fin n, Y i.succ) := fun x ↦ Set.pi Set.univ fun i ↦ Φ i.succ x
    have htail_uhc : UpperHemicontinuousOn tailΦ K :=
      ih (fun i ↦ hΦ_uhc i.succ) (fun i x hx ↦ hΦ_cpt i.succ x hx)
    have htail_cpt : ∀ x ∈ K, IsCompact (tailΦ x) := fun x hx ↦
      isCompact_univ_pi fun i ↦ hΦ_cpt i.succ x hx
    have hprod_uhc : UpperHemicontinuousOn (fun x ↦ Φ 0 x ×ˢ tailΦ x) K :=
      upperHemicontinuousOn_prod (hΦ_uhc 0) htail_uhc (hΦ_cpt 0) htail_cpt
    let consMap : Y 0 × (∀ i : Fin n, Y i.succ) → (∀ i : Fin (n + 1), Y i) :=
      fun p ↦ Fin.cons p.1 p.2
    have hcons_cont : Continuous consMap := by
      refine continuous_pi fun i ↦ ?_
      cases i using Fin.cases with
      | zero => exact continuous_fst
      | succ j => exact (continuous_apply j).comp continuous_snd
    have himg_eq : ∀ x, consMap '' (Φ 0 x ×ˢ tailΦ x) = Set.pi Set.univ fun i ↦ Φ i x := by
      intro x
      ext f
      simp only [Set.mem_image, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
        tailΦ, consMap]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ i
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using hb j
      · intro hf
        refine ⟨⟨f 0, fun j ↦ f j.succ⟩, ⟨hf 0, fun j ↦ hf j.succ⟩, ?_⟩
        ext i
        cases i using Fin.cases <;> rfl
    simpa only [himg_eq] using hprod_uhc.image_of_continuous hcons_cont

/-- Finite-product permanence of `UpperHemicontinuousOn` for compact-valued correspondences. -/
theorem upperHemicontinuousOn_univ_pi {E : Type*} [TopologicalSpace E]
    {I : Type*} [Finite I] {Y : I → Type*} [∀ i, TopologicalSpace (Y i)]
    {K : Set E} {Φ : ∀ i, E → Set (Y i)}
    (hΦ_uhc : ∀ i, UpperHemicontinuousOn (Φ i) K)
    (hΦ_cpt : ∀ i, ∀ x ∈ K, IsCompact (Φ i x)) :
    UpperHemicontinuousOn (fun x ↦ Set.pi Set.univ fun i ↦ Φ i x) K := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let h : (∀ j : Fin (Fintype.card I), Y (e j)) ≃ₜ (∀ i : I, Y i) :=
    Homeomorph.piCongrLeft e
  have hfin_uhc : UpperHemicontinuousOn
      (fun x ↦ Set.pi Set.univ fun j : Fin (Fintype.card I) ↦ Φ (e j) x) K :=
    upperHemicontinuousOn_univ_pi_fin (Fintype.card I)
      (fun j ↦ hΦ_uhc (e j)) (fun j x hx ↦ hΦ_cpt (e j) x hx)
  have himg_eq : ∀ x,
      h '' (Set.pi Set.univ fun j : Fin (Fintype.card I) ↦ Φ (e j) x) =
        Set.pi Set.univ fun i : I ↦ Φ i x := by
    intro x
    ext f
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨g, hg, rfl⟩ i
      have hmem : (h.symm (h g)) (e.symm i) ∈ Φ (e (e.symm i)) x := by
        rw [h.symm_apply_apply]
        exact hg (e.symm i)
      change (h g) (e (e.symm i)) ∈ Φ (e (e.symm i)) x at hmem
      exact (e.apply_symm_apply i) ▸ hmem
    · intro hf
      exact ⟨h.symm f, fun j ↦ hf (e j), h.apply_symm_apply f⟩
  simpa only [himg_eq] using hfin_uhc.image_of_continuous h.continuous

/-- Refined piecewise pasting for upper hemicontinuous correspondences on a subset $K$:
if $K \cap A$ is open in $K$, $F_1$ is upper hemicontinuous on $K$, $F_2$ is upper
hemicontinuous on $K \cap A$, and $F_2(x) \subseteq F_1(x)$ for all $x \in K \cap A$, then the
piecewise correspondence taking value $F_2(x)$ on $A$ and $F_1(x)$ outside $A$ is upper
hemicontinuous on $K$. -/
theorem upperHemicontinuousOn_piecewise_of_subset {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {K A : Set X} [DecidablePred (· ∈ A)]
    (hA_open : IsOpen {p : K | p.1 ∈ A}) {F₁ F₂ : X → Set Y}
    (hF₁ : UpperHemicontinuousOn F₁ K) (hF₂ : UpperHemicontinuousOn F₂ (K ∩ A))
    (hsub : ∀ x ∈ K ∩ A, F₂ x ⊆ F₁ x) :
    UpperHemicontinuousOn (fun x ↦ if x ∈ A then F₂ x else F₁ x) K := by
  rw [upperHemicontinuousOn_iff_forall_isOpen] at hF₁ hF₂ ⊢
  intro x hxK V hV hxV
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hA_open
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte] at hxV
    have hxW : x ∈ W := by
      have : (⟨x, hxK⟩ : K) ∈ {p : K | p.1 ∈ A} := hxA
      rwa [← hW_eq, Set.mem_preimage] at this
    have hKA_mem : K ∩ A ∈ 𝓝[K] x := by
      filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds hxW), self_mem_nhdsWithin] with
        y hyW hyK
      have hyA : y ∈ A := by
        have : (⟨y, hyK⟩ : K) ∈ Subtype.val ⁻¹' W := hyW
        rwa [hW_eq] at this
      exact ⟨hyK, hyA⟩
    have h_le : 𝓝[K] x ≤ 𝓝[K ∩ A] x :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hKA_mem)
    filter_upwards [h_le (hF₂ x ⟨hxK, hxA⟩ V hV hxV), hKA_mem] with y hyF₂ hyKA
    simp only [hyKA.2, ↓reduceIte]
    exact hyF₂
  · simp only [hxA, ↓reduceIte] at hxV
    filter_upwards [hF₁ x hxK V hV hxV, self_mem_nhdsWithin] with y hyF₁ hyK
    by_cases hyA : y ∈ A
    · simp only [hyA, ↓reduceIte]
      exact (hsub y ⟨hyK, hyA⟩).trans hyF₁
    · simp only [hyA, ↓reduceIte]
      exact hyF₁

end CorrespondenceLemmas

section FixedPointAndEquilibria

private lemma isClosedMeasurable_piecewise {T Y : Type*} [MeasurableSpace T]
    [TopologicalSpace Y] {S : Set T} (hS : MeasurableSet S) [DecidablePred (· ∈ S)]
    {F₁ F₂ : T → Set Y} (hF₁ : IsClosedMeasurable F₁) (hF₂ : IsClosedMeasurable F₂) :
    IsClosedMeasurable (fun t ↦ if t ∈ S then F₂ t else F₁ t) := by
  intro C hC
  have h_eq : lowerInverse (fun t ↦ if t ∈ S then F₂ t else F₁ t) C =
      (S ∩ lowerInverse F₂ C) ∪ (Sᶜ ∩ lowerInverse F₁ C) := by
    ext t
    simp only [mem_lowerInverse_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    by_cases ht : t ∈ S <;> simp [ht]
  rw [h_eq]
  exact (hS.inter (hF₂ C hC)).union (hS.compl.inter (hF₁ C hC))

/-- Fixed-point and measurable selection existence for product correspondences of selection
distributions over atomless probability spaces with countable complete metric action spaces. -/
theorem exists_selectionDistFixedPoint {I : Type*} [Finite I]
    {Z A : I → Type*} [∀ i, MeasurableSpace (Z i)]
    [∀ i, MetricSpace (A i)] [∀ i, CompleteSpace (A i)] [∀ i, Countable (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (ν : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsAtomless (ν i)]
    {D : ∀ i, Z i → Set (A i)} {F : ∀ i, Z i → (∀ j, ProbabilityMeasure (A j)) → Set (A i)}
    (hD_ne : ∀ i z, (D i z).Nonempty)
    (hD_cpt : ∀ i z, IsCompact (D i z))
    (hD_meas : ∀ i, IsClosedMeasurable (D i))
    (hF_ne : ∀ i lam, lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (ν j) (D j)) →
      ∀ z, (F i z lam).Nonempty)
    (hF_cpt : ∀ i lam, lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (ν j) (D j)) →
      ∀ z, IsCompact (F i z lam))
    (hF_meas : ∀ i lam, lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (ν j) (D j)) →
      IsClosedMeasurable (fun z ↦ F i z lam))
    (hF_sub : ∀ i lam, lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (ν j) (D j)) →
      ∀ z, F i z lam ⊆ D i z)
    (hF_uhc : ∀ i z,
      UpperHemicontinuousOn (fun lam ↦ F i z lam)
        (Set.pi Set.univ fun j ↦ selectionDistSet (ν j) (D j))) :
    ∃ (lam : ∀ j, ProbabilityMeasure (A j)) (g : ∀ i, Z i → A i),
      lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (ν j) (D j)) ∧
        ∀ i, MeasureTheory.IsEverywhereMeasurableSelection (fun z ↦ F i z lam) (g i) ∧
          (lam i : Measure (A i)) = (ν i).map (g i) := by
  classical
  have hSep : ∀ j, TopologicalSpace.SeparableSpace (A j) := fun j ↦
    ⟨⟨Set.univ, Set.countable_univ, dense_univ⟩⟩
  have hMetProb : ∀ j, TopologicalSpace.MetrizableSpace (ProbabilityMeasure (A j)) := fun j ↦
    let _ := hSep j
    MeasureTheory.instMetrizableSpaceProbabilityMeasure (A j)
  have hMetPi : TopologicalSpace.MetrizableSpace (∀ j, ProbabilityMeasure (A j)) :=
    TopologicalSpace.metrizableSpace_pi
  let : MetricSpace (∀ j, ProbabilityMeasure (A j)) :=
    TopologicalSpace.metrizableSpaceMetric (∀ j, ProbabilityMeasure (A j))
  let : ∀ j, LocallyConvexSpace ℝ (WeakDual ℝ (A j →ᵇ ℝ)) :=
    fun j ↦ weakDual_locallyConvexSpace (A j →ᵇ ℝ)
  let K : Set (∀ j, ProbabilityMeasure (A j)) :=
    Set.pi Set.univ fun j ↦ selectionDistSet (ν j) (D j)
  let Φ : (∀ j, ProbabilityMeasure (A j)) → Set (∀ j, ProbabilityMeasure (A j)) :=
    fun lam ↦ Set.pi Set.univ fun i ↦ selectionDistSet (ν i) (fun z ↦ F i z lam)
  let ι : (∀ j, ProbabilityMeasure (A j)) → (∀ j, WeakDual ℝ (A j →ᵇ ℝ)) :=
    fun lam j ↦ (lam j).toWeakDualBCF
  have hK_ne : K.Nonempty := by
    have hcoord : ∀ j, (selectionDistSet (ν j) (D j)).Nonempty := fun j ↦
      selectionDistSet_nonempty (ν j) (hD_ne j) (hD_meas j)
    choose lam₀ hlam₀ using hcoord
    exact ⟨lam₀, fun j _ ↦ hlam₀ j⟩
  have hK_cpt : IsCompact K := isCompact_univ_pi fun j ↦
    isCompact_selectionDistSet (ν j) (hD_cpt j) (hD_meas j)
  have hι_cont : ContinuousOn ι K :=
    (continuous_pi fun j ↦ continuous_toWeakDualBCF.comp (continuous_apply j)).continuousOn
  have hι_inj : Set.InjOn ι K := fun lam₁ _ lam₂ _ heq ↦
    funext fun j ↦ injective_toWeakDualBCF (congrFun heq j)
  have himg_pi : ∀ S : ∀ j, Set (ProbabilityMeasure (A j)),
      ι '' Set.pi Set.univ S =
        Set.pi Set.univ fun j ↦ ProbabilityMeasure.toWeakDualBCF '' S j := by
    intro S
    ext u
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨lam, hlam, rfl⟩ j
      exact ⟨lam j, hlam j, rfl⟩
    · intro hu
      choose lam hlam using hu
      exact ⟨lam, fun j ↦ (hlam j).1, funext fun j ↦ (hlam j).2⟩
  have hK_conv : Convex ℝ (ι '' K) := by
    rw [himg_pi]
    refine convex_pi fun j _ ↦ convex_image_toWeakDualBCF_selectionDistSet (ν j) (hD_meas j)
  have hΦ_uhc_coord : ∀ i,
      UpperHemicontinuousOn (fun lam ↦ selectionDistSet (ν i) (fun z ↦ F i z lam)) K :=
    fun i ↦ upperHemicontinuousOn_selectionDistSet (ν i) (hF_cpt i) (hF_meas i)
      (hF_uhc i) (hD_cpt i) (hF_sub i)
  have hΦ_cpt_coord : ∀ i, ∀ lam ∈ K,
      IsCompact (selectionDistSet (ν i) (fun z ↦ F i z lam)) := fun i lam hlam ↦
    isCompact_selectionDistSet (ν i) (hF_cpt i lam hlam) (hF_meas i lam hlam)
  have hΦ_uhc : UpperHemicontinuousOn Φ K :=
    upperHemicontinuousOn_univ_pi hΦ_uhc_coord hΦ_cpt_coord
  have hΦ_isClosed : ∀ lam ∈ K, IsClosed (Φ lam) := fun lam hlam ↦
    (isCompact_univ_pi fun i ↦ hΦ_cpt_coord i lam hlam).isClosed
  have hΦ_ne : ∀ lam ∈ K, (Φ lam).Nonempty := fun lam hlam ↦ by
    have hcoord : ∀ i, (selectionDistSet (ν i) (fun z ↦ F i z lam)).Nonempty := fun i ↦
      selectionDistSet_nonempty (ν i) (hF_ne i lam hlam) (hF_meas i lam hlam)
    choose μ₀ hμ₀ using hcoord
    exact ⟨μ₀, fun i _ ↦ hμ₀ i⟩
  have hΦ_sub : ∀ lam ∈ K, Φ lam ⊆ K := fun lam hlam ↦
    Set.pi_mono fun i _ ↦ selectionDistSet_mono (hF_sub i lam hlam)
  have hΦ_conv : ∀ lam ∈ K, Convex ℝ (ι '' Φ lam) := fun lam hlam ↦ by
    rw [himg_pi]
    refine convex_pi fun i _ ↦
      convex_image_toWeakDualBCF_selectionDistSet (ν i) (hF_meas i lam hlam)
  obtain ⟨lamStar, hlamStar⟩ :=
    exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn_of_continuousOn_injOn
      hK_ne hK_cpt hι_cont hι_inj hK_conv hΦ_uhc hΦ_isClosed hΦ_ne hΦ_sub hΦ_conv
  have hex_g : ∀ i, ∃ g_i : Z i → A i,
      MeasureTheory.IsEverywhereMeasurableSelection (fun z ↦ F i z lamStar) g_i ∧
        (lamStar i : Measure (A i)) = (ν i).map g_i := fun i ↦ by
    have hi : lamStar i ∈ selectionDistSet (ν i) (fun z ↦ F i z lamStar) :=
      hlamStar.mem_apply i trivial
    exact (mem_selectionDistSet_iff_exists_everywhereMeasurableSelection
      (hF_ne i lamStar hlamStar.mem) (hF_meas i lamStar hlamStar.mem) (lamStar i)).mp hi
  choose g hg_sel hlam_eq using hex_g
  exact ⟨lamStar, g, hlamStar.mem, fun i ↦ ⟨hg_sel i, hlam_eq i⟩⟩

/-- **Repaired Theorem 4**: existence of an equilibrium for an abstract economy with private
information, atomless coordinate marginals $\mu \circ \tau_i^{-1}$, nonempty compact-valued
measurable correspondences $D_i$, constrained $\alpha_i \subseteq D_i$, a selector $G_i$ for
$\alpha_i \cap P_i$ that is nonempty, compact-valued, and upper hemicontinuous outside the
closed equilibrium locus $U_i(z_i) = \{\lambda \mid (\alpha_i \cap P_i)(z_i, \lambda) =
\emptyset\}$, and irreflexivity of $G_i$ on feasible strategies. -/
theorem exists_equilibrium_of_selector {I : Type*} [Fintype I]
    (Γ : AbstractEconomyWithPrivateInfo I) [IsProbabilityMeasure Γ.μ]
    [∀ i, IsAtomless (Γ.μ.map fun ω : ∀ j, Γ.Z j ↦ ω i)]
    (G : ∀ i, Γ.Z i → (∀ j, ProbabilityMeasure (Γ.A j)) → Set (Γ.A i))
    (hD_ne : ∀ i z, (Γ.D i z).Nonempty)
    (hD_cpt : ∀ i z, IsCompact (Γ.D i z))
    (hD_meas : ∀ i, IsClosedMeasurable (Γ.D i))
    (hα_ne : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), (Γ.α i z lam).Nonempty)
    (hα_cpt : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), IsCompact (Γ.α i z lam))
    (hα_sub : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), Γ.α i z lam ⊆ Γ.D i z)
    (hα_meas : ∀ i,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), IsClosedMeasurable (fun z ↦ Γ.α i z lam))
    (hα_uhc : ∀ i z,
      UpperHemicontinuousOn (fun lam ↦ Γ.α i z lam)
        (Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
          (Γ.D j))))
    (hG_sub : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), G i z lam ⊆ Γ.α i z lam ∩ Γ.P i z lam)
    (hG_ne : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), (Γ.α i z lam ∩ Γ.P i z lam).Nonempty → (G i z lam).Nonempty)
    (hG_cpt : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), (Γ.α i z lam ∩ Γ.P i z lam).Nonempty → IsCompact (G i z lam))
    (hG_meas : ∀ i,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), IsClosedMeasurable (fun z ↦ G i z lam))
    (hG_uhc : ∀ i z,
      UpperHemicontinuousOn (fun lam ↦ G i z lam)
        (Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
          (Γ.D j)) ∩ {lam | (Γ.α i z lam ∩ Γ.P i z lam).Nonempty}))
    (hG_irrefl : ∀ (i : I) (z : Γ.Z i) (g : ∀ j, Γ.Z j → Γ.A j)
      (hg : ∀ j, IsFeasibleStrategy (Γ.D j) (g j)),
      g i z ∉ G i z (fun j ↦ strategyActionDist Γ.μ j (g j) (hg j).1))
    (hU_closed : ∀ i (z : Γ.Z i),
      IsClosed {p : Set.pi Set.univ (fun j ↦
        selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j) (Γ.D j)) |
          Γ.α i z p.1 ∩ Γ.P i z p.1 = ∅}) :
    ∃ g : ∀ i, Γ.Z i → Γ.A i, IsEquilibrium Γ g := by
  classical
  let ν : ∀ i, Measure (Γ.Z i) := fun i ↦ Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω i
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply i).aemeasurable).mpr inferInstance
  let K : Set (∀ j, ProbabilityMeasure (Γ.A j)) :=
    Set.pi Set.univ fun j ↦ selectionDistSet (ν j) (Γ.D j)
  let F : ∀ i, Γ.Z i → (∀ j, ProbabilityMeasure (Γ.A j)) → Set (Γ.A i) := fun i z lam ↦
    if (Γ.α i z lam ∩ Γ.P i z lam).Nonempty then G i z lam else Γ.α i z lam
  have hF_ne : ∀ i lam, lam ∈ K → ∀ z, (F i z lam).Nonempty := fun i lam hlam z ↦ by
    dsimp [F]
    split_ifs with hnon
    · exact hG_ne i z lam hlam hnon
    · exact hα_ne i z lam hlam
  have hF_cpt : ∀ i lam, lam ∈ K → ∀ z, IsCompact (F i z lam) := fun i lam hlam z ↦ by
    dsimp [F]
    split_ifs with hnon
    · exact hG_cpt i z lam hlam hnon
    · exact hα_cpt i z lam hlam
  have hF_sub : ∀ i lam, lam ∈ K → ∀ z, F i z lam ⊆ Γ.D i z := fun i lam hlam z ↦ by
    dsimp [F]
    split_ifs with hnon
    · exact (hG_sub i z lam hlam).trans (Set.inter_subset_left.trans (hα_sub i z lam hlam))
    · exact hα_sub i z lam hlam
  have hF_meas : ∀ i lam, lam ∈ K → IsClosedMeasurable (fun z ↦ F i z lam) := fun i lam hlam ↦ by
    have hS_eq : {z : Γ.Z i | (Γ.α i z lam ∩ Γ.P i z lam).Nonempty} =
        lowerInverse (fun z ↦ G i z lam) Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, mem_lowerInverse_iff, Set.inter_univ]
      exact ⟨fun h ↦ hG_ne i z lam hlam h, fun h ↦ h.mono (hG_sub i z lam hlam)⟩
    have hS_meas : MeasurableSet {z : Γ.Z i | (Γ.α i z lam ∩ Γ.P i z lam).Nonempty} := by
      rw [hS_eq]
      exact hG_meas i lam hlam Set.univ isClosed_univ
    exact isClosedMeasurable_piecewise hS_meas (hα_meas i lam hlam) (hG_meas i lam hlam)
  have hF_uhc : ∀ i z, UpperHemicontinuousOn (fun lam ↦ F i z lam) K := fun i z ↦ by
    have hA_open : IsOpen {p : K | p.1 ∈ {lam | (Γ.α i z lam ∩ Γ.P i z lam).Nonempty}} := by
      have h_eq : {p : K | p.1 ∈ {lam | (Γ.α i z lam ∩ Γ.P i z lam).Nonempty}} =
          ({p : K | Γ.α i z p.1 ∩ Γ.P i z p.1 = ∅})ᶜ := by
        ext p
        simp [Set.nonempty_iff_ne_empty]
      rw [h_eq]
      exact (hU_closed i z).isOpen_compl
    exact upperHemicontinuousOn_piecewise_of_subset hA_open (hα_uhc i z) (hG_uhc i z)
      fun lam hlam ↦ (hG_sub i z lam hlam.1).trans Set.inter_subset_left
  obtain ⟨lam, g, hlam_K, hg_sel⟩ :=
    exists_selectionDistFixedPoint ν hD_ne hD_cpt hD_meas hF_ne hF_cpt hF_meas hF_sub hF_uhc
  have hg_feas : ∀ i, IsFeasibleStrategy (Γ.D i) (g i) := fun i ↦
    ⟨(hg_sel i).1.1, fun z ↦ hF_sub i lam hlam_K z ((hg_sel i).1.2 z)⟩
  have hdist_eq : (fun j ↦ strategyActionDist Γ.μ j (g j) (hg_feas j).1) = lam := by
    ext1 j
    exact ProbabilityMeasure.toMeasure_injective ((hg_sel j).2).symm
  refine ⟨g, hg_feas, fun i z ↦ ?_⟩
  have hnotP : g i z ∉ G i z lam := by
    simpa [hdist_eq] using hG_irrefl i z g hg_feas
  have hg_mem : g i z ∈ F i z lam := (hg_sel i).1.2 z
  dsimp [F] at hg_mem
  split_ifs at hg_mem with hnon
  · exact absurd hg_mem hnotP
  · rw [hdist_eq]
    exact ⟨hg_mem, Set.not_nonempty_iff_eq_empty.mp hnon⟩

/-- **Repaired Theorem 3**: existence of an equilibrium for an abstract economy with private
information, atomless coordinate marginals $\mu \circ \tau_i^{-1}$, nonempty compact-valued
measurable correspondences $D_i$, constrained upper hemicontinuous measurable correspondences
$\alpha_i \subseteq D_i$, compact-valued upper hemicontinuous measurable preference
correspondences $P_i$, closed equilibrium locus $U_i(z_i)$, and irreflexivity of $P_i$ on
feasible strategies. -/
theorem exists_equilibrium_of_upperHemicontinuous {I : Type*} [Fintype I]
    (Γ : AbstractEconomyWithPrivateInfo I) [IsProbabilityMeasure Γ.μ]
    [∀ i, IsAtomless (Γ.μ.map fun ω : ∀ j, Γ.Z j ↦ ω i)]
    (hD_ne : ∀ i z, (Γ.D i z).Nonempty)
    (hD_cpt : ∀ i z, IsCompact (Γ.D i z))
    (hD_meas : ∀ i, IsClosedMeasurable (Γ.D i))
    (hα_ne : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), (Γ.α i z lam).Nonempty)
    (hα_cpt : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), IsCompact (Γ.α i z lam))
    (hα_sub : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), Γ.α i z lam ⊆ Γ.D i z)
    (hα_meas : ∀ i,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), IsClosedMeasurable (fun z ↦ Γ.α i z lam))
    (hα_uhc : ∀ i z,
      UpperHemicontinuousOn (fun lam ↦ Γ.α i z lam)
        (Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
          (Γ.D j))))
    (hP_cpt : ∀ i z,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), IsCompact (Γ.P i z lam))
    (hP_meas : ∀ i,
      ∀ lam ∈ Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
        (Γ.D j)), IsClosedMeasurable (fun z ↦ Γ.P i z lam))
    (hP_uhc : ∀ i z,
      UpperHemicontinuousOn (fun lam ↦ Γ.P i z lam)
        (Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
          (Γ.D j))))
    (hP_irrefl : ∀ (i : I) (z : Γ.Z i) (g : ∀ j, Γ.Z j → Γ.A j)
      (hg : ∀ j, IsFeasibleStrategy (Γ.D j) (g j)),
      g i z ∉ Γ.P i z (fun j ↦ strategyActionDist Γ.μ j (g j) (hg j).1))
    (hU_closed : ∀ i (z : Γ.Z i),
      IsClosed {p : Set.pi Set.univ (fun j ↦
        selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j) (Γ.D j)) |
          Γ.α i z p.1 ∩ Γ.P i z p.1 = ∅}) :
    ∃ g : ∀ i, Γ.Z i → Γ.A i, IsEquilibrium Γ g := by
  let G : ∀ i, Γ.Z i → (∀ j, ProbabilityMeasure (Γ.A j)) → Set (Γ.A i) :=
    fun i z lam ↦ Γ.α i z lam ∩ Γ.P i z lam
  refine exists_equilibrium_of_selector Γ G hD_ne hD_cpt hD_meas
    hα_ne hα_cpt hα_sub hα_meas hα_uhc ?_ ?_ ?_ ?_ ?_ ?_ hU_closed
  · exact fun _ _ _ _ ↦ Subset.rfl
  · exact fun _ _ _ _ h ↦ h
  · exact fun i z lam hlam _ ↦ (hα_cpt i z lam hlam).inter (hP_cpt i z lam hlam)
  · exact fun i lam hlam ↦ isClosedMeasurable_inter_of_isCompact_of_countable
      (hα_meas i lam hlam) (hP_meas i lam hlam)
      (fun z ↦ hα_cpt i z lam hlam) (fun z ↦ hP_cpt i z lam hlam)
  · intro i z
    have h_uhc : UpperHemicontinuousOn (fun lam ↦ Γ.α i z lam ∩ Γ.P i z lam)
        (Set.pi Set.univ (fun j ↦ selectionDistSet (Γ.μ.map fun ω : ∀ k, Γ.Z k ↦ ω j)
          (Γ.D j))) :=
      upperHemicontinuousOn_inter_of_isCompact (hα_uhc i z) (hP_uhc i z)
        (fun lam hlam ↦ hα_cpt i z lam hlam) (fun lam hlam ↦ hP_cpt i z lam hlam)
    exact h_uhc.mono Set.inter_subset_left
  · exact fun i z g hg hmem ↦ hP_irrefl i z g hg hmem.2

end FixedPointAndEquilibria

end Papers.arxiv_1304_0375
