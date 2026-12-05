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
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_1304_0375.Correspondences
public import Papers.arxiv_1304_0375.CountableBollobasVaropoulos

/-!
# Distributions of Measurable Selections on Atomless Probability Spaces

This module formalizes Section 2 (Definition 4 and Lemmas 3–5 [19]) of Monica Patriche,
*Existence of equilibrium for an abstract economy with private information and a countable space
of actions* (`arXiv:1304.0375`), following H. Yu and Z. Zhang (2007) and the Bollobás–Varopoulos
measurable realization theorem on countable metric spaces.

## Main declarations

- `Papers.«arxiv-1304.0375».selectionDistSet`: induced distribution set
  $\mathcal{D}_F = \{\lambda \circ f^{-1} \mid f \text{ is a measurable selection of } F\}$
  of $\lambda$-almost-everywhere measurable selections (`MeasureTheory.IsMeasurableSelection`) of a
  correspondence $F : T \to \mathcal{P}(Y)$ (Definition 4).
- `Papers.«arxiv-1304.0375».mem_selectionDistSet_iff_exists_everywhereMeasurableSelection`:
  equivalence between $\lambda$-a.e. and everywhere measurable selections for closed-set
  measurable correspondences into countable complete metric spaces.
- `Papers.«arxiv-1304.0375».mem_selectionDistSet_iff_forall_finset`: Bollobás–Varopoulos
  characterization $\nu \in \mathcal{D}_F \iff \forall s : \mathrm{Finset}\, Y,\,
  \nu(s) \le \lambda(F^l(s))$ on atomless probability spaces.
- `Papers.«arxiv-1304.0375».selectionDistSet_nonempty`,
  `Papers.«arxiv-1304.0375».convex_toMeasure_selectionDistSet`,
  `Papers.«arxiv-1304.0375».convex_image_toWeakDualBCF_selectionDistSet`: nonemptiness and
  convexity of $\mathcal{D}_F$ (Lemma 3).
- `Papers.«arxiv-1304.0375».isClosed_selectionDistSet`,
  `Papers.«arxiv-1304.0375».isCompact_selectionDistSet`: closedness and weak compactness of
  $\mathcal{D}_F$ for compact-valued correspondences (Lemma 4).
- `Papers.«arxiv-1304.0375».upperHemicontinuousOn_selectionDistSet`: upper hemicontinuity of
  $x \mapsto \mathcal{D}_{F(\cdot, x)}$ (Lemma 5).
-/

@[expose] public section

namespace Papers.arxiv_1304_0375

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

section SelectionDefinitions

variable {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]

/-- **Definition 4 [19]**: The set $\mathcal{D}_F = \{\lambda \circ f^{-1} \mid f \text{ is a
measurable selection of } F\} \subseteq \mathcal{P}(Y)$ of pushforward probability distributions
induced by $\lambda$-a.e. measurable selections (`MeasureTheory.IsMeasurableSelection`) of $F$. -/
def selectionDistSet (lam : Measure T)
    (F : T → Set Y) : Set (ProbabilityMeasure Y) :=
  {ν : ProbabilityMeasure Y | ∃ f : T → Y,
    MeasureTheory.IsMeasurableSelection F lam f ∧ (ν : Measure Y) = lam.map f}

/-- Definitional unfolding of `selectionDistSet`. -/
lemma selectionDistSet_def (lam : Measure T) (F : T → Set Y) :
    selectionDistSet lam F =
      {ν : ProbabilityMeasure Y | ∃ f : T → Y,
        MeasureTheory.IsMeasurableSelection F lam f ∧ (ν : Measure Y) = lam.map f} :=
  rfl

/-- Membership characterization for `selectionDistSet`. -/
@[simp]
lemma mem_selectionDistSet_iff {lam : Measure T}
    {F : T → Set Y} {ν : ProbabilityMeasure Y} :
    ν ∈ selectionDistSet lam F ↔
      ∃ f : T → Y, Measurable f ∧
        (∀ᵐ t ∂lam, f t ∈ F t) ∧ (ν : Measure Y) = lam.map f := by
  simp [selectionDistSet, MeasureTheory.isMeasurableSelection_iff, and_assoc]

/-- Monotonicity of $\mathcal{D}_F$ with respect to pointwise inclusion of correspondences. -/
lemma selectionDistSet_mono {lam : Measure T}
    {F₁ F₂ : T → Set Y} (hsub : ∀ t : T, F₁ t ⊆ F₂ t) :
    selectionDistSet lam F₁ ⊆ selectionDistSet lam F₂ := by
  rintro ν ⟨f, ⟨hf, hae⟩, hmap⟩
  exact ⟨f, ⟨hf, hae.mono fun t ht ↦ hsub t ht⟩, hmap⟩

/-- Every everywhere measurable selection induces an element of `selectionDistSet`. -/
lemma map_mem_selectionDistSet_of_isEverywhereMeasurableSelection
    (lam : Measure T) [IsProbabilityMeasure lam] {F : T → Set Y}
    {f : T → Y} (hf : MeasureTheory.IsEverywhereMeasurableSelection F f) :
    (⟨lam.map f, (Measure.isProbabilityMeasure_map_iff hf.1.aemeasurable).mpr inferInstance⟩ :
      ProbabilityMeasure Y) ∈ selectionDistSet lam F :=
  ⟨f, hf.isMeasurableSelection lam, rfl⟩

end SelectionDefinitions

section CountableMetricSelections

/-- On a countable metric space $Y$, every nonempty closed-set measurable correspondence admits an
everywhere measurable selection. -/
private lemma exists_everywhereMeasurableSelection_of_isClosedMeasurable_countable
    {T Y : Type*} [MeasurableSpace T] [MetricSpace Y] [Countable Y]
    [MeasurableSpace Y]
    {F : T → Set Y} (hne : ∀ t : T, (F t).Nonempty) (hmeas : IsClosedMeasurable F) :
    ∃ f : T → Y, MeasureTheory.IsEverywhereMeasurableSelection F f := by
  classical
  let e : Encodable Y := Encodable.ofCountable Y
  let P : T → ℕ → Prop := fun t n ↦ ∃ y : Y, @Encodable.decode₂ Y e n = some y ∧ y ∈ F t
  have hex : ∀ t : T, ∃ n : ℕ, P t n := fun t ↦ by
    obtain ⟨y, hy⟩ := hne t
    exact ⟨@Encodable.encode Y e y, y, @Encodable.decode₂_encode Y e y, hy⟩
  let f : T → Y := fun t ↦ Classical.choose (Nat.find_spec (hex t))
  have hf_spec : ∀ t : T,
      @Encodable.decode₂ Y e (Nat.find (hex t)) = some (f t) ∧ f t ∈ F t :=
    fun t ↦ Classical.choose_spec (Nat.find_spec (hex t))
  have hf_meas : Measurable f := by
    intro S _
    have hS_eq : f ⁻¹' S = ⋃ y : {y : Y // y ∈ S}, f ⁻¹' {y.1} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun ht ↦ ⟨⟨f t, ht⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
    rw [hS_eq]
    refine MeasurableSet.iUnion fun y ↦ ?_
    let k : ℕ := @Encodable.encode Y e y.1
    let E : ℕ → Set T := fun j ↦ match @Encodable.decode₂ Y e j with
      | some y' => lowerInverse F {y'}
      | none => ∅
    have hE_meas : ∀ j : ℕ, MeasurableSet (E j) := fun j ↦ by
      dsimp [E]
      cases @Encodable.decode₂ Y e j with
      | some y' => exact hmeas {y'} isClosed_singleton
      | none => exact MeasurableSet.empty
    have hpre_eq : f ⁻¹' {y.1} =
        lowerInverse F {y.1} ∩ ⋂ j ∈ Finset.range k, (E j)ᶜ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff,
        mem_lowerInverse_iff, Set.inter_singleton_nonempty, Set.mem_iInter,
        Finset.mem_range, Set.mem_compl_iff]
      constructor
      · intro hft
        have hdec : @Encodable.decode₂ Y e (Nat.find (hex t)) = some y.1 :=
          hft ▸ (hf_spec t).1
        have hfind_eq : Nat.find (hex t) = k := ((@Encodable.mem_decode₂ Y e _ _).mp hdec).symm
        refine ⟨hft ▸ (hf_spec t).2, fun j hjk hEj ↦ ?_⟩
        rw [← hfind_eq] at hjk
        apply Nat.find_min (hex t) hjk
        dsimp [E] at hEj
        cases hj_dec : @Encodable.decode₂ Y e j with
        | none => simp [hj_dec] at hEj
        | some y' =>
          rw [hj_dec] at hEj
          exact ⟨y', hj_dec, by simpa using hEj⟩
      · rintro ⟨hyF, hnot⟩
        have hPk : P t k := ⟨y.1, @Encodable.decode₂_encode Y e y.1, hyF⟩
        have hfind_le : Nat.find (hex t) ≤ k := Nat.find_min' (hex t) hPk
        have hk_le : k ≤ Nat.find (hex t) := by
          by_contra hlt
          push Not at hlt
          obtain ⟨y', hy'dec, hy'F⟩ := Nat.find_spec (hex t)
          apply hnot (Nat.find (hex t)) hlt
          dsimp [E]
          rw [hy'dec]
          simpa using hy'F
        have hfind_eq : Nat.find (hex t) = k := le_antisymm hfind_le hk_le
        have h1 := (hf_spec t).1
        rw [hfind_eq, @Encodable.decode₂_encode Y e y.1] at h1
        exact Option.some.inj h1.symm
    rw [hpre_eq]
    exact (hmeas {y.1} isClosed_singleton).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ (hE_meas j).compl)
  exact ⟨f, hf_meas, fun t ↦ (hf_spec t).2⟩

/-- On a countable metric space $Y$, every $\lambda$-a.e. measurable selection of a nonempty
closed-set measurable correspondence agrees $\lambda$-a.e. with an everywhere measurable selection.
-/
theorem exists_everywhereMeasurableSelection_ae_eq_of_isClosedMeasurable
    {T Y : Type*} [MeasurableSpace T] [MetricSpace Y] [Countable Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {lam : Measure T} {F : T → Set Y}
    (hne : ∀ t : T, (F t).Nonempty) (hmeas : IsClosedMeasurable F)
    {f : T → Y} (hf : Measurable f) (hae : ∀ᵐ t ∂lam, f t ∈ F t) :
    ∃ f' : T → Y, MeasureTheory.IsEverywhereMeasurableSelection F f' ∧ f =ᵐ[lam] f' := by
  classical
  obtain ⟨f₀, hf₀⟩ := exists_everywhereMeasurableSelection_of_isClosedMeasurable_countable hne hmeas
  let S : Set T := {t : T | f t ∈ F t}
  have hS_eq : S = ⋃ y : Y, (f ⁻¹' {y}) ∩ lowerInverse F {y} := by
    ext t
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, mem_lowerInverse_iff, Set.inter_singleton_nonempty]
    exact ⟨fun ht ↦ ⟨f t, rfl, ht⟩, fun ⟨y, hy, ht⟩ ↦ hy ▸ ht⟩
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    exact MeasurableSet.iUnion fun y ↦
      (hf (measurableSet_singleton y)).inter (hmeas {y} isClosed_singleton)
  let f' : T → Y := fun t ↦ if t ∈ S then f t else f₀ t
  refine ⟨f', ⟨hf.ite hS_meas hf₀.1, fun t ↦ ?_⟩, ?_⟩
  · by_cases ht : t ∈ S
    · simp only [f', ht, ↓reduceIte]
      exact ht
    · simp only [f', ht, ↓reduceIte]
      exact hf₀.2 t
  · filter_upwards [hae] with t ht
    have htS : t ∈ S := ht
    simp [f', htS]

/-- On an atomless probability space $(T, \mathcal{T}, \lambda)$ and countable metric space $Y$,
$\nu \in \mathcal{D}_F$ iff $\nu$ is the pushforward of an everywhere measurable selection of $F$.
-/
theorem mem_selectionDistSet_iff_exists_everywhereMeasurableSelection
    {T Y : Type*} [MeasurableSpace T] [MetricSpace Y] [Countable Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {lam : Measure T} {F : T → Set Y}
    (hne : ∀ t : T, (F t).Nonempty) (hmeas : IsClosedMeasurable F) (ν : ProbabilityMeasure Y) :
    ν ∈ selectionDistSet lam F ↔
      ∃ f : T → Y, MeasureTheory.IsEverywhereMeasurableSelection F f ∧
        (ν : Measure Y) = lam.map f := by
  constructor
  · rintro ⟨f, ⟨hf, hae⟩, hmap⟩
    obtain ⟨f', hf', h_ae_eq⟩ :=
      exists_everywhereMeasurableSelection_ae_eq_of_isClosedMeasurable hne hmeas hf hae
    exact ⟨f', hf', hmap.trans (Measure.map_congr h_ae_eq)⟩
  · rintro ⟨f, hf, hmap⟩
    exact ⟨f, hf.isMeasurableSelection lam, hmap⟩

end CountableMetricSelections

section BollobasVaropoulosSelection

variable {T Y : Type*} [MeasurableSpace T] [MetricSpace Y] [Countable Y]
  [MeasurableSpace Y] [BorelSpace Y]

omit [Countable Y] in
/-- Necessity direction of the Bollobás–Varopoulos criterion: if $\nu \in \mathcal{D}_F$, then
$\nu(s) \le \lambda(F^l(s))$ for every finite $s \subseteq Y$. -/
theorem measure_finset_le_preimage_of_mem_selectionDistSet
    {lam : Measure T} {F : T → Set Y}
    {ν : ProbabilityMeasure Y}
    (hν : ν ∈ selectionDistSet lam F) (s : Finset Y) :
    (ν : Measure Y) (s : Set Y) ≤ lam (lowerInverse F (s : Set Y)) := by
  rcases hν with ⟨f, ⟨hf, hae⟩, hmap⟩
  rw [hmap, Measure.map_apply hf s.measurableSet]
  have hae_sub : f ⁻¹' (s : Set Y) ≤ᵐ[lam] lowerInverse F (s : Set Y) := by
    filter_upwards [hae] with t ht hts
    exact ⟨f t, ht, hts⟩
  exact measure_mono_ae hae_sub

private lemma mem_selectionDistSet_iff_forall_finset_of_nonempty
    {lam : Measure T} [IsProbabilityMeasure lam] [IsAtomless lam]
    {F : T → Set Y} (hne : ∀ t : T, (F t).Nonempty)
    (hmeas : IsClosedMeasurable F) (ν : ProbabilityMeasure Y) :
    ν ∈ selectionDistSet lam F ↔
      ∀ s : Finset Y, (ν : Measure Y) (s : Set Y) ≤ lam (lowerInverse F (s : Set Y)) := by
  refine ⟨fun hν s ↦ measure_finset_le_preimage_of_mem_selectionDistSet hν s, fun hhall ↦ ?_⟩
  classical
  let _ : Encodable Y := Encodable.ofCountable Y
  let E : ℕ → Set T := fun k ↦ match Encodable.decode₂ Y k with
    | some y => lowerInverse F {y}
    | none => ∅
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦ by
    dsimp [E]
    cases Encodable.decode₂ Y k with
    | some y => exact hmeas {y} isClosed_singleton
    | none => exact MeasurableSet.empty
  let w : ℕ → ℝ≥0∞ := fun k ↦ match Encodable.decode₂ Y k with
    | some y => (ν : Measure Y) {y}
    | none => 0
  have hhall_nat : ∀ s : Finset ℕ, ∑ k ∈ s, w k ≤ lam (⋃ k ∈ s, E k) := by
    intro s
    let sY : Finset Y := s.biUnion fun k ↦ (Encodable.decode₂ Y k).toFinset
    have hsum_eq : ∑ k ∈ s, w k = (ν : Measure Y) (sY : Set Y) := by
      have h1 : ∀ k ∈ s, w k = ∑ y ∈ (Encodable.decode₂ Y k).toFinset, (ν : Measure Y) {y} := by
        intro k _
        dsimp [w]
        cases Encodable.decode₂ Y k <;> simp
      have hdisj : (s : Set ℕ).PairwiseDisjoint
          fun k ↦ (Encodable.decode₂ Y k).toFinset := by
        intro k₁ _ k₂ _ hne_k
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        have h1' : y ∈ Encodable.decode₂ Y k₁ := Option.mem_toFinset.mp hy₁
        have h2' : y ∈ Encodable.decode₂ Y k₂ := Option.mem_toFinset.mp hy₂
        exact hne_k ((Encodable.mem_decode₂.mp h1').symm.trans (Encodable.mem_decode₂.mp h2'))
      calc ∑ k ∈ s, w k
          = ∑ k ∈ s, ∑ y ∈ (Encodable.decode₂ Y k).toFinset, (ν : Measure Y) {y} :=
              Finset.sum_congr rfl h1
        _ = ∑ y ∈ sY, (ν : Measure Y) {y} := (Finset.sum_biUnion hdisj).symm
        _ = (ν : Measure Y) (⋃ y ∈ sY, ({y} : Set Y)) :=
              (measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
                fun y _ ↦ measurableSet_singleton y).symm
        _ = (ν : Measure Y) (sY : Set Y) := by
              congr 1; ext y; simp
    have hunion_eq : (⋃ k ∈ s, E k) = lowerInverse F (sY : Set Y) := by
      ext t
      simp only [Set.mem_iUnion, E, mem_lowerInverse_iff]
      constructor
      · rintro ⟨k, hks, htE⟩
        cases hdec : Encodable.decode₂ Y k with
        | none => simp [hdec] at htE
        | some y =>
          rw [hdec] at htE
          rcases htE with ⟨y', hy'F, hy'eq⟩
          rw [Set.mem_singleton_iff] at hy'eq
          subst hy'eq
          refine ⟨y', hy'F, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨k, hks, ?_⟩)⟩
          exact Option.mem_toFinset.mpr hdec
      · rintro ⟨y, hyF, hysY⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hysY) with ⟨k, hks, hyk⟩
        refine ⟨k, hks, ?_⟩
        rw [Option.mem_toFinset.mp hyk]
        exact ⟨y, hyF, rfl⟩
    rw [hsum_eq, hunion_eq]
    exact hhall sY
  obtain ⟨B, hB_meas, hB_disj, hB_sub, hB_eq⟩ :=
    exists_nat_disjoint_subset_measure_eq E hE_meas w hhall_nat
  let C : Y → Set T := fun y ↦ B (Encodable.encode y)
  have hC_meas : ∀ y : Y, MeasurableSet (C y) := fun y ↦ hB_meas _
  have hC_disj : Pairwise (fun y₁ y₂ ↦ Disjoint (C y₁) (C y₂)) := fun y₁ y₂ hne ↦
    hB_disj fun h ↦ hne (Encodable.encode_injective h)
  have hC_sub : ∀ y : Y, C y ⊆ lowerInverse F {y} := by
    intro y t ht
    have htE := hB_sub (Encodable.encode y) ht
    dsimp [E] at htE
    rwa [Encodable.decode₂_encode] at htE
  have hC_eq : ∀ y : Y, lam (C y) = (ν : Measure Y) {y} := by
    intro y
    have h1 := hB_eq (Encodable.encode y)
    dsimp [w] at h1
    rwa [Encodable.decode₂_encode] at h1
  let U : Set T := ⋃ y : Y, C y
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hC_meas
  have hU_compl_null : lam Uᶜ = 0 := by
    have hU_meas_eq : lam U = 1 := by
      calc lam U
          = ∑' y : Y, lam (C y) := measure_iUnion hC_disj hC_meas
        _ = ∑' y : Y, (ν : Measure Y) {y} := tsum_congr hC_eq
        _ = (ν : Measure Y) (⋃ y : Y, ({y} : Set Y)) :=
              (measure_iUnion (fun y₁ y₂ hne ↦ Set.disjoint_singleton.mpr hne)
                fun y ↦ measurableSet_singleton y).symm
        _ = (ν : Measure Y) Set.univ := by
              congr 1; ext y; simp
        _ = 1 := measure_univ
    rw [measure_compl hU_meas (measure_ne_top lam U), measure_univ, hU_meas_eq, tsub_self]
  obtain ⟨f₀, hf₀⟩ := exists_everywhereMeasurableSelection_of_isClosedMeasurable_countable hne hmeas
  let f : T → Y := fun t ↦ if h : ∃ y : Y, t ∈ C y then h.choose else f₀ t
  have hf_on_C : ∀ (y : Y) (t : T), t ∈ C y → f t = y := by
    intro y t ht
    have hex : ∃ y' : Y, t ∈ C y' := ⟨y, ht⟩
    simp only [f, hex, ↓reduceDIte]
    by_contra hne_y
    exact Set.disjoint_left.mp (hC_disj hne_y) hex.choose_spec ht
  have hf_preimage : ∀ y : Y, f ⁻¹' {y} = C y ∪ (Uᶜ ∩ f₀ ⁻¹' {y}) := by
    intro y
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, U, Set.mem_iUnion]
    constructor
    · intro hft
      by_cases hex : ∃ y' : Y, t ∈ C y'
      · obtain ⟨y', hty'⟩ := hex
        have hy'y : y' = y := (hf_on_C y' t hty').symm.trans hft
        exact Or.inl (hy'y ▸ hty')
      · refine Or.inr ⟨hex, ?_⟩
        simp only [f, hex, ↓reduceDIte] at hft
        exact hft
    · rintro (htC | ⟨hnot, htf₀⟩)
      · exact hf_on_C y t htC
      · simp only [f, hnot, ↓reduceDIte]
        exact htf₀
  have hf_meas : Measurable f := by
    intro S _
    have hS_eq : f ⁻¹' S = ⋃ y : {y : Y // y ∈ S}, f ⁻¹' {y.1} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun hft ↦ ⟨⟨f t, hft⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
    rw [hS_eq]
    refine MeasurableSet.iUnion fun y ↦ ?_
    rw [hf_preimage y.1]
    exact (hC_meas y.1).union (hU_meas.compl.inter (hf₀.1 (measurableSet_singleton y.1)))
  have hf_sel : ∀ t : T, f t ∈ F t := by
    intro t
    by_cases hex : ∃ y : Y, t ∈ C y
    · obtain ⟨y, htC⟩ := hex
      rw [hf_on_C y t htC]
      obtain ⟨y', hy'F, hy'eq⟩ := hC_sub y htC
      rw [Set.mem_singleton_iff] at hy'eq
      rwa [hy'eq] at hy'F
    · simp only [f, hex, ↓reduceDIte]
      exact hf₀.2 t
  refine ⟨f, ⟨hf_meas, Eventually.of_forall hf_sel⟩, ?_⟩
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply hf_meas (measurableSet_singleton y), hf_preimage y]
  have hnull2 : lam (Uᶜ ∩ f₀ ⁻¹' {y}) = 0 :=
    measure_mono_null Set.inter_subset_left hU_compl_null
  have hdisj_y : Disjoint (C y) (Uᶜ ∩ f₀ ⁻¹' {y}) := by
    rw [Set.disjoint_left]
    intro t htC ht2
    exact ht2.1 (Set.mem_iUnion.mpr ⟨y, htC⟩)
  rw [measure_union hdisj_y (hU_meas.compl.inter (hf₀.1 (measurableSet_singleton y))),
    hnull2, add_zero, hC_eq y]

/-- **Bollobás–Varopoulos measurable selection realization theorem**: on an atomless probability
space $(T, \mathcal{T}, \lambda)$ with countable metric codomain $Y$, a probability measure
$\nu \in \mathcal{P}(Y)$ belongs to $\mathcal{D}_F$ if and only if
$\nu(s) \le \lambda(F^l(s))$ for every finite subset $s \subseteq Y$. -/
theorem mem_selectionDistSet_iff_forall_finset
    {lam : Measure T} [IsProbabilityMeasure lam] [IsAtomless lam]
    {F : T → Set Y} (hmeas : IsClosedMeasurable F) (ν : ProbabilityMeasure Y) :
    ν ∈ selectionDistSet lam F ↔
      ∀ s : Finset Y, (ν : Measure Y) (s : Set Y) ≤ lam (lowerInverse F (s : Set Y)) := by
  refine ⟨fun hν s ↦ measure_finset_le_preimage_of_mem_selectionDistSet hν s, fun hhall ↦ ?_⟩
  classical
  have hY_ne : Nonempty Y := by
    by_contra hY_empty
    rw [not_nonempty_iff] at hY_empty
    have h1 : (ν : Measure Y) Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨y₀⟩ := hY_ne
  let e : Encodable Y := Encodable.ofCountable Y
  let sNat : ℕ → Finset Y := fun n ↦
    (Finset.range n).biUnion fun k ↦ (@Encodable.decode₂ Y e k).toFinset
  let U : ℕ → Set Y := fun n ↦ (sNat n : Set Y)
  have hU_mono : Monotone U := fun m n hmn y hy ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hy) with ⟨k, hk, hyk⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hmn), hyk⟩)
  have hU_union : (⋃ n : ℕ, U n) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, U]
    refine ⟨@Encodable.encode Y e y + 1, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ?_)⟩
    exact ⟨@Encodable.encode Y e y, Finset.mem_range.mpr (Nat.lt_succ_self _),
      Option.mem_toFinset.mpr (@Encodable.decode₂_encode Y e y)⟩
  let E : Set T := lowerInverse F Set.univ
  have hE_meas : MeasurableSet E := hmeas Set.univ isClosed_univ
  have hE_ge_one : 1 ≤ lam E := by
    calc (1 : ℝ≥0∞)
        = (ν : Measure Y) Set.univ := measure_univ.symm
      _ = (ν : Measure Y) (⋃ n : ℕ, U n) := by rw [hU_union]
      _ = ⨆ n : ℕ, (ν : Measure Y) (U n) := hU_mono.measure_iUnion
      _ ≤ lam E := iSup_le fun n ↦ (hhall (sNat n)).trans (measure_mono fun t ⟨y, hyF, _⟩ ↦
            ⟨y, hyF, Set.mem_univ y⟩)
  have hE_eq_one : lam E = 1 :=
    le_antisymm ((measure_mono (Set.subset_univ E)).trans_eq measure_univ) hE_ge_one
  have hE_compl_zero : lam Eᶜ = 0 := by
    rw [measure_compl hE_meas (measure_ne_top lam E), measure_univ, hE_eq_one, tsub_self]
  have hae_E : ∀ᵐ t ∂lam, t ∈ E := ae_iff.mpr hE_compl_zero
  let F' : T → Set Y := fun t ↦ if t ∈ E then F t else {y₀}
  have hF'_ne : ∀ t : T, (F' t).Nonempty := fun t ↦ by
    by_cases ht : t ∈ E
    · simp only [F', ht, ↓reduceIte]
      exact (mem_lowerInverse_iff.mp ht).mono Set.inter_subset_left
    · simp only [F', ht, ↓reduceIte]
      exact ⟨y₀, Set.mem_singleton y₀⟩
  have hF'_meas : IsClosedMeasurable F' := by
    intro K hK
    have heq : lowerInverse F' K =
        (E ∩ lowerInverse F K) ∪ (Eᶜ ∩ if y₀ ∈ K then Set.univ else ∅) := by
      ext t
      simp only [mem_lowerInverse_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases ht : t ∈ E
      · simp [F', ht]
      · by_cases hy₀ : y₀ ∈ K <;> simp [F', ht, hy₀]
    rw [heq]
    exact (hE_meas.inter (hmeas K hK)).union
      (hE_meas.compl.inter (by split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]))
  have hF'_hall : ∀ s : Finset Y,
      (ν : Measure Y) (s : Set Y) ≤ lam (lowerInverse F' (s : Set Y)) := by
    intro s
    have h_ae_sub : lowerInverse F (s : Set Y) ≤ᵐ[lam] lowerInverse F' (s : Set Y) :=
      hae_E.mono fun t ht hts ↦ by simpa [F', ht] using hts
    exact (hhall s).trans (measure_mono_ae h_ae_sub)
  obtain ⟨f, ⟨hf, hae'⟩, hmap⟩ :=
    (mem_selectionDistSet_iff_forall_finset_of_nonempty hF'_ne hF'_meas ν).mpr hF'_hall
  refine ⟨f, ⟨hf, ?_⟩, hmap⟩
  filter_upwards [hae', hae_E] with t htF' htE
  simpa [F', htE] using htF'

omit [BorelSpace Y] in
/-- **Lemma 3(1) [19]**: For a nonempty closed-set measurable correspondence $F$ into a countable
metric space $Y$, $\mathcal{D}_F$ is nonempty. -/
theorem selectionDistSet_nonempty
    (lam : Measure T) [IsProbabilityMeasure lam]
    {F : T → Set Y} (hne : ∀ t : T, (F t).Nonempty) (hmeas : IsClosedMeasurable F) :
    (selectionDistSet lam F).Nonempty := by
  obtain ⟨f₀, hf₀⟩ := exists_everywhereMeasurableSelection_of_isClosedMeasurable_countable hne hmeas
  exact ⟨_, map_mem_selectionDistSet_of_isEverywhereMeasurableSelection lam hf₀⟩

/-- **Lemma 3(2) [19]**: On an atomless probability space $(T, \mathcal{T}, \lambda)$ with
countable metric codomain $Y$, the image of $\mathcal{D}_F$ in $\mathcal{M}(Y)$ is convex. -/
theorem convex_toMeasure_selectionDistSet
    (lam : Measure T) [IsProbabilityMeasure lam] [IsAtomless lam]
    {F : T → Set Y} (hmeas : IsClosedMeasurable F) :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure Y → Measure Y) '' selectionDistSet lam F) := by
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
  let μ_mix : Measure Y := (a : ℝ≥0∞) • (ν₁ : Measure Y) + (b : ℝ≥0∞) • (ν₂ : Measure Y)
  have hprob_mix : IsProbabilityMeasure μ_mix := by
    refine ⟨?_⟩
    simp only [μ_mix, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact_mod_cast hab
  let ν_mix : ProbabilityMeasure Y := ⟨μ_mix, hprob_mix⟩
  refine ⟨ν_mix, ?_, rfl⟩
  rw [mem_selectionDistSet_iff_forall_finset hmeas]
  intro s
  have h1 := measure_finset_le_preimage_of_mem_selectionDistSet hν₁ s
  have h2 := measure_finset_le_preimage_of_mem_selectionDistSet hν₂ s
  calc (ν_mix : Measure Y) (s : Set Y)
      = (a : ℝ≥0∞) * (ν₁ : Measure Y) (s : Set Y) +
          (b : ℝ≥0∞) * (ν₂ : Measure Y) (s : Set Y) := by
        simp [ν_mix, μ_mix]
    _ ≤ (a : ℝ≥0∞) * lam (lowerInverse F (s : Set Y)) +
          (b : ℝ≥0∞) * lam (lowerInverse F (s : Set Y)) := by
        gcongr
    _ = ((a + b : ℝ≥0) : ℝ≥0∞) * lam (lowerInverse F (s : Set Y)) := by
        push_cast; ring
    _ = lam (lowerInverse F (s : Set Y)) := by
        rw [hab]; simp

/-- Convexity of `ProbabilityMeasure.toWeakDualBCF '' selectionDistSet lam F` in
`WeakDual ℝ (Y →ᵇ ℝ)` (Lemma 3(2)). -/
theorem convex_image_toWeakDualBCF_selectionDistSet
    (lam : Measure T) [IsProbabilityMeasure lam] [IsAtomless lam]
    {F : T → Set Y} (hmeas : IsClosedMeasurable F) :
    Convex ℝ (ProbabilityMeasure.toWeakDualBCF '' selectionDistSet lam F) :=
  convex_image_toWeakDualBCF_of_convex_toMeasure
    (convex_toMeasure_selectionDistSet lam hmeas)

omit [Countable Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Pointwise limit of the measures of shrinking open neighborhoods of a finite set $s \subseteq Y$
under `lowerInverse F`: if $F(t)$ is compact for all $t$, then
$\lambda(F^l(\bigcup_{y \in s} B(y, 1/(m+1)))) \to \lambda(F^l(s))$ as $m \to \infty$. -/
private lemma tendsto_measure_lowerInverse_finset_nhds
    (lam : Measure T) [IsFiniteMeasure lam] {F : T → Set Y}
    (hcpt : ∀ t : T, IsCompact (F t)) (hmeas : IsClosedMeasurable F) (s : Finset Y) :
    Tendsto (fun m : ℕ ↦
        lam (lowerInverse F (⋃ y ∈ s, Metric.ball y (1 / (m + 1 : ℝ)))))
      atTop (𝓝 (lam (lowerInverse F (s : Set Y)))) := by
  let U : ℕ → Set Y := fun m ↦ ⋃ y ∈ s, Metric.ball y (1 / (m + 1 : ℝ))
  have hU_open : ∀ m : ℕ, IsOpen (U m) := fun m ↦
    isOpen_biUnion fun y _ ↦ Metric.isOpen_ball
  have hU_anti : Antitone fun m : ℕ ↦ lowerInverse F (U m) := by
    intro m₁ m₂ hm t ⟨y, hyF, hyU⟩
    rcases Set.mem_iUnion₂.mp hyU with ⟨y₀, hy₀s, hy_ball⟩
    refine ⟨y, hyF, Set.mem_iUnion₂.mpr ⟨y₀, hy₀s, ?_⟩⟩
    rw [Metric.mem_ball] at hy_ball ⊢
    have hle : (1 / (m₂ + 1 : ℝ)) ≤ 1 / (m₁ + 1 : ℝ) := by gcongr
    exact hy_ball.trans_le hle
  have h_inter : (⋂ m : ℕ, lowerInverse F (U m)) = lowerInverse F (s : Set Y) := by
    ext t
    simp only [Set.mem_iInter, mem_lowerInverse_iff, Set.Nonempty, Set.mem_inter_iff]
    constructor
    · intro hall
      choose y hyF hyU using hall
      obtain ⟨y₀, hy₀F, φ, hφ_mono, hφ_tendsto⟩ := (hcpt t).isSeqCompact hyF
      have hdist_tendsto :
          Tendsto (fun k ↦ Metric.infDist (y (φ k)) (s : Set Y)) atTop
            (𝓝 (Metric.infDist y₀ (s : Set Y))) :=
        (Metric.continuous_infDist_pt (s : Set Y)).continuousAt.tendsto.comp hφ_tendsto
      have hdist_bound : ∀ k : ℕ,
          Metric.infDist (y (φ k)) (s : Set Y) ≤ 1 / ((φ k : ℝ) + 1) := by
        intro k
        rcases Set.mem_iUnion₂.mp (hyU (φ k)) with ⟨z, hzs, hyz⟩
        exact (Metric.infDist_le_dist_of_mem hzs).trans (le_of_lt (Metric.mem_ball.mp hyz))
      have hdist_zero_lim :
          Tendsto (fun k ↦ Metric.infDist (y (φ k)) (s : Set Y)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
          (fun _ ↦ Metric.infDist_nonneg) hdist_bound
      have hinf0 : Metric.infDist y₀ (s : Set Y) = 0 :=
        tendsto_nhds_unique hdist_tendsto hdist_zero_lim
      by_cases hs_ne : (s : Set Y).Nonempty
      · exact ⟨y₀, hy₀F, (s.finite_toSet.isClosed.mem_iff_infDist_zero hs_ne).mpr hinf0⟩
      · have hs_empty : s = ∅ :=
          Finset.coe_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hs_ne)
        have h0 := hyU 0
        simp [U, hs_empty] at h0
    · rintro ⟨y, hyF, hys⟩ m
      refine ⟨y, hyF, Set.mem_iUnion₂.mpr ⟨y, hys, ?_⟩⟩
      exact Metric.mem_ball_self (by positivity)
  rw [← h_inter]
  refine tendsto_measure_iInter_atTop
    (fun m ↦ (hmeas.isEffrosMeasurable (U m) (hU_open m)).nullMeasurableSet)
    hU_anti ⟨0, measure_ne_top lam _⟩

/-- **Lemma 4 (Closedness) [19]**: For a compact-valued closed-set measurable correspondence $F$
into a countable metric space $Y$ over an atomless probability space, $\mathcal{D}_F$ is weakly
closed in $\mathcal{P}(Y)$. -/
theorem isClosed_selectionDistSet
    (lam : Measure T) [IsProbabilityMeasure lam] [IsAtomless lam]
    {F : T → Set Y} (hcpt : ∀ t : T, IsCompact (F t)) (hmeas : IsClosedMeasurable F) :
    IsClosed (selectionDistSet lam F) := by
  rw [← closure_subset_iff_isClosed]
  intro ν hν_cl
  rw [mem_selectionDistSet_iff_forall_finset hmeas]
  intro s
  have : NeBot (𝓝[selectionDistSet lam F] ν) := mem_closure_iff_nhdsWithin_neBot.mp hν_cl
  have h_nhds : ∀ m : ℕ,
      (ν : Measure Y) (s : Set Y) ≤
        lam (lowerInverse F (⋃ y ∈ s, Metric.ball y (1 / (m + 1 : ℝ)))) := by
    intro m
    let U : Set Y := ⋃ y ∈ s, Metric.ball y (1 / (m + 1 : ℝ))
    have hU_open : IsOpen U := isOpen_biUnion fun y _ ↦ Metric.isOpen_ball
    have hs_sub : (s : Set Y) ⊆ U := fun y hy ↦
      Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (by positivity)⟩
    have hliminf :
        (ν : Measure Y) U ≤
          (𝓝[selectionDistSet lam F] ν).liminf
            (fun μ : ProbabilityMeasure Y ↦ (μ : Measure Y) U) :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto
        (tendsto_id'.mpr nhdsWithin_le_nhds) hU_open
    have hev : ∀ᶠ μ : ProbabilityMeasure Y in 𝓝[selectionDistSet lam F] ν,
        (μ : Measure Y) U ≤ lam (lowerInverse F U) := by
      filter_upwards [self_mem_nhdsWithin] with μ hμ
      rcases hμ with ⟨f, ⟨hf, hae⟩, hmap⟩
      rw [hmap, Measure.map_apply hf hU_open.measurableSet]
      refine measure_mono_ae ?_
      filter_upwards [hae] with t ht htf
      exact ⟨f t, ht, htf⟩
    have hliminf_le :
        (𝓝[selectionDistSet lam F] ν).liminf
            (fun μ : ProbabilityMeasure Y ↦ (μ : Measure Y) U) ≤
          lam (lowerInverse F U) :=
      Filter.liminf_le_of_frequently_le hev.frequently
    exact ((ν : Measure Y).mono hs_sub).trans (hliminf.trans hliminf_le)
  exact ge_of_tendsto (tendsto_measure_lowerInverse_finset_nhds lam hcpt hmeas s)
    (Eventually.of_forall h_nhds)

/-- **Lemma 4 [19]**: If $(T, \mathcal{T}, \lambda)$ is an atomless probability space, $Y$ is a
countable complete metric space, and $F : T \to \mathcal{P}(Y)$ is a compact-valued measurable
correspondence, then $\mathcal{D}_F$ is compact in the weak topology on $\mathcal{P}(Y)$. -/
theorem isCompact_selectionDistSet [CompleteSpace Y]
    (lam : Measure T) [IsProbabilityMeasure lam] [IsAtomless lam]
    {F : T → Set Y} (hcpt : ∀ t : T, IsCompact (F t)) (hmeas : IsClosedMeasurable F) :
    IsCompact (selectionDistSet lam F) := by
  by_cases hY : IsEmpty Y
  · have hsub : selectionDistSet lam F = ∅ := by
      ext ν
      have h1 : (ν : Measure Y) Set.univ = 1 := measure_univ
      rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty] at h1
      exact absurd h1 zero_ne_one
    rw [hsub]
    exact isCompact_empty
  have : Nonempty Y := not_isEmpty_iff.mp hY
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure Y) : Measure Y) | μ ∈ selectionDistSet lam F} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨e, he_surj⟩ := exists_surjective_nat Y
    let ε₀ : ℝ≥0∞ := min ε 1
    have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
    let U : ℕ → ℕ → Set Y := fun k m ↦
      ⋃ j : Fin m, Metric.closedBall (e j.1) (1 / (k + 1 : ℝ))
    have hU_closed : ∀ k m : ℕ, IsClosed (U k m) := fun k m ↦
      isClosed_iUnion_of_finite fun _ ↦ Metric.isClosed_closedBall
    have hU_anti : ∀ k : ℕ, Antitone fun m : ℕ ↦ lowerInverse F (U k m)ᶜ := by
      intro k m₁ m₂ hm t ⟨y, hyF, hyc⟩
      refine ⟨y, hyF, fun hy₁ ↦ hyc ?_⟩
      rcases Set.mem_iUnion.mp hy₁ with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨⟨j.1, j.2.trans_le hm⟩, hj⟩
    have hU_inter : ∀ k : ℕ, (⋂ m : ℕ, lowerInverse F (U k m)ᶜ) = ∅ := by
      intro k
      ext t
      simp only [Set.mem_iInter, mem_lowerInverse_iff, Set.mem_empty_iff_false,
        iff_false, not_forall]
      let B : ℕ → Set Y := fun j ↦ Metric.ball (e j) (1 / (k + 1 : ℝ))
      have hcov : F t ⊆ ⋃ j : ℕ, B j := fun y _ ↦ by
        obtain ⟨j, rfl⟩ := he_surj y
        exact Set.mem_iUnion.mpr ⟨j, Metric.mem_ball_self (by positivity)⟩
      obtain ⟨s, hs⟩ := (hcpt t).elim_finite_subcover B (fun _ ↦ Metric.isOpen_ball) hcov
      let m : ℕ := s.sup id + 1
      have hsub : F t ⊆ U k m := fun y hyF ↦ by
        rcases Set.mem_iUnion₂.mp (hs hyF) with ⟨j, hjs, hyB⟩
        have hjm : j < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hjs)
        exact Set.mem_iUnion.mpr ⟨⟨j, hjm⟩, Metric.ball_subset_closedBall hyB⟩
      refine ⟨m, ?_⟩
      rintro ⟨y, hyF, hyc⟩
      exact hyc (hsub hyF)
    have hU_tendsto : ∀ k : ℕ,
        Tendsto (fun m : ℕ ↦ lam (lowerInverse F (U k m)ᶜ)) atTop (𝓝 0) := by
      intro k
      have h1 : Tendsto (fun m : ℕ ↦ lam (lowerInverse F (U k m)ᶜ)) atTop
          (𝓝 (lam (⋂ m : ℕ, lowerInverse F (U k m)ᶜ))) :=
        tendsto_measure_iInter_atTop
          (fun m ↦ (hmeas.isEffrosMeasurable _
            (hU_closed k m).isOpen_compl).nullMeasurableSet)
          (hU_anti k) ⟨0, measure_ne_top lam _⟩
      rwa [hU_inter k, measure_empty] at h1
    have hex_m : ∀ k : ℕ, ∃ m : ℕ,
        lam (lowerInverse F (U k m)ᶜ) < (ε₀ / 2) * (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      have hpos : 0 < (ε₀ / 2) * (2⁻¹ : ℝ≥0∞) ^ k :=
        ENNReal.mul_pos (ne_of_gt (ENNReal.div_pos (ne_of_gt hε₀_pos) ENNReal.ofNat_ne_top))
          (pow_ne_zero k (by simp))
      obtain ⟨m, hm⟩ := eventually_atTop.mp ((hU_tendsto k).eventually_lt_const hpos)
      exact ⟨m, hm m le_rfl⟩
    choose mk hmk using hex_m
    let K : Set Y := ⋂ k : ℕ, U k (mk k)
    have hK_closed : IsClosed K := isClosed_iInter fun k ↦ hU_closed k (mk k)
    have hK_tb : TotallyBounded K := by
      classical
      rw [Metric.totallyBounded_iff]
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      refine ⟨(Finset.range (mk k)).image e, Finset.finite_toSet _, fun y hyK ↦ ?_⟩
      rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hyK k) with ⟨j, hj⟩
      refine Set.mem_iUnion₂.mpr ⟨e j.1, ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_range.mpr j.2))
      · exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hj).trans_lt hk)
    have hK_cpt : IsCompact K :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨hK_tb, hK_closed.isComplete⟩
    refine ⟨K, hK_cpt, ?_⟩
    rintro _ ⟨μ, ⟨f, ⟨hf, hae⟩, hmap⟩, rfl⟩
    have hterm : ∀ k : ℕ,
        (μ : Measure Y) (U k (mk k))ᶜ ≤ lam (lowerInverse F (U k (mk k))ᶜ) := by
      intro k
      rw [hmap, Measure.map_apply hf (hU_closed k (mk k)).isOpen_compl.measurableSet]
      refine measure_mono_ae ?_
      filter_upwards [hae] with t ht htf
      exact ⟨f t, ht, htf⟩
    calc (μ : Measure Y) Kᶜ
        = (μ : Measure Y) (⋃ k : ℕ, (U k (mk k))ᶜ) := by rw [Set.compl_iInter]
      _ ≤ ∑' k : ℕ, (μ : Measure Y) (U k (mk k))ᶜ := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, lam (lowerInverse F (U k (mk k))ᶜ) := tsum_le_tsum hterm
      _ ≤ ∑' k : ℕ, (ε₀ / 2) * (2⁻¹ : ℝ≥0∞) ^ k :=
          tsum_le_tsum fun k ↦ le_of_lt (hmk k)
      _ = (ε₀ / 2) * ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
      _ = (ε₀ / 2) * 2 := by
          rw [ENNReal.tsum_geometric]
          have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
            rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by simp)]
          rw [hsub]
          simp
      _ = ε₀ := ENNReal.div_mul_cancel (by norm_num) (by simp)
      _ ≤ ε := min_le_left _ _
  have hcl_cpt : IsCompact (closure (selectionDistSet lam F)) :=
    isCompact_closure_of_isTightMeasureSet htight
  rwa [(isClosed_selectionDistSet lam hcpt hmeas).closure_eq] at hcl_cpt

/-- **Lemma 5 [19]**: Let $X$ be a metric space, $(T, \mathcal{T}, \lambda)$ an atomless
probability space, $Y$ a countable complete metric space, and $F : T \times X \to \mathcal{P}(Y)$ a
correspondence such that for each $x \in K$, $F(\cdot, x)$ is compact-valued and measurable, for
each $t \in T$, $F(t, \cdot)$ is upper hemicontinuous on $K$, and there exists a compact-valued
correspondence $H : T \to \mathcal{P}(Y)$ with $F(t, x) \subseteq H(t)$ for all $t \in T$ and
$x \in K$. Then $x \mapsto \mathcal{D}_{F(\cdot, x)}$ is upper hemicontinuous on $K$. -/
theorem upperHemicontinuousOn_selectionDistSet {X : Type*} [MetricSpace X] [CompleteSpace Y]
    (lam : Measure T) [IsProbabilityMeasure lam] [IsAtomless lam]
    {K : Set X} {F : T → X → Set Y} {H : T → Set Y}
    (hcpt : ∀ x ∈ K, ∀ t : T, IsCompact (F t x))
    (hmeas : ∀ x ∈ K, IsClosedMeasurable (fun t ↦ F t x))
    (huhc : ∀ t : T, UpperHemicontinuousOn (fun x ↦ F t x) K)
    (hH_cpt : ∀ t : T, IsCompact (H t))
    (hsub : ∀ x ∈ K, ∀ t : T, F t x ⊆ H t) :
    UpperHemicontinuousOn (fun x ↦ selectionDistSet lam (fun t ↦ F t x)) K := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]
  intro x hxK V hV_open hFx_sub
  by_contra hnot_nhds
  rw [Filter.not_eventually] at hnot_nhds
  have hfreq : ∀ n : ℕ, ∃ x' ∈ K,
      dist x' x < 1 / (n + 1 : ℝ) ∧
      ∃ ν' ∈ selectionDistSet lam (fun t ↦ F t x'), ν' ∈ Vᶜ := by
    intro n
    have hball : Metric.ball x (1 / (n + 1 : ℝ)) ∈ 𝓝[K] x :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by positivity))
    obtain ⟨x', hx'_not, hx'_ball, hx'_K⟩ :=
      (hnot_nhds.and_eventually (Filter.inter_mem hball self_mem_nhdsWithin)).exists
    rw [Set.not_subset] at hx'_not
    obtain ⟨ν', hν'F, hν'V⟩ := hx'_not
    exact ⟨x', hx'_K, Metric.mem_ball.mp hx'_ball, ν', hν'F, hν'V⟩
  choose xn hxnK hxn_dist νn hνnF hνnVc using hfreq
  have hxn_tendsto : Tendsto xn atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg)
      fun n ↦ le_of_lt (hxn_dist n)
  let H₀ : T → Set Y := fun t ↦ closure (⋃ n : ℕ, F t (xn n))
  have hH₀_sub : ∀ t : T, H₀ t ⊆ H t := fun t ↦
    closure_minimal (Set.iUnion_subset fun n ↦ hsub (xn n) (hxnK n) t) (hH_cpt t).isClosed
  have hH₀_cpt : ∀ t : T, IsCompact (H₀ t) := fun t ↦
    (hH_cpt t).of_isClosed_subset isClosed_closure (hH₀_sub t)
  have hH₀_eff : MeasureTheory.IsEffrosMeasurable H₀ := by
    intro U hU
    have h_eq : SetValuedMap.preimage H₀ U =
        ⋃ n : ℕ, SetValuedMap.preimage (fun t ↦ F t (xn n)) U := by
      ext t
      simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, Set.mem_inter_iff,
        Set.mem_iUnion, H₀]
      constructor
      · rintro ⟨y, hy_cl, hyU⟩
        obtain ⟨y', hy'U, hy'u⟩ := mem_closure_iff.mp hy_cl U hU hyU
        rcases Set.mem_iUnion.mp hy'u with ⟨n, hy'n⟩
        exact ⟨n, y', hy'n, hy'U⟩
      · rintro ⟨n, y, hyF, hyU⟩
        exact ⟨y, subset_closure (Set.mem_iUnion.mpr ⟨n, hyF⟩), hyU⟩
    rw [h_eq]
    exact MeasurableSet.iUnion fun n ↦ (hmeas (xn n) (hxnK n)).isEffrosMeasurable U hU
  have hH₀_meas : IsClosedMeasurable H₀ :=
    IsEffrosMeasurable.isClosedMeasurable_of_isCompact hH₀_eff hH₀_cpt
  let KH : Set (ProbabilityMeasure Y) := selectionDistSet lam H₀
  have hKH_cpt : IsCompact KH := isCompact_selectionDistSet lam hH₀_cpt hH₀_meas
  have hνn_mem : ∀ n : ℕ, νn n ∈ Vᶜ ∩ KH := fun n ↦
    ⟨hνnVc n,
      selectionDistSet_mono (fun t ↦ (Set.subset_iUnion (fun k ↦ F t (xn k)) n).trans
        subset_closure) (hνnF n)⟩
  obtain ⟨ν, hν_mem, hν_cluster⟩ :=
    (hKH_cpt.inter_left hV_open.isClosed_compl).exists_clusterPt
      (f := Filter.map νn atTop)
      (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hνn_mem)))
  let 𝓕 : Filter (X × ProbabilityMeasure Y) :=
    Filter.map (fun n ↦ (xn n, νn n)) atTop ⊓ 𝓝 (x, ν)
  have h𝓕_neBot : NeBot 𝓕 := by
    rw [Filter.neBot_iff]
    intro hbot
    rw [Filter.inf_eq_bot_iff] at hbot
    rcases hbot with ⟨A, hA_map, B, hB_nhds, hAB⟩
    rw [nhds_prod_eq] at hB_nhds
    rcases Filter.mem_prod_iff.mp hB_nhds with ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩
    have h_ev1 : ∀ᶠ n in atTop, xn n ∈ U₁ := hxn_tendsto.eventually hU₁
    have h_ev2 : ∀ᶠ n in atTop, (xn n, νn n) ∈ A := Filter.mem_map.mp hA_map
    have h_freq2 : ∃ᶠ n in atTop, νn n ∈ U₂ :=
      Filter.frequently_map.mp (hν_cluster.frequently hU₂)
    obtain ⟨n, hnU₂, hnU₁, hnA⟩ := (h_freq2.and_eventually (h_ev1.and h_ev2)).exists
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hAB) hnA (hU₁₂ ⟨hnU₁, hnU₂⟩)
  have h𝓕_fst : Tendsto Prod.fst 𝓕 (𝓝 x) :=
    tendsto_inf_right continuous_fst.continuousAt.tendsto
  have h𝓕_snd : Tendsto Prod.snd 𝓕 (𝓝 ν) :=
    tendsto_inf_right continuous_snd.continuousAt.tendsto
  have h𝓕_mem : ∀ᶠ p in 𝓕, p.1 ∈ K ∧ p.2 ∈ selectionDistSet lam (fun t ↦ F t p.1) := by
    refine Filter.mem_inf_of_left (Filter.mem_map.mpr ?_)
    exact Eventually.of_forall fun n ↦ ⟨hxnK n, hνnF n⟩
  have hν_in_Fx : ν ∈ selectionDistSet lam (fun t ↦ F t x) := by
    rw [mem_selectionDistSet_iff_forall_finset (hmeas x hxK)]
    intro s
    have h_m : ∀ m : ℕ,
        (ν : Measure Y) (s : Set Y) ≤
          lam (lowerInverse (fun t ↦ F t x)
            (⋃ y ∈ s, Metric.closedBall y (1 / (m + 1 : ℝ)))) := by
      intro m
      let U : Set Y := ⋃ y ∈ s, Metric.ball y (1 / (m + 1 : ℝ))
      let W : Set Y := ⋃ y ∈ s, Metric.closedBall y (1 / (m + 1 : ℝ))
      have hU_open : IsOpen U := isOpen_biUnion fun y _ ↦ Metric.isOpen_ball
      have hW_closed : IsClosed W :=
        s.finite_toSet.isClosed_biUnion fun y _ ↦ Metric.isClosed_closedBall
      have hs_sub_U : (s : Set Y) ⊆ U := fun y hy ↦
        Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (by positivity)⟩
      have hU_sub_W : U ⊆ W := Set.iUnion₂_mono fun y _ ↦ Metric.ball_subset_closedBall
      have h1 : (ν : Measure Y) U ≤ 𝓕.liminf (fun p ↦ (p.2 : Measure Y) U) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto h𝓕_snd hU_open
      by_cases hνU0 : (ν : Measure Y) U = 0
      · exact ((ν : Measure Y).mono hs_sub_U).trans (by simp [hνU0])
      have h_approx : ∀ k : ℕ, ∃ y_k ∈ K,
          dist y_k x < 1 / (k + 1 : ℝ) ∧
          (ν : Measure Y) U ≤
            lam (lowerInverse (fun t ↦ F t y_k) U) + (1 / ((k : ℝ≥0∞) + 1)) := by
        intro k
        have hk_pos : (1 / ((k : ℝ≥0∞) + 1)) ≠ 0 := by
          simp [ENNReal.add_eq_top]
        have hlt : (ν : Measure Y) U - (1 / ((k : ℝ≥0∞) + 1)) < (ν : Measure Y) U :=
          ENNReal.sub_lt_self (measure_ne_top _ _) hνU0 hk_pos
        have hev_lt : ∀ᶠ p in 𝓕,
            (ν : Measure Y) U - (1 / ((k : ℝ≥0∞) + 1)) < (p.2 : Measure Y) U :=
          Filter.eventually_lt_of_lt_liminf (hlt.trans_le h1)
        have hev_ball : ∀ᶠ p in 𝓕, dist p.1 x < 1 / (k + 1 : ℝ) :=
          h𝓕_fst.eventually (Metric.ball_mem_nhds x (by positivity))
        obtain ⟨p, hp_lt, hp_ball, hpK, hpF⟩ :=
          (hev_lt.and (hev_ball.and h𝓕_mem)).exists
        rcases hpF with ⟨f, ⟨hf, hae⟩, hmap⟩
        have hp_le : (p.2 : Measure Y) U ≤ lam (lowerInverse (fun t ↦ F t p.1) U) := by
          rw [hmap, Measure.map_apply hf hU_open.measurableSet]
          refine measure_mono_ae ?_
          filter_upwards [hae] with t ht htf
          exact ⟨f t, ht, htf⟩
        have hsub_le : (ν : Measure Y) U ≤
            lam (lowerInverse (fun t ↦ F t p.1) U) + (1 / ((k : ℝ≥0∞) + 1)) :=
          tsub_le_iff_right.mp ((le_of_lt hp_lt).trans hp_le)
        exact ⟨p.1, hpK, hp_ball, hsub_le⟩
      choose yk hykK hyk_dist hyk_le using h_approx
      have hyk_tendsto : Tendsto yk atTop (𝓝 x) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg)
          fun k ↦ le_of_lt (hyk_dist k)
      let S : ℕ → Set T := fun N ↦
        ⋃ k : ℕ, ⋃ (_ : N ≤ k), lowerInverse (fun t ↦ F t (yk k)) U
      have hS_meas : ∀ N : ℕ, MeasurableSet (S N) := fun N ↦
        MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
          (hmeas (yk k) (hykK k)).isEffrosMeasurable U hU_open
      have hS_anti : Antitone S := by
        intro N₁ N₂ hN t ht
        rcases Set.mem_iUnion.mp ht with ⟨k, hk⟩
        rcases Set.mem_iUnion.mp hk with ⟨hNk, htk⟩
        exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hN.trans hNk, htk⟩⟩
      have hS_tendsto : Tendsto (fun N ↦ lam (S N)) atTop (𝓝 (lam (⋂ N, S N))) :=
        tendsto_measure_iInter_atTop (fun N ↦ (hS_meas N).nullMeasurableSet)
          hS_anti ⟨0, measure_ne_top lam _⟩
      have h3 : (ν : Measure Y) U ≤ lam (⋂ N, S N) := by
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hε2_pos : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
        obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε2_pos
        have hlt_inter : lam (⋂ N, S N) < lam (⋂ N, S N) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.lt_add_right (ne_of_lt (measure_lt_top lam _)) (by simp [hε.ne'])
        have hev_S : ∀ᶠ N in atTop,
            lam (S N) < lam (⋂ M, S M) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
          hS_tendsto.eventually_lt_const hlt_inter
        obtain ⟨N, hN_lt, hN_ge⟩ := (hev_S.and (Filter.eventually_ge_atTop N₀)).exists
        have h1_mul : (1 : ℝ) ≤ ((ε : ℝ) / 2) * ((N : ℝ) + 1) := by
          have hle : (1 : ℝ) / ((N : ℝ) + 1) ≤ (ε : ℝ) / 2 := by
            have hle' : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by
              gcongr
            exact hle'.trans (le_of_lt hN₀)
          exact (div_le_iff₀ (by positivity)).mp hle
        have h1_nn : (1 : ℝ≥0) ≤ (ε / 2) * ((N : ℝ≥0) + 1) := by exact_mod_cast h1_mul
        have h1_enn : (1 : ℝ≥0∞) ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) * ((N : ℝ≥0∞) + 1) := by
          exact_mod_cast h1_nn
        have hdiv_le : (1 : ℝ≥0∞) / ((N : ℝ≥0∞) + 1) ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.div_le_of_le_mul h1_enn
        have hsub_SN : lowerInverse (fun t ↦ F t (yk N)) U ⊆ S N := fun t ht ↦
          Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨le_rfl, ht⟩⟩
        calc (ν : Measure Y) U
            ≤ lam (lowerInverse (fun t ↦ F t (yk N)) U) + (1 / ((N : ℝ≥0∞) + 1)) := hyk_le N
          _ ≤ lam (S N) + (1 / ((N : ℝ≥0∞) + 1)) :=
              add_le_add (measure_mono hsub_SN) le_rfl
          _ ≤ (lam (⋂ M, S M) + ((ε / 2 : ℝ≥0) : ℝ≥0∞)) + ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
              add_le_add (le_of_lt hN_lt) hdiv_le
          _ = lam (⋂ M, S M) + (ε : ℝ≥0∞) := by
              rw [add_assoc, ← ENNReal.coe_add, add_halves]
      have h_inter_sub : (⋂ N, S N) ⊆ lowerInverse (fun t ↦ F t x) W := by
        intro t ht
        simp only [Set.mem_iInter, S, Set.mem_iUnion, mem_lowerInverse_iff] at ht ⊢
        by_contra hdisjW
        rw [Set.not_nonempty_iff_eq_empty] at hdisjW
        have hF_sub_Wc : F t x ⊆ Wᶜ := Set.subset_compl_iff_disjoint_right.mpr
          (Set.disjoint_iff_inter_eq_empty.mpr hdisjW)
        have hnhds := (upperHemicontinuousOn_iff_forall_isOpen.mp (huhc t))
          x hxK Wᶜ hW_closed.isOpen_compl hF_sub_Wc
        have ht_tendsto : Tendsto yk atTop (𝓝[K] x) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hyk_tendsto (Eventually.of_forall hykK)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_tendsto.eventually hnhds)
        obtain ⟨k, hkN, y, hyF, hyU⟩ := ht N
        exact hN k hkN hyF (hU_sub_W hyU)
      exact ((ν : Measure Y).mono hs_sub_U).trans (h3.trans (measure_mono h_inter_sub))
    have h_m' : ∀ m : ℕ,
        (ν : Measure Y) (s : Set Y) ≤
          lam (lowerInverse (fun t ↦ F t x) (⋃ y ∈ s, Metric.ball y (1 / (m + 1 : ℝ)))) := by
      intro m
      have h1 := h_m (m + 1)
      refine h1.trans (measure_mono ?_)
      intro t ⟨y, hyF, hyW⟩
      rcases Set.mem_iUnion₂.mp hyW with ⟨y₀, hy₀s, hy_cball⟩
      refine ⟨y, hyF, Set.mem_iUnion₂.mpr ⟨y₀, hy₀s, ?_⟩⟩
      rw [Metric.mem_closedBall] at hy_cball
      rw [Metric.mem_ball]
      have hlt : (1 / ((m + 1 : ℕ) + 1 : ℝ)) < 1 / (m + 1 : ℝ) := by
        gcongr; norm_num
      exact hy_cball.trans_lt hlt
    exact ge_of_tendsto (tendsto_measure_lowerInverse_finset_nhds lam (hcpt x hxK) (hmeas x hxK) s)
      (Eventually.of_forall h_m')
  exact hν_mem.1 (hFx_sub hν_in_Fx)

end BollobasVaropoulosSelection

end Papers.arxiv_1304_0375
