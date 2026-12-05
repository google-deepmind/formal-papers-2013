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

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Preliminaries on Correspondences: Semicontinuity, Measurability, and Selection

This module formalizes Section 2 (Definitions 1–3, Remark, Lemmas 1–2, and Theorem 1) of
Monica Patriche, *Existence of equilibrium for an abstract economy with private information and
a countable space of actions* (`arXiv:1304.0375`), together with intersection permanence lemmas
used in the equilibrium existence proofs.

## Main declarations

- `Papers.«arxiv-1304.0375».upperInverse`, `Papers.«arxiv-1304.0375».lowerInverse`: upper (strong)
  and lower (weak) inverses of a correspondence (Definition 1).
- `Papers.«arxiv-1304.0375».upperHemicontinuous_iff_forall_open_nhds`,
  `Papers.«arxiv-1304.0375».lowerHemicontinuous_iff_forall_open_nhds`: neighborhood
  characterizations of upper and lower semicontinuity (Definition 2).
- `Papers.«arxiv-1304.0375».lowerHemicontinuous_piecewise`,
  `Papers.«arxiv-1304.0375».upperHemicontinuous_piecewise`,
  `Papers.«arxiv-1304.0375».upperHemicontinuousOn_piecewise`: piecewise pasting of semicontinuous
  correspondences (Lemma 1).
- `Papers.«arxiv-1304.0375».IsClosedMeasurable`,
  `Papers.«arxiv-1304.0375».isClosedMeasurable_of_forall_mem_countable`,
  `Papers.«arxiv-1304.0375».isMeasurableSetValuedMap_of_forall_mem_countable`: closed-set
  measurability and countable-codomain criterion (Definition 3 & Remark).
- `Papers.«arxiv-1304.0375».IsClosedMeasurable.isEffrosMeasurable`,
  `Papers.«arxiv-1304.0375».IsEffrosMeasurable.isClosedMeasurable_of_isCompact`: equivalence
  between closed-set measurability and weak (Effros) measurability for compact-valued
  correspondences into metrizable spaces (Lemma 2).
- `Papers.«arxiv-1304.0375».kuratowski_ryll_nardzewski`: the Kuratowski–Ryll-Nardzewski
  measurable selection theorem (Theorem 1).
- `Papers.«arxiv-1304.0375».upperHemicontinuousOn_inter_of_isCompact`,
  `Papers.«arxiv-1304.0375».isClosedMeasurable_inter_of_isCompact_of_countable`: intersection
  permanence for compact-valued correspondences.
-/

@[expose] public section

namespace Papers.arxiv_1304_0375

open Filter Metric Set Topology
open scoped ENNReal

section CorrespondenceInverses

variable {X Y : Type*}

/-- The upper (or strong) inverse $F^u(A) = \{x \in X \mid F(x) \subseteq A\}$ of a subset
$A \subseteq Y$ under a correspondence $F : X \to \mathcal{P}(Y)$ (Definition 1(1)). -/
def upperInverse (F : X → Set Y) (A : Set Y) : Set X :=
  {x : X | F x ⊆ A}

/-- Definitional unfolding of `upperInverse`. -/
lemma upperInverse_def (F : X → Set Y) (A : Set Y) :
    upperInverse F A = {x : X | F x ⊆ A} :=
  rfl

/-- Membership characterization for `upperInverse`. -/
@[simp]
lemma mem_upperInverse_iff {F : X → Set Y} {A : Set Y} {x : X} :
    x ∈ upperInverse F A ↔ F x ⊆ A :=
  Iff.rfl

/-- The lower (or weak) inverse $F^l(A) = \{x \in X \mid F(x) \cap A \neq \emptyset\}$ of a
subset $A \subseteq Y$ under a correspondence $F : X \to \mathcal{P}(Y)$ (Definition 1(2)),
coinciding with `SetValuedMap.preimage`. -/
def lowerInverse (F : X → Set Y) (A : Set Y) : Set X :=
  SetValuedMap.preimage F A

/-- Definitional unfolding of `lowerInverse`. -/
lemma lowerInverse_def (F : X → Set Y) (A : Set Y) :
    lowerInverse F A = SetValuedMap.preimage F A :=
  rfl

/-- Membership characterization for `lowerInverse`. -/
@[simp]
lemma mem_lowerInverse_iff {F : X → Set Y} {A : Set Y} {x : X} :
    x ∈ lowerInverse F A ↔ (F x ∩ A).Nonempty :=
  Iff.rfl

/-- Complement duality between `upperInverse` and `lowerInverse`:
$(F^u(A))^c = F^l(A^c)$. -/
@[simp]
lemma compl_upperInverse (F : X → Set Y) (A : Set Y) :
    (upperInverse F A)ᶜ = lowerInverse F Aᶜ := by
  ext x
  simp [Set.not_subset, Set.Nonempty]

/-- Complement duality between `lowerInverse` and `upperInverse`:
$(F^l(A))^c = F^u(A^c)$. -/
@[simp]
lemma compl_lowerInverse (F : X → Set Y) (A : Set Y) :
    (lowerInverse F A)ᶜ = upperInverse F Aᶜ := by
  ext x
  simp [Set.not_nonempty_iff_eq_empty, Set.subset_compl_iff_disjoint_right,
    Set.disjoint_iff_inter_eq_empty]

end CorrespondenceInverses

section SemicontinuityAndLemma1

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Neighborhood characterization of upper semicontinuity (`UpperHemicontinuous`, Definition 2(1)):
$F : X \to \mathcal{P}(Y)$ is upper hemicontinuous iff for every $x \in X$ and open $V \subseteq Y$
with $F(x) \subseteq V$, there is an open neighborhood $U$ of $x$ such that $F(y) \subseteq V$
for all $y \in U$. -/
theorem upperHemicontinuous_iff_forall_open_nhds {F : X → Set Y} :
    UpperHemicontinuous F ↔
      ∀ (x : X) (V : Set Y), IsOpen V → F x ⊆ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, F y ⊆ V := by
  rw [upperHemicontinuous_iff_forall_isOpen]
  refine ⟨fun h x V hV hFV ↦ ?_, fun h x V hV hFV ↦ ?_⟩
  · obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp (h x V hV hFV)
    exact ⟨U, hU_open, hxU, fun y hyU ↦ hU_sub hyU⟩
  · obtain ⟨U, hU_open, hxU, hFU⟩ := h x V hV hFV
    exact Filter.mem_of_superset (hU_open.mem_nhds hxU) hFU

/-- Neighborhood characterization of lower semicontinuity (`LowerHemicontinuous`, Definition 2(2)):
$F : X \to \mathcal{P}(Y)$ is lower hemicontinuous iff for every $x \in X$ and open $V \subseteq Y$
with $F(x) \cap V \neq \emptyset$, there is an open neighborhood $U$ of $x$ such that
$F(y) \cap V \neq \emptyset$ for all $y \in U$. -/
theorem lowerHemicontinuous_iff_forall_open_nhds {F : X → Set Y} :
    LowerHemicontinuous F ↔
      ∀ (x : X) (V : Set Y), IsOpen V → (F x ∩ V).Nonempty →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, (F y ∩ V).Nonempty := by
  rw [lowerHemicontinuous_iff_isOpen_inter_nonempty]
  refine ⟨fun h x V hV hFV ↦ ⟨{y | (F y ∩ V).Nonempty}, h V hV, hFV, fun _ hy ↦ hy⟩,
    fun h V hV ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
  obtain ⟨U, hU_open, hxU, hFU⟩ := h x V hV hx
  exact Filter.mem_of_superset (hU_open.mem_nhds hxU) hFU

/-- **Lemma 1 (Lower semicontinuous case)**: If $A \subseteq X$ is closed and $F_1, F_2 : X \to
\mathcal{P}(Y)$ are lower hemicontinuous with $F_2(x) \subseteq F_1(x)$ for all $x \in A$, then
$F(x) = F_1(x)$ for $x \notin A$ and $F(x) = F_2(x)$ for $x \in A$ is lower hemicontinuous. -/
theorem lowerHemicontinuous_piecewise {A : Set X} [DecidablePred (· ∈ A)] (hA : IsClosed A)
    {F₁ F₂ : X → Set Y} (hF₁ : LowerHemicontinuous F₁) (hF₂ : LowerHemicontinuous F₂)
    (hsub : ∀ x ∈ A, F₂ x ⊆ F₁ x) :
    LowerHemicontinuous (fun x ↦ if x ∈ A then F₂ x else F₁ x) := by
  rw [lowerHemicontinuous_iff_forall_open_nhds] at hF₁ hF₂ ⊢
  intro x V hV hxV
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte] at hxV
    have hxV₁ : (F₁ x ∩ V).Nonempty := hxV.mono (Set.inter_subset_inter_left V (hsub x hxA))
    obtain ⟨U₁, hU₁_open, hxU₁, hU₁⟩ := hF₁ x V hV hxV₁
    obtain ⟨U₂, hU₂_open, hxU₂, hU₂⟩ := hF₂ x V hV hxV
    refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ⟨hxU₁, hxU₂⟩, fun y ⟨hyU₁, hyU₂⟩ ↦ ?_⟩
    by_cases hyA : y ∈ A
    · simp only [hyA, ↓reduceIte]
      exact hU₂ y hyU₂
    · simp only [hyA, ↓reduceIte]
      exact hU₁ y hyU₁
  · simp only [hxA, ↓reduceIte] at hxV
    obtain ⟨U₁, hU₁_open, hxU₁, hU₁⟩ := hF₁ x V hV hxV
    refine ⟨U₁ ∩ Aᶜ, hU₁_open.inter hA.isOpen_compl, ⟨hxU₁, hxA⟩, fun y ⟨hyU₁, hyA⟩ ↦ ?_⟩
    by_cases h : y ∈ A
    · exact absurd h hyA
    · simp only [h, ↓reduceIte]
      exact hU₁ y hyU₁

/-- **Lemma 1 (Upper semicontinuous case)**: If $A \subseteq X$ is open and $F_1, F_2 : X \to
\mathcal{P}(Y)$ are upper hemicontinuous with $F_2(x) \subseteq F_1(x)$ for all $x \in A$, then
$F(x) = F_1(x)$ for $x \notin A$ and $F(x) = F_2(x)$ for $x \in A$ is upper hemicontinuous. -/
theorem upperHemicontinuous_piecewise {A : Set X} [DecidablePred (· ∈ A)] (hA : IsOpen A)
    {F₁ F₂ : X → Set Y} (hF₁ : UpperHemicontinuous F₁) (hF₂ : UpperHemicontinuous F₂)
    (hsub : ∀ x ∈ A, F₂ x ⊆ F₁ x) :
    UpperHemicontinuous (fun x ↦ if x ∈ A then F₂ x else F₁ x) := by
  rw [upperHemicontinuous_iff_forall_open_nhds] at hF₁ hF₂ ⊢
  intro x V hV hxV
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte] at hxV
    obtain ⟨U₂, hU₂_open, hxU₂, hU₂⟩ := hF₂ x V hV hxV
    refine ⟨U₂ ∩ A, hU₂_open.inter hA, ⟨hxU₂, hxA⟩, fun y ⟨hyU₂, hyA⟩ ↦ ?_⟩
    simp only [hyA, ↓reduceIte]
    exact hU₂ y hyU₂
  · simp only [hxA, ↓reduceIte] at hxV
    obtain ⟨U₁, hU₁_open, hxU₁, hU₁⟩ := hF₁ x V hV hxV
    refine ⟨U₁, hU₁_open, hxU₁, fun y hyU₁ ↦ ?_⟩
    by_cases hyA : y ∈ A
    · simp only [hyA, ↓reduceIte]
      exact (hsub y hyA).trans (hU₁ y hyU₁)
    · simp only [hyA, ↓reduceIte]
      exact hU₁ y hyU₁

/-- Subspace version of Lemma 1 (upper semicontinuous case) on a subset $K \subseteq X$: if
$A \subseteq K$ is open in $K$, $F_1, F_2$ are upper hemicontinuous on $K$, and
$F_2(x) \subseteq F_1(x)$ for all $x \in A$, then the piecewise correspondence is upper
hemicontinuous on $K$. -/
theorem upperHemicontinuousOn_piecewise {K A : Set X} [DecidablePred (· ∈ A)]
    (hA_open : IsOpen {p : K | p.1 ∈ A}) {F₁ F₂ : X → Set Y}
    (hF₁ : UpperHemicontinuousOn F₁ K) (hF₂ : UpperHemicontinuousOn F₂ K)
    (hsub : ∀ x ∈ A, F₂ x ⊆ F₁ x) :
    UpperHemicontinuousOn (fun x ↦ if x ∈ A then F₂ x else F₁ x) K := by
  rw [upperHemicontinuousOn_iff_forall_isOpen] at hF₁ hF₂ ⊢
  intro x hxK V hV hxV
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hA_open
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte] at hxV
    have hxW : x ∈ W := by
      have : (⟨x, hxK⟩ : K) ∈ {p : K | p.1 ∈ A} := hxA
      rwa [← hW_eq, Set.mem_preimage] at this
    filter_upwards [hF₂ x hxK V hV hxV, nhdsWithin_le_nhds (hW_open.mem_nhds hxW),
      self_mem_nhdsWithin] with y hyF₂ hyW hyK
    have hyA : y ∈ A := by
      have : (⟨y, hyK⟩ : K) ∈ Subtype.val ⁻¹' W := hyW
      rwa [hW_eq] at this
    simp only [hyA, ↓reduceIte]
    exact hyF₂
  · simp only [hxA, ↓reduceIte] at hxV
    filter_upwards [hF₁ x hxK V hV hxV] with y hyF₁
    by_cases hyA : y ∈ A
    · simp only [hyA, ↓reduceIte]
      exact (hsub y hyA).trans hyF₁
    · simp only [hyA, ↓reduceIte]
      exact hyF₁

/-- In a Hausdorff space $Y$, the intersection $x \mapsto F_1(x) \cap F_2(x)$ of two compact-valued
correspondences that are upper hemicontinuous on $K$ is upper hemicontinuous on $K$ with compact
values. -/
theorem upperHemicontinuousOn_inter_of_isCompact [T2Space Y] {K : Set X} {F₁ F₂ : X → Set Y}
    (hF₁ : UpperHemicontinuousOn F₁ K) (hF₂ : UpperHemicontinuousOn F₂ K)
    (hcpt₁ : ∀ x ∈ K, IsCompact (F₁ x)) (hcpt₂ : ∀ x ∈ K, IsCompact (F₂ x)) :
    UpperHemicontinuousOn (fun x ↦ F₁ x ∩ F₂ x) K := by
  rw [upperHemicontinuousOn_iff_forall_isOpen] at hF₁ hF₂ ⊢
  intro x hxK V hV hxV
  have hdisj : Disjoint (F₁ x \ V) (F₂ x \ V) := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hy₁.2 (hxV ⟨hy₁.1, hy₂.1⟩)
  have hK₁ : IsCompact (F₁ x \ V) := (hcpt₁ x hxK).diff hV
  have hK₂ : IsCompact (F₂ x \ V) := (hcpt₂ x hxK).diff hV
  have hsep : SeparatedNhds (F₁ x \ V) (F₂ x \ V) :=
    SeparatedNhds.of_isCompact_isCompact hK₁ hK₂ hdisj
  obtain ⟨U₁', hU₁'_nhds, U₂', hU₂'_nhds, hU'_disj⟩ :=
    Filter.disjoint_iff.mp (separatedNhds_iff_disjoint.mp hsep)
  obtain ⟨W₁, hW₁_open, hsub₁, hW₁U₁⟩ := mem_nhdsSet_iff_exists.mp hU₁'_nhds
  obtain ⟨W₂, hW₂_open, hsub₂, hW₂U₂⟩ := mem_nhdsSet_iff_exists.mp hU₂'_nhds
  have hW_disj : Disjoint W₁ W₂ := hU'_disj.mono hW₁U₁ hW₂U₂
  have hF₁_sub : F₁ x ⊆ V ∪ W₁ := fun y hy ↦ by
    by_cases hyV : y ∈ V
    · exact Or.inl hyV
    · exact Or.inr (hsub₁ ⟨hy, hyV⟩)
  have hF₂_sub : F₂ x ⊆ V ∪ W₂ := fun y hy ↦ by
    by_cases hyV : y ∈ V
    · exact Or.inl hyV
    · exact Or.inr (hsub₂ ⟨hy, hyV⟩)
  filter_upwards [hF₁ x hxK (V ∪ W₁) (hV.union hW₁_open) hF₁_sub,
    hF₂ x hxK (V ∪ W₂) (hV.union hW₂_open) hF₂_sub] with y hy₁ hy₂ z ⟨hz₁, hz₂⟩
  rcases hy₁ hz₁ with hzV | hzW₁
  · exact hzV
  · rcases hy₂ hz₂ with hzV | hzW₂
    · exact hzV
    · exact absurd hzW₂ (Set.disjoint_left.mp hW_disj hzW₁)

end SemicontinuityAndLemma1

section MeasurabilityAndLemma2

variable {T Y : Type*} [MeasurableSpace T]

/-- Closed-set measurability of a correspondence $F : T \to \mathcal{P}(Y)$ (Definition 3(2)):
$F^l(K) = \{t \in T \mid F(t) \cap K \neq \emptyset\}$ is measurable in $T$ for every closed
subset $K \subseteq Y$. -/
def IsClosedMeasurable [TopologicalSpace Y] (F : T → Set Y) : Prop :=
  ∀ K : Set Y, IsClosed K → MeasurableSet (lowerInverse F K)

/-- Definitional unfolding of `IsClosedMeasurable`. -/
lemma isClosedMeasurable_def [TopologicalSpace Y] (F : T → Set Y) :
    IsClosedMeasurable F = ∀ K : Set Y, IsClosed K → MeasurableSet (lowerInverse F K) :=
  rfl

/-- Characterization of `IsClosedMeasurable`. -/
@[simp]
lemma isClosedMeasurable_iff [TopologicalSpace Y] {F : T → Set Y} :
    IsClosedMeasurable F ↔ ∀ K : Set Y, IsClosed K → MeasurableSet (lowerInverse F K) :=
  Iff.rfl

/-- Constant correspondences are closed-set measurable. -/
lemma isClosedMeasurable_const [TopologicalSpace Y] (S : Set Y) :
    IsClosedMeasurable (fun _ : T ↦ S) := by
  intro K _
  by_cases h : (S ∩ K).Nonempty
  · convert MeasurableSet.univ
    exact Set.eq_univ_of_forall fun _ ↦ h
  · convert MeasurableSet.empty
    ext t
    simp [lowerInverse, h]

/-- **Remark (Section 2)**: When $Y$ is countable, if $\{t \in T \mid y \in F(t)\}$ is measurable
for every $y \in Y$, then $F^l(A)$ is measurable for every subset $A \subseteq Y$ (hence $F$ is
strongly measurable and, for any topology on $Y$, closed-set measurable). -/
theorem isMeasurableSetValuedMap_of_forall_mem_countable [Countable Y] [MeasurableSpace Y]
    {F : T → Set Y} (hF : ∀ y : Y, MeasurableSet {t : T | y ∈ F t}) :
    MeasureTheory.IsMeasurableSetValuedMap F := by
  intro A _
  have h_eq : SetValuedMap.preimage F A = ⋃ y : {y : Y // y ∈ A}, {t : T | y.1 ∈ F t} := by
    ext t
    simp only [SetValuedMap.mem_preimage_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨y, hyF, hyA⟩ ↦ ⟨⟨y, hyA⟩, hyF⟩, fun ⟨⟨y, hyA⟩, hyF⟩ ↦ ⟨y, hyF, hyA⟩⟩
  rw [h_eq]
  exact MeasurableSet.iUnion fun y ↦ hF y.1

/-- Countable-codomain closed-set measurability criterion (Remark in Section 2). -/
theorem isClosedMeasurable_of_forall_mem_countable [Countable Y] [TopologicalSpace Y]
    {F : T → Set Y} (hF : ∀ y : Y, MeasurableSet {t : T | y ∈ F t}) :
    IsClosedMeasurable F := by
  let : MeasurableSpace Y := ⊤
  exact fun K _ ↦ isMeasurableSetValuedMap_of_forall_mem_countable hF K trivial

/-- **Lemma 2(1) [1]**: If a correspondence $F : T \to \mathcal{P}(Y)$ into a metrizable space $Y$
is closed-set measurable (`IsClosedMeasurable`), then it is weakly measurable
(`MeasureTheory.IsEffrosMeasurable`). -/
theorem IsClosedMeasurable.isEffrosMeasurable
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] {F : T → Set Y}
    (hF : IsClosedMeasurable F) :
    MeasureTheory.IsEffrosMeasurable F := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  intro U hU
  by_cases hUc : Uᶜ = ∅
  · have hU_univ : U = Set.univ := compl_empty_iff.mp hUc
    subst hU_univ
    have h_eq : SetValuedMap.preimage F Set.univ = lowerInverse F Set.univ := rfl
    rw [h_eq]
    exact hF Set.univ isClosed_univ
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hUc
    let K : ℕ → Set Y := fun n ↦ {y : Y | (1 / (n + 1 : ℝ)) ≤ Metric.infDist y Uᶜ}
    have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun n ↦
      isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    have hU_eq : U = ⋃ n : ℕ, K n := by
      ext y
      simp only [Set.mem_iUnion, K, Set.mem_ofPred_eq]
      constructor
      · intro hyU
        have hpos : 0 < Metric.infDist y Uᶜ := by
          rw [lt_iff_le_and_ne]
          refine ⟨Metric.infDist_nonneg, fun heq ↦ ?_⟩
          have hyUc : y ∈ Uᶜ := (hU.isClosed_compl.mem_iff_infDist_zero hUc_ne).mpr heq.symm
          exact hyUc hyU
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact ⟨n, le_of_lt hn⟩
      · rintro ⟨n, hn⟩
        by_contra hyU
        have h0 : Metric.infDist y Uᶜ = 0 := Metric.infDist_zero_of_mem hyU
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
    have h_pre : SetValuedMap.preimage F U = ⋃ n : ℕ, lowerInverse F (K n) := by
      rw [hU_eq, SetValuedMap.preimage_iUnion]
      rfl
    rw [h_pre]
    exact MeasurableSet.iUnion fun n ↦ hF (K n) (hK_closed n)

/-- **Lemma 2(2) [1]**: If a correspondence $F : T \to \mathcal{P}(Y)$ into a metrizable space
$Y$ has compact values and is weakly measurable (`MeasureTheory.IsEffrosMeasurable`), then it is
closed-set measurable (`IsClosedMeasurable`). -/
theorem IsEffrosMeasurable.isClosedMeasurable_of_isCompact
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] {F : T → Set Y}
    (hF : MeasureTheory.IsEffrosMeasurable F) (hcpt : ∀ t : T, IsCompact (F t)) :
    IsClosedMeasurable F := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  intro K hK
  by_cases hKe : K = ∅
  · subst hKe
    simp [lowerInverse]
  · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
    let U : ℕ → Set Y := fun n ↦ {y : Y | Metric.infDist y K < 1 / (n + 1 : ℝ)}
    have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
      isOpen_lt (Metric.continuous_infDist_pt K) continuous_const
    have h_eq : lowerInverse F K = ⋂ n : ℕ, SetValuedMap.preimage F (U n) := by
      ext t
      simp only [mem_lowerInverse_iff, Set.mem_iInter, SetValuedMap.mem_preimage_iff]
      constructor
      · rintro ⟨y, hyF, hyK⟩ n
        refine ⟨y, hyF, ?_⟩
        change Metric.infDist y K < 1 / (n + 1 : ℝ)
        rw [Metric.infDist_zero_of_mem hyK]
        positivity
      · intro hall
        choose y hyF hyU using hall
        obtain ⟨y₀, hy₀F, φ, hφ_mono, hφ_tendsto⟩ :=
          (hcpt t).isSeqCompact hyF
        have hlim : Tendsto (fun k ↦ Metric.infDist (y (φ k)) K) atTop (𝓝 (Metric.infDist y₀ K)) :=
          (Metric.continuous_infDist_pt K).continuousAt.tendsto.comp hφ_tendsto
        have hlim0 : Tendsto (fun k ↦ Metric.infDist (y (φ k)) K) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
            (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ le_of_lt (hyU (φ k)))
        have hinf0 : Metric.infDist y₀ K = 0 := tendsto_nhds_unique hlim hlim0
        exact ⟨y₀, hy₀F, (hK.mem_iff_infDist_zero hK_ne).mpr hinf0⟩
    rw [h_eq]
    exact MeasurableSet.iInter fun n ↦ hF (U n) (hU_open n)

/-- **Theorem 1 (Kuratowski–Ryll-Nardzewski Selection Theorem) [1]**: Every weakly measurable
(`MeasureTheory.IsEffrosMeasurable`) correspondence with nonempty closed values from a measurable
space $(T, \mathcal{T})$ into a Polish Borel space $Y$ admits an everywhere measurable selection. -/
theorem kuratowski_ryll_nardzewski [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : T → Set Y}
    (hne : ∀ t : T, (F t).Nonempty) (hclosed : ∀ t : T, IsClosed (F t))
    (hmeas : MeasureTheory.IsEffrosMeasurable F) :
    ∃ f : T → Y, MeasureTheory.IsEverywhereMeasurableSelection F f :=
  MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable hne hclosed hmeas

/-- In a countable metrizable space $Y$, the pointwise intersection $t \mapsto F_1(t) \cap F_2(t)$
of two compact-valued closed-set measurable correspondences is closed-set measurable. -/
theorem isClosedMeasurable_inter_of_isCompact_of_countable
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [Countable Y]
    {F₁ F₂ : T → Set Y} (hF₁ : IsClosedMeasurable F₁) (hF₂ : IsClosedMeasurable F₂)
    (hcpt₁ : ∀ t : T, IsCompact (F₁ t)) (hcpt₂ : ∀ t : T, IsCompact (F₂ t)) :
    IsClosedMeasurable (fun t ↦ F₁ t ∩ F₂ t) := by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have heff₁ := hF₁.isEffrosMeasurable
  have heff₂ := hF₂.isEffrosMeasurable
  intro K hK
  by_cases hKe : K = ∅
  · subst hKe
    simp [lowerInverse]
  · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
    let r : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
    let J : ℕ → Set Y := fun n ↦ {y : Y | Metric.infDist y K < r n}
    have h_eq : lowerInverse (fun t ↦ F₁ t ∩ F₂ t) K =
        ⋂ n : ℕ, ⋃ y : {y : Y // y ∈ J n},
          SetValuedMap.preimage F₁ (Metric.ball y.1 (r n)) ∩
            SetValuedMap.preimage F₂ (Metric.ball y.1 (r n)) := by
      ext t
      simp only [mem_lowerInverse_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff,
        SetValuedMap.mem_preimage_iff]
      constructor
      · rintro ⟨x, ⟨hx₁, hx₂⟩, hxK⟩ n
        have hr_pos : 0 < r n := by positivity
        have hxJ : x ∈ J n := by
          change Metric.infDist x K < r n
          rw [Metric.infDist_zero_of_mem hxK]
          exact hr_pos
        exact ⟨⟨x, hxJ⟩, ⟨x, hx₁, Metric.mem_ball_self hr_pos⟩,
          ⟨x, hx₂, Metric.mem_ball_self hr_pos⟩⟩
      · intro hall
        choose y ha hb using hall
        have haF : ∀ n, Classical.choose (ha n) ∈ F₁ t := fun n ↦ (Classical.choose_spec (ha n)).1
        have haB : ∀ n, Classical.choose (ha n) ∈ Metric.ball (y n).1 (r n) :=
          fun n ↦ (Classical.choose_spec (ha n)).2
        have hbF : ∀ n, Classical.choose (hb n) ∈ F₂ t := fun n ↦ (Classical.choose_spec (hb n)).1
        have hbB : ∀ n, Classical.choose (hb n) ∈ Metric.ball (y n).1 (r n) :=
          fun n ↦ (Classical.choose_spec (hb n)).2
        obtain ⟨a₀, ha₀F, φ, hφ_mono, hφ_tendsto⟩ :=
          (hcpt₁ t).isSeqCompact haF
        have hdist_ab : ∀ n, dist (Classical.choose (ha n)) (Classical.choose (hb n)) < 2 * r n :=
          fun n ↦ by
            have h1 := Metric.mem_ball.mp (haB n)
            have h2 := Metric.mem_ball'.mp (hbB n)
            linarith [dist_triangle (Classical.choose (ha n)) (y n).1 (Classical.choose (hb n))]
        have hdist_tendsto :
            Tendsto (fun k ↦ dist (Classical.choose (ha (φ k))) (Classical.choose (hb (φ k))))
              atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
              hφ_mono.tendsto_atTop).const_mul (2 : ℝ))
            (fun _ ↦ dist_nonneg) (fun k ↦ le_of_lt (hdist_ab (φ k)))
        have hb_tendsto : Tendsto (fun k ↦ Classical.choose (hb (φ k))) atTop (𝓝 a₀) :=
          tendsto_iff_dist_tendsto_zero.mpr <| by
            have htri : ∀ k, dist (Classical.choose (hb (φ k))) a₀ ≤
                dist (Classical.choose (ha (φ k))) (Classical.choose (hb (φ k))) +
                  dist (Classical.choose (ha (φ k))) a₀ := fun k ↦ by
              rw [dist_comm (Classical.choose (ha (φ k))) (Classical.choose (hb (φ k)))]
              exact dist_triangle (Classical.choose (hb (φ k))) (Classical.choose (ha (φ k))) a₀
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using hdist_tendsto.add (tendsto_iff_dist_tendsto_zero.mp hφ_tendsto))
              (fun _ ↦ dist_nonneg) htri
        have ha₀F₂ : a₀ ∈ F₂ t :=
          (hcpt₂ t).isClosed.mem_of_tendsto hb_tendsto (Eventually.of_forall fun k ↦ hbF (φ k))
        have hinf_le : ∀ n, Metric.infDist (Classical.choose (ha n)) K < 2 * r n := fun n ↦ by
          have h1 := Metric.mem_ball.mp (haB n)
          have h2 : Metric.infDist (y n).1 K < r n := (y n).2
          have h3 : Metric.infDist (Classical.choose (ha n)) K - Metric.infDist (y n).1 K ≤
              dist (Classical.choose (ha n)) (y n).1 := by
            have hlip := Metric.lipschitz_infDist_pt (s := K).dist_le_mul
              (Classical.choose (ha n)) (y n).1
            rw [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
            exact (le_abs_self _).trans hlip
          linarith
        have hinf_lim :
            Tendsto (fun k ↦ Metric.infDist (Classical.choose (ha (φ k))) K) atTop
              (𝓝 (Metric.infDist a₀ K)) :=
          (Metric.continuous_infDist_pt K).continuousAt.tendsto.comp hφ_tendsto
        have hinf_lim0 :
            Tendsto (fun k ↦ Metric.infDist (Classical.choose (ha (φ k))) K) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
              hφ_mono.tendsto_atTop).const_mul (2 : ℝ))
            (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ le_of_lt (hinf_le (φ k)))
        have hinf0 : Metric.infDist a₀ K = 0 := tendsto_nhds_unique hinf_lim hinf_lim0
        exact ⟨a₀, ⟨ha₀F, ha₀F₂⟩, (hK.mem_iff_infDist_zero hK_ne).mpr hinf0⟩
    rw [h_eq]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun y ↦ ?_
    exact (heff₁ (Metric.ball y.1 (r n)) Metric.isOpen_ball).inter
      (heff₂ (Metric.ball y.1 (r n)) Metric.isOpen_ball)

end MeasurabilityAndLemma2

end Papers.arxiv_1304_0375
