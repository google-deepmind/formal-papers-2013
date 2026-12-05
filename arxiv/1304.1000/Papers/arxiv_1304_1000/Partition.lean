module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wil van der Aalst, "Passages in Graphs",
   arXiv:1304.1000 (v1), https://arxiv.org/abs/1304.1000. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1304_1000.Basic
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Order.Partition.Basic

import Mathlib.Data.Fintype.Powerset

/-!
# Passage Partitionings, Minimal Passages, and Passage Enumeration

This module formalizes Section 3 ("Passage Partitioning") of Wil van der Aalst,
*Passages in Graphs* (`arXiv:1304.1000v1`).

## Main declarations

- `Papers.arxiv_1304_1000.IsPassagePartition`: definition of a passage partitioning
  `Part ⊆ pas(D) \ {∅}` covering `D.arcSet` with pairwise edge-disjoint passages.
- `Papers.arxiv_1304_1000.passagePartitionRel`,
  `Papers.arxiv_1304_1000.passagePartitionRel_equivalence`,
  `Papers.arxiv_1304_1000.passagePartitionSetoid`: the equivalence relation `~_Part` on edges
  induced by a passage partitioning `Part`.
- `Papers.arxiv_1304_1000.IsMinimalPassage`, `Papers.arxiv_1304_1000.minimalPassageSet`:
  nonempty minimal passages `pas_min(D)`.
- `Papers.arxiv_1304_1000.minimalPassageOfEdge`,
  `Papers.arxiv_1304_1000.existsUnique_minimalPassage_mem`,
  `Papers.arxiv_1304_1000.passageIter_eq_minimalPassageOfEdge`: construction of the
  unique minimal passage containing a given edge `(x, y) ∈ D.arcSet`, both by intersection of
  all passages containing `(x, y)` (arbitrary vertex type `V`) and by finite fixpoint iteration
  (when `V` is finite).
- `Papers.arxiv_1304_1000.isPassagePartition_minimalPassageSet`: `pas_min(D)` is a passage
  partitioning of `D`.
- `Papers.arxiv_1304_1000.exists_minimalPassagePartition_of_isPassage`: any passage `P` can be
  decomposed into pairwise disjoint minimal passages.
- `Papers.arxiv_1304_1000.card_passages_eq_two_pow`,
  `Papers.arxiv_1304_1000.card_passagePartitions_eq_bell`,
  `Papers.arxiv_1304_1000.card_passagePartition_le_card_minimal`: enumeration of all
  passages (`2^k`) and passage partitionings (`B_k`), and the cardinality bound `n ≤ k ≤ |E|`.

## Source correspondence

- `passages-short-paper.tex` (`arXiv:1304.1000v1`, §3):
  - Definition (Passage Partitioning) (L383–L387): `IsPassagePartition`.
  - Lemma `\label{lem:minarg}` (Equivalence Relation, L393–L407):
    `passagePartitionRel_equivalence`, `passagePartitionSetoid`.
  - Definition (Minimal Passages) (L416–L420): `IsMinimalPassage`, `minimalPassageSet`.
  - Lemma `\label{lem:minarg}` (Constructing Minimal Passages, L427–L447):
    `minimalPassageOfEdge`, `existsUnique_minimalPassage_mem`,
    `passageIter_eq_minimalPassageOfEdge`.
  - Theorem (Minimal Passage Partitioning) (L456–L463):
    `isPassagePartition_minimalPassageSet`.
  - Theorem (Composing Minimal Passages) (L484–L492):
    `exists_minimalPassagePartition_of_isPassage`.
  - Lemma (Number of Passages) (L498–L512): `card_passages_eq_two_pow`,
    `card_passagePartitions_eq_bell`, `card_passagePartition_le_card_minimal`,
    `card_minimalPassageSet_le_card_arcSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1304_1000

section PassagePartitioning

variable {V : Type*}

/-- A collection `Part` of edge sets is a *passage partitioning* of `D` if every `P ∈ Part` is a
nonempty passage of `D`, `⋃₀ Part = D.arcSet`, and distinct elements of `Part` are edge-disjoint. -/
def IsPassagePartition (D : Digraph V) (Part : Set (Set (V × V))) : Prop :=
  Part ⊆ passageSet D \ {∅} ∧ ⋃₀ Part = D.arcSet ∧ Part.Pairwise PassageDisjoint

/-- Definitional unfolding of `IsPassagePartition`. -/
lemma isPassagePartition_def (D : Digraph V) (Part : Set (Set (V × V))) :
    IsPassagePartition D Part ↔
      Part ⊆ passageSet D \ {∅} ∧ ⋃₀ Part = D.arcSet ∧ Part.Pairwise PassageDisjoint :=
  Iff.rfl

/-- Every element of a passage partitioning is a passage of `D`. -/
theorem IsPassagePartition.isPassage_of_mem {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) {P : Set (V × V)} (hP : P ∈ Part) : IsPassage D P :=
  (hPart.1 hP).1

/-- Every element of a passage partitioning is nonempty. -/
theorem IsPassagePartition.nonempty_of_mem {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) {P : Set (V × V)} (hP : P ∈ Part) : P.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr (hPart.1 hP).2

/-- Every element of a passage partitioning is contained in `D.arcSet`. -/
theorem IsPassagePartition.subset_arcSet {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) {P : Set (V × V)} (hP : P ∈ Part) : P ⊆ D.arcSet :=
  (hPart.isPassage_of_mem hP).subset_arcSet

/-- A passage partitioning covers `D.arcSet`. -/
theorem IsPassagePartition.sUnion_eq {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) : ⋃₀ Part = D.arcSet :=
  hPart.2.1

/-- Distinct elements of a passage partitioning are disjoint. -/
theorem IsPassagePartition.disjoint_of_ne {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) {P₁ P₂ : Set (V × V)} (h₁ : P₁ ∈ Part) (h₂ : P₂ ∈ Part)
    (hne : P₁ ≠ P₂) : PassageDisjoint P₁ P₂ :=
  hPart.2.2 h₁ h₂ hne

/-- Two elements of a passage partitioning sharing an edge must be equal. -/
theorem IsPassagePartition.eq_of_mem_of_mem {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) {P₁ P₂ : Set (V × V)} (h₁ : P₁ ∈ Part) (h₂ : P₂ ∈ Part)
    {e : V × V} (he₁ : e ∈ P₁) (he₂ : e ∈ P₂) : P₁ = P₂ := by
  by_contra hne
  have hdisj := hPart.disjoint_of_ne h₁ h₂ hne
  exact Set.eq_empty_iff_forall_notMem.mp hdisj e ⟨he₁, he₂⟩

/-- A passage partitioning induces a Mathlib `_root_.Partition D.arcSet` in the lattice of edge
sets. -/
def IsPassagePartition.toOrderPartition {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) : _root_.Partition D.arcSet where
  parts := Part
  sSupIndep' := sSupIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦
    passageDisjoint_iff.mp (hPart.disjoint_of_ne h₁ h₂ hne)
  bot_notMem' := fun h ↦ (hPart.1 h).2 rfl
  sSup_eq' := hPart.sUnion_eq

/-- On the empty digraph, `∅` is the unique passage partitioning. -/
theorem isPassagePartition_empty_iff {D : Digraph V} (hD : D.arcSet = ∅)
    {Part : Set (Set (V × V))} : IsPassagePartition D Part ↔ Part = ∅ := by
  refine ⟨fun hPart ↦ ?_, ?_⟩
  · by_contra hne
    obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨e, he⟩ := hPart.nonempty_of_mem hP
    have heD : e ∈ D.arcSet := hPart.subset_arcSet hP he
    rw [hD] at heD
    exact heD
  · rintro rfl
    exact ⟨Set.empty_subset _, by simp [hD], Set.pairwise_empty _⟩

/-- For a nonempty digraph, `{D.arcSet}` is the trivial singleton passage partitioning. -/
theorem isPassagePartition_singleton_arcSet {D : Digraph V} (hne : D.arcSet.Nonempty) :
    IsPassagePartition D {D.arcSet} := by
  refine ⟨?_, by simp, Set.pairwise_singleton _ _⟩
  intro P hP
  rw [Set.mem_singleton_iff] at hP
  subst hP
  exact ⟨isPassage_arcSet D, Set.nonempty_iff_ne_empty.mp hne⟩

/-- The relation `~_Part` on edges `e₁, e₂ ∈ D.arcSet`: there exists `P ∈ Part` containing both
`e₁` and `e₂`. -/
def passagePartitionRel {D : Digraph V} (Part : Set (Set (V × V)))
    (e₁ e₂ : D.arcSet) : Prop :=
  ∃ P ∈ Part, e₁.1 ∈ P ∧ e₂.1 ∈ P

/-- Definitional unfolding of `passagePartitionRel`. -/
lemma passagePartitionRel_def {D : Digraph V} (Part : Set (Set (V × V))) (e₁ e₂ : D.arcSet) :
    passagePartitionRel Part e₁ e₂ ↔ ∃ P ∈ Part, e₁.1 ∈ P ∧ e₂.1 ∈ P :=
  Iff.rfl

/-- `~_Part` is an equivalence relation on `D.arcSet` for any passage partitioning `Part`. -/
theorem passagePartitionRel_equivalence {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) : Equivalence (passagePartitionRel (D := D) Part) where
  refl e := by
    have he : e.1 ∈ ⋃₀ Part := by
      rw [hPart.sUnion_eq]
      exact e.2
    obtain ⟨P, hP, heP⟩ := Set.mem_sUnion.mp he
    exact ⟨P, hP, heP, heP⟩
  symm := fun ⟨P, hP, he₁, he₂⟩ ↦ ⟨P, hP, he₂, he₁⟩
  trans := by
    rintro e₁ e₂ e₃ ⟨P₁, hP₁, he₁, he₂⟩ ⟨P₂, hP₂, he₂', he₃⟩
    have heq : P₁ = P₂ := hPart.eq_of_mem_of_mem hP₁ hP₂ he₂ he₂'
    subst heq
    exact ⟨P₁, hP₁, he₁, he₃⟩

/-- The `Setoid` on `D.arcSet` induced by a passage partitioning `Part`. -/
def passagePartitionSetoid {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) : Setoid D.arcSet :=
  ⟨passagePartitionRel Part, passagePartitionRel_equivalence hPart⟩

end PassagePartitioning

section MinimalPassages

variable {V : Type*}

/-- A passage `P` of `D` is *minimal* if it is a nonempty passage and contains no nonempty proper
subpassage `P' ⊂ P`. -/
def IsMinimalPassage (D : Digraph V) (P : Set (V × V)) : Prop :=
  IsPassage D P ∧ P.Nonempty ∧ ∀ ⦃P' : Set (V × V)⦄, IsPassage D P' → P'.Nonempty → P' ⊂ P → False

/-- Definitional unfolding of `IsMinimalPassage`. -/
lemma isMinimalPassage_def (D : Digraph V) (P : Set (V × V)) :
    IsMinimalPassage D P ↔
      IsPassage D P ∧ P.Nonempty ∧
        ∀ ⦃P' : Set (V × V)⦄, IsPassage D P' → P'.Nonempty → P' ⊂ P → False :=
  Iff.rfl

/-- Equivalent characterization using `P' ⊆ P → P' = P` (no proper nonempty subpassage). -/
theorem isMinimalPassage_iff_forall_eq {D : Digraph V} {P : Set (V × V)} :
    IsMinimalPassage D P ↔
      IsPassage D P ∧ P.Nonempty ∧
        ∀ ⦃P' : Set (V × V)⦄, IsPassage D P' → P'.Nonempty → P' ⊆ P → P' = P := by
  rw [isMinimalPassage_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h P' hP' hne hsub ↦ ?_, ?_⟩
  · by_contra hne_eq
    exact h hP' hne ⟨hsub, fun hsub' ↦ hne_eq (Set.Subset.antisymm hsub hsub')⟩
  · intro h P' hP' hne hssub
    exact hssub.ne (h hP' hne hssub.subset)

/-- The set `pas_min(D)` of all nonempty minimal passages of `D`. -/
def minimalPassageSet (D : Digraph V) : Set (Set (V × V)) :=
  {P | IsMinimalPassage D P}

/-- Definitional unfolding of `minimalPassageSet`. -/
lemma minimalPassageSet_def (D : Digraph V) :
    minimalPassageSet D = {P | IsMinimalPassage D P} := rfl

@[simp, grind =]
theorem mem_minimalPassageSet_iff {D : Digraph V} {P : Set (V × V)} :
    P ∈ minimalPassageSet D ↔ IsMinimalPassage D P :=
  Iff.rfl

/-- Minimal passages are nonempty passages of `D`. -/
theorem minimalPassageSet_subset (D : Digraph V) :
    minimalPassageSet D ⊆ passageSet D \ {∅} :=
  fun _ hP ↦ ⟨hP.1, Set.nonempty_iff_ne_empty.mp hP.2.1⟩

/-- Two distinct minimal passages cannot share an edge (`P₁ # P₂`). -/
theorem IsMinimalPassage.disjoint_of_ne {D : Digraph V} {P₁ P₂ : Set (V × V)}
    (h₁ : IsMinimalPassage D P₁) (h₂ : IsMinimalPassage D P₂) (hne : P₁ ≠ P₂) :
    PassageDisjoint P₁ P₂ := by
  by_contra hnot
  have hinter : (P₁ ∩ P₂).Nonempty := Set.nonempty_iff_ne_empty.mpr hnot
  have h12 : IsPassage D (P₁ ∩ P₂) := h₁.1.inter h₂.1
  have hsub1 : P₁ ∩ P₂ = P₁ :=
    (isMinimalPassage_iff_forall_eq.mp h₁).2.2 h12 hinter Set.inter_subset_left
  have hsub2 : P₁ ∩ P₂ = P₂ :=
    (isMinimalPassage_iff_forall_eq.mp h₂).2.2 h12 hinter Set.inter_subset_right
  exact hne (hsub1.symm.trans hsub2)

/-- The unique minimal passage `P_e` containing an edge `e = (x, y) ∈ D.arcSet`, defined as the
intersection of all passages of `D` that contain `e`. -/
def minimalPassageOfEdge (D : Digraph V) (e : V × V) : Set (V × V) :=
  ⋂₀ {P | IsPassage D P ∧ e ∈ P}

/-- Definitional unfolding of `minimalPassageOfEdge`. -/
lemma minimalPassageOfEdge_def (D : Digraph V) (e : V × V) :
    minimalPassageOfEdge D e = ⋂₀ {P | IsPassage D P ∧ e ∈ P} := rfl

/-- Every edge `e` belongs to `minimalPassageOfEdge D e`. -/
theorem mem_minimalPassageOfEdge_self (D : Digraph V) (e : V × V) :
    e ∈ minimalPassageOfEdge D e :=
  Set.mem_sInter.mpr fun _ hP ↦ hP.2

/-- For every edge `e ∈ D.arcSet`, `minimalPassageOfEdge D e` is a passage of `D`. -/
theorem isPassage_minimalPassageOfEdge {D : Digraph V} {e : V × V} (he : e ∈ D.arcSet) :
    IsPassage D (minimalPassageOfEdge D e) := by
  refine isPassage_sInter ?_ (fun _ hP ↦ hP.1)
  exact ⟨D.arcSet, isPassage_arcSet D, he⟩

/-- Any passage `P` containing `e` contains `minimalPassageOfEdge D e`. -/
theorem minimalPassageOfEdge_subset_of_mem {D : Digraph V} {e : V × V} {P : Set (V × V)}
    (hP : IsPassage D P) (heP : e ∈ P) : minimalPassageOfEdge D e ⊆ P :=
  Set.sInter_subset_of_mem ⟨hP, heP⟩

/-- For every edge `e ∈ D.arcSet`, `minimalPassageOfEdge D e` is a minimal passage of `D`. -/
theorem isMinimalPassage_minimalPassageOfEdge {D : Digraph V} {e : V × V} (he : e ∈ D.arcSet) :
    IsMinimalPassage D (minimalPassageOfEdge D e) := by
  rw [isMinimalPassage_iff_forall_eq]
  refine ⟨isPassage_minimalPassageOfEdge he, ⟨e, mem_minimalPassageOfEdge_self D e⟩, ?_⟩
  intro P' hP' hneP' hsub
  refine Set.Subset.antisymm hsub ?_
  by_cases heP' : e ∈ P'
  · exact minimalPassageOfEdge_subset_of_mem hP' heP'
  · have hdiff : IsPassage D (minimalPassageOfEdge D e \ P') :=
      (isPassage_minimalPassageOfEdge he).sdiff hP'
    have hed : e ∈ minimalPassageOfEdge D e \ P' := ⟨mem_minimalPassageOfEdge_self D e, heP'⟩
    have hle := minimalPassageOfEdge_subset_of_mem hdiff hed
    obtain ⟨z, hzP'⟩ := hneP'
    exfalso
    exact (hle (hsub hzP')).2 hzP'

/-- Constructing Minimal Passages: for every edge `(x, y) ∈ D.arcSet`, there exists a unique
minimal passage `P ∈ pas_min(D)` containing `(x, y)`. -/
theorem existsUnique_minimalPassage_mem {D : Digraph V} {e : V × V} (he : e ∈ D.arcSet) :
    ∃! P : Set (V × V), IsMinimalPassage D P ∧ e ∈ P := by
  refine ⟨minimalPassageOfEdge D e,
    ⟨isMinimalPassage_minimalPassageOfEdge he, mem_minimalPassageOfEdge_self D e⟩, ?_⟩
  rintro P ⟨hP, heP⟩
  by_contra hne
  have hdisj := hP.disjoint_of_ne (isMinimalPassage_minimalPassageOfEdge he) hne
  exact Set.eq_empty_iff_forall_notMem.mp hdisj e ⟨heP, mem_minimalPassageOfEdge_self D e⟩

/-- One step of the iterative expansion operator `Φ(P) = ((π₁(P) × univ) ∪ (univ × π₂(P))) ∩ E`. -/
def passageStep (D : Digraph V) (P : Set (V × V)) : Set (V × V) :=
  ((passageInit P ×ˢ Set.univ) ∪ (Set.univ ×ˢ passageTerm P)) ∩ D.arcSet

/-- Definitional unfolding of `passageStep`. -/
lemma passageStep_def (D : Digraph V) (P : Set (V × V)) :
    passageStep D P = ((passageInit P ×ˢ Set.univ) ∪ (Set.univ ×ˢ passageTerm P)) ∩ D.arcSet :=
  rfl

/-- The expansion step `passageStep D` is monotone under set inclusion. -/
theorem passageStep_mono (D : Digraph V) : Monotone (passageStep D) := by
  intro P Q hPQ ⟨x, y⟩ ⟨hxy, hadj⟩
  refine ⟨?_, hadj⟩
  rcases hxy with ⟨⟨y₀, hy₀⟩, _⟩ | ⟨_, ⟨x₀, hx₀⟩⟩
  · exact Or.inl ⟨⟨y₀, hPQ hy₀⟩, trivial⟩
  · exact Or.inr ⟨trivial, ⟨x₀, hPQ hx₀⟩⟩

/-- Every subset `P ⊆ D.arcSet` is contained in its one-step expansion `passageStep D P`. -/
theorem subset_passageStep {D : Digraph V} {P : Set (V × V)} (hP : P ⊆ D.arcSet) :
    P ⊆ passageStep D P := by
  intro ⟨x, y⟩ hxy
  exact ⟨Or.inl ⟨⟨y, hxy⟩, trivial⟩, hP hxy⟩

theorem isPassage_iff_passageStep_eq {D : Digraph V} {P : Set (V × V)} :
    IsPassage D P ↔ passageStep D P = P :=
  isPassage_iff_fixpoint.trans eq_comm

/-- The `n`-fold iterate of `passageStep D` starting from a singleton `{e}`. -/
def passageIter (D : Digraph V) (e : V × V) : ℕ → Set (V × V)
  | 0 => {e}
  | n + 1 => passageStep D (passageIter D e n)

@[simp]
theorem passageIter_zero (D : Digraph V) (e : V × V) : passageIter D e 0 = {e} := rfl

@[simp]
theorem passageIter_succ (D : Digraph V) (e : V × V) (n : ℕ) :
    passageIter D e (n + 1) = passageStep D (passageIter D e n) := rfl

/-- Every iterate `passageIter D e n` remains inside `D.arcSet` when `e ∈ D.arcSet`. -/
theorem passageIter_subset_arcSet {D : Digraph V} {e : V × V} (he : e ∈ D.arcSet) (n : ℕ) :
    passageIter D e n ⊆ D.arcSet := by
  cases n with
  | zero => exact Set.singleton_subset_iff.mpr he
  | succ n => exact Set.inter_subset_right

/-- The sequence of iterates `passageIter D e` is monotone in the step index `n`. -/
theorem passageIter_mono {D : Digraph V} {e : V × V} (he : e ∈ D.arcSet) :
    Monotone (passageIter D e) := by
  intro m n hmn
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
    exact ih.trans (subset_passageStep (passageIter_subset_arcSet he k))

/-- Every iterate `passageIter D e n` is contained in `minimalPassageOfEdge D e`. -/
theorem passageIter_subset_minimalPassageOfEdge {D : Digraph V} {e : V × V}
    (he : e ∈ D.arcSet) (n : ℕ) :
    passageIter D e n ⊆ minimalPassageOfEdge D e := by
  induction n with
  | zero => exact Set.singleton_subset_iff.mpr (mem_minimalPassageOfEdge_self D e)
  | succ n ih =>
    calc passageIter D e (n + 1)
        = passageStep D (passageIter D e n) := rfl
      _ ⊆ passageStep D (minimalPassageOfEdge D e) := passageStep_mono D ih
      _ = minimalPassageOfEdge D e :=
        isPassage_iff_passageStep_eq.mp (isPassage_minimalPassageOfEdge he)

/-- In a finite graph (`[Finite V]`), the iterative expansion starting from `{e}` stabilizes in at
most `D.arcSet.ncard` steps. -/
theorem passageIter_stabilizes_of_finite [Finite V] {D : Digraph V} {e : V × V}
    (he : e ∈ D.arcSet) :
    ∃ n ≤ D.arcSet.ncard, passageIter D e (n + 1) = passageIter D e n := by
  classical
  have hfin : D.arcSet.Finite := Set.toFinite _
  by_contra hno
  push Not at hno
  have hstrict : ∀ k ≤ D.arcSet.ncard, passageIter D e k ⊂ passageIter D e (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (passageIter_mono he (Nat.le_succ k)) (fun heq ↦ hno k hk heq.symm)
  have hcard : ∀ k ≤ D.arcSet.ncard + 1, k ≤ (passageIter D e k).ncard := by
    intro k hk
    induction k with
    | zero =>
      simp only [passageIter_zero, Set.ncard_singleton]
      exact Nat.zero_le 1
    | succ k ih =>
      have hk1 : k ≤ D.arcSet.ncard := Nat.le_of_succ_le_succ hk
      have hss := hstrict k hk1
      have hlt : (passageIter D e k).ncard < (passageIter D e (k + 1)).ncard :=
        Set.ncard_lt_ncard hss (hfin.subset (passageIter_subset_arcSet he (k + 1)))
      have ih' := ih (Nat.le_succ_of_le hk1)
      omega
  have hfinal := hcard (D.arcSet.ncard + 1) (le_refl _)
  have hle : (passageIter D e (D.arcSet.ncard + 1)).ncard ≤ D.arcSet.ncard :=
    Set.ncard_le_ncard (passageIter_subset_arcSet he _) hfin
  omega

/-- The stabilized iterate of `passageIter` equals `minimalPassageOfEdge D e`. -/
theorem passageIter_eq_minimalPassageOfEdge {D : Digraph V} {e : V × V} (he : e ∈ D.arcSet)
    {n : ℕ} (hfix : passageIter D e (n + 1) = passageIter D e n) :
    passageIter D e n = minimalPassageOfEdge D e := by
  have hpas : IsPassage D (passageIter D e n) :=
    isPassage_iff_passageStep_eq.mpr hfix
  have he_mem : e ∈ passageIter D e n :=
    passageIter_mono he (Nat.zero_le n) (Set.mem_singleton e)
  exact Set.Subset.antisymm (passageIter_subset_minimalPassageOfEdge he n)
    (minimalPassageOfEdge_subset_of_mem hpas he_mem)

/-- Even on an arbitrary (possibly infinite) graph, the union `⋃ n, passageIter D e n` equals
`minimalPassageOfEdge D e`. -/
theorem iUnion_passageIter_eq_minimalPassageOfEdge {D : Digraph V} {e : V × V}
    (he : e ∈ D.arcSet) :
    (⋃ n : ℕ, passageIter D e n) = minimalPassageOfEdge D e := by
  refine Set.Subset.antisymm (Set.iUnion_subset (passageIter_subset_minimalPassageOfEdge he)) ?_
  refine minimalPassageOfEdge_subset_of_mem ?_ (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton e⟩)
  refine ⟨Set.iUnion_subset (passageIter_subset_arcSet he), fun x y hxy ↦ ?_⟩
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxy
  refine ⟨fun y' hadj ↦ Set.mem_iUnion.mpr ⟨n + 1, ?_⟩,
    fun x' hadj ↦ Set.mem_iUnion.mpr ⟨n + 1, ?_⟩⟩
  · exact ⟨Or.inl ⟨⟨y, hn⟩, trivial⟩, hadj⟩
  · exact ⟨Or.inr ⟨trivial, ⟨x, hn⟩⟩, hadj⟩

/-- Every minimal passage is of the form `minimalPassageOfEdge D e` for any of its edges. -/
theorem IsMinimalPassage.eq_minimalPassageOfEdge {D : Digraph V} {P : Set (V × V)}
    (hP : IsMinimalPassage D P) {e : V × V} (heP : e ∈ P) :
    P = minimalPassageOfEdge D e :=
  (existsUnique_minimalPassage_mem (hP.1.subset_arcSet heP)).unique
    ⟨hP, heP⟩ ⟨isMinimalPassage_minimalPassageOfEdge (hP.1.subset_arcSet heP),
      mem_minimalPassageOfEdge_self D e⟩

/-- Minimal Passage Partitioning: `pas_min(D)` is a passage partitioning of `D`. -/
theorem isPassagePartition_minimalPassageSet (D : Digraph V) :
    IsPassagePartition D (minimalPassageSet D) := by
  refine ⟨minimalPassageSet_subset D, ?_, fun P₁ h₁ P₂ h₂ hne ↦ h₁.disjoint_of_ne h₂ hne⟩
  ext e
  refine ⟨fun ⟨P, hP, heP⟩ ↦ hP.1.subset_arcSet heP, fun he ↦ ?_⟩
  exact ⟨minimalPassageOfEdge D e, isMinimalPassage_minimalPassageOfEdge he,
    mem_minimalPassageOfEdge_self D e⟩

/-- Composing Minimal Passages: every passage `P` of `D` is the disjoint union of the minimal
passages contained in `P`. -/
theorem exists_minimalPassagePartition_of_isPassage {D : Digraph V} {P : Set (V × V)}
    (hP : IsPassage D P) :
    ∃ Part ⊆ minimalPassageSet D, ⋃₀ Part = P ∧ Part.Pairwise PassageDisjoint := by
  refine ⟨{Q ∈ minimalPassageSet D | Q ⊆ P}, Set.sep_subset _ _, ?_, ?_⟩
  · ext e
    refine ⟨fun ⟨Q, ⟨_, hQP⟩, heQ⟩ ↦ hQP heQ, fun heP ↦ ?_⟩
    have heD : e ∈ D.arcSet := hP.subset_arcSet heP
    exact ⟨minimalPassageOfEdge D e,
      ⟨isMinimalPassage_minimalPassageOfEdge heD, minimalPassageOfEdge_subset_of_mem hP heP⟩,
      mem_minimalPassageOfEdge_self D e⟩
  · exact (isPassagePartition_minimalPassageSet D).2.2.mono (Set.sep_subset _ _)

/-- A passage `P` equals the union of the minimal passages `minimalPassageOfEdge D e` for
`e ∈ P`. -/
theorem IsPassage.eq_sUnion_minimalPassages {D : Digraph V} {P : Set (V × V)}
    (hP : IsPassage D P) :
    P = ⋃₀ (minimalPassageOfEdge D '' P) := by
  ext e
  refine ⟨fun heP ↦ ⟨minimalPassageOfEdge D e, ⟨e, heP, rfl⟩,
      mem_minimalPassageOfEdge_self D e⟩, ?_⟩
  rintro ⟨_, ⟨e', he'P, rfl⟩, heQ⟩
  exact minimalPassageOfEdge_subset_of_mem hP he'P heQ

/-- Every subcollection `𝒮 ⊆ pas_min(D)` sums to a passage `⋃₀ 𝒮`. -/
theorem isPassage_sUnion_of_subset_minimal {D : Digraph V} {𝒮 : Set (Set (V × V))}
    (h𝒮 : 𝒮 ⊆ minimalPassageSet D) : IsPassage D (⋃₀ 𝒮) :=
  isPassage_sUnion fun _ hP ↦ (h𝒮 hP).1

/-- Any passage is uniquely recoverable from its set of constituent minimal passages: if
`𝒮₁, 𝒮₂ ⊆ pas_min(D)` satisfy `⋃₀ 𝒮₁ = ⋃₀ 𝒮₂`, then `𝒮₁ = 𝒮₂`. -/
theorem sUnion_minimalPassages_injective (D : Digraph V) :
    Set.InjOn (⋃₀ ·) (Set.powerset (minimalPassageSet D)) := by
  intro 𝒮₁ h𝒮₁ 𝒮₂ h𝒮₂ heq
  ext P
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨e, heP⟩ := (h𝒮₁ hP).2.1
    have he2 : e ∈ ⋃₀ 𝒮₂ := by
      have he1 : e ∈ ⋃₀ 𝒮₁ := ⟨P, hP, heP⟩
      simpa only [heq] using he1
    obtain ⟨Q, hQ, heQ⟩ := he2
    have hPQ : P = Q := by
      by_contra hne
      have hdisj := (h𝒮₁ hP).disjoint_of_ne (h𝒮₂ hQ) hne
      exact Set.eq_empty_iff_forall_notMem.mp hdisj e ⟨heP, heQ⟩
    exact hPQ ▸ hQ
  · obtain ⟨e, heP⟩ := (h𝒮₂ hP).2.1
    have he1 : e ∈ ⋃₀ 𝒮₁ := by
      have he2 : e ∈ ⋃₀ 𝒮₂ := ⟨P, hP, heP⟩
      simpa only [← heq] using he2
    obtain ⟨Q, hQ, heQ⟩ := he1
    have hPQ : P = Q := by
      by_contra hne
      have hdisj := (h𝒮₂ hP).disjoint_of_ne (h𝒮₁ hQ) hne
      exact Set.eq_empty_iff_forall_notMem.mp hdisj e ⟨heP, heQ⟩
    exact hPQ ▸ hQ

/-- Equivalence between subsets of minimal passages `Set (minimalPassageSet D)` and all passages
`passageSet D` of `D`, holding for arbitrary vertex types `V`. -/
noncomputable def equivSetMinimalPassagesPassage (D : Digraph V) :
    Set (minimalPassageSet D) ≃ passageSet D where
  toFun 𝒮 := ⟨⋃₀ (Subtype.val '' 𝒮),
    isPassage_sUnion_of_subset_minimal fun _ ⟨Q, _, hQ⟩ ↦ hQ ▸ Q.2⟩
  invFun P := {Q : minimalPassageSet D | Q.1 ⊆ P.1}
  left_inv 𝒮 := Set.ext fun ⟨Q, hQ⟩ ↦
    ⟨fun hsub ↦ by
      obtain ⟨e, heQ⟩ := hQ.2.1
      obtain ⟨R, ⟨⟨R', hR'⟩, hR'mem, rfl⟩, heR⟩ := hsub heQ
      by_cases heq : Q = R'
      · subst heq; exact hR'mem
      · exfalso
        have hdisj := hQ.disjoint_of_ne hR' heq
        exact Set.eq_empty_iff_forall_notMem.mp hdisj e ⟨heQ, heR⟩,
      fun hmem x hx ↦ Set.mem_sUnion.mpr ⟨Q, ⟨⟨Q, hQ⟩, hmem, rfl⟩, hx⟩⟩
  right_inv P := Subtype.ext <| Set.ext fun e ↦
    ⟨fun ⟨Q, ⟨⟨R, _⟩, hRsub, hRQ⟩, heQ⟩ ↦ hRsub (hRQ ▸ heQ), fun heP ↦
      have heD : e ∈ D.arcSet := P.2.subset_arcSet heP
      ⟨minimalPassageOfEdge D e,
        ⟨⟨minimalPassageOfEdge D e, isMinimalPassage_minimalPassageOfEdge heD⟩,
          minimalPassageOfEdge_subset_of_mem P.2 heP, rfl⟩,
        mem_minimalPassageOfEdge_self D e⟩⟩

@[simp]
lemma equivSetMinimalPassagesPassage_apply (D : Digraph V) (𝒮 : Set (minimalPassageSet D)) :
    (equivSetMinimalPassagesPassage D 𝒮).1 = ⋃₀ (Subtype.val '' 𝒮) :=
  rfl

@[simp]
lemma equivSetMinimalPassagesPassage_symm_apply (D : Digraph V) (P : passageSet D) :
    (equivSetMinimalPassagesPassage D).symm P = {Q : minimalPassageSet D | Q.1 ⊆ P.1} :=
  rfl

/-- Every passage partitioning `Part` of `D` corresponds bijectively to a set partition of
`minimalPassageSet D`: each part `P ∈ Part` decomposes into `{Q ∈ pas_min(D) | Q ⊆ P}`. -/
def partitionEquivMinimalPartition (D : Digraph V) :
    {Part : Set (Set (V × V)) // IsPassagePartition D Part} ≃
      {ℬ : Set (Set (minimalPassageSet D)) // Setoid.IsPartition ℬ} where
  toFun Part :=
    ⟨{B : Set (minimalPassageSet D) |
      ∃ P ∈ Part.1, B = {Q : minimalPassageSet D | Q.1 ⊆ P}}, by
      refine Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty ?_ ?_ ?_
      · rintro B₁ ⟨P₁, hP₁, rfl⟩ B₂ ⟨P₂, hP₂, rfl⟩ hne
        change Disjoint {Q : minimalPassageSet D | Q.1 ⊆ P₁}
          {Q : minimalPassageSet D | Q.1 ⊆ P₂}
        rw [Set.disjoint_left]
        rintro ⟨Q, hQ⟩ hQ₁ hQ₂
        obtain ⟨e, heQ⟩ := hQ.2.1
        have hPeq := Part.2.eq_of_mem_of_mem hP₁ hP₂ (hQ₁ heQ) (hQ₂ heQ)
        subst hPeq
        exact hne rfl
      · rintro ⟨Q, hQ⟩
        obtain ⟨e, heQ⟩ := hQ.2.1
        have heD : e ∈ ⋃₀ Part.1 := Part.2.sUnion_eq ▸ hQ.1.subset_arcSet heQ
        obtain ⟨P, hP, heP⟩ := Set.mem_sUnion.mp heD
        refine ⟨{R : minimalPassageSet D | R.1 ⊆ P}, ⟨P, hP, rfl⟩, ?_⟩
        rw [Set.mem_ofPred_eq]
        have hQeq := hQ.eq_minimalPassageOfEdge heQ
        intro x hx
        have hx' : x ∈ minimalPassageOfEdge D e := by rwa [← hQeq]
        exact minimalPassageOfEdge_subset_of_mem (Part.2.isPassage_of_mem hP) heP hx'
      · rintro ⟨P, hP, hB⟩
        obtain ⟨e, heP⟩ := Part.2.nonempty_of_mem hP
        have heD : e ∈ D.arcSet := Part.2.subset_arcSet hP heP
        have hQmem : (⟨minimalPassageOfEdge D e,
            isMinimalPassage_minimalPassageOfEdge heD⟩ : minimalPassageSet D) ∈
            ({R : minimalPassageSet D | R.1 ⊆ P} : Set (minimalPassageSet D)) :=
          minimalPassageOfEdge_subset_of_mem (Part.2.isPassage_of_mem hP) heP
        rw [← hB] at hQmem
        exact hQmem⟩
  invFun ℬ :=
    ⟨{P : Set (V × V) | ∃ B ∈ ℬ.1, P = ⋃ Q ∈ B, Q.1}, by
      refine ⟨?_, ?_, ?_⟩
      · rintro P ⟨B, hB, rfl⟩
        refine ⟨isPassage_sUnion fun Q hQ ↦ ?_, ?_⟩
        · obtain ⟨R, rfl⟩ := Set.mem_range.mp hQ
          by_cases hRB : R ∈ B
          · have hRfull : (⋃ (_ : R ∈ B), R.1) = R.1 := by ext x; simp [hRB]
            rw [hRfull]
            exact R.2.1
          · have hRempty : (⋃ (_ : R ∈ B), R.1) = ∅ := by ext x; simp [hRB]
            rw [hRempty]
            exact isPassage_empty D
        · obtain ⟨Q, hQB⟩ := Setoid.nonempty_of_mem_partition ℬ.2 hB
          obtain ⟨e, heQ⟩ := Q.2.2.1
          exact Set.nonempty_iff_ne_empty.mp ⟨e, Set.mem_biUnion hQB heQ⟩
      · ext e
        simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Digraph.mem_arcSet_iff]
        refine ⟨?_, fun he ↦ ?_⟩
        · rintro ⟨P, ⟨B, _, rfl⟩, heP⟩
          obtain ⟨Q, _, heQ⟩ := Set.mem_iUnion₂.mp heP
          exact Q.2.1.subset_arcSet heQ
        · have heD : e ∈ D.arcSet := he
          let Q : minimalPassageSet D :=
            ⟨minimalPassageOfEdge D e, isMinimalPassage_minimalPassageOfEdge heD⟩
          obtain ⟨B, hB, _⟩ := ℬ.2.2 Q
          refine ⟨⋃ R ∈ B, R.1, ⟨B, hB.1, rfl⟩,
            Set.mem_biUnion hB.2 (mem_minimalPassageOfEdge_self D e)⟩
      · rintro P₁ ⟨B₁, hB₁, rfl⟩ P₂ ⟨B₂, hB₂, rfl⟩ hne
        rw [passageDisjoint_def, Set.eq_empty_iff_forall_notMem]
        rintro e ⟨he₁, he₂⟩
        obtain ⟨Q₁, hQ₁, heQ₁⟩ := Set.mem_iUnion₂.mp he₁
        obtain ⟨Q₂, hQ₂, heQ₂⟩ := Set.mem_iUnion₂.mp he₂
        have hQeq : Q₁ = Q₂ := by
          ext : 1
          by_contra hQne
          have hdisj := Q₁.2.disjoint_of_ne Q₂.2 (fun h ↦ hQne h)
          exact Set.eq_empty_iff_forall_notMem.mp hdisj e ⟨heQ₁, heQ₂⟩
        subst hQeq
        have hBeq := ℬ.2.pairwiseDisjoint.elim hB₁ hB₂
          (Set.not_disjoint_iff.mpr ⟨Q₁, hQ₁, hQ₂⟩)
        subst hBeq
        exact hne rfl⟩
  left_inv Part := by
    ext P
    simp only [Set.mem_ofPred_eq]
    refine ⟨?_, fun hP ↦ ?_⟩
    · rintro ⟨B, ⟨P', hP', rfl⟩, rfl⟩
      have hU : (⋃ Q ∈ {Q : minimalPassageSet D | Q.1 ⊆ P'}, Q.1) = P' := by
        ext e
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        refine ⟨fun ⟨Q, hQ, heQ⟩ ↦ hQ heQ, fun heP' ↦ ?_⟩
        have heD : e ∈ D.arcSet := Part.2.subset_arcSet hP' heP'
        exact ⟨⟨minimalPassageOfEdge D e, isMinimalPassage_minimalPassageOfEdge heD⟩,
          minimalPassageOfEdge_subset_of_mem (Part.2.isPassage_of_mem hP') heP',
          mem_minimalPassageOfEdge_self D e⟩
      rwa [hU]
    · refine ⟨{Q : minimalPassageSet D | Q.1 ⊆ P}, ⟨P, hP, rfl⟩, ?_⟩
      ext e
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      refine ⟨fun heP ↦ ?_, fun ⟨Q, hQ, heQ⟩ ↦ hQ heQ⟩
      have heD : e ∈ D.arcSet := Part.2.subset_arcSet hP heP
      exact ⟨⟨minimalPassageOfEdge D e, isMinimalPassage_minimalPassageOfEdge heD⟩,
        minimalPassageOfEdge_subset_of_mem (Part.2.isPassage_of_mem hP) heP,
        mem_minimalPassageOfEdge_self D e⟩
  right_inv ℬ := by
    ext B
    simp only [Set.mem_ofPred_eq]
    refine ⟨?_, fun hB ↦ ?_⟩
    · rintro ⟨P, ⟨B', hB', rfl⟩, rfl⟩
      have hBeq : {Q : minimalPassageSet D | Q.1 ⊆ ⋃ R ∈ B', R.1} = B' := by
        ext Q
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun hsub ↦ ?_, fun hQB' x hx ↦ Set.mem_biUnion hQB' hx⟩
        obtain ⟨e, heQ⟩ := Q.2.2.1
        obtain ⟨R, hRB', heR⟩ := Set.mem_iUnion₂.mp (hsub heQ)
        have hQR : Q = R := by
          ext : 1
          by_contra hne
          have hdisj := Q.2.disjoint_of_ne R.2 (fun h ↦ hne h)
          exact Set.eq_empty_iff_forall_notMem.mp hdisj e ⟨heQ, heR⟩
        exact hQR ▸ hRB'
      rwa [hBeq]
    · refine ⟨⋃ Q ∈ B, Q.1, ⟨B, hB, rfl⟩, ?_⟩
      ext Q
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hQB x hx ↦ Set.mem_biUnion hQB hx, fun hsub ↦ ?_⟩
      obtain ⟨e, heQ⟩ := Q.2.2.1
      obtain ⟨R, hRB, heR⟩ := Set.mem_iUnion₂.mp (hsub heQ)
      have hQR : Q = R := by
        ext : 1
        by_contra hne
        have hdisj := Q.2.disjoint_of_ne R.2 (fun h ↦ hne h)
        exact Set.eq_empty_iff_forall_notMem.mp hdisj e ⟨heQ, heR⟩
      exact hQR ▸ hRB

@[simp]
lemma partitionEquivMinimalPartition_apply (D : Digraph V)
    (Part : {Part : Set (Set (V × V)) // IsPassagePartition D Part}) :
    (partitionEquivMinimalPartition D Part).1 =
      {B : Set (minimalPassageSet D) |
        ∃ P ∈ Part.1, B = {Q : minimalPassageSet D | Q.1 ⊆ P}} :=
  rfl

@[simp]
lemma partitionEquivMinimalPartition_symm_apply (D : Digraph V)
    (ℬ : {ℬ : Set (Set (minimalPassageSet D)) // Setoid.IsPartition ℬ}) :
    ((partitionEquivMinimalPartition D).symm ℬ).1 =
      {P : Set (V × V) | ∃ B ∈ ℬ.1, P = ⋃ Q ∈ B, Q.1} :=
  rfl

end MinimalPassages

section Enumeration

variable {V : Type*} [Finite V]

/-- Equivalence between set partitions of a finite type `α` (`Setoid.IsPartition`) and
`Finpartition (Finset.univ : Finset α)`. -/
private noncomputable def setPartitionEquivFinpartition (α : Type*) [Fintype α] [DecidableEq α] :
    {ℬ : Set (Set α) // Setoid.IsPartition ℬ} ≃ Finpartition (Finset.univ : Finset α) where
  toFun ℬ := by
    classical
    exact Finpartition.ofSetoid (Setoid.mkClasses ℬ.1 ℬ.2.2)
  invFun P := ⟨Setoid.classes (Setoid.ker P.part), Setoid.isPartition_classes _⟩
  left_inv ℬ := by
    classical
    let s : Setoid α := Setoid.mkClasses ℬ.1 ℬ.2.2
    let P : Finpartition (Finset.univ : Finset α) := Finpartition.ofSetoid s
    have hker : Setoid.ker P.part = s := by
      ext a b
      change P.part a = P.part b ↔ s.r a b
      rw [← Finpartition.mem_part_iff_part_eq_part P (Finset.mem_univ a) (Finset.mem_univ b)]
      rw [Finpartition.mem_part_ofSetoid_iff_rel]
      exact ⟨fun h ↦ s.symm' h, fun h ↦ s.symm' h⟩
    ext t
    change t ∈ (Setoid.ker P.part).classes ↔ t ∈ ℬ.1
    rw [hker]
    exact Iff.of_eq (congrArg (t ∈ ·) (Setoid.classes_mkClasses ℬ.1 ℬ.2))
  right_inv P := by
    classical
    let s : Setoid α := Setoid.ker P.part
    let t : Setoid α := Setoid.mkClasses s.classes (Setoid.isPartition_classes s).2
    have hts : t = s := Setoid.mkClasses_classes s
    ext B
    simp only [Finpartition.ofSetoid, Finpartition.ofSetSetoid_parts, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hB
      have hfilt : Finset.univ.filter (fun b ↦ t.r a b) = P.part a := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hr : t.r a b ↔ s.r a b := by rw [hts]
        rw [hr]
        change P.part a = P.part b ↔ b ∈ P.part a
        rw [eq_comm]
        exact (Finpartition.mem_part_iff_part_eq_part P (Finset.mem_univ b)
          (Finset.mem_univ a)).symm
      rw [hfilt]
      exact P.part_mem.mpr (Finset.mem_univ a)
    · obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hB
      refine ⟨a, ?_⟩
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr : t.r a b ↔ s.r a b := by rw [hts]
      rw [hr]
      change P.part a = P.part b ↔ b ∈ B
      rw [P.part_eq_of_mem hB ha, eq_comm]
      exact P.part_eq_iff_mem hB

/-- Lemma (Number of Passages, part 1): if `D` has `k = Nat.card (minimalPassageSet D)` minimal
nonempty passages, then `D` has `2 ^ k` passages. -/
theorem card_passages_eq_two_pow (D : Digraph V) :
    Nat.card (passageSet D) = 2 ^ Nat.card (minimalPassageSet D) := by
  classical
  have : Fintype (minimalPassageSet D) := Fintype.ofFinite _
  have : Fintype (passageSet D) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (equivSetMinimalPassagesPassage D).symm, Fintype.card_set]

/-- Lemma (Number of Passages, part 2): if `D` has `k = Nat.card (minimalPassageSet D)` minimal
nonempty passages, then `D` has `Nat.bell k` passage partitionings. -/
theorem card_passagePartitions_eq_bell (D : Digraph V) :
    Nat.card {Part : Set (Set (V × V)) // IsPassagePartition D Part} =
      Nat.bell (Nat.card (minimalPassageSet D)) := by
  classical
  have : Fintype (minimalPassageSet D) := Fintype.ofFinite _
  let e := (partitionEquivMinimalPartition D).trans
    (setPartitionEquivFinpartition (minimalPassageSet D))
  have : Fintype {Part : Set (Set (V × V)) // IsPassagePartition D Part} := Fintype.ofEquiv _ e.symm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_congr e]
  rw [Finpartition.card_finpartition, Finset.card_univ]

/-- Lemma (Number of Passages, part 3a): any passage partitioning `Part` of `D` has cardinality at
most `k = Nat.card (minimalPassageSet D)`. -/
theorem card_passagePartition_le_card_minimal {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) :
    Part.ncard ≤ Nat.card (minimalPassageSet D) := by
  classical
  have hfin : ∀ P ∈ Part, ∃ Q ∈ minimalPassageSet D, Q ⊆ P := by
    intro P hP
    obtain ⟨e, heP⟩ := hPart.nonempty_of_mem hP
    have heD : e ∈ D.arcSet := hPart.subset_arcSet hP heP
    exact ⟨minimalPassageOfEdge D e, isMinimalPassage_minimalPassageOfEdge heD,
      minimalPassageOfEdge_subset_of_mem (hPart.isPassage_of_mem hP) heP⟩
  let f : Part → minimalPassageSet D := fun P ↦
    ⟨(hfin P.1 P.2).choose, (hfin P.1 P.2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro P₁ P₂ hfeq
    have hsub₁ : (hfin P₁.1 P₁.2).choose ⊆ P₁.1 := (hfin P₁.1 P₁.2).choose_spec.2
    have hsub₂ : (hfin P₂.1 P₂.2).choose ⊆ P₂.1 := (hfin P₂.1 P₂.2).choose_spec.2
    have hmin : IsMinimalPassage D (hfin P₁.1 P₁.2).choose := (hfin P₁.1 P₁.2).choose_spec.1
    obtain ⟨e, he⟩ := hmin.2.1
    have hcho : (hfin P₁.1 P₁.2).choose = (hfin P₂.1 P₂.2).choose := congrArg Subtype.val hfeq
    have he₁ : e ∈ P₁.1 := hsub₁ he
    have he₂ : e ∈ P₂.1 := hsub₂ (hcho ▸ he)
    exact Subtype.ext (hPart.eq_of_mem_of_mem P₁.2 P₂.2 he₁ he₂)
  rw [← Nat.card_coe_set_eq Part]
  exact Nat.card_le_card_of_injective f hf

/-- Lemma (Number of Passages, part 3b): the number of minimal nonempty passages is at most
`|D.arcSet|`. -/
theorem card_minimalPassageSet_le_card_arcSet (D : Digraph V) :
    Nat.card (minimalPassageSet D) ≤ D.arcSet.ncard := by
  classical
  have hf : ∀ P : minimalPassageSet D, ∃ e : V × V, e ∈ P.1 := fun P ↦ P.2.2.1
  let g : minimalPassageSet D → D.arcSet := fun P ↦
    ⟨(hf P).choose, P.2.1.subset_arcSet (hf P).choose_spec⟩
  have hg : Function.Injective g := by
    intro P₁ P₂ hgeq
    have he₁ : (hf P₁).choose ∈ P₁.1 := (hf P₁).choose_spec
    have he₂ : (hf P₂).choose ∈ P₂.1 := (hf P₂).choose_spec
    have heq : (hf P₁).choose = (hf P₂).choose := congrArg Subtype.val hgeq
    ext : 1
    by_contra hne
    have hdisj := P₁.2.disjoint_of_ne P₂.2 hne
    exact Set.eq_empty_iff_forall_notMem.mp hdisj (hf P₁).choose ⟨he₁, heq ▸ he₂⟩
  rw [← Nat.card_coe_set_eq D.arcSet]
  exact Nat.card_le_card_of_injective g hg

/-- Boundary cases for Lemma (Number of Passages): when `D.arcSet = ∅`, `k = 0`, there is `1`
passage (`∅`), `1` passage partitioning (`∅`), and `n = 0`; when `D.arcSet` is nonempty, every
passage partitioning has size `1 ≤ n ≤ k ≤ |E|`. -/
theorem card_passagePartition_bounds (D : Digraph V) {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) :
    (D.arcSet = ∅ → Nat.card (minimalPassageSet D) = 0 ∧ Part.ncard = 0) ∧
      (D.arcSet.Nonempty →
        1 ≤ Part.ncard ∧ Part.ncard ≤ Nat.card (minimalPassageSet D) ∧
          Nat.card (minimalPassageSet D) ≤ D.arcSet.ncard) := by
  refine ⟨fun hbot ↦ ?_, fun hne ↦ ?_⟩
  · have hP0 : Part = ∅ := (isPassagePartition_empty_iff hbot).mp hPart
    have hk0 : minimalPassageSet D = ∅ := by
      ext P
      simp only [mem_minimalPassageSet_iff, Set.mem_empty_iff_false, iff_false]
      intro hP
      obtain ⟨e, he⟩ := hP.2.1
      have heD := hP.1.subset_arcSet he
      rw [hbot] at heD
      exact heD
    rw [hk0, hP0]
    simp
  · refine ⟨?_, card_passagePartition_le_card_minimal hPart,
        card_minimalPassageSet_le_card_arcSet D⟩
    rw [Nat.succ_le_iff, Set.ncard_pos Part.toFinite]
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    have hsU := hPart.sUnion_eq
    rw [Set.sUnion_empty] at hsU
    exact hne.ne_empty hsU.symm

end Enumeration

end Papers.arxiv_1304_1000
