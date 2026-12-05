module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wil van der Aalst, "Passages in Graphs",
   arXiv:1304.1000 (v1), https://arxiv.org/abs/1304.1000. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity

import Mathlib.Data.Set.BooleanAlgebra

/-!
# Passages in Directed Graphs: Core Definitions and Elementary Properties

This module formalizes Section 2 ("Defining Passages") of Wil van der Aalst, *Passages in Graphs*
(`arXiv:1304.1000v1`), using Mathlib's `Digraph V` and PaperLib's `Digraph.arcSet` as the
canonical directed-graph carrier.

## Main declarations

- `Papers.arxiv_1304_1000.IsPassage`, `Papers.arxiv_1304_1000.passageSet`: passage predicate
  on arc sets `P ⊆ D.arcSet` and the set `pas(D)` of all passages of `D`.
- `Papers.arxiv_1304_1000.passageInit`, `Papers.arxiv_1304_1000.passageTerm`: initial vertex
  projection `π₁(P)` and terminal vertex projection `π₂(P)`.
- `Papers.arxiv_1304_1000.PassageDisjoint`, `Papers.arxiv_1304_1000.PassageConnected`:
  disjointness `P₁ # P₂` and causal connection `P₁ ▷ P₂`.
- `Papers.arxiv_1304_1000.isPassage_empty`, `Papers.arxiv_1304_1000.isPassage_arcSet`:
  trivial passages `∅` and `D.arcSet`.
- `Papers.arxiv_1304_1000.IsPassage.union`, `Papers.arxiv_1304_1000.IsPassage.inter`,
  `Papers.arxiv_1304_1000.IsPassage.sdiff`: closure of passages under `∪`, `∩`, and `\`, plus
  arbitrary `sUnion` and `sInter`.
- `Papers.arxiv_1304_1000.IsPassage.passageInit_eq_iff_eq`,
  `Papers.arxiv_1304_1000.IsPassage.passageTerm_eq_iff_eq`,
  `Papers.arxiv_1304_1000.IsPassage.passageDisjoint_iff_init`,
  `Papers.arxiv_1304_1000.IsPassage.passageDisjoint_iff_term`: characterization of passages
  and passage disjointness via `π₁` and `π₂`.
- `Papers.arxiv_1304_1000.isPassage_iff_fixpoint`: fixpoint characterization
  `P = ((π₁(P) ×ˢ univ) ∪ (univ ×ˢ π₂(P))) ∩ D.arcSet`.

## Source correspondence

- `passages-short-paper.tex` (`arXiv:1304.1000v1`, §2):
  - Definition (Graph) (L259–L261): `Digraph V` and `D.arcSet` (`{(x, y) | D.Adj x y}`).
  - Definition (Passage) (L274–L278): `IsPassage`, `passageSet`.
  - Lemma 1 (Trivial Passages) (L289–L292): `isPassage_empty`, `isPassage_arcSet`.
  - Definition (Passage Operators) (L298–L306): `passageInit`, `passageTerm`,
    `PassageDisjoint`, `PassageConnected`.
  - Lemma 2 (Passages Are Closed under `∪`, `∩` and `\`) (L317–L333): `IsPassage.union`,
    `IsPassage.inter`, `IsPassage.sdiff` (extended to arbitrary `sUnion`/`sInter`).
  - Lemma 3 (Passage Properties) (L338–L356): `IsPassage.passageInit_eq_iff_eq`,
    `IsPassage.passageTerm_eq_iff_eq`, `IsPassage.passageDisjoint_iff_init`,
    `IsPassage.passageDisjoint_iff_term`.
  - Lemma 4 (Another Passage Characterization) (L361–L374): `isPassage_iff_fixpoint`.
-/

@[expose] public section

namespace Papers.arxiv_1304_1000

section Passages

variable {V : Type*}

/-- A subset `P ⊆ D.arcSet` of directed edges of `D` is a *passage* if any edge sharing an
initial vertex or terminal vertex with an edge in `P` also belongs to `P`. -/
def IsPassage (D : Digraph V) (P : Set (V × V)) : Prop :=
  P ⊆ D.arcSet ∧
    ∀ ⦃x y : V⦄, (x, y) ∈ P →
      (∀ ⦃y' : V⦄, D.Adj x y' → (x, y') ∈ P) ∧
      (∀ ⦃x' : V⦄, D.Adj x' y → (x', y) ∈ P)

/-- Definitional unfolding of `IsPassage`. -/
lemma isPassage_def (D : Digraph V) (P : Set (V × V)) :
    IsPassage D P ↔ P ⊆ D.arcSet ∧
      ∀ ⦃x y : V⦄, (x, y) ∈ P →
        (∀ ⦃y' : V⦄, D.Adj x y' → (x, y') ∈ P) ∧
        (∀ ⦃x' : V⦄, D.Adj x' y → (x', y) ∈ P) :=
  Iff.rfl

/-- Characterization of `IsPassage` matching the paper's subset formulation for pairs in
`D.arcSet`. -/
theorem isPassage_iff {D : Digraph V} {P : Set (V × V)} :
    IsPassage D P ↔ P ⊆ D.arcSet ∧
      ∀ ⦃x y x' y' : V⦄, (x, y) ∈ P → (x, y') ∈ D.arcSet → (x', y) ∈ D.arcSet →
        (x, y') ∈ P ∧ (x', y) ∈ P := by
  rw [isPassage_def]
  refine and_congr_right fun hsub ↦ ⟨fun h x y x' y' hxy hxy' hx'y ↦ ?_, fun h x y hxy ↦ ?_⟩
  · exact ⟨(h hxy).1 hxy', (h hxy).2 hx'y⟩
  · refine ⟨fun y' hy' ↦ (h hxy hy' (hsub hxy)).1, fun x' hx' ↦ (h hxy (hsub hxy) hx').2⟩

/-- Any edge in a passage belongs to the ambient digraph's arc set. -/
theorem IsPassage.subset_arcSet {D : Digraph V} {P : Set (V × V)} (hP : IsPassage D P) :
    P ⊆ D.arcSet :=
  hP.1

/-- An edge of `D` sharing an initial vertex with an edge of a passage `P` lies in `P`. -/
theorem IsPassage.mem_of_fst_mem {D : Digraph V} {P : Set (V × V)} (hP : IsPassage D P)
    {x y y' : V} (hxy : (x, y) ∈ P) (hadj : D.Adj x y') : (x, y') ∈ P :=
  (hP.2 hxy).1 hadj

/-- An edge of `D` sharing a terminal vertex with an edge of a passage `P` lies in `P`. -/
theorem IsPassage.mem_of_snd_mem {D : Digraph V} {P : Set (V × V)} (hP : IsPassage D P)
    {x y x' : V} (hxy : (x, y) ∈ P) (hadj : D.Adj x' y) : (x', y) ∈ P :=
  (hP.2 hxy).2 hadj

/-- The set `pas(D)` of all passages of a digraph `D`. -/
def passageSet (D : Digraph V) : Set (Set (V × V)) :=
  {P | IsPassage D P}

/-- Definitional unfolding of `passageSet`. -/
lemma passageSet_def (D : Digraph V) : passageSet D = {P | IsPassage D P} := rfl

/-- Membership characterization for `passageSet`. -/
@[simp, grind =]
theorem mem_passageSet_iff {D : Digraph V} {P : Set (V × V)} :
    P ∈ passageSet D ↔ IsPassage D P :=
  Iff.rfl

/-- The empty edge set `∅` is a passage of any digraph `D`. -/
@[simp]
theorem isPassage_empty (D : Digraph V) : IsPassage D ∅ :=
  ⟨Set.empty_subset _, fun _ _ h ↦ False.elim h⟩

/-- The full edge set `D.arcSet` is a passage of `D`. -/
@[simp]
theorem isPassage_arcSet (D : Digraph V) : IsPassage D D.arcSet :=
  ⟨Set.Subset.rfl, fun _ _ _ ↦ ⟨fun _ h ↦ h, fun _ h ↦ h⟩⟩

/-- Both trivial passages `∅` and `D.arcSet` belong to `passageSet D`. -/
theorem trivial_passages_subset_passageSet (D : Digraph V) :
    ({∅, D.arcSet} : Set (Set (V × V))) ⊆ passageSet D := by
  intro P hP
  rcases hP with rfl | rfl
  · exact isPassage_empty D
  · exact isPassage_arcSet D

/-- The initial vertices `π₁(P) = {x | ∃ y, (x, y) ∈ P}` of an edge set `P`. -/
def passageInit (P : Set (V × V)) : Set V :=
  {x | ∃ y : V, (x, y) ∈ P}

/-- Definitional unfolding of `passageInit`. -/
lemma passageInit_def (P : Set (V × V)) : passageInit P = {x | ∃ y : V, (x, y) ∈ P} := rfl

/-- Membership characterization for `passageInit`. -/
@[simp, grind =]
theorem mem_passageInit_iff {P : Set (V × V)} {x : V} :
    x ∈ passageInit P ↔ ∃ y : V, (x, y) ∈ P :=
  Iff.rfl

/-- The terminal vertices `π₂(P) = {y | ∃ x, (x, y) ∈ P}` of an edge set `P`. -/
def passageTerm (P : Set (V × V)) : Set V :=
  {y | ∃ x : V, (x, y) ∈ P}

/-- Definitional unfolding of `passageTerm`. -/
lemma passageTerm_def (P : Set (V × V)) : passageTerm P = {y | ∃ x : V, (x, y) ∈ P} := rfl

/-- Membership characterization for `passageTerm`. -/
@[simp, grind =]
theorem mem_passageTerm_iff {P : Set (V × V)} {y : V} :
    y ∈ passageTerm P ↔ ∃ x : V, (x, y) ∈ P :=
  Iff.rfl

@[simp]
theorem passageInit_empty : passageInit (∅ : Set (V × V)) = ∅ := by
  ext; simp

@[simp]
theorem passageTerm_empty : passageTerm (∅ : Set (V × V)) = ∅ := by
  ext; simp

/-- Initial vertex projection `π₁` is monotone under set inclusion. -/
theorem passageInit_mono {P Q : Set (V × V)} (h : P ⊆ Q) :
    passageInit P ⊆ passageInit Q :=
  fun _ ⟨y, hy⟩ ↦ ⟨y, h hy⟩

/-- Terminal vertex projection `π₂` is monotone under set inclusion. -/
theorem passageTerm_mono {P Q : Set (V × V)} (h : P ⊆ Q) :
    passageTerm P ⊆ passageTerm Q :=
  fun _ ⟨x, hx⟩ ↦ ⟨x, h hx⟩

/-- Initial vertex projection `π₁` distributes over binary union. -/
theorem passageInit_union (P Q : Set (V × V)) :
    passageInit (P ∪ Q) = passageInit P ∪ passageInit Q := by
  ext x
  simp only [mem_passageInit_iff, Set.mem_union]
  exact ⟨fun ⟨y, hy⟩ ↦ hy.elim (fun h ↦ Or.inl ⟨y, h⟩) (fun h ↦ Or.inr ⟨y, h⟩),
    fun h ↦ h.elim (fun ⟨y, hy⟩ ↦ ⟨y, Or.inl hy⟩) (fun ⟨y, hy⟩ ↦ ⟨y, Or.inr hy⟩)⟩

/-- Terminal vertex projection `π₂` distributes over binary union. -/
theorem passageTerm_union (P Q : Set (V × V)) :
    passageTerm (P ∪ Q) = passageTerm P ∪ passageTerm Q := by
  ext y
  simp only [mem_passageTerm_iff, Set.mem_union]
  exact ⟨fun ⟨x, hx⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h⟩) (fun h ↦ Or.inr ⟨x, h⟩),
    fun h ↦ h.elim (fun ⟨x, hx⟩ ↦ ⟨x, Or.inl hx⟩) (fun ⟨x, hx⟩ ↦ ⟨x, Or.inr hx⟩)⟩

theorem passageInit_eq_empty_iff {P : Set (V × V)} : passageInit P = ∅ ↔ P = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ⟨x, y⟩ hxy ↦ h x ⟨y, hxy⟩, fun h x ⟨y, hxy⟩ ↦ h (x, y) hxy⟩

theorem passageTerm_eq_empty_iff {P : Set (V × V)} : passageTerm P = ∅ ↔ P = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ⟨x, y⟩ hxy ↦ h y ⟨x, hxy⟩, fun h y ⟨x, hxy⟩ ↦ h (x, y) hxy⟩

/-- Two edge sets `P₁` and `P₂` are disjoint (`P₁ # P₂` in the paper): `P₁ ∩ P₂ = ∅`. -/
def PassageDisjoint (P₁ P₂ : Set (V × V)) : Prop :=
  P₁ ∩ P₂ = ∅

/-- Definitional unfolding of `PassageDisjoint`. -/
lemma passageDisjoint_def (P₁ P₂ : Set (V × V)) :
    PassageDisjoint P₁ P₂ ↔ P₁ ∩ P₂ = ∅ :=
  Iff.rfl

/-- Characterization of `PassageDisjoint` via `Disjoint`. -/
@[simp]
theorem passageDisjoint_iff {P₁ P₂ : Set (V × V)} :
    PassageDisjoint P₁ P₂ ↔ Disjoint P₁ P₂ :=
  Set.disjoint_iff_inter_eq_empty.symm

/-- Symmetry of `PassageDisjoint`. -/
theorem PassageDisjoint.symm {P₁ P₂ : Set (V × V)} (h : PassageDisjoint P₁ P₂) :
    PassageDisjoint P₂ P₁ := by
  rw [passageDisjoint_def, Set.inter_comm]
  exact h

/-- Passage `P₁` connects to `P₂` (`P₁ ▷ P₂` in the paper) if `π₂(P₁) ∩ π₁(P₂) ≠ ∅`. -/
def PassageConnected (P₁ P₂ : Set (V × V)) : Prop :=
  (passageTerm P₁ ∩ passageInit P₂).Nonempty

/-- Definitional unfolding of `PassageConnected`. -/
lemma passageConnected_def (P₁ P₂ : Set (V × V)) :
    PassageConnected P₁ P₂ ↔ (passageTerm P₁ ∩ passageInit P₂).Nonempty :=
  Iff.rfl

/-- Explicit vertex-witness characterization of `PassageConnected`. -/
theorem passageConnected_iff {P₁ P₂ : Set (V × V)} :
    PassageConnected P₁ P₂ ↔ ∃ v : V, v ∈ passageTerm P₁ ∧ v ∈ passageInit P₂ :=
  Iff.rfl

/-- Passages are closed under binary union. -/
theorem IsPassage.union {D : Digraph V} {P₁ P₂ : Set (V × V)}
    (h₁ : IsPassage D P₁) (h₂ : IsPassage D P₂) : IsPassage D (P₁ ∪ P₂) := by
  refine ⟨Set.union_subset h₁.subset_arcSet h₂.subset_arcSet, fun x y hxy ↦ ?_⟩
  rcases hxy with hxy₁ | hxy₂
  · exact ⟨fun y' h ↦ Or.inl (h₁.mem_of_fst_mem hxy₁ h),
      fun x' h ↦ Or.inl (h₁.mem_of_snd_mem hxy₁ h)⟩
  · exact ⟨fun y' h ↦ Or.inr (h₂.mem_of_fst_mem hxy₂ h),
      fun x' h ↦ Or.inr (h₂.mem_of_snd_mem hxy₂ h)⟩

/-- Passages are closed under binary intersection. -/
theorem IsPassage.inter {D : Digraph V} {P₁ P₂ : Set (V × V)}
    (h₁ : IsPassage D P₁) (h₂ : IsPassage D P₂) : IsPassage D (P₁ ∩ P₂) := by
  refine ⟨Set.inter_subset_left.trans h₁.subset_arcSet, fun x y ⟨hxy₁, hxy₂⟩ ↦ ?_⟩
  exact ⟨fun y' h ↦ ⟨h₁.mem_of_fst_mem hxy₁ h, h₂.mem_of_fst_mem hxy₂ h⟩,
    fun x' h ↦ ⟨h₁.mem_of_snd_mem hxy₁ h, h₂.mem_of_snd_mem hxy₂ h⟩⟩

/-- Passages are closed under set difference. -/
theorem IsPassage.sdiff {D : Digraph V} {P₁ P₂ : Set (V × V)}
    (h₁ : IsPassage D P₁) (h₂ : IsPassage D P₂) : IsPassage D (P₁ \ P₂) := by
  refine ⟨Set.sdiff_subset.trans h₁.subset_arcSet, fun x y ⟨hxy₁, hxy₂⟩ ↦ ?_⟩
  refine ⟨fun y' h ↦ ⟨h₁.mem_of_fst_mem hxy₁ h, fun hmem ↦ ?_⟩,
    fun x' h ↦ ⟨h₁.mem_of_snd_mem hxy₁ h, fun hmem ↦ ?_⟩⟩
  · exact hxy₂ (h₂.mem_of_fst_mem hmem (h₁.subset_arcSet hxy₁))
  · exact hxy₂ (h₂.mem_of_snd_mem hmem (h₁.subset_arcSet hxy₁))

/-- Arbitrary unions of passages are passages. -/
theorem isPassage_sUnion {D : Digraph V} {S : Set (Set (V × V))}
    (hS : ∀ P ∈ S, IsPassage D P) : IsPassage D (⋃₀ S) := by
  refine ⟨Set.sUnion_subset fun P hP ↦ (hS P hP).subset_arcSet, fun x y ⟨P, hPS, hxy⟩ ↦ ?_⟩
  exact ⟨fun y' h ↦ ⟨P, hPS, (hS P hPS).mem_of_fst_mem hxy h⟩,
    fun x' h ↦ ⟨P, hPS, (hS P hPS).mem_of_snd_mem hxy h⟩⟩

/-- Nonempty intersections of passages are passages (and `⋂₀ ∅ ∩ D.arcSet` is `D.arcSet`). -/
theorem isPassage_sInter {D : Digraph V} {S : Set (Set (V × V))}
    (hne : S.Nonempty) (hS : ∀ P ∈ S, IsPassage D P) : IsPassage D (⋂₀ S) := by
  obtain ⟨P₀, hP₀⟩ := hne
  refine ⟨(Set.sInter_subset_of_mem hP₀).trans (hS P₀ hP₀).subset_arcSet,
    fun x y hxy ↦ ?_⟩
  exact ⟨fun y' h P hPS ↦ (hS P hPS).mem_of_fst_mem (hxy P hPS) h,
    fun x' h P hPS ↦ (hS P hPS).mem_of_snd_mem (hxy P hPS) h⟩

/-- A passage `P` is completely determined by `π₁(P)` via `{ (x, y) ∈ D.arcSet | x ∈ π₁(P) }`. -/
theorem IsPassage.eq_arcSet_inter_fst {D : Digraph V} {P : Set (V × V)} (hP : IsPassage D P) :
    P = D.arcSet ∩ {e | e.1 ∈ passageInit P} := by
  ext ⟨x, y⟩
  refine ⟨fun hxy ↦ ⟨hP.subset_arcSet hxy, y, hxy⟩, fun ⟨hxy, y₀, hxy₀⟩ ↦ ?_⟩
  exact hP.mem_of_fst_mem hxy₀ hxy

/-- A passage `P` is completely determined by `π₂(P)` via `{ (x, y) ∈ D.arcSet | y ∈ π₂(P) }`. -/
theorem IsPassage.eq_arcSet_inter_snd {D : Digraph V} {P : Set (V × V)} (hP : IsPassage D P) :
    P = D.arcSet ∩ {e | e.2 ∈ passageTerm P} := by
  ext ⟨x, y⟩
  refine ⟨fun hxy ↦ ⟨hP.subset_arcSet hxy, x, hxy⟩, fun ⟨hxy, x₀, hx₀y⟩ ↦ ?_⟩
  exact hP.mem_of_snd_mem hx₀y hxy

/-- Two passages are equal iff they have the same initial vertices. -/
theorem IsPassage.passageInit_eq_iff_eq {D : Digraph V} {P₁ P₂ : Set (V × V)}
    (h₁ : IsPassage D P₁) (h₂ : IsPassage D P₂) :
    passageInit P₁ = passageInit P₂ ↔ P₁ = P₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg passageInit h⟩
  rw [h₁.eq_arcSet_inter_fst, h₂.eq_arcSet_inter_fst, h]

/-- Two passages are equal iff they have the same terminal vertices. -/
theorem IsPassage.passageTerm_eq_iff_eq {D : Digraph V} {P₁ P₂ : Set (V × V)}
    (h₁ : IsPassage D P₁) (h₂ : IsPassage D P₂) :
    passageTerm P₁ = passageTerm P₂ ↔ P₁ = P₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg passageTerm h⟩
  rw [h₁.eq_arcSet_inter_snd, h₂.eq_arcSet_inter_snd, h]

/-- Full equivalence `π₁(P₁) = π₁(P₂) ↔ P₁ = P₂ ↔ π₂(P₁) = π₂(P₂)` for passages. -/
theorem IsPassage.passageInit_eq_iff_passageTerm_eq {D : Digraph V} {P₁ P₂ : Set (V × V)}
    (h₁ : IsPassage D P₁) (h₂ : IsPassage D P₂) :
    passageInit P₁ = passageInit P₂ ↔ passageTerm P₁ = passageTerm P₂ :=
  (h₁.passageInit_eq_iff_eq h₂).trans (h₁.passageTerm_eq_iff_eq h₂).symm

/-- Two passages are edge-disjoint if and only if their initial vertex sets are disjoint. -/
theorem IsPassage.passageDisjoint_iff_init {D : Digraph V} {P₁ P₂ : Set (V × V)}
    (h₁ : IsPassage D P₁) (h₂ : IsPassage D P₂) :
    PassageDisjoint P₁ P₂ ↔ passageInit P₁ ∩ passageInit P₂ = ∅ := by
  rw [passageDisjoint_def, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h x ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ ?_, fun h ⟨x, y⟩ ⟨hp₁, hp₂⟩ ↦ ?_⟩
  · have hxy₁' : (x, y₁) ∈ P₂ := h₂.mem_of_fst_mem hy₂ (h₁.subset_arcSet hy₁)
    exact h (x, y₁) ⟨hy₁, hxy₁'⟩
  · exact h x ⟨⟨y, hp₁⟩, ⟨y, hp₂⟩⟩

/-- Two passages are edge-disjoint if and only if their terminal vertex sets are disjoint. -/
theorem IsPassage.passageDisjoint_iff_term {D : Digraph V} {P₁ P₂ : Set (V × V)}
    (h₁ : IsPassage D P₁) (h₂ : IsPassage D P₂) :
    PassageDisjoint P₁ P₂ ↔ passageTerm P₁ ∩ passageTerm P₂ = ∅ := by
  rw [passageDisjoint_def, Set.eq_empty_iff_forall_notMem, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h y ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦ ?_, fun h ⟨x, y⟩ ⟨hp₁, hp₂⟩ ↦ ?_⟩
  · have hxy₁' : (x₁, y) ∈ P₂ := h₂.mem_of_snd_mem hx₂ (h₁.subset_arcSet hx₁)
    exact h (x₁, y) ⟨hx₁, hxy₁'⟩
  · exact h y ⟨⟨x, hp₁⟩, ⟨x, hp₂⟩⟩

/-- Fixpoint characterization of passages: `P` is a passage of `D` if and only if
`P = ((π₁(P) × univ) ∪ (univ × π₂(P))) ∩ D.arcSet`. -/
theorem isPassage_iff_fixpoint {D : Digraph V} {P : Set (V × V)} :
    IsPassage D P ↔
      P = ((passageInit P ×ˢ Set.univ) ∪ (Set.univ ×ˢ passageTerm P)) ∩ D.arcSet := by
  constructor
  · intro hP
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and,
      mem_passageInit_iff, mem_passageTerm_iff, Digraph.mem_arcSet_iff]
    refine ⟨fun hxy ↦ ⟨Or.inl ⟨y, hxy⟩, hP.subset_arcSet hxy⟩, fun ⟨hxy, hadj⟩ ↦ ?_⟩
    rcases hxy with ⟨y₀, hxy₀⟩ | ⟨x₀, hx₀y⟩
    · exact hP.mem_of_fst_mem hxy₀ hadj
    · exact hP.mem_of_snd_mem hx₀y hadj
  · intro hfix
    have hsub : P ⊆ D.arcSet := by
      rw [hfix]
      exact Set.inter_subset_right
    refine ⟨hsub, fun x y hxy ↦ ⟨fun y' hadj ↦ ?_, fun x' hadj ↦ ?_⟩⟩
    · rw [hfix]
      exact ⟨Or.inl ⟨⟨y, hxy⟩, trivial⟩, hadj⟩
    · rw [hfix]
      exact ⟨Or.inr ⟨trivial, ⟨x, hxy⟩⟩, hadj⟩

end Passages

end Papers.arxiv_1304_1000
