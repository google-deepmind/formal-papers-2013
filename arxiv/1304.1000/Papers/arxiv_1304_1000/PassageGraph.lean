module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wil van der Aalst, "Passages in Graphs",
   arXiv:1304.1000 (v1), https://arxiv.org/abs/1304.1000. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1304_1000.Partition
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# Passage Graphs and Quality Measures

This module formalizes Section 4 ("Passage Graphs") and Section 5 ("Quality of a Passage
Partitioning") of Wil van der Aalst, *Passages in Graphs* (`arXiv:1304.1000v1`).

## Main declarations

- `Papers.arxiv_1304_1000.passageInVerts`, `Papers.arxiv_1304_1000.passageOutVerts`,
  `Papers.arxiv_1304_1000.passageIOVerts`: input vertices `in(P)`, output vertices `out(P)`,
  and input/output vertices `io(P)` of a passage `P`.
- `Papers.arxiv_1304_1000.partitionIsoVerts`, `Papers.arxiv_1304_1000.partitionInVerts`,
  `Papers.arxiv_1304_1000.partitionOutVerts`,
  `Papers.arxiv_1304_1000.partitionConnectingVerts`,
  `Papers.arxiv_1304_1000.partitionLocalVerts`: the five vertex classes `V_iso`, `V_in`,
  `V_out`, `V_con`, `V_loc` induced by a passage partitioning `Part`.
- `Papers.arxiv_1304_1000.partitionVertClasses_pairwiseDisjoint`,
  `Papers.arxiv_1304_1000.partitionVertClasses_iUnion_eq`: proof that the five vertex classes
  are pairwise disjoint and partition the entire vertex set `V`.
- `Papers.arxiv_1304_1000.passageGraph`: the directed passage graph on `{P // P ∈ Part}` with
  edges given by `PassageConnected P₁ P₂` (`P₁ ▷ P₂`).
- `Papers.arxiv_1304_1000.avgPassageSize`, `Papers.arxiv_1304_1000.maxPassageSize`,
  `Papers.arxiv_1304_1000.edgeProbability`, `Papers.arxiv_1304_1000.weightedArcSum`,
  `Papers.arxiv_1304_1000.maxPositiveArcSum`,
  `Papers.arxiv_1304_1000.passageGraphAccuracy`: Section 5 quality metrics `av(Part)`,
  `big(Part)`, edge probability `(π(x, y) + 1) / 2`, and accuracy `acc(Part)`, together with
  bounds `passageGraphAccuracy_le_one`, the unconditional forward implication
  `passageGraphAccuracy_eq_one_imp`, and optimality characterizations
  `passageGraphAccuracy_eq_one_iff` / `passageGraphAccuracy_eq_one_iff_partition`.

## Source correspondence

- `passages-short-paper.tex` (`arXiv:1304.1000v1`, §4–§5):
  - Definition (Input and Output Vertices) (L522–L527): `passageInVerts`, `passageOutVerts`,
    `passageIOVerts`.
  - Definition (Five Types of Vertices) (L534–L541): `partitionIsoVerts`, `partitionInVerts`,
    `partitionOutVerts`, `partitionConnectingVerts`, `partitionLocalVerts`.
  - Vertex Partition Claim (L543–L548): `partitionVertClasses_pairwiseDisjoint`,
    `partitionVertClasses_iUnion_eq`.
  - Definition (Passage Graph) (L555–L558): `passageGraph`, plus characterization via
    `passageGraph_adj_iff_connecting`.
  - Section 5 Quality Metrics (L578–L596): `avgPassageSize`, `maxPassageSize`, `edgeProbability`,
    `passageGraphAccuracy`, `passageGraphAccuracy_le_one`, `passageGraphAccuracy_eq_one_imp`,
    `passageGraphAccuracy_eq_one_iff`, `passageGraphAccuracy_eq_one_iff_partition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1304_1000

section PassageGraphs

variable {V : Type*}

/-- Input vertices `in(P) = π₁(P) \ π₂(P)` of an edge set `P`. -/
def passageInVerts (P : Set (V × V)) : Set V :=
  passageInit P \ passageTerm P

/-- Definitional unfolding of `passageInVerts`. -/
lemma passageInVerts_def (P : Set (V × V)) :
    passageInVerts P = passageInit P \ passageTerm P := rfl

@[simp, grind =]
theorem mem_passageInVerts_iff {P : Set (V × V)} {v : V} :
    v ∈ passageInVerts P ↔ v ∈ passageInit P ∧ v ∉ passageTerm P :=
  Iff.rfl

/-- Output vertices `out(P) = π₂(P) \ π₁(P)` of an edge set `P`. -/
def passageOutVerts (P : Set (V × V)) : Set V :=
  passageTerm P \ passageInit P

/-- Definitional unfolding of `passageOutVerts`. -/
lemma passageOutVerts_def (P : Set (V × V)) :
    passageOutVerts P = passageTerm P \ passageInit P := rfl

@[simp, grind =]
theorem mem_passageOutVerts_iff {P : Set (V × V)} {v : V} :
    v ∈ passageOutVerts P ↔ v ∈ passageTerm P ∧ v ∉ passageInit P :=
  Iff.rfl

/-- Input/output vertices `io(P) = π₁(P) ∩ π₂(P)` of an edge set `P`. -/
def passageIOVerts (P : Set (V × V)) : Set V :=
  passageInit P ∩ passageTerm P

/-- Definitional unfolding of `passageIOVerts`. -/
lemma passageIOVerts_def (P : Set (V × V)) :
    passageIOVerts P = passageInit P ∩ passageTerm P := rfl

@[simp, grind =]
theorem mem_passageIOVerts_iff {P : Set (V × V)} {v : V} :
    v ∈ passageIOVerts P ↔ v ∈ passageInit P ∧ v ∈ passageTerm P :=
  Iff.rfl

/-- `in(P)`, `out(P)`, and `io(P)` are pairwise disjoint and cover `π₁(P) ∪ π₂(P)`. -/
theorem passageInOutIO_union (P : Set (V × V)) :
    passageInVerts P ∪ passageOutVerts P ∪ passageIOVerts P =
      passageInit P ∪ passageTerm P := by
  ext v
  simp only [Set.mem_union, mem_passageInVerts_iff, mem_passageOutVerts_iff,
    mem_passageIOVerts_iff]
  tauto

/-- Isolated vertices `V_iso = V \ (π₁(E) ∪ π₂(E))` of a digraph `D` (relative to `Part`). -/
def partitionIsoVerts (D : Digraph V) (_ : Set (Set (V × V))) : Set V :=
  Set.univ \ (passageInit D.arcSet ∪ passageTerm D.arcSet)

/-- Definitional unfolding of `partitionIsoVerts`. -/
lemma partitionIsoVerts_def (D : Digraph V) (Part : Set (Set (V × V))) :
    partitionIsoVerts D Part = Set.univ \ (passageInit D.arcSet ∪ passageTerm D.arcSet) :=
  rfl

@[simp, grind =]
theorem mem_partitionIsoVerts_iff {D : Digraph V} {Part : Set (Set (V × V))} {v : V} :
    v ∈ partitionIsoVerts D Part ↔ v ∉ passageInit D.arcSet ∧ v ∉ passageTerm D.arcSet := by
  simp [partitionIsoVerts_def]

/-- Input vertices `V_in = π₁(E) \ π₂(E)` of a digraph `D` (relative to `Part`). -/
def partitionInVerts (D : Digraph V) (_ : Set (Set (V × V))) : Set V :=
  passageInit D.arcSet \ passageTerm D.arcSet

/-- Definitional unfolding of `partitionInVerts`. -/
lemma partitionInVerts_def (D : Digraph V) (Part : Set (Set (V × V))) :
    partitionInVerts D Part = passageInit D.arcSet \ passageTerm D.arcSet :=
  rfl

@[simp, grind =]
theorem mem_partitionInVerts_iff {D : Digraph V} {Part : Set (Set (V × V))} {v : V} :
    v ∈ partitionInVerts D Part ↔ v ∈ passageInit D.arcSet ∧ v ∉ passageTerm D.arcSet :=
  Iff.rfl

/-- Output vertices `V_out = π₂(E) \ π₁(E)` of a digraph `D` (relative to `Part`). -/
def partitionOutVerts (D : Digraph V) (_ : Set (Set (V × V))) : Set V :=
  passageTerm D.arcSet \ passageInit D.arcSet

/-- Definitional unfolding of `partitionOutVerts`. -/
lemma partitionOutVerts_def (D : Digraph V) (Part : Set (Set (V × V))) :
    partitionOutVerts D Part = passageTerm D.arcSet \ passageInit D.arcSet :=
  rfl

@[simp, grind =]
theorem mem_partitionOutVerts_iff {D : Digraph V} {Part : Set (Set (V × V))} {v : V} :
    v ∈ partitionOutVerts D Part ↔ v ∈ passageTerm D.arcSet ∧ v ∉ passageInit D.arcSet :=
  Iff.rfl

/-- Connecting vertices `V_con = ⋃ P₁ ∈ Part, ⋃ P₂ ∈ Part \ {P₁}, π₂(P₁) ∩ π₁(P₂)`
between distinct passages of `Part`. -/
def partitionConnectingVerts (Part : Set (Set (V × V))) : Set V :=
  ⋃ P₁ ∈ Part, ⋃ P₂ ∈ Part, ⋃ (_ : P₁ ≠ P₂), passageTerm P₁ ∩ passageInit P₂

/-- Definitional unfolding of `partitionConnectingVerts`. -/
lemma partitionConnectingVerts_def (Part : Set (Set (V × V))) :
    partitionConnectingVerts Part =
      ⋃ P₁ ∈ Part, ⋃ P₂ ∈ Part, ⋃ (_ : P₁ ≠ P₂), passageTerm P₁ ∩ passageInit P₂ :=
  rfl

@[simp, grind =]
theorem mem_partitionConnectingVerts_iff {Part : Set (Set (V × V))} {v : V} :
    v ∈ partitionConnectingVerts Part ↔
      ∃ P₁ ∈ Part, ∃ P₂ ∈ Part, P₁ ≠ P₂ ∧ v ∈ passageTerm P₁ ∧ v ∈ passageInit P₂ := by
  simp only [partitionConnectingVerts_def, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨P₁, hP₁, P₂, hP₂, hne, hv⟩ ↦ ⟨P₁, hP₁, P₂, hP₂, hne, hv.1, hv.2⟩,
    fun ⟨P₁, hP₁, P₂, hP₂, hne, hv₁, hv₂⟩ ↦ ⟨P₁, hP₁, P₂, hP₂, hne, hv₁, hv₂⟩⟩

/-- Local vertices `V_loc = ⋃ P ∈ Part, π₁(P) ∩ π₂(P)` belonging to the interior of a single
passage of `Part`. -/
def partitionLocalVerts (Part : Set (Set (V × V))) : Set V :=
  ⋃ P ∈ Part, passageInit P ∩ passageTerm P

/-- Definitional unfolding of `partitionLocalVerts`. -/
lemma partitionLocalVerts_def (Part : Set (Set (V × V))) :
    partitionLocalVerts Part = ⋃ P ∈ Part, passageInit P ∩ passageTerm P :=
  rfl

@[simp, grind =]
theorem mem_partitionLocalVerts_iff {Part : Set (Set (V × V))} {v : V} :
    v ∈ partitionLocalVerts Part ↔ ∃ P ∈ Part, v ∈ passageInit P ∧ v ∈ passageTerm P := by
  simp only [partitionLocalVerts_def, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨P, hP, hv⟩ ↦ ⟨P, hP, hv.1, hv.2⟩, fun ⟨P, hP, hv₁, hv₂⟩ ↦ ⟨P, hP, hv₁, hv₂⟩⟩

/-- Helper: if `Part` is a passage partitioning of `D`, then `π₁(E) = ⋃ P ∈ Part, π₁(P)`. -/
private theorem passageInit_arcSet_eq {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) :
    passageInit D.arcSet = ⋃ P ∈ Part, passageInit P := by
  ext x
  simp only [mem_passageInit_iff, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨P, hP, y, hy⟩ ↦ ⟨y, hPart.subset_arcSet hP hy⟩⟩
  have hxy : (x, y) ∈ ⋃₀ Part := hPart.sUnion_eq.symm ▸ hy
  obtain ⟨P, hP, hxyp⟩ := Set.mem_sUnion.mp hxy
  exact ⟨P, hP, y, hxyp⟩

/-- Helper: if `Part` is a passage partitioning of `D`, then `π₂(E) = ⋃ P ∈ Part, π₂(P)`. -/
private theorem passageTerm_arcSet_eq {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) :
    passageTerm D.arcSet = ⋃ P ∈ Part, passageTerm P := by
  ext y
  simp only [mem_passageTerm_iff, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨P, hP, x, hx⟩ ↦ ⟨x, hPart.subset_arcSet hP hx⟩⟩
  have hxy : (x, y) ∈ ⋃₀ Part := hPart.sUnion_eq.symm ▸ hx
  obtain ⟨P, hP, hxyp⟩ := Set.mem_sUnion.mp hxy
  exact ⟨P, hP, x, hxyp⟩

/-- Connecting vertices and local vertices of a passage partitioning are disjoint because
distinct passages of `D` have disjoint initial-vertex sets and disjoint terminal-vertex sets. -/
theorem disjoint_partitionConnectingVerts_partitionLocalVerts {D : Digraph V}
    {Part : Set (Set (V × V))} (hPart : IsPassagePartition D Part) :
    Disjoint (partitionConnectingVerts Part) (partitionLocalVerts Part) := by
  rw [Set.disjoint_left]
  intro v hvcon hvloc
  rw [mem_partitionConnectingVerts_iff] at hvcon
  rw [mem_partitionLocalVerts_iff] at hvloc
  obtain ⟨P₁, hP₁, P₂, hP₂, hne, hv₁, hv₂⟩ := hvcon
  obtain ⟨P, hP, hvp1, hvp2⟩ := hvloc
  have hP₁P : P₁ = P := by
    by_contra h
    have hdisj := ((hPart.isPassage_of_mem hP₁).passageDisjoint_iff_term
      (hPart.isPassage_of_mem hP)).mp (hPart.disjoint_of_ne hP₁ hP h)
    exact Set.eq_empty_iff_forall_notMem.mp hdisj v ⟨hv₁, hvp2⟩
  have hP₂P : P₂ = P := by
    by_contra h
    have hdisj := ((hPart.isPassage_of_mem hP₂).passageDisjoint_iff_init
      (hPart.isPassage_of_mem hP)).mp (hPart.disjoint_of_ne hP₂ hP h)
    exact Set.eq_empty_iff_forall_notMem.mp hdisj v ⟨hv₂, hvp1⟩
  exact hne (hP₁P.trans hP₂P.symm)

/-- The five vertex sets `V_iso`, `V_in`, `V_out`, `V_con`, and `V_loc` induced by any passage
partitioning `Part` are pairwise disjoint. -/
theorem partitionVertClasses_pairwiseDisjoint {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) :
    ([partitionIsoVerts D Part, partitionInVerts D Part, partitionOutVerts D Part,
        partitionConnectingVerts Part, partitionLocalVerts Part] : List (Set V)).Pairwise
      Disjoint := by
  have hcon_sub : partitionConnectingVerts Part ⊆
      passageInit D.arcSet ∩ passageTerm D.arcSet := by
    intro v hv
    rw [mem_partitionConnectingVerts_iff] at hv
    obtain ⟨P₁, hP₁, P₂, hP₂, _, hv₁, hv₂⟩ := hv
    exact ⟨passageInit_mono (hPart.subset_arcSet hP₂) hv₂,
      passageTerm_mono (hPart.subset_arcSet hP₁) hv₁⟩
  have hloc_sub : partitionLocalVerts Part ⊆
      passageInit D.arcSet ∩ passageTerm D.arcSet := by
    intro v hv
    rw [mem_partitionLocalVerts_iff] at hv
    obtain ⟨P, hP, hv₁, hv₂⟩ := hv
    exact ⟨passageInit_mono (hPart.subset_arcSet hP) hv₁,
      passageTerm_mono (hPart.subset_arcSet hP) hv₂⟩
  have hiso_in : Disjoint (partitionIsoVerts D Part) (partitionInVerts D Part) := by
    rw [Set.disjoint_left]; intro v h₁ h₂; simp_all
  have hiso_out : Disjoint (partitionIsoVerts D Part) (partitionOutVerts D Part) := by
    rw [Set.disjoint_left]; intro v h₁ h₂; simp_all
  have hiso_con : Disjoint (partitionIsoVerts D Part) (partitionConnectingVerts Part) := by
    rw [Set.disjoint_left]; intro v h₁ h₂
    exact (mem_partitionIsoVerts_iff.mp h₁).1 (hcon_sub h₂).1
  have hiso_loc : Disjoint (partitionIsoVerts D Part) (partitionLocalVerts Part) := by
    rw [Set.disjoint_left]; intro v h₁ h₂
    exact (mem_partitionIsoVerts_iff.mp h₁).1 (hloc_sub h₂).1
  have hin_out : Disjoint (partitionInVerts D Part) (partitionOutVerts D Part) := by
    rw [Set.disjoint_left]; intro v h₁ h₂; exact h₁.2 h₂.1
  have hin_con : Disjoint (partitionInVerts D Part) (partitionConnectingVerts Part) := by
    rw [Set.disjoint_left]; intro v h₁ h₂; exact h₁.2 (hcon_sub h₂).2
  have hin_loc : Disjoint (partitionInVerts D Part) (partitionLocalVerts Part) := by
    rw [Set.disjoint_left]; intro v h₁ h₂; exact h₁.2 (hloc_sub h₂).2
  have hout_con : Disjoint (partitionOutVerts D Part) (partitionConnectingVerts Part) := by
    rw [Set.disjoint_left]; intro v h₁ h₂; exact h₁.2 (hcon_sub h₂).1
  have hout_loc : Disjoint (partitionOutVerts D Part) (partitionLocalVerts Part) := by
    rw [Set.disjoint_left]; intro v h₁ h₂; exact h₁.2 (hloc_sub h₂).1
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)))) <;>
    simp [hiso_in, hiso_out, hiso_con, hiso_loc, hin_out, hin_con, hin_loc,
      hout_con, hout_loc, disjoint_partitionConnectingVerts_partitionLocalVerts hPart]

/-- The union of the five vertex sets `V_iso ∪ V_in ∪ V_out ∪ V_con ∪ V_loc` equals all of
`Set.univ : Set V` for any passage partitioning `Part` of `D`. -/
theorem partitionVertClasses_iUnion_eq {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) :
    partitionIsoVerts D Part ∪ partitionInVerts D Part ∪ partitionOutVerts D Part ∪
      partitionConnectingVerts Part ∪ partitionLocalVerts Part = Set.univ := by
  ext v
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  by_cases h₁ : v ∈ passageInit D.arcSet
  · by_cases h₂ : v ∈ passageTerm D.arcSet
    · have h₁' : v ∈ ⋃ P ∈ Part, passageInit P := passageInit_arcSet_eq hPart ▸ h₁
      have h₂' : v ∈ ⋃ P ∈ Part, passageTerm P := passageTerm_arcSet_eq hPart ▸ h₂
      obtain ⟨P₂, hP₂, hv₂⟩ := Set.mem_iUnion₂.mp h₁'
      obtain ⟨P₁, hP₁, hv₁⟩ := Set.mem_iUnion₂.mp h₂'
      by_cases heq : P₁ = P₂
      · subst heq
        exact Or.inr (mem_partitionLocalVerts_iff.mpr ⟨P₁, hP₁, hv₂, hv₁⟩)
      · exact Or.inl (Or.inr (mem_partitionConnectingVerts_iff.mpr
          ⟨P₁, hP₁, P₂, hP₂, heq, hv₁, hv₂⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h₁, h₂⟩)))
  · by_cases h₂ : v ∈ passageTerm D.arcSet
    · exact Or.inl (Or.inl (Or.inr ⟨h₂, h₁⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_partitionIsoVerts_iff.mpr ⟨h₁, h₂⟩))))

/-- Each vertex `v` of `D` belongs to a unique class among `{V_iso, V_in, V_out, V_con, V_loc}`. -/
theorem mem_partitionConnectingVerts_or_local_iff {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) (v : V) :
    (v ∈ partitionConnectingVerts Part ∨ v ∈ partitionLocalVerts Part) ↔
      v ∈ passageInit D.arcSet ∩ passageTerm D.arcSet := by
  refine ⟨fun h ↦ h.elim ?_ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · intro hv
    obtain ⟨P₁, hP₁, P₂, hP₂, _, hv₁, hv₂⟩ := mem_partitionConnectingVerts_iff.mp hv
    exact ⟨passageInit_mono (hPart.subset_arcSet hP₂) hv₂,
      passageTerm_mono (hPart.subset_arcSet hP₁) hv₁⟩
  · intro hv
    obtain ⟨P, hP, hv₁, hv₂⟩ := mem_partitionLocalVerts_iff.mp hv
    exact ⟨passageInit_mono (hPart.subset_arcSet hP) hv₁,
      passageTerm_mono (hPart.subset_arcSet hP) hv₂⟩
  · obtain ⟨P₂, hP₂, hv₂⟩ := Set.mem_iUnion₂.mp (passageInit_arcSet_eq hPart ▸ h₁)
    obtain ⟨P₁, hP₁, hv₁⟩ := Set.mem_iUnion₂.mp (passageTerm_arcSet_eq hPart ▸ h₂)
    by_cases heq : P₁ = P₂
    · exact Or.inr (mem_partitionLocalVerts_iff.mpr ⟨P₁, hP₁, heq ▸ hv₂, hv₁⟩)
    · exact Or.inl (mem_partitionConnectingVerts_iff.mpr ⟨P₁, hP₁, P₂, hP₂, heq, hv₁, hv₂⟩)

/-- The *passage graph* of a passage partitioning `Part`: a `Digraph` on vertex type
`{P : Set (V × V) // P ∈ Part}` with directed edges `P₁ ▷ P₂` (`PassageConnected P₁.1 P₂.1`). -/
def passageGraph (Part : Set (Set (V × V))) : Digraph {P : Set (V × V) // P ∈ Part} where
  Adj P₁ P₂ := PassageConnected P₁.1 P₂.1

/-- Definitional unfolding of adjacency in `passageGraph`. -/
lemma passageGraph_adj_iff (Part : Set (Set (V × V)))
    (P₁ P₂ : {P : Set (V × V) // P ∈ Part}) :
    (passageGraph Part).Adj P₁ P₂ ↔ PassageConnected P₁.1 P₂.1 :=
  Iff.rfl

/-- An edge between distinct passages `(P₁, P₂)` in `passageGraph Part` witnesses that the
shared boundary vertices lie in `V_con`; a self-loop `(P, P)` in `passageGraph Part` witnesses
local vertices of `P` in `V_loc`. -/
theorem passageGraph_adj_iff_connecting {Part : Set (Set (V × V))}
    {P₁ P₂ : {P : Set (V × V) // P ∈ Part}} (hne : P₁ ≠ P₂) :
    (passageGraph Part).Adj P₁ P₂ ↔ ∃ v ∈ partitionConnectingVerts Part,
      v ∈ passageTerm P₁.1 ∧ v ∈ passageInit P₂.1 := by
  refine ⟨fun ⟨v, hv₁, hv₂⟩ ↦ ?_, fun ⟨v, _, hv₁, hv₂⟩ ↦ ⟨v, hv₁, hv₂⟩⟩
  exact ⟨v, mem_partitionConnectingVerts_iff.mpr
    ⟨P₁.1, P₁.2, P₂.1, P₂.2, fun h ↦ hne (Subtype.ext h), hv₁, hv₂⟩, hv₁, hv₂⟩

/-- A self-loop `(P, P)` in `passageGraph Part` occurs if and only if `P` has a local vertex. -/
theorem passageGraph_selfLoop_iff_local {Part : Set (Set (V × V))}
    (P : {P : Set (V × V) // P ∈ Part}) :
    (passageGraph Part).Adj P P ↔ ∃ v ∈ partitionLocalVerts Part, v ∈ passageIOVerts P.1 := by
  refine ⟨fun ⟨v, hv₁, hv₂⟩ ↦ ?_, fun ⟨v, _, hv⟩ ↦ ⟨v, hv.2, hv.1⟩⟩
  exact ⟨v, mem_partitionLocalVerts_iff.mpr ⟨P.1, P.2, hv₂, hv₁⟩, hv₂, hv₁⟩

end PassageGraphs

section QualityMetrics

section General

variable {V : Type*}

/-- Average passage size `av(Part) = |E| / n` for a finite passage partitioning `Part` of `D`. -/
noncomputable def avgPassageSize (D : Digraph V) (Part : Finset (Set (V × V))) : ℝ :=
  (D.arcSet.ncard : ℝ) / (Part.card : ℝ)

/-- Definitional unfolding of `avgPassageSize`. -/
lemma avgPassageSize_def (D : Digraph V) (Part : Finset (Set (V × V))) :
    avgPassageSize D Part = (D.arcSet.ncard : ℝ) / (Part.card : ℝ) :=
  rfl

/-- Maximum passage size `big(Part) = max_{P ∈ Part} |P|` for a finite passage partitioning
`Part` (or `0` if `Part = ∅`). -/
noncomputable def maxPassageSize (Part : Finset (Set (V × V))) : ℕ :=
  if h : Part.Nonempty then Part.sup' h Set.ncard else 0

/-- Definitional unfolding of `maxPassageSize`. -/
lemma maxPassageSize_def (Part : Finset (Set (V × V))) :
    maxPassageSize Part = if h : Part.Nonempty then Part.sup' h Set.ncard else 0 :=
  rfl

/-- On a nonempty finite family `Part`, `maxPassageSize Part` equals `Part.sup' h Set.ncard`. -/
theorem maxPassageSize_of_nonempty {Part : Finset (Set (V × V))} (h : Part.Nonempty) :
    maxPassageSize Part = Part.sup' h Set.ncard := by
  simp [maxPassageSize_def, h]

/-- Every member `P ∈ Part` has cardinality at most `maxPassageSize Part`. -/
theorem le_maxPassageSize {Part : Finset (Set (V × V))} {P : Set (V × V)} (hP : P ∈ Part) :
    P.ncard ≤ maxPassageSize Part := by
  have hne : Part.Nonempty := ⟨P, hP⟩
  rw [maxPassageSize_of_nonempty hne]
  exact Finset.le_sup' Set.ncard hP

/-- When `Part` is nonempty and covers `D.arcSet` with finite passages,
`av(Part) ≤ big(Part)`. -/
theorem avgPassageSize_le_maxPassageSize [Finite V] {D : Digraph V} {Part : Finset (Set (V × V))}
    (hPart : IsPassagePartition D (Part : Set (Set (V × V)))) (hne : Part.Nonempty) :
    avgPassageSize D Part ≤ (maxPassageSize Part : ℝ) := by
  classical
  have hfinD : D.arcSet.Finite := Set.toFinite _
  have hle_sum : ∀ S : Finset (Set (V × V)), (∀ P ∈ S, P.Finite) →
      (⋃ P ∈ S, P).ncard ≤ ∑ P ∈ S, P.ncard := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert P S hPS ih =>
      intro hfin
      rw [Finset.set_biUnion_insert, Finset.sum_insert hPS]
      have ih' := ih fun Q hQ ↦ hfin Q (Finset.mem_insert_of_mem hQ)
      exact (Set.ncard_union_le P _).trans (Nat.add_le_add_left ih' _)
  have hsub : D.arcSet ⊆ ⋃ P ∈ Part, P := by
    intro e he
    have he' : e ∈ ⋃₀ (Part : Set (Set (V × V))) := hPart.sUnion_eq.symm ▸ he
    obtain ⟨P, hP, heP⟩ := Set.mem_sUnion.mp he'
    exact Set.mem_biUnion hP heP
  have hcov : D.arcSet.ncard ≤ ∑ P ∈ Part, P.ncard := by
    refine (Set.ncard_le_ncard hsub (Part.finite_toSet.biUnion fun P hP ↦
      hfinD.subset (hPart.subset_arcSet hP))).trans ?_
    exact hle_sum Part fun P hP ↦ hfinD.subset (hPart.subset_arcSet hP)
  have hsum_max : ∑ P ∈ Part, P.ncard ≤ Part.card * maxPassageSize Part := by
    calc ∑ P ∈ Part, P.ncard
        ≤ ∑ _ ∈ Part, maxPassageSize Part := Finset.sum_le_sum fun P hP ↦ le_maxPassageSize hP
      _ = Part.card * maxPassageSize Part := by simp
  have hnat : D.arcSet.ncard ≤ Part.card * maxPassageSize Part := hcov.trans hsum_max
  have hreal : (D.arcSet.ncard : ℝ) ≤ (Part.card : ℝ) * (maxPassageSize Part : ℝ) := by
    exact_mod_cast hnat
  have hcard_pos : (0 : ℝ) < (Part.card : ℝ) := by exact_mod_cast hne.card_pos
  rw [avgPassageSize_def, div_le_iff₀ hcard_pos]
  linarith

/-- Total number of edges equals the sum of sizes of passages in a finite passage partitioning
`Part`. -/
theorem arcSet_ncard_eq_sum [Finite V] {D : Digraph V} {Part : Finset (Set (V × V))}
    (hPart : IsPassagePartition D (Part : Set (Set (V × V)))) :
    D.arcSet.ncard = ∑ P ∈ Part, P.ncard := by
  classical
  have hfinD : D.arcSet.Finite := Set.toFinite _
  have hsum_eq : ∀ S : Finset (Set (V × V)),
      (∀ P ∈ S, P.Finite) → (S : Set (Set (V × V))).Pairwise PassageDisjoint →
      (⋃ P ∈ S, P).ncard = ∑ P ∈ S, P.ncard := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert P S hPS ih =>
      intro hfin hdisj
      rw [Finset.set_biUnion_insert, Finset.sum_insert hPS]
      have hPfin : P.Finite := hfin P (Finset.mem_insert_self P S)
      have hSfin : (⋃ Q ∈ S, Q).Finite :=
        S.finite_toSet.biUnion fun Q hQ ↦ hfin Q (Finset.mem_insert_of_mem hQ)
      have hdisjPS : Disjoint P (⋃ Q ∈ S, Q) := by
        rw [Set.disjoint_left]
        intro e heP heS
        obtain ⟨Q, hQS, heQ⟩ := Set.mem_iUnion₂.mp heS
        have hne : P ≠ Q := fun h ↦ hPS (h ▸ hQS)
        have hPQ := hdisj (Finset.mem_insert_self P S) (Finset.mem_insert_of_mem hQS) hne
        exact Set.eq_empty_iff_forall_notMem.mp hPQ e ⟨heP, heQ⟩
      rw [Set.ncard_union_eq hdisjPS hPfin hSfin,
        ih (fun Q hQ ↦ hfin Q (Finset.mem_insert_of_mem hQ))
          (hdisj.mono fun _ h ↦ Finset.mem_insert_of_mem h)]
  have hcov : D.arcSet = ⋃ P ∈ Part, P := by
    ext e
    rw [← hPart.sUnion_eq, Set.mem_sUnion, Set.mem_iUnion₂]
    simp
  rw [hcov]
  exact hsum_eq Part (fun P hP ↦ hfinD.subset (hPart.subset_arcSet hP)) hPart.2.2

/-- Probability `(π(x, y) + 1) / 2` corresponding to an edge weight `π(x, y) ∈ [-1, 1]`. -/
noncomputable def edgeProbability (π : V × V → ℝ) (e : V × V) : ℝ :=
  (π e + 1) / 2

/-- Definitional unfolding of `edgeProbability`. -/
lemma edgeProbability_def (π : V × V → ℝ) (e : V × V) :
    edgeProbability π e = (π e + 1) / 2 :=
  rfl

/-- If `π e ∈ [-1, 1]`, then `edgeProbability π e ∈ [0, 1]`. -/
theorem edgeProbability_mem_Icc {π : V × V → ℝ} {e : V × V}
    (hπ : π e ∈ Set.Icc (-1 : ℝ) 1) :
    edgeProbability π e ∈ Set.Icc (0 : ℝ) 1 := by
  rw [edgeProbability_def, Set.mem_Icc]
  rw [Set.mem_Icc] at hπ
  constructor <;> linarith

/-- Sum of weights `∑_{(x, y) ∈ E} π(x, y)` over a finite arc subset `E' : Finset (V × V)`. -/
def weightedArcSum (π : V × V → ℝ) (E' : Finset (V × V)) : ℝ :=
  ∑ e ∈ E', π e

/-- Definitional unfolding of `weightedArcSum`. -/
lemma weightedArcSum_def (π : V × V → ℝ) (E' : Finset (V × V)) :
    weightedArcSum π E' = ∑ e ∈ E', π e :=
  rfl

end General

section FiniteWeights

variable {V : Type*} [Fintype V]

/-- Maximum possible weight sum `max_{E' ⊆ V × V} ∑_{(x, y) ∈ E'} π(x, y)`, achieved on the
positive-weight edges `{e ∈ V × V | 0 < π e}`. -/
noncomputable def maxPositiveArcSum (π : V × V → ℝ) : ℝ :=
  ∑ e ∈ @Finset.filter (V × V) (fun e ↦ 0 < π e) (Classical.decPred _) Finset.univ, π e

/-- Definitional unfolding of `maxPositiveArcSum`. -/
lemma maxPositiveArcSum_def (π : V × V → ℝ) :
    maxPositiveArcSum π =
      ∑ e ∈ @Finset.filter (V × V) (fun e ↦ 0 < π e) (Classical.decPred _) Finset.univ, π e :=
  rfl

/-- Every edge subset `E'` has weight sum at most `maxPositiveArcSum π`. -/
theorem weightedArcSum_le_maxPositiveArcSum (π : V × V → ℝ) (E' : Finset (V × V)) :
    weightedArcSum π E' ≤ maxPositiveArcSum π := by
  classical
  rw [weightedArcSum_def, maxPositiveArcSum_def]
  have h1 : ∑ e ∈ E', π e ≤ ∑ e ∈ E'.filter (fun e ↦ 0 < π e), π e := by
    rw [← Finset.sum_filter_add_sum_filter_not E' (fun e ↦ 0 < π e)]
    have hnonpos : ∑ e ∈ E'.filter (fun e ↦ ¬ 0 < π e), π e ≤ 0 :=
      Finset.sum_nonpos fun e he ↦ not_lt.mp (Finset.mem_filter.mp he).2
    linarith
  have h2 : ∑ e ∈ E'.filter (fun e ↦ 0 < π e), π e ≤
      ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e ↦ 0 < π e), π e := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2⟩
    · intro e he _
      exact le_of_lt (Finset.mem_filter.mp he).2
  convert h1.trans h2

/-- Characterization of maximizing edge subsets: `weightedArcSum π E' = maxPositiveArcSum π` iff
every positive-weight pair lies in `E'` and every negative-weight pair lies outside `E'`
(zero-weight edges may be chosen arbitrarily). -/
theorem weightedArcSum_eq_maxPositiveArcSum_iff (π : V × V → ℝ) (E' : Finset (V × V)) :
    weightedArcSum π E' = maxPositiveArcSum π ↔
      (∀ e : V × V, 0 < π e → e ∈ E') ∧ (∀ e : V × V, π e < 0 → e ∉ E') := by
  classical
  let Ppos : Finset (V × V) :=
    @Finset.filter (V × V) (fun e ↦ 0 < π e) (Classical.decPred _) Finset.univ
  have hdiff : maxPositiveArcSum π - weightedArcSum π E' =
      (∑ e ∈ Ppos \ E', π e) + ∑ e ∈ E' with π e < 0, (-π e) := by
    rw [maxPositiveArcSum_def, weightedArcSum_def]
    have hsplitE : ∑ e ∈ E', π e =
        (∑ e ∈ E' ∩ Ppos, π e) + ∑ e ∈ E' \ Ppos, π e := by
      rw [← Finset.sum_inter_add_sum_sdiff E' Ppos]
    have hsplitP : ∑ e ∈ Ppos, π e =
        (∑ e ∈ E' ∩ Ppos, π e) + ∑ e ∈ Ppos \ E', π e := by
      have hcomm : E' ∩ Ppos = Ppos ∩ E' := Finset.inter_comm _ _
      rw [hcomm, ← Finset.sum_inter_add_sum_sdiff Ppos E']
    have hneg_part : ∑ e ∈ E' \ Ppos, π e = - ∑ e ∈ E' with π e < 0, (-π e) := by
      have hzero : ∑ e ∈ (E' \ Ppos).filter (fun e ↦ π e = 0), π e = 0 :=
        Finset.sum_eq_zero fun e he ↦ (Finset.mem_filter.mp he).2
      have hpart := (Finset.sum_filter_add_sum_filter_not (E' \ Ppos) (fun e ↦ π e = 0)
        (f := π)).symm
      rw [hzero, zero_add] at hpart
      have heq_neg : (E' \ Ppos).filter (fun e ↦ ¬ π e = 0) = E'.filter (fun e ↦ π e < 0) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Ppos, Finset.mem_univ, true_and,
          not_lt]
        constructor
        · rintro ⟨⟨he, hle⟩, hne⟩
          exact ⟨he, lt_of_le_of_ne hle hne⟩
        · rintro ⟨he, hlt⟩
          exact ⟨⟨he, le_of_lt hlt⟩, ne_of_lt hlt⟩
      rw [hpart, heq_neg, ← Finset.sum_neg_distrib]
      simp_rw [neg_neg]
    rw [hsplitP, hsplitE, hneg_part]
    ring
  have hsum1_nonneg : 0 ≤ ∑ e ∈ Ppos \ E', π e :=
    Finset.sum_nonneg fun e he ↦ le_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
  have hsum2_nonneg : 0 ≤ ∑ e ∈ E' with π e < 0, (-π e) :=
    Finset.sum_nonneg fun e he ↦ neg_nonneg.mpr (le_of_lt (Finset.mem_filter.mp he).2)
  constructor
  · intro heq
    have hzero : (∑ e ∈ Ppos \ E', π e) + ∑ e ∈ E' with π e < 0, (-π e) = 0 := by
      linarith [hdiff, heq]
    have hz1 : ∑ e ∈ Ppos \ E', π e = 0 := by linarith
    have hz2 : ∑ e ∈ E' with π e < 0, (-π e) = 0 := by linarith
    refine ⟨fun e he ↦ ?_, fun e he hmem ↦ ?_⟩
    · by_contra hnot
      have hmem_diff : e ∈ Ppos \ E' :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, hnot⟩
      have hpos : 0 < ∑ x ∈ Ppos \ E', π x := by
        calc (0 : ℝ) < π e := he
          _ ≤ ∑ x ∈ Ppos \ E', π x := Finset.single_le_sum
              (fun x hx ↦ le_of_lt (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2)
              hmem_diff
      linarith
    · have hmem_flt : e ∈ E'.filter (fun x ↦ π x < 0) := Finset.mem_filter.mpr ⟨hmem, he⟩
      have hpos : 0 < ∑ x ∈ E' with π x < 0, (-π x) := by
        calc (0 : ℝ) < -π e := neg_pos.mpr he
          _ ≤ ∑ x ∈ E' with π x < 0, (-π x) := Finset.single_le_sum
              (fun x hx ↦ neg_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hx).2))
              hmem_flt
      linarith
  · rintro ⟨hpos_in, hneg_out⟩
    have hz1 : Ppos \ E' = ∅ := by
      ext e
      rw [Finset.mem_sdiff]
      simp only [Ppos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hpe
      exact not_not.mpr (hpos_in e hpe)
    have hz2 : E'.filter (fun e ↦ π e < 0) = ∅ := by
      ext e
      rw [Finset.mem_filter]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro he hlt
      exact hneg_out e hlt he
    have hsumzero : (∑ e ∈ Ppos \ E', π e) + ∑ e ∈ E' with π e < 0, (-π e) = 0 := by
      rw [hz1, hz2, Finset.sum_empty, Finset.sum_empty, add_zero]
    linarith [hdiff, hsumzero]

/-- Accuracy `acc(Part) = (∑_{(x,y) ∈ E} π(x,y)) / (max_{E' ⊆ V×V} ∑_{(x,y) ∈ E'} π(x,y))`
of a passage partitioning covering `E = D.arcSet` relative to weight function `π`. -/
noncomputable def passageGraphAccuracy (π : V × V → ℝ) (D : Digraph V) : ℝ :=
  weightedArcSum π
    (@Finset.filter (V × V) (fun e ↦ D.Adj e.1 e.2) (Classical.decPred _) Finset.univ) /
    maxPositiveArcSum π

/-- Definitional unfolding of `passageGraphAccuracy`. -/
lemma passageGraphAccuracy_def (π : V × V → ℝ) (D : Digraph V) :
    passageGraphAccuracy π D =
      weightedArcSum π
        (@Finset.filter (V × V) (fun e ↦ D.Adj e.1 e.2) (Classical.decPred _) Finset.univ) /
        maxPositiveArcSum π :=
  rfl

/-- Whenever some pair has strictly positive weight (`0 < maxPositiveArcSum π`), accuracy is at
most `1`. -/
theorem passageGraphAccuracy_le_one {π : V × V → ℝ} (hpos : 0 < maxPositiveArcSum π)
    (D : Digraph V) : passageGraphAccuracy π D ≤ 1 := by
  classical
  rw [passageGraphAccuracy_def, div_le_one hpos]
  exact weightedArcSum_le_maxPositiveArcSum π _

/-- Characterization of optimal accuracy (`acc = 1`): when `0 < maxPositiveArcSum π`, `acc = 1`
iff every positive-weight edge is in `D` and every negative-weight edge is excluded from `D`. -/
theorem passageGraphAccuracy_eq_one_iff {π : V × V → ℝ} (hpos : 0 < maxPositiveArcSum π)
    (D : Digraph V) :
    passageGraphAccuracy π D = 1 ↔
      (∀ x y : V, 0 < π (x, y) → D.Adj x y) ∧ (∀ x y : V, π (x, y) < 0 → ¬ D.Adj x y) := by
  classical
  rw [passageGraphAccuracy_def, div_eq_one_iff_eq (ne_of_gt hpos),
    weightedArcSum_eq_maxPositiveArcSum_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]

/-- Unconditional optimality implication: if a passage partitioning `Part` of `D` achieves
`acc(Part) = 1`, then every positive-weight edge belongs to some passage `P ∈ Part` and no
negative-weight edge belongs to any passage `P ∈ Part`. -/
theorem passageGraphAccuracy_eq_one_imp {π : V × V → ℝ} {D : Digraph V}
    {Part : Set (Set (V × V))} (hPart : IsPassagePartition D Part)
    (hacc : passageGraphAccuracy π D = 1) :
    (∀ x y : V, 0 < π (x, y) → ∃ P ∈ Part, (x, y) ∈ P) ∧
    (∀ x y : V, π (x, y) < 0 → ∀ P ∈ Part, (x, y) ∉ P) := by
  classical
  have hne : maxPositiveArcSum π ≠ 0 := by
    intro h0
    rw [passageGraphAccuracy_def, h0, div_zero] at hacc
    norm_num at hacc
  have hnonneg : 0 ≤ maxPositiveArcSum π := by
    rw [maxPositiveArcSum_def]
    exact Finset.sum_nonneg fun e he ↦ le_of_lt (Finset.mem_filter.mp he).2
  have hpos : 0 < maxPositiveArcSum π := lt_of_le_of_ne hnonneg (Ne.symm hne)
  obtain ⟨hpos_adj, hneg_adj⟩ := (passageGraphAccuracy_eq_one_iff hpos D).mp hacc
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy P hP hmem ↦ ?_⟩
  · have harc : (x, y) ∈ D.arcSet := hpos_adj x y hxy
    exact Set.mem_sUnion.mp (hPart.sUnion_eq.symm ▸ harc)
  · exact hneg_adj x y hxy (hPart.subset_arcSet hP hmem)

/-- Partition-level equivalence for `acc(Part) = 1` when `0 < maxPositiveArcSum π`. -/
theorem passageGraphAccuracy_eq_one_iff_partition {π : V × V → ℝ}
    (hpos : 0 < maxPositiveArcSum π) {D : Digraph V} {Part : Set (Set (V × V))}
    (hPart : IsPassagePartition D Part) :
    passageGraphAccuracy π D = 1 ↔
      (∀ x y : V, 0 < π (x, y) → ∃ P ∈ Part, (x, y) ∈ P) ∧
      (∀ x y : V, π (x, y) < 0 → ∀ P ∈ Part, (x, y) ∉ P) := by
  rw [passageGraphAccuracy_eq_one_iff hpos D]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun x y hxy ↦ Set.mem_sUnion.mp (hPart.sUnion_eq.symm ▸ h1 x y hxy),
      fun x y hxy P hP hmem ↦ h2 x y hxy (hPart.subset_arcSet hP hmem)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun x y hxy ↦ ?_, fun x y hxy hadj ↦ ?_⟩⟩
  · obtain ⟨P, hP, hmem⟩ := h1 x y hxy
    exact hPart.subset_arcSet hP hmem
  · have harc : (x, y) ∈ D.arcSet := hadj
    obtain ⟨P, hP, hmem⟩ := Set.mem_sUnion.mp (hPart.sUnion_eq.symm ▸ harc)
    exact h2 x y hxy P hP hmem

end FiniteWeights

end QualityMetrics

end Papers.arxiv_1304_1000

