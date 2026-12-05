module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songjian Lu, Xinghua Lu, "An exact
   algorithm with the time complexity of $O^*(1.299^m)$ for the weighed mutually exclusive set
   cover problem", arXiv:1302.5820, https://arxiv.org/abs/1302.5820. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Pairwise.Basic

/-!
# Core Definitions for Weighted Mutually Exclusive Set Cover

Formalizes the definitions and bipartite-graph neighborhood notations from Sections 1–3 of
Songjian Lu and Xinghua Lu, *An exact algorithm with the time complexity of $O^*(1.299^m)$ for
the weighed mutually exclusive set cover problem* (`arXiv:1302.5820`).

## Main definitions

* `Papers.arxiv_1302_5820.IsMutuallyExclusiveCover`,
  `Papers.arxiv_1302_5820.HasMutuallyExclusiveCover`,
  `Papers.arxiv_1302_5820.coverWeight`,
  `Papers.arxiv_1302_5820.IsMinWeightCover`: mutually exclusive set covers and minimum-weight
  solutions over nonnegative real weights `ℝ≥0` (matching $w : \mathcal{F} \to [0, \infty)$).
* `Papers.arxiv_1302_5820.IsSetPacking`, `Papers.arxiv_1302_5820.IsMaxSetPacking`:
  pairwise-disjoint subcollections and maximum set packings (Section 2).
* `Papers.arxiv_1302_5820.neighbor`, `Papers.arxiv_1302_5820.degree`,
  `Papers.arxiv_1302_5820.partner`, `Papers.arxiv_1302_5820.neighborIn`,
  `Papers.arxiv_1302_5820.degreeIn`, `Papers.arxiv_1302_5820.neighborOut`,
  `Papers.arxiv_1302_5820.degreeOut`, `Papers.arxiv_1302_5820.removeSetFamily`:
  bipartite-graph neighborhood notations and subset-inclusion reductions (Section 3).
* `Papers.arxiv_1302_5820.MaximumSetPacking`,
  `Papers.arxiv_1302_5820.MutuallyExclusiveSetCover`,
  `Papers.arxiv_1302_5820.WeightedMutuallyExclusiveSetCover`: decision problems over
  `Cslib.Complexity` encodings (`encNatSetList`, `encSetCover`, `encWeightedSetCover`).
-/

public section

namespace Papers.arxiv_1302_5820

open scoped NNReal
open Cslib.Complexity Turing.MultiTapeTM

/-- Total weight of a subcollection `C` under weight function `w`. -/
@[expose] def coverWeight {α W : Type*} [AddCommMonoid W] (w : Finset α → W)
    (C : Finset (Finset α)) : W :=
  ∑ S ∈ C, w S

@[simp] theorem coverWeight_empty {α W : Type*} [AddCommMonoid W] (w : Finset α → W) :
    coverWeight w ∅ = 0 :=
  Finset.sum_empty

@[simp] theorem coverWeight_singleton {α W : Type*} [AddCommMonoid W] (w : Finset α → W)
    (S : Finset α) : coverWeight w {S} = w S :=
  Finset.sum_singleton w S

theorem coverWeight_pair {α W : Type*} [AddCommMonoid W] [DecidableEq α] (w : Finset α → W)
    {S T : Finset α} (h : S ≠ T) : coverWeight w {S, T} = w S + w T :=
  Finset.sum_pair h

theorem coverWeight_image {α β W : Type*} [DecidableEq α] [AddCommMonoid W] (w : Finset α → W)
    {s : Finset β} {f : β → Finset α} (hf : Set.InjOn f s) :
    coverWeight w (s.image f) = ∑ x ∈ s, w (f x) :=
  Finset.sum_image hf

theorem coverWeight_toFinset_of_nodup {α W : Type*} [DecidableEq α] [AddCommMonoid W]
    (w : Finset α → W) {l : List (Finset α)} (hnd : l.Nodup) :
    coverWeight w l.toFinset = (l.map w).sum :=
  List.sum_toFinset w hnd

section Combinatorial

variable {α : Type*} [DecidableEq α]

/-! ### Mutually exclusive set covers and set packings -/

/-- A subcollection `C ⊆ F` is a **mutually exclusive set cover** of `X` when its union equals `X`
and its members are pairwise disjoint (`arXiv:1302.5820`, Section 2). -/
@[expose] def IsMutuallyExclusiveCover (X : Finset α) (F : Finset (Finset α))
    (C : Finset (Finset α)) : Prop :=
  C ⊆ F ∧ C.biUnion id = X ∧ (C : Set (Finset α)).PairwiseDisjoint id

/-- An instance `(X, F)` admits a mutually exclusive set cover. -/
@[expose] def HasMutuallyExclusiveCover (X : Finset α) (F : Finset (Finset α)) : Prop :=
  ∃ C, IsMutuallyExclusiveCover X F C

/-- A mutually exclusive set cover `C` of `(X, F)` has **minimum weight** with respect to
`w : Finset α → ℝ≥0` (`arXiv:1302.5820`, Section 2). -/
@[expose] def IsMinWeightCover (X : Finset α) (F : Finset (Finset α)) (w : Finset α → ℝ≥0)
    (C : Finset (Finset α)) : Prop :=
  IsMutuallyExclusiveCover X F C ∧
    ∀ C', IsMutuallyExclusiveCover X F C' → coverWeight w C ≤ coverWeight w C'

/-- A subcollection `P ⊆ S` is a **set packing** when its members are pairwise disjoint
(`arXiv:1302.5820`, Section 2). -/
@[expose] def IsSetPacking (S : Finset (Finset α)) (P : Finset (Finset α)) : Prop :=
  P ⊆ S ∧ (P : Set (Finset α)).PairwiseDisjoint id

/-- A set packing `P` of `S` has **maximum cardinality** (`arXiv:1302.5820`, Section 2). -/
@[expose] def IsMaxSetPacking (S : Finset (Finset α)) (P : Finset (Finset α)) : Prop :=
  IsSetPacking S P ∧ ∀ P', IsSetPacking S P' → P'.card ≤ P.card

theorem coverWeight_insert {W : Type*} [AddCommMonoid W] (w : Finset α → W)
    {S : Finset α} {C : Finset (Finset α)} (hS : S ∉ C) :
    coverWeight w (insert S C) = w S + coverWeight w C :=
  Finset.sum_insert hS

theorem isMutuallyExclusiveCover_iff_forall {X : Finset α} {F C : Finset (Finset α)} :
    IsMutuallyExclusiveCover X F C ↔
      C ⊆ F ∧ C.biUnion id = X ∧ ∀ S ∈ C, ∀ T ∈ C, S ≠ T → Disjoint S T := by
  simp only [IsMutuallyExclusiveCover, Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe,
    Function.onFun, id_eq]

theorem isMutuallyExclusiveCover_empty_ground (F : Finset (Finset α)) :
    IsMutuallyExclusiveCover ∅ F ∅ :=
  ⟨Finset.empty_subset F, Finset.biUnion_empty, by simp⟩

theorem isMutuallyExclusiveCover_mono_family {X : Finset α} {F₁ F₂ C : Finset (Finset α)}
    (hsub : F₁ ⊆ F₂) (hC : IsMutuallyExclusiveCover X F₁ C) :
    IsMutuallyExclusiveCover X F₂ C :=
  ⟨hC.1.trans hsub, hC.2.1, hC.2.2⟩

/-- Erasing the empty set from a mutually exclusive set cover preserves coverage and disjointness,
and does not increase weight for nonnegative weights. -/
theorem isMutuallyExclusiveCover_erase_empty {X : Finset α} {F C : Finset (Finset α)}
    (hC : IsMutuallyExclusiveCover X F C) :
    IsMutuallyExclusiveCover X F (C.erase ∅) := by
  refine ⟨(Finset.erase_subset ∅ C).trans hC.1, ?_, ?_⟩
  · ext u
    rw [← hC.2.1, Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨S, hS, huS⟩
      exact ⟨S, Finset.mem_of_mem_erase hS, huS⟩
    · rintro ⟨S, hS, huS⟩
      refine ⟨S, Finset.mem_erase.mpr ⟨?_, hS⟩, huS⟩
      rintro rfl
      exact Finset.notMem_empty u huS
  · exact hC.2.2.subset (Finset.coe_subset.mpr (Finset.erase_subset ∅ C))

theorem coverWeight_erase_le (w : Finset α → ℝ≥0) (C : Finset (Finset α)) (S : Finset α) :
    coverWeight w (C.erase S) ≤ coverWeight w C :=
  Finset.sum_le_sum_of_subset (Finset.erase_subset S C)

/-- Every element of `X` belongs to a unique set in any mutually exclusive set cover `C`. -/
theorem existsUnique_mem_of_isMutuallyExclusiveCover {X : Finset α} {F C : Finset (Finset α)}
    (hC : IsMutuallyExclusiveCover X F C) {x : α} (hx : x ∈ X) :
    ∃! S ∈ C, x ∈ S := by
  have hx' : x ∈ C.biUnion id := hC.2.1.symm ▸ hx
  obtain ⟨S, hSC, hxS⟩ := Finset.mem_biUnion.mp hx'
  refine ⟨S, ⟨hSC, hxS⟩, ?_⟩
  rintro T ⟨hTC, hxT⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hC.2.2 hTC hSC hne) hxT hxS

/-- Every set in a mutually exclusive set cover is a subset of the ground set `X`. -/
theorem subset_ground_of_mem_isMutuallyExclusiveCover {X : Finset α} {F C : Finset (Finset α)}
    (hC : IsMutuallyExclusiveCover X F C) {S : Finset α} (hSC : S ∈ C) :
    S ⊆ X := by
  intro u hu
  rw [← hC.2.1]
  exact Finset.mem_biUnion.mpr ⟨S, hSC, hu⟩

/-! ### Bipartite-graph neighborhood notations (`arXiv:1302.5820`, Section 3) -/

/-- Subsets in `F` containing `x`: $\mathrm{neighbor}(x) = \{S \in \mathcal{F} \mid x \in S\}$. -/
@[expose] def neighbor (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.filter (x ∈ ·)

/-- Number of subsets in `F` containing `x`: $\mathrm{degree}(x) = |\mathrm{neighbor}(x)|$. -/
@[expose] def degree (F : Finset (Finset α)) (x : α) : ℕ :=
  (neighbor F x).card

/-- Union of all subsets in `F` containing `x`:
$\mathrm{partner}(x) = \bigcup_{S \in \mathrm{neighbor}(x)} S$. -/
@[expose] def partner (F : Finset (Finset α)) (x : α) : Finset α :=
  (neighbor F x).biUnion id

/-- Subsets containing both `x` and `y`:
$\mathrm{neighbor}_{\mathrm{in}}(x, y) = \mathrm{neighbor}(y) \cap \mathrm{neighbor}(x)$. -/
@[expose] def neighborIn (F : Finset (Finset α)) (x y : α) : Finset (Finset α) :=
  neighbor F y ∩ neighbor F x

/-- Cardinality of `neighborIn F x y`. -/
@[expose] def degreeIn (F : Finset (Finset α)) (x y : α) : ℕ :=
  (neighborIn F x y).card

/-- Subsets containing `y` but not `x`:
$\mathrm{neighbor}_{\mathrm{out}}(x, y) = \mathrm{neighbor}(y) \setminus \mathrm{neighbor}(x)$. -/
@[expose] def neighborOut (F : Finset (Finset α)) (x y : α) : Finset (Finset α) :=
  neighbor F y \ neighbor F x

/-- Cardinality of `neighborOut F x y`. -/
@[expose] def degreeOut (F : Finset (Finset α)) (x y : α) : ℕ :=
  (neighborOut F x y).card

/-- The reduced subset family after including `S` in the solution:
$\mathcal{F} \setminus \bigcup_{u \in S} \mathrm{neighbor}(u)$. -/
@[expose] def removeSetFamily (F : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  F \ S.biUnion (neighbor F)

theorem card_neighbor (F : Finset (Finset α)) (x : α) :
    (neighbor F x).card = degree F x :=
  rfl

theorem card_neighborOut (F : Finset (Finset α)) (x y : α) :
    (neighborOut F x y).card = degreeOut F x y :=
  rfl

@[simp] theorem mem_neighbor {F : Finset (Finset α)} {x : α} {S : Finset α} :
    S ∈ neighbor F x ↔ S ∈ F ∧ x ∈ S :=
  Finset.mem_filter

theorem neighbor_subset (F : Finset (Finset α)) (x : α) : neighbor F x ⊆ F :=
  Finset.filter_subset _ _

theorem mem_partner {F : Finset (Finset α)} {x y : α} :
    y ∈ partner F x ↔ ∃ S ∈ F, x ∈ S ∧ y ∈ S := by
  simp only [partner, Finset.mem_biUnion, mem_neighbor, id_eq]
  exact ⟨fun ⟨S, ⟨hSF, hxS⟩, hyS⟩ => ⟨S, hSF, hxS, hyS⟩,
    fun ⟨S, hSF, hxS, hyS⟩ => ⟨S, ⟨hSF, hxS⟩, hyS⟩⟩

theorem partner_subset_of_subset {X : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ S ∈ F, S ⊆ X) (x : α) :
    partner F x ⊆ X := by
  intro y hy
  obtain ⟨S, hSF, -, hyS⟩ := mem_partner.mp hy
  exact hsub S hSF hyS

theorem mem_neighborIn {F : Finset (Finset α)} {x y : α} {S : Finset α} :
    S ∈ neighborIn F x y ↔ S ∈ F ∧ x ∈ S ∧ y ∈ S := by
  simp only [neighborIn, Finset.mem_inter, mem_neighbor]
  tauto

theorem mem_neighborOut {F : Finset (Finset α)} {x y : α} {S : Finset α} :
    S ∈ neighborOut F x y ↔ S ∈ F ∧ y ∈ S ∧ x ∉ S := by
  simp only [neighborOut, Finset.mem_sdiff, mem_neighbor]
  tauto

theorem neighborIn_subset_neighbor (F : Finset (Finset α)) (x y : α) :
    neighborIn F x y ⊆ neighbor F x :=
  Finset.inter_subset_right

theorem neighborOut_subset_neighbor (F : Finset (Finset α)) (x y : α) :
    neighborOut F x y ⊆ neighbor F y :=
  Finset.sdiff_subset

theorem disjoint_neighborIn_neighborOut (F : Finset (Finset α)) (x y : α) :
    Disjoint (neighborIn F x y) (neighborOut F x y) := by
  rw [Finset.disjoint_left]
  intro S hIn hOut
  exact (mem_neighborOut.mp hOut).2.2 (mem_neighborIn.mp hIn).2.1

theorem disjoint_neighbor_neighborOut (F : Finset (Finset α)) (x y : α) :
    Disjoint (neighbor F x) (neighborOut F x y) := by
  rw [Finset.disjoint_left]
  intro S hN hOut
  exact (mem_neighborOut.mp hOut).2.2 (mem_neighbor.mp hN).2

theorem neighborIn_union_neighborOut (F : Finset (Finset α)) (x y : α) :
    neighborIn F x y ∪ neighborOut F x y = neighbor F y := by
  ext S
  simp only [Finset.mem_union, mem_neighborIn, mem_neighborOut, mem_neighbor]
  tauto

theorem degree_eq_degreeIn_add_degreeOut (F : Finset (Finset α)) (x y : α) :
    degree F y = degreeIn F x y + degreeOut F x y := by
  unfold degree degreeIn degreeOut
  rw [← Finset.card_union_of_disjoint (disjoint_neighborIn_neighborOut F x y),
    neighborIn_union_neighborOut]

theorem degreeIn_le_degree (F : Finset (Finset α)) (x y : α) :
    degreeIn F x y ≤ degree F x :=
  Finset.card_le_card (neighborIn_subset_neighbor F x y)

theorem card_neighbor_sdiff_eq (F : Finset (Finset α)) (x y : α) :
    (neighbor F x \ neighbor F y).card + degreeIn F x y = degree F x := by
  unfold degree degreeIn neighborIn
  have h1 : neighbor F x \ neighbor F y ∪ (neighbor F y ∩ neighbor F x) = neighbor F x := by
    rw [Finset.inter_comm, Finset.sdiff_union_inter]
  have h2 : Disjoint (neighbor F x \ neighbor F y) (neighbor F y ∩ neighbor F x) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  rw [← Finset.card_union_of_disjoint h2, h1]

theorem neighborIn_nonempty_of_mem_partner {F : Finset (Finset α)} {x y : α}
    (hy : y ∈ partner F x) : (neighborIn F x y).Nonempty := by
  obtain ⟨S, hSF, hxS, hyS⟩ := mem_partner.mp hy
  exact ⟨S, mem_neighborIn.mpr ⟨hSF, hxS, hyS⟩⟩

theorem neighbor_erase_eq (F : Finset (Finset α)) (S : Finset α) (x : α) :
    neighbor (F.erase S) x = (neighbor F x).erase S := by
  ext T
  simp only [mem_neighbor, Finset.mem_erase]
  tauto

theorem degree_erase_ge (F : Finset (Finset α)) (S : Finset α) (x : α) :
    degree F x - 1 ≤ degree (F.erase S) x := by
  unfold degree
  rw [neighbor_erase_eq]
  exact Finset.pred_card_le_card_erase

theorem degree_erase_of_mem {F : Finset (Finset α)} {S : Finset α} {x : α}
    (hSF : S ∈ F) (hxS : x ∈ S) :
    degree (F.erase S) x = degree F x - 1 := by
  unfold degree
  rw [neighbor_erase_eq, Finset.card_erase_of_mem (mem_neighbor.mpr ⟨hSF, hxS⟩)]

/-! ### Properties of `removeSetFamily` -/

theorem mem_removeSetFamily {F : Finset (Finset α)} {S T : Finset α} :
    T ∈ removeSetFamily F S ↔ T ∈ F ∧ Disjoint S T := by
  simp only [removeSetFamily, Finset.mem_sdiff, Finset.mem_biUnion, mem_neighbor, not_exists,
    not_and, Finset.disjoint_left]
  constructor
  · rintro ⟨hTF, hdisj⟩
    exact ⟨hTF, fun u huS huT => hdisj u huS hTF huT⟩
  · rintro ⟨hTF, hdisj⟩
    exact ⟨hTF, fun u huS _ huT => hdisj huS huT⟩

theorem removeSetFamily_eq_filter_disjoint (F : Finset (Finset α)) (S : Finset α) :
    removeSetFamily F S = F.filter (Disjoint S) := by
  ext T
  rw [mem_removeSetFamily, Finset.mem_filter]

theorem removeSetFamily_subset (F : Finset (Finset α)) (S : Finset α) :
    removeSetFamily F S ⊆ F :=
  Finset.sdiff_subset

theorem removeSetFamily_subset_ground {X : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ T ∈ F, T ⊆ X) (S : Finset α) :
    ∀ T ∈ removeSetFamily F S, T ⊆ X \ S := by
  intro T hT u huT
  obtain ⟨hTF, hdisj⟩ := mem_removeSetFamily.mp hT
  exact Finset.mem_sdiff.mpr ⟨hsub T hTF huT, fun huS => Finset.disjoint_left.mp hdisj huS huT⟩

theorem removeSetFamily_union (F : Finset (Finset α)) (S₁ S₂ : Finset α) :
    removeSetFamily F (S₁ ∪ S₂) = removeSetFamily (removeSetFamily F S₁) S₂ := by
  ext T
  simp only [mem_removeSetFamily, Finset.disjoint_union_left]
  tauto

theorem removeSetFamily_subset_sdiff_neighbor {F : Finset (Finset α)} {S : Finset α} {u : α}
    (hu : u ∈ S) :
    removeSetFamily F S ⊆ F \ neighbor F u := by
  intro T hT
  obtain ⟨hTF, hdisj⟩ := mem_removeSetFamily.mp hT
  exact Finset.mem_sdiff.mpr ⟨hTF, fun hN =>
    Finset.disjoint_left.mp hdisj hu (mem_neighbor.mp hN).2⟩

theorem card_removeSetFamily_add_le {F : Finset (Finset α)} {S : Finset α}
    {R : Finset (Finset α)} (hRF : R ⊆ F) (hdisj : Disjoint R (removeSetFamily F S)) :
    (removeSetFamily F S).card + R.card ≤ F.card := by
  rw [← Finset.card_union_of_disjoint hdisj.symm]
  exact Finset.card_le_card (Finset.union_subset (removeSetFamily_subset F S) hRF)

theorem card_removeSetFamily_lt_of_mem_nonempty {F : Finset (Finset α)} {S : Finset α}
    (hSF : S ∈ F) (hne : S.Nonempty) :
    (removeSetFamily F S).card < F.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨removeSetFamily_subset F S, ?_⟩)
  intro heq
  have hS : S ∈ removeSetFamily F S := heq.symm ▸ hSF
  obtain ⟨-, hdisj⟩ := mem_removeSetFamily.mp hS
  obtain ⟨x, hx⟩ := hne
  exact Finset.disjoint_left.mp hdisj hx hx

theorem neighbor_removeSetFamily_subset {F : Finset (Finset α)} {S : Finset α} {y : α} :
    neighbor (removeSetFamily F S) y ⊆ neighbor F y := by
  intro T hT
  rw [mem_neighbor] at hT ⊢
  exact ⟨(mem_removeSetFamily.mp hT.1).1, hT.2⟩

/-- Including a subset `S ∈ F` (with `S ⊆ X`) establishes a bijective correspondence between
mutually exclusive set covers of `(X, F)` containing `S` and mutually exclusive set covers of
`(X \ S, removeSetFamily F S)` not containing `S`. -/
theorem isMutuallyExclusiveCover_insert_iff {X : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ T ∈ F, T ⊆ X) {S : Finset α} (hSF : S ∈ F)
    {C : Finset (Finset α)} (hSC : S ∉ C) :
    IsMutuallyExclusiveCover X F (insert S C) ↔
      IsMutuallyExclusiveCover (X \ S) (removeSetFamily F S) C := by
  constructor
  · rintro ⟨hCF, hcov, hpd⟩
    have hdisjS : ∀ T ∈ C, Disjoint S T := by
      intro T hTC
      have hne : S ≠ T := fun h => hSC (h ▸ hTC)
      exact hpd (Finset.mem_insert_self S C) (Finset.mem_insert_of_mem hTC) hne
    refine ⟨?_, ?_, ?_⟩
    · intro T hTC
      exact mem_removeSetFamily.mpr
        ⟨hCF (Finset.mem_insert_of_mem hTC), hdisjS T hTC⟩
    · ext u
      rw [Finset.mem_sdiff, ← hcov, Finset.biUnion_insert, Finset.mem_union]
      simp only [id_eq]
      constructor
      · intro hu
        obtain ⟨T, hTC, huT⟩ := Finset.mem_biUnion.mp hu
        exact ⟨Or.inr hu, fun huS => Finset.disjoint_left.mp (hdisjS T hTC) huS huT⟩
      · rintro ⟨huS | huC, hnuS⟩
        · exact absurd huS hnuS
        · exact huC
    · exact hpd.subset (Finset.coe_subset.mpr (Finset.subset_insert S C))
  · rintro ⟨hCF, hcov, hpd⟩
    have hSX : S ⊆ X := hsub S hSF
    have hdisjS : ∀ T ∈ C, Disjoint S T := fun T hTC => (mem_removeSetFamily.mp (hCF hTC)).2
    refine ⟨Finset.insert_subset hSF (hCF.trans (removeSetFamily_subset F S)), ?_, ?_⟩
    · rw [Finset.biUnion_insert, id_eq, hcov, Finset.union_sdiff_of_subset hSX]
    · rw [Finset.coe_insert]
      exact hpd.insert fun T hTC _ => hdisjS T hTC

/-- Covers of `(X, F)` containing `S ∈ F` correspond via `erase S` to covers of
`(X \ S, removeSetFamily F S)`. -/
theorem isMutuallyExclusiveCover_erase_of_mem {X : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ T ∈ F, T ⊆ X) {S : Finset α}
    {C : Finset (Finset α)} (hC : IsMutuallyExclusiveCover X F C) (hSC : S ∈ C) :
    IsMutuallyExclusiveCover (X \ S) (removeSetFamily F S) (C.erase S) := by
  have hSF : S ∈ F := hC.1 hSC
  have hins : insert S (C.erase S) = C := Finset.insert_erase hSC
  exact (isMutuallyExclusiveCover_insert_iff hsub hSF (Finset.notMem_erase S C)).mp
    (hins.symm ▸ hC)

/-- A cover of `(X, F)` disjoint from `R` is a cover of `(X, F \ R)`. -/
theorem isMutuallyExclusiveCover_sdiff_iff {X : Finset α} {F R C : Finset (Finset α)} :
    IsMutuallyExclusiveCover X (F \ R) C ↔
      IsMutuallyExclusiveCover X F C ∧ Disjoint C R := by
  constructor
  · rintro ⟨hsub, hcov, hpd⟩
    refine ⟨⟨hsub.trans Finset.sdiff_subset, hcov, hpd⟩, ?_⟩
    rw [Finset.disjoint_left]
    intro S hSC hSR
    exact (Finset.mem_sdiff.mp (hsub hSC)).2 hSR
  · rintro ⟨⟨hsub, hcov, hpd⟩, hdisj⟩
    refine ⟨?_, hcov, hpd⟩
    intro S hSC
    exact Finset.mem_sdiff.mpr ⟨hsub hSC, Finset.disjoint_left.mp hdisj hSC⟩

end Combinatorial

/-! ### Complexity-theoretic decision problems (`Cslib.Complexity`) -/

section ComplexityProblems

/-- Framed encoding of a Maximum Set Packing decision instance `(S, k)`. -/
abbrev encMaxSetPacking : List (List ℕ) × ℕ ↪ List Bool :=
  encPair encNatSetList encNat

/-- A selection of indices `P` in `S` is a **set packing** when distinct selected sets are
pairwise disjoint. -/
@[expose] def IsSetPackingIdx (S : List (List ℕ)) (P : Finset (Fin S.length)) : Prop :=
  (P : Set (Fin S.length)).Pairwise fun i j => ∀ u, u ∈ S[i] → u ∉ S[j]

theorem isSetPackingIdx_empty (S : List (List ℕ)) : IsSetPackingIdx S ∅ := by
  simp [IsSetPackingIdx]

/-- **Maximum Set Packing** (decision version): pairs `(S, k)` admitting at least `k` pairwise
disjoint sets in `S` (`arXiv:1302.5820`, Section 2). -/
@[expose] def MaximumSetPacking : Set (List (List ℕ) × ℕ) :=
  {p | ∃ P : Finset (Fin p.1.length), IsSetPackingIdx p.1 P ∧ p.2 ≤ P.card}

theorem mem_MaximumSetPacking_iff {S : List (List ℕ)} {k : ℕ} :
    (S, k) ∈ MaximumSetPacking ↔
      ∃ P : Finset (Fin S.length), IsSetPackingIdx S P ∧ k ≤ P.card :=
  Iff.rfl

/-- A selection of indices `C` in a `SetSystem` is a **mutually exclusive set cover** when every
selected set lies in `S.ground`, every element of `S.ground` is covered, and distinct selected
sets are pairwise disjoint (`arXiv:1302.5820`, Section 2). -/
@[expose] def IsSetSystemMESC (S : SetSystem) (C : Finset (Fin S.sets.length)) : Prop :=
  S.IsCover C ∧ (∀ i ∈ C, ∀ u ∈ S.sets[i], u ∈ S.ground) ∧
    (C : Set (Fin S.sets.length)).Pairwise fun i j => ∀ u, u ∈ S.sets[i] → u ∉ S.sets[j]

/-- **Mutually Exclusive Set Cover** (decision version): pairs `(S, k)` admitting a mutually
exclusive set cover of `S` using at most `k` subsets (`arXiv:1302.5820`, Section 2). -/
@[expose] def MutuallyExclusiveSetCover : Set (SetSystem × ℕ) :=
  {p | ∃ C : Finset (Fin p.1.sets.length), IsSetSystemMESC p.1 C ∧ C.card ≤ p.2}

theorem mem_MutuallyExclusiveSetCover_iff {S : SetSystem} {k : ℕ} :
    (S, k) ∈ MutuallyExclusiveSetCover ↔
      ∃ C : Finset (Fin S.sets.length), IsSetSystemMESC S C ∧ C.card ≤ k :=
  Iff.rfl

/-- A selection of indices `C` in a `WeightedSetSystem` is a **mutually exclusive set cover**
when every selected set lies in `W.ground`, every element of `W.ground` is covered, and distinct
selected sets are pairwise disjoint (`arXiv:1302.5820`, Section 2). -/
@[expose] def IsWeightedSetSystemMESC (W : WeightedSetSystem)
    (C : Finset (Fin W.sets.length)) : Prop :=
  W.IsCover C ∧ (∀ i ∈ C, ∀ u ∈ W.sets[i].elements, u ∈ W.ground) ∧
    (C : Set (Fin W.sets.length)).Pairwise fun i j =>
      ∀ u, u ∈ W.sets[i].elements → u ∉ W.sets[j].elements

/-- **Weighted Mutually Exclusive Set Cover** (decision version): pairs `(W, k)` admitting a
mutually exclusive set cover of `W` with total weight at most `k`
(`arXiv:1302.5820`, Section 2). -/
@[expose] def WeightedMutuallyExclusiveSetCover : Set (WeightedSetSystem × ℕ) :=
  {p | ∃ C : Finset (Fin p.1.sets.length), IsWeightedSetSystemMESC p.1 C ∧
    p.1.coverWeight C ≤ p.2}

theorem mem_WeightedMutuallyExclusiveSetCover_iff {W : WeightedSetSystem} {k : ℕ} :
    (W, k) ∈ WeightedMutuallyExclusiveSetCover ↔
      ∃ C : Finset (Fin W.sets.length), IsWeightedSetSystemMESC W C ∧ W.coverWeight C ≤ k :=
  Iff.rfl

/-- A selection `C` is a **minimum-weight mutually exclusive set cover** of `W`. -/
@[expose] def IsMinWeightSetSystemMESC (W : WeightedSetSystem)
    (C : Finset (Fin W.sets.length)) : Prop :=
  IsWeightedSetSystemMESC W C ∧
    ∀ C', IsWeightedSetSystemMESC W C' → W.coverWeight C ≤ W.coverWeight C'

end ComplexityProblems

end Papers.arxiv_1302_5820
