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

public import Papers.arxiv_1302_5820.Defs
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Optimization Reduction from Maximum Set Packing (Section 2)

Formalizes the exact combinatorial reduction in the proof of Theorem 2.1
(`arXiv:1302.5820`, `main.tex:191-240`): given a finite set packing instance
$\mathcal{S} = \{S_1, \dots, S_m\}$ with nonempty ground union $X' = \bigcup_{i=1}^m S_i$ of size
$n \ge 1$, constructs the Mutually Exclusive Set Cover instance $(X, \mathcal{F})$ with
$X = X' \sqcup \bigsqcup_{A \in \mathcal{S}} T_A$ ($|T_A| = n + 1$) and
$\mathcal{F} = \mathcal{F}' \cup \mathcal{F}'' \cup \mathcal{F}'''$, proves the exact cover
cardinality formula $|\mathcal{P}| = k + (m - k)(n + 1) + n_1$ (`main.tex:233`), and shows that
every minimum-cardinality mutually exclusive set cover of $(X, \mathcal{F})$ extracts a maximum
set packing of $\mathcal{S}$.

## Main definitions

* `Papers.arxiv_1302_5820.LuElem`, `Papers.arxiv_1302_5820.luGround`,
  `Papers.arxiv_1302_5820.luF1`, `Papers.arxiv_1302_5820.luF2`,
  `Papers.arxiv_1302_5820.luF3`, `Papers.arxiv_1302_5820.luFamily`: Lu and Lu's gadget.
* `Papers.arxiv_1302_5820.luExtractPacking`, `Papers.arxiv_1302_5820.luCoverOfPacking`:
  correspondence between mutually exclusive set covers and set packings.

## Main results

* `Papers.arxiv_1302_5820.isSetPacking_luExtractPacking`: covers extract valid set packings.
* `Papers.arxiv_1302_5820.card_eq_of_luReduction`: exact cover cardinality identity
  (`main.tex:233`).
* `Papers.arxiv_1302_5820.isMutuallyExclusiveCover_luCoverOfPacking`: every set packing induces
  a mutually exclusive set cover with the exact cardinality formula (`main.tex:235`).
* `Papers.arxiv_1302_5820.luReduction_isMaxSetPacking`: minimum-cardinality mutually exclusive
  set covers extract maximum set packings (`main.tex:205-240`).
-/

public section

namespace Papers.arxiv_1302_5820

section CombinatorialReduction

variable {α : Type*} [DecidableEq α]

/-- Ground element type for Lu and Lu's reduction from Maximum Set Packing on `S`:
elements `Sum.inl x` come from $X' = \bigcup \mathcal{S}$, while `Sum.inr (A, j)` represents
the dummy element $t_{A, j} \in T_A$ for $A \in \mathcal{S}$ and $j < n + 1$. -/
abbrev LuElem (α : Type*) (n : ℕ) := α ⊕ (Finset α × Fin (n + 1))

/-- Ground set $X = X' \cup \bigcup_{A \in \mathcal{S}} T_A$ (`main.tex:196-197`). -/
@[expose] def luGround (S : Finset (Finset α)) :
    Finset (LuElem α (S.biUnion id).card) :=
  (S.biUnion id).image Sum.inl ∪ (S ×ˢ (Finset.univ : Finset (Fin _))).image Sum.inr

/-- Singleton family $\mathcal{F}' = \{\{x\} \mid x \in X'\}$ (`main.tex:200`). -/
@[expose] def luF1 (S : Finset (Finset α)) :
    Finset (Finset (LuElem α (S.biUnion id).card)) :=
  (S.biUnion id).image fun x => {Sum.inl x}

/-- Combined subset $A \cup T_A$ in $\mathcal{F}''$ (`main.tex:200-201`). -/
@[expose] def luPairSet (S : Finset (Finset α)) (A : Finset α) :
    Finset (LuElem α (S.biUnion id).card) :=
  A.image Sum.inl ∪ (Finset.univ : Finset (Fin _)).image fun j => Sum.inr (A, j)

/-- Paired family $\mathcal{F}'' = \{A \cup T_A \mid A \in \mathcal{S}\}$ (`main.tex:200-201`). -/
@[expose] def luF2 (S : Finset (Finset α)) :
    Finset (Finset (LuElem α (S.biUnion id).card)) :=
  S.image (luPairSet S)

/-- Dummy singleton family $\mathcal{F}''' = \{\{t_{A, j}\} \mid A \in \mathcal{S}, j \le n\}$
(`main.tex:202-203`). -/
@[expose] def luF3 (S : Finset (Finset α)) :
    Finset (Finset (LuElem α (S.biUnion id).card)) :=
  (S ×ˢ (Finset.univ : Finset (Fin _))).image fun p => {Sum.inr p}

/-- Combined subset family $\mathcal{F} = \mathcal{F}' \cup \mathcal{F}'' \cup \mathcal{F}'''$
(`main.tex:199`). -/
@[expose] def luFamily (S : Finset (Finset α)) :
    Finset (Finset (LuElem α (S.biUnion id).card)) :=
  luF1 S ∪ luF2 S ∪ luF3 S

/-- Set packing extracted from a mutually exclusive set cover `C` via `C ∩ luF2 S`
(`main.tex:207-209`). -/
@[expose] def luExtractPacking (S : Finset (Finset α))
    (C : Finset (Finset (LuElem α (S.biUnion id).card))) : Finset (Finset α) :=
  S.filter fun A => luPairSet S A ∈ C

/-- Canonical mutually exclusive set cover induced by a set packing `Q ⊆ S` (`main.tex:223-226`). -/
@[expose] def luCoverOfPacking (S Q : Finset (Finset α)) :
    Finset (Finset (LuElem α (S.biUnion id).card)) :=
  (Q.image (luPairSet S)) ∪
    (((S \ Q) ×ˢ (Finset.univ : Finset (Fin _))).image fun p => {Sum.inr p}) ∪
    ((S.biUnion id \ Q.biUnion id).image fun x => {Sum.inl x})

private theorem luPairSet_injective (S : Finset (Finset α)) :
    Function.Injective (luPairSet S) := by
  intro A B h
  have hmem : Sum.inr (A, (0 : Fin ((S.biUnion id).card + 1))) ∈ luPairSet S B := by
    rw [← h]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
  rw [luPairSet, Finset.mem_union] at hmem
  rcases hmem with hL | hR
  · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hL
    exact nomatch hEq
  · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR
    cases hEq
    rfl

private theorem card_luPairSet_ge (S : Finset (Finset α)) (A : Finset α) :
    (S.biUnion id).card + 1 ≤ (luPairSet S A).card := by
  have hsub : ((Finset.univ : Finset (Fin ((S.biUnion id).card + 1))).image
      fun j => (Sum.inr (A, j) : LuElem α _)) ⊆ luPairSet S A :=
    Finset.subset_union_right
  calc (S.biUnion id).card + 1
      = (Finset.univ : Finset (Fin ((S.biUnion id).card + 1))).card := by simp
    _ = ((Finset.univ : Finset (Fin ((S.biUnion id).card + 1))).image
          fun j => (Sum.inr (A, j) : LuElem α _)).card := by
        rw [Finset.card_image_of_injective]
        intro j₁ j₂ h; cases h; rfl
    _ ≤ (luPairSet S A).card := Finset.card_le_card hsub

private theorem luPairSet_ne_singleton {S : Finset (Finset α)} (hne : (S.biUnion id).Nonempty)
    (A : Finset α) (e : LuElem α (S.biUnion id).card) :
    luPairSet S A ≠ {e} := by
  intro h
  have hcard := card_luPairSet_ge S A
  rw [h, Finset.card_singleton] at hcard
  have hpos : 0 < (S.biUnion id).card := Finset.card_pos.mpr hne
  omega

/-- Extracting the $\mathcal{F}''$-members from any mutually exclusive set cover yields a valid
set packing (`main.tex:217-218`). -/
theorem isSetPacking_luExtractPacking {S : Finset (Finset α)}
    {C : Finset (Finset (LuElem α (S.biUnion id).card))}
    (hC : IsMutuallyExclusiveCover (luGround S) (luFamily S) C) :
    IsSetPacking S (luExtractPacking S C) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro A hA B hB hAB
  rw [Finset.mem_coe, luExtractPacking, Finset.mem_filter] at hA hB
  have hne : luPairSet S A ≠ luPairSet S B := fun h => hAB (luPairSet_injective S h)
  have hdisj : Disjoint (luPairSet S A) (luPairSet S B) := hC.2.2 hA.2 hB.2 hne
  change Disjoint A B
  rw [Finset.disjoint_left] at hdisj ⊢
  intro x hxA hxB
  exact hdisj (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxA))
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxB))

/-- Exact cover cardinality identity (`main.tex:233`): for any mutually exclusive set cover `C` of
`(luGround S, luFamily S)` when $X' = \bigcup \mathcal{S} \neq \emptyset$,
$$|C| = k + (m - k)(n + 1) + n_1,$$
where $k = |\mathrm{luExtractPacking}\ S\ C|$, $m = |S|$, $n = |X'|$, and
$n_1 = |X' \setminus \bigcup \mathrm{luExtractPacking}\ S\ C|$. -/
theorem card_eq_of_luReduction {S : Finset (Finset α)} (hne : (S.biUnion id).Nonempty)
    {C : Finset (Finset (LuElem α (S.biUnion id).card))}
    (hC : IsMutuallyExclusiveCover (luGround S) (luFamily S) C) :
    C.card = (luExtractPacking S C).card +
      (S.card - (luExtractPacking S C).card) * ((S.biUnion id).card + 1) +
      (S.biUnion id \ (luExtractPacking S C).biUnion id).card := by
  set Q := luExtractPacking S C
  have hQS : Q ⊆ S := Finset.filter_subset _ _
  have hC_eq : C = luCoverOfPacking S Q := by
    ext U
    constructor
    · intro hUC
      have hUF : U ∈ luFamily S := hC.1 hUC
      simp only [luFamily, Finset.mem_union] at hUF
      rcases hUF with (hU1 | hU2) | hU3
      · obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hU1
        refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨x, Finset.mem_sdiff.mpr ⟨hxX, ?_⟩, rfl⟩)
        intro hxQ
        obtain ⟨A, hAQ, hxA⟩ := Finset.mem_biUnion.mp hxQ
        have hAC : luPairSet S A ∈ C := (Finset.mem_filter.mp hAQ).2
        have hne' : ({Sum.inl x} : Finset _) ≠ luPairSet S A :=
          (luPairSet_ne_singleton hne A _).symm
        exact Finset.disjoint_left.mp (hC.2.2 hUC hAC hne')
          (Finset.mem_singleton_self _) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxA))
      · obtain ⟨A, hAS, rfl⟩ := Finset.mem_image.mp hU2
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAS, hUC⟩, rfl⟩))
      · obtain ⟨⟨A, j⟩, hmem, rfl⟩ := Finset.mem_image.mp hU3
        have hAS : A ∈ S := (Finset.mem_product.mp hmem).1
        refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(A, j), Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hAS, ?_⟩,
            Finset.mem_univ _⟩, rfl⟩))
        intro hAQ
        have hAC : luPairSet S A ∈ C := (Finset.mem_filter.mp hAQ).2
        have hne' : ({Sum.inr (A, j)} : Finset _) ≠ luPairSet S A :=
          (luPairSet_ne_singleton hne A _).symm
        exact Finset.disjoint_left.mp (hC.2.2 hUC hAC hne')
          (Finset.mem_singleton_self _)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    · intro hU
      simp only [luCoverOfPacking, Finset.mem_union] at hU
      rcases hU with (hU2 | hU3) | hU1
      · obtain ⟨A, hAQ, rfl⟩ := Finset.mem_image.mp hU2
        exact (Finset.mem_filter.mp hAQ).2
      · obtain ⟨⟨A, j⟩, hmem, rfl⟩ := Finset.mem_image.mp hU3
        have hAS : A ∈ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hmem).1).1
        have hAnQ : A ∉ Q := (Finset.mem_sdiff.mp (Finset.mem_product.mp hmem).1).2
        have hground : Sum.inr (A, j) ∈ luGround S :=
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(A, j),
            Finset.mem_product.mpr ⟨hAS, Finset.mem_univ _⟩, rfl⟩)
        obtain ⟨V, ⟨hVC, hmemV⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hground
        have hVF : V ∈ luFamily S := hC.1 hVC
        simp only [luFamily, Finset.mem_union] at hVF
        rcases hVF with (hV1 | hV2) | hV3
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hV1
          simp at hmemV
        · obtain ⟨B, hBS, rfl⟩ := Finset.mem_image.mp hV2
          rw [luPairSet, Finset.mem_union] at hmemV
          rcases hmemV with hL | hR
          · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hL; exact nomatch hEq
          · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR
            cases hEq
            exact absurd (Finset.mem_filter.mpr ⟨hBS, hVC⟩) hAnQ
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hV3
          rw [Finset.mem_singleton] at hmemV
          cases hmemV
          exact hVC
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU1
        have hxX : x ∈ S.biUnion id := (Finset.mem_sdiff.mp hx).1
        have hxnQ : x ∉ Q.biUnion id := (Finset.mem_sdiff.mp hx).2
        have hground : Sum.inl x ∈ luGround S :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxX)
        obtain ⟨V, ⟨hVC, hmemV⟩, -⟩ := existsUnique_mem_of_isMutuallyExclusiveCover hC hground
        have hVF : V ∈ luFamily S := hC.1 hVC
        simp only [luFamily, Finset.mem_union] at hVF
        rcases hVF with (hV1 | hV2) | hV3
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hV1
          rw [Finset.mem_singleton] at hmemV
          cases hmemV
          exact hVC
        · obtain ⟨B, hBS, rfl⟩ := Finset.mem_image.mp hV2
          rw [luPairSet, Finset.mem_union] at hmemV
          rcases hmemV with hL | hR
          · obtain ⟨y, hyB, hEq⟩ := Finset.mem_image.mp hL
            cases hEq
            exact absurd (Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hBS, hVC⟩, hyB⟩) hxnQ
          · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR; exact nomatch hEq
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hV3
          simp at hmemV
  rw [hC_eq, luCoverOfPacking]
  have hd12 : Disjoint (Q.image (luPairSet S))
      (((S \ Q) ×ˢ (Finset.univ : Finset (Fin _))).image fun p => {Sum.inr p}) := by
    rw [Finset.disjoint_left]
    intro U h1 h2
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p, _, hEq⟩ := Finset.mem_image.mp h2
    exact luPairSet_ne_singleton hne A (Sum.inr p) hEq.symm
  have hd123 : Disjoint (Q.image (luPairSet S) ∪
      (((S \ Q) ×ˢ (Finset.univ : Finset (Fin _))).image fun p => {Sum.inr p}))
      ((S.biUnion id \ Q.biUnion id).image fun x => {Sum.inl x}) := by
    rw [Finset.disjoint_left]
    intro U h1 h2
    obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp h2
    rw [Finset.mem_union] at h1
    rcases h1 with hA | hB
    · obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hA
      exact luPairSet_ne_singleton hne A (Sum.inl x) hEq.symm
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hB
      have : Sum.inr p ∈ ({Sum.inl x} : Finset (LuElem α (S.biUnion id).card)) :=
        hEq ▸ Finset.mem_singleton_self _
      simp at this
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hc1 : (Q.image (luPairSet S)).card = Q.card :=
    Finset.card_image_of_injective _ (luPairSet_injective S)
  have hc2 : (((S \ Q) ×ˢ (Finset.univ : Finset (Fin ((S.biUnion id).card + 1)))).image
      fun p => ({Sum.inr p} : Finset (LuElem α (S.biUnion id).card))).card =
      (S.card - Q.card) * ((S.biUnion id).card + 1) := by
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_sdiff_of_subset hQS,
      Finset.card_univ, Fintype.card_fin]
    intro p₁ p₂ h
    dsimp only at h
    exact Sum.inr.inj (Finset.singleton_injective h)
  have hc3 : ((S.biUnion id \ Q.biUnion id).image
      fun x => ({Sum.inl x} : Finset (LuElem α (S.biUnion id).card))).card =
      (S.biUnion id \ Q.biUnion id).card := by
    rw [Finset.card_image_of_injective]
    intro x₁ x₂ h
    dsimp only at h
    exact Sum.inl.inj (Finset.singleton_injective h)
  rw [hc1, hc2, hc3]

/-- Every set packing `Q ⊆ S` induces a valid mutually exclusive set cover `luCoverOfPacking S Q`
of `(luGround S, luFamily S)` with exact cardinality
`Q.card + (S.card - Q.card) * (n + 1) + (X' \ ⋃ Q).card` (`main.tex:223-235`). -/
theorem isMutuallyExclusiveCover_luCoverOfPacking {S Q : Finset (Finset α)}
    (hne : (S.biUnion id).Nonempty) (hQ : IsSetPacking S Q) :
    IsMutuallyExclusiveCover (luGround S) (luFamily S) (luCoverOfPacking S Q) ∧
      (luCoverOfPacking S Q).card = Q.card +
        (S.card - Q.card) * ((S.biUnion id).card + 1) +
        (S.biUnion id \ Q.biUnion id).card := by
  have hcov : IsMutuallyExclusiveCover (luGround S) (luFamily S) (luCoverOfPacking S Q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro U hU
      simp only [luCoverOfPacking, luFamily, Finset.mem_union] at hU ⊢
      rcases hU with (h2 | h3) | h1
      · obtain ⟨A, hAQ, rfl⟩ := Finset.mem_image.mp h2
        exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (hQ.1 hAQ)))
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h3
        exact Or.inr (Finset.mem_image.mpr ⟨p,
          Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).1,
            Finset.mem_univ _⟩, rfl⟩)
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
        exact Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hx).1))
    · ext e
      simp only [Finset.mem_biUnion, id_eq, luCoverOfPacking, luGround, Finset.mem_union]
      constructor
      · rintro ⟨U, (h2 | h3) | h1, heU⟩
        · obtain ⟨A, hAQ, rfl⟩ := Finset.mem_image.mp h2
          rw [luPairSet, Finset.mem_union] at heU
          rcases heU with hL | hR
          · obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hL
            exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨A, hQ.1 hAQ, hxA⟩))
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
            exact Or.inr (Finset.mem_image.mpr ⟨(A, j),
              Finset.mem_product.mpr ⟨hQ.1 hAQ, Finset.mem_univ _⟩, rfl⟩)
        · obtain ⟨⟨A, j⟩, hp, rfl⟩ := Finset.mem_image.mp h3
          rw [Finset.mem_singleton] at heU
          subst heU
          exact Or.inr (Finset.mem_image.mpr ⟨(A, j),
            Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).1,
              Finset.mem_univ _⟩, rfl⟩)
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          rw [Finset.mem_singleton] at heU
          subst heU
          exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hx).1)
      · rintro (hL | hR)
        · obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hL
          by_cases hxQ : x ∈ Q.biUnion id
          · obtain ⟨A, hAQ, hxA⟩ := Finset.mem_biUnion.mp hxQ
            exact ⟨luPairSet S A, Or.inl (Or.inl (Finset.mem_image_of_mem _ hAQ)),
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxA)⟩
          · exact ⟨{Sum.inl x}, Or.inr (Finset.mem_image_of_mem _
              (Finset.mem_sdiff.mpr ⟨hxX, hxQ⟩)), Finset.mem_singleton_self _⟩
        · obtain ⟨⟨A, j⟩, hp, rfl⟩ := Finset.mem_image.mp hR
          have hAS : A ∈ S := (Finset.mem_product.mp hp).1
          by_cases hAQ : A ∈ Q
          · exact ⟨luPairSet S A, Or.inl (Or.inl (Finset.mem_image_of_mem _ hAQ)),
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩
          · exact ⟨{Sum.inr (A, j)}, Or.inl (Or.inr (Finset.mem_image.mpr ⟨(A, j),
              Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hAS, hAQ⟩, Finset.mem_univ _⟩, rfl⟩)),
              Finset.mem_singleton_self _⟩
    · intro U hU V hV hUV
      rw [Finset.mem_coe, luCoverOfPacking, Finset.mem_union, Finset.mem_union] at hU hV
      change Disjoint U V
      rw [Finset.disjoint_left]
      intro e heU heV
      rcases hU with (hU2 | hU3) | hU1 <;> rcases hV with (hV2 | hV3) | hV1
      · obtain ⟨A, hAQ, rfl⟩ := Finset.mem_image.mp hU2
        obtain ⟨B, hBQ, rfl⟩ := Finset.mem_image.mp hV2
        have hAB : A ≠ B := fun h => hUV (congrArg (luPairSet S) h)
        rw [luPairSet, Finset.mem_union] at heU heV
        rcases heU with h1 | h1 <;> rcases heV with h2 | h2
        · obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨y, hyB, hEq⟩ := Finset.mem_image.mp h2
          cases hEq
          exact Finset.disjoint_left.mp (hQ.2 hAQ hBQ hAB) hxA hyB
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2; exact nomatch hEq
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2; exact nomatch hEq
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
          cases hEq; exact hAB rfl
      · obtain ⟨A, hAQ, rfl⟩ := Finset.mem_image.mp hU2
        obtain ⟨⟨B, j⟩, hp, rfl⟩ := Finset.mem_image.mp hV3
        rw [Finset.mem_singleton] at heV; subst heV
        rw [luPairSet, Finset.mem_union] at heU
        rcases heU with hL | hR
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hL; exact nomatch hEq
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR
          cases hEq
          exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).2 hAQ
      · obtain ⟨A, hAQ, rfl⟩ := Finset.mem_image.mp hU2
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hV1
        rw [Finset.mem_singleton] at heV; subst heV
        rw [luPairSet, Finset.mem_union] at heU
        rcases heU with hL | hR
        · obtain ⟨y, hyA, hEq⟩ := Finset.mem_image.mp hL
          cases hEq
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨A, hAQ, hyA⟩)
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR; exact nomatch hEq
      · obtain ⟨⟨B, j⟩, hp, rfl⟩ := Finset.mem_image.mp hU3
        obtain ⟨A, hAQ, rfl⟩ := Finset.mem_image.mp hV2
        rw [Finset.mem_singleton] at heU; subst heU
        rw [luPairSet, Finset.mem_union] at heV
        rcases heV with hL | hR
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hL; exact nomatch hEq
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR
          cases hEq
          exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).2 hAQ
      · obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hU3
        obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hV3
        rw [Finset.mem_singleton] at heU heV
        rw [← heU, heV] at hUV
        exact hUV rfl
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hU3
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hV1
        rw [Finset.mem_singleton] at heU heV
        rw [heU] at heV; exact nomatch heV
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hU1
        obtain ⟨A, hAQ, rfl⟩ := Finset.mem_image.mp hV2
        rw [Finset.mem_singleton] at heU; subst heU
        rw [luPairSet, Finset.mem_union] at heV
        rcases heV with hL | hR
        · obtain ⟨y, hyA, hEq⟩ := Finset.mem_image.mp hL
          cases hEq
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨A, hAQ, hyA⟩)
        · obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hR; exact nomatch hEq
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hU1
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hV3
        rw [Finset.mem_singleton] at heU heV
        rw [heU] at heV; exact nomatch heV
      · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hU1
        obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hV1
        rw [Finset.mem_singleton] at heU heV
        rw [← heU, heV] at hUV
        exact hUV rfl
  refine ⟨hcov, ?_⟩
  have hQeq : luExtractPacking S (luCoverOfPacking S Q) = Q := by
    ext A
    rw [luExtractPacking, Finset.mem_filter, luCoverOfPacking, Finset.mem_union, Finset.mem_union]
    constructor
    · rintro ⟨_, (h2 | h3) | h1⟩
      · obtain ⟨B, hBQ, hEq⟩ := Finset.mem_image.mp h2
        exact luPairSet_injective S hEq ▸ hBQ
      · obtain ⟨p, _, hEq⟩ := Finset.mem_image.mp h3
        exact absurd hEq.symm (luPairSet_ne_singleton hne A _)
      · obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp h1
        exact absurd hEq.symm (luPairSet_ne_singleton hne A _)
    · intro hAQ
      exact ⟨hQ.1 hAQ, Or.inl (Or.inl (Finset.mem_image_of_mem _ hAQ))⟩
  have hcard := card_eq_of_luReduction hne hcov
  rwa [hQeq] at hcard

/-- **Theorem 2.1 (Combinatorial optimization core, `main.tex:205-240`)**:
For any Maximum Set Packing instance `S` with nonempty ground union $X' = \bigcup \mathcal{S}$,
if `C` is a minimum-cardinality mutually exclusive set cover of `(luGround S, luFamily S)`, then
`luExtractPacking S C` is a maximum set packing of `S`. -/
theorem luReduction_isMaxSetPacking {S : Finset (Finset α)} (hne : (S.biUnion id).Nonempty)
    {C : Finset (Finset (LuElem α (S.biUnion id).card))}
    (hC : IsMutuallyExclusiveCover (luGround S) (luFamily S) C)
    (hmin : ∀ C', IsMutuallyExclusiveCover (luGround S) (luFamily S) C' → C.card ≤ C'.card) :
    IsMaxSetPacking S (luExtractPacking S C) := by
  let Q := luExtractPacking S C
  let n := (S.biUnion id).card
  let m := S.card
  have hn : 1 ≤ n := Finset.card_pos.mpr hne
  refine ⟨isSetPacking_luExtractPacking hC, fun Q' hQ' => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨hC'cov, hC'card⟩ := isMutuallyExclusiveCover_luCoverOfPacking hne hQ'
  have hCcard : C.card = Q.card + (m - Q.card) * (n + 1) + (S.biUnion id \ Q.biUnion id).card :=
    card_eq_of_luReduction hne hC
  have hC'card' : (luCoverOfPacking S Q').card =
      Q'.card + (m - Q'.card) * (n + 1) + (S.biUnion id \ Q'.biUnion id).card := hC'card
  have hle : C.card ≤ (luCoverOfPacking S Q').card := hmin _ hC'cov
  have hlt' : Q.card < Q'.card := hlt
  have hQm : Q.card ≤ m := Finset.card_le_card (Finset.filter_subset _ _)
  have hQ'm : Q'.card ≤ m := Finset.card_le_card hQ'.1
  have hn2_le : (S.biUnion id \ Q'.biUnion id).card ≤ n := Finset.card_le_card Finset.sdiff_subset
  by_cases hQ'1 : Q'.card = 1
  · have hQ0 : Q.card = 0 := by omega
    have hQempty : Q = ∅ := Finset.card_eq_zero.mp hQ0
    have hn1 : (S.biUnion id \ Q.biUnion id).card = n := by
      simp [hQempty, n]
    rw [hCcard, hC'card', hQ0, hQ'1, hn1] at hle
    have hsub1 : (m - 0) * (n + 1) = (m - 1) * (n + 1) + (n + 1) := by
      rw [Nat.sub_zero, ← Nat.succ_mul]
      congr 1; omega
    omega
  · have hQ'ge2 : 2 ≤ Q'.card := by omega
    have hex_nonempty : ∃ A ∈ Q', A.Nonempty := by
      by_contra hall
      push Not at hall
      have hsub : Q' ⊆ {∅} := fun A hA => Finset.mem_singleton.mpr (hall A hA)
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
    obtain ⟨A, hAQ', x, hxA⟩ := hex_nonempty
    have hxX : x ∈ S.biUnion id := Finset.mem_biUnion.mpr ⟨A, hQ'.1 hAQ', hxA⟩
    have hxQ' : x ∈ Q'.biUnion id := Finset.mem_biUnion.mpr ⟨A, hAQ', hxA⟩
    have hn2_lt : (S.biUnion id \ Q'.biUnion id).card < n :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq =>
        (Finset.mem_sdiff.mp (heq ▸ hxX)).2 hxQ'⟩)
    rw [hCcard, hC'card'] at hle
    have hdiff : (m - Q.card) * (n + 1) =
        (m - Q'.card) * (n + 1) + (Q'.card - Q.card) * (n + 1) := by
      have hm_eq : m - Q.card = (m - Q'.card) + (Q'.card - Q.card) := by omega
      rw [hm_eq, Nat.add_mul]
    have hmul : (Q'.card - Q.card) * (n + 1) = (Q'.card - Q.card) * n + (Q'.card - Q.card) := by
      ring
    have hge_n : n ≤ (Q'.card - Q.card) * n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ Q'.card - Q.card by omega)
    omega

end CombinatorialReduction

end Papers.arxiv_1302_5820
