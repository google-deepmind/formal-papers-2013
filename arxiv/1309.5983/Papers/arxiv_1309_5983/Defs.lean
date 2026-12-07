module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad M. A. Alghamdi and Francesco G. Russo,
   "Remarks on the tensor degree of finite groups", arXiv:1309.5983 (v1; Filomat 28 (2014),
   1929-1933), https://arxiv.org/abs/1309.5983 (DOI: 10.2298/FIL1409929A). Original paper
   copyright (c) 2013-2014 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Commutator.RelativeProbability
public import PaperLib.GroupTheory.ExteriorPower.ExteriorCentralizer
public import PaperLib.GroupTheory.ExteriorPower.NonabelianExterior

/-!
# Tensor and Exterior Centers and Relative Tensor and Exterior Degrees

Formalization of the foundational subgroup and degree definitions of Section 1 of
Ahmad M. A. Alghamdi and Francesco G. Russo, *"Remarks on the tensor degree of finite groups"*
(`arXiv:1309.5983v2`, `main.tex`, lines 66–72 and 87–91):

1. **Elementwise centralizers and centers in $G$**:
   `Papers.«arxiv-1309.5983».tensorCentralizerSelf` ($C_G^\otimes(x)$),
   `Papers.«arxiv-1309.5983».tensorCenter` ($Z^\otimes(G) = C_G^\otimes(G) = \bigcap_{x \in G}
   C_G^\otimes(x)$), `Papers.«arxiv-1309.5983».exteriorCentralizerSelf` ($C_G^\wedge(x)$), and
   `Papers.«arxiv-1309.5983».exteriorCenter` ($Z^\wedge(G) = C_G^\wedge(G) = \bigcap_{x \in G}
   C_G^\wedge(x)$), together with the subgroup inclusions $C_G^\otimes(x) \le C_G^\wedge(x) \le
   C_G(x)$ and $Z^\otimes(G) \le Z^\wedge(G) \le Z(G)$.
2. **Relative and absolute tensor degrees**:
   `Papers.«arxiv-1309.5983».relTensorDegree` ($d^\otimes(H, K)$) and
   `Papers.«arxiv-1309.5983».tensorDegree` ($d^\otimes(G) = d^\otimes(G, G)$), together with strict
   positivity, `[0, 1]` bounds, $(H, K)$-swap symmetry, the centralizer-sum formula
   $d^\otimes(H, K) = \frac{1}{|H|\,|K|} \sum_{h \in H} |C_K^\otimes(h)|$, and the characterization
   $d^\otimes(G) = 1 \iff Z^\otimes(G) = G$.
3. **Relative and absolute exterior degrees**:
   `Papers.«arxiv-1309.5983».relExteriorDegree` ($d^\wedge(H, K)$) and
   `Papers.«arxiv-1309.5983».exteriorDegree` ($d^\wedge(G) = d^\wedge(G, G)$), together with strict
   positivity, `[0, 1]` bounds, $(H, K)$-swap symmetry, the centralizer-sum formula
   $d^\wedge(H, K) = \frac{1}{|H|\,|K|} \sum_{h \in H} |C_K^\wedge(h)|$, and the characterization
   $d^\wedge(G) = 1 \iff Z^\wedge(G) = G$.

## Main declarations

* `Papers.«arxiv-1309.5983».tensorCentralizerSelf`,
  `Papers.«arxiv-1309.5983».tensorCentralizerSelf_le_centralizer`,
  `Papers.«arxiv-1309.5983».tensorCenter`, `Papers.«arxiv-1309.5983».tensorCenter_eq_iInf`,
  `Papers.«arxiv-1309.5983».tensorCenter_le_center`.
* `Papers.«arxiv-1309.5983».exteriorCentralizerSelf`,
  `Papers.«arxiv-1309.5983».tensorCentralizerSelf_le_exteriorCentralizerSelf`,
  `Papers.«arxiv-1309.5983».exteriorCentralizerSelf_le_centralizer`,
  `Papers.«arxiv-1309.5983».exteriorCenter`, `Papers.«arxiv-1309.5983».exteriorCenter_eq_iInf`,
  `Papers.«arxiv-1309.5983».tensorCenter_le_exteriorCenter`,
  `Papers.«arxiv-1309.5983».exteriorCenter_le_center`.
* `Papers.«arxiv-1309.5983».relTensorDegree`, `Papers.«arxiv-1309.5983».relTensorDegree_def`,
  `Papers.«arxiv-1309.5983».relTensorDegree_pos`, `Papers.«arxiv-1309.5983».relTensorDegree_le_one`,
  `Papers.«arxiv-1309.5983».relTensorDegree_comm`,
  `Papers.«arxiv-1309.5983».card_mul_relTensorDegree_eq_sum_natCard_tensorCentralizerElem`,
  `Papers.«arxiv-1309.5983».relTensorDegree_eq_sum_natCard_tensorCentralizerElem`,
  `Papers.«arxiv-1309.5983».relTensorDegree_eq_one_iff`,
  `Papers.«arxiv-1309.5983».tensorDegree`, `Papers.«arxiv-1309.5983».tensorDegree_def`,
  `Papers.«arxiv-1309.5983».tensorDegree_eq_one_iff`.
* `Papers.«arxiv-1309.5983».relExteriorDegree`, `Papers.«arxiv-1309.5983».relExteriorDegree_def`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_pos`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_le_one`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_comm`,
  `Papers.«arxiv-1309.5983».card_mul_relExteriorDegree_eq_sum_natCard_exteriorCentralizerElem`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_eq_sum_natCard_exteriorCentralizerElem`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_eq_one_iff`,
  `Papers.«arxiv-1309.5983».exteriorDegree`, `Papers.«arxiv-1309.5983».exteriorDegree_def`,
  `Papers.«arxiv-1309.5983».exteriorDegree_eq_one_iff`.

## Source correspondence

* `main.tex` (`arXiv:1309.5983v2`):
  - Section 1, lines 66–67 (`C_G^\otimes(x)`, `Z^\otimes(G)`):
    `Papers.«arxiv-1309.5983».tensorCentralizerSelf`,
    `Papers.«arxiv-1309.5983».tensorCentralizerSelf_le_centralizer`,
    `Papers.«arxiv-1309.5983».tensorCenter`, `Papers.«arxiv-1309.5983».tensorCenter_eq_iInf`,
    `Papers.«arxiv-1309.5983».tensorCenter_le_center`.
  - Section 1, lines 71–72 (`d^\otimes(H, K)`, `d^\otimes(G)`, `d^\otimes(G) = 1 ↔ Z^\otimes(G) =
    G`): `Papers.«arxiv-1309.5983».relTensorDegree`,
    `Papers.«arxiv-1309.5983».relTensorDegree_eq_sum_natCard_tensorCentralizerElem`,
    `Papers.«arxiv-1309.5983».tensorDegree`, `Papers.«arxiv-1309.5983».tensorDegree_eq_one_iff`.
  - Section 1, lines 87–91 (`C_G^\wedge(x)`, `Z^\wedge(G)`, `d^\wedge(H, K)`, `d^\wedge(G)`,
    `d^\wedge(G) = 1 ↔ G = Z^\wedge(G)`):
    `Papers.«arxiv-1309.5983».exteriorCentralizerSelf`,
    `Papers.«arxiv-1309.5983».exteriorCentralizerSelf_le_centralizer`,
    `Papers.«arxiv-1309.5983».exteriorCenter`, `Papers.«arxiv-1309.5983».exteriorCenter_eq_iInf`,
    `Papers.«arxiv-1309.5983».exteriorCenter_le_center`,
    `Papers.«arxiv-1309.5983».relExteriorDegree`,
    `Papers.«arxiv-1309.5983».relExteriorDegree_eq_sum_natCard_exteriorCentralizerElem`,
    `Papers.«arxiv-1309.5983».exteriorDegree`,
    `Papers.«arxiv-1309.5983».exteriorDegree_eq_one_iff`.
-/

public section

open scoped BigOperators commutatorElement

namespace Papers.arxiv_1309_5983

open Group

/-! ### Elementwise centralizers and global centers in $G$ -/

section Centers

/-- Elementwise tensor centralizer $C_G^\otimes(x) = \{g \in G \mid x \otimes g = 1\}$ viewed as a
subgroup of $G$. -/
def tensorCentralizerSelf {G : Type*} [Group G] (x : G) : Subgroup G :=
  ((⊤ : Subgroup G).tensorCentralizerElem ⊤ ⟨x, trivial⟩).map (⊤ : Subgroup G).subtype

/-- Definitional unfolding of `tensorCentralizerSelf`. -/
lemma tensorCentralizerSelf_def {G : Type*} [Group G] (x : G) :
    tensorCentralizerSelf x =
      ((⊤ : Subgroup G).tensorCentralizerElem ⊤ ⟨x, trivial⟩).map (⊤ : Subgroup G).subtype := by
  rfl

@[simp]
theorem mem_tensorCentralizerSelf_iff {G : Type*} [Group G] {x g : G} :
    g ∈ tensorCentralizerSelf x ↔
      NonabelianTensorProduct.tprod ((⊤ : Subgroup G).conjActionOn ⊤)
        ((⊤ : Subgroup G).conjActionOn ⊤) ⟨x, trivial⟩ ⟨g, trivial⟩ = 1 := by
  rw [tensorCentralizerSelf_def, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨y, _⟩, hmem, rfl⟩
    exact (Subgroup.mem_tensorCentralizerElem_iff (⊤ : Subgroup G) ⊤).mp hmem
  · intro hg
    exact ⟨⟨g, trivial⟩, (Subgroup.mem_tensorCentralizerElem_iff (⊤ : Subgroup G) ⊤).mpr hg, rfl⟩

/-- Inclusion $C_G^\otimes(x) \le C_G(x)$ in any group $G$. -/
theorem tensorCentralizerSelf_le_centralizer {G : Type*} [Group G] (x : G) :
    tensorCentralizerSelf x ≤ Subgroup.centralizer {x} := by
  intro g hg
  rw [tensorCentralizerSelf_def, Subgroup.mem_map] at hg
  rcases hg with ⟨⟨y, hy⟩, hmem, rfl⟩
  have hle := (⊤ : Subgroup G).tensorCentralizerElem_le_centralizer ⊤ ⟨x, trivial⟩ hmem
  rwa [Subgroup.mem_subgroupOf] at hle

/-- The tensor center $Z^\otimes(G) = C_G^\otimes(G) = \{g \in G \mid \forall x \in G,\, x \otimes
g = 1\}$ viewed as a subgroup of $G$. -/
def tensorCenter (G : Type*) [Group G] : Subgroup G :=
  ((⊤ : Subgroup G).tensorCentralizer ⊤).map (⊤ : Subgroup G).subtype

/-- Definitional unfolding of `tensorCenter`. -/
lemma tensorCenter_def (G : Type*) [Group G] :
    tensorCenter G = ((⊤ : Subgroup G).tensorCentralizer ⊤).map (⊤ : Subgroup G).subtype := by
  rfl

@[simp]
theorem mem_tensorCenter_iff {G : Type*} [Group G] {g : G} :
    g ∈ tensorCenter G ↔
      ∀ x : G,
        NonabelianTensorProduct.tprod ((⊤ : Subgroup G).conjActionOn ⊤)
          ((⊤ : Subgroup G).conjActionOn ⊤) ⟨x, trivial⟩ ⟨g, trivial⟩ = 1 := by
  rw [tensorCenter_def, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨y, _⟩, hmem, rfl⟩ x
    exact (Subgroup.mem_tensorCentralizer_iff (⊤ : Subgroup G) ⊤).mp hmem ⟨x, trivial⟩
  · intro hg
    exact ⟨⟨g, trivial⟩,
      (Subgroup.mem_tensorCentralizer_iff (⊤ : Subgroup G) ⊤).mpr fun x ↦ hg x.1, rfl⟩

/-- Intersection decomposition $Z^\otimes(G) = \bigcap_{x \in G} C_G^\otimes(x)$. -/
theorem tensorCenter_eq_iInf (G : Type*) [Group G] :
    tensorCenter G = ⨅ x : G, tensorCentralizerSelf x := by
  ext g
  simp only [mem_tensorCenter_iff, Subgroup.mem_iInf, mem_tensorCentralizerSelf_iff]

/-- The tensor center $Z^\otimes(G)$ is contained in the center $Z(G)$. -/
theorem tensorCenter_le_center (G : Type*) [Group G] : tensorCenter G ≤ Subgroup.center G := by
  intro g hg
  rw [Subgroup.mem_center_iff]
  intro x
  exact (Subgroup.mem_centralizer_singleton_iff.mp
    (tensorCentralizerSelf_le_centralizer x
      ((Subgroup.mem_iInf.mp (tensorCenter_eq_iInf G ▸ hg)) x))).symm

/-- Elementwise exterior centralizer $C_G^\wedge(x) = \{g \in G \mid x \wedge g = 1\}$ viewed as a
subgroup of $G$. -/
def exteriorCentralizerSelf {G : Type*} [Group G] (x : G) : Subgroup G :=
  ((⊤ : Subgroup G).exteriorCentralizerElem ⊤ ⟨x, trivial⟩).map (⊤ : Subgroup G).subtype

/-- Definitional unfolding of `exteriorCentralizerSelf`. -/
lemma exteriorCentralizerSelf_def {G : Type*} [Group G] (x : G) :
    exteriorCentralizerSelf x =
      ((⊤ : Subgroup G).exteriorCentralizerElem ⊤ ⟨x, trivial⟩).map (⊤ : Subgroup G).subtype := by
  rfl

@[simp]
theorem mem_exteriorCentralizerSelf_iff {G : Type*} [Group G] {x g : G} :
    g ∈ exteriorCentralizerSelf x ↔
      Subgroup.NonabelianExterior.wedge (H := (⊤ : Subgroup G)) (K := (⊤ : Subgroup G))
        ⟨x, trivial⟩ ⟨g, trivial⟩ = 1 := by
  rw [exteriorCentralizerSelf_def, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨y, _⟩, hmem, rfl⟩
    exact (Subgroup.mem_exteriorCentralizerElem_iff (⊤ : Subgroup G) ⊤).mp hmem
  · intro hg
    exact ⟨⟨g, trivial⟩, (Subgroup.mem_exteriorCentralizerElem_iff (⊤ : Subgroup G) ⊤).mpr hg, rfl⟩

/-- Inclusion $C_G^\otimes(x) \le C_G^\wedge(x)$ in any group $G$. -/
theorem tensorCentralizerSelf_le_exteriorCentralizerSelf {G : Type*} [Group G] (x : G) :
    tensorCentralizerSelf x ≤ exteriorCentralizerSelf x := by
  rw [tensorCentralizerSelf_def, exteriorCentralizerSelf_def]
  exact Subgroup.map_mono
    ((⊤ : Subgroup G).tensorCentralizerElem_le_exteriorCentralizerElem ⊤ ⟨x, trivial⟩)

/-- Inclusion $C_G^\wedge(x) \le C_G(x)$ in any group $G$. -/
theorem exteriorCentralizerSelf_le_centralizer {G : Type*} [Group G] (x : G) :
    exteriorCentralizerSelf x ≤ Subgroup.centralizer {x} := by
  intro g hg
  rw [exteriorCentralizerSelf_def, Subgroup.mem_map] at hg
  rcases hg with ⟨⟨y, _⟩, hmem, rfl⟩
  have hle := (⊤ : Subgroup G).exteriorCentralizerElem_le_centralizer ⊤ ⟨x, trivial⟩ hmem
  rwa [Subgroup.mem_subgroupOf] at hle

/-- The exterior center $Z^\wedge(G) = C_G^\wedge(G) = \{g \in G \mid \forall x \in G,\, x \wedge
g = 1\}$ viewed as a subgroup of $G$. -/
def exteriorCenter (G : Type*) [Group G] : Subgroup G :=
  ((⊤ : Subgroup G).exteriorCentralizer ⊤).map (⊤ : Subgroup G).subtype

/-- Definitional unfolding of `exteriorCenter`. -/
lemma exteriorCenter_def (G : Type*) [Group G] :
    exteriorCenter G =
      ((⊤ : Subgroup G).exteriorCentralizer ⊤).map (⊤ : Subgroup G).subtype := by
  rfl

@[simp]
theorem mem_exteriorCenter_iff {G : Type*} [Group G] {g : G} :
    g ∈ exteriorCenter G ↔
      ∀ x : G,
        Subgroup.NonabelianExterior.wedge (H := (⊤ : Subgroup G)) (K := (⊤ : Subgroup G))
          ⟨x, trivial⟩ ⟨g, trivial⟩ = 1 := by
  rw [exteriorCenter_def, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨y, _⟩, hmem, rfl⟩ x
    exact (Subgroup.mem_exteriorCentralizer_iff (⊤ : Subgroup G) ⊤).mp hmem ⟨x, trivial⟩
  · intro hg
    exact ⟨⟨g, trivial⟩,
      (Subgroup.mem_exteriorCentralizer_iff (⊤ : Subgroup G) ⊤).mpr fun x ↦ hg x.1, rfl⟩

/-- Intersection decomposition $Z^\wedge(G) = \bigcap_{x \in G} C_G^\wedge(x)$. -/
theorem exteriorCenter_eq_iInf (G : Type*) [Group G] :
    exteriorCenter G = ⨅ x : G, exteriorCentralizerSelf x := by
  ext g
  simp only [mem_exteriorCenter_iff, Subgroup.mem_iInf, mem_exteriorCentralizerSelf_iff]

/-- Inclusion $Z^\otimes(G) \le Z^\wedge(G)$ in any group $G$. -/
theorem tensorCenter_le_exteriorCenter (G : Type*) [Group G] :
    tensorCenter G ≤ exteriorCenter G := by
  rw [tensorCenter_def, exteriorCenter_def]
  exact Subgroup.map_mono ((⊤ : Subgroup G).tensorCentralizer_le_exteriorCentralizer ⊤)

/-- The exterior center $Z^\wedge(G)$ is contained in the center $Z(G)$. -/
theorem exteriorCenter_le_center (G : Type*) [Group G] :
    exteriorCenter G ≤ Subgroup.center G := by
  intro g hg
  rw [Subgroup.mem_center_iff]
  intro x
  exact (Subgroup.mem_centralizer_singleton_iff.mp
    (exteriorCentralizerSelf_le_centralizer x
      ((Subgroup.mem_iInf.mp (exteriorCenter_eq_iInf G ▸ hg)) x))).symm

end Centers

/-! ### Relative and absolute tensor and exterior degrees -/

private lemma natCard_subtype_eq_iff {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // P x} = Nat.card α ↔ ∀ x : α, P x := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun h x ↦ ?_, fun hall ↦ by simp [hall]⟩
  have huniv : Finset.univ.filter P = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
  exact (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ x)).2

section TensorDegrees

variable {G : Type*} [Group G]

/-- Relative tensor degree $d^\otimes(H, K)$ of two normal subgroups $H, K \trianglelefteq G$,
defined as the fraction of pairs $(h, k) \in H \times K$ satisfying $h \otimes k = 1$ in
$H \otimes K$. -/
noncomputable def relTensorDegree (H K : Subgroup G) [H.Normal] [K.Normal] : ℚ :=
  (Nat.card {p : H × K //
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) p.1 p.2 = 1} : ℚ) /
    ((Nat.card H : ℚ) * (Nat.card K : ℚ))

/-- Definitional unfolding of `relTensorDegree`. -/
theorem relTensorDegree_def (H K : Subgroup G) [H.Normal] [K.Normal] :
    relTensorDegree H K =
      (Nat.card {p : H × K //
          NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) p.1 p.2 = 1} : ℚ) /
        ((Nat.card H : ℚ) * (Nat.card K : ℚ)) := by
  rfl

/-- The relative tensor degree of two normal subgroups of a finite group is strictly positive. -/
theorem relTensorDegree_pos [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    0 < relTensorDegree H K :=
  div_pos
    (Nat.cast_pos.mpr
      (Finite.card_pos_iff.mpr ⟨⟨((1 : H), (1 : K)), NonabelianTensorProduct.tprod_one_left _⟩⟩))
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos))

/-- The relative tensor degree of two normal subgroups is nonnegative. -/
theorem relTensorDegree_nonneg (H K : Subgroup G) [H.Normal] [K.Normal] :
    0 ≤ relTensorDegree H K :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The relative tensor degree of two normal subgroups of a finite group is at most `1`. -/
theorem relTensorDegree_le_one [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    relTensorDegree H K ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  norm_cast
  rw [← Nat.card_prod]
  exact Finite.card_subtype_le _

/-- Symmetry of the relative tensor degree: $d^\otimes(H, K) = d^\otimes(K, H)$. -/
theorem relTensorDegree_comm (H K : Subgroup G) [H.Normal] [K.Normal] :
    relTensorDegree H K = relTensorDegree K H := by
  have heq :
      Nat.card {p : H × K //
          NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) p.1 p.2 = 1} =
        Nat.card {p : K × H //
          NonabelianTensorProduct.tprod (K.conjActionOn H) (H.conjActionOn K) p.1 p.2 = 1} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨p.1.swap, (Subgroup.tprod_eq_one_iff_swap H K).mp p.2⟩
        invFun := fun p ↦ ⟨p.1.swap, (Subgroup.tprod_eq_one_iff_swap H K).mpr p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [relTensorDegree_def, relTensorDegree_def, heq, mul_comm (Nat.card H : ℚ)]

/-- Tensor-centralizer sum identity $|H|\,|K|\,d^\otimes(H, K) = \sum_{h \in H} |C_K^\otimes(h)|$.
-/
theorem card_mul_relTensorDegree_eq_sum_natCard_tensorCentralizerElem [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] :
    let _ := Fintype.ofFinite H
    (Nat.card H : ℚ) * (Nat.card K : ℚ) * relTensorDegree H K =
      ∑ h : H, (Nat.card ↥(H.tensorCentralizerElem K h) : ℚ) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite K
  have hden : (Nat.card H : ℚ) * (Nat.card K : ℚ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  have heqv :
      {p : H × K //
          NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) p.1 p.2 = 1} ≃
        Σ h : H, ↥(H.tensorCentralizerElem K h) :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, (Subgroup.mem_tensorCentralizerElem_iff H K).mpr p.2⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.1), (Subgroup.mem_tensorCentralizerElem_iff H K).mp q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [relTensorDegree_def, mul_div_cancel₀ _ hden, Nat.card_congr heqv, Nat.card_sigma,
    Nat.cast_sum]

/-- Tensor-centralizer sum formula $d^\otimes(H, K) = \frac{1}{|H|\,|K|} \sum_{h \in H}
|C_K^\otimes(h)|$. -/
theorem relTensorDegree_eq_sum_natCard_tensorCentralizerElem [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] :
    let _ := Fintype.ofFinite H
    relTensorDegree H K =
      (∑ h : H, (Nat.card ↥(H.tensorCentralizerElem K h) : ℚ)) /
        ((Nat.card H : ℚ) * (Nat.card K : ℚ)) := by
  intro hFinH
  have hmul := card_mul_relTensorDegree_eq_sum_natCard_tensorCentralizerElem H K
  dsimp only at hmul
  have hden : (Nat.card H : ℚ) * (Nat.card K : ℚ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  rw [← hmul, mul_div_cancel_left₀ _ hden]

/-- For normal subgroups $H, K \trianglelefteq G$ of a finite group $G$, $d^\otimes(H, K) = 1$ iff
$C_K^\otimes(H) = K$. -/
theorem relTensorDegree_eq_one_iff [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    relTensorDegree H K = 1 ↔ H.tensorCentralizer K = ⊤ := by
  have hden : (Nat.card H : ℚ) * (Nat.card K : ℚ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  rw [relTensorDegree_def, div_eq_one_iff_eq hden, ← Nat.cast_mul, ← Nat.card_prod, Nat.cast_inj,
    natCard_subtype_eq_iff, Subgroup.eq_top_iff']
  refine ⟨fun h k ↦ (Subgroup.mem_tensorCentralizer_iff H K).mpr fun a ↦ h (a, k),
    fun h ⟨a, k⟩ ↦ (Subgroup.mem_tensorCentralizer_iff H K).mp (h k) a⟩

end TensorDegrees

/-- Tensor degree $d^\otimes(G) = d^\otimes(G, G)$ of a group $G$. -/
noncomputable def tensorDegree (G : Type*) [Group G] : ℚ :=
  relTensorDegree (⊤ : Subgroup G) (⊤ : Subgroup G)

/-- Definitional unfolding of `tensorDegree`. -/
theorem tensorDegree_def (G : Type*) [Group G] :
    tensorDegree G = relTensorDegree (⊤ : Subgroup G) (⊤ : Subgroup G) := by
  rfl

/-- Strict positivity $0 < d^\otimes(G)$ for any finite group $G$. -/
theorem tensorDegree_pos (G : Type*) [Group G] [Finite G] : 0 < tensorDegree G := by
  rw [tensorDegree_def]
  exact relTensorDegree_pos ⊤ ⊤

/-- Upper bound $d^\otimes(G) \le 1$ for any finite group $G$. -/
theorem tensorDegree_le_one (G : Type*) [Group G] [Finite G] : tensorDegree G ≤ 1 := by
  rw [tensorDegree_def]
  exact relTensorDegree_le_one ⊤ ⊤

/-- Characterization $d^\otimes(G) = 1 \iff Z^\otimes(G) = G$ in any finite group $G$. -/
theorem tensorDegree_eq_one_iff (G : Type*) [Group G] [Finite G] :
    tensorDegree G = 1 ↔ tensorCenter G = ⊤ := by
  rw [tensorDegree_def, relTensorDegree_eq_one_iff, tensorCenter_def, Subgroup.eq_top_iff',
    Subgroup.eq_top_iff']
  refine ⟨fun h x ↦ ⟨⟨x, trivial⟩, h ⟨x, trivial⟩, rfl⟩, fun h ⟨x, _⟩ ↦ ?_⟩
  rcases h x with ⟨⟨y, _⟩, hmem, hyx⟩
  have hy_eq : y = x := hyx
  subst hy_eq
  exact hmem

section ExteriorDegrees

variable {G : Type*} [Group G]

/-- Relative exterior degree $d^\wedge(H, K)$ of two normal subgroups $H, K \trianglelefteq G$,
defined as the fraction of pairs $(h, k) \in H \times K$ satisfying $h \wedge k = 1$ in
$H \wedge K$. -/
noncomputable def relExteriorDegree (H K : Subgroup G) [H.Normal] [K.Normal] : ℚ :=
  (Nat.card {p : H × K // Subgroup.NonabelianExterior.wedge p.1 p.2 = 1} : ℚ) /
    ((Nat.card H : ℚ) * (Nat.card K : ℚ))

/-- Definitional unfolding of `relExteriorDegree`. -/
theorem relExteriorDegree_def (H K : Subgroup G) [H.Normal] [K.Normal] :
    relExteriorDegree H K =
      (Nat.card {p : H × K // Subgroup.NonabelianExterior.wedge p.1 p.2 = 1} : ℚ) /
        ((Nat.card H : ℚ) * (Nat.card K : ℚ)) := by
  rfl

/-- The relative exterior degree of two normal subgroups of a finite group is strictly positive. -/
theorem relExteriorDegree_pos [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    0 < relExteriorDegree H K :=
  div_pos
    (Nat.cast_pos.mpr
      (Finite.card_pos_iff.mpr
        ⟨⟨((1 : H), (1 : K)), Subgroup.NonabelianExterior.wedge_one_left _⟩⟩))
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos))

/-- The relative exterior degree of two normal subgroups is nonnegative. -/
theorem relExteriorDegree_nonneg (H K : Subgroup G) [H.Normal] [K.Normal] :
    0 ≤ relExteriorDegree H K :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The relative exterior degree of two normal subgroups of a finite group is at most `1`. -/
theorem relExteriorDegree_le_one [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    relExteriorDegree H K ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  norm_cast
  rw [← Nat.card_prod]
  exact Finite.card_subtype_le _

/-- Symmetry of the relative exterior degree: $d^\wedge(H, K) = d^\wedge(K, H)$. -/
theorem relExteriorDegree_comm (H K : Subgroup G) [H.Normal] [K.Normal] :
    relExteriorDegree H K = relExteriorDegree K H := by
  have heq :
      Nat.card {p : H × K // Subgroup.NonabelianExterior.wedge p.1 p.2 = 1} =
        Nat.card {p : K × H // Subgroup.NonabelianExterior.wedge p.1 p.2 = 1} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨p.1.swap, (Subgroup.wedge_eq_one_iff_swap H K).mp p.2⟩
        invFun := fun p ↦ ⟨p.1.swap, (Subgroup.wedge_eq_one_iff_swap H K).mpr p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [relExteriorDegree_def, relExteriorDegree_def, heq, mul_comm (Nat.card H : ℚ)]

/-- Exterior-centralizer sum identity $|H|\,|K|\,d^\wedge(H, K) = \sum_{h \in H} |C_K^\wedge(h)|$.
-/
theorem card_mul_relExteriorDegree_eq_sum_natCard_exteriorCentralizerElem [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] :
    let _ := Fintype.ofFinite H
    (Nat.card H : ℚ) * (Nat.card K : ℚ) * relExteriorDegree H K =
      ∑ h : H, (Nat.card ↥(H.exteriorCentralizerElem K h) : ℚ) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite K
  have hden : (Nat.card H : ℚ) * (Nat.card K : ℚ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  have heqv :
      {p : H × K // Subgroup.NonabelianExterior.wedge p.1 p.2 = 1} ≃
        Σ h : H, ↥(H.exteriorCentralizerElem K h) :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, (Subgroup.mem_exteriorCentralizerElem_iff H K).mpr p.2⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.1), (Subgroup.mem_exteriorCentralizerElem_iff H K).mp q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [relExteriorDegree_def, mul_div_cancel₀ _ hden, Nat.card_congr heqv, Nat.card_sigma,
    Nat.cast_sum]

/-- Exterior-centralizer sum formula $d^\wedge(H, K) = \frac{1}{|H|\,|K|} \sum_{h \in H}
|C_K^\wedge(h)|$. -/
theorem relExteriorDegree_eq_sum_natCard_exteriorCentralizerElem [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] :
    let _ := Fintype.ofFinite H
    relExteriorDegree H K =
      (∑ h : H, (Nat.card ↥(H.exteriorCentralizerElem K h) : ℚ)) /
        ((Nat.card H : ℚ) * (Nat.card K : ℚ)) := by
  intro hFinH
  have hmul := card_mul_relExteriorDegree_eq_sum_natCard_exteriorCentralizerElem H K
  dsimp only at hmul
  have hden : (Nat.card H : ℚ) * (Nat.card K : ℚ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  rw [← hmul, mul_div_cancel_left₀ _ hden]

/-- For normal subgroups $H, K \trianglelefteq G$ of a finite group $G$, $d^\wedge(H, K) = 1$ iff
$C_K^\wedge(H) = K$. -/
theorem relExteriorDegree_eq_one_iff [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    relExteriorDegree H K = 1 ↔ H.exteriorCentralizer K = ⊤ := by
  have hden : (Nat.card H : ℚ) * (Nat.card K : ℚ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  rw [relExteriorDegree_def, div_eq_one_iff_eq hden, ← Nat.cast_mul, ← Nat.card_prod, Nat.cast_inj,
    natCard_subtype_eq_iff, Subgroup.eq_top_iff']
  refine ⟨fun h k ↦ (Subgroup.mem_exteriorCentralizer_iff H K).mpr fun a ↦ h (a, k),
    fun h ⟨a, k⟩ ↦ (Subgroup.mem_exteriorCentralizer_iff H K).mp (h k) a⟩

end ExteriorDegrees

/-- Exterior degree $d^\wedge(G) = d^\wedge(G, G)$ of a group $G$. -/
noncomputable def exteriorDegree (G : Type*) [Group G] : ℚ :=
  relExteriorDegree (⊤ : Subgroup G) (⊤ : Subgroup G)

/-- Definitional unfolding of `exteriorDegree`. -/
theorem exteriorDegree_def (G : Type*) [Group G] :
    exteriorDegree G = relExteriorDegree (⊤ : Subgroup G) (⊤ : Subgroup G) := by
  rfl

/-- Strict positivity $0 < d^\wedge(G)$ for any finite group $G$. -/
theorem exteriorDegree_pos (G : Type*) [Group G] [Finite G] : 0 < exteriorDegree G := by
  rw [exteriorDegree_def]
  exact relExteriorDegree_pos ⊤ ⊤

/-- Upper bound $d^\wedge(G) \le 1$ for any finite group $G$. -/
theorem exteriorDegree_le_one (G : Type*) [Group G] [Finite G] : exteriorDegree G ≤ 1 := by
  rw [exteriorDegree_def]
  exact relExteriorDegree_le_one ⊤ ⊤

/-- Characterization $d^\wedge(G) = 1 \iff Z^\wedge(G) = G$ in any finite group $G$. -/
theorem exteriorDegree_eq_one_iff (G : Type*) [Group G] [Finite G] :
    exteriorDegree G = 1 ↔ exteriorCenter G = ⊤ := by
  rw [exteriorDegree_def, relExteriorDegree_eq_one_iff, exteriorCenter_def, Subgroup.eq_top_iff',
    Subgroup.eq_top_iff']
  refine ⟨fun h x ↦ ⟨⟨x, trivial⟩, h ⟨x, trivial⟩, rfl⟩, fun h ⟨x, _⟩ ↦ ?_⟩
  rcases h x with ⟨⟨y, _⟩, hmem, hyx⟩
  have hy_eq : y = x := hyx
  subst hy_eq
  exact hmem

end Papers.arxiv_1309_5983
