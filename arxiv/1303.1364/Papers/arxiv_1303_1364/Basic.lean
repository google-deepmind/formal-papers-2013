module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Niroomand, Francesco G. Russo, "On
   the tensor degree of finite groups", arXiv:1303.1364v1, https://arxiv.org/abs/1303.1364v1.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1303_1364.Defs

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Basic Properties of Tensor Centralizers, Tensor Centers, and Degrees

Foundational properties of the exterior and tensor centralizers, exterior and tensor centers,
and exterior and tensor degrees for Niroomand and Russo's paper *On the tensor degree of finite
groups* (`arXiv:1303.1364`):

1. Subgroup inclusions and normality of $C_G^\wedge(x)$ and $C_G^\otimes(x)$ in $C_G(x)$, along
   with the intersection characterizations and centrality of $Z^\otimes(G)$ and $Z^\wedge(G)$.
2. Conjugation invariance of centralizers and isomorphism invariance of $d^\wedge(G)$,
   $d^\otimes(G)$, and $Z^\otimes(G)$.
3. Rationality bounds ($0 < d^\wedge(G) \le 1$, $0 < d^\otimes(G) \le 1$), summation formulas
   over elements and conjugacy classes, $d^\wedge(G) = 1$ for cyclic groups, triviality of
   $Z^\otimes(G)$ for finite abelian groups, and $d^\otimes(G) = 1 \iff \mathrm{Subsingleton}\ G$.

## Main declarations

- `exteriorCentralizer_le_centralizer`, `tensorCentralizer_le_centralizer`,
  `tensorCentralizer_le_exteriorCentralizer`, `exteriorCentralizer_normal_centralizer`,
  `tensorCentralizer_normal_centralizer`
- `exteriorCenter_eq_iInf_exteriorCentralizer`, `tensorCenter_eq_iInf_tensorCentralizer`,
  `tensorCenter_le_center`, `instNormalTensorCenter`, `tensorCenter_le_exteriorCenter`
- `exteriorCentralizer_conj`, `card_exteriorCentralizer_conj`, `tensorCentralizer_conj`,
  `card_tensorCentralizer_conj`, `exteriorDegree_congr`, `tensorDegree_congr`,
  `tensorCenter_congr`
- `exteriorDegree_nonneg`, `exteriorDegree_pos`, `exteriorDegree_le_one`,
  `tensorDegree_nonneg`, `tensorDegree_pos`, `tensorDegree_le_one`
- `exteriorDegree_eq_inv_card_sq_mul_sum_card_exteriorCentralizer`,
  `tensorDegree_eq_inv_card_sq_mul_sum_card_tensorCentralizer`,
  `exteriorDegree_eq_inv_card_mul_sum_conjClasses`,
  `tensorDegree_eq_inv_card_mul_sum_conjClasses`
- `exteriorDegree_eq_one_iff_exteriorCenter_eq_top`, `exteriorDegree_eq_one_of_isCyclic`,
  `tensorDegree_eq_one_iff_tensorCenter_eq_top`, `tensorCenter_eq_bot_of_isMulCommutative`,
  `tensorDegree_eq_one_iff_subsingleton`

## Source correspondence (`main.tex`)

- Section 1 (`main.tex:100-108`): `exteriorCenter_eq_iInf_exteriorCentralizer`,
  `tensorCenter_eq_iInf_tensorCentralizer`, `tensorCenter_le_center`, `instNormalTensorCenter`,
  `exteriorDegree_eq_inv_card_mul_sum_conjClasses`,
  `exteriorDegree_eq_one_iff_exteriorCenter_eq_top`, `exteriorDegree_eq_one_of_isCyclic`,
  `tensorDegree_eq_one_iff_tensorCenter_eq_top`, `tensorDegree_eq_one_iff_subsingleton`.
- Section 2 (`main.tex:116`, `136-139`, `164`): `exteriorCentralizer_normal_centralizer`,
  `tensorCentralizer_normal_centralizer`, `card_tensorCentralizer_conj`,
  `tensorDegree_eq_inv_card_sq_mul_sum_card_tensorCentralizer`,
  `tensorDegree_eq_inv_card_mul_sum_conjClasses`, `tensorCenter_eq_bot_of_isMulCommutative`.
-/

public section

namespace Papers.arxiv_1303_1364

open NonabelianExteriorSquare NonabelianTensorSquare
open scoped commutatorElement

/-! ### 1. Subgroup and Normality Relations -/

section SubgroupRelations

/-- The exterior centralizer $C_G^\wedge(x)$ is contained in the ordinary centralizer $C_G(x)$. -/
theorem exteriorCentralizer_le_centralizer (G : Type*) [Group G] (x : G) :
    exteriorCentralizer G x ≤ Subgroup.centralizer {x} := by
  intro a ha
  rw [mem_exteriorCentralizer_iff] at ha
  have hcomm : ⁅a, x⁆ = 1 := by
    rw [← NonabelianExteriorSquare.commutatorHom_wedge a x, ha, map_one]
  refine Subgroup.mem_centralizer_iff.mpr fun m hm ↦ ?_
  rw [Set.mem_singleton_iff.mp hm]
  exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm

/-- The tensor centralizer $C_G^\otimes(x)$ is contained in the ordinary centralizer $C_G(x)$. -/
theorem tensorCentralizer_le_centralizer (G : Type*) [Group G] (x : G) :
    tensorCentralizer G x ≤ Subgroup.centralizer {x} := by
  intro a ha
  rw [mem_tensorCentralizer_iff] at ha
  have hcomm : ⁅a, x⁆ = 1 := by
    rw [← NonabelianTensorSquare.commutatorHom_tprod a x, ha, map_one]
  refine Subgroup.mem_centralizer_iff.mpr fun m hm ↦ ?_
  rw [Set.mem_singleton_iff.mp hm]
  exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm

/-- The tensor centralizer $C_G^\otimes(x)$ is contained in the exterior centralizer
$C_G^\wedge(x)$. -/
theorem tensorCentralizer_le_exteriorCentralizer (G : Type*) [Group G] (x : G) :
    tensorCentralizer G x ≤ exteriorCentralizer G x := by
  intro a ha
  rw [mem_tensorCentralizer_iff] at ha
  rw [mem_exteriorCentralizer_iff, ← toExteriorSquare_tprod a x, ha, map_one]

/-- The exterior centralizer $C_G^\wedge(x)$ is a normal subgroup of $C_G(x)$. -/
theorem exteriorCentralizer_normal_centralizer (G : Type*) [Group G] (x : G) :
    ((exteriorCentralizer G x).subgroupOf (Subgroup.centralizer {x})).Normal where
  conj_mem a ha g := by
    rw [Subgroup.mem_subgroupOf, mem_exteriorCentralizer_iff] at ha ⊢
    change wedge ((g : G) * (a : G) * (g : G)⁻¹) x = 1
    have hgx : (g : G) * x * (g : G)⁻¹ = x := by
      rw [← Subgroup.mem_centralizer_iff.mp g.2 x rfl, mul_inv_cancel_right]
    have h := NonabelianExteriorSquare.conjAut_apply_wedge (g : G) (a : G) x
    rw [hgx, ha, map_one] at h
    exact h.symm

/-- The tensor centralizer $C_G^\otimes(x)$ is a normal subgroup of $C_G(x)$. -/
theorem tensorCentralizer_normal_centralizer (G : Type*) [Group G] (x : G) :
    ((tensorCentralizer G x).subgroupOf (Subgroup.centralizer {x})).Normal where
  conj_mem a ha g := by
    rw [Subgroup.mem_subgroupOf, mem_tensorCentralizer_iff] at ha ⊢
    change tprod ((g : G) * (a : G) * (g : G)⁻¹) x = 1
    have hgx : (g : G) * x * (g : G)⁻¹ = x := by
      rw [← Subgroup.mem_centralizer_iff.mp g.2 x rfl, mul_inv_cancel_right]
    have h := NonabelianTensorSquare.conjAut_apply_tprod (g : G) (a : G) x
    rw [hgx, ha, map_one] at h
    exact h.symm

/-- The exterior center $Z^\wedge(G)$ equals $\bigcap_{x \in G} C_G^\wedge(x)$. -/
theorem exteriorCenter_eq_iInf_exteriorCentralizer (G : Type*) [Group G] :
    NonabelianExteriorSquare.exteriorCenter G = ⨅ x : G, exteriorCentralizer G x := by
  ext g; simp [Subgroup.mem_iInf]

/-- The tensor center $Z^\otimes(G)$ equals $\bigcap_{x \in G} C_G^\otimes(x)$. -/
theorem tensorCenter_eq_iInf_tensorCentralizer (G : Type*) [Group G] :
    tensorCenter G = ⨅ x : G, tensorCentralizer G x := by
  ext g; simp [Subgroup.mem_iInf]

/-- The tensor center $Z^\otimes(G)$ is contained in the center $Z(G)$. -/
theorem tensorCenter_le_center (G : Type*) [Group G] :
    tensorCenter G ≤ Subgroup.center G := by
  intro g hg
  rw [mem_tensorCenter_iff] at hg
  refine Subgroup.mem_center_iff.mpr fun y ↦ ?_
  have hcomm : ⁅g, y⁆ = 1 := by
    rw [← NonabelianTensorSquare.commutatorHom_tprod g y, hg y, map_one]
  exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm

/-- The tensor center $Z^\otimes(G)$ is a normal subgroup of $G$. -/
instance instNormalTensorCenter (G : Type*) [Group G] : (tensorCenter G).Normal :=
  Subgroup.normal_of_le_center (tensorCenter_le_center G)

/-- The tensor center $Z^\otimes(G)$ is contained in the exterior center $Z^\wedge(G)$. -/
theorem tensorCenter_le_exteriorCenter (G : Type*) [Group G] :
    tensorCenter G ≤ NonabelianExteriorSquare.exteriorCenter G := by
  rw [tensorCenter_eq_iInf_tensorCentralizer, exteriorCenter_eq_iInf_exteriorCentralizer]
  exact iInf_mono fun x ↦ tensorCentralizer_le_exteriorCentralizer G x

end SubgroupRelations

/-! ### 2. Conjugation and Isomorphism Invariance -/

section ConjugationAndIso

/-- Conjugation action on exterior centralizers:
$C_G^\wedge(g x g^{-1}) = g\, C_G^\wedge(x)\, g^{-1}$. -/
theorem exteriorCentralizer_conj (G : Type*) [Group G] (g x : G) :
    exteriorCentralizer G (g * x * g⁻¹) =
      (exteriorCentralizer G x).map (MulAut.conj g).toMonoidHom := by
  ext y
  rw [mem_exteriorCentralizer_iff, Subgroup.mem_map]
  constructor
  · intro hy
    refine ⟨g⁻¹ * y * g, ?_, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
    rw [mem_exteriorCentralizer_iff]
    apply (NonabelianExteriorSquare.conjAut g).injective
    rw [NonabelianExteriorSquare.conjAut_apply_wedge, map_one,
      show g * (g⁻¹ * y * g) * g⁻¹ = y by group, hy]
  · rintro ⟨a, ha, rfl⟩
    rw [mem_exteriorCentralizer_iff] at ha
    change wedge (g * a * g⁻¹) (g * x * g⁻¹) = 1
    rw [← NonabelianExteriorSquare.conjAut_apply_wedge g a x, ha, map_one]

/-- Conjugate elements have exterior centralizers of equal cardinality:
$|C_G^\wedge(g x g^{-1})| = |C_G^\wedge(x)|$. -/
theorem card_exteriorCentralizer_conj (G : Type*) [Group G] (g x : G) :
    Nat.card (exteriorCentralizer G (g * x * g⁻¹)) = Nat.card (exteriorCentralizer G x) := by
  rw [exteriorCentralizer_conj]
  exact (Nat.card_congr
    ((exteriorCentralizer G x).equivMapOfInjective (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).toEquiv).symm

/-- Conjugation action on tensor centralizers:
$C_G^\otimes(g x g^{-1}) = g\, C_G^\otimes(x)\, g^{-1}$. -/
theorem tensorCentralizer_conj (G : Type*) [Group G] (g x : G) :
    tensorCentralizer G (g * x * g⁻¹) =
      (tensorCentralizer G x).map (MulAut.conj g).toMonoidHom := by
  ext y
  rw [mem_tensorCentralizer_iff, Subgroup.mem_map]
  constructor
  · intro hy
    refine ⟨g⁻¹ * y * g, ?_, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
    rw [mem_tensorCentralizer_iff]
    apply (NonabelianTensorSquare.conjAut g).injective
    rw [NonabelianTensorSquare.conjAut_apply_tprod, map_one,
      show g * (g⁻¹ * y * g) * g⁻¹ = y by group, hy]
  · rintro ⟨a, ha, rfl⟩
    rw [mem_tensorCentralizer_iff] at ha
    change tprod (g * a * g⁻¹) (g * x * g⁻¹) = 1
    rw [← NonabelianTensorSquare.conjAut_apply_tprod g a x, ha, map_one]

/-- Conjugate elements have tensor centralizers of equal cardinality:
$|C_G^\otimes(g x g^{-1})| = |C_G^\otimes(x)|$. -/
theorem card_tensorCentralizer_conj (G : Type*) [Group G] (g x : G) :
    Nat.card (tensorCentralizer G (g * x * g⁻¹)) = Nat.card (tensorCentralizer G x) := by
  rw [tensorCentralizer_conj]
  exact (Nat.card_congr
    ((tensorCentralizer G x).equivMapOfInjective (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).toEquiv).symm

/-- Isomorphic groups have equal exterior degree: $d^\wedge(G) = d^\wedge(H)$. -/
theorem exteriorDegree_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    exteriorDegree G = exteriorDegree H := by
  rw [exteriorDegree_def, exteriorDegree_def]
  have hpair : Nat.card { p : G × G // wedge p.1 p.2 = 1 } =
      Nat.card { q : H × H // wedge q.1 q.2 = 1 } :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨(e p.1.1, e p.1.2), by
          change wedge (e.toMonoidHom p.1.1) (e.toMonoidHom p.1.2) = 1
          rw [← NonabelianExteriorSquare.map_wedge e.toMonoidHom p.1.1 p.1.2, p.2, map_one]⟩
        invFun := fun q ↦ ⟨(e.symm q.1.1, e.symm q.1.2), by
          change wedge (e.symm.toMonoidHom q.1.1) (e.symm.toMonoidHom q.1.2) = 1
          rw [← NonabelianExteriorSquare.map_wedge e.symm.toMonoidHom q.1.1 q.1.2, q.2, map_one]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  rw [hpair, Nat.card_congr e.toEquiv]

/-- Isomorphic groups have equal tensor degree: $d^\otimes(G) = d^\otimes(H)$. -/
theorem tensorDegree_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    tensorDegree G = tensorDegree H := by
  rw [tensorDegree_def, tensorDegree_def]
  have hpair : Nat.card { p : G × G // tprod p.1 p.2 = 1 } =
      Nat.card { q : H × H // tprod q.1 q.2 = 1 } :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨(e p.1.1, e p.1.2), by
          change tprod (e.toMonoidHom p.1.1) (e.toMonoidHom p.1.2) = 1
          rw [← NonabelianTensorSquare.map_tprod e.toMonoidHom p.1.1 p.1.2, p.2, map_one]⟩
        invFun := fun q ↦ ⟨(e.symm q.1.1, e.symm q.1.2), by
          change tprod (e.symm.toMonoidHom q.1.1) (e.symm.toMonoidHom q.1.2) = 1
          rw [← NonabelianTensorSquare.map_tprod e.symm.toMonoidHom q.1.1 q.1.2, q.2, map_one]⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  rw [hpair, Nat.card_congr e.toEquiv]

/-- Group isomorphisms carry the tensor center onto the tensor center:
$e(Z^\otimes(G)) = Z^\otimes(H)$. -/
theorem tensorCenter_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (tensorCenter G).map e.toMonoidHom = tensorCenter H := by
  ext y
  rw [Subgroup.mem_map, mem_tensorCenter_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [mem_tensorCenter_iff] at hx
    change tprod (e.toMonoidHom x) (e.toMonoidHom w) = 1
    rw [← NonabelianTensorSquare.map_tprod e.toMonoidHom x w, hx w, map_one]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [mem_tensorCenter_iff]
    intro w
    rw [← (NonabelianTensorSquare.mapEquiv e).map_eq_one_iff,
      NonabelianTensorSquare.mapEquiv_apply, NonabelianTensorSquare.map_tprod,
      MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
    exact hy (e w)

end ConjugationAndIso

/-! ### 3. Bounds and Summation Formulas -/

section BoundsAndSums

/-- The exterior degree $d^\wedge(G)$ is nonnegative for every group $G$. -/
theorem exteriorDegree_nonneg (G : Type*) [Group G] : 0 ≤ exteriorDegree G := by
  rw [exteriorDegree_def]; positivity

/-- The exterior degree $d^\wedge(G)$ of a finite group $G$ is strictly positive. -/
theorem exteriorDegree_pos (G : Type*) [Group G] [Finite G] : 0 < exteriorDegree G := by
  rw [exteriorDegree_def]
  have hnum : 0 < Nat.card { p : G × G // wedge p.1 p.2 = 1 } :=
    Finite.card_pos_iff.mpr ⟨⟨(1, 1), wedge_one_left 1⟩⟩
  have hden : 0 < Nat.card G := Finite.card_pos
  positivity

/-- The exterior degree $d^\wedge(G)$ of a finite group $G$ is at most $1$. -/
theorem exteriorDegree_le_one (G : Type*) [Group G] [Finite G] : exteriorDegree G ≤ 1 := by
  rw [exteriorDegree_def]
  refine div_le_one_of_le₀ ?_ (sq_nonneg _)
  norm_cast
  rw [sq, ← Nat.card_prod]
  exact Finite.card_subtype_le _

/-- The tensor degree $d^\otimes(G)$ is nonnegative for every group $G$. -/
theorem tensorDegree_nonneg (G : Type*) [Group G] : 0 ≤ tensorDegree G := by
  rw [tensorDegree_def]; positivity

/-- The tensor degree $d^\otimes(G)$ of a finite group $G$ is strictly positive. -/
theorem tensorDegree_pos (G : Type*) [Group G] [Finite G] : 0 < tensorDegree G := by
  rw [tensorDegree_def]
  have hnum : 0 < Nat.card { p : G × G // tprod p.1 p.2 = 1 } :=
    Finite.card_pos_iff.mpr ⟨⟨(1, 1), tprod_one_left 1⟩⟩
  have hden : 0 < Nat.card G := Finite.card_pos
  positivity

/-- The tensor degree $d^\otimes(G)$ of a finite group $G$ is at most $1$. -/
theorem tensorDegree_le_one (G : Type*) [Group G] [Finite G] : tensorDegree G ≤ 1 := by
  rw [tensorDegree_def]
  refine div_le_one_of_le₀ ?_ (sq_nonneg _)
  norm_cast
  rw [sq, ← Nat.card_prod]
  exact Finite.card_subtype_le _

/-- Fiber decomposition of the exterior degree over second coordinates:
$d^\wedge(G) = |G|^{-2} \sum_{x \in G} |C_G^\wedge(x)|$. -/
theorem exteriorDegree_eq_inv_card_sq_mul_sum_card_exteriorCentralizer
    (G : Type*) [Group G] [Finite G] :
    let _ := Fintype.ofFinite G
    exteriorDegree G =
      (Nat.card G : ℚ)⁻¹ ^ 2 * ∑ x : G, (Nat.card (exteriorCentralizer G x) : ℚ) := by
  classical
  let _ := Fintype.ofFinite G
  let _ : ∀ x : G, Fintype (exteriorCentralizer G x) := fun x ↦ Fintype.ofFinite _
  rw [exteriorDegree_def, div_eq_mul_inv, ← inv_pow, mul_comm]
  congr 1
  have heq : { p : G × G // wedge p.1 p.2 = 1 } ≃ (x : G) × ↥(exteriorCentralizer G x) :=
    { toFun := fun ⟨⟨a, x⟩, ha⟩ ↦ ⟨x, ⟨a, (mem_exteriorCentralizer_iff).mpr ha⟩⟩
      invFun := fun ⟨x, ⟨a, ha⟩⟩ ↦ ⟨(a, x), (mem_exteriorCentralizer_iff).mp ha⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  simp_rw [Nat.card_eq_fintype_card]

/-- Fiber decomposition of the tensor degree over second coordinates:
$d^\otimes(G) = |G|^{-2} \sum_{x \in G} |C_G^\otimes(x)|$. -/
theorem tensorDegree_eq_inv_card_sq_mul_sum_card_tensorCentralizer
    (G : Type*) [Group G] [Finite G] :
    let _ := Fintype.ofFinite G
    tensorDegree G =
      (Nat.card G : ℚ)⁻¹ ^ 2 * ∑ x : G, (Nat.card (tensorCentralizer G x) : ℚ) := by
  classical
  let _ := Fintype.ofFinite G
  let _ : ∀ x : G, Fintype (tensorCentralizer G x) := fun x ↦ Fintype.ofFinite _
  rw [tensorDegree_def, div_eq_mul_inv, ← inv_pow, mul_comm]
  congr 1
  have heq : { p : G × G // tprod p.1 p.2 = 1 } ≃ (x : G) × ↥(tensorCentralizer G x) :=
    { toFun := fun ⟨⟨a, x⟩, ha⟩ ↦ ⟨x, ⟨a, (mem_tensorCentralizer_iff).mpr ha⟩⟩
      invFun := fun ⟨x, ⟨a, ha⟩⟩ ↦ ⟨(a, x), (mem_tensorCentralizer_iff).mp ha⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]
  simp_rw [Nat.card_eq_fintype_card]

private lemma mk_out_conjClasses {G : Type*} [Group G] (c : ConjClasses G) :
    ConjClasses.mk (Quotient.out (s := IsConj.setoid G) c) = c :=
  Quotient.out_eq (s := IsConj.setoid G) c

private lemma card_conjClasses_fiber_mul_card_centralizer (G : Type*) [Group G] [Finite G]
    (c : ConjClasses G) :
    (Nat.card { x : G // ConjClasses.mk x = c } : ℚ) *
      (Nat.card (Subgroup.centralizer {c.out}) : ℚ) = (Nat.card G : ℚ) := by
  classical
  let _ := Fintype.ofFinite G
  let rep : G := Quotient.out (s := IsConj.setoid G) c
  let _ : Fintype (ConjClasses.mk rep).carrier := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbit (ConjAct G) rep) := Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer (ConjAct G) rep) := Fintype.ofFinite _
  have hfib : { x : G // ConjClasses.mk x = c } ≃ MulAction.orbit (ConjAct G) rep :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [ConjAct.orbit_eq_carrier_conjClasses, ConjClasses.mem_carrier_iff_mk_eq,
        mk_out_conjClasses c]
  have hstab : (Subgroup.centralizer {rep} : Subgroup G) ≃
      MulAction.stabilizer (ConjAct G) rep :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨ConjAct.toConjAct x, by
        rw [MulAction.mem_stabilizer_iff, ConjAct.toConjAct_smul]
        rw [← Subgroup.mem_centralizer_iff.mp hx rep rfl, mul_inv_cancel_right]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨ConjAct.ofConjAct y, by
        rw [Subgroup.mem_centralizer_iff]
        intro m hm
        rw [Set.mem_singleton_iff.mp hm]
        rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def] at hy
        exact eq_mul_inv_iff_mul_eq.mp hy.symm⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) rep
  rw [Nat.card_congr hfib, Nat.card_congr hstab, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  norm_cast

private lemma sum_conjClasses_fiber_ratio (G : Type*) [Group G] [Finite G]
    (f : G → ℚ) (hf : ∀ g x : G, f (g * x * g⁻¹) = f x) :
    let _ := Fintype.ofFinite G
    let _ := Fintype.ofFinite (ConjClasses G)
    (Nat.card G : ℚ)⁻¹ ^ 2 * ∑ x : G, f x =
      (Nat.card G : ℚ)⁻¹ *
        ∑ c : ConjClasses G,
          f (Quotient.out (s := IsConj.setoid G) c) /
            (Nat.card (Subgroup.centralizer {Quotient.out (s := IsConj.setoid G) c}) : ℚ) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (ConjClasses G)
  have hGpos : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hsum : ∑ x : G, f x =
      ∑ c : ConjClasses G,
        (Nat.card G : ℚ) *
          (f (Quotient.out (s := IsConj.setoid G) c) /
            (Nat.card (Subgroup.centralizer {Quotient.out (s := IsConj.setoid G) c}) : ℚ)) := by
    rw [← Finset.sum_fiberwise Finset.univ ConjClasses.mk f]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let rep : G := Quotient.out (s := IsConj.setoid G) c
    have hconst : ∀ x ∈ Finset.univ.filter (fun y : G ↦ ConjClasses.mk y = c),
        f x = f rep := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hconj : IsConj rep x := by
        rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_out_conjClasses c, hx.2]
      obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
      exact hf g rep
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : ((Finset.univ.filter (fun y : G ↦ ConjClasses.mk y = c)).card : ℚ) =
        (Nat.card { x : G // ConjClasses.mk x = c } : ℚ) := by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    have hcent_pos : (Nat.card (Subgroup.centralizer {rep}) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Finite.card_pos.ne'
    have hfib_eq : (Nat.card { x : G // ConjClasses.mk x = c } : ℚ) =
        (Nat.card G : ℚ) / (Nat.card (Subgroup.centralizer {rep}) : ℚ) :=
      eq_div_of_mul_eq hcent_pos (card_conjClasses_fiber_mul_card_centralizer G c)
    rw [hcard_eq, hfib_eq]
    ring
  dsimp only
  rw [hsum, ← Finset.mul_sum, sq, mul_assoc, inv_mul_cancel_left₀ hGpos]

/-- Conjugacy-class summation formula for the exterior degree:
$d^\wedge(G) = |G|^{-1} \sum_{c \in \mathrm{ConjClasses}(G)}
|C_G^\wedge(c.\mathrm{out})| / |C_G(c.\mathrm{out})|$. -/
theorem exteriorDegree_eq_inv_card_mul_sum_conjClasses (G : Type*) [Group G] [Finite G] :
    let _ := Fintype.ofFinite (ConjClasses G)
    exteriorDegree G =
      (Nat.card G : ℚ)⁻¹ *
        ∑ c : ConjClasses G,
          (Nat.card (exteriorCentralizer G c.out) : ℚ) /
            (Nat.card (Subgroup.centralizer {c.out}) : ℚ) := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (ConjClasses G)
  dsimp only
  rw [exteriorDegree_eq_inv_card_sq_mul_sum_card_exteriorCentralizer G]
  exact sum_conjClasses_fiber_ratio G
    (fun x ↦ (Nat.card (exteriorCentralizer G x) : ℚ))
    (fun g x ↦ congrArg Nat.cast (card_exteriorCentralizer_conj G g x))

/-- Conjugacy-class summation formula for the tensor degree:
$d^\otimes(G) = |G|^{-1} \sum_{c \in \mathrm{ConjClasses}(G)}
|C_G^\otimes(c.\mathrm{out})| / |C_G(c.\mathrm{out})|$. -/
theorem tensorDegree_eq_inv_card_mul_sum_conjClasses (G : Type*) [Group G] [Finite G] :
    let _ := Fintype.ofFinite (ConjClasses G)
    tensorDegree G =
      (Nat.card G : ℚ)⁻¹ *
        ∑ c : ConjClasses G,
          (Nat.card (tensorCentralizer G c.out) : ℚ) /
            (Nat.card (Subgroup.centralizer {c.out}) : ℚ) := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (ConjClasses G)
  dsimp only
  rw [tensorDegree_eq_inv_card_sq_mul_sum_card_tensorCentralizer G]
  exact sum_conjClasses_fiber_ratio G
    (fun x ↦ (Nat.card (tensorCentralizer G x) : ℚ))
    (fun g x ↦ congrArg Nat.cast (card_tensorCentralizer_conj G g x))

/-- For a finite group $G$, $d^\wedge(G) = 1$ if and only if $Z^\wedge(G) = G$. -/
theorem exteriorDegree_eq_one_iff_exteriorCenter_eq_top (G : Type*) [Group G] [Finite G] :
    exteriorDegree G = 1 ↔ NonabelianExteriorSquare.exteriorCenter G = ⊤ := by
  classical
  let _ := Fintype.ofFinite G
  rw [exteriorDegree_def, ← Set.coe_ofPred, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    div_eq_one_iff_eq (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    ← Nat.cast_pow, Nat.cast_inj, sq, ← Fintype.card_prod,
    set_fintype_card_eq_univ_iff, Set.eq_univ_iff_forall]
  simp [Subgroup.eq_top_iff', NonabelianExteriorSquare.mem_exteriorCenter_iff, Prod.forall]

private lemma wedge_eq_one_of_isCyclic {G : Type*} [Group G] [IsCyclic G] (x y : G) :
    wedge x y = 1 := by
  let _ : CommGroup G := IsCyclic.commGroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
  let φ (b : G) : G →* NonabelianExteriorSquare G :=
    { toFun := fun a ↦ wedge a b
      map_one' := wedge_one_left b
      map_mul' := fun a₁ a₂ ↦ by rw [wedge_mul_left_rev_of_commGroup, mul_comm] }
  let ψ (a : G) : G →* NonabelianExteriorSquare G :=
    { toFun := fun b ↦ wedge a b
      map_one' := wedge_one_right a
      map_mul' := wedge_mul_right_of_commGroup a }
  have h1 : ψ g (g ^ n) = 1 := by
    rw [map_zpow]
    change (wedge g g) ^ n = 1
    rw [wedge_self, one_zpow]
  change φ (g ^ n) (g ^ m) = 1
  rw [map_zpow]
  change (ψ g (g ^ n)) ^ m = 1
  rw [h1, one_zpow]

/-- Every finite cyclic group has exterior degree $1$. -/
theorem exteriorDegree_eq_one_of_isCyclic (G : Type*) [Group G] [IsCyclic G] [Finite G] :
    exteriorDegree G = 1 := by
  rw [exteriorDegree_eq_one_iff_exteriorCenter_eq_top, Subgroup.eq_top_iff']
  intro g
  rw [NonabelianExteriorSquare.mem_exteriorCenter_iff]
  exact fun y ↦ wedge_eq_one_of_isCyclic g y

/-- For a finite group $G$, $d^\otimes(G) = 1$ if and only if $Z^\otimes(G) = G$. -/
theorem tensorDegree_eq_one_iff_tensorCenter_eq_top (G : Type*) [Group G] [Finite G] :
    tensorDegree G = 1 ↔ tensorCenter G = ⊤ := by
  classical
  let _ := Fintype.ofFinite G
  rw [tensorDegree_def, ← Set.coe_ofPred, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    div_eq_one_iff_eq (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    ← Nat.cast_pow, Nat.cast_inj, sq, ← Fintype.card_prod,
    set_fintype_card_eq_univ_iff, Set.eq_univ_iff_forall]
  simp [Subgroup.eq_top_iff', mem_tensorCenter_iff, Prod.forall]

/-- Every finite abelian group has trivial tensor center: $Z^\otimes(G) = 1$. -/
theorem tensorCenter_eq_bot_of_isMulCommutative
    (G : Type*) [Group G] [IsMulCommutative G] [Finite G] :
    tensorCenter G = ⊥ := by
  classical
  let _ : CommGroup G := { ‹Group G› with mul_comm := mul_comm' }
  obtain ⟨ι, _, n, _, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' (Additive G)
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [mem_tensorCenter_iff] at hg
  have hcomp : ∀ i : ι, e (Additive.ofMul g) i = 0 := by
    intro i
    let proj : DirectSum ι (fun j ↦ ZMod (n j)) →+ ZMod (n i) :=
      { toFun := fun v ↦ v i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let φ : Additive G →+ ZMod (n i) := proj.comp e.toAddMonoidHom
    let f : G → G → Multiplicative (ZMod (n i)) :=
      fun a b ↦ Multiplicative.ofAdd (φ (Additive.ofMul a) * φ (Additive.ofMul b))
    have hf : IsCrossedBilinear f := by
      refine isCrossedBilinear_iff.mpr ⟨fun g₁ g₂ h ↦ ?_, fun g₁ h₁ h₂ ↦ ?_⟩
      · simp only [f, mul_inv_cancel_comm, ofMul_mul, map_add, add_mul]
        rw [add_comm, ofAdd_add]
      · simp only [f, mul_inv_cancel_comm, ofMul_mul, map_add, mul_add, ofAdd_add]
    let Φ : NonabelianTensorSquare G →* Multiplicative (ZMod (n i)) :=
      NonabelianTensorSquare.lift f hf
    let y : G := Additive.toMul (e.symm (DirectSum.of (fun j : ι ↦ ZMod (n j)) i 1))
    have h1 := congrArg Φ (hg y)
    rw [NonabelianTensorSquare.lift_tprod, map_one] at h1
    have hmul : φ (Additive.ofMul g) * φ (Additive.ofMul y) = 0 :=
      Multiplicative.ofAdd.injective h1
    have hy : φ (Additive.ofMul y) = 1 := by
      change (e (e.symm (DirectSum.of (fun j : ι ↦ ZMod (n j)) i 1))) i = 1
      rw [e.apply_symm_apply, DirectSum.of_eq_same]
    rwa [hy, mul_one] at hmul
  exact Additive.ofMul.injective (e.injective ((DFinsupp.ext hcomp).trans e.map_zero.symm))

/-- A finite group $G$ has tensor degree $d^\otimes(G) = 1$ if and only if $G$ is trivial. -/
theorem tensorDegree_eq_one_iff_subsingleton (G : Type*) [Group G] [Finite G] :
    tensorDegree G = 1 ↔ Subsingleton G := by
  constructor
  · intro h
    rw [tensorDegree_eq_one_iff_tensorCenter_eq_top] at h
    have hcenter : Subgroup.center G = ⊤ :=
      eq_top_iff.mpr (h ▸ tensorCenter_le_center G)
    have hcomm : IsMulCommutative G :=
      ⟨⟨fun a b ↦ Subgroup.mem_center_iff.mp (hcenter ▸ Subgroup.mem_top b) a⟩⟩
    have hbot : tensorCenter G = ⊥ := tensorCenter_eq_bot_of_isMulCommutative G
    rw [h] at hbot
    exact subsingleton_iff.mpr fun a b ↦ by
      have ha : a = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)
      rw [ha, hb]
  · intro _
    rw [tensorDegree_eq_one_iff_tensorCenter_eq_top, Subgroup.eq_top_iff']
    intro g
    rw [Subsingleton.elim g 1]
    exact (tensorCenter G).one_mem

end BoundsAndSums

end Papers.arxiv_1303_1364
