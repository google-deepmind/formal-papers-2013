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

public import Mathlib.Topology.Instances.Rat
public import Papers.arxiv_1303_1364.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fundamental Inequalities for the Tensor Degree of Finite Groups

Formalization of Section 2 of Niroomand and Russo's paper *On the tensor degree of finite groups*
(`arXiv:1303.1364`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Order decomposition $|J_2(G)| = |M(G)| \cdot |\nabla(G)|$ and index bounds on
   $[C_G(x) : C_G^\otimes(x)]$.
2. Conjugacy-class summation formula for $d^\otimes(G)$ over arbitrary class representatives.
3. Two-sided bounds comparing $d^\otimes(G)$ and $d(G)$ via $|J_2(G)|$, $|Z^\otimes(G)|$,
   $|Z(G)|$, and the smallest prime divisor $p$ of $|G|$, together with the Schur-multiplier
   corollary and the abelian bounds and asymptotic limit as $|G| \to \infty$.
4. Equality $d^\otimes(G) = d(E)$ for any Schur cover $\pi : E \to_* G$ of a finite perfect
   group $G$, instantiated on $A_5$.
5. Ordering $d^\otimes(G) \le d^\wedge(G) \le d(G)$ and structural consequences for right
   unidegree, left unidegree, and left-and-right unidegree groups.

## Main declarations

- `natCard_ker_commutatorHom_eq_mul`, `index_tensorCentralizer_le_card_ker_commutatorHom`,
  `index_tensorCentralizer_le_card_schurMultiplier_mul_card_nabla`
- `tensorDegree_eq_inv_card_mul_sum_conjClasses_rep`
- `tensorDegree_ge_of_ker_commutatorHom`, `tensorDegree_le_of_smallestPrime`,
  `tensorDegree_bounds_of_smallestPrime`, `tensorDegree_ge_of_schurMultiplier_mul_nabla`
- `tensorDegree_bounds_of_isMulCommutative`, `tensorDegree_asymptotic_of_isMulCommutative`,
  `tensorDegree_tendsto_of_isMulCommutative`
- `tensorDegree_eq_commProb_of_isSchurCover`, `exists_isSchurCover_alternating_fin_five`
- `tensorDegree_le_exteriorDegree`, `exteriorDegree_le_commProb`,
  `tensorDegree_le_exteriorDegree_le_commProb`
- `isUnicentral_of_isRightUnidegree`, `center_eq_tensorCenter_of_isLeftUnidegree`,
  `isUnicentral_and_center_eq_tensorCenter_of_isLeftAndRightUnidegree`

## Source correspondence (`main.tex`)

- Lemma 2.1 (`main.tex:118-121`, `\label{section}`): `natCard_ker_commutatorHom_eq_mul`,
  `index_tensorCentralizer_le_card_ker_commutatorHom`,
  `index_tensorCentralizer_le_card_schurMultiplier_mul_card_nabla`.
- Lemma 2.2 (`main.tex:130-134`, `\label{nice}`):
  `tensorDegree_eq_inv_card_mul_sum_conjClasses_rep`.
- Theorem 2.3 (`main.tex:144-147`, `\label{fundamental1}`):
  `tensorDegree_ge_of_ker_commutatorHom`, `tensorDegree_le_of_smallestPrime`,
  `tensorDegree_bounds_of_smallestPrime`.
- Corollary 2.4 (`main.tex:160-162`): `tensorDegree_ge_of_schurMultiplier_mul_nabla`.
- Corollary 2.5 (`main.tex:169-173`): `tensorDegree_bounds_of_isMulCommutative`,
  `tensorDegree_asymptotic_of_isMulCommutative`, `tensorDegree_tendsto_of_isMulCommutative`.
- Proposition 2.6 (`main.tex:177-179`): `tensorDegree_eq_commProb_of_isSchurCover`,
  `exists_isSchurCover_alternating_fin_five`.
- Theorem 2.7 (`main.tex:187-189`, `\label{fundamental2}`): `tensorDegree_le_exteriorDegree`,
  `exteriorDegree_le_commProb`, `tensorDegree_le_exteriorDegree_le_commProb`.
- Corollary 2.8 (`main.tex:204-205`): `isUnicentral_of_isRightUnidegree`,
  `center_eq_tensorCenter_of_isLeftUnidegree`,
  `isUnicentral_and_center_eq_tensorCenter_of_isLeftAndRightUnidegree`.
-/

public section

namespace Papers.arxiv_1303_1364

open NonabelianExteriorSquare NonabelianTensorSquare
open scoped commutatorElement

/-! ### 1. Kernel Size of `commutatorHom` and Centralizer Index Bounds -/

section CentralizerIndexBounds

private def kerCommutatorHomToExterior (G : Type*) [Group G] :
    (NonabelianTensorSquare.commutatorHom (G := G)).ker →*
      (NonabelianExteriorSquare.commutatorHom (G := G)).ker where
  toFun t := ⟨toExteriorSquare t.1, by
    rw [MonoidHom.mem_ker]
    have hcomp := DFunLike.congr_fun
      (NonabelianTensorSquare.commutatorHom_comp_toExteriorSquare (G := G)) t.1
    simpa [MonoidHom.mem_ker.mp t.2] using hcomp⟩
  map_one' := Subtype.ext (map_one toExteriorSquare)
  map_mul' a b := Subtype.ext (map_mul toExteriorSquare a.1 b.1)

private lemma kerCommutatorHomToExterior_surjective (G : Type*) [Group G] :
    Function.Surjective (kerCommutatorHomToExterior G) := by
  rintro ⟨y, hy⟩
  obtain ⟨t, rfl⟩ := NonabelianTensorSquare.toExteriorSquare_surjective y
  have ht : t ∈ (NonabelianTensorSquare.commutatorHom (G := G)).ker := by
    rw [MonoidHom.mem_ker,
      ← DFunLike.congr_fun
        (NonabelianTensorSquare.commutatorHom_comp_toExteriorSquare (G := G)) t]
    exact MonoidHom.mem_ker.mp hy
  exact ⟨⟨t, ht⟩, rfl⟩

private def kerOfKerCommutatorHomToExteriorEquiv (G : Type*) [Group G] :
    (kerCommutatorHomToExterior G).ker ≃* NonabelianTensorSquare.nablaSubgroup G where
  toFun t := ⟨t.1.1, by
    rw [← NonabelianTensorSquare.ker_toExteriorSquare, MonoidHom.mem_ker]
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp t.2)⟩
  invFun n := ⟨⟨n.1, NonabelianTensorSquare.nablaSubgroup_le_ker_commutatorHom n.2⟩,
    Subtype.ext (by
      have hn : n.1 ∈ (NonabelianTensorSquare.toExteriorSquare (G := G)).ker := by
        rw [NonabelianTensorSquare.ker_toExteriorSquare]
        exact n.2
      exact MonoidHom.mem_ker.mp hn)⟩
  left_inv t := by ext; rfl
  right_inv n := by ext; rfl
  map_mul' a b := by ext; rfl

/-- For any group $G$, $|J_2(G)| = |M(G)| \cdot |\nabla(G)|$. -/
theorem natCard_ker_commutatorHom_eq_mul (G : Type*) [Group G] :
    Nat.card (NonabelianTensorSquare.commutatorHom (G := G)).ker =
      Nat.card (Group.SchurMultiplier G) *
        Nat.card (NonabelianTensorSquare.nablaSubgroup G) := by
  let φ := kerCommutatorHomToExterior G
  have hcard_ker : Nat.card φ.ker = Nat.card (NonabelianTensorSquare.nablaSubgroup G) :=
    Nat.card_congr (kerOfKerCommutatorHomToExteriorEquiv G).toEquiv
  have hcard_idx : φ.ker.index =
      Nat.card (NonabelianExteriorSquare.commutatorHom (G := G)).ker := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective φ
        (kerCommutatorHomToExterior_surjective G)).toEquiv
  have hcard_schur :
      Nat.card (NonabelianExteriorSquare.commutatorHom (G := G)).ker =
        Nat.card (Group.SchurMultiplier G) := by
    calc Nat.card (NonabelianExteriorSquare.commutatorHom (G := G)).ker
        = Nat.card (Multiplicative (Group.SchurMultiplier G)) :=
          Nat.card_congr
            (NonabelianExteriorSquare.kerCommutatorHomMulEquivSchurMultiplier G).toEquiv
      _ = Nat.card (Group.SchurMultiplier G) := Nat.card_congr Multiplicative.toAdd
  calc Nat.card (NonabelianTensorSquare.commutatorHom (G := G)).ker
      = Nat.card φ.ker * φ.ker.index := φ.ker.card_mul_index.symm
    _ = Nat.card (NonabelianTensorSquare.nablaSubgroup G) *
          Nat.card (Group.SchurMultiplier G) := by rw [hcard_ker, hcard_idx, hcard_schur]
    _ = Nat.card (Group.SchurMultiplier G) *
          Nat.card (NonabelianTensorSquare.nablaSubgroup G) := mul_comm _ _

private lemma tprod_mul_left_of_mem_centralizer {G : Type*} [Group G] {x a b : G}
    (ha : a ∈ Subgroup.centralizer {x}) (hb : b ∈ Subgroup.centralizer {x}) :
    tprod (a * b) x = tprod a x * tprod b x := by
  have hax : x * a = a * x := Subgroup.mem_centralizer_iff.mp ha x rfl
  have hbx : x * b = b * x := Subgroup.mem_centralizer_iff.mp hb x rfl
  have hax_conj : a * x * a⁻¹ = x := by rw [← hax, mul_inv_cancel_right]
  have hxa_conj : x * a * x⁻¹ = a := by rw [hax, mul_inv_cancel_right]
  have hxb_conj : x * b * x⁻¹ = b := by rw [hbx, mul_inv_cancel_right]
  have hcomm_bx_ax : tprod b x * tprod a x = tprod a x * tprod b x := by
    rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_tprod_tprod,
      commutatorElement_eq_one_iff_mul_comm.mpr hbx.symm, tprod_one_left]
  have hcomm_ab_bx : tprod a b * tprod b x = tprod b x * tprod a b := by
    rw [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_tprod_tprod,
      commutatorElement_eq_one_iff_mul_comm.mpr hbx.symm, tprod_one_right]
  have hcomm_ab_x : tprod ⁅a, b⁆ x = 1 := by
    have hx_smul : x • (tprod a b)⁻¹ = (tprod a b)⁻¹ := by
      rw [smul_inv', smul_tprod, hxa_conj, hxb_conj]
    rw [tprod_commutatorElement_left a b x, hx_smul, mul_inv_cancel]
  have hpeiff : ⁅a, b⁆ • tprod b x = tprod b x := by
    have h1 := smul_tprod_mul_tprod_eq a b
      ((b * a)⁻¹ * b * (b * a)) ((b * a)⁻¹ * x * (b * a))
    have ht : tprod ((b * a)⁻¹ * b * (b * a)) ((b * a)⁻¹ * x * (b * a)) =
        (b * a)⁻¹ • tprod b x := by rw [smul_tprod, inv_inv]
    have hcomm : (a * b) * (b * a)⁻¹ = ⁅a, b⁆ := by rw [commutatorElement_def]; group
    rw [ht, smul_inv_smul, smul_smul, hcomm, hcomm_ab_bx] at h1
    exact mul_right_cancel h1
  have hconj : tprod (a * b * a⁻¹) x = tprod b x := by
    have hab : a * b * a⁻¹ = ⁅a, b⁆ * b := by rw [commutatorElement_def, inv_mul_cancel_right]
    rw [hab, tprod_mul_left, ← smul_tprod, hpeiff, hcomm_ab_x, mul_one]
  rw [tprod_mul_left a b x, hax_conj, hconj, hcomm_bx_ax]

/-- For every element $x$ of a finite group $G$, the index $[C_G(x) : C_G^\otimes(x)]$ is at
most $|J_2(G)|$. -/
theorem index_tensorCentralizer_le_card_ker_commutatorHom (G : Type*) [Group G] [Finite G]
    (x : G) :
    ((tensorCentralizer G x).subgroupOf (Subgroup.centralizer {x})).index ≤
      Nat.card (NonabelianTensorSquare.commutatorHom (G := G)).ker := by
  let φ : Subgroup.centralizer {x} →*
      (NonabelianTensorSquare.commutatorHom (G := G)).ker :=
    { toFun a := ⟨tprod a.1 x, by
        rw [MonoidHom.mem_ker, commutatorHom_tprod, commutatorElement_eq_one_iff_mul_comm]
        exact (Subgroup.mem_centralizer_iff.mp a.2 x rfl).symm⟩
      map_one' := Subtype.ext (tprod_one_left x)
      map_mul' a b := Subtype.ext (tprod_mul_left_of_mem_centralizer a.2 b.2) }
  have hker : φ.ker = (tensorCentralizer G x).subgroupOf (Subgroup.centralizer {x}) := by
    ext a
    simp [φ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_tensorCentralizer_iff]
  rw [← hker, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
  exact Subgroup.card_le_card_group φ.range

/-- For every element $x$ of a finite group $G$, the index $[C_G(x) : C_G^\otimes(x)]$ is at
most $|M(G)| \cdot |\nabla(G)|$. -/
theorem index_tensorCentralizer_le_card_schurMultiplier_mul_card_nabla
    (G : Type*) [Group G] [Finite G] (x : G) :
    ((tensorCentralizer G x).subgroupOf (Subgroup.centralizer {x})).index ≤
      Nat.card (Group.SchurMultiplier G) *
        Nat.card (NonabelianTensorSquare.nablaSubgroup G) := by
  rw [← natCard_ker_commutatorHom_eq_mul G]
  exact index_tensorCentralizer_le_card_ker_commutatorHom G x

end CentralizerIndexBounds

/-! ### 2. Conjugacy-Class Summation Over Representatives -/

section ConjugacyRepresentatives

private lemma mk_out_conjClasses {G : Type*} [Group G] (c : ConjClasses G) :
    ConjClasses.mk (Quotient.out (s := IsConj.setoid G) c) = c :=
  Quotient.out_eq (s := IsConj.setoid G) c

private lemma card_centralizer_conj (G : Type*) [Group G] (g x : G) :
    Nat.card (Subgroup.centralizer {g * x * g⁻¹}) = Nat.card (Subgroup.centralizer {x}) := by
  have heq : Subgroup.centralizer {g * x * g⁻¹} =
      (Subgroup.centralizer {x}).map (MulAut.conj g).toMonoidHom := by
    ext y
    rw [Subgroup.mem_map, Subgroup.mem_centralizer_iff]
    constructor
    · intro hy
      refine ⟨g⁻¹ * y * g, ?_, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      have hcomm := hy (g * x * g⁻¹) rfl
      calc x * (g⁻¹ * y * g) = g⁻¹ * (g * x * g⁻¹ * y) * g := by group
        _ = g⁻¹ * (y * (g * x * g⁻¹)) * g := by rw [hcomm]
        _ = g⁻¹ * y * g * x := by group
    · rintro ⟨a, ha, rfl⟩ m hm
      rw [Set.mem_singleton_iff.mp hm, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have hcomm := Subgroup.mem_centralizer_iff.mp ha x rfl
      calc g * x * g⁻¹ * (g * a * g⁻¹) = g * (x * a) * g⁻¹ := by group
        _ = g * (a * x) * g⁻¹ := by rw [hcomm]
        _ = g * a * g⁻¹ * (g * x * g⁻¹) := by group
  rw [heq]
  exact (Nat.card_congr
    ((Subgroup.centralizer {x}).equivMapOfInjective (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).toEquiv).symm

/-- Conjugacy-class summation formula for the tensor degree with respect to any system of
conjugacy class representatives `rep : Fin k → G`. -/
theorem tensorDegree_eq_inv_card_mul_sum_conjClasses_rep {G : Type*} [Group G] [Finite G]
    {k : ℕ} (rep : Fin k → G)
    (hrep : Function.Bijective (fun i ↦ ConjClasses.mk (rep i))) :
    tensorDegree G =
      (Nat.card G : ℚ)⁻¹ *
        ∑ i : Fin k,
          (Nat.card (tensorCentralizer G (rep i)) : ℚ) /
            (Nat.card (Subgroup.centralizer {rep i}) : ℚ) := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [tensorDegree_eq_inv_card_mul_sum_conjClasses G]
  congr 1
  refine (Fintype.sum_equiv (Equiv.ofBijective _ hrep) _ _ fun i ↦ ?_).symm
  have hconj : IsConj (rep i) (Quotient.out (s := IsConj.setoid G) (ConjClasses.mk (rep i))) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_out_conjClasses]
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  change (Nat.card (tensorCentralizer G (rep i)) : ℚ) /
      (Nat.card (Subgroup.centralizer {rep i}) : ℚ) =
    (Nat.card (tensorCentralizer G (ConjClasses.mk (rep i)).out) : ℚ) /
      (Nat.card (Subgroup.centralizer {(ConjClasses.mk (rep i)).out}) : ℚ)
  rw [← hg, card_tensorCentralizer_conj G g (rep i), card_centralizer_conj G g (rep i)]

end ConjugacyRepresentatives

/-! ### 3. Two-Sided Bounds, Schur-Multiplier Bound, and Abelian Asymptotics -/

section BoundsAndAsymptotics

private lemma conjClasses_out_mem_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) :
    Quotient.out (s := IsConj.setoid G) (ConjClasses.mk z) = z := by
  have hconj : IsConj z (Quotient.out (s := IsConj.setoid G) (ConjClasses.mk z)) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_out_conjClasses]
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  rw [← hg, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]

private lemma card_filter_conjClasses_out_mem {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH : H ≤ Subgroup.center G) [Fintype (ConjClasses G)]
    [DecidablePred fun c : ConjClasses G ↦ Quotient.out (s := IsConj.setoid G) c ∈ H] :
    (Finset.univ.filter fun c : ConjClasses G ↦
      Quotient.out (s := IsConj.setoid G) c ∈ H).card = Nat.card H := by
  let _ : Fintype H := Fintype.ofFinite _
  let e : H ≃ { c : ConjClasses G // Quotient.out (s := IsConj.setoid G) c ∈ H } :=
    { toFun z := ⟨ConjClasses.mk z.1, by rw [conjClasses_out_mem_center (hH z.2)]; exact z.2⟩
      invFun c := ⟨Quotient.out (s := IsConj.setoid G) c.1, c.2⟩
      left_inv z := Subtype.ext (conjClasses_out_mem_center (hH z.2))
      right_inv c := Subtype.ext (Quotient.out_eq (s := IsConj.setoid G) c.1) }
  rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
  exact (Fintype.card_congr e).symm

private lemma card_le_card_conjClasses_of_le_center {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH : H ≤ Subgroup.center G) :
    Nat.card H ≤ Nat.card (ConjClasses G) := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [← card_filter_conjClasses_out_mem H hH, Nat.card_eq_fintype_card]
  exact Finset.card_filter_le _ _

private lemma centralizer_eq_top_of_mem_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) : Subgroup.centralizer {z} = ⊤ := by
  ext y
  simp [Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff.mp hz y]

private lemma tensorCentralizer_eq_top_iff {G : Type*} [Group G] {x : G} :
    tensorCentralizer G x = ⊤ ↔ x ∈ tensorCenter G := by
  rw [Subgroup.eq_top_iff', mem_tensorCenter_iff]
  refine ⟨fun h y ↦ (tprod_eq_one_iff_swap x y).mpr (mem_tensorCentralizer_iff.mp (h y)),
    fun h a ↦ mem_tensorCentralizer_iff.mpr ((tprod_eq_one_iff_swap a x).mpr (h a))⟩

private lemma card_tensorCentralizer_div_card_centralizer_eq_inv_index {G : Type*} [Group G]
    [Finite G] (x : G) :
    (Nat.card (tensorCentralizer G x) : ℚ) / (Nat.card (Subgroup.centralizer {x}) : ℚ) =
      (((tensorCentralizer G x).subgroupOf (Subgroup.centralizer {x})).index : ℚ)⁻¹ := by
  let H := (tensorCentralizer G x).subgroupOf (Subgroup.centralizer {x})
  have hle := tensorCentralizer_le_centralizer G x
  have hcardH : Nat.card H = Nat.card (tensorCentralizer G x) :=
    Nat.card_congr
      { toFun a := ⟨a.1.1, Subgroup.mem_subgroupOf.mp a.2⟩
        invFun a := ⟨⟨a.1, hle a.2⟩, Subgroup.mem_subgroupOf.mpr a.2⟩
        left_inv a := by ext; rfl
        right_inv a := by ext; rfl }
  have hmul : Nat.card (tensorCentralizer G x) * H.index =
      Nat.card (Subgroup.centralizer {x}) := by rw [← hcardH]; exact H.card_mul_index
  have hH_pos : (Nat.card (tensorCentralizer G x) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hidx_pos : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  have hmulq : (Nat.card (tensorCentralizer G x) : ℚ) * (H.index : ℚ) =
      (Nat.card (Subgroup.centralizer {x}) : ℚ) := by exact_mod_cast hmul
  change (Nat.card (tensorCentralizer G x) : ℚ) / (Nat.card (Subgroup.centralizer {x}) : ℚ) =
    (H.index : ℚ)⁻¹
  rw [← hmulq]
  field_simp

private lemma filter_conjClasses_center_and_tensorCenter (G : Type*) [Group G]
    [Fintype (ConjClasses G)] [DecidablePred fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G]
    [DecidablePred fun c : ConjClasses G ↦ c.out ∈ tensorCenter G] :
    (Finset.univ.filter fun c : ConjClasses G ↦
        c.out ∈ Subgroup.center G ∧ c.out ∈ tensorCenter G) =
      Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hc ↦ tensorCenter_le_center G hc

/-- Lower bound for the tensor degree of any finite group $G$:
$$\frac{d(G)}{|J_2(G)|} + \frac{|Z^\otimes(G)|}{|G|} \left(1 - \frac{1}{|J_2(G)|}\right)
\le d^\otimes(G).$$ -/
theorem tensorDegree_ge_of_ker_commutatorHom (G : Type*) [Group G] [Finite G] :
    commProb G / (Nat.card (NonabelianTensorSquare.commutatorHom (G := G)).ker : ℚ) +
      (Nat.card (tensorCenter G) : ℚ) / (Nat.card G : ℚ) *
        (1 - 1 / (Nat.card (NonabelianTensorSquare.commutatorHom (G := G)).ker : ℚ)) ≤
      tensorDegree G := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  let J := (NonabelianTensorSquare.commutatorHom (G := G)).ker
  have hJ_pos : (0 : ℚ) < Nat.card J := Nat.cast_pos.mpr Finite.card_pos
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Finite.card_pos
  have hZ_le_k : Nat.card (tensorCenter G) ≤ Nat.card (ConjClasses G) :=
    card_le_card_conjClasses_of_le_center (tensorCenter G) (tensorCenter_le_center G)
  let f : ConjClasses G → ℚ := fun c ↦
    (Nat.card (tensorCentralizer G c.out) : ℚ) /
      (Nat.card (Subgroup.centralizer {c.out}) : ℚ)
  have hterm_mem : ∀ c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G),
      (1 : ℚ) ≤ f c := by
    intro c hc
    have hc_mem := (Finset.mem_filter.mp hc).2
    simp only [f, tensorCentralizer_eq_top_iff.mpr hc_mem,
      centralizer_eq_top_of_mem_center (tensorCenter_le_center G hc_mem), Subgroup.card_top,
      div_self hG_pos.ne', le_refl]
  have hterm_not : ∀ c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ tensorCenter G),
      (Nat.card J : ℚ)⁻¹ ≤ f c := by
    intro c _
    dsimp only [f]
    rw [card_tensorCentralizer_div_card_centralizer_eq_inv_index]
    have hidx_pos : (0 : ℚ) <
        ((tensorCentralizer G c.out).subgroupOf (Subgroup.centralizer {c.out})).index :=
      Nat.cast_pos.mpr Subgroup.index_ne_zero_of_finite.bot_lt
    exact (inv_le_inv₀ hJ_pos hidx_pos).mpr
      (by exact_mod_cast index_tensorCentralizer_le_card_ker_commutatorHom G c.out)
  have hcard1 : (Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G)).card =
      Nat.card (tensorCenter G) :=
    card_filter_conjClasses_out_mem (tensorCenter G) (tensorCenter_le_center G)
  have hcard2 : (Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ tensorCenter G)).card =
      Nat.card (ConjClasses G) - Nat.card (tensorCenter G) := by
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun c : ConjClasses G ↦ c.out ∈ tensorCenter G)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard1] at hs; omega
  have hsum_ge : (Nat.card (tensorCenter G) : ℚ) * 1 +
      ((Nat.card (ConjClasses G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) * (Nat.card J : ℚ)⁻¹ ≤
      ∑ c : ConjClasses G, f c := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G) f]
    refine add_le_add ?_ ?_
    · calc (Nat.card (tensorCenter G) : ℚ) * 1
          = ∑ _c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G),
              (1 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, hcard1]
        _ ≤ _ := Finset.sum_le_sum hterm_mem
    · calc ((Nat.card (ConjClasses G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) *
              (Nat.card J : ℚ)⁻¹
          = ∑ _c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ tensorCenter G),
              (Nat.card J : ℚ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard2, Nat.cast_sub hZ_le_k]
        _ ≤ _ := Finset.sum_le_sum hterm_not
  rw [tensorDegree_eq_inv_card_mul_sum_conjClasses G]
  have hmul_le := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hG_pos.le)
  refine le_trans ?_ hmul_le
  rw [commProb_def']
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := hG_pos.ne'
  have hJ_ne : (Nat.card J : ℚ) ≠ 0 := hJ_pos.ne'
  dsimp only [J] at hJ_ne ⊢
  field_simp
  exact le_of_eq (by ring)

/-- Upper bound for the tensor degree of any nontrivial finite group $G$ with smallest prime
divisor $p$ of $|G|$:
$$d^\otimes(G) \le d(G) - \left(1 - \frac{1}{p}\right)
\left(\frac{|Z(G)| - |Z^\otimes(G)|}{|G|}\right).$$ -/
theorem tensorDegree_le_of_smallestPrime (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    tensorDegree G ≤
      commProb G -
        (1 - 1 / ((Nat.card G).minFac : ℚ)) *
          (((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) /
            (Nat.card G : ℚ)) := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  let p : ℕ := (Nat.card G).minFac
  have hp_prime : p.Prime := Nat.minFac_prime Finite.one_lt_card.ne'
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Finite.card_pos
  have hZ_le_center : Nat.card (tensorCenter G) ≤ Nat.card (Subgroup.center G) :=
    Subgroup.card_le_of_le (tensorCenter_le_center G)
  have hcenter_le_k : Nat.card (Subgroup.center G) ≤ Nat.card (ConjClasses G) :=
    card_le_card_conjClasses_of_le_center (Subgroup.center G) le_rfl
  let f : ConjClasses G → ℚ := fun c ↦
    (Nat.card (tensorCentralizer G c.out) : ℚ) /
      (Nat.card (Subgroup.centralizer {c.out}) : ℚ)
  have hf_le_one : ∀ c : ConjClasses G, f c ≤ 1 := fun c ↦
    div_le_one_of_le₀
      (by exact_mod_cast Subgroup.card_le_of_le (tensorCentralizer_le_centralizer G c.out))
      (Nat.cast_nonneg _)
  have hf_mid : ∀ c ∈ Finset.univ.filter
      (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G ∧ c.out ∉ tensorCenter G),
      f c ≤ 1 / (p : ℚ) := by
    intro c hc
    obtain ⟨hc_Z, hc_nTZ⟩ := (Finset.mem_filter.mp hc).2
    have htop_card : Nat.card (Subgroup.centralizer {c.out}) = Nat.card G := by
      rw [centralizer_eq_top_of_mem_center hc_Z, Subgroup.card_top]
    have hidx_gt : 1 < (tensorCentralizer G c.out).index :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Subgroup.index_ne_zero_of_finite,
        mt Subgroup.index_eq_one.mp (mt tensorCentralizer_eq_top_iff.mp hc_nTZ)⟩
    have hp_le_idx : p ≤ (tensorCentralizer G c.out).index :=
      Nat.minFac_le_of_dvd hidx_gt (tensorCentralizer G c.out).index_dvd_card
    have hmulq : (Nat.card (tensorCentralizer G c.out) : ℚ) *
        ((tensorCentralizer G c.out).index : ℚ) = (Nat.card G : ℚ) := by
      exact_mod_cast (tensorCentralizer G c.out).card_mul_index
    have hidx_pos : (0 : ℚ) < (tensorCentralizer G c.out).index :=
      Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hidx_gt)
    have htc_ne : (Nat.card (tensorCentralizer G c.out) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Finite.card_pos.ne'
    dsimp only [f]
    rw [htop_card, ← hmulq, div_mul_eq_div_div, div_self htc_ne, one_div, one_div]
    exact (inv_le_inv₀ hidx_pos hp_pos).mpr (by exact_mod_cast hp_le_idx)
  have hsplit2 :
      (∑ c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G), f c) =
      (∑ c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G), f c) +
      (∑ c ∈ Finset.univ.filter
        (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G ∧ c.out ∉ tensorCenter G), f c) := by
    have hs := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G))
      (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G) f).symm
    rwa [Finset.filter_filter, Finset.filter_filter,
      filter_conjClasses_center_and_tensorCenter G] at hs
  have hcard_tz : (Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G)).card =
      Nat.card (tensorCenter G) :=
    card_filter_conjClasses_out_mem (tensorCenter G) (tensorCenter_le_center G)
  have hcard_Z : (Finset.univ.filter
      (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G)).card =
      Nat.card (Subgroup.center G) :=
    card_filter_conjClasses_out_mem (Subgroup.center G) le_rfl
  have hcard_mid : (Finset.univ.filter
      (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G ∧ c.out ∉ tensorCenter G)).card =
      Nat.card (Subgroup.center G) - Nat.card (tensorCenter G) := by
    have hs := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G))
      (p := fun c : ConjClasses G ↦ c.out ∈ tensorCenter G)
    rw [Finset.filter_filter, Finset.filter_filter, hcard_Z,
      filter_conjClasses_center_and_tensorCenter G, hcard_tz] at hs
    omega
  have hcard_out : (Finset.univ.filter
      (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G)).card =
      Nat.card (ConjClasses G) - Nat.card (Subgroup.center G) := by
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_Z] at hs; omega
  have hsum_le : ∑ c : ConjClasses G, f c ≤
      (Nat.card (tensorCenter G) : ℚ) * 1 +
      ((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) * (1 / (p : ℚ)) +
      ((Nat.card (ConjClasses G) : ℚ) - (Nat.card (Subgroup.center G) : ℚ)) * 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G) f, hsplit2]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · calc _ ≤ ∑ _c ∈ Finset.univ.filter
              (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G), (1 : ℚ) :=
            Finset.sum_le_sum fun c _ ↦ hf_le_one c
        _ = (Nat.card (tensorCenter G) : ℚ) * 1 := by rw [Finset.sum_const, nsmul_eq_mul, hcard_tz]
    · calc _ ≤ ∑ _c ∈ Finset.univ.filter
              (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G ∧ c.out ∉ tensorCenter G),
              (1 / (p : ℚ)) := Finset.sum_le_sum hf_mid
        _ = ((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) *
              (1 / (p : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_mid, Nat.cast_sub hZ_le_center]
    · calc _ ≤ ∑ _c ∈ Finset.univ.filter
              (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G), (1 : ℚ) :=
            Finset.sum_le_sum fun c _ ↦ hf_le_one c
        _ = ((Nat.card (ConjClasses G) : ℚ) - (Nat.card (Subgroup.center G) : ℚ)) * 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_out, Nat.cast_sub hcenter_le_k]
  rw [tensorDegree_eq_inv_card_mul_sum_conjClasses G]
  refine le_trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hG_pos.le)) ?_
  rw [commProb_def']
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := hG_pos.ne'
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  change (Nat.card G : ℚ)⁻¹ * _ ≤ _ - (1 - 1 / (p : ℚ)) * _
  field_simp
  linarith

/-- Two-sided inequality comparing $d^\otimes(G)$ and $d(G)$ for a nontrivial finite group $G$.
-/
theorem tensorDegree_bounds_of_smallestPrime (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    commProb G / (Nat.card (NonabelianTensorSquare.commutatorHom (G := G)).ker : ℚ) +
      (Nat.card (tensorCenter G) : ℚ) / (Nat.card G : ℚ) *
        (1 - 1 / (Nat.card (NonabelianTensorSquare.commutatorHom (G := G)).ker : ℚ)) ≤
      tensorDegree G ∧
    tensorDegree G ≤
      commProb G -
        (1 - 1 / ((Nat.card G).minFac : ℚ)) *
          (((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) /
            (Nat.card G : ℚ)) :=
  ⟨tensorDegree_ge_of_ker_commutatorHom G, tensorDegree_le_of_smallestPrime G⟩

/-- Schur-multiplier lower bound for the tensor degree of any finite group $G$:
$$\frac{d(G)}{|M(G)|\,|\nabla(G)|} + \frac{|Z^\otimes(G)|}{|G|}
\left(1 - \frac{1}{|M(G)|\,|\nabla(G)|}\right) \le d^\otimes(G).$$ -/
theorem tensorDegree_ge_of_schurMultiplier_mul_nabla (G : Type*) [Group G] [Finite G] :
    commProb G /
      ((Nat.card (Group.SchurMultiplier G) : ℚ) *
        (Nat.card (NonabelianTensorSquare.nablaSubgroup G) : ℚ)) +
      (Nat.card (tensorCenter G) : ℚ) / (Nat.card G : ℚ) *
        (1 - 1 / ((Nat.card (Group.SchurMultiplier G) : ℚ) *
          (Nat.card (NonabelianTensorSquare.nablaSubgroup G) : ℚ))) ≤
      tensorDegree G := by
  have h := tensorDegree_ge_of_ker_commutatorHom G
  rwa [natCard_ker_commutatorHom_eq_mul G, Nat.cast_mul] at h

/-- Two-sided bounds for the tensor degree of a nontrivial finite abelian group $G$:
$$\frac{1}{|G|} + \frac{|G| - 1}{|G|\,|G \otimes G|} \le d^\otimes(G)
\le \frac{1}{p} + \frac{p - 1}{p\,|G|}.$$ -/
theorem tensorDegree_bounds_of_isMulCommutative (G : Type*) [Group G] [IsMulCommutative G]
    [Finite G] [Nontrivial G] :
    1 / (Nat.card G : ℚ) +
      ((Nat.card G : ℚ) - 1) / ((Nat.card G : ℚ) * (Nat.card (NonabelianTensorSquare G) : ℚ)) ≤
      tensorDegree G ∧
    tensorDegree G ≤
      1 / ((Nat.card G).minFac : ℚ) +
        (((Nat.card G).minFac : ℚ) - 1) /
          (((Nat.card G).minFac : ℚ) * (Nat.card G : ℚ)) := by
  have hTZ : tensorCenter G = ⊥ := tensorCenter_eq_bot_of_isMulCommutative G
  have hTZ_card : Nat.card (tensorCenter G) = 1 := by rw [hTZ, Subgroup.card_bot]
  have hZ : Subgroup.center G = ⊤ := Subgroup.center_eq_top
  have hZ_card : Nat.card (Subgroup.center G) = Nat.card G := by rw [hZ, Subgroup.card_top]
  have hcp : commProb G = 1 := commProb_eq_one
  have hker : (NonabelianTensorSquare.commutatorHom (G := G)).ker = ⊤ := by
    rw [eq_top_iff]
    rintro t -
    rw [MonoidHom.mem_ker]
    have htriv : NonabelianTensorSquare.commutatorHom (G := G) = 1 := by
      refine NonabelianTensorSquare.hom_ext fun g h ↦ ?_
      rw [commutatorHom_tprod, MonoidHom.one_apply, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm' g h
    exact DFunLike.congr_fun htriv t
  have hker_card : Nat.card (NonabelianTensorSquare.commutatorHom (G := G)).ker =
      Nat.card (NonabelianTensorSquare G) := by
    rw [hker, Subgroup.card_top]
  have hbounds := tensorDegree_bounds_of_smallestPrime G
  rw [hcp, hTZ_card, hZ_card, hker_card] at hbounds
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hT_ne : (Nat.card (NonabelianTensorSquare G) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hp_ne : ((Nat.card G).minFac : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.minFac_prime Finite.one_lt_card.ne').ne_zero
  constructor
  · refine le_trans ?_ hbounds.1
    field_simp
    norm_num
    ring_nf
    norm_num
  · refine le_trans hbounds.2 ?_
    field_simp
    ring_nf
    norm_num

/-- Uniform asymptotic upper bound for nontrivial finite abelian groups: for every $\varepsilon > 0$
there exists $N$ such that $|G| > N$ implies $0 \le d^\otimes(G) \le 1/p + \varepsilon$. -/
theorem tensorDegree_asymptotic_of_isMulCommutative :
    ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ (G : Type*) [Group G] [IsMulCommutative G]
      [Finite G] [Nontrivial G], N < Nat.card G →
      0 ≤ tensorDegree G ∧ tensorDegree G ≤ 1 / ((Nat.card G).minFac : ℚ) + ε := by
  intro ε hε
  refine ⟨Nat.ceil ε⁻¹, fun G _ _ _ _ hN ↦ ⟨tensorDegree_nonneg G, ?_⟩⟩
  have hupper := (tensorDegree_bounds_of_isMulCommutative G).2
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Finite.card_pos
  have hp_pos : (0 : ℚ) < (Nat.card G).minFac :=
    Nat.cast_pos.mpr (Nat.minFac_prime Finite.one_lt_card.ne').pos
  have hrem_le : (((Nat.card G).minFac : ℚ) - 1) /
      (((Nat.card G).minFac : ℚ) * (Nat.card G : ℚ)) ≤ 1 / (Nat.card G : ℚ) := by
    rw [div_le_div_iff₀ (mul_pos hp_pos hG_pos) hG_pos]
    nlinarith
  have hinv_lt : 1 / (Nat.card G : ℚ) < ε := by
    have hceil : ε⁻¹ ≤ (Nat.ceil ε⁻¹ : ℚ) := Nat.le_ceil ε⁻¹
    have hlt : ε⁻¹ < (Nat.card G : ℚ) := lt_of_le_of_lt hceil (by exact_mod_cast hN)
    rw [one_div]
    exact (inv_lt_comm₀ hG_pos hε).mpr hlt
  linarith

/-- Sequence limit form of the abelian asymptotic upper bound: as $|G_n| \to \infty$,
$\max(0, d^\otimes(G_n) - 1/p_n) \to 0$. -/
theorem tensorDegree_tendsto_of_isMulCommutative (G : ℕ → Type*) [∀ n, Group (G n)]
    [∀ n, IsMulCommutative (G n)] [∀ n, Finite (G n)] [∀ n, Nontrivial (G n)]
    (hG : Filter.Tendsto (fun n ↦ Nat.card (G n)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ max (0 : ℚ) (tensorDegree (G n) - 1 / ((Nat.card (G n)).minFac : ℚ)))
      Filter.atTop (nhds 0) := by
  have hupper_tendsto :
      Filter.Tendsto (fun n ↦ 1 / (Nat.card (G n) : ℚ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
    (fun n ↦ le_max_left _ _) (fun n ↦ max_le ?_ ?_)
  · positivity
  · have hbound := (tensorDegree_bounds_of_isMulCommutative (G n)).2
    have hG_pos : (0 : ℚ) < Nat.card (G n) := Nat.cast_pos.mpr Finite.card_pos
    have hp_pos : (0 : ℚ) < (Nat.card (G n)).minFac :=
      Nat.cast_pos.mpr (Nat.minFac_prime Finite.one_lt_card.ne').pos
    have hrem_le : (((Nat.card (G n)).minFac : ℚ) - 1) /
        (((Nat.card (G n)).minFac : ℚ) * (Nat.card (G n) : ℚ)) ≤ 1 / (Nat.card (G n) : ℚ) := by
      rw [div_le_div_iff₀ (mul_pos hp_pos hG_pos) hG_pos]
      nlinarith
    linarith

end BoundsAndAsymptotics

/-! ### 4. Schur Covers of Perfect Groups -/

section SchurCover

universe u v

private lemma mulEquiv_commutatorHom_of_isSchurCover {G : Type u} {E : Type v}
    [Group G] [Finite G] [Group.IsPerfect G] [Group E] (π : E →* G) (hπ : IsSchurCover π) :
    let hU := NonabelianTensorSquare.isUniversalCentralExtension_commutatorHom.{u, v} (G := G)
    let hstem := (isSchurCover_iff.mp hπ).1
    Function.Bijective (hU.lift hstem.toIsCentralExtension) := by
  obtain ⟨hstem, ⟨heKer⟩⟩ := isSchurCover_iff.mp hπ
  have hU := NonabelianTensorSquare.isUniversalCentralExtension_commutatorHom.{u, v} (G := G)
  let φ : NonabelianTensorSquare G →* E := hU.lift hstem.toIsCentralExtension
  have hφ_surj : Function.Surjective φ := hU.lift_surjective_of_isStemExtension hstem
  let _ : Finite E := Finite.of_surjective φ hφ_surj
  let _ := Fintype.ofFinite (NonabelianTensorSquare G)
  let _ := Fintype.ofFinite E
  have hnabla : NonabelianTensorSquare.nablaSubgroup G = ⊥ :=
    NonabelianTensorSquare.nablaSubgroup_eq_bot_of_isPerfect G
  have hcard_T : Nat.card (NonabelianTensorSquare G) =
      Nat.card (Group.SchurMultiplier G) * Nat.card G := by
    rw [NonabelianTensorSquare.natCard_eq_mul_nablaSubgroup G, hnabla, Subgroup.card_bot,
      mul_one, NonabelianExteriorSquare.natCard_eq_mul G,
      Group.IsPerfect.commutator_eq_top (G := G), Subgroup.card_top]
  have hcard_ker : Nat.card π.ker = Nat.card (Group.SchurMultiplier G) := by
    calc Nat.card π.ker = Nat.card (Multiplicative (Group.SchurMultiplier G)) :=
          Nat.card_congr heKer.toEquiv
      _ = Nat.card (Group.SchurMultiplier G) := Nat.card_congr Multiplicative.toAdd
  have hcard_idx : π.ker.index = Nat.card G := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hstem.surjective).toEquiv
  have hcard_E : Nat.card E = Nat.card (Group.SchurMultiplier G) * Nat.card G := by
    rw [← π.ker.card_mul_index, hcard_ker, hcard_idx]
  have hcard_eq : Fintype.card (NonabelianTensorSquare G) = Fintype.card E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcard_T.trans hcard_E.symm
  exact (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hcard_eq⟩

/-- For any finite perfect group $G$ and any Schur cover $\pi : E \to_* G$, the tensor degree
of $G$ equals the commuting probability of $E$: $d^\otimes(G) = d(E)$. -/
theorem tensorDegree_eq_commProb_of_isSchurCover {G : Type u} {E : Type v}
    [Group G] [Finite G] [Group.IsPerfect G] [Group E] (π : E →* G) (hπ : IsSchurCover π) :
    tensorDegree G = commProb E := by
  obtain ⟨hstem, -⟩ := isSchurCover_iff.mp hπ
  have hU := NonabelianTensorSquare.isUniversalCentralExtension_commutatorHom.{u, v} (G := G)
  let φ : NonabelianTensorSquare G →* E := hU.lift hstem.toIsCentralExtension
  have hφ_bij : Function.Bijective φ := mulEquiv_commutatorHom_of_isSchurCover π hπ
  let _ : Finite E := Finite.of_surjective φ hφ_bij.2
  let s : G → E := Function.surjInv hstem.surjective
  have hs : ∀ g : G, π (s g) = g := Function.surjInv_eq hstem.surjective
  let f : G → G → E := fun g h ↦ ⁅s g, s h⁆
  have hf : IsCrossedBilinear f := by
    refine isCrossedBilinear_iff.mpr ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
    · calc ⁅s (g₁ * g₂), s h⁆
          = ⁅s g₁ * s g₂, s h⁆ :=
            MonoidHom.commutatorElement_eq_of_ker_le_center hstem.ker_le_center
              (by rw [hs, map_mul, hs, hs]) rfl
        _ = ⁅s g₁ * s g₂ * (s g₁)⁻¹, s g₁ * s h * (s g₁)⁻¹⁆ * ⁅s g₁, s h⁆ := by
            simp only [commutatorElement_def]; group
        _ = ⁅s (g₁ * g₂ * g₁⁻¹), s (g₁ * h * g₁⁻¹)⁆ * ⁅s g₁, s h⁆ := by
            congr 1
            exact MonoidHom.commutatorElement_eq_of_ker_le_center hstem.ker_le_center
              (by simp [hs]) (by simp [hs])
    · calc ⁅s g, s (h₁ * h₂)⁆
          = ⁅s g, s h₁ * s h₂⁆ :=
            MonoidHom.commutatorElement_eq_of_ker_le_center hstem.ker_le_center
              rfl (by rw [hs, map_mul, hs, hs])
        _ = ⁅s g, s h₁⁆ * ⁅s h₁ * s g * (s h₁)⁻¹, s h₁ * s h₂ * (s h₁)⁻¹⁆ := by
            simp only [commutatorElement_def]; group
        _ = ⁅s g, s h₁⁆ * ⁅s (h₁ * g * h₁⁻¹), s (h₁ * h₂ * h₁⁻¹)⁆ := by
            congr 1
            exact MonoidHom.commutatorElement_eq_of_ker_le_center hstem.ker_le_center
              (by simp [hs]) (by simp [hs])
  let ξ : NonabelianTensorSquare G →* E := NonabelianTensorSquare.lift f hf
  have hcomp : π.comp ξ = NonabelianTensorSquare.commutatorHom := by
    refine NonabelianTensorSquare.hom_ext fun g h ↦ ?_
    simp only [MonoidHom.comp_apply, ξ, NonabelianTensorSquare.lift_tprod, f,
      map_commutatorElement, hs, commutatorHom_tprod]
  have hφ_eq : φ = ξ := (hU.lift_unique hstem.toIsCentralExtension hcomp).symm
  have hcomm_iff : ∀ g₁ h₁ : E, tprod (π g₁) (π h₁) = 1 ↔ Commute g₁ h₁ := by
    intro g₁ h₁
    have hval : φ (tprod (π g₁) (π h₁)) = ⁅g₁, h₁⁆ := by
      rw [hφ_eq]
      dsimp only [ξ]
      rw [NonabelianTensorSquare.lift_tprod]
      exact MonoidHom.commutatorElement_eq_of_ker_le_center hstem.ker_le_center
        (hs (π g₁)) (hs (π h₁))
    rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm, ← hval]
    exact ⟨fun h ↦ h ▸ map_one φ, fun h ↦ hφ_bij.1 (h.trans (map_one φ).symm)⟩
  let eqv : { q : E × E // Commute q.1 q.2 } ≃
      { p : G × G // tprod p.1 p.2 = 1 } × (π.ker × π.ker) :=
    { toFun q := ⟨⟨(π q.1.1, π q.1.2), (hcomm_iff q.1.1 q.1.2).mpr q.2⟩,
        (⟨(s (π q.1.1))⁻¹ * q.1.1, by simp [MonoidHom.mem_ker, hs]⟩,
         ⟨(s (π q.1.2))⁻¹ * q.1.2, by simp [MonoidHom.mem_ker, hs]⟩)⟩
      invFun r := ⟨(s r.1.1.1 * r.2.1.1, s r.1.1.2 * r.2.2.1),
        (hcomm_iff _ _).mp (by
          simpa [map_mul, hs, MonoidHom.mem_ker.mp r.2.1.2,
            MonoidHom.mem_ker.mp r.2.2.2] using r.1.2)⟩
      left_inv q := by ext <;> exact mul_inv_cancel_left _ _
      right_inv r := by
        ext <;> simp [map_mul, hs, MonoidHom.mem_ker.mp r.2.1.2,
          MonoidHom.mem_ker.mp r.2.2.2] }
  have hcard_num : Nat.card { q : E × E // Commute q.1 q.2 } =
      Nat.card { p : G × G // tprod p.1 p.2 = 1 } * (Nat.card π.ker) ^ 2 := by
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_prod, sq]
  have hcard_E : Nat.card E = Nat.card π.ker * Nat.card G := by
    have hidx : π.ker.index = Nat.card G := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hstem.surjective).toEquiv
    rw [← π.ker.card_mul_index, hidx]
  have hker_ne : (Nat.card π.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  rw [tensorDegree_def, commProb_def, hcard_num, hcard_E]
  push_cast
  field_simp

private theorem isSchurCover_commutatorHom_of_isPerfect (G : Type*) [Group G] [Group.IsPerfect G] :
    IsSchurCover (NonabelianTensorSquare.commutatorHom (G := G)) := by
  refine isSchurCover_iff.mpr ⟨?_, ⟨?_⟩⟩
  · exact (NonabelianTensorSquare.isUniversalCentralExtension_commutatorHom
      (G := G)).isStemExtension
  · let φ := kerCommutatorHomToExterior G
    have hker_bot : φ.ker = ⊥ := by
      rw [eq_bot_iff]
      intro t ht
      have hsub := NonabelianTensorSquare.nablaSubgroup_eq_bot_of_isPerfect G
      have ht_mem : t.1 ∈ NonabelianTensorSquare.nablaSubgroup G :=
        (kerOfKerCommutatorHomToExteriorEquiv G ⟨t, ht⟩).2
      rw [hsub, Subgroup.mem_bot] at ht_mem
      exact Subgroup.mem_bot.mpr (Subtype.ext ht_mem)
    have hφ_bij : Function.Bijective φ :=
      ⟨(MonoidHom.ker_eq_bot_iff φ).mp hker_bot, kerCommutatorHomToExterior_surjective G⟩
    exact (MulEquiv.ofBijective φ hφ_bij).trans
      (NonabelianExteriorSquare.kerCommutatorHomMulEquivSchurMultiplier G)

/-- Non-vacuity witness for Schur covers: the alternating group $A_5$ admits a Schur cover
given by $\kappa_{A_5} : A_5 \otimes A_5 \to_* A_5$. -/
theorem exists_isSchurCover_alternating_fin_five :
    ∃ (E : Type) (_ : Group E) (π : E →* ↥(alternatingGroup (Fin 5))), IsSchurCover π :=
  have : Group.IsPerfect ↥(alternatingGroup (Fin 5)) :=
    Group.isQuasisimple_alternatingGroup_fin_five.isPerfect
  ⟨NonabelianTensorSquare ↥(alternatingGroup (Fin 5)), inferInstance,
    NonabelianTensorSquare.commutatorHom, isSchurCover_commutatorHom_of_isPerfect _⟩

end SchurCover

/-! ### 5. Ordering Among Degrees and Unidegree Consequences -/

section DegreeOrderingAndUnidegree

/-- For every finite group $G$, $d^\otimes(G) \le d^\wedge(G)$. -/
theorem tensorDegree_le_exteriorDegree (G : Type*) [Group G] [Finite G] :
    tensorDegree G ≤ exteriorDegree G := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [tensorDegree_eq_inv_card_mul_sum_conjClasses G,
    exteriorDegree_eq_inv_card_mul_sum_conjClasses G]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Subgroup.card_le_of_le (tensorCentralizer_le_exteriorCentralizer G c.out)

/-- For every finite group $G$, $d^\wedge(G) \le d(G)$. -/
theorem exteriorDegree_le_commProb (G : Type*) [Group G] [Finite G] :
    exteriorDegree G ≤ commProb G := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [exteriorDegree_eq_inv_card_mul_sum_conjClasses G, commProb_def']
  have hsum : ∑ c : ConjClasses G,
      (Nat.card (exteriorCentralizer G c.out) : ℚ) /
        (Nat.card (Subgroup.centralizer {c.out}) : ℚ) ≤
      ∑ _c : ConjClasses G, (1 : ℚ) := by
    refine Finset.sum_le_sum fun c _ ↦ div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast Subgroup.card_le_of_le (exteriorCentralizer_le_centralizer G c.out)
  calc (Nat.card G : ℚ)⁻¹ * ∑ c : ConjClasses G,
          (Nat.card (exteriorCentralizer G c.out) : ℚ) /
            (Nat.card (Subgroup.centralizer {c.out}) : ℚ)
      ≤ (Nat.card G : ℚ)⁻¹ * ∑ _c : ConjClasses G, (1 : ℚ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Nat.card (ConjClasses G) : ℚ) / (Nat.card G : ℚ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
          ← Nat.card_eq_fintype_card, div_eq_inv_mul]

/-- Fundamental degree inequality chain $d^\otimes(G) \le d^\wedge(G) \le d(G)$ for every
finite group $G$. -/
theorem tensorDegree_le_exteriorDegree_le_commProb (G : Type*) [Group G] [Finite G] :
    tensorDegree G ≤ exteriorDegree G ∧ exteriorDegree G ≤ commProb G :=
  ⟨tensorDegree_le_exteriorDegree G, exteriorDegree_le_commProb G⟩

/-- Every finite right unidegree group is unicentral:
$d^\wedge(G) = d(G) \implies Z^\wedge(G) = Z(G)$. -/
theorem isUnicentral_of_isRightUnidegree (G : Type*) [Group G] [Finite G]
    (h : IsRightUnidegree G) : IsUnicentral G := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [isRightUnidegree_iff, exteriorDegree_eq_inv_card_mul_sum_conjClasses G, commProb_def'] at h
  have hG_ne : (Nat.card G : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  have hsum_eq : ∑ c : ConjClasses G,
      (Nat.card (exteriorCentralizer G c.out) : ℚ) /
        (Nat.card (Subgroup.centralizer {c.out}) : ℚ) =
      ∑ _c : ConjClasses G, (1 : ℚ) := by
    apply mul_left_cancel₀ hG_ne
    rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card,
      div_eq_inv_mul]
  have hterm_eq : ∀ c ∈ (Finset.univ : Finset (ConjClasses G)),
      (Nat.card (exteriorCentralizer G c.out) : ℚ) /
        (Nat.card (Subgroup.centralizer {c.out}) : ℚ) = 1 :=
    (Finset.sum_eq_sum_iff_of_le fun c _ ↦ div_le_one_of_le₀ (by
      exact_mod_cast Subgroup.card_le_of_le (exteriorCentralizer_le_centralizer G c.out))
      (Nat.cast_nonneg _)).mp hsum_eq
  rw [isUnicentral_iff]
  refine le_antisymm (NonabelianExteriorSquare.exteriorCenter_le_center G) fun z hz ↦ ?_
  have hc := hterm_eq (ConjClasses.mk z) (Finset.mem_univ _)
  rw [conjClasses_out_mem_center hz, centralizer_eq_top_of_mem_center hz, Subgroup.card_top] at hc
  have hG_pos : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hcard_eq : Nat.card (exteriorCentralizer G z) = Nat.card G := by
    exact_mod_cast (div_eq_one_iff_eq hG_pos).mp hc
  have hec_top : exteriorCentralizer G z = ⊤ :=
    Subgroup.eq_top_of_card_eq _ hcard_eq
  rw [NonabelianExteriorSquare.mem_exteriorCenter_iff]
  intro y
  have hy : y ∈ exteriorCentralizer G z := hec_top ▸ Subgroup.mem_top y
  rw [mem_exteriorCentralizer_iff] at hy
  rw [NonabelianExteriorSquare.wedge_swap y z, hy, inv_one]

/-- Every finite left unidegree group has $Z(G) = Z^\otimes(G)$. -/
theorem center_eq_tensorCenter_of_isLeftUnidegree (G : Type*) [Group G] [Finite G]
    (h : IsLeftUnidegree G) : Subgroup.center G = tensorCenter G := by
  rw [isLeftUnidegree_iff] at h
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · ext x
    simp [Subsingleton.elim x 1]
  · have hup := tensorDegree_le_of_smallestPrime G
    rw [h] at hup
    have hp_gt : (1 : ℚ) < (Nat.card G).minFac := by
      exact_mod_cast (Nat.minFac_prime Finite.one_lt_card.ne').one_lt
    have hcoeff_pos : (0 : ℚ) < 1 - 1 / ((Nat.card G).minFac : ℚ) := by
      rw [sub_pos, div_lt_one (lt_trans zero_lt_one hp_gt)]
      exact hp_gt
    have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Finite.card_pos
    have hprod : (1 - 1 / ((Nat.card G).minFac : ℚ)) *
        (((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) /
          (Nat.card G : ℚ)) ≤ 0 := by linarith
    have hnonpos : ((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) /
        (Nat.card G : ℚ) ≤ 0 :=
      (mul_nonpos_iff.mp hprod).elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd hcoeff_pos (not_lt.mpr h2.1))
    have hcard_le : Nat.card (Subgroup.center G) ≤ Nat.card (tensorCenter G) := by
      have hsub : (Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ) ≤ 0 :=
        (div_nonpos_iff.mp hnonpos).elim (fun h1 ↦ absurd hG_pos (not_lt.mpr h1.2)) (fun h2 ↦ h2.1)
      exact_mod_cast sub_nonpos.mp hsub
    exact (Subgroup.eq_of_le_of_card_ge (tensorCenter_le_center G) hcard_le).symm

/-- Every finite left-and-right unidegree group is unicentral and satisfies $Z(G) = Z^\otimes(G)$.
-/
theorem isUnicentral_and_center_eq_tensorCenter_of_isLeftAndRightUnidegree
    (G : Type*) [Group G] [Finite G] (h : IsLeftAndRightUnidegree G) :
    IsUnicentral G ∧ Subgroup.center G = tensorCenter G := by
  rw [isLeftAndRightUnidegree_iff] at h
  exact ⟨isUnicentral_of_isRightUnidegree G h.2, center_eq_tensorCenter_of_isLeftUnidegree G h.1⟩

end DegreeOrderingAndUnidegree

end Papers.arxiv_1303_1364
