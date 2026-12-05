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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_1309_5983.Bounds

/-!
# Explicit Finite-Group Witnesses for Strictness, Trivial Kernel, and Bound Sharpness

Concrete finite-group evaluations verifying non-vacuity, strictness, and sharpness of every main
theorem and repaired bound of Ahmad M. A. Alghamdi and Francesco G. Russo, *"Remarks on the tensor
degree of finite groups"* (`arXiv:1309.5983v1`):

1. **Non-abelian symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$**:
   $d^\otimes(S_3) = 5/12 < d^\wedge(S_3) = 1/2 = d(S_3)$ with $Z^\otimes(S_3) = \bot$.
2. **Non-abelian proper-subgroup witness $(S_3, S_3, A_3)$ with $J(S_3, S_3, A_3) = \bot$**:
   $J(S_3, S_3, A_3) = \bot$ and $d^\otimes(S_3, A_3) = d^\wedge(S_3, A_3) = d(S_3, A_3) = 2/3$,
   instantiating the trivial-kernel equality clause of Theorem 1.2 and Corollary 2.2 on a
   non-abelian group with a proper normal subgroup.
3. **Klein four-group $C_2 \times C_2$**:
   $d^\otimes(C_2 \times C_2) = 7/16 < d^\wedge(C_2 \times C_2) = 5/8 < d(C_2 \times C_2) = 1$,
   showing that both inequalities in $d^\otimes(G) \le d^\wedge(G) \le d(G)$ can hold strictly
   simultaneously.
4. **Sharpness witness $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times C_4)$**:
   $|J(G, H, K)| = 2$ and $d^\otimes(H, K) = 3/4$, attaining exact equality ($3/4 = 3/4$) in all
   four repaired bounds of Theorem 1.1.

## Main declarations

* `Papers.«arxiv-1309.5983».tensorDegree_permFin3`,
  `Papers.«arxiv-1309.5983».exteriorDegree_permFin3`,
  `Papers.«arxiv-1309.5983».commProb_permFin3`,
  `Papers.«arxiv-1309.5983».tensorCenter_permFin3`,
  `Papers.«arxiv-1309.5983».tensorDegree_lt_exteriorDegree_permFin3`.
* `Papers.«arxiv-1309.5983».tensorKernel_permFin3_alternating_eq_bot`,
  `Papers.«arxiv-1309.5983».relCommProb_permFin3_alternating`,
  `Papers.«arxiv-1309.5983».relTensorDegree_permFin3_alternating`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_permFin3_alternating`.
* `Papers.«arxiv-1309.5983».tensorDegree_zmodTwoProd`,
  `Papers.«arxiv-1309.5983».exteriorDegree_zmodTwoProd`,
  `Papers.«arxiv-1309.5983».commProb_zmodTwoProd`,
  `Papers.«arxiv-1309.5983».tensorDegree_lt_exteriorDegree_lt_commProb_zmodTwoProd`.
* `Papers.«arxiv-1309.5983».zmodTwoProdFourH`, `Papers.«arxiv-1309.5983».zmodTwoProdFourH_def`,
  `Papers.«arxiv-1309.5983».zmodTwoProdFourK`, `Papers.«arxiv-1309.5983».zmodTwoProdFourK_def`,
  `Papers.«arxiv-1309.5983».natCard_tensorKernel_zmodTwoProdFour`,
  `Papers.«arxiv-1309.5983».relTensorDegree_zmodTwoProdFour`,
  `Papers.«arxiv-1309.5983».theorem_one_one_zmodTwoProdFour_eq`.

## Source correspondence

* `main.tex` (`arXiv:1309.5983v1`), Sections 1–2
  (Theorem 1.1, Theorem 1.2, Corollary 2.2): explicit non-vacuity, strict-inequality, and sharpness
  witnesses on $S_3$, $(S_3, S_3, A_3)$, $C_2 \times C_2$, and
  $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times C_4)$.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_1309_5983

open Group

private lemma natCard_eq_of_equiv_subtype {α β : Type*} [Fintype β] (P : β → Prop)
    [DecidablePred P] (e : α ≃ {b : β // P b}) {n : ℕ}
    (hn : Fintype.card {b : β // P b} = n) : Nat.card α = n := by
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, hn]

/-! ### Non-abelian witnesses on $S_3$ and $(S_3, S_3, A_3)$ -/

section PermFinThreeWitness

private lemma tprod_commutator_self_eq_one {G : Type*} [Group G] (H K : Subgroup G)
    [H.Normal] [K.Normal] (h₁ : H) (k₁ : K) :
    have hh : ⁅(h₁ : G), (k₁ : G)⁆ ∈ H := by
      rw [show ⁅(h₁ : G), (k₁ : G)⁆ = (h₁ : G) * ((k₁ : G) * (h₁ : G)⁻¹ * (k₁ : G)⁻¹) by group]
      exact H.mul_mem h₁.2 (‹H.Normal›.conj_mem _ (H.inv_mem h₁.2) (k₁ : G))
    have hk : ⁅(h₁ : G), (k₁ : G)⁆ ∈ K := by
      rw [commutatorElement_def]
      exact K.mul_mem (‹K.Normal›.conj_mem _ k₁.2 (h₁ : G)) (K.inv_mem k₁.2)
    NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H)
      ⟨⁅(h₁ : G), (k₁ : G)⁆, hh⟩ ⟨⁅(h₁ : G), (k₁ : G)⁆, hk⟩ = 1 := by
  intro hh hk
  let s := NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h₁ k₁
  have hL :
      NonabelianTensorProduct.boundaryLeft (H.conjActionOn K) (K.conjActionOn H) s =
        ⟨⁅(h₁ : G), (k₁ : G)⁆, hh⟩ := by
    apply Subtype.ext
    rw [NonabelianTensorProduct.boundaryLeft_tprod]
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_conjActionOn_apply,
      commutatorElement_def]
    group
  have hR :
      NonabelianTensorProduct.boundaryRight (H.conjActionOn K) (K.conjActionOn H) s =
        ⟨⁅(h₁ : G), (k₁ : G)⁆, hk⟩ := by
    apply Subtype.ext
    rw [NonabelianTensorProduct.boundaryRight_tprod]
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_conjActionOn_apply,
      commutatorElement_def]
  have hbr := NonabelianTensorProduct.tprod_boundaryRight
    (NonabelianTensorProduct.boundaryLeft (H.conjActionOn K) (K.conjActionOn H) s) s
  rw [NonabelianTensorProduct.peiffer_actionLeft_boundaryLeft, hL, hR] at hbr
  rw [hbr]
  group

private def signZModTwo : Equiv.Perm (Fin 3) →* Multiplicative (ZMod 2) where
  toFun g := if Equiv.Perm.sign g = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rw [Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g₁) with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign g₂) with h₂ | h₂ <;>
      · simp only [h₁, h₂, mul_neg, neg_neg, mul_one]; decide

private lemma isNonabelianTensorMap_signMul_permFin3 :
    IsNonabelianTensorMap
      ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤)
      ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤)
      (fun g h : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) ↦
        Multiplicative.ofAdd
          (Multiplicative.toAdd (signZModTwo g.1) * Multiplicative.toAdd (signZModTwo h.1))) := by
  have hconj : ∀ x y : Equiv.Perm (Fin 3), signZModTwo (x * y * x⁻¹) = signZModTwo y := fun x y ↦ by
    simp only [map_mul, map_inv]; rw [mul_comm (signZModTwo x), mul_inv_cancel_right]
  refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩
  · dsimp only
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_conjActionOn_apply, hconj]
    rw [signZModTwo.map_mul, toAdd_mul, add_mul, ofAdd_add, mul_comm]
  · dsimp only
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_conjActionOn_apply, hconj]
    rw [signZModTwo.map_mul, toAdd_mul, mul_add, ofAdd_add]

private lemma tprod_permFin3_alternating_eq_one (H K : Subgroup (Equiv.Perm (Fin 3)))
    [H.Normal] [K.Normal] (h01 : Equiv.swap (0 : Fin 3) 1 ∈ H)
    (hA_H : alternatingGroup (Fin 3) ≤ H) (hA_K : alternatingGroup (Fin 3) ≤ K)
    {a : H} {b : K} (ha : (a : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3))
    (hb : (b : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3)) :
    NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) a b = 1 := by
  let c₀ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  let c : Equiv.Perm (Fin 3) := ⁅Equiv.swap (0 : Fin 3) 1, c₀⁆
  have hc₀_mem : c₀ ∈ alternatingGroup (Fin 3) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  have hc_mem : c ∈ alternatingGroup (Fin 3) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  let cH : H := ⟨c, hA_H hc_mem⟩
  let cK : K := ⟨c, hA_K hc_mem⟩
  have hcc : NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) cH cK = 1 :=
    tprod_commutator_self_eq_one H K ⟨Equiv.swap (0 : Fin 3) 1, h01⟩ ⟨c₀, hA_K hc₀_mem⟩
  have hc_inv_R :
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) cH cK⁻¹ = 1 :=
    (Subgroup.mem_tensorCentralizerElem_iff H K).mp
      ((H.tensorCentralizerElem K cH).inv_mem
        ((Subgroup.mem_tensorCentralizerElem_iff H K).mpr hcc))
  have hc_inv_L :
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) cH⁻¹ cK = 1 :=
    (Subgroup.tprod_eq_one_iff_swap H K).mpr
      ((Subgroup.mem_tensorCentralizerElem_iff K H).mp
        ((K.tensorCentralizerElem H cK).inv_mem
          ((Subgroup.mem_tensorCentralizerElem_iff K H).mpr
            ((Subgroup.tprod_eq_one_iff_swap H K).mp hcc))))
  have hc_inv_LR :
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) cH⁻¹ cK⁻¹ = 1 :=
    (Subgroup.mem_tensorCentralizerElem_iff H K).mp
      ((H.tensorCentralizerElem K cH⁻¹).inv_mem
        ((Subgroup.mem_tensorCentralizerElem_iff H K).mpr hc_inv_L))
  have halt : ∀ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 →
      x = 1 ∨ x = c ∨ x = c⁻¹ := by decide
  rcases halt a.1 (Equiv.Perm.mem_alternatingGroup.mp ha) with ha1 | hac | hac
  · rw [(Subtype.ext ha1 : a = 1), NonabelianTensorProduct.tprod_one_left]
  · have ha' : a = cH := Subtype.ext hac
    rcases halt b.1 (Equiv.Perm.mem_alternatingGroup.mp hb) with hb1 | hbc | hbc
    · rw [(Subtype.ext hb1 : b = 1), NonabelianTensorProduct.tprod_one_right]
    · rw [ha', (Subtype.ext hbc : b = cK), hcc]
    · rw [ha', (Subtype.ext hbc : b = cK⁻¹), hc_inv_R]
  · have ha' : a = cH⁻¹ := Subtype.ext hac
    rcases halt b.1 (Equiv.Perm.mem_alternatingGroup.mp hb) with hb1 | hbc | hbc
    · rw [(Subtype.ext hb1 : b = 1), NonabelianTensorProduct.tprod_one_right]
    · rw [ha', (Subtype.ext hbc : b = cK), hc_inv_L]
    · rw [ha', (Subtype.ext hbc : b = cK⁻¹), hc_inv_LR]

private lemma tprod_permFin3_top_iff (h k : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3)))) :
    NonabelianTensorProduct.tprod
        ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤)
        ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤) h k = 1 ↔
      Commute (h : Equiv.Perm (Fin 3)) (k : Equiv.Perm (Fin 3)) ∧
        ((h : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) ∨ (k : Equiv.Perm (Fin 3)) = 1) := by
  constructor
  · intro ht
    have hcomm : Commute (h : Equiv.Perm (Fin 3)) (k : Equiv.Perm (Fin 3)) :=
      ((Subgroup.mem_tensorKernel_tprod_iff (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊤).mp
        (ht ▸ ((⊤ : Subgroup (Equiv.Perm (Fin 3))).tensorKernel ⊤).one_mem))
    have hφ := congrArg
      (NonabelianTensorProduct.lift _ isNonabelianTensorMap_signMul_permFin3) ht
    rw [NonabelianTensorProduct.lift_tprod, map_one] at hφ
    change Multiplicative.ofAdd
      (Multiplicative.toAdd (signZModTwo h.1) * Multiplicative.toAdd (signZModTwo k.1)) = 1 at hφ
    have hmul : Multiplicative.toAdd (signZModTwo h.1) *
        Multiplicative.toAdd (signZModTwo k.1) = 0 := Multiplicative.ofAdd.injective hφ
    have hdec : ∀ x y : Equiv.Perm (Fin 3), x * y = y * x →
        (if Equiv.Perm.sign x = 1 then (0 : ZMod 2) else 1) *
          (if Equiv.Perm.sign y = 1 then (0 : ZMod 2) else 1) = 0 →
        Equiv.Perm.sign x = 1 ∨ y = 1 := by decide
    have hs : ∀ x : Equiv.Perm (Fin 3),
        Multiplicative.toAdd (signZModTwo x) =
          if Equiv.Perm.sign x = 1 then (0 : ZMod 2) else 1 := fun x ↦ by
      dsimp only [signZModTwo, MonoidHom.coe_mk, OneHom.coe_mk]
      split_ifs <;> rfl
    rw [hs h.1, hs k.1] at hmul
    exact ⟨hcomm, Or.imp Equiv.Perm.mem_alternatingGroup.mpr id (hdec h.1 k.1 hcomm.eq hmul)⟩
  · rintro ⟨hcomm, ha | hk1⟩
    · have hcase : ∀ x y : Equiv.Perm (Fin 3), Equiv.Perm.sign x = 1 → x * y = y * x →
          x = 1 ∨ Equiv.Perm.sign y = 1 := by decide
      rcases hcase h.1 k.1 (Equiv.Perm.mem_alternatingGroup.mp ha) hcomm.eq with hx1 | hyA
      · rw [(Subtype.ext hx1 : h = 1), NonabelianTensorProduct.tprod_one_left]
      · exact tprod_permFin3_alternating_eq_one ⊤ ⊤ trivial le_top le_top ha
          (Equiv.Perm.mem_alternatingGroup.mpr hyA)
    · rw [(Subtype.ext hk1 : k = 1), NonabelianTensorProduct.tprod_one_right]

private lemma wedge_permFin3_top_iff (h k : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3)))) :
    Subgroup.NonabelianExterior.wedge h k = 1 ↔
      Commute (h : Equiv.Perm (Fin 3)) (k : Equiv.Perm (Fin 3)) := by
  constructor
  · intro hw
    have hk := congrArg
      (Subgroup.NonabelianExterior.exteriorKappaHom (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊤) hw
    rw [Subgroup.NonabelianExterior.exteriorKappaHom_wedge, map_one, Subtype.ext_iff,
      OneMemClass.coe_one, commutatorElement_eq_one_iff_commute] at hk
    exact hk
  · intro hcomm
    have hcase : ∀ x y : Equiv.Perm (Fin 3), x * y = y * x →
        x = y ∨ (Equiv.Perm.sign x = 1 ∧ Equiv.Perm.sign y = 1) ∨ x = 1 ∨ y = 1 := by decide
    rcases hcase h.1 k.1 hcomm.eq with hxy | ⟨hxA, hyA⟩ | hx1 | hy1
    · exact Subgroup.NonabelianExterior.wedge_eq_one_of_coe_eq hxy
    · rw [← Subgroup.NonabelianExterior.mkHom_tprod,
        tprod_permFin3_alternating_eq_one ⊤ ⊤ trivial le_top le_top
          (Equiv.Perm.mem_alternatingGroup.mpr hxA) (Equiv.Perm.mem_alternatingGroup.mpr hyA),
        map_one]
    · rw [(Subtype.ext hx1 : h = 1), Subgroup.NonabelianExterior.wedge_one_left]
    · rw [(Subtype.ext hy1 : k = 1), Subgroup.NonabelianExterior.wedge_one_right]

private lemma natCard_top_permFin3 :
    Nat.card ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
  rw [Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

/-- Non-abelian tensor-degree witness: $d^\otimes(S_3) = 5 / 12$. -/
theorem tensorDegree_permFin3 :
    tensorDegree (Equiv.Perm (Fin 3)) = 5 / 12 := by
  let e :
      {p : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) × ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) //
          NonabelianTensorProduct.tprod
            ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤)
            ((⊤ : Subgroup (Equiv.Perm (Fin 3))).conjActionOn ⊤) p.1 p.2 = 1} ≃
        {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
          p.1 * p.2 = p.2 * p.1 ∧ (Equiv.Perm.sign p.1 = 1 ∨ p.2 = 1)} :=
    { toFun := fun q ↦ ⟨(q.1.1.1, q.1.2.1),
        by have h := (tprod_permFin3_top_iff q.1.1 q.1.2).mp q.2
           exact ⟨h.1.eq, Or.imp Equiv.Perm.mem_alternatingGroup.mp id h.2⟩⟩
      invFun := fun q ↦ ⟨(⟨q.1.1, trivial⟩, ⟨q.1.2, trivial⟩),
        (tprod_permFin3_top_iff ⟨q.1.1, trivial⟩ ⟨q.1.2, trivial⟩).mpr
          ⟨q.2.1, Or.imp Equiv.Perm.mem_alternatingGroup.mpr id q.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnum := natCard_eq_of_equiv_subtype _ e (n := 15) (by decide)
  rw [tensorDegree_def, relTensorDegree_def, hnum, natCard_top_permFin3]
  norm_num

/-- Non-abelian exterior-degree witness: $d^\wedge(S_3) = 1 / 2$. -/
theorem exteriorDegree_permFin3 :
    exteriorDegree (Equiv.Perm (Fin 3)) = 1 / 2 := by
  let e :
      {p : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) × ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) //
          Subgroup.NonabelianExterior.wedge p.1 p.2 = 1} ≃
        {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} :=
    { toFun := fun q ↦ ⟨(q.1.1.1, q.1.2.1), ((wedge_permFin3_top_iff q.1.1 q.1.2).mp q.2).eq⟩
      invFun := fun q ↦ ⟨(⟨q.1.1, trivial⟩, ⟨q.1.2, trivial⟩),
        (wedge_permFin3_top_iff ⟨q.1.1, trivial⟩ ⟨q.1.2, trivial⟩).mpr q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnum := natCard_eq_of_equiv_subtype _ e (n := 18) (by decide)
  rw [exteriorDegree_def, relExteriorDegree_def, hnum, natCard_top_permFin3]
  norm_num

/-- Commutativity degree of $S_3$: $d(S_3) = 1 / 2$. -/
theorem commProb_permFin3 :
    commProb (Equiv.Perm (Fin 3)) = 1 / 2 := by
  let e :
      {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // Commute p.1 p.2} ≃
        {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) // p.1 * p.2 = p.2 * p.1} :=
    { toFun := fun q ↦ ⟨q.1, q.2.eq⟩
      invFun := fun q ↦ ⟨q.1, q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnum := natCard_eq_of_equiv_subtype _ e (n := 18) (by decide)
  have hG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [commProb_def, hnum, hG]
  norm_num

/-- The tensor center of $S_3$ is trivial: $Z^\otimes(S_3) = \bot$. -/
theorem tensorCenter_permFin3 :
    tensorCenter (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hcent := Subgroup.mem_center_iff.mp (tensorCenter_le_center _ hx)
  have htriv : ∀ g : Equiv.Perm (Fin 3), (∀ y, y * g = g * y) → g = 1 := by decide
  exact Subgroup.mem_bot.mpr (htriv x hcent)

/-- Strict inequality witness on $S_3$: $d^\otimes(S_3) < d^\wedge(S_3) = d(S_3)$. -/
theorem tensorDegree_lt_exteriorDegree_permFin3 :
    tensorDegree (Equiv.Perm (Fin 3)) < exteriorDegree (Equiv.Perm (Fin 3)) ∧
      exteriorDegree (Equiv.Perm (Fin 3)) = commProb (Equiv.Perm (Fin 3)) := by
  rw [tensorDegree_permFin3, exteriorDegree_permFin3, commProb_permFin3]
  constructor <;> norm_num

/-- Triviality of the tensor commutator kernel $J(S_3, S_3, A_3) = \bot$ on the non-abelian group
$S_3$ with proper normal subgroup $A_3$, witnessing the $J(G, H, K) = \bot$ hypothesis of
Theorem 1.2 and Corollary 2.2. -/
theorem tensorKernel_permFin3_alternating_eq_bot :
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).tensorKernel (alternatingGroup (Fin 3)) = ⊥ := by
  let H : Subgroup (Equiv.Perm (Fin 3)) := ⊤
  let K : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  let s : H := ⟨Equiv.swap 0 1, trivial⟩
  let c : K := ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let t₀ := NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) s c
  have hodd_eq : ∀ (h : H) (k : K), Equiv.Perm.sign h.1 = -1 →
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k =
        NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) s k := by
    intro h k hodd
    let a : H := ⟨s.1⁻¹ * h.1, trivial⟩
    have ha_even : (a : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      have hdec : ∀ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = -1 →
          Equiv.Perm.sign ((Equiv.swap (0 : Fin 3) 1)⁻¹ * x) = 1 := by decide
      exact hdec h.1 hodd
    have hconj_even : ((s * a * s⁻¹ : H) : Equiv.Perm (Fin 3)) ∈ alternatingGroup (Fin 3) :=
      (inferInstance : (alternatingGroup (Fin 3)).Normal).conj_mem _ ha_even s.1
    have hmul_sa : s * a = h := Subtype.ext (mul_inv_cancel_left s.1 h.1)
    rw [← hmul_sa, NonabelianTensorProduct.tprod_mul_left,
      tprod_permFin3_alternating_eq_one H K trivial le_top le_rfl hconj_even
        (H.conjActionOn K s k).2,
      one_mul]
  have hsc_inv : NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) s c⁻¹ =
      t₀⁻¹ := by
    rw [NonabelianTensorProduct.tprod_inv_right]
    have hodd : Equiv.Perm.sign ((K.conjActionOn H c⁻¹ s : H) : Equiv.Perm (Fin 3)) = -1 := by
      rw [Subgroup.coe_conjActionOn_apply]
      change Equiv.Perm.sign ((c.1)⁻¹ * s.1 * (c.1)⁻¹⁻¹) = -1
      decide
    rw [hodd_eq _ _ hodd]
  have ht₀_mem : ∀ (h : H) (k : K),
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k ∈
        Subgroup.zpowers t₀ := by
    intro h k
    rcases Int.units_eq_one_or (Equiv.Perm.sign h.1) with heven | hodd
    · rw [tprod_permFin3_alternating_eq_one H K trivial le_top le_rfl
        (Equiv.Perm.mem_alternatingGroup.mpr heven) k.2]
      exact Subgroup.one_mem _
    · rw [hodd_eq h k hodd]
      have hk_cases : ∀ y : Equiv.Perm (Fin 3), Equiv.Perm.sign y = 1 →
          y = 1 ∨ y = c.1 ∨ y = c.1⁻¹ := by decide
      rcases hk_cases k.1 (Equiv.Perm.mem_alternatingGroup.mp k.2) with hk1 | hkc | hkci
      · rw [(Subtype.ext hk1 : k = 1), NonabelianTensorProduct.tprod_one_right]
        exact Subgroup.one_mem _
      · rw [(Subtype.ext hkc : k = c)]
        exact Subgroup.mem_zpowers t₀
      · rw [(Subtype.ext hkci : k = c⁻¹), hsc_inv]
        exact Subgroup.inv_mem _ (Subgroup.mem_zpowers t₀)
  have hzpow_top : Subgroup.zpowers t₀ = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    refine NonabelianTensorProduct.induction_on x
      (Subgroup.one_mem _) ht₀_mem (fun _ _ hx ↦ Subgroup.inv_mem _ hx)
      (fun _ _ hx hy ↦ Subgroup.mul_mem _ hx hy)
  have ht₀_cube : t₀ ^ 3 = 1 := by
    have hcc : c * c = c⁻¹ := Subtype.ext (by decide : c.1 * c.1 = c.1⁻¹)
    have hmul : NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) s (c * c) =
        t₀ * t₀ := by
      rw [NonabelianTensorProduct.tprod_mul_right, mul_inv_cancel_right]
      have hodd : Equiv.Perm.sign ((K.conjActionOn H c s : H) : Equiv.Perm (Fin 3)) = -1 := by
        rw [Subgroup.coe_conjActionOn_apply]
        change Equiv.Perm.sign (c.1 * s.1 * c.1⁻¹) = -1
        decide
      rw [hodd_eq _ _ hodd]
    rw [hcc, hsc_inv] at hmul
    calc
      t₀ ^ 3 = (t₀ * t₀) * t₀ := by rw [pow_three, ← mul_assoc]
      _ = t₀⁻¹ * t₀ := by rw [← hmul]
      _ = 1 := inv_mul_cancel t₀
  have hT_le : Nat.card (NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) ≤ 3 := by
    let f : ZMod 3 → NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H) :=
      fun n ↦ t₀ ^ n.val
    have ht₀_zpow3 : t₀ ^ (3 : ℤ) = 1 := by exact_mod_cast ht₀_cube
    have hsurj : Function.Surjective f := by
      intro x
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hzpow_top ▸ Subgroup.mem_top x)
      refine ⟨(m : ZMod 3), ?_⟩
      have hmod : ((m : ZMod 3).val : ℤ) % 3 = m % 3 := by
        rw [ZMod.val_intCast]
        exact Int.emod_emod_of_dvd m (by norm_num)
      have hdiv : (((m : ZMod 3).val : ℤ) - m) % 3 = 0 := by omega
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hdiv
      have hm_eq : ((m : ZMod 3).val : ℤ) = m + 3 * q := by omega
      calc
        t₀ ^ (m : ZMod 3).val = t₀ ^ ((m : ZMod 3).val : ℤ) := (zpow_natCast t₀ _).symm
        _ = t₀ ^ (m + 3 * q) := by rw [hm_eq]
        _ = t₀ ^ m * ((t₀ ^ (3 : ℤ)) ^ q) := by rw [zpow_add, zpow_mul]
        _ = t₀ ^ m := by rw [ht₀_zpow3, one_zpow, mul_one]
    have hle := Nat.card_le_card_of_surjective f hsurj
    rwa [Nat.card_eq_fintype_card (α := ZMod 3), ZMod.card] at hle
  have hcomm_eq : ⁅H, K⁆ = K := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.commutator_le]
      intro h _ k hk
      rw [commutatorElement_def]
      exact K.mul_mem ((inferInstance : K.Normal).conj_mem _ hk h) (K.inv_mem hk)
    · intro x hx
      have hcases : ∀ y : Equiv.Perm (Fin 3), Equiv.Perm.sign y = 1 →
          y = 1 ∨ y = ⁅s.1, c.1⁆ ∨ y = ⁅s.1, c.1⁆⁻¹ := by decide
      rcases hcases x (Equiv.Perm.mem_alternatingGroup.mp hx) with rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact Subgroup.commutator_mem_commutator s.2 c.2
      · exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator s.2 c.2)
  have hK_card : Nat.card ↥K = 3 := by
    let eK : ↥K ≃ {x : Equiv.Perm (Fin 3) // Equiv.Perm.sign x = 1} :=
      { toFun := fun x ↦ ⟨x.1, Equiv.Perm.mem_alternatingGroup.mp x.2⟩
        invFun := fun x ↦ ⟨x.1, Equiv.Perm.mem_alternatingGroup.mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact natCard_eq_of_equiv_subtype _ eK (n := 3) (by decide)
  have hquot_card : Nat.card ↥⁅H, K⁆ = 3 := by rw [hcomm_eq, hK_card]
  have hlagrange :
      3 * Nat.card ↥(H.tensorKernel K) =
        Nat.card (NonabelianTensorProduct (H.conjActionOn K) (K.conjActionOn H)) := by
    have hl := (Subgroup.card_eq_card_quotient_mul_card_subgroup (H.tensorKernel K)).symm
    rwa [Nat.card_congr (H.quotientTensorKernelMulEquiv K).toEquiv, hquot_card] at hl
  have hker_card : Nat.card ↥(H.tensorKernel K) = 1 := by
    have hle' : 3 * Nat.card ↥(H.tensorKernel K) ≤ 3 := hlagrange.trans_le hT_le
    have hpos : 0 < Nat.card ↥(H.tensorKernel K) := Nat.card_pos
    omega
  exact (Subgroup.eq_bot_iff_card _).mpr hker_card

/-- Relative commutativity degree of $(S_3, A_3)$: $d(S_3, A_3) = 2 / 3$. -/
theorem relCommProb_permFin3_alternating :
    Group.relCommProb (⊤ : Subgroup (Equiv.Perm (Fin 3))) (alternatingGroup (Fin 3)) = 2 / 3 := by
  let e :
      {p : ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) × ↥(alternatingGroup (Fin 3)) //
          Commute (p.1 : Equiv.Perm (Fin 3)) (p.2 : Equiv.Perm (Fin 3))} ≃
        {p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) //
          Equiv.Perm.sign p.2 = 1 ∧ p.1 * p.2 = p.2 * p.1} :=
    { toFun := fun q ↦ ⟨(q.1.1.1, q.1.2.1),
        ⟨Equiv.Perm.mem_alternatingGroup.mp q.1.2.2, q.2.eq⟩⟩
      invFun := fun q ↦ ⟨(⟨q.1.1, trivial⟩, ⟨q.1.2, Equiv.Perm.mem_alternatingGroup.mpr q.2.1⟩),
        q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eK : ↥(alternatingGroup (Fin 3)) ≃ {x : Equiv.Perm (Fin 3) // Equiv.Perm.sign x = 1} :=
    { toFun := fun x ↦ ⟨x.1, Equiv.Perm.mem_alternatingGroup.mp x.2⟩
      invFun := fun x ↦ ⟨x.1, Equiv.Perm.mem_alternatingGroup.mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnum := natCard_eq_of_equiv_subtype _ e (n := 12) (by decide)
  have hK := natCard_eq_of_equiv_subtype _ eK (n := 3) (by decide)
  rw [Group.relCommProb_def, hnum, natCard_top_permFin3, hK]
  norm_num

/-- Relative tensor degree of $(S_3, A_3)$ deduced via `theorem_one_two` from
`tensorKernel_permFin3_alternating_eq_bot`: $d^\otimes(S_3, A_3) = 2 / 3$. -/
theorem relTensorDegree_permFin3_alternating :
    relTensorDegree (⊤ : Subgroup (Equiv.Perm (Fin 3))) (alternatingGroup (Fin 3)) = 2 / 3 := by
  have heq := (theorem_one_two (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    (alternatingGroup (Fin 3))).2.2 tensorKernel_permFin3_alternating_eq_bot
  rw [heq.1, heq.2, relCommProb_permFin3_alternating]

/-- Relative exterior degree of $(S_3, A_3)$ deduced via `theorem_one_two` from
`tensorKernel_permFin3_alternating_eq_bot`: $d^\wedge(S_3, A_3) = 2 / 3$. -/
theorem relExteriorDegree_permFin3_alternating :
    relExteriorDegree (⊤ : Subgroup (Equiv.Perm (Fin 3))) (alternatingGroup (Fin 3)) = 2 / 3 := by
  have heq := (theorem_one_two (⊤ : Subgroup (Equiv.Perm (Fin 3)))
    (alternatingGroup (Fin 3))).2.2 tensorKernel_permFin3_alternating_eq_bot
  rw [heq.2, relCommProb_permFin3_alternating]

end PermFinThreeWitness

/-! ### Strict chain witness on $C_2 \times C_2$ -/

section ZModTwoProdWitness

private abbrev ZModTwoProd := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

private lemma isNonabelianTensorMap_zmodTwoProd :
    IsNonabelianTensorMap
      ((⊤ : Subgroup ZModTwoProd).conjActionOn ⊤)
      ((⊤ : Subgroup ZModTwoProd).conjActionOn ⊤)
      (fun x y : ↥(⊤ : Subgroup ZModTwoProd) ↦
        (Multiplicative.ofAdd
          (Multiplicative.toAdd x.1.1 * Multiplicative.toAdd y.1.1,
           Multiplicative.toAdd x.1.1 * Multiplicative.toAdd y.1.2,
           Multiplicative.toAdd x.1.2 * Multiplicative.toAdd y.1.1,
           Multiplicative.toAdd x.1.2 * Multiplicative.toAdd y.1.2) :
          Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))) := by
  refine ⟨fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩ <;>
    · dsimp only
      simp only [Subgroup.coe_mul, Subgroup.coe_conjActionOn_apply, mul_inv_cancel_comm,
        Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← ofAdd_add]
      congr 1
      ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private lemma tprod_zmodTwoProd_eq_one_iff (x y : ↥(⊤ : Subgroup ZModTwoProd)) :
    NonabelianTensorProduct.tprod
        ((⊤ : Subgroup ZModTwoProd).conjActionOn ⊤)
        ((⊤ : Subgroup ZModTwoProd).conjActionOn ⊤) x y = 1 ↔
      x = 1 ∨ y = 1 := by
  constructor
  · intro ht
    have hφ := congrArg (NonabelianTensorProduct.lift _ isNonabelianTensorMap_zmodTwoProd) ht
    rw [NonabelianTensorProduct.lift_tprod, map_one] at hφ
    have hadd := Multiplicative.ofAdd.injective hφ
    have hdec : ∀ a b : ZMod 2 × ZMod 2,
        (a.1 * b.1, a.1 * b.2, a.2 * b.1, a.2 * b.2) = (0, 0, 0, 0) →
        a = (0, 0) ∨ b = (0, 0) := by decide
    rcases hdec (Multiplicative.toAdd x.1.1, Multiplicative.toAdd x.1.2)
        (Multiplicative.toAdd y.1.1, Multiplicative.toAdd y.1.2) hadd with hx | hy
    · exact Or.inl (Subtype.ext (Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst hx))
        (Multiplicative.toAdd.injective (congrArg Prod.snd hx))))
    · exact Or.inr (Subtype.ext (Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst hy))
        (Multiplicative.toAdd.injective (congrArg Prod.snd hy))))
  · rintro (rfl | rfl)
    · exact NonabelianTensorProduct.tprod_one_left y
    · exact NonabelianTensorProduct.tprod_one_right x

private lemma isNonabelianTensorMap_det2_zmodTwoProd :
    IsNonabelianTensorMap
      ((⊤ : Subgroup ZModTwoProd).conjActionOn ⊤)
      ((⊤ : Subgroup ZModTwoProd).conjActionOn ⊤)
      (fun x y : ↥(⊤ : Subgroup ZModTwoProd) ↦
        Multiplicative.ofAdd
          (Multiplicative.toAdd x.1.1 * Multiplicative.toAdd y.1.2 -
           Multiplicative.toAdd y.1.1 * Multiplicative.toAdd x.1.2)) := by
  refine ⟨fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩ <;>
    · dsimp only
      simp only [Subgroup.coe_mul, Subgroup.coe_conjActionOn_apply, mul_inv_cancel_comm,
        Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← ofAdd_add]
      congr 1
      ring

private lemma wedge_zmodTwoProd_eq_one_iff (x y : ↥(⊤ : Subgroup ZModTwoProd)) :
    Subgroup.NonabelianExterior.wedge x y = 1 ↔ x = 1 ∨ y = 1 ∨ x = y := by
  constructor
  · intro hw
    let φ := Subgroup.NonabelianExterior.lift _ isNonabelianTensorMap_det2_zmodTwoProd
      fun a _ ↦ by dsimp only; rw [sub_self, ofAdd_zero]
    have hφ := congrArg φ hw
    rw [Subgroup.NonabelianExterior.lift_wedge, map_one] at hφ
    have hadd : Multiplicative.toAdd x.1.1 * Multiplicative.toAdd y.1.2 -
        Multiplicative.toAdd y.1.1 * Multiplicative.toAdd x.1.2 = 0 :=
      Multiplicative.ofAdd.injective hφ
    have hdec : ∀ a b : ZMod 2 × ZMod 2, a.1 * b.2 - b.1 * a.2 = 0 →
        a = (0, 0) ∨ b = (0, 0) ∨ a = b := by decide
    rcases hdec (Multiplicative.toAdd x.1.1, Multiplicative.toAdd x.1.2)
        (Multiplicative.toAdd y.1.1, Multiplicative.toAdd y.1.2) hadd with hx | hy | hxy
    · exact Or.inl (Subtype.ext (Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst hx))
        (Multiplicative.toAdd.injective (congrArg Prod.snd hx))))
    · exact Or.inr (Or.inl (Subtype.ext (Prod.ext
        (Multiplicative.toAdd.injective (congrArg Prod.fst hy))
        (Multiplicative.toAdd.injective (congrArg Prod.snd hy)))))
    · exact Or.inr (Or.inr (Subtype.ext (Prod.ext
        (Multiplicative.toAdd.injective (congrArg Prod.fst hxy))
        (Multiplicative.toAdd.injective (congrArg Prod.snd hxy)))))
  · rintro (rfl | rfl | rfl)
    · exact Subgroup.NonabelianExterior.wedge_one_left y
    · exact Subgroup.NonabelianExterior.wedge_one_right x
    · exact Subgroup.NonabelianExterior.wedge_eq_one_of_coe_eq rfl

private lemma natCard_top_zmodTwoProd :
    Nat.card ↥(⊤ : Subgroup ZModTwoProd) = 4 := by
  rw [Subgroup.card_top, Nat.card_prod, Nat.card_eq_fintype_card]
  decide

/-- Tensor degree of $C_2 \times C_2$: $d^\otimes(C_2 \times C_2) = 7 / 16$. -/
theorem tensorDegree_zmodTwoProd :
    tensorDegree (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 7 / 16 := by
  let e :
      {p : ↥(⊤ : Subgroup ZModTwoProd) × ↥(⊤ : Subgroup ZModTwoProd) //
          NonabelianTensorProduct.tprod
            ((⊤ : Subgroup ZModTwoProd).conjActionOn ⊤)
            ((⊤ : Subgroup ZModTwoProd).conjActionOn ⊤) p.1 p.2 = 1} ≃
        {p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) // p.1 = (0, 0) ∨ p.2 = (0, 0)} :=
    { toFun := fun q ↦ ⟨((Multiplicative.toAdd q.1.1.1.1, Multiplicative.toAdd q.1.1.1.2),
          (Multiplicative.toAdd q.1.2.1.1, Multiplicative.toAdd q.1.2.1.2)), by
        rcases (tprod_zmodTwoProd_eq_one_iff q.1.1 q.1.2).mp q.2 with h1 | h2
        · left; rw [h1]; rfl
        · right; rw [h2]; rfl⟩
      invFun := fun q ↦ ⟨(⟨(Multiplicative.ofAdd q.1.1.1, Multiplicative.ofAdd q.1.1.2),
          trivial⟩, ⟨(Multiplicative.ofAdd q.1.2.1, Multiplicative.ofAdd q.1.2.2), trivial⟩),
        (tprod_zmodTwoProd_eq_one_iff _ _).mpr (by
          rcases q.2 with h1 | h2
          · left; exact Subtype.ext (Prod.ext
              (congrArg Multiplicative.ofAdd (congrArg Prod.fst h1))
              (congrArg Multiplicative.ofAdd (congrArg Prod.snd h1)))
          · right; exact Subtype.ext (Prod.ext
              (congrArg Multiplicative.ofAdd (congrArg Prod.fst h2))
              (congrArg Multiplicative.ofAdd (congrArg Prod.snd h2))))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnum := natCard_eq_of_equiv_subtype _ e (n := 7) (by decide)
  rw [tensorDegree_def, relTensorDegree_def, hnum, natCard_top_zmodTwoProd]
  norm_num

/-- Exterior degree of $C_2 \times C_2$: $d^\wedge(C_2 \times C_2) = 5 / 8$. -/
theorem exteriorDegree_zmodTwoProd :
    exteriorDegree (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 5 / 8 := by
  let e :
      {p : ↥(⊤ : Subgroup ZModTwoProd) × ↥(⊤ : Subgroup ZModTwoProd) //
          Subgroup.NonabelianExterior.wedge p.1 p.2 = 1} ≃
        {p : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) //
          p.1 = (0, 0) ∨ p.2 = (0, 0) ∨ p.1 = p.2} :=
    { toFun := fun q ↦ ⟨((Multiplicative.toAdd q.1.1.1.1, Multiplicative.toAdd q.1.1.1.2),
          (Multiplicative.toAdd q.1.2.1.1, Multiplicative.toAdd q.1.2.1.2)), by
        rcases (wedge_zmodTwoProd_eq_one_iff q.1.1 q.1.2).mp q.2 with h1 | h2 | h12
        · left; rw [h1]; rfl
        · right; left; rw [h2]; rfl
        · right; right; rw [h12]⟩
      invFun := fun q ↦ ⟨(⟨(Multiplicative.ofAdd q.1.1.1, Multiplicative.ofAdd q.1.1.2),
          trivial⟩, ⟨(Multiplicative.ofAdd q.1.2.1, Multiplicative.ofAdd q.1.2.2), trivial⟩),
        (wedge_zmodTwoProd_eq_one_iff _ _).mpr (by
          rcases q.2 with h1 | h2 | h12
          · left; exact Subtype.ext (Prod.ext
              (congrArg Multiplicative.ofAdd (congrArg Prod.fst h1))
              (congrArg Multiplicative.ofAdd (congrArg Prod.snd h1)))
          · right; left; exact Subtype.ext (Prod.ext
              (congrArg Multiplicative.ofAdd (congrArg Prod.fst h2))
              (congrArg Multiplicative.ofAdd (congrArg Prod.snd h2)))
          · right; right; exact Subtype.ext (Prod.ext
              (congrArg Multiplicative.ofAdd (congrArg Prod.fst h12))
              (congrArg Multiplicative.ofAdd (congrArg Prod.snd h12))))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnum := natCard_eq_of_equiv_subtype _ e (n := 10) (by decide)
  rw [exteriorDegree_def, relExteriorDegree_def, hnum, natCard_top_zmodTwoProd]
  norm_num

/-- Commutativity degree of $C_2 \times C_2$: $d(C_2 \times C_2) = 1$. -/
theorem commProb_zmodTwoProd :
    commProb (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 1 := by
  rw [← Group.relCommProb_top_top_eq_commProb, Group.relCommProb_eq_one]

/-- Strict chain witness on $C_2 \times C_2$:
$d^\otimes(C_2 \times C_2) < d^\wedge(C_2 \times C_2) < d(C_2 \times C_2)$. -/
theorem tensorDegree_lt_exteriorDegree_lt_commProb_zmodTwoProd :
    tensorDegree (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) <
        exteriorDegree (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
      exteriorDegree (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) <
        commProb (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  rw [tensorDegree_zmodTwoProd, exteriorDegree_zmodTwoProd, commProb_zmodTwoProd]
  constructor <;> norm_num

end ZModTwoProdWitness

/-! ### Sharpness witness on $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times C_4)$ -/

section ZModTwoProdFourWitness

private abbrev ZModTwoProdFour := Multiplicative (ZMod 2) × Multiplicative (ZMod 4)

/-- Left direct factor $C_2 \times \{1\}$ of $C_2 \times C_4$. -/
def zmodTwoProdFourH : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) :=
  (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥

/-- Definitional unfolding of `zmodTwoProdFourH`. -/
lemma zmodTwoProdFourH_def :
    zmodTwoProdFourH = (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥ := by
  rfl

/-- Normality of `zmodTwoProdFourH` in $C_2 \times C_4$. -/
instance instNormalZModTwoProdFourH : zmodTwoProdFourH.Normal := by
  rw [zmodTwoProdFourH_def]
  infer_instance

/-- Right direct factor $\{1\} \times C_4$ of $C_2 \times C_4$. -/
def zmodTwoProdFourK : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) :=
  (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤

/-- Definitional unfolding of `zmodTwoProdFourK`. -/
lemma zmodTwoProdFourK_def :
    zmodTwoProdFourK = (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤ := by
  rfl

/-- Normality of `zmodTwoProdFourK` in $C_2 \times C_4$. -/
instance instNormalZModTwoProdFourK : zmodTwoProdFourK.Normal := by
  rw [zmodTwoProdFourK_def]
  infer_instance

private lemma snd_eq_one_of_mem_H (h : zmodTwoProdFourH) : h.1.2 = 1 := by
  have hm : (h : ZModTwoProdFour) ∈ (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥ := by
    rw [← zmodTwoProdFourH_def]
    exact h.2
  exact hm.2

private lemma fst_eq_one_of_mem_K (k : zmodTwoProdFourK) : k.1.1 = 1 := by
  have hm : (k : ZModTwoProdFour) ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤ := by
    rw [← zmodTwoProdFourK_def]
    exact k.2
  exact hm.1

private lemma isNonabelianTensorMap_zmodTwoProdFour :
    IsNonabelianTensorMap
      (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
      (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH)
      (fun (h : zmodTwoProdFourH) (k : zmodTwoProdFourK) ↦
        Multiplicative.ofAdd
          (Multiplicative.toAdd h.1.1 *
            ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd k.1.2))) := by
  refine ⟨fun h₁ h₂ k ↦ ?_, fun h k₁ k₂ ↦ ?_⟩
  · dsimp only
    simp only [Subgroup.coe_mul, Subgroup.coe_conjActionOn_apply, mul_inv_cancel_comm,
      Prod.fst_mul, toAdd_mul, ← ofAdd_add]
    congr 1; ring
  · dsimp only
    simp only [Subgroup.coe_mul, Subgroup.coe_conjActionOn_apply, mul_inv_cancel_comm,
      Prod.snd_mul, toAdd_mul, map_add, ← ofAdd_add]
    congr 1; ring

private noncomputable def tensorMulEquivZModTwoProdFour :
    NonabelianTensorProduct
        (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
        (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) ≃*
      Multiplicative (ZMod 2) :=
  let cast : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  let h₀ : zmodTwoProdFourH :=
    ⟨(Multiplicative.ofAdd 1, 1), by rw [zmodTwoProdFourH_def]; exact ⟨trivial, rfl⟩⟩
  let k₀ : zmodTwoProdFourK :=
    ⟨(1, Multiplicative.ofAdd 1), by rw [zmodTwoProdFourK_def]; exact ⟨rfl, trivial⟩⟩
  let t₀ := NonabelianTensorProduct.tprod
    (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
    (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) h₀ k₀
  have ht₀_sq : t₀ * t₀ = 1 := by
    have hfix : zmodTwoProdFourH.conjActionOn zmodTwoProdFourK h₀ k₀ = k₀ := by
      apply Subtype.ext; rw [Subgroup.coe_conjActionOn_apply]; exact mul_inv_cancel_comm _ _
    have hsq : h₀ * h₀ = 1 := by
      apply Subtype.ext; apply Prod.ext
      · change Multiplicative.ofAdd (1 + 1 : ZMod 2) = 1
        rw [show (1 + 1 : ZMod 2) = 0 by decide, ofAdd_zero]
      · simp [h₀]
    dsimp only [t₀]
    rw [← NonabelianTensorProduct.tprod_mul_left_of_fix h₀ hfix, hsq,
      NonabelianTensorProduct.tprod_one_left]
  let fwd := NonabelianTensorProduct.lift _ isNonabelianTensorMap_zmodTwoProdFour
  let bwd : Multiplicative (ZMod 2) →*
      NonabelianTensorProduct
        (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
        (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) :=
    { toFun z := if Multiplicative.toAdd z = 0 then 1 else t₀
      map_one' := by simp
      map_mul' a b := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd a) with ha | ha <;>
          rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1)
            (Multiplicative.toAdd b) with hb | hb <;>
          simp only [toAdd_mul, ha, hb, zero_add, add_zero, ↓reduceIte, mul_one, one_mul]
        · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [h11, h10, ↓reduceIte, ht₀_sq] }
  have hk_pow : ∀ (n : ℕ), NonabelianTensorProduct.tprod
      (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
      (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) h₀ (k₀ ^ n) = t₀ ^ n := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, NonabelianTensorProduct.tprod_one_right]
    | succ n ih =>
        have hfix : zmodTwoProdFourK.conjActionOn zmodTwoProdFourH k₀ h₀ = h₀ := by
          apply Subtype.ext; rw [Subgroup.coe_conjActionOn_apply]; exact mul_inv_cancel_comm _ _
        rw [pow_succ, pow_succ, NonabelianTensorProduct.tprod_mul_right_of_fix _ hfix, ih]
  { toFun := fwd
    invFun := bwd
    map_mul' := map_mul fwd
    left_inv x := by
      have hcomp : bwd.comp fwd = MonoidHom.id _ := NonabelianTensorProduct.hom_ext fun h k ↦ by
        change bwd (fwd (NonabelianTensorProduct.tprod _ _ h k)) =
          NonabelianTensorProduct.tprod _ _ h k
        dsimp only [fwd]
        rw [NonabelianTensorProduct.lift_tprod]
        have hh2 : h.1.2 = 1 := snd_eq_one_of_mem_H h
        have hk1_fst : k.1.1 = 1 := fst_eq_one_of_mem_K k
        have hh : h = 1 ∨ h = h₀ := by
          rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1)
              (Multiplicative.toAdd h.1.1) with h0 | h1
          · left; exact Subtype.ext (Prod.ext (Multiplicative.toAdd.injective h0) hh2)
          · right; exact Subtype.ext (Prod.ext (Multiplicative.toAdd.injective h1) hh2)
        rcases hh with rfl | rfl
        · simp [NonabelianTensorProduct.tprod_one_left]
        · have hk : k = 1 ∨ k = k₀ ∨ k = k₀ ^ 2 ∨ k = k₀ ^ 3 := by
            have hdec : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
            rcases hdec (Multiplicative.toAdd k.1.2) with hk0 | hk1 | hk2 | hk3
            · left; exact Subtype.ext (Prod.ext hk1_fst (Multiplicative.toAdd.injective hk0))
            · right; left
              exact Subtype.ext (Prod.ext hk1_fst (Multiplicative.toAdd.injective hk1))
            · right; right; left; apply Subtype.ext; refine Prod.ext hk1_fst ?_
              apply Multiplicative.toAdd.injective
              rw [hk2]
              dsimp only [k₀]
              simp only [SubmonoidClass.coe_pow, Prod.pow_snd, toAdd_pow, nsmul_eq_mul,
                Nat.cast_ofNat]
              decide
            · right; right; right; apply Subtype.ext; refine Prod.ext hk1_fst ?_
              apply Multiplicative.toAdd.injective
              rw [hk3]
              dsimp only [k₀]
              simp only [SubmonoidClass.coe_pow, Prod.pow_snd, toAdd_pow, nsmul_eq_mul,
                Nat.cast_ofNat]
              decide
          rcases hk with rfl | rfl | rfl | rfl
          · simp [NonabelianTensorProduct.tprod_one_right]
          · have hc1 : Multiplicative.toAdd h₀.1.1 * cast (Multiplicative.toAdd k₀.1.2) =
                (1 : ZMod 2) := by
              simp [h₀, k₀, cast]
            rw [hc1]
            simp [bwd, t₀]
          · have ht2 : NonabelianTensorProduct.tprod
                (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
                (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) h₀ (k₀ ^ 2) = 1 := by
              rw [hk_pow 2, sq, ht₀_sq]
            have hc2 : Multiplicative.toAdd h₀.1.1 * cast (Multiplicative.toAdd (k₀ ^ 2).1.2) =
                (0 : ZMod 2) := by
              dsimp only [h₀, k₀, cast]
              simp only [SubmonoidClass.coe_pow, Prod.pow_snd, toAdd_pow, nsmul_eq_mul,
                Nat.cast_ofNat, toAdd_ofAdd, one_mul]
              decide
            rw [ht2, hc2]
            simp [bwd]
          · have ht3 : NonabelianTensorProduct.tprod
                (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
                (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) h₀ (k₀ ^ 3) = t₀ := by
              rw [hk_pow 3, pow_succ, sq, ht₀_sq, one_mul]
            have hc3 : Multiplicative.toAdd h₀.1.1 * cast (Multiplicative.toAdd (k₀ ^ 3).1.2) =
                (1 : ZMod 2) := by
              dsimp only [h₀, k₀, cast]
              simp only [SubmonoidClass.coe_pow, Prod.pow_snd, toAdd_pow, nsmul_eq_mul,
                Nat.cast_ofNat, toAdd_ofAdd, one_mul]
              decide
            rw [ht3, hc3]
            simp [bwd, t₀]
      exact DFunLike.congr_fun hcomp x
    right_inv z := by
      rcases (by decide : ∀ w : ZMod 2, w = 0 ∨ w = 1) (Multiplicative.toAdd z) with hz | hz
      · have hz1 : z = 1 := Multiplicative.toAdd.injective hz
        rw [hz1, map_one, map_one]
      · have hzz : z = Multiplicative.ofAdd (1 : ZMod 2) := Multiplicative.toAdd.injective hz
        rw [hzz]
        change fwd (if (1 : ZMod 2) = 0 then 1 else t₀) = Multiplicative.ofAdd 1
        simp only [one_ne_zero, ↓reduceIte, fwd, t₀, NonabelianTensorProduct.lift_tprod]
        congr 1 }

private lemma tprod_zmodTwoProdFour_eq_one_iff (h : zmodTwoProdFourH) (k : zmodTwoProdFourK) :
    NonabelianTensorProduct.tprod
        (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
        (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) h k = 1 ↔
      h = 1 ∨ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd k.1.2) = 0 := by
  have he :
      NonabelianTensorProduct.tprod
          (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
          (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) h k = 1 ↔
        tensorMulEquivZModTwoProdFour
          (NonabelianTensorProduct.tprod
            (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
            (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) h k) = 1 :=
    (map_eq_one_iff _ tensorMulEquivZModTwoProdFour.injective).symm
  rw [he]
  change NonabelianTensorProduct.lift _ isNonabelianTensorMap_zmodTwoProdFour
    (NonabelianTensorProduct.tprod
      (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
      (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) h k) = 1 ↔ _
  have hmul0 : ∀ a b : ZMod 2, a * b = 0 ↔ a = 0 ∨ b = 0 := by decide
  rw [NonabelianTensorProduct.lift_tprod, ofAdd_eq_one, hmul0]
  constructor
  · rintro (hh | hk)
    · exact Or.inl (Subtype.ext (Prod.ext (Multiplicative.toAdd.injective hh)
        (snd_eq_one_of_mem_H h)))
    · exact Or.inr hk
  · rintro (rfl | hk)
    · left; rfl
    · right; exact hk

/-- Cardinality of the tensor commutator kernel in $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times
C_4)$: $|J(G, H, K)| = 2$. -/
theorem natCard_tensorKernel_zmodTwoProdFour :
    Nat.card ↥(zmodTwoProdFourH.tensorKernel zmodTwoProdFourK) = 2 := by
  have htop : zmodTwoProdFourH.tensorKernel zmodTwoProdFourK = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro t
    rw [Subgroup.mem_tensorKernel_iff]
    have hcomm : ⁅zmodTwoProdFourH, zmodTwoProdFourK⁆ = ⊥ :=
      le_bot_iff.mp ((Subgroup.commutator_mono le_top le_top).trans_eq
        (_root_.commutator_eq_bot ZModTwoProdFour))
    exact Subtype.ext (Subgroup.mem_bot.mp (hcomm ▸ (zmodTwoProdFourH.tensorKappaHom
      zmodTwoProdFourK t).2))
  rw [htop, Subgroup.card_top, Nat.card_congr tensorMulEquivZModTwoProdFour.toEquiv,
    Nat.card_eq_fintype_card]
  decide

private lemma natCard_zmodTwoProdFourH : Nat.card ↥zmodTwoProdFourH = 2 := by
  let e : ↥zmodTwoProdFourH ≃ {x : ZMod 2 // x = x} :=
    { toFun := fun h ↦ ⟨Multiplicative.toAdd h.1.1, rfl⟩
      invFun := fun x ↦ ⟨(Multiplicative.ofAdd x.1, 1),
        by rw [zmodTwoProdFourH_def]; exact ⟨trivial, rfl⟩⟩
      left_inv := fun h ↦ Subtype.ext (Prod.ext rfl (snd_eq_one_of_mem_H h).symm)
      right_inv := fun _ ↦ rfl }
  exact natCard_eq_of_equiv_subtype _ e (n := 2) (by decide)

private lemma natCard_zmodTwoProdFourK : Nat.card ↥zmodTwoProdFourK = 4 := by
  let e : ↥zmodTwoProdFourK ≃ {y : ZMod 4 // y = y} :=
    { toFun := fun k ↦ ⟨Multiplicative.toAdd k.1.2, rfl⟩
      invFun := fun y ↦ ⟨(1, Multiplicative.ofAdd y.1),
        by rw [zmodTwoProdFourK_def]; exact ⟨rfl, trivial⟩⟩
      left_inv := fun k ↦ Subtype.ext (Prod.ext (fst_eq_one_of_mem_K k).symm rfl)
      right_inv := fun _ ↦ rfl }
  exact natCard_eq_of_equiv_subtype _ e (n := 4) (by decide)

/-- Relative tensor degree of $(C_2 \times \{1\}, \{1\} \times C_4)$ in $C_2 \times C_4$:
$d^\otimes(H, K) = 3 / 4$. -/
theorem relTensorDegree_zmodTwoProdFour :
    relTensorDegree zmodTwoProdFourH zmodTwoProdFourK = 3 / 4 := by
  let cast : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  let e :
      {p : zmodTwoProdFourH × zmodTwoProdFourK //
          NonabelianTensorProduct.tprod
            (zmodTwoProdFourH.conjActionOn zmodTwoProdFourK)
            (zmodTwoProdFourK.conjActionOn zmodTwoProdFourH) p.1 p.2 = 1} ≃
        {p : ZMod 2 × ZMod 4 // p.1 = 0 ∨ cast p.2 = 0} :=
    { toFun := fun q ↦ ⟨(Multiplicative.toAdd q.1.1.1.1, Multiplicative.toAdd q.1.2.1.2), by
        rcases (tprod_zmodTwoProdFour_eq_one_iff q.1.1 q.1.2).mp q.2 with h1 | hk
        · left; rw [h1]; rfl
        · right; exact hk⟩
      invFun := fun q ↦
        ⟨(⟨(Multiplicative.ofAdd q.1.1, 1), by rw [zmodTwoProdFourH_def]; exact ⟨trivial, rfl⟩⟩,
          ⟨(1, Multiplicative.ofAdd q.1.2), by rw [zmodTwoProdFourK_def]; exact ⟨rfl, trivial⟩⟩),
        (tprod_zmodTwoProdFour_eq_one_iff _ _).mpr (by
          rcases q.2 with h1 | hk
          · left; exact Subtype.ext (Prod.ext (Multiplicative.toAdd.injective h1) rfl)
          · right; exact hk)⟩
      left_inv := fun q ↦ Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext rfl (snd_eq_one_of_mem_H q.1.1).symm))
        (Subtype.ext (Prod.ext (fst_eq_one_of_mem_K q.1.2).symm rfl)))
      right_inv := fun _ ↦ rfl }
  have hnum := natCard_eq_of_equiv_subtype _ e (n := 6) (by decide)
  rw [relTensorDegree_def, hnum, natCard_zmodTwoProdFourH, natCard_zmodTwoProdFourK]
  norm_num

/-- Sharpness witness: on $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times C_4)$, all four repaired
bounds of Theorem 1.1 attain exact equality ($3 / 4 = 3 / 4$). -/
theorem theorem_one_one_zmodTwoProdFour_eq :
    let H := zmodTwoProdFourH
    let K := zmodTwoProdFourK
    let p : ℚ := (Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))).minFac
    (Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) +
        (Nat.card ↥(K.tensorCentralizer H) : ℚ) / (Nat.card H : ℚ) *
          (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) =
      relTensorDegree H K) ∧
    (Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) +
        (Nat.card ↥(H.tensorCentralizer K) : ℚ) / (Nat.card K : ℚ) *
          (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) =
      relTensorDegree H K) ∧
    (relTensorDegree H K =
      Group.relCommProb H K -
        (1 - p⁻¹) *
          (((Nat.card
                ↥((Subgroup.centralizer
                    (K : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)))).subgroupOf H) :
                ℚ) -
              (Nat.card ↥(K.tensorCentralizer H) : ℚ)) /
            (Nat.card H : ℚ))) ∧
    (relTensorDegree H K =
      Group.relCommProb H K -
        (1 - p⁻¹) *
          (((Nat.card
                ↥((Subgroup.centralizer
                    (H : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)))).subgroupOf K) :
                ℚ) -
              (Nat.card ↥(H.tensorCentralizer K) : ℚ)) /
            (Nat.card K : ℚ))) := by
  have hprob : Group.relCommProb zmodTwoProdFourH zmodTwoProdFourK = 1 :=
    Group.relCommProb_eq_one _ _
  have htenH : zmodTwoProdFourK.tensorCentralizer zmodTwoProdFourH = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    have ht := (Subgroup.mem_tensorCentralizer_iff zmodTwoProdFourK zmodTwoProdFourH).mp hh
      ⟨(1, Multiplicative.ofAdd 1), by rw [zmodTwoProdFourK_def]; exact ⟨rfl, trivial⟩⟩
    rw [Subgroup.tprod_eq_one_iff_swap, tprod_zmodTwoProdFour_eq_one_iff] at ht
    rcases ht with h1 | hk
    · exact Subgroup.mem_bot.mpr h1
    · exfalso; revert hk; decide
  have htenH_card : Nat.card ↥(zmodTwoProdFourK.tensorCentralizer zmodTwoProdFourH) = 1 := by
    rw [htenH, Subgroup.card_bot]
  have htenK_card : Nat.card ↥(zmodTwoProdFourH.tensorCentralizer zmodTwoProdFourK) = 2 := by
    let cast : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    let e : ↥(zmodTwoProdFourH.tensorCentralizer zmodTwoProdFourK) ≃
        {y : ZMod 4 // cast y = 0} :=
      { toFun := fun k ↦ ⟨Multiplicative.toAdd k.1.1.2, by
          have hk := (Subgroup.mem_tensorCentralizer_iff zmodTwoProdFourH zmodTwoProdFourK).mp k.2
            ⟨(Multiplicative.ofAdd 1, 1), by rw [zmodTwoProdFourH_def]; exact ⟨trivial, rfl⟩⟩
          rw [tprod_zmodTwoProdFour_eq_one_iff] at hk
          rcases hk with h1 | hc
          · exfalso; have h0 : (1 : ZMod 2) = 0 := congrArg (fun x : zmodTwoProdFourH ↦
              Multiplicative.toAdd x.1.1) h1
            revert h0; decide
          · exact hc⟩
        invFun := fun y ↦
          ⟨⟨(1, Multiplicative.ofAdd y.1), by rw [zmodTwoProdFourK_def]; exact ⟨rfl, trivial⟩⟩,
          (Subgroup.mem_tensorCentralizer_iff _ _).mpr fun _ ↦
            (tprod_zmodTwoProdFour_eq_one_iff _ _).mpr (Or.inr y.2)⟩
        left_inv := fun k ↦
          Subtype.ext (Subtype.ext (Prod.ext (fst_eq_one_of_mem_K k.1).symm rfl))
        right_inv := fun _ ↦ rfl }
    exact natCard_eq_of_equiv_subtype _ e (n := 2) (by decide)
  have hcentH : (Subgroup.centralizer (zmodTwoProdFourK : Set ZModTwoProdFour)).subgroupOf
      zmodTwoProdFourH = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro h
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    intro x _
    exact mul_comm x h.1
  have hcentK : (Subgroup.centralizer (zmodTwoProdFourH : Set ZModTwoProdFour)).subgroupOf
      zmodTwoProdFourK = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro k
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    intro x _
    exact mul_comm x k.1
  have hG : (Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))).minFac = 2 := by
    have hcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 8 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [hcard]; decide
  dsimp only
  rw [hprob, natCard_tensorKernel_zmodTwoProdFour, htenH_card, htenK_card, hcentH, hcentK,
    Subgroup.card_top, Subgroup.card_top, natCard_zmodTwoProdFourH, natCard_zmodTwoProdFourK,
    relTensorDegree_zmodTwoProdFour, hG]
  norm_num

end ZModTwoProdFourWitness

end Papers.arxiv_1309_5983
