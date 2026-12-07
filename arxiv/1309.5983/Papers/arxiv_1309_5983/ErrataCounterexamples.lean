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
public import Papers.arxiv_1309_5983.Examples

import Mathlib.Tactic.Linarith

/-!
# Counterexamples to Unrepaired Statements in `arXiv:1309.5983v2`

Compiling counterexamples on genuine finite-group carriers satisfying every standing and local
assumption of Ahmad M. A. Alghamdi and Francesco G. Russo, *"Remarks on the tensor degree of
finite groups"* (`arXiv:1309.5983v2`, `main.tex`):

1. **Subgroup-denominator mismatch in Theorem 1.1 (`main.tex` lines 77–78, 132–140)**:
   on $C_2 \times C_4$ with normal subgroups $H = C_2 \times \{1\}$ and $K = \{1\} \times C_4$
   satisfying $H \sqcup K = \top$, the literal lower and upper bounds pairing $|C_K^\otimes(H)|$ and
   $|C_K(H)| - |C_K^\otimes(H)|$ with denominator $|H|$ fail ($1 \not\le 3/4$ and
   $3/4 \not\le 1/2$).
2. **Ambient centralizer index in Lemma 2.1 (`main.tex` line 115)**: on the same
   $(C_2 \times C_4, C_2 \times \{1\}, \{1\} \times C_4)$ witness with $H \sqcup K = \top$, the
   ambient centralizer index $|C_G(h_i) : C_G^\otimes(h_i)|$ at $h = ((1 \bmod 2), 0)$ is at least
   $4$, exceeding $|J(G, H, K)| = 2$.
3. **Exterior product generating set (`main.tex` line 84)**: on $C_2 \times C_2$ with
   $H = C_2 \times \{1\}$ and $K = \{1\} \times C_2$ ($H \sqcap K = \bot$), the subgroup generated
   by $\{x \wedge y \mid x, y \in H \cap K\}$ is trivial whereas $H \wedge K$ is nontrivial.
4. **Right-conjugation compatibility and tensor relations (`main.tex` lines 57–60)**: under right
   conjugation $x^y := y^{-1} x y$, the stated compatibility condition fails on $S_3$ (even at
   $k_1 = 1$), and the stated tensor relations evaluated under $\kappa$ fail on $S_4$ under both
   left and right commutators.
5. **Non-normal relative commutativity class count (`main.tex` line 71)**: on $S_3$ with the
   non-normal subgroup $H = \langle (0\;1) \rangle$ and $K = S_3$, $d(H, K) = 2/3 \neq 1 =
   k_K(H) / |H|$.

## Main declarations

* `Papers.«arxiv-1309.5983».erratum_theorem_one_one_a`
* `Papers.«arxiv-1309.5983».erratum_theorem_one_one_b`
* `Papers.«arxiv-1309.5983».erratum_lemma_two_one`
* `Papers.«arxiv-1309.5983».erratum_exterior_closure_inter`
* `Papers.«arxiv-1309.5983».erratum_compatible_action_literal`
* `Papers.«arxiv-1309.5983».erratum_tensor_relations_kappa`
* `Papers.«arxiv-1309.5983».nonnormalConjSetoid`,
  `Papers.«arxiv-1309.5983».nonnormalConjSetoid_iff`,
  `Papers.«arxiv-1309.5983».erratum_commProb_nonnormal_conjOrbitCount`

## Source correspondence

* `main.tex` (`arXiv:1309.5983v2`):
  - Lines 77–78, 132–140 (Theorem 1.1):
    `Papers.«arxiv-1309.5983».erratum_theorem_one_one_a`,
    `Papers.«arxiv-1309.5983».erratum_theorem_one_one_b`.
  - Line 115 (Lemma 2.1): `Papers.«arxiv-1309.5983».erratum_lemma_two_one`.
  - Line 84: `Papers.«arxiv-1309.5983».erratum_exterior_closure_inter`.
  - Lines 57–60: `Papers.«arxiv-1309.5983».erratum_compatible_action_literal`,
    `Papers.«arxiv-1309.5983».erratum_tensor_relations_kappa`.
  - Line 71: `Papers.«arxiv-1309.5983».erratum_commProb_nonnormal_conjOrbitCount`.

## Formalization notes

See `Papers/arxiv-1309.5983/README.md` (`## Formalization Notes`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_1309_5983

open Group

/-! ### Counterexamples on $C_2 \times C_4$ -/

section ZModTwoProdFourErrata

private lemma zmodTwoProdFour_sup_eq_top :
    zmodTwoProdFourH ⊔ zmodTwoProdFourK = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (x.1, 1) * (1, x.2) := by ext <;> simp
  rw [hx]
  refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right ?_)
  · rw [zmodTwoProdFourH_def]; exact ⟨trivial, rfl⟩
  · rw [zmodTwoProdFourK_def]; exact ⟨rfl, trivial⟩

private lemma natCard_zmodTwoProdFourH_err : Nat.card ↥zmodTwoProdFourH = 2 := by
  let e : ↥zmodTwoProdFourH ≃ ZMod 2 :=
    { toFun := fun h ↦ Multiplicative.toAdd h.1.1
      invFun := fun a ↦
        ⟨(Multiplicative.ofAdd a, 1), by rw [zmodTwoProdFourH_def]; exact ⟨trivial, rfl⟩⟩
      left_inv := fun h ↦ by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · have hm : (h : Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) ∈
              (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥ := zmodTwoProdFourH_def ▸ h.2
          exact hm.2.symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private lemma natCard_zmodTwoProdFourK_err : Nat.card ↥zmodTwoProdFourK = 4 := by
  let e : ↥zmodTwoProdFourK ≃ ZMod 4 :=
    { toFun := fun k ↦ Multiplicative.toAdd k.1.2
      invFun := fun b ↦
        ⟨(1, Multiplicative.ofAdd b), by rw [zmodTwoProdFourK_def]; exact ⟨rfl, trivial⟩⟩
      left_inv := fun k ↦ by
        apply Subtype.ext; apply Prod.ext
        · have hm : (k : Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) ∈
              (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤ := zmodTwoProdFourK_def ▸ k.2
          exact hm.1.symm
        · rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

private lemma natCard_zmodTwoProdFour_minFac :
    (Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))).minFac = 2 := by
  have hcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 8 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hcard]
  decide

private lemma natCard_tensorCentralizer_zmodTwoProdFour :
    Nat.card ↥(zmodTwoProdFourH.tensorCentralizer zmodTwoProdFourK) = 2 := by
  obtain ⟨_, haR, _, _⟩ := theorem_one_one_zmodTwoProdFour_eq
  have hprob : Group.relCommProb zmodTwoProdFourH zmodTwoProdFourK = 1 :=
    Group.relCommProb_eq_one _ _
  rw [hprob, natCard_tensorKernel_zmodTwoProdFour, natCard_zmodTwoProdFourK_err,
    relTensorDegree_zmodTwoProdFour] at haR
  have hq : (Nat.card ↥(zmodTwoProdFourH.tensorCentralizer zmodTwoProdFourK) : ℚ) = 2 := by
    linarith
  exact_mod_cast hq

private lemma natCard_centralizer_zmodTwoProdFour :
    Nat.card
        ↥((Subgroup.centralizer
            (zmodTwoProdFourH : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)))).subgroupOf
          zmodTwoProdFourK) = 4 := by
  obtain ⟨_, _, _, hbR⟩ := theorem_one_one_zmodTwoProdFour_eq
  have hprob : Group.relCommProb zmodTwoProdFourH zmodTwoProdFourK = 1 :=
    Group.relCommProb_eq_one _ _
  rw [relTensorDegree_zmodTwoProdFour, hprob, natCard_zmodTwoProdFour_minFac,
    natCard_tensorCentralizer_zmodTwoProdFour, natCard_zmodTwoProdFourK_err] at hbR
  have hq :
      (Nat.card
          ↥((Subgroup.centralizer
              (zmodTwoProdFourH :
                Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)))).subgroupOf
            zmodTwoProdFourK) :
          ℚ) = 4 := by
    linarith
  exact_mod_cast hq

/-- Counterexample to the literal lower bound of Theorem 1.1 mixing $|C_K^\otimes(H)|$
with denominator $|H|$ (`main.tex` line 77): on $G = C_2 \times C_4$ with normal subgroups
$H = C_2 \times \{1\}$ and $K = \{1\} \times C_4$ satisfying $H \sqcup K = \top$,
$\frac{d(H, K)}{|J(G, H, K)|} + \frac{|C_K^\otimes(H)|}{|H|}(1 - \frac{1}{|J(G, H, K)|}) = 1$,
which exceeds $d^\otimes(H, K) = 3/4$. -/
theorem erratum_theorem_one_one_a :
    zmodTwoProdFourH.Normal ∧
      zmodTwoProdFourK.Normal ∧
      zmodTwoProdFourH ⊔ zmodTwoProdFourK = ⊤ ∧
      ¬ (Group.relCommProb zmodTwoProdFourH zmodTwoProdFourK /
            (Nat.card ↥(zmodTwoProdFourH.tensorKernel zmodTwoProdFourK) : ℚ) +
          (Nat.card ↥(zmodTwoProdFourH.tensorCentralizer zmodTwoProdFourK) : ℚ) /
            (Nat.card ↥zmodTwoProdFourH : ℚ) *
            (1 - (Nat.card ↥(zmodTwoProdFourH.tensorKernel zmodTwoProdFourK) : ℚ)⁻¹) ≤
        relTensorDegree zmodTwoProdFourH zmodTwoProdFourK) := by
  refine ⟨inferInstance, inferInstance, zmodTwoProdFour_sup_eq_top, ?_⟩
  rw [Group.relCommProb_eq_one, natCard_tensorKernel_zmodTwoProdFour,
    natCard_tensorCentralizer_zmodTwoProdFour, natCard_zmodTwoProdFourH_err,
    relTensorDegree_zmodTwoProdFour]
  norm_num

/-- Counterexample to the literal upper bound of Theorem 1.1 mixing
$|C_K(H)| - |C_K^\otimes(H)|$ with denominator $|H|$ (`main.tex` line 78): on $G = C_2 \times C_4$
with $p = 2$ and normal subgroups $H = C_2 \times \{1\}$, $K = \{1\} \times C_4$ satisfying
$H \sqcup K = \top$, $d^\otimes(H, K) = 3/4$ exceeds
$d(H, K) - (1 - 1/p)\frac{|C_K(H)| - |C_K^\otimes(H)|}{|H|} = 1/2$. -/
theorem erratum_theorem_one_one_b :
    zmodTwoProdFourH.Normal ∧
      zmodTwoProdFourK.Normal ∧
      zmodTwoProdFourH ⊔ zmodTwoProdFourK = ⊤ ∧
      ¬ (relTensorDegree zmodTwoProdFourH zmodTwoProdFourK ≤
        Group.relCommProb zmodTwoProdFourH zmodTwoProdFourK -
          (1 - ((Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))).minFac : ℚ)⁻¹) *
            (((Nat.card
                  ↥((Subgroup.centralizer
                      (zmodTwoProdFourH :
                        Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)))).subgroupOf
                    zmodTwoProdFourK) : ℚ) -
                (Nat.card ↥(zmodTwoProdFourH.tensorCentralizer zmodTwoProdFourK) : ℚ)) /
              (Nat.card ↥zmodTwoProdFourH : ℚ))) := by
  refine ⟨inferInstance, inferInstance, zmodTwoProdFour_sup_eq_top, ?_⟩
  rw [relTensorDegree_zmodTwoProdFour, Group.relCommProb_eq_one, natCard_zmodTwoProdFour_minFac,
    natCard_centralizer_zmodTwoProdFour, natCard_tensorCentralizer_zmodTwoProdFour,
    natCard_zmodTwoProdFourH_err]
  norm_num

private lemma isNonabelianTensorMap_zmodTwoProdFourTop :
    IsNonabelianTensorMap
      ((⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))).conjActionOn ⊤)
      ((⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))).conjActionOn ⊤)
      (fun x y : ↥(⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))) ↦
        (Multiplicative.ofAdd
          (Multiplicative.toAdd x.1.1 * Multiplicative.toAdd y.1.1,
           Multiplicative.toAdd x.1.1 *
             ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd y.1.2)) :
          Multiplicative (ZMod 2 × ZMod 2))) := by
  refine ⟨fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
  · dsimp only
    simp only [Subgroup.coe_mul, Subgroup.coe_conjActionOn_apply, mul_inv_cancel_comm,
      Prod.fst_mul, toAdd_mul, ← ofAdd_add]
    congr 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  · dsimp only
    simp only [Subgroup.coe_mul, Subgroup.coe_conjActionOn_apply, mul_inv_cancel_comm,
      Prod.fst_mul, Prod.snd_mul, toAdd_mul, map_add, ← ofAdd_add]
    congr 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-- Counterexample to the ambient index claim $|C_G(h_i) : C_G^\otimes(h_i)| \le |J(G, H, K)|$ in
Lemma 2.1 (`main.tex` line 115): on $G = C_2 \times C_4$ with $H = C_2 \times \{1\}$
and $K = \{1\} \times C_4$ ($H \sqcup K = \top$), the orbit of $h = ((1 \bmod 2), 0)$ is a
singleton so every representative `rep C` satisfies
$|C_G(\mathrm{rep}(C)) : C_G^\otimes(\mathrm{rep}(C))| \ge 4 > 2 = |J(G, H, K)|$. -/
theorem erratum_lemma_two_one :
    zmodTwoProdFourH.Normal ∧
      zmodTwoProdFourK.Normal ∧
      zmodTwoProdFourH ⊔ zmodTwoProdFourK = ⊤ ∧
      ∃ C : Quotient (conjActionSetoid zmodTwoProdFourH zmodTwoProdFourK),
        ∀ rep : Quotient (conjActionSetoid zmodTwoProdFourH zmodTwoProdFourK) → zmodTwoProdFourH,
          (∀ q, Quotient.mk (conjActionSetoid zmodTwoProdFourH zmodTwoProdFourK) (rep q) = q) →
          ¬ ((((⊤ : Subgroup
                    (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))).tensorCentralizerElem
                ⊤ ⟨(rep C : Multiplicative (ZMod 2) × Multiplicative (ZMod 4)), trivial⟩).subgroupOf
              ((Subgroup.centralizer
                {(rep C : Multiplicative (ZMod 2) × Multiplicative (ZMod 4))}).subgroupOf
                (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 4))))).index ≤
            Nat.card ↥(zmodTwoProdFourH.tensorKernel zmodTwoProdFourK)) := by
  refine ⟨inferInstance, inferInstance, zmodTwoProdFour_sup_eq_top, ?_⟩
  let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 4)
  let h₀ : zmodTwoProdFourH :=
    ⟨(Multiplicative.ofAdd 1, 1), by rw [zmodTwoProdFourH_def]; exact ⟨trivial, rfl⟩⟩
  let C := Quotient.mk (conjActionSetoid zmodTwoProdFourH zmodTwoProdFourK) h₀
  refine ⟨C, ?_⟩
  intro rep hrep
  have hrel : (conjActionSetoid zmodTwoProdFourH zmodTwoProdFourK).r (rep C) h₀ :=
    Quotient.exact (hrep C)
  obtain ⟨k, hk⟩ := conjActionSetoid_iff.mp hrel
  have hact : zmodTwoProdFourK.conjActionOn zmodTwoProdFourH k (rep C) = rep C := by
    apply Subtype.ext
    rw [Subgroup.coe_conjActionOn_apply]
    exact mul_inv_cancel_comm _ _
  have hrep_eq : rep C = h₀ := hact.symm.trans hk
  rw [hrep_eq]
  let hG : ↥(⊤ : Subgroup G) := ⟨(h₀ : G), trivial⟩
  let cast : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  let Φ := NonabelianTensorProduct.lift _ isNonabelianTensorMap_zmodTwoProdFourTop
  have hmem : ∀ y : ↥((⊤ : Subgroup G).tensorCentralizerElem ⊤ hG),
      y.1.1.1 = 1 ∧ cast (Multiplicative.toAdd y.1.1.2) = 0 := by
    intro y
    have ht : NonabelianTensorProduct.tprod ((⊤ : Subgroup G).conjActionOn ⊤)
        ((⊤ : Subgroup G).conjActionOn ⊤) hG y.1 = 1 :=
      (Subgroup.mem_tensorCentralizerElem_iff (⊤ : Subgroup G) ⊤).mp y.2
    have hφ := congrArg Φ ht
    rw [map_one] at hφ
    change NonabelianTensorProduct.lift _ isNonabelianTensorMap_zmodTwoProdFourTop
      (NonabelianTensorProduct.tprod _ _ hG y.1) = 1 at hφ
    rw [NonabelianTensorProduct.lift_tprod] at hφ
    have hadd := Multiplicative.ofAdd.injective hφ
    have h1 : (1 : ZMod 2) * Multiplicative.toAdd y.1.1.1 = 0 := congrArg Prod.fst hadd
    have h2 : (1 : ZMod 2) * cast (Multiplicative.toAdd y.1.1.2) = 0 := congrArg Prod.snd hadd
    rw [one_mul] at h1 h2
    exact ⟨Multiplicative.toAdd.injective h1, h2⟩
  let inj : ↥((⊤ : Subgroup G).tensorCentralizerElem ⊤ hG) → {b : ZMod 4 // cast b = 0} :=
    fun y ↦ ⟨Multiplicative.toAdd y.1.1.2, (hmem y).2⟩
  have hinj : Function.Injective inj := by
    intro y₁ y₂ heq
    have hy2 : y₁.1.1.2 = y₂.1.1.2 :=
      Multiplicative.toAdd.injective (congrArg Subtype.val heq)
    have hy1 : y₁.1.1.1 = y₂.1.1.1 := (hmem y₁).1.trans (hmem y₂).1.symm
    exact Subtype.ext (Subtype.ext (Prod.ext hy1 hy2))
  have hten_le : Nat.card ↥((⊤ : Subgroup G).tensorCentralizerElem ⊤ hG) ≤ 2 := by
    have hle := Nat.card_le_card_of_injective inj hinj
    have htarget : Nat.card {b : ZMod 4 // cast b = 0} = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    exact hle.trans_eq htarget
  have hcent_top : (Subgroup.centralizer {(hG : G)}).subgroupOf (⊤ : Subgroup G) = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    exact mul_comm x.1 _
  let T := ((⊤ : Subgroup G).tensorCentralizerElem ⊤ hG).subgroupOf
    ((Subgroup.centralizer {(hG : G)}).subgroupOf (⊤ : Subgroup G))
  have hT_card : Nat.card ↥T = Nat.card ↥((⊤ : Subgroup G).tensorCentralizerElem ⊤ hG) :=
    Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe
        ((⊤ : Subgroup G).tensorCentralizerElem_le_centralizer ⊤ hG)).toEquiv
  have hG_card : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 8 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hcent_card :
      Nat.card ↥((Subgroup.centralizer {(hG : G)}).subgroupOf (⊤ : Subgroup G)) = 8 := by
    rw [hcent_top, Subgroup.card_top, Subgroup.card_top]
    exact hG_card
  have hmul : Nat.card ↥T * T.index = 8 := by
    rw [T.card_mul_index, hcent_card]
  have hidx_ge : 4 ≤ T.index := by
    have hcard_le : Nat.card ↥T ≤ 2 := hT_card ▸ hten_le
    nlinarith [Nat.card_pos (α := ↥T)]
  rw [natCard_tensorKernel_zmodTwoProdFour]
  exact not_le_of_gt (lt_of_lt_of_le (by norm_num : 2 < 4) hidx_ge)

end ZModTwoProdFourErrata

/-! ### Exterior-product generator claim (`main.tex` line 84) -/

section ExteriorGeneratorErratum

private lemma isNonabelianTensorMap_zmodTwoProdFactors
    (H K : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
    [H.Normal] [K.Normal] :
    IsNonabelianTensorMap (H.conjActionOn K) (K.conjActionOn H)
      (fun (h : H) (k : K) ↦
        Multiplicative.ofAdd (Multiplicative.toAdd h.1.1 * Multiplicative.toAdd k.1.2)) := by
  refine ⟨fun h₁ h₂ k ↦ ?_, fun h k₁ k₂ ↦ ?_⟩
  · dsimp only
    simp only [Subgroup.coe_mul, Subgroup.coe_conjActionOn_apply, mul_inv_cancel_comm,
      Prod.fst_mul, toAdd_mul, ← ofAdd_add]
    congr 1; ring
  · dsimp only
    simp only [Subgroup.coe_mul, Subgroup.coe_conjActionOn_apply, mul_inv_cancel_comm,
      Prod.snd_mul, toAdd_mul, ← ofAdd_add]
    congr 1; ring

/-- Counterexample to the claim $H \wedge K = \langle x \wedge y \mid x, y \in H \cap K \rangle$
(`main.tex` line 84): on $G = C_2 \times C_2$ with normal subgroups $H = C_2 \times \{1\}$ and
$K = \{1\} \times C_2$ ($H \sqcup K = \top$ and $H \sqcap K = \bot$), the subgroup generated by
$\{x \wedge y \mid x, y \in H \cap K\}$ is trivial whereas $((1 \bmod 2), 0) \wedge (0, (1 \bmod 2))
\neq 1$. -/
theorem erratum_exterior_closure_inter :
    let G := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
    let H : Subgroup G := (⊤ : Subgroup (Multiplicative (ZMod 2))).prod ⊥
    let K : Subgroup G := (⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤
    H.Normal ∧ K.Normal ∧ H ⊔ K = ⊤ ∧
      Subgroup.closure {z : H.NonabelianExterior K |
        ∃ (x : G) (hx : x ∈ H ⊓ K) (y : G) (hy : y ∈ H ⊓ K),
          z = Subgroup.NonabelianExterior.wedge ⟨x, hx.1⟩ ⟨y, hy.2⟩} ≠ ⊤ := by
  intro G H K
  have hsup : H ⊔ K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (x.1, 1) * (1, x.2) := Prod.ext (mul_one x.1).symm (one_mul x.2).symm
    rw [hx]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨trivial, rfl⟩)
      (Subgroup.mem_sup_right ⟨rfl, trivial⟩)
  refine ⟨inferInstance, inferInstance, hsup, ?_⟩
  have hinf : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxH, hxK⟩
    exact Subgroup.mem_bot.mpr (Prod.ext hxK.1 hxH.2)
  have hle : Subgroup.closure {z : H.NonabelianExterior K |
      ∃ (x : G) (hx : x ∈ H ⊓ K) (y : G) (hy : y ∈ H ⊓ K),
        z = Subgroup.NonabelianExterior.wedge ⟨x, hx.1⟩ ⟨y, hy.2⟩} ≤ ⊥ := by
    rw [Subgroup.closure_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    have hx_bot : x = 1 := Subgroup.mem_bot.mp (hinf ▸ hx)
    have hx1 : (⟨x, hx.1⟩ : H) = 1 := Subtype.ext hx_bot
    rw [hx1, Subgroup.NonabelianExterior.wedge_one_left]
    exact Subgroup.mem_bot.mpr rfl
  let Φ := Subgroup.NonabelianExterior.lift _ (isNonabelianTensorMap_zmodTwoProdFactors H K)
    fun x hx ↦ by
      dsimp only
      have hx1 : x = 1 := Subgroup.mem_bot.mp (hinf ▸ hx)
      subst hx1
      simp
  let h₀ : H := ⟨(Multiplicative.ofAdd 1, 1), trivial, rfl⟩
  let k₀ : K := ⟨(1, Multiplicative.ofAdd 1), rfl, trivial⟩
  have hne : Subgroup.NonabelianExterior.wedge h₀ k₀ ≠ 1 := by
    intro h1
    have hφ := congrArg Φ h1
    rw [map_one] at hφ
    change Subgroup.NonabelianExterior.lift _ (isNonabelianTensorMap_zmodTwoProdFactors H K) _
      (Subgroup.NonabelianExterior.wedge h₀ k₀) = 1 at hφ
    rw [Subgroup.NonabelianExterior.lift_wedge] at hφ
    simp [h₀, k₀] at hφ
  intro htop
  have hbot : Subgroup.NonabelianExterior.wedge h₀ k₀ ∈ (⊥ : Subgroup (H.NonabelianExterior K)) :=
    hle (htop ▸ Subgroup.mem_top _)
  exact hne (Subgroup.mem_bot.mp hbot)

end ExteriorGeneratorErratum

/-! ### Conjugation compatibility and tensor relations (`main.tex` lines 57–60) -/

section CompatibilityAndTensorRelationsErrata

/-- Counterexample to the literal compatible-action identity (`main.tex` lines 57–58): under right
conjugation $x^y := y^{-1} x y$, $(h_2^{k_1})^{h_1} = ((h_2^{h_1^{-1}})^{k_1})^{h_1}$ fails on
$S_3$ (even at $k_1 = 1$). -/
theorem erratum_compatible_action_literal :
    let conjR : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) :=
      fun x y ↦ y⁻¹ * x * y
    ∃ h₁ h₂ k₁ : Equiv.Perm (Fin 3),
      conjR (conjR h₂ k₁) h₁ ≠ conjR (conjR (conjR h₂ h₁⁻¹) k₁) h₁ :=
  ⟨Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2, 1, by decide⟩

/-- Counterexample showing that the literal tensor-product relations of `main.tex` lines 57–60
evaluated under $\kappa(x, y) = [x, y]$ fail on $S_4$ under right conjugation $x^y := y^{-1} x y$
for both the left commutator $[x, y] = x y x^{-1} y^{-1}$ and the right commutator
$[x, y] = x^{-1} y^{-1} x y$. -/
theorem erratum_tensor_relations_kappa :
    let conjR : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) :=
      fun x y ↦ y⁻¹ * x * y
    let commL : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) :=
      fun x y ↦ x * y * x⁻¹ * y⁻¹
    let commR : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) :=
      fun x y ↦ x⁻¹ * y⁻¹ * x * y
    (∃ h₁ h₂ k₁ : Equiv.Perm (Fin 4),
        commL (h₁ * h₂) k₁ ≠ commL (conjR h₂ h₁) (conjR k₁ h₁) * commL h₁ k₁) ∧
      (∃ h₁ k₁ k₂ : Equiv.Perm (Fin 4),
        commL (k₁ * k₂) h₁ ≠ commL k₁ h₁ * commL (conjR h₁ k₁) (conjR k₂ k₁)) ∧
      (∃ h₁ h₂ k₁ : Equiv.Perm (Fin 4),
        commR (h₁ * h₂) k₁ ≠ commR (conjR h₂ h₁) (conjR k₁ h₁) * commR h₁ k₁) ∧
      (∃ h₁ k₁ k₂ : Equiv.Perm (Fin 4),
        commR (k₁ * k₂) h₁ ≠ commR k₁ h₁ * commR (conjR h₁ k₁) (conjR k₂ k₁)) :=
  ⟨⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2,
      Equiv.swap (1 : Fin 4) 2, Equiv.swap (2 : Fin 4) 3, by decide⟩,
   ⟨Equiv.swap (0 : Fin 4) 1, 1, Equiv.swap (1 : Fin 4) 2, by decide⟩,
   ⟨Equiv.swap (0 : Fin 4) 1, Equiv.swap (1 : Fin 4) 2, Equiv.swap (0 : Fin 4) 1, by decide⟩,
   ⟨Equiv.swap (0 : Fin 4) 1, 1, Equiv.swap (1 : Fin 4) 2, by decide⟩⟩

end CompatibilityAndTensorRelationsErrata

/-! ### Non-normal $d(H, K) = k_K(H) / |H|$ claim (`main.tex` line 71) -/

section NonnormalClassCountErratum

/-- Conjugacy equivalence restricted to an arbitrary subgroup `H : Subgroup G` under a second
subgroup `K : Subgroup G`, identifying elements of $H$ that are $K$-conjugate in $G$. -/
def nonnormalConjSetoid {G : Type*} [Group G] (H K : Subgroup G) : Setoid H where
  r h₁ h₂ := ∃ k : K, (k : G) * (h₁ : G) * (k : G)⁻¹ = (h₂ : G)
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp⟩
      symm := fun ⟨k, hk⟩ ↦ ⟨k⁻¹, by rw [← hk]; simp only [InvMemClass.coe_inv]; group⟩
      trans := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦
        ⟨k₂ * k₁, by rw [← hk₂, ← hk₁]; simp only [Subgroup.coe_mul]; group⟩ }

/-- Characterization of `nonnormalConjSetoid`. -/
theorem nonnormalConjSetoid_iff {G : Type*} [Group G] {H K : Subgroup G} {h₁ h₂ : H} :
    (nonnormalConjSetoid H K).r h₁ h₂ ↔ ∃ k : K, (k : G) * (h₁ : G) * (k : G)⁻¹ = (h₂ : G) := by
  rfl

private lemma mem_swap01_closure_iff (x : Equiv.Perm (Fin 3)) :
    x ∈ Subgroup.closure {Equiv.swap (0 : Fin 3) 1} ↔
      x = 1 ∨ x = Equiv.swap (0 : Fin 3) 1 := by
  let S : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {y | y = 1 ∨ y = Equiv.swap (0 : Fin 3) 1}
      one_mem' := Or.inl rfl
      mul_mem' := by decide
      inv_mem' := by decide }
  constructor
  · intro hx
    exact (Subgroup.closure_le S).mpr (by intro y hy; rw [hy]; exact Or.inr rfl) hx
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure rfl

/-- Counterexample to $d(H, K) = k_K(H) / |H|$ without assuming $K$ normalizes $H$ (`main.tex`
line 71): on $G = S_3$ with non-normal $H = \langle (0\;1) \rangle$ and normal $K = S_3$,
$d(H, K) = 2/3$ whereas both the $K$-conjugacy equivalence count inside $H$ and the count of
$K$-conjugacy classes meeting $H$ give $k_K(H) / |H| = 2 / 2 = 1$. -/
theorem erratum_commProb_nonnormal_conjOrbitCount :
    let G := Equiv.Perm (Fin 3)
    let H : Subgroup G := Subgroup.closure {Equiv.swap (0 : Fin 3) 1}
    let K : Subgroup G := ⊤
    ¬ H.Normal ∧ K.Normal ∧
      Group.relCommProb H K ≠
        (Nat.card (Quotient (nonnormalConjSetoid H K)) : ℚ) / (Nat.card ↥H : ℚ) ∧
      Group.relCommProb H K ≠
        (Nat.card {C : Quotient (conjActionSetoid (⊤ : Subgroup G) K) //
          ∃ h ∈ H, Quotient.mk (conjActionSetoid (⊤ : Subgroup G) K) ⟨h, trivial⟩ = C} : ℚ) /
          (Nat.card ↥H : ℚ) := by
  intro G H K
  have hnot_norm : ¬ H.Normal := by
    intro hN
    have hc : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        (Equiv.swap (1 : Fin 3) 2)⁻¹ ∈ H :=
      hN.conj_mem _ (Subgroup.subset_closure rfl) _
    rw [mem_swap01_closure_iff] at hc
    revert hc
    decide
  have hH_card : Nat.card ↥H = 2 := by
    let eH : ↥H ≃ {x : G // x = 1 ∨ x = Equiv.swap (0 : Fin 3) 1} :=
      { toFun := fun x ↦ ⟨x.1, (mem_swap01_closure_iff x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (mem_swap01_closure_iff x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eH, Nat.card_eq_fintype_card]
    decide
  have hK_card : Nat.card ↥K = 6 := by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card]
    decide
  have hprob : Group.relCommProb H K = 2 / 3 := by
    let eP : {p : H × K // Commute (p.1 : G) (p.2 : G)} ≃
        {p : G × G // (p.1 = 1 ∨ p.1 = Equiv.swap (0 : Fin 3) 1) ∧ p.1 * p.2 = p.2 * p.1} :=
      { toFun := fun q ↦
          ⟨(q.1.1.1, q.1.2.1), ⟨(mem_swap01_closure_iff q.1.1.1).mp q.1.1.2, q.2.eq⟩⟩
        invFun := fun q ↦
          ⟨(⟨q.1.1, (mem_swap01_closure_iff q.1.1).mpr q.2.1⟩, ⟨q.1.2, trivial⟩), q.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hnum : Nat.card {p : H × K // Commute (p.1 : G) (p.2 : G)} = 8 := by
      rw [Nat.card_congr eP, Nat.card_eq_fintype_card]
      decide
    rw [Group.relCommProb_def, hnum, hH_card, hK_card]
    norm_num
  have hnot_conj : ∀ h₁ h₂ : H, (nonnormalConjSetoid H K).r h₁ h₂ → h₁ = h₂ := by
    rintro h₁ h₂ ⟨k, hk⟩
    have h1 := (mem_swap01_closure_iff h₁.1).mp h₁.2
    have h2 := (mem_swap01_closure_iff h₂.1).mp h₂.2
    have hdec : ∀ a b c : G, (a = 1 ∨ a = Equiv.swap (0 : Fin 3) 1) →
        (b = 1 ∨ b = Equiv.swap (0 : Fin 3) 1) → c * a * c⁻¹ = b → a = b := by decide
    exact Subtype.ext (hdec h₁.1 h₂.1 k.1 h1 h2 hk)
  have hQ1 : Nat.card (Quotient (nonnormalConjSetoid H K)) = 2 := by
    let eQ : Quotient (nonnormalConjSetoid H K) ≃ H :=
      { toFun := Quotient.lift id fun _ _ hrel ↦ hnot_conj _ _ hrel
        invFun := Quotient.mk (nonnormalConjSetoid H K)
        left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eQ, hH_card]
  have hQ2 :
      Nat.card {C : Quotient (conjActionSetoid (⊤ : Subgroup G) K) //
        ∃ h ∈ H, Quotient.mk (conjActionSetoid (⊤ : Subgroup G) K) ⟨h, trivial⟩ = C} = 2 := by
    let T := {C : Quotient (conjActionSetoid (⊤ : Subgroup G) K) //
      ∃ h ∈ H, Quotient.mk (conjActionSetoid (⊤ : Subgroup G) K) ⟨h, trivial⟩ = C}
    let f : H ≃ T :=
      { toFun := fun h ↦
          ⟨Quotient.mk (conjActionSetoid (⊤ : Subgroup G) K) ⟨h.1, trivial⟩,
            ⟨h.1, h.2, rfl⟩⟩
        invFun := fun C ↦ ⟨C.2.choose, C.2.choose_spec.1⟩
        left_inv := fun h ↦ by
          dsimp only
          have hrel : (conjActionSetoid (⊤ : Subgroup G) K).r
              ⟨Exists.choose (⟨h.1, h.2, rfl⟩ : ∃ x ∈ H,
                Quotient.mk (conjActionSetoid (⊤ : Subgroup G) K) ⟨x, trivial⟩ =
                  Quotient.mk _ ⟨h.1, trivial⟩), trivial⟩
              ⟨h.1, trivial⟩ :=
            Quotient.exact
              (Exists.choose_spec (⟨h.1, h.2, rfl⟩ : ∃ x ∈ H,
                Quotient.mk (conjActionSetoid (⊤ : Subgroup G) K) ⟨x, trivial⟩ =
                  Quotient.mk _ ⟨h.1, trivial⟩)).2
          obtain ⟨k, hk⟩ := conjActionSetoid_iff.mp hrel
          have hkG : (k : G) *
              (Exists.choose (⟨h.1, h.2, rfl⟩ : ∃ x ∈ H,
                Quotient.mk (conjActionSetoid (⊤ : Subgroup G) K) ⟨x, trivial⟩ =
                  Quotient.mk _ ⟨h.1, trivial⟩)) * (k : G)⁻¹ = h.1 := by
            have hk' := congrArg Subtype.val hk
            simpa only [Subgroup.coe_conjActionOn_apply] using hk'
          exact hnot_conj ⟨_, (Exists.choose_spec (⟨h.1, h.2, rfl⟩ : ∃ x ∈ H,
            Quotient.mk (conjActionSetoid (⊤ : Subgroup G) K) ⟨x, trivial⟩ =
              Quotient.mk _ ⟨h.1, trivial⟩)).1⟩ h ⟨k, hkG⟩
        right_inv := fun C ↦ Subtype.ext C.2.choose_spec.2 }
    rw [← Nat.card_congr f, hH_card]
  refine ⟨hnot_norm, inferInstance, ?_, ?_⟩
  · rw [hprob, hQ1, hH_card]; norm_num
  · rw [hprob, hQ2, hH_card]; norm_num

end NonnormalClassCountErratum

end Papers.arxiv_1309_5983
