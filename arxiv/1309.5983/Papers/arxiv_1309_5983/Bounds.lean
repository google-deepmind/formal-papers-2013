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

public import Papers.arxiv_1309_5983.OrbitSum

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Relative Tensor-Degree Bounds and Comparison with Exterior and Commutativity Degrees

Formalization of the main inequalities of Sections 1 and 2 (Theorem 1.1, Corollary 2.2, and
Theorem 1.2) from Ahmad M. A. Alghamdi and Francesco G. Russo, *"Remarks on the tensor degree of
finite groups"* (`arXiv:1309.5983v1`, `main.tex`, lines 76–101 and
132–163):

1. **Repaired relative tensor-degree bounds (Theorem 1.1, `main.tex` lines 76–79, 132–141)**:
   - Lower bound (a) in both the $H$-centralizer form (`|C_H^\otimes(K)| / |H|`,
     `theorem_one_one_a_left`) and the symmetric $K$-centralizer form (`|C_K^\otimes(H)| / |K|`,
     `theorem_one_one_a_right`);
   - Upper bound (b) in terms of the smallest prime divisor $p$ of $|G|$ in both the
     $H$-centralizer form (`theorem_one_one_b_left`) and the symmetric $K$-centralizer form
     (`theorem_one_one_b_right`), stated both via `(Nat.card G).minFac` under `[Nontrivial G]`
     (`theorem_one_one_repaired`) and directly for any prime $p \mid |G|$ minimal among prime
     divisors of $|G|$ (`theorem_one_one_of_smallest_prime_divisor`);
   - Specialization $H = K = G$ (`theorem_one_one_self`), expressing the bounds in terms of
     `commProb G`, `tensorDegree G`, `tensorCenter G`, `Subgroup.center G`, and $J(G)$.
2. **Sandwich inequality (Corollary 2.2, `main.tex` lines 146–149)**:
   $d(H, K) / |J(G, H, K)| \le d^\otimes(H, K) \le d(H, K)$ and equality when $J(G, H, K)$ is
   trivial (`corollary_two_two`, proved without requiring $G = H K$).
3. **Comparison with the exterior degree (Theorem 1.2, `main.tex` lines 93, 98–101, 155–163)**:
   $d^\otimes(H, K) \le d^\wedge(H, K) \le d(H, K)$ proved via the $K$-conjugacy orbit-sum formulas
   and the diagonal-subgroup characterization $k \in C_K^\wedge(h) \iff
   h \otimes k \in \nabla(H \cap K)$, equality when $J(G, H, K)$ is trivial (`theorem_one_two`),
   and the absolute specialization $d^\otimes(G) \le d^\wedge(G) \le d(G)$
   (`theorem_one_two_self`).

## Main declarations

* `Papers.«arxiv-1309.5983».theorem_one_one_a_left`,
  `Papers.«arxiv-1309.5983».theorem_one_one_a_right`,
  `Papers.«arxiv-1309.5983».theorem_one_one_b_left`,
  `Papers.«arxiv-1309.5983».theorem_one_one_b_right`,
  `Papers.«arxiv-1309.5983».theorem_one_one_repaired`,
  `Papers.«arxiv-1309.5983».eq_minFac_of_prime_dvd_minimal`,
  `Papers.«arxiv-1309.5983».theorem_one_one_of_smallest_prime_divisor`,
  `Papers.«arxiv-1309.5983».theorem_one_one_self`.
* `Papers.«arxiv-1309.5983».relCommProb_div_natCard_tensorKernel_le_relTensorDegree`,
  `Papers.«arxiv-1309.5983».relTensorDegree_le_relCommProb`,
  `Papers.«arxiv-1309.5983».relTensorDegree_eq_relCommProb_of_subsingleton_tensorKernel`,
  `Papers.«arxiv-1309.5983».relTensorDegree_eq_relCommProb_of_tensorKernel_eq_bot`,
  `Papers.«arxiv-1309.5983».corollary_two_two`.
* `Papers.«arxiv-1309.5983».relTensorDegree_le_relExteriorDegree`,
  `Papers.«arxiv-1309.5983».relExteriorDegree_le_relCommProb`,
  `Papers.«arxiv-1309.5983».relTensorDegree_eq_of_subsingleton_tensorKernel`,
  `Papers.«arxiv-1309.5983».relTensorDegree_eq_of_tensorKernel_eq_bot`,
  `Papers.«arxiv-1309.5983».theorem_one_two`,
  `Papers.«arxiv-1309.5983».theorem_one_two_self`.

## Source correspondence

* `main.tex` (`arXiv:1309.5983v1`):
  - Theorem 1.1 (lines 76–79, proof lines 132–141):
    `Papers.«arxiv-1309.5983».theorem_one_one_a_left`,
    `Papers.«arxiv-1309.5983».theorem_one_one_a_right`,
    `Papers.«arxiv-1309.5983».theorem_one_one_b_left`,
    `Papers.«arxiv-1309.5983».theorem_one_one_b_right`,
    `Papers.«arxiv-1309.5983».theorem_one_one_repaired`,
    `Papers.«arxiv-1309.5983».theorem_one_one_of_smallest_prime_divisor`,
    `Papers.«arxiv-1309.5983».theorem_one_one_self`.
  - Corollary 2.2 (lines 146–149): `Papers.«arxiv-1309.5983».corollary_two_two`.
  - Theorem 1.2 (lines 93, 98–101, proof lines 155–163):
    `Papers.«arxiv-1309.5983».relTensorDegree_le_relExteriorDegree`,
    `Papers.«arxiv-1309.5983».relExteriorDegree_le_relCommProb`,
    `Papers.«arxiv-1309.5983».theorem_one_two`,
    `Papers.«arxiv-1309.5983».theorem_one_two_self`.

## Formalization notes

* Theorem 1.1 (`main.tex` lines 77–78, 133–140) pairs numerators $|C_K^\otimes(H)|$
  and $|C_K(H)| - |C_K^\otimes(H)|$ (subgroups of $K$) with denominator $|H|$; the repaired bounds
  pair $|C_H^\otimes(K)|$ and $|C_H(K)| - |C_H^\otimes(K)|$ with $|H|$ and symmetrically pair
  $|C_K^\otimes(H)|$ and $|C_K(H)| - |C_K^\otimes(H)|$ with $|K|$ (disproved in the unrepaired form
  in `ErrataCounterexamples.lean`, and shown sharp in `Examples.lean`).
-/

public section

open scoped BigOperators commutatorElement

namespace Papers.arxiv_1309_5983

open Group

/-! ### Orbit partitioning and repaired relative tensor-degree bounds (Theorem 1.1) -/

section TheoremOneOne

variable {G : Type*} [Group G]

private lemma conjActionOn_eq_self_of_centralizer {H K : Subgroup G} [H.Normal] {h : H}
    (hc : h ∈ (Subgroup.centralizer (K : Set G)).subgroupOf H) (k : K) :
    K.conjActionOn H k h = h := by
  have htop : (Subgroup.centralizer {(h : G)}).subgroupOf K = ⊤ :=
    (Subgroup.mem_centralizer_comm_iff H K).mp hc
  apply Subtype.ext
  rw [Subgroup.coe_conjActionOn_apply]
  have hk : k ∈ (Subgroup.centralizer {(h : G)}).subgroupOf K := htop ▸ Subgroup.mem_top k
  have hcomm : (k : G) * (h : G) = (h : G) * (k : G) :=
    Subgroup.mem_centralizer_singleton_iff.mp hk
  rw [hcomm, mul_inv_cancel_right]

private lemma quotient_conjAction_out_eq_of_centralizer {H K : Subgroup G} [H.Normal] {h : H}
    (hc : h ∈ (Subgroup.centralizer (K : Set G)).subgroupOf H) :
    (Quotient.mk (conjActionSetoid H K) h).out = h := by
  have hrel : (conjActionSetoid H K).r (Quotient.mk (conjActionSetoid H K) h).out h :=
    Quotient.exact (Quotient.out_eq _)
  obtain ⟨k, hk⟩ := conjActionSetoid_iff.mp hrel
  have hinv := congrArg (fun x ↦ K.conjActionOn H k⁻¹ x) hk
  have hlhs : K.conjActionOn H k⁻¹
      (K.conjActionOn H k (Quotient.mk (conjActionSetoid H K) h).out) =
      (Quotient.mk (conjActionSetoid H K) h).out := by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  have hrhs : K.conjActionOn H k⁻¹ h = h :=
    conjActionOn_eq_self_of_centralizer hc k⁻¹
  exact hlhs.symm.trans (hinv.trans hrhs)

private lemma mk_conjAction_injective_on_centralizer {H K : Subgroup G} [H.Normal] :
    Function.Injective
      (fun h : ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) ↦
        Quotient.mk (conjActionSetoid H K) h.1) := by
  intro h₁ h₂ heq
  have hout := congrArg Quotient.out heq
  rw [quotient_conjAction_out_eq_of_centralizer h₁.2,
    quotient_conjAction_out_eq_of_centralizer h₂.2] at hout
  exact Subtype.ext hout

private lemma mk_conjAction_injective_on_tensorCentralizer {H K : Subgroup G} [H.Normal]
    [K.Normal] :
    Function.Injective
      (fun h : ↥(K.tensorCentralizer H) ↦ Quotient.mk (conjActionSetoid H K) h.1) := by
  intro h₁ h₂ heq
  have h1c : h₁.1 ∈ (Subgroup.centralizer (K : Set G)).subgroupOf H :=
    K.tensorCentralizer_le_centralizer H h₁.2
  have h2c : h₂.1 ∈ (Subgroup.centralizer (K : Set G)).subgroupOf H :=
    K.tensorCentralizer_le_centralizer H h₂.2
  have hinj := @mk_conjAction_injective_on_centralizer G _ H K _
    ⟨h₁.1, h1c⟩ ⟨h₂.1, h2c⟩ heq
  exact Subtype.ext
    (congrArg (Subtype.val : ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) → H) hinj)

/-- Lower bound ($H$-centralizer form) for normal subgroups $H, K \trianglelefteq G$ of a finite
group $G$:
$\frac{d(H, K)}{|J(G, H, K)|} + \frac{|C_H^\otimes(K)|}{|H|}\left(1 - \frac{1}{|J(G, H, K)|}\right)
\le d^\otimes(H, K)$. -/
theorem theorem_one_one_a_left [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) +
        (Nat.card ↥(K.tensorCentralizer H) : ℚ) / (Nat.card H : ℚ) *
          (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) ≤
      relTensorDegree H K := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite ↥(K.tensorCentralizer H)
  let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
  let sTen : Finset (Quotient (conjActionSetoid H K)) :=
    Finset.univ.image fun h : ↥(K.tensorCentralizer H) ↦ Quotient.mk (conjActionSetoid H K) h.1
  let r : Quotient (conjActionSetoid H K) → ℚ := fun C ↦
    (Nat.card ↥(H.tensorCentralizerElem K C.out) : ℚ) /
      (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ)
  have hsTen_card : sTen.card = Nat.card ↥(K.tensorCentralizer H) := by
    rw [Finset.card_image_of_injective _ mk_conjAction_injective_on_tensorCentralizer,
      Finset.card_univ, Nat.card_eq_fintype_card]
  have hr_mem : ∀ C ∈ sTen, r C = 1 := by
    intro C hC
    rw [Finset.mem_image] at hC
    rcases hC with ⟨h, _, rfl⟩
    have hc : h.1 ∈ (Subgroup.centralizer (K : Set G)).subgroupOf H :=
      K.tensorCentralizer_le_centralizer H h.2
    have hout : (Quotient.mk (conjActionSetoid H K) h.1).out = h.1 :=
      quotient_conjAction_out_eq_of_centralizer hc
    have hten : H.tensorCentralizerElem K (Quotient.mk (conjActionSetoid H K) h.1).out = ⊤ := by
      rw [hout]
      exact (Subgroup.mem_tensorCentralizer_comm_iff H K).mp h.2
    have hcent :
        (Subgroup.centralizer {((Quotient.mk (conjActionSetoid H K) h.1).out : G)}).subgroupOf K =
          ⊤ := by
      rw [hout]
      exact (Subgroup.mem_centralizer_comm_iff H K).mp hc
    dsimp only [r]
    rw [hten, hcent, div_self (Nat.cast_pos.mpr Nat.card_pos).ne']
  have hr_nmem : ∀ C ∈ sTenᶜ, (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹ ≤ r C := fun C _ ↦
    natCard_tensorKernel_inv_le_ratio H K C.out
  have hsum_split : (∑ C : Quotient (conjActionSetoid H K), r C) =
      (∑ C ∈ sTen, r C) + ∑ C ∈ sTenᶜ, r C :=
    (Finset.sum_add_sum_compl sTen r).symm
  have hcompl_card : sTen.card + sTenᶜ.card = conjOrbitCount H K := by
    rw [Finset.card_add_card_compl, conjOrbitCount_def, Nat.card_eq_fintype_card]
  have hbound_sum :
      (conjOrbitCount H K : ℚ) / (Nat.card ↥(H.tensorKernel K) : ℚ) +
          (Nat.card ↥(K.tensorCentralizer H) : ℚ) * (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) ≤
        ∑ C : Quotient (conjActionSetoid H K), r C := by
    have hs1 : ∑ C ∈ sTen, r C = (Nat.card ↥(K.tensorCentralizer H) : ℚ) := by
      rw [Finset.sum_congr rfl hr_mem, Finset.sum_const, nsmul_eq_mul, mul_one, hsTen_card]
    have hs2 : (sTenᶜ.card : ℚ) * (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹ ≤ ∑ C ∈ sTenᶜ, r C := by
      calc
        (sTenᶜ.card : ℚ) * (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹
            = ∑ _C ∈ sTenᶜ, (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹ := by
                rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ C ∈ sTenᶜ, r C := Finset.sum_le_sum hr_nmem
    have hcard_q : (sTenᶜ.card : ℚ) =
        (conjOrbitCount H K : ℚ) - (Nat.card ↥(K.tensorCentralizer H) : ℚ) := by
      have hsub : sTenᶜ.card = conjOrbitCount H K - Nat.card ↥(K.tensorCentralizer H) := by omega
      have hle : Nat.card ↥(K.tensorCentralizer H) ≤ conjOrbitCount H K := by omega
      rw [hsub, Nat.cast_sub hle]
    rw [hsum_split, hs1]
    have hlin : (conjOrbitCount H K : ℚ) / (Nat.card ↥(H.tensorKernel K) : ℚ) +
          (Nat.card ↥(K.tensorCentralizer H) : ℚ) * (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) =
        (Nat.card ↥(K.tensorCentralizer H) : ℚ) +
          ((conjOrbitCount H K : ℚ) - (Nat.card ↥(K.tensorCentralizer H) : ℚ)) *
            (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    rw [hcard_q] at hs2
    linarith [hlin, hs2]
  have hH_pos : (0 : ℚ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  rw [relTensorDegree_eq_sum_orbit H K, relCommProb_eq_conjOrbitCount_div H K]
  have hdiv :
      (conjOrbitCount H K : ℚ) / (Nat.card H : ℚ) / (Nat.card ↥(H.tensorKernel K) : ℚ) +
          (Nat.card ↥(K.tensorCentralizer H) : ℚ) / (Nat.card H : ℚ) *
            (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) =
        ((conjOrbitCount H K : ℚ) / (Nat.card ↥(H.tensorKernel K) : ℚ) +
            (Nat.card ↥(K.tensorCentralizer H) : ℚ) *
              (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹)) /
          (Nat.card H : ℚ) := by
    ring
  rw [hdiv]
  exact div_le_div_of_nonneg_right hbound_sum hH_pos.le

/-- Symmetric $K$-centralizer lower bound for normal subgroups $H, K \trianglelefteq G$ of a finite
group $G$:
$\frac{d(H, K)}{|J(G, H, K)|} + \frac{|C_K^\otimes(H)|}{|K|}\left(1 - \frac{1}{|J(G, H, K)|}\right)
\le d^\otimes(H, K)$. -/
theorem theorem_one_one_a_right [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) +
        (Nat.card ↥(H.tensorCentralizer K) : ℚ) / (Nat.card K : ℚ) *
          (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) ≤
      relTensorDegree H K := by
  have h := theorem_one_one_a_left K H
  rwa [Group.relCommProb_comm K H, relTensorDegree_comm K H,
    Subgroup.natCard_tensorKernel_comm K H] at h

/-- Upper bound ($H$-centralizer form) for normal subgroups $H, K \trianglelefteq G$ of a finite
nontrivial group $G$ with smallest prime divisor `p := (Nat.card G).minFac`:
$d^\otimes(H, K) \le d(H, K) - \left(1 - \frac{1}{p}\right)\frac{|C_H(K)| - |C_H^\otimes(K)|}{|H|}$.
-/
theorem theorem_one_one_b_left [Finite G] [Nontrivial G] (H K : Subgroup G)
    [H.Normal] [K.Normal] :
    relTensorDegree H K ≤
      Group.relCommProb H K -
        (1 - ((Nat.card G).minFac : ℚ)⁻¹) *
          (((Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
              (Nat.card ↥(K.tensorCentralizer H) : ℚ)) /
            (Nat.card H : ℚ)) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite ↥(K.tensorCentralizer H)
  let _ := Fintype.ofFinite ↥((Subgroup.centralizer (K : Set G)).subgroupOf H)
  let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
  let sTen : Finset (Quotient (conjActionSetoid H K)) :=
    Finset.univ.image fun h : ↥(K.tensorCentralizer H) ↦ Quotient.mk (conjActionSetoid H K) h.1
  let sCent : Finset (Quotient (conjActionSetoid H K)) :=
    Finset.univ.image fun h : ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) ↦
      Quotient.mk (conjActionSetoid H K) h.1
  let r : Quotient (conjActionSetoid H K) → ℚ := fun C ↦
    (Nat.card ↥(H.tensorCentralizerElem K C.out) : ℚ) /
      (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ)
  have hsTen_sub : sTen ⊆ sCent := by
    intro C hC
    rw [Finset.mem_image] at hC ⊢
    rcases hC with ⟨h, _, rfl⟩
    exact ⟨⟨h.1, K.tensorCentralizer_le_centralizer H h.2⟩, Finset.mem_univ _, rfl⟩
  have hsTen_card : sTen.card = Nat.card ↥(K.tensorCentralizer H) := by
    rw [Finset.card_image_of_injective _ mk_conjAction_injective_on_tensorCentralizer,
      Finset.card_univ, Nat.card_eq_fintype_card]
  have hsCent_card : sCent.card = Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) := by
    rw [Finset.card_image_of_injective _ mk_conjAction_injective_on_centralizer,
      Finset.card_univ, Nat.card_eq_fintype_card]
  have hr_le_one : ∀ C : Quotient (conjActionSetoid H K), r C ≤ 1 := fun C ↦ by
    dsimp only [r]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast Subgroup.card_le_of_le (H.tensorCentralizerElem_le_centralizer K C.out)
  have hr_diff : ∀ C ∈ sCent \ sTen, r C ≤ ((Nat.card G).minFac : ℚ)⁻¹ := by
    intro C hC
    rw [Finset.mem_sdiff, Finset.mem_image] at hC
    rcases hC with ⟨⟨h, _, rfl⟩, hnot⟩
    have hout : (Quotient.mk (conjActionSetoid H K) h.1).out = h.1 :=
      quotient_conjAction_out_eq_of_centralizer h.2
    have hcent :
        (Subgroup.centralizer {((Quotient.mk (conjActionSetoid H K) h.1).out : G)}).subgroupOf K =
          ⊤ := by
      rw [hout]
      exact (Subgroup.mem_centralizer_comm_iff H K).mp h.2
    have hnot_ten : h.1 ∉ K.tensorCentralizer H := fun hmem ↦
      hnot (Finset.mem_image.mpr ⟨⟨h.1, hmem⟩, Finset.mem_univ _, rfl⟩)
    have hten_ne : H.tensorCentralizerElem K (Quotient.mk (conjActionSetoid H K) h.1).out ≠ ⊤ := by
      rw [hout]
      exact mt (Subgroup.mem_tensorCentralizer_comm_iff H K).mpr hnot_ten
    let T := H.tensorCentralizerElem K (Quotient.mk (conjActionSetoid H K) h.1).out
    have hidx_ne1 : T.index ≠ 1 := mt Subgroup.index_eq_one.mp hten_ne
    have hidx_pos : 0 < T.index := Nat.pos_of_ne_zero fun h0 ↦ by
      have hm := T.card_mul_index
      rw [h0, mul_zero] at hm
      exact Nat.card_pos.ne' hm.symm
    have hidx_ge2 : 2 ≤ T.index := by omega
    have hidx_dvd_G : T.index ∣ Nat.card G :=
      (Subgroup.index_dvd_card T).trans (Subgroup.card_subgroup_dvd_card K)
    have hp_le : (Nat.card G).minFac ≤ T.index := Nat.minFac_le_of_dvd hidx_ge2 hidx_dvd_G
    have hG_gt1 : 1 < Nat.card G := Finite.one_lt_card
    have hp_pos : (0 : ℚ) < (Nat.card G).minFac :=
      Nat.cast_pos.mpr (Nat.minFac_prime hG_gt1.ne').pos
    have hcard_mul : (Nat.card ↥T : ℚ) * (T.index : ℚ) = (Nat.card K : ℚ) := by
      exact_mod_cast T.card_mul_index
    have hcent_card :
        (Nat.card
            ↥((Subgroup.centralizer
                {((Quotient.mk (conjActionSetoid H K) h.1).out : G)}).subgroupOf K) : ℚ) =
          (Nat.card K : ℚ) := by
      rw [hcent, Subgroup.card_top]
    have hten_pos : (0 : ℚ) < Nat.card ↥T := Nat.cast_pos.mpr Nat.card_pos
    dsimp only [r]
    rw [hcent_card, ← hcard_mul]
    calc
      (Nat.card ↥T : ℚ) / ((Nat.card ↥T : ℚ) * (T.index : ℚ))
          = (T.index : ℚ)⁻¹ := by field_simp [hten_pos.ne']
      _ ≤ ((Nat.card G).minFac : ℚ)⁻¹ := inv_anti₀ hp_pos (by exact_mod_cast hp_le)
  have hsum_split : (∑ C : Quotient (conjActionSetoid H K), r C) =
      (∑ C ∈ sCent \ sTen, r C) + ∑ C ∈ (sCent \ sTen)ᶜ, r C :=
    (Finset.sum_add_sum_compl (sCent \ sTen) r).symm
  have hcompl_card : (sCent \ sTen).card + (sCent \ sTen)ᶜ.card = conjOrbitCount H K := by
    rw [Finset.card_add_card_compl, conjOrbitCount_def, Nat.card_eq_fintype_card]
  have hsdiff_card : (sCent \ sTen).card =
      Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) -
        Nat.card ↥(K.tensorCentralizer H) := by
    rw [Finset.card_sdiff_of_subset hsTen_sub, hsCent_card, hsTen_card]
  have hsdiff_le : Nat.card ↥(K.tensorCentralizer H) ≤
      Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) := by
    rw [← hsTen_card, ← hsCent_card]
    exact Finset.card_le_card hsTen_sub
  have hbound_sum :
      ∑ C : Quotient (conjActionSetoid H K), r C ≤
        (conjOrbitCount H K : ℚ) -
          (1 - ((Nat.card G).minFac : ℚ)⁻¹) *
            ((Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
              (Nat.card ↥(K.tensorCentralizer H) : ℚ)) := by
    have hs1 : ∑ C ∈ sCent \ sTen, r C ≤
        ((sCent \ sTen).card : ℚ) * ((Nat.card G).minFac : ℚ)⁻¹ := by
      calc
        ∑ C ∈ sCent \ sTen, r C
            ≤ ∑ _C ∈ sCent \ sTen, ((Nat.card G).minFac : ℚ)⁻¹ := Finset.sum_le_sum hr_diff
        _ = ((sCent \ sTen).card : ℚ) * ((Nat.card G).minFac : ℚ)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ C ∈ (sCent \ sTen)ᶜ, r C ≤ ((sCent \ sTen)ᶜ.card : ℚ) := by
      calc
        ∑ C ∈ (sCent \ sTen)ᶜ, r C
            ≤ ∑ _C ∈ (sCent \ sTen)ᶜ, (1 : ℚ) := Finset.sum_le_sum fun C _ ↦ hr_le_one C
        _ = ((sCent \ sTen)ᶜ.card : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hdiff_q : ((sCent \ sTen).card : ℚ) =
        (Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
          (Nat.card ↥(K.tensorCentralizer H) : ℚ) := by
      rw [hsdiff_card, Nat.cast_sub hsdiff_le]
    have hcomp_q : ((sCent \ sTen)ᶜ.card : ℚ) =
        (conjOrbitCount H K : ℚ) - ((sCent \ sTen).card : ℚ) := by
      have hsub : (sCent \ sTen)ᶜ.card = conjOrbitCount H K - (sCent \ sTen).card := by omega
      have hle : (sCent \ sTen).card ≤ conjOrbitCount H K := by omega
      rw [hsub, Nat.cast_sub hle]
    have hlin : (conjOrbitCount H K : ℚ) -
          (1 - ((Nat.card G).minFac : ℚ)⁻¹) *
            ((Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
              (Nat.card ↥(K.tensorCentralizer H) : ℚ)) =
        ((Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
            (Nat.card ↥(K.tensorCentralizer H) : ℚ)) * ((Nat.card G).minFac : ℚ)⁻¹ +
          ((conjOrbitCount H K : ℚ) -
            ((Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
              (Nat.card ↥(K.tensorCentralizer H) : ℚ))) := by
      ring
    rw [hdiff_q] at hs1 hcomp_q
    rw [hcomp_q] at hs2
    linarith [hsum_split, hs1, hs2, hlin]
  have hH_pos : (0 : ℚ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  rw [relTensorDegree_eq_sum_orbit H K, relCommProb_eq_conjOrbitCount_div H K]
  have hdiv :
      (conjOrbitCount H K : ℚ) / (Nat.card H : ℚ) -
          (1 - ((Nat.card G).minFac : ℚ)⁻¹) *
            (((Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
                (Nat.card ↥(K.tensorCentralizer H) : ℚ)) /
              (Nat.card H : ℚ)) =
        ((conjOrbitCount H K : ℚ) -
            (1 - ((Nat.card G).minFac : ℚ)⁻¹) *
              ((Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
                (Nat.card ↥(K.tensorCentralizer H) : ℚ))) /
          (Nat.card H : ℚ) := by
    ring
  rw [hdiv]
  exact div_le_div_of_nonneg_right hbound_sum hH_pos.le

/-- Symmetric $K$-centralizer upper bound for normal subgroups $H, K \trianglelefteq G$ of a finite
nontrivial group $G$ with smallest prime divisor `p := (Nat.card G).minFac`:
$d^\otimes(H, K) \le d(H, K) - \left(1 - \frac{1}{p}\right)\frac{|C_K(H)| - |C_K^\otimes(H)|}{|K|}$.
-/
theorem theorem_one_one_b_right [Finite G] [Nontrivial G] (H K : Subgroup G)
    [H.Normal] [K.Normal] :
    relTensorDegree H K ≤
      Group.relCommProb H K -
        (1 - ((Nat.card G).minFac : ℚ)⁻¹) *
          (((Nat.card ↥((Subgroup.centralizer (H : Set G)).subgroupOf K) : ℚ) -
              (Nat.card ↥(H.tensorCentralizer K) : ℚ)) /
            (Nat.card K : ℚ)) := by
  have h := theorem_one_one_b_left K H
  rwa [Group.relCommProb_comm K H, relTensorDegree_comm K H] at h

/-- Combined lower and upper relative tensor-degree bounds (Theorem 1.1) for normal
subgroups $H, K \trianglelefteq G$ of a finite nontrivial group $G$, bundling both the
$H$-centralizer and symmetric $K$-centralizer forms. -/
theorem theorem_one_one_repaired [Finite G] [Nontrivial G] (H K : Subgroup G)
    [H.Normal] [K.Normal] :
    let p : ℚ := (Nat.card G).minFac
    (Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) +
        (Nat.card ↥(K.tensorCentralizer H) : ℚ) / (Nat.card H : ℚ) *
          (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) ≤
      relTensorDegree H K) ∧
    (Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) +
        (Nat.card ↥(H.tensorCentralizer K) : ℚ) / (Nat.card K : ℚ) *
          (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) ≤
      relTensorDegree H K) ∧
    (relTensorDegree H K ≤
      Group.relCommProb H K -
        (1 - p⁻¹) *
          (((Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
              (Nat.card ↥(K.tensorCentralizer H) : ℚ)) /
            (Nat.card H : ℚ))) ∧
    (relTensorDegree H K ≤
      Group.relCommProb H K -
        (1 - p⁻¹) *
          (((Nat.card ↥((Subgroup.centralizer (H : Set G)).subgroupOf K) : ℚ) -
              (Nat.card ↥(H.tensorCentralizer K) : ℚ)) /
            (Nat.card K : ℚ))) :=
  ⟨theorem_one_one_a_left H K, theorem_one_one_a_right H K,
   theorem_one_one_b_left H K, theorem_one_one_b_right H K⟩

/-- Any prime divisor $p$ of a positive integer $n$ that is minimal among all prime divisors of
$n$ equals `n.minFac`. -/
theorem eq_minFac_of_prime_dvd_minimal {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hdvd : p ∣ n)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ n → p ≤ q) : p = n.minFac := by
  have hn_ge2 : 2 ≤ n := hp.two_le.trans (Nat.le_of_dvd hn hdvd)
  have hn1 : n ≠ 1 := by omega
  exact le_antisymm (hmin n.minFac (Nat.minFac_prime hn1) (Nat.minFac_dvd n))
    (Nat.minFac_le_of_dvd hp.two_le hdvd)

/-- Formulation of Theorem 1.1 directly in terms of any prime $p \mid |G|$ minimal
among all prime divisors of $|G|$ (whose existence automatically ensures $|G| > 1$). -/
theorem theorem_one_one_of_smallest_prime_divisor [Finite G] (H K : Subgroup G)
    [H.Normal] [K.Normal] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card G)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) :
    (Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) +
        (Nat.card ↥(K.tensorCentralizer H) : ℚ) / (Nat.card H : ℚ) *
          (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) ≤
      relTensorDegree H K) ∧
    (Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) +
        (Nat.card ↥(H.tensorCentralizer K) : ℚ) / (Nat.card K : ℚ) *
          (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) ≤
      relTensorDegree H K) ∧
    (relTensorDegree H K ≤
      Group.relCommProb H K -
        (1 - (p : ℚ)⁻¹) *
          (((Nat.card ↥((Subgroup.centralizer (K : Set G)).subgroupOf H) : ℚ) -
              (Nat.card ↥(K.tensorCentralizer H) : ℚ)) /
            (Nat.card H : ℚ))) ∧
    (relTensorDegree H K ≤
      Group.relCommProb H K -
        (1 - (p : ℚ)⁻¹) *
          (((Nat.card ↥((Subgroup.centralizer (H : Set G)).subgroupOf K) : ℚ) -
              (Nat.card ↥(H.tensorCentralizer K) : ℚ)) /
            (Nat.card K : ℚ))) := by
  have _ : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp
      (lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos hdvd))
  rw [eq_minFac_of_prime_dvd_minimal Nat.card_pos hp hdvd hmin]
  exact theorem_one_one_repaired H K

end TheoremOneOne

private lemma natCard_tensorCenter_eq (G : Type*) [Group G] :
    Nat.card ↥(tensorCenter G) = Nat.card ↥((⊤ : Subgroup G).tensorCentralizer ⊤) := by
  rw [tensorCenter_def]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).symm.toEquiv

private lemma natCard_center_eq_centralizer_top (G : Type*) [Group G] :
    Nat.card ↥(Subgroup.center G) =
      Nat.card
        ↥((Subgroup.centralizer ((⊤ : Subgroup G) : Set G)).subgroupOf (⊤ : Subgroup G)) := by
  have heq : Subgroup.center G =
      ((Subgroup.centralizer ((⊤ : Subgroup G) : Set G)).subgroupOf (⊤ : Subgroup G)).map
        (⊤ : Subgroup G).subtype := by
    ext x
    simp [Subgroup.mem_center_iff, Subgroup.mem_centralizer_iff]
  rw [heq]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).symm.toEquiv

/-- Absolute specialization of Theorem 1.1 to $H = K = G$ for a finite nontrivial
group $G$, expressed in terms of `commProb G`, `tensorDegree G`, `tensorCenter G` ($Z^\otimes(G)$),
`Subgroup.center G` ($Z(G)$), and $J(G)$. -/
theorem theorem_one_one_self (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    let J := (⊤ : Subgroup G).tensorKernel ⊤
    let p : ℚ := (Nat.card G).minFac
    commProb G / (Nat.card ↥J : ℚ) +
        (Nat.card ↥(tensorCenter G) : ℚ) / (Nat.card G : ℚ) * (1 - (Nat.card ↥J : ℚ)⁻¹) ≤
      tensorDegree G ∧
    tensorDegree G ≤
      commProb G -
        (1 - p⁻¹) *
          (((Nat.card ↥(Subgroup.center G) : ℚ) - (Nat.card ↥(tensorCenter G) : ℚ)) /
            (Nat.card G : ℚ)) := by
  have ha := theorem_one_one_a_left (⊤ : Subgroup G) ⊤
  have hb := theorem_one_one_b_left (⊤ : Subgroup G) ⊤
  rw [Group.relCommProb_top_top_eq_commProb, ← tensorDegree_def, ← natCard_tensorCenter_eq,
    Subgroup.card_top] at ha hb
  rw [← natCard_center_eq_centralizer_top] at hb
  exact ⟨ha, hb⟩

/-! ### Sandwich inequality (Corollary 2.2) and comparison chain (Theorem 1.2) -/

section CorollaryAndComparison

variable {G : Type*} [Group G]

/-- Lower bound $d(H, K) / |J(G, H, K)| \le d^\otimes(H, K)$ for normal subgroups
$H, K \trianglelefteq G$ of a finite group $G$ (without requiring $G = H K$). -/
theorem relCommProb_div_natCard_tensorKernel_le_relTensorDegree [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] :
    Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) ≤ relTensorDegree H K := by
  have ha := theorem_one_one_a_left H K
  have hker_ge1 : (1 : ℚ) ≤ Nat.card ↥(H.tensorKernel K) :=
    Nat.one_le_cast.mpr Nat.card_pos
  have hinv_le : (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hker_ge1
  have hnonneg : 0 ≤ (Nat.card ↥(K.tensorCentralizer H) : ℚ) / (Nat.card H : ℚ) *
      (1 - (Nat.card ↥(H.tensorKernel K) : ℚ)⁻¹) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sub_nonneg.mpr hinv_le)
  linarith

/-- Comparison inequality $d^\wedge(H, K) \le d(H, K)$ proved via the $K$-conjugacy orbit sum
$d^\wedge(H, K) = \frac{1}{|H|} \sum_{i=1}^{k_K(H)} \frac{|C_K^\wedge(h_i)|}{|C_K(h_i)|} \le
\frac{k_K(H)}{|H|} = d(H, K)$ (`main.tex` line 156). -/
theorem relExteriorDegree_le_relCommProb [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    relExteriorDegree H K ≤ Group.relCommProb H K := by
  classical
  let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
  have hH_pos : (0 : ℚ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hsum :
      ∑ C : Quotient (conjActionSetoid H K),
          (Nat.card ↥(H.exteriorCentralizerElem K C.out) : ℚ) /
            (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ) ≤
        (conjOrbitCount H K : ℚ) := by
    calc
      ∑ C : Quotient (conjActionSetoid H K),
          (Nat.card ↥(H.exteriorCentralizerElem K C.out) : ℚ) /
            (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ)
          ≤ ∑ _C : Quotient (conjActionSetoid H K), (1 : ℚ) := by
            refine Finset.sum_le_sum fun C _ ↦ div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
            exact_mod_cast Subgroup.card_le_of_le (H.exteriorCentralizerElem_le_centralizer K C.out)
      _ = (conjOrbitCount H K : ℚ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, conjOrbitCount_def,
              Nat.card_eq_fintype_card]
  rw [relExteriorDegree_eq_sum_orbit H K, relCommProb_eq_conjOrbitCount_div H K]
  exact div_le_div_of_nonneg_right hsum hH_pos.le

/-- Comparison inequality $d^\otimes(H, K) \le d^\wedge(H, K)$ proved via the diagonal-subgroup
characterization $k \in C_K^\wedge(h) \iff h \otimes k \in \nabla(H \cap K)$ and the $K$-conjugacy
orbit-sum formulas (`main.tex` lines 160–161). -/
theorem relTensorDegree_le_relExteriorDegree [Finite G] (H K : Subgroup G)
    [H.Normal] [K.Normal] :
    relTensorDegree H K ≤ relExteriorDegree H K := by
  classical
  let _ := Fintype.ofFinite (Quotient (conjActionSetoid H K))
  have hH_pos : (0 : ℚ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hle_elem : ∀ h : H, H.tensorCentralizerElem K h ≤ H.exteriorCentralizerElem K h :=
    fun h k hk ↦ (Subgroup.mem_exteriorCentralizerElem_iff_tprod_mem_nablaSubgroup H K).mpr
      (((Subgroup.mem_tensorCentralizerElem_iff H K).mp hk).symm ▸ (H.nablaSubgroup K).one_mem)
  have hsum :
      ∑ C : Quotient (conjActionSetoid H K),
          (Nat.card ↥(H.tensorCentralizerElem K C.out) : ℚ) /
            (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ) ≤
        ∑ C : Quotient (conjActionSetoid H K),
          (Nat.card ↥(H.exteriorCentralizerElem K C.out) : ℚ) /
            (Nat.card ↥((Subgroup.centralizer {(C.out : G)}).subgroupOf K) : ℚ) := by
    refine Finset.sum_le_sum fun C _ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Subgroup.card_le_of_le (hle_elem C.out)
  rw [relTensorDegree_eq_sum_orbit H K, relExteriorDegree_eq_sum_orbit H K]
  exact div_le_div_of_nonneg_right hsum hH_pos.le

/-- Upper bound $d^\otimes(H, K) \le d(H, K)$ for normal subgroups $H, K \trianglelefteq G$ of a
finite group $G$. -/
theorem relTensorDegree_le_relCommProb [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    relTensorDegree H K ≤ Group.relCommProb H K :=
  (relTensorDegree_le_relExteriorDegree H K).trans (relExteriorDegree_le_relCommProb H K)

/-- When $J(G, H, K)$ is trivial (`Subsingleton ↥(H.tensorKernel K)`),
$d^\otimes(H, K) = d(H, K)$. -/
theorem relTensorDegree_eq_relCommProb_of_subsingleton_tensorKernel [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] [Subsingleton ↥(H.tensorKernel K)] :
    relTensorDegree H K = Group.relCommProb H K := by
  have h1 := relCommProb_div_natCard_tensorKernel_le_relTensorDegree H K
  have h2 := relTensorDegree_le_relCommProb H K
  rw [Nat.card_unique, Nat.cast_one, div_one] at h1
  exact le_antisymm h2 h1

/-- When $J(G, H, K) = \bot$, $d^\otimes(H, K) = d(H, K)$. -/
theorem relTensorDegree_eq_relCommProb_of_tensorKernel_eq_bot [Finite G]
    (H K : Subgroup G) [H.Normal] [K.Normal] (hJ : H.tensorKernel K = ⊥) :
    relTensorDegree H K = Group.relCommProb H K := by
  have _ : Subsingleton ↥(H.tensorKernel K) := by
    rw [hJ]
    infer_instance
  exact relTensorDegree_eq_relCommProb_of_subsingleton_tensorKernel H K

/-- Sandwich inequality $d(H, K) / |J(G, H, K)| \le d^\otimes(H, K) \le d(H, K)$ (Corollary 2.2)
for normal subgroups $H, K \trianglelefteq G$ of a finite group $G$, with equality when
$J(G, H, K)$ is trivial (proved without requiring $G = H K$). -/
theorem corollary_two_two [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    Group.relCommProb H K / (Nat.card ↥(H.tensorKernel K) : ℚ) ≤ relTensorDegree H K ∧
      relTensorDegree H K ≤ Group.relCommProb H K ∧
      (Subsingleton ↥(H.tensorKernel K) → relTensorDegree H K = Group.relCommProb H K) ∧
      (H.tensorKernel K = ⊥ → relTensorDegree H K = Group.relCommProb H K) :=
  ⟨relCommProb_div_natCard_tensorKernel_le_relTensorDegree H K,
   relTensorDegree_le_relCommProb H K,
   fun _ ↦ relTensorDegree_eq_relCommProb_of_subsingleton_tensorKernel H K,
   relTensorDegree_eq_relCommProb_of_tensorKernel_eq_bot H K⟩

/-- When $J(G, H, K)$ is trivial (`Subsingleton ↥(H.tensorKernel K)`),
$d^\otimes(H, K) = d^\wedge(H, K) = d(H, K)$. -/
theorem relTensorDegree_eq_of_subsingleton_tensorKernel
    [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] [Subsingleton ↥(H.tensorKernel K)] :
    relTensorDegree H K = relExteriorDegree H K ∧
      relExteriorDegree H K = Group.relCommProb H K := by
  have h1 := relTensorDegree_le_relExteriorDegree H K
  have h2 := relExteriorDegree_le_relCommProb H K
  have heq := relTensorDegree_eq_relCommProb_of_subsingleton_tensorKernel H K
  exact ⟨le_antisymm h1 (by linarith), le_antisymm h2 (by linarith)⟩

/-- When $J(G, H, K) = \bot$, $d^\otimes(H, K) = d^\wedge(H, K) = d(H, K)$. -/
theorem relTensorDegree_eq_of_tensorKernel_eq_bot
    [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] (hJ : H.tensorKernel K = ⊥) :
    relTensorDegree H K = relExteriorDegree H K ∧
      relExteriorDegree H K = Group.relCommProb H K := by
  have _ : Subsingleton ↥(H.tensorKernel K) := by
    rw [hJ]
    infer_instance
  exact relTensorDegree_eq_of_subsingleton_tensorKernel H K

/-- Comparison chain $d^\otimes(H, K) \le d^\wedge(H, K) \le d(H, K)$ (Theorem 1.2) for
normal subgroups $H, K \trianglelefteq G$ of a finite group $G$, with equality throughout when
$J(G, H, K)$ is trivial. -/
theorem theorem_one_two [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal] :
    (relTensorDegree H K ≤ relExteriorDegree H K ∧
      relExteriorDegree H K ≤ Group.relCommProb H K) ∧
    (Subsingleton ↥(H.tensorKernel K) →
      relTensorDegree H K = relExteriorDegree H K ∧
        relExteriorDegree H K = Group.relCommProb H K) ∧
    (H.tensorKernel K = ⊥ →
      relTensorDegree H K = relExteriorDegree H K ∧
        relExteriorDegree H K = Group.relCommProb H K) :=
  ⟨⟨relTensorDegree_le_relExteriorDegree H K, relExteriorDegree_le_relCommProb H K⟩,
   fun _ ↦ relTensorDegree_eq_of_subsingleton_tensorKernel H K,
   relTensorDegree_eq_of_tensorKernel_eq_bot H K⟩

end CorollaryAndComparison

/-- Absolute comparison chain $d^\otimes(G) \le d^\wedge(G) \le d(G)$ (`main.tex` line 93) for any
finite group $G$. -/
theorem theorem_one_two_self (G : Type*) [Group G] [Finite G] :
    tensorDegree G ≤ exteriorDegree G ∧ exteriorDegree G ≤ commProb G := by
  have h := theorem_one_two (⊤ : Subgroup G) ⊤
  rw [← tensorDegree_def, ← exteriorDegree_def, Group.relCommProb_top_top_eq_commProb] at h
  exact h.1

end Papers.arxiv_1309_5983
