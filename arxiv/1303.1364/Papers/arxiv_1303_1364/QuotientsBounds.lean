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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_1303_1364.Inequalities

import PaperLib.GroupTheory.Commutator.CommutingProbability
import Mathlib.GroupTheory.ClassEquation

/-!
# Quotient Bounds, Sharpened Upper Bounds, and Extremal Trivial Tensor Center

Formalization of Section 3 of Niroomand and Russo's paper *On the tensor degree of finite groups*
(`arXiv:1303.1364`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Monotonicity $d^\otimes(G) \le d^\otimes(G/N)$ under quotients by normal subgroups $N$, and
   equality when $N \le Z^\otimes(G)$ (Proposition 3.1).
2. TFAE characterization of $N \le Z^\otimes(G)$, $d^\otimes(G) = d^\otimes(G/N)$, and
   $G \otimes G \cong (G/N) \otimes (G/N)$ for finite groups (Corollary 3.2).
3. Sharpened upper bound comparing $d^\otimes(G)$ and $d(G)$ when some non-central element
   satisfies $C_G^\otimes(x) \ne C_G(x)$, together with the $Z^\otimes(G) = 1$ specialization
   (Proposition 3.3).
4. Extremal bound $d^\otimes(G) \le 1/p$ for finite nonabelian groups with $Z^\otimes(G) = 1$ and
   smallest prime divisor $p$ of $|G|$ (Theorem 3.4), together with a non-vacuity witness on
   $S_3$.

## Main declarations

- `natCard_tensorCentralizer_le_quotient`, `tensorDegree_le_quotient`,
  `tensorDegree_eq_quotient_of_le_tensorCenter`
- `tfae_le_tensorCenter`, `le_tensorCenter_iff_tensorDegree_eq_quotient`,
  `le_tensorCenter_iff_nonempty_nonabelianTensorSquare_quotient_mulEquiv`,
  `tensorDegree_eq_quotient_iff_nonempty_nonabelianTensorSquare_quotient_mulEquiv`
- `tensorDegree_le_sub_of_tensorCentralizer_ne_sharp`,
  `tensorDegree_le_sub_of_tensorCentralizer_ne`,
  `tensorDegree_le_sub_of_tensorCenter_eq_bot`
- `commutator_le_tensorCentralizer_of_mem_center`,
  `exists_not_mem_center_tensorCentralizer_ne`,
  `commProb_le_inv_minFac_add`,
  `commProb_le_inv_minFac_of_center_inf_commutator_eq_bot`,
  `tensorDegree_le_inv_minFac_of_tensorCenter_eq_bot`
- `tensorCenter_perm_fin_three`, `exists_not_isMulCommutative_tensorCenter_eq_bot`

## Source correspondence (`main.tex`)

- Proposition 3.1 (`main.tex:223-225`, `\label{quotient}`):
  `natCard_tensorCentralizer_le_quotient`, `tensorDegree_le_quotient`,
  `tensorDegree_eq_quotient_of_le_tensorCenter`.
- Corollary 3.2 (`main.tex:237-244`): `tfae_le_tensorCenter`,
  `le_tensorCenter_iff_tensorDegree_eq_quotient`,
  `le_tensorCenter_iff_nonempty_nonabelianTensorSquare_quotient_mulEquiv`,
  `tensorDegree_eq_quotient_iff_nonempty_nonabelianTensorSquare_quotient_mulEquiv`.
- Proposition 3.3 (`main.tex:250-254`, `\label{bestupperbound}`):
  `tensorDegree_le_sub_of_tensorCentralizer_ne_sharp`,
  `tensorDegree_le_sub_of_tensorCentralizer_ne`,
  `tensorDegree_le_sub_of_tensorCenter_eq_bot`.
- Theorem 3.4 (`main.tex:266-267`, `\label{extreme}`):
  `commutator_le_tensorCentralizer_of_mem_center`,
  `exists_not_mem_center_tensorCentralizer_ne`,
  `commProb_le_inv_minFac_add`,
  `commProb_le_inv_minFac_of_center_inf_commutator_eq_bot`,
  `tensorDegree_le_inv_minFac_of_tensorCenter_eq_bot`.
-/

public section

namespace Papers.arxiv_1303_1364

open NonabelianTensorSquare
open scoped commutatorElement

/-! ### 1. Quotient Bounds and Tensor-Center Equivalences (Proposition 3.1 & Corollary 3.2) -/

section QuotientBounds

private noncomputable def tensorPairToQuotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    { p : G × G // tprod p.1 p.2 = 1 } →
      { q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } × (N × N) :=
  let mk := QuotientGroup.mk' N
  let s : G ⧸ N → G := Function.surjInv (QuotientGroup.mk'_surjective N)
  have hs : ∀ q : G ⧸ N, mk (s q) = q := Function.surjInv_eq (QuotientGroup.mk'_surjective N)
  fun p ↦
    (⟨(mk p.1.1, mk p.1.2), by
      have h := congrArg (NonabelianTensorSquare.map mk) p.2
      rwa [NonabelianTensorSquare.map_tprod, map_one] at h⟩,
     (⟨(s (mk p.1.1))⁻¹ * p.1.1, by
        have hker : (s (mk p.1.1))⁻¹ * p.1.1 ∈ mk.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
        exact (QuotientGroup.ker_mk' N).le hker⟩,
      ⟨(s (mk p.1.2))⁻¹ * p.1.2, by
        have hker : (s (mk p.1.2))⁻¹ * p.1.2 ∈ mk.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
        exact (QuotientGroup.ker_mk' N).le hker⟩))

private lemma tensorPairToQuotient_injective {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    Function.Injective (tensorPairToQuotient N) := by
  intro p₁ p₂ h
  have hq : QuotientGroup.mk' N p₁.1.1 = QuotientGroup.mk' N p₂.1.1 ∧
      QuotientGroup.mk' N p₁.1.2 = QuotientGroup.mk' N p₂.1.2 := by
    have h1 := congrArg (fun r ↦ r.1.1) h
    exact Prod.mk.inj h1
  have hn1 : (Function.surjInv (QuotientGroup.mk'_surjective N)
        (QuotientGroup.mk' N p₁.1.1))⁻¹ * p₁.1.1 =
      (Function.surjInv (QuotientGroup.mk'_surjective N)
        (QuotientGroup.mk' N p₂.1.1))⁻¹ * p₂.1.1 :=
    congrArg (fun r ↦ r.2.1.1) h
  have hn2 : (Function.surjInv (QuotientGroup.mk'_surjective N)
        (QuotientGroup.mk' N p₁.1.2))⁻¹ * p₁.1.2 =
      (Function.surjInv (QuotientGroup.mk'_surjective N)
        (QuotientGroup.mk' N p₂.1.2))⁻¹ * p₂.1.2 :=
    congrArg (fun r ↦ r.2.2.1) h
  rw [hq.1] at hn1
  rw [hq.2] at hn2
  exact Subtype.ext (Prod.ext (mul_left_cancel hn1) (mul_left_cancel hn2))

private lemma tensorPairToQuotient_surjective_of_injective_map {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal]
    (hinj : Function.Injective (NonabelianTensorSquare.map (QuotientGroup.mk' N))) :
    Function.Surjective (tensorPairToQuotient N) := by
  let mk := QuotientGroup.mk' N
  let s : G ⧸ N → G := Function.surjInv (QuotientGroup.mk'_surjective N)
  have hs : ∀ q : G ⧸ N, mk (s q) = q := Function.surjInv_eq (QuotientGroup.mk'_surjective N)
  rintro ⟨⟨⟨q₁, q₂⟩, hq⟩, ⟨n₁, n₂⟩⟩
  let a : G := s q₁ * n₁.1
  let b : G := s q₂ * n₂.1
  have hma : mk a = q₁ := by
    have hn₁ : mk n₁.1 = 1 := (MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' N).symm ▸ n₁.2))
    dsimp only [a]
    rw [map_mul, hs, hn₁, mul_one]
  have hmb : mk b = q₂ := by
    have hn₂ : mk n₂.1 = 1 := (MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' N).symm ▸ n₂.2))
    dsimp only [b]
    rw [map_mul, hs, hn₂, mul_one]
  have hab : tprod a b = 1 := by
    apply hinj
    rw [NonabelianTensorSquare.map_tprod, hma, hmb, map_one]
    exact hq
  refine ⟨⟨(a, b), hab⟩, ?_⟩
  ext
  · exact hma
  · exact hmb
  · dsimp only [tensorPairToQuotient, a]
    rw [hma]
    exact inv_mul_cancel_left (s q₁) n₁.1
  · dsimp only [tensorPairToQuotient, b]
    rw [hmb]
    exact inv_mul_cancel_left (s q₂) n₂.1

private lemma natCard_group_eq_quotient_mul_subgroup {G : Type*} [Group G] (N : Subgroup G) :
    Nat.card G = Nat.card (G ⧸ N) * Nat.card N := by
  rw [← Subgroup.index_eq_card N, mul_comm]
  exact N.card_mul_index.symm

private lemma natCard_le_of_injective {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hf : Function.Injective f) : Nat.card α ≤ Nat.card β := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

/-- For every normal subgroup $N \trianglelefteq G$ of a finite group $G$ and every $x \in G$,
$|C_G^\otimes(x)| \le |C_{G/N}^\otimes(xN)| \cdot |N|$. -/
theorem natCard_tensorCentralizer_le_quotient (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (x : G) :
    Nat.card (tensorCentralizer G x) ≤
      Nat.card (tensorCentralizer (G ⧸ N) (QuotientGroup.mk x)) * Nat.card N := by
  let mk := QuotientGroup.mk' N
  let s : G ⧸ N → G := Function.surjInv (QuotientGroup.mk'_surjective N)
  have hs : ∀ q : G ⧸ N, mk (s q) = q := Function.surjInv_eq (QuotientGroup.mk'_surjective N)
  let φ : tensorCentralizer G x →
      tensorCentralizer (G ⧸ N) (QuotientGroup.mk x) × N :=
    fun a ↦
      (⟨mk a.1, by
        rw [mem_tensorCentralizer_iff]
        have h := congrArg (NonabelianTensorSquare.map mk) (mem_tensorCentralizer_iff.mp a.2)
        rwa [NonabelianTensorSquare.map_tprod, map_one] at h⟩,
       ⟨(s (mk a.1))⁻¹ * a.1, by
        have hker : (s (mk a.1))⁻¹ * a.1 ∈ mk.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
        exact (QuotientGroup.ker_mk' N).le hker⟩)
  have hφ_inj : Function.Injective φ := by
    intro a₁ a₂ ha
    have hmk : mk a₁.1 = mk a₂.1 := congrArg (fun p ↦ p.1.1) ha
    have hn : (s (mk a₁.1))⁻¹ * a₁.1 = (s (mk a₂.1))⁻¹ * a₂.1 := congrArg (fun p ↦ p.2.1) ha
    rw [hmk] at hn
    exact Subtype.ext (mul_left_cancel hn)
  rw [← Nat.card_prod]
  exact natCard_le_of_injective φ hφ_inj

/-- For any normal subgroup $N \trianglelefteq G$ of a finite group $G$,
$d^\otimes(G) \le d^\otimes(G/N)$. -/
theorem tensorDegree_le_quotient (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    tensorDegree G ≤ tensorDegree (G ⧸ N) := by
  have hcard :
      Nat.card { p : G × G // tprod p.1 p.2 = 1 } ≤
        Nat.card { q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } * (Nat.card N) ^ 2 := by
    have hle := natCard_le_of_injective (tensorPairToQuotient N)
      (tensorPairToQuotient_injective N)
    rwa [Nat.card_prod, Nat.card_prod, ← sq] at hle
  have hG_eq : (Nat.card G : ℚ) = (Nat.card (G ⧸ N) : ℚ) * (Nat.card N : ℚ) := by
    exact_mod_cast natCard_group_eq_quotient_mul_subgroup N
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Finite.card_pos
  have hQ_pos : (0 : ℚ) < Nat.card (G ⧸ N) := Nat.cast_pos.mpr Finite.card_pos
  have hcard_q :
      (Nat.card { p : G × G // tprod p.1 p.2 = 1 } : ℚ) ≤
        (Nat.card { q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } : ℚ) *
          (Nat.card N : ℚ) ^ 2 := by
    exact_mod_cast hcard
  rw [tensorDegree_def, tensorDegree_def, div_le_div_iff₀ (sq_pos_of_pos hG_pos)
    (sq_pos_of_pos hQ_pos), hG_eq]
  have hmul := mul_le_mul_of_nonneg_right hcard_q (sq_nonneg (Nat.card (G ⧸ N) : ℚ))
  linarith [show
    (Nat.card { q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } : ℚ) *
        (Nat.card N : ℚ) ^ 2 * (Nat.card (G ⧸ N) : ℚ) ^ 2 =
      (Nat.card { q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } : ℚ) *
        ((Nat.card (G ⧸ N) : ℚ) * (Nat.card N : ℚ)) ^ 2 by ring]

private lemma map_quotientMk_bijective_of_le_tensorCenter {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hN : N ≤ tensorCenter G) :
    Function.Bijective (NonabelianTensorSquare.map (QuotientGroup.mk' N)) := by
  have hker : (NonabelianTensorSquare.map (QuotientGroup.mk' N)).ker = ⊥ :=
    NonabelianTensorSquare.ker_map_quotientMk_of_forall_tprod_eq_one N fun n hn g ↦
      (mem_tensorCenter_iff.mp (hN hn)) g
  exact ⟨(MonoidHom.ker_eq_bot_iff _).mp hker,
    NonabelianTensorSquare.map_surjective (QuotientGroup.mk'_surjective N)⟩

/-- If $N \trianglelefteq G$ is contained in $Z^\otimes(G)$, then $d^\otimes(G) = d^\otimes(G/N)$.
-/
theorem tensorDegree_eq_quotient_of_le_tensorCenter (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hN : N ≤ tensorCenter G) :
    tensorDegree G = tensorDegree (G ⧸ N) := by
  have hbij := map_quotientMk_bijective_of_le_tensorCenter N hN
  have hsurj := tensorPairToQuotient_surjective_of_injective_map N hbij.1
  have hpair :
      Nat.card { p : G × G // tprod p.1 p.2 = 1 } =
        Nat.card { q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } * (Nat.card N) ^ 2 := by
    rw [sq, ← Nat.card_prod, ← Nat.card_prod]
    exact Nat.card_congr (Equiv.ofBijective (tensorPairToQuotient N)
      ⟨tensorPairToQuotient_injective N, hsurj⟩)
  have hG_eq : (Nat.card G : ℚ) = (Nat.card (G ⧸ N) : ℚ) * (Nat.card N : ℚ) := by
    exact_mod_cast natCard_group_eq_quotient_mul_subgroup N
  have hQ_ne : (Nat.card (G ⧸ N) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hN_ne : (Nat.card N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  rw [tensorDegree_def, tensorDegree_def, hpair, hG_eq]
  push_cast
  field_simp

/-- For a normal subgroup $N \trianglelefteq G$ of a finite group $G$, the following are
equivalent:
1. $N \le Z^\otimes(G)$;
2. $d^\otimes(G) = d^\otimes(G/N)$;
3. $G \otimes G \cong (G/N) \otimes (G/N)$. -/
theorem tfae_le_tensorCenter (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    List.TFAE
      [N ≤ tensorCenter G,
       tensorDegree G = tensorDegree (G ⧸ N),
       Nonempty (NonabelianTensorSquare G ≃* NonabelianTensorSquare (G ⧸ N))] := by
  tfae_have 1 → 2 := tensorDegree_eq_quotient_of_le_tensorCenter G N
  tfae_have 2 → 1 := by
    intro heq
    have hG_eq : (Nat.card G : ℚ) = (Nat.card (G ⧸ N) : ℚ) * (Nat.card N : ℚ) := by
      exact_mod_cast natCard_group_eq_quotient_mul_subgroup N
    have hQ_ne : (Nat.card (G ⧸ N) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
    have hN_ne : (Nat.card N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
    rw [tensorDegree_def, tensorDegree_def, hG_eq] at heq
    have hcard_q :
        (Nat.card { p : G × G // tprod p.1 p.2 = 1 } : ℚ) =
          (Nat.card { q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } : ℚ) *
            (Nat.card N : ℚ) ^ 2 := by
      have heq' :
          (Nat.card { p : G × G // tprod p.1 p.2 = 1 } : ℚ) * (Nat.card (G ⧸ N) : ℚ) ^ 2 =
            (Nat.card { q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } : ℚ) *
              ((Nat.card (G ⧸ N) : ℚ) * (Nat.card N : ℚ)) ^ 2 := by
        exact (div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hQ_ne hN_ne))
          (pow_ne_zero 2 hQ_ne)).mp heq
      have hQ2_ne : (Nat.card (G ⧸ N) : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hQ_ne
      apply mul_right_cancel₀ hQ2_ne
      linarith
    have hcard_nat :
        Nat.card { p : G × G // tprod p.1 p.2 = 1 } =
          Nat.card ({ q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } × (N × N)) := by
      rw [Nat.card_prod, Nat.card_prod, ← sq]
      exact_mod_cast hcard_q
    classical
    let _ := Fintype.ofFinite { p : G × G // tprod p.1 p.2 = 1 }
    let _ := Fintype.ofFinite ({ q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } × (N × N))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_nat
    have hbij : Function.Bijective (tensorPairToQuotient N) :=
      (Fintype.bijective_iff_injective_and_card (tensorPairToQuotient N)).mpr
        ⟨tensorPairToQuotient_injective N, hcard_nat⟩
    intro n hn
    rw [mem_tensorCenter_iff]
    intro y
    let mk := QuotientGroup.mk' N
    let s : G ⧸ N → G := Function.surjInv (QuotientGroup.mk'_surjective N)
    have hs : ∀ q : G ⧸ N, mk (s q) = q := Function.surjInv_eq (QuotientGroup.mk'_surjective N)
    let target :
        { q : (G ⧸ N) × (G ⧸ N) // tprod q.1 q.2 = 1 } × (N × N) :=
      (⟨(1, mk y), tprod_one_left (mk y)⟩,
       (⟨(s 1)⁻¹ * n, by
          have hker : (s 1)⁻¹ * n ∈ mk.ker := by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_one, one_mul]
            exact MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' N).symm ▸ hn)
          exact (QuotientGroup.ker_mk' N).le hker⟩,
        ⟨(s (mk y))⁻¹ * y, by
          have hker : (s (mk y))⁻¹ * y ∈ mk.ker := by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
          exact (QuotientGroup.ker_mk' N).le hker⟩))
    obtain ⟨⟨⟨a, b⟩, hab⟩, hEq⟩ := hbij.2 target
    have hmk_a : mk a = 1 := congrArg (fun r ↦ r.1.1.1) hEq
    have hmk_b : mk b = mk y := congrArg (fun r ↦ r.1.1.2) hEq
    have ha_n : (s (mk a))⁻¹ * a = (s 1)⁻¹ * n := congrArg (fun r ↦ r.2.1.1) hEq
    have hb_y : (s (mk b))⁻¹ * b = (s (mk y))⁻¹ * y := congrArg (fun r ↦ r.2.2.1) hEq
    rw [hmk_a] at ha_n
    rw [hmk_b] at hb_y
    have ha : a = n := mul_left_cancel ha_n
    have hb : b = y := mul_left_cancel hb_y
    rwa [ha, hb] at hab
  tfae_have 1 → 3 := fun hN ↦
    ⟨MulEquiv.ofBijective (NonabelianTensorSquare.map (QuotientGroup.mk' N))
      (map_quotientMk_bijective_of_le_tensorCenter N hN)⟩
  tfae_have 3 → 1 := by
    rintro ⟨e⟩
    have hcard_eq :
        Nat.card (NonabelianTensorSquare G) = Nat.card (NonabelianTensorSquare (G ⧸ N)) :=
      Nat.card_congr e.toEquiv
    classical
    let _ := Fintype.ofFinite (NonabelianTensorSquare G)
    let _ := Fintype.ofFinite (NonabelianTensorSquare (G ⧸ N))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard_eq
    let φ := NonabelianTensorSquare.map (QuotientGroup.mk' N)
    have hφ_bij : Function.Bijective φ :=
      (Fintype.bijective_iff_surjective_and_card φ).mpr
        ⟨NonabelianTensorSquare.map_surjective (QuotientGroup.mk'_surjective N), hcard_eq⟩
    intro n hn
    rw [mem_tensorCenter_iff]
    intro y
    apply hφ_bij.1
    have hn1 : QuotientGroup.mk' N n = 1 :=
      MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' N).symm ▸ hn)
    dsimp only [φ]
    rw [NonabelianTensorSquare.map_tprod, hn1, tprod_one_left, map_one]
  tfae_finish

/-- For a normal subgroup $N \trianglelefteq G$ of a finite group $G$, $N \le Z^\otimes(G)$ if
and only if $d^\otimes(G) = d^\otimes(G/N)$. -/
theorem le_tensorCenter_iff_tensorDegree_eq_quotient (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    N ≤ tensorCenter G ↔ tensorDegree G = tensorDegree (G ⧸ N) :=
  (tfae_le_tensorCenter G N).out 1 2

/-- For a normal subgroup $N \trianglelefteq G$ of a finite group $G$, $N \le Z^\otimes(G)$ if
and only if $G \otimes G \cong (G/N) \otimes (G/N)$. -/
theorem le_tensorCenter_iff_nonempty_nonabelianTensorSquare_quotient_mulEquiv
    (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    N ≤ tensorCenter G ↔
      Nonempty (NonabelianTensorSquare G ≃* NonabelianTensorSquare (G ⧸ N)) :=
  (tfae_le_tensorCenter G N).out 1 3

/-- For a normal subgroup $N \trianglelefteq G$ of a finite group $G$,
$d^\otimes(G) = d^\otimes(G/N)$ if and only if $G \otimes G \cong (G/N) \otimes (G/N)$. -/
theorem tensorDegree_eq_quotient_iff_nonempty_nonabelianTensorSquare_quotient_mulEquiv
    (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    tensorDegree G = tensorDegree (G ⧸ N) ↔
      Nonempty (NonabelianTensorSquare G ≃* NonabelianTensorSquare (G ⧸ N)) :=
  (tfae_le_tensorCenter G N).out 2 3

end QuotientBounds

/-! ### 2. Sharpened Upper Bound (Proposition 3.3) -/

section SharpenedUpperBound

private lemma mk_out_conjClasses {G : Type*} [Group G] (c : ConjClasses G) :
    ConjClasses.mk (Quotient.out (s := IsConj.setoid G) c) = c :=
  Quotient.out_eq (s := IsConj.setoid G) c

private lemma conjClasses_out_mem_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) :
    Quotient.out (s := IsConj.setoid G) (ConjClasses.mk z) = z := by
  have hconj : IsConj z (Quotient.out (s := IsConj.setoid G) (ConjClasses.mk z)) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_out_conjClasses]
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  rw [← hg, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]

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

private lemma centralizer_eq_top_of_mem_center {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) : Subgroup.centralizer {z} = ⊤ := by
  ext y
  simp [Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff.mp hz y]

private lemma tensorCentralizer_eq_top_iff {G : Type*} [Group G] {x : G} :
    tensorCentralizer G x = ⊤ ↔ x ∈ tensorCenter G := by
  rw [Subgroup.eq_top_iff', mem_tensorCenter_iff]
  refine ⟨fun h y ↦ (tprod_eq_one_iff_swap x y).mpr (mem_tensorCentralizer_iff.mp (h y)),
    fun h a ↦ mem_tensorCentralizer_iff.mpr ((tprod_eq_one_iff_swap a x).mpr (h a))⟩

private lemma filter_conjClasses_center_and_tensorCenter (G : Type*) [Group G]
    [Fintype (ConjClasses G)] [DecidablePred fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G]
    [DecidablePred fun c : ConjClasses G ↦ c.out ∈ tensorCenter G] :
    (Finset.univ.filter fun c : ConjClasses G ↦
        c.out ∈ Subgroup.center G ∧ c.out ∈ tensorCenter G) =
      Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hc ↦ tensorCenter_le_center G hc

private lemma card_tensorCentralizer_div_card_centralizer_le_inv_minFac {G : Type*}
    [Group G] [Finite G] {y : G}
    (hy : tensorCentralizer G y ≠ Subgroup.centralizer {y}) :
    (Nat.card (tensorCentralizer G y) : ℚ) / (Nat.card (Subgroup.centralizer {y}) : ℚ) ≤
      1 / ((Nat.card G).minFac : ℚ) := by
  let H := (tensorCentralizer G y).subgroupOf (Subgroup.centralizer {y})
  have hle := tensorCentralizer_le_centralizer G y
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    apply hy
    exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp htop)
  have hidx_gt : 1 < H.index :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨Subgroup.index_ne_zero_of_finite, mt Subgroup.index_eq_one.mp hH_ne_top⟩
  have hidx_dvd : H.index ∣ Nat.card G :=
    dvd_trans H.index_dvd_card (Subgroup.card_subgroup_dvd_card (Subgroup.centralizer {y}))
  have hp_le_idx : (Nat.card G).minFac ≤ H.index :=
    Nat.minFac_le_of_dvd hidx_gt hidx_dvd
  have hG_gt_one : 1 < Nat.card G :=
    lt_of_lt_of_le hidx_gt (Nat.le_of_dvd Finite.card_pos hidx_dvd)
  have hp_pos : (0 : ℚ) < (Nat.card G).minFac :=
    Nat.cast_pos.mpr (Nat.minFac_prime hG_gt_one.ne').pos
  have hcardH : Nat.card H = Nat.card (tensorCentralizer G y) :=
    Nat.card_congr
      { toFun a := ⟨a.1.1, Subgroup.mem_subgroupOf.mp a.2⟩
        invFun a := ⟨⟨a.1, hle a.2⟩, Subgroup.mem_subgroupOf.mpr a.2⟩
        left_inv a := by ext; rfl
        right_inv a := by ext; rfl }
  have hmul : Nat.card (tensorCentralizer G y) * H.index =
      Nat.card (Subgroup.centralizer {y}) := by
    rw [← hcardH]
    exact H.card_mul_index
  have hmulq : (Nat.card (tensorCentralizer G y) : ℚ) * (H.index : ℚ) =
      (Nat.card (Subgroup.centralizer {y}) : ℚ) := by
    exact_mod_cast hmul
  have htc_ne : (Nat.card (tensorCentralizer G y) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hidx_pos : (0 : ℚ) < H.index := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hidx_gt)
  rw [← hmulq, div_mul_eq_div_div, div_self htc_ne, one_div, one_div]
  exact (inv_le_inv₀ hidx_pos hp_pos).mpr (by exact_mod_cast hp_le_idx)

/-- Sharp form of Proposition 3.3 (`+ 1` inside the parentheses, matching the proof sum at
`main.tex:258`): if $x \notin Z(G)$ satisfies $C_G^\otimes(x) \ne C_G(x)$, then
$$d^\otimes(G) \le d(G) - \left(1 - \frac{1}{p}\right)
\left(\frac{|Z(G)| - |Z^\otimes(G)| + 1}{|G|}\right),$$
where $p$ is the smallest prime divisor of $|G|$. -/
theorem tensorDegree_le_sub_of_tensorCentralizer_ne_sharp {G : Type*} [Group G] [Finite G]
    {x : G} (hxZ : x ∉ Subgroup.center G)
    (hxC : tensorCentralizer G x ≠ Subgroup.centralizer {x}) :
    tensorDegree G ≤
      commProb G -
        (1 - 1 / ((Nat.card G).minFac : ℚ)) *
          (((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ) + 1) /
            (Nat.card G : ℚ)) := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  have : Nontrivial G := nontrivial_of_ne x 1 fun h ↦ hxZ (h ▸ (Subgroup.center G).one_mem)
  let p : ℕ := (Nat.card G).minFac
  have hp_prime : p.Prime := Nat.minFac_prime Finite.one_lt_card.ne'
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Finite.card_pos
  have hZ_le_center : Nat.card (tensorCenter G) ≤ Nat.card (Subgroup.center G) :=
    Subgroup.card_le_of_le (tensorCenter_le_center G)
  let c₀ : ConjClasses G := ConjClasses.mk x
  have hc₀_out_not_Z : c₀.out ∉ Subgroup.center G := by
    intro hmem
    have hconj : IsConj c₀.out x := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_out_conjClasses]
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    rw [Subgroup.mem_center_iff.mp hmem g, mul_inv_cancel_right] at hg
    exact hxZ (hg ▸ hmem)
  have hc₀_ne : tensorCentralizer G c₀.out ≠ Subgroup.centralizer {c₀.out} := by
    have hconj : IsConj x c₀.out := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj, mk_out_conjClasses]
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    intro heq
    apply hxC
    exact Subgroup.eq_of_le_of_card_ge (tensorCentralizer_le_centralizer G x)
      (le_of_eq (by rw [← card_tensorCentralizer_conj G g x, ← card_centralizer_conj G g x,
        hg, heq]))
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
    refine card_tensorCentralizer_div_card_centralizer_le_inv_minFac ?_
    rw [centralizer_eq_top_of_mem_center hc_Z]
    exact mt tensorCentralizer_eq_top_iff.mp hc_nTZ
  have hf_c₀ : f c₀ ≤ 1 / (p : ℚ) :=
    card_tensorCentralizer_div_card_centralizer_le_inv_minFac hc₀_ne
  have hsplit_Z :
      (∑ c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G), f c) =
      (∑ c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G), f c) +
      (∑ c ∈ Finset.univ.filter
        (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G ∧ c.out ∉ tensorCenter G), f c) := by
    have hs := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G))
      (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G) f).symm
    rwa [Finset.filter_filter, Finset.filter_filter,
      filter_conjClasses_center_and_tensorCenter G] at hs
  have hfilter_c₀ :
      (Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G)).filter
        (fun c : ConjClasses G ↦ c = c₀) = {c₀} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hc₀_out_not_Z, rfl⟩⟩
  have hsplit_out :
      (∑ c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G), f c) =
      f c₀ +
      (∑ c ∈ Finset.univ.filter
        (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G ∧ c ≠ c₀), f c) := by
    have hs := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G))
      (fun c : ConjClasses G ↦ c = c₀) f).symm
    rwa [hfilter_c₀, Finset.sum_singleton, Finset.filter_filter] at hs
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
  have hcard_nZ : (Finset.univ.filter
      (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G)).card =
      Nat.card (ConjClasses G) - Nat.card (Subgroup.center G) := by
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_Z] at hs
    omega
  have hc₀_in_nZ : c₀ ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀_out_not_Z⟩
  have hZ_add_one_le_k : Nat.card (Subgroup.center G) + 1 ≤ Nat.card (ConjClasses G) := by
    have hpos_nZ : 0 < (Finset.univ.filter
        (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G)).card :=
      Finset.card_pos.mpr ⟨c₀, hc₀_in_nZ⟩
    have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_Z] at hs
    omega
  have hcard_rest : (Finset.univ.filter
      (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G ∧ c ≠ c₀)).card =
      Nat.card (ConjClasses G) - Nat.card (Subgroup.center G) - 1 := by
    have hs := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G))
      (p := fun c : ConjClasses G ↦ c = c₀)
    have hnot :
        (Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G)).filter
          (fun c : ConjClasses G ↦ ¬ c = c₀) =
        Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G ∧ c ≠ c₀) := by
      ext c
      simp [Finset.mem_filter, ne_eq]
    rw [hfilter_c₀, Finset.card_singleton, hnot, hcard_nZ] at hs
    omega
  have hsum_le : ∑ c : ConjClasses G, f c ≤
      (Nat.card (tensorCenter G) : ℚ) * 1 +
      ((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) * (1 / (p : ℚ)) +
      1 / (p : ℚ) +
      ((Nat.card (ConjClasses G) : ℚ) - (Nat.card (Subgroup.center G) : ℚ) - 1) * 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G) f, hsplit_Z, hsplit_out]
    have h1 : ∑ c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G), f c ≤
        (Nat.card (tensorCenter G) : ℚ) * 1 := by
      calc _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : ConjClasses G ↦ c.out ∈ tensorCenter G),
            (1 : ℚ) := Finset.sum_le_sum fun c _ ↦ hf_le_one c
        _ = (Nat.card (tensorCenter G) : ℚ) * 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_tz]
    have h2 : ∑ c ∈ Finset.univ.filter
          (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G ∧ c.out ∉ tensorCenter G), f c ≤
        ((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) *
          (1 / (p : ℚ)) := by
      calc _ ≤ ∑ _c ∈ Finset.univ.filter
            (fun c : ConjClasses G ↦ c.out ∈ Subgroup.center G ∧ c.out ∉ tensorCenter G),
            (1 / (p : ℚ)) := Finset.sum_le_sum hf_mid
        _ = ((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ)) *
              (1 / (p : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_mid, Nat.cast_sub hZ_le_center]
    have h4 : ∑ c ∈ Finset.univ.filter
          (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G ∧ c ≠ c₀), f c ≤
        ((Nat.card (ConjClasses G) : ℚ) - (Nat.card (Subgroup.center G) : ℚ) - 1) * 1 := by
      calc _ ≤ ∑ _c ∈ Finset.univ.filter
            (fun c : ConjClasses G ↦ c.out ∉ Subgroup.center G ∧ c ≠ c₀), (1 : ℚ) :=
            Finset.sum_le_sum fun c _ ↦ hf_le_one c
        _ = ((Nat.card (ConjClasses G) : ℚ) - (Nat.card (Subgroup.center G) : ℚ) - 1) * 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_rest,
              Nat.cast_sub
                (by omega : 1 ≤ Nat.card (ConjClasses G) - Nat.card (Subgroup.center G)),
              Nat.cast_sub (by omega : Nat.card (Subgroup.center G) ≤ Nat.card (ConjClasses G)),
              Nat.cast_one]
    linarith
  rw [tensorDegree_eq_inv_card_mul_sum_conjClasses G]
  refine le_trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hG_pos.le)) ?_
  rw [commProb_def']
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := hG_pos.ne'
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  change (Nat.card G : ℚ)⁻¹ * _ ≤ _ - (1 - 1 / (p : ℚ)) * _
  field_simp
  linarith

/-- Printed form of Proposition 3.3 (`main.tex:251`): if $x \notin Z(G)$ satisfies
$C_G^\otimes(x) \ne C_G(x)$, then
$$d^\otimes(G) \le d(G) - \left(1 - \frac{1}{p}\right)
\left(\frac{|Z(G)| - |Z^\otimes(G)| - 1}{|G|}\right).$$ -/
theorem tensorDegree_le_sub_of_tensorCentralizer_ne {G : Type*} [Group G] [Finite G]
    {x : G} (hxZ : x ∉ Subgroup.center G)
    (hxC : tensorCentralizer G x ≠ Subgroup.centralizer {x}) :
    tensorDegree G ≤
      commProb G -
        (1 - 1 / ((Nat.card G).minFac : ℚ)) *
          (((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ) - 1) /
            (Nat.card G : ℚ)) := by
  have : Nontrivial G := nontrivial_of_ne x 1 fun h ↦ hxZ (h ▸ (Subgroup.center G).one_mem)
  have hp_gt : (1 : ℚ) < (Nat.card G).minFac := by
    exact_mod_cast (Nat.minFac_prime Finite.one_lt_card.ne').one_lt
  have hcoeff_nonneg : (0 : ℚ) ≤ 1 - 1 / ((Nat.card G).minFac : ℚ) := by
    rw [sub_nonneg, div_le_one (lt_trans zero_lt_one hp_gt)]
    exact hp_gt.le
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Finite.card_pos
  have hfrac_le :
      ((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ) - 1) /
          (Nat.card G : ℚ) ≤
        ((Nat.card (Subgroup.center G) : ℚ) - (Nat.card (tensorCenter G) : ℚ) + 1) /
          (Nat.card G : ℚ) := by
    refine div_le_div_of_nonneg_right ?_ hG_pos.le
    linarith
  have hprod := mul_le_mul_of_nonneg_left hfrac_le hcoeff_nonneg
  exact le_trans (tensorDegree_le_sub_of_tensorCentralizer_ne_sharp hxZ hxC) (by linarith)

/-- Specialization of Proposition 3.3 (`main.tex:252-253`): if $Z^\otimes(G) = 1$ and some
$x \notin Z(G)$ satisfies $C_G^\otimes(x) \ne C_G(x)$, then
$$d^\otimes(G) \le d(G) - \left(1 - \frac{1}{p}\right)\frac{|Z(G)|}{|G|}.$$ -/
theorem tensorDegree_le_sub_of_tensorCenter_eq_bot {G : Type*} [Group G] [Finite G]
    (hTZ : tensorCenter G = ⊥) {x : G} (hxZ : x ∉ Subgroup.center G)
    (hxC : tensorCentralizer G x ≠ Subgroup.centralizer {x}) :
    tensorDegree G ≤
      commProb G -
        (1 - 1 / ((Nat.card G).minFac : ℚ)) *
          ((Nat.card (Subgroup.center G) : ℚ) / (Nat.card G : ℚ)) := by
  have hsharp := tensorDegree_le_sub_of_tensorCentralizer_ne_sharp hxZ hxC
  have hcard_tz : Nat.card (tensorCenter G) = 1 := by rw [hTZ, Subgroup.card_bot]
  rw [hcard_tz, Nat.cast_one] at hsharp
  have hsimp :
      (Nat.card (Subgroup.center G) : ℚ) - 1 + 1 = (Nat.card (Subgroup.center G) : ℚ) := by ring
  rwa [hsimp] at hsharp

end SharpenedUpperBound

/-! ### 3. Extremal Bound for Trivial Tensor Center (Theorem 3.4) -/

section ExtremalTrivialTensorCenter

/-- For every central element $z \in Z(G)$, the derived subgroup $[G, G]$ is contained in
$C_G^\otimes(z)$. -/
theorem commutator_le_tensorCentralizer_of_mem_center (G : Type*) [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) :
    commutator G ≤ tensorCentralizer G z := by
  rw [commutator_def, Subgroup.commutator_le]
  intro x _ y _
  rw [mem_tensorCentralizer_iff, NonabelianTensorSquare.tprod_commutatorElement_left, smul_inv',
    NonabelianTensorSquare.smul_tprod, (Subgroup.mem_center_iff.mp hz x).symm,
    (Subgroup.mem_center_iff.mp hz y).symm, mul_inv_cancel_right, mul_inv_cancel_right,
    mul_inv_cancel]

/-- First claim of Theorem 3.4: if $Z^\otimes(G) = 1$ and $Z(G) \cap [G, G] \ne 1$, then there
exists $x \notin Z(G)$ such that $C_G^\otimes(x) \ne C_G(x)$. -/
theorem exists_not_mem_center_tensorCentralizer_ne (G : Type*) [Group G]
    (hTZ : tensorCenter G = ⊥) (hinter : Subgroup.center G ⊓ commutator G ≠ ⊥) :
    ∃ x : G, x ∉ Subgroup.center G ∧ tensorCentralizer G x ≠ Subgroup.centralizer {x} := by
  by_contra h
  push Not at h
  have hle : Subgroup.center G ⊓ commutator G ≤ tensorCenter G := by
    rintro g ⟨hgZ, hgC⟩
    rw [mem_tensorCenter_iff]
    intro y
    by_cases hyZ : y ∈ Subgroup.center G
    · exact mem_tensorCentralizer_iff.mp
        (commutator_le_tensorCentralizer_of_mem_center G hyZ hgC)
    · have hEq : tensorCentralizer G y = Subgroup.centralizer {y} := h y hyZ
      rw [← mem_tensorCentralizer_iff, hEq, Subgroup.mem_centralizer_iff]
      intro m hm
      rw [Set.mem_singleton_iff.mp hm]
      exact Subgroup.mem_center_iff.mp hgZ y
  rw [hTZ] at hle
  exact hinter (le_bot_iff.mp hle)

private lemma minFac_le_index_centralizer_of_not_mem_center (G : Type*) [Group G] [Finite G]
    (x : G) (hxZ : x ∉ Subgroup.center G) :
    (Nat.card G).minFac ≤ (Subgroup.centralizer ({x} : Set G)).index := by
  have hne1 : (Subgroup.centralizer ({x} : Set G)).index ≠ 1 := by
    intro h1
    rw [Subgroup.index_eq_one] at h1
    apply hxZ
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subgroup.mem_centralizer_singleton_iff.mp (h1 ▸ Subgroup.mem_top g)
  have hgt1 : 1 < (Subgroup.centralizer ({x} : Set G)).index :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Subgroup.index_ne_zero_of_finite, hne1⟩
  exact Nat.minFac_le_of_dvd hgt1 (Subgroup.index_dvd_card _)

/-- Second claim of Theorem 3.4: for every finite nonabelian group $G$ with smallest prime
divisor $p$ of $|G|$,
$$d(G) \le \frac{1}{p} + \left(1 - \frac{1}{p}\right)\frac{|Z(G)|}{|G|}.$$ -/
theorem commProb_le_inv_minFac_add (G : Type*) [Group G] [Finite G]
    (hnonab : ¬ IsMulCommutative G) :
    commProb G ≤
      1 / ((Nat.card G).minFac : ℚ) +
        (1 - 1 / ((Nat.card G).minFac : ℚ)) *
          ((Nat.card (Subgroup.center G) : ℚ) / (Nat.card G : ℚ)) := by
  have : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hnonab ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  let p : ℕ := (Nat.card G).minFac
  have hp_prime : p.Prime := Nat.minFac_prime Finite.one_lt_card.ne'
  have hnat := Group.mul_card_conjClasses_le_card_add_sub_one_mul_card_center
    (G := G) hp_prime.one_le (minFac_le_index_centralizer_of_not_mem_center G)
  have hq :
      (p : ℚ) * (Nat.card (ConjClasses G) : ℚ) ≤
        (Nat.card G : ℚ) + ((p : ℚ) - 1) * (Nat.card (Subgroup.center G) : ℚ) := by
    have hq' :
        ((p * Nat.card (ConjClasses G) : ℕ) : ℚ) ≤
          ((Nat.card G + (p - 1) * Nat.card (Subgroup.center G) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hp_prime.one_le] at hq'
    exact hq'
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hG_pos : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Finite.card_pos
  have hp_ne : (p : ℚ) ≠ 0 := hp_pos.ne'
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := hG_pos.ne'
  rw [commProb_def']
  change (Nat.card (ConjClasses G) : ℚ) / (Nat.card G : ℚ) ≤
    1 / (p : ℚ) + (1 - 1 / (p : ℚ)) * ((Nat.card (Subgroup.center G) : ℚ) / (Nat.card G : ℚ))
  rw [← sub_nonneg]
  have hid :
      1 / (p : ℚ) + (1 - 1 / (p : ℚ)) * ((Nat.card (Subgroup.center G) : ℚ) / (Nat.card G : ℚ)) -
        (Nat.card (ConjClasses G) : ℚ) / (Nat.card G : ℚ) =
      ((Nat.card G : ℚ) + ((p : ℚ) - 1) * (Nat.card (Subgroup.center G) : ℚ) -
        (p : ℚ) * (Nat.card (ConjClasses G) : ℚ)) / ((p : ℚ) * (Nat.card G : ℚ)) := by
    field_simp
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr hq) (mul_pos hp_pos hG_pos).le

/-- Third claim of Theorem 3.4: if $G$ is a finite nonabelian group with $Z(G) \cap [G, G] = 1$
and $p$ is the smallest prime divisor of $|G|$, then $d(G) \le 1/p$. -/
theorem commProb_le_inv_minFac_of_center_inf_commutator_eq_bot (G : Type*) [Group G] [Finite G]
    (hnonab : ¬ IsMulCommutative G) (hdisj : Subgroup.center G ⊓ commutator G = ⊥) :
    commProb G ≤ 1 / ((Nat.card G).minFac : ℚ) := by
  let Z := Subgroup.center G
  let Q := G ⧸ Z
  let mk := QuotientGroup.mk' Z
  have hcenter_Q : Subgroup.center Q = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro zbar hz
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective Z zbar
    have hz_comm : z ∈ Z := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hmk_comm : mk z * mk g = mk g * mk z := (Subgroup.mem_center_iff.mp hz (mk g)).symm
      have hcomm_mk : mk ⁅z, g⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact hmk_comm
      have hmemZ : ⁅z, g⁆ ∈ Z := (QuotientGroup.ker_mk' Z).symm ▸ MonoidHom.mem_ker.mpr hcomm_mk
      have hmemC : ⁅z, g⁆ ∈ commutator G := by
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top z) (Subgroup.mem_top g)
      have h1 : ⁅z, g⁆ = 1 := Subgroup.mem_bot.mp (hdisj ▸ Subgroup.mem_inf.mpr ⟨hmemZ, hmemC⟩)
      exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
    change mk z = 1
    exact MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' Z).symm ▸ hz_comm)
  have hnonab_Q : ¬ IsMulCommutative Q := by
    intro hcomm
    apply hnonab
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    have hmk_comm : mk ⁅a, b⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hcomm.is_comm.comm (mk a) (mk b)
    have hmemZ : ⁅a, b⁆ ∈ Z := (QuotientGroup.ker_mk' Z).symm ▸ MonoidHom.mem_ker.mpr hmk_comm
    have hmemC : ⁅a, b⁆ ∈ commutator G := by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    have h1 : ⁅a, b⁆ = 1 := Subgroup.mem_bot.mp (hdisj ▸ Subgroup.mem_inf.mpr ⟨hmemZ, hmemC⟩)
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have hcomm_iff : ∀ a b : G, Commute (mk a) (mk b) ↔ Commute a b := by
    intro a b
    constructor
    · intro h
      have hmk_comm : mk ⁅a, b⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact h.eq
      have hmemZ : ⁅a, b⁆ ∈ Z := (QuotientGroup.ker_mk' Z).symm ▸ MonoidHom.mem_ker.mpr hmk_comm
      have hmemC : ⁅a, b⁆ ∈ commutator G := by
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      have h1 : ⁅a, b⁆ = 1 := Subgroup.mem_bot.mp (hdisj ▸ Subgroup.mem_inf.mpr ⟨hmemZ, hmemC⟩)
      exact commutatorElement_eq_one_iff_mul_comm.mp h1
    · intro h
      exact h.map mk
  let s : Q → G := Function.surjInv (QuotientGroup.mk'_surjective Z)
  have hs : ∀ q : Q, mk (s q) = q := Function.surjInv_eq (QuotientGroup.mk'_surjective Z)
  let eqv : { p : G × G // Commute p.1 p.2 } ≃
      { q : Q × Q // Commute q.1 q.2 } × (Z × Z) :=
    { toFun p :=
        (⟨(mk p.1.1, mk p.1.2), (hcomm_iff p.1.1 p.1.2).mpr p.2⟩,
         (⟨(s (mk p.1.1))⁻¹ * p.1.1, by
            have hker : (s (mk p.1.1))⁻¹ * p.1.1 ∈ mk.ker := by
              rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
            exact (QuotientGroup.ker_mk' Z).le hker⟩,
          ⟨(s (mk p.1.2))⁻¹ * p.1.2, by
            have hker : (s (mk p.1.2))⁻¹ * p.1.2 ∈ mk.ker := by
              rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]
            exact (QuotientGroup.ker_mk' Z).le hker⟩))
      invFun r :=
        ⟨(s r.1.1.1 * r.2.1.1, s r.1.1.2 * r.2.2.1),
         (hcomm_iff _ _).mp (by
           have hz1 : mk r.2.1.1 = 1 :=
             MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' Z).symm ▸ r.2.1.2)
           have hz2 : mk r.2.2.1 = 1 :=
             MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' Z).symm ▸ r.2.2.2)
           simpa [map_mul, hs, hz1, hz2] using r.1.2)⟩
      left_inv p := by ext <;> exact mul_inv_cancel_left _ _
      right_inv r := by
        have hz1 : mk r.2.1.1 = 1 :=
          MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' Z).symm ▸ r.2.1.2)
        have hz2 : mk r.2.2.1 = 1 :=
          MonoidHom.mem_ker.mp ((QuotientGroup.ker_mk' Z).symm ▸ r.2.2.2)
        ext <;> simp [map_mul, hs, hz1, hz2] }
  have hcard_comm :
      Nat.card { p : G × G // Commute p.1 p.2 } =
        Nat.card { q : Q × Q // Commute q.1 q.2 } * (Nat.card Z) ^ 2 := by
    rw [Nat.card_congr eqv, Nat.card_prod, Nat.card_prod, sq]
  have hG_eq : Nat.card G = Nat.card Q * Nat.card Z :=
    natCard_group_eq_quotient_mul_subgroup Z
  have hQ_ne : (Nat.card Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hZ_ne : (Nat.card Z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
  have hcommProb_eq : commProb G = commProb Q := by
    rw [commProb_def, commProb_def, hcard_comm, hG_eq]
    push_cast
    field_simp
  have : Nontrivial Q := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hnonab_Q ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  let q : ℕ := (Nat.card Q).minFac
  have hq_prime : q.Prime := Nat.minFac_prime Finite.one_lt_card.ne'
  have hnat_Q := Group.mul_card_conjClasses_le_card_add_sub_one_mul_card_center
    (G := Q) hq_prime.one_le (minFac_le_index_centralizer_of_not_mem_center Q)
  rw [hcenter_Q, Subgroup.card_bot, mul_one] at hnat_Q
  have hq_dvd_Q : q ∣ Nat.card Q := Nat.minFac_dvd (Nat.card Q)
  obtain ⟨m, hm⟩ := hq_dvd_Q
  have hk_le_m : Nat.card (ConjClasses Q) ≤ m := by
    have hq_pos : 0 < q := hq_prime.pos
    have hq_sub : q - 1 < q := Nat.sub_lt hq_pos Nat.zero_lt_one
    nlinarith
  have hq_mul_le : q * Nat.card (ConjClasses Q) ≤ Nat.card Q := by
    rw [hm]
    exact Nat.mul_le_mul_left q hk_le_m
  have hq_pos_q : (0 : ℚ) < q := Nat.cast_pos.mpr hq_prime.pos
  have hQ_pos_q : (0 : ℚ) < Nat.card Q := Nat.cast_pos.mpr Finite.card_pos
  have hcommProb_Q_le : commProb Q ≤ 1 / (q : ℚ) := by
    rw [commProb_def', div_le_div_iff₀ hQ_pos_q hq_pos_q, one_mul, mul_comm]
    exact_mod_cast hq_mul_le
  have hq_dvd_G : q ∣ Nat.card G := by
    rw [hG_eq]
    exact dvd_mul_of_dvd_left (Nat.minFac_dvd (Nat.card Q)) (Nat.card Z)
  have hp_le_q : (Nat.card G).minFac ≤ q := Nat.minFac_le_of_dvd hq_prime.one_lt hq_dvd_G
  have hp_pos_q : (0 : ℚ) < (Nat.card G).minFac := by
    have : Nontrivial G := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hnonab ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
    exact Nat.cast_pos.mpr (Nat.minFac_prime Finite.one_lt_card.ne').pos
  have hinv_le : 1 / (q : ℚ) ≤ 1 / ((Nat.card G).minFac : ℚ) := by
    rw [one_div, one_div]
    exact (inv_le_inv₀ hq_pos_q hp_pos_q).mpr (by exact_mod_cast hp_le_q)
  exact le_trans (hcommProb_eq ▸ hcommProb_Q_le) hinv_le

/-- Theorem 3.4 (`\label{extreme}`, `main.tex:266-267`): if $G$ is a finite nonabelian group with
$Z^\otimes(G) = 1$ and $p$ is the smallest prime divisor of $|G|$, then $d^\otimes(G) \le 1/p$. -/
theorem tensorDegree_le_inv_minFac_of_tensorCenter_eq_bot (G : Type*) [Group G] [Finite G]
    (hnonab : ¬ IsMulCommutative G) (hTZ : tensorCenter G = ⊥) :
    tensorDegree G ≤ 1 / ((Nat.card G).minFac : ℚ) := by
  by_cases hdisj : Subgroup.center G ⊓ commutator G = ⊥
  · exact le_trans (le_trans (tensorDegree_le_exteriorDegree G) (exteriorDegree_le_commProb G))
      (commProb_le_inv_minFac_of_center_inf_commutator_eq_bot G hnonab hdisj)
  · obtain ⟨x, hxZ, hxC⟩ := exists_not_mem_center_tensorCentralizer_ne G hTZ hdisj
    have hprop := tensorDegree_le_sub_of_tensorCenter_eq_bot hTZ hxZ hxC
    have hcomm := commProb_le_inv_minFac_add G hnonab
    linarith

/-! ### 4. Non-Vacuity Witness on `S₃` -/

/-- The symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ has trivial tensor center. -/
theorem tensorCenter_perm_fin_three : tensorCenter (Equiv.Perm (Fin 3)) = ⊥ := by
  have hZ_bot : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
    have hmul := (Subgroup.center (Equiv.Perm (Fin 3))).card_mul_index
    have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      rfl
    rw [Equiv.Perm.index_center_fin_three, hcard] at hmul
    have hcardZ : Nat.card (Subgroup.center (Equiv.Perm (Fin 3))) = 1 := by omega
    exact Subgroup.eq_bot_of_card_eq _ hcardZ
  exact le_bot_iff.mp (hZ_bot ▸ tensorCenter_le_center (Equiv.Perm (Fin 3)))

/-- Non-vacuity witness for Theorem 3.4: $S_3 = \mathrm{Perm}(\mathrm{Fin}\ 3)$ is a finite
nonabelian group with $Z^\otimes(S_3) = 1$, smallest prime divisor $2$ of $|S_3| = 6$, and
$d^\otimes(S_3) \le 1/2$. -/
theorem exists_not_isMulCommutative_tensorCenter_eq_bot :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      ¬ IsMulCommutative G ∧ tensorCenter G = ⊥ ∧
        (Nat.card G).minFac = 2 ∧ tensorDegree G ≤ 1 / ((Nat.card G).minFac : ℚ) := by
  have hnonab : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
    intro hcomm
    have h1 : commProb (Equiv.Perm (Fin 3)) = 1 := commProb_eq_one
    rw [Equiv.Perm.commProb_fin_three] at h1
    norm_num at h1
  have hTZ : tensorCenter (Equiv.Perm (Fin 3)) = ⊥ := tensorCenter_perm_fin_three
  have hmin : (Nat.card (Equiv.Perm (Fin 3))).minFac = 2 := by
    have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      rfl
    rw [hcard]
    decide
  exact ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, hnonab, hTZ, hmin,
    tensorDegree_le_inv_minFac_of_tensorCenter_eq_bot (Equiv.Perm (Fin 3)) hnonab hTZ⟩

end ExtremalTrivialTensorCenter

end Papers.arxiv_1303_1364
