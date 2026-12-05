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

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_1303_1364.Defs
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.ExteriorPower.AbelianSchurMultiplier
import PaperLib.GroupTheory.PGroup.ExtraspecialStructure

/-!
# Tensor/Exterior Degrees of Elementary Abelian Groups and Extraspecial Tensor Centers

This module formalizes the elementary abelian computations and the extraspecial tensor-center
characterization from Section 4 of Niroomand and Russo, *On the tensor degree of finite groups*
(`arXiv:1303.1364`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tensorDegree_elementaryAbelian`: exact formula
  $d^\otimes(G) = (2 p^n - 1) / p^{2n}$ for a finite elementary abelian $p$-group of order $p^n$.
- `exteriorDegree_elementaryAbelian`: exact formula
  $d^\wedge(G) = (p^n + p^{n-1} - 1) / p^{2n-1}$ for a finite elementary abelian $p$-group of
  order $p^n$ ($n \ge 1$).
- `tensorCenter_eq_center_of_isExtraspecialPGroup`: for any finite extraspecial $p$-group $H$
  not isomorphic to $E_1(p) = \mathrm{Heisenberg}(\mathbb{Z}/p\mathbb{Z})$, $Q_8$, or $D_8$,
  the tensor center coincides with the center and commutator subgroup:
  $Z^\otimes(H) = Z(H) = [H, H]$.

## Source correspondence (`main.tex`)

- Proposition 4.1 (`main.tex:289-297`, `\label{elementaryabelian}`) and Corollary 4.4(iv)
  (`main.tex:367-368`): `tensorDegree_elementaryAbelian`, `exteriorDegree_elementaryAbelian`.
- Lemma 4.2 (`main.tex:310-313`, `\label{extraspecial}`):
  `tensorCenter_eq_center_of_isExtraspecialPGroup`.
-/

public section

namespace Papers.arxiv_1303_1364

open NonabelianExteriorSquare NonabelianTensorSquare
open scoped commutatorElement

/-! ### 1. Elementary Abelian $p$-Groups -/

section ElementaryAbelian

private lemma isPGroup_nonempty_mulEquiv_fin_zmod {p : ℕ} [Fact p.Prime] {G : Type*}
    [CommGroup G] [Finite G] (hG : IsPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n)
    (hexp : ∀ x : G, x ^ p = 1) :
    Nonempty (G ≃* (Fin n → Multiplicative (ZMod p))) := by
  obtain ⟨e₀⟩ := hG.nonempty_mulEquiv_pi_abelianExponents
  have hrank : Group.rank G = n := hG.rank_eq_of_natCard_eq_pow_of_pow_eq_one hcard hexp
  have hexp1 (i : Fin (Group.rank G)) : p ^ hG.abelianExponents i = p := by
    rw [hG.abelianExponents_eq_one_of_pow_eq_one hexp i, pow_one]
  let e₁ : (∀ i : Fin (Group.rank G), Multiplicative (ZMod (p ^ hG.abelianExponents i))) ≃*
      (∀ _ : Fin (Group.rank G), Multiplicative (ZMod p)) :=
    MulEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (hexp1 i)).toAddEquiv.toMultiplicative
  cases hrank; exact ⟨e₀.trans e₁⟩

private lemma tensorDegree_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    tensorDegree G = tensorDegree H := by
  rw [tensorDegree_def, tensorDegree_def, Nat.card_congr e.toEquiv]
  let E := NonabelianTensorSquare.mapEquiv e
  have hiff (x y : G) : tprod x y = 1 ↔ tprod (e x) (e y) = 1 := by
    have hE : E (tprod x y) = tprod (e x) (e y) := by
      rw [NonabelianTensorSquare.mapEquiv_apply, NonabelianTensorSquare.map_tprod]; rfl
    rw [← hE]
    exact ⟨fun h ↦ by rw [h, map_one], fun h ↦ E.injective (h.trans (map_one E).symm)⟩
  rw [Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv)
    (p := fun q : G × G ↦ tprod q.1 q.2 = 1) (q := fun q : H × H ↦ tprod q.1 q.2 = 1)
    fun q ↦ hiff q.1 q.2)]

private lemma exteriorDegree_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    exteriorDegree G = exteriorDegree H := by
  rw [exteriorDegree_def, exteriorDegree_def, Nat.card_congr e.toEquiv]
  let E := NonabelianExteriorSquare.mapEquiv e
  have hiff (x y : G) : wedge x y = 1 ↔ wedge (e x) (e y) = 1 := by
    have hE : E (wedge x y) = wedge (e x) (e y) := by
      rw [NonabelianExteriorSquare.mapEquiv_apply, NonabelianExteriorSquare.map_wedge]; rfl
    rw [← hE]
    exact ⟨fun h ↦ by rw [h, map_one], fun h ↦ E.injective (h.trans (map_one E).symm)⟩
  rw [Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv)
    (p := fun q : G × G ↦ wedge q.1 q.2 = 1) (q := fun q : H × H ↦ wedge q.1 q.2 = 1)
    fun q ↦ hiff q.1 q.2)]

private lemma card_ne_one_of_card_eq {α : Type*} [One α] [Finite α] {m : ℕ}
    (hm : Nat.card α = m) : Nat.card { y : α // y ≠ 1 } = m - 1 := by
  classical
  let eqv : α ≃ Unit ⊕ { y : α // y ≠ 1 } :=
    { toFun := fun y ↦ if hy : y = 1 then Sum.inl () else Sum.inr ⟨y, hy⟩
      invFun := Sum.elim (fun _ ↦ 1) Subtype.val
      left_inv := fun y ↦ by by_cases hy : y = 1 <;> simp [hy]
      right_inv := fun s ↦ by
        rcases s with _ | ⟨y, hy⟩
        · simp
        · simp [hy] }
  have hsum := Nat.card_congr eqv
  rw [Nat.card_sum, (Nat.card_unique : Nat.card Unit = 1), hm] at hsum; omega

private lemma tprod_eq_one_fin_zmod_iff {p : ℕ} [Fact p.Prime] {n : ℕ}
    (x y : Fin n → Multiplicative (ZMod p)) :
    tprod x y = 1 ↔ x = 1 ∨ y = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hxy; push Not at hxy
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 1 := by
      by_contra hnone; push Not at hnone; exact hxy.1 (funext hnone)
    obtain ⟨j, hj⟩ : ∃ j : Fin n, y j ≠ 1 := by
      by_contra hnone; push Not at hnone; exact hxy.2 (funext hnone)
    let f : (Fin n → Multiplicative (ZMod p)) → (Fin n → Multiplicative (ZMod p)) →
        Multiplicative (ZMod p) :=
      fun a b ↦ Multiplicative.ofAdd ((a i).toAdd * (b j).toAdd)
    have hf : IsCrossedBilinear f := isCrossedBilinear_iff.mpr
      ⟨fun a₁ a₂ b ↦ by
        dsimp only [f]; rw [mul_inv_cancel_comm, mul_inv_cancel_comm]
        simp only [Pi.mul_apply, toAdd_mul, ← ofAdd_add, add_mul, add_comm],
       fun a b₁ b₂ ↦ by
        dsimp only [f]; rw [mul_inv_cancel_comm, mul_inv_cancel_comm]
        simp only [Pi.mul_apply, toAdd_mul, ← ofAdd_add, mul_add]⟩
    have hzero : (x i).toAdd * (y j).toAdd = 0 := by
      have hΦ := congrArg (lift f hf) h
      rw [lift_tprod, map_one] at hΦ; exact Multiplicative.ofAdd.injective hΦ
    rcases mul_eq_zero.mp hzero with hxi0 | hyj0
    · exact hi (Multiplicative.toAdd.injective hxi0)
    · exact hj (Multiplicative.toAdd.injective hyj0)
  · rcases h with rfl | rfl
    · exact tprod_one_left y
    · exact tprod_one_right x

/-- For a finite commutative $p$-group $G$ ($p$ prime) of order $p^n$ satisfying $x^p = 1$ for
all $x \in G$, the tensor degree is $d^\otimes(G) = (2 p^n - 1) / p^{2n}$. -/
theorem tensorDegree_elementaryAbelian {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G]
    [Finite G] (hG : IsPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n)
    (hexp : ∀ x : G, x ^ p = 1) :
    tensorDegree G = (2 * (p : ℚ) ^ n - 1) / (p : ℚ) ^ (2 * n) := by
  obtain ⟨e⟩ := isPGroup_nonempty_mulEquiv_fin_zmod hG hcard hexp
  rw [tensorDegree_congr e, tensorDegree_def]
  have hp : p.Prime := Fact.out
  have hcardE : Nat.card (Fin n → Multiplicative (ZMod p)) = p ^ n := by
    rw [← Nat.card_congr e.toEquiv, hcard]
  have hcardNe := card_ne_one_of_card_eq hcardE
  let eqvPairs :
      { q : (Fin n → Multiplicative (ZMod p)) × (Fin n → Multiplicative (ZMod p)) //
        tprod q.1 q.2 = 1 } ≃
        (Fin n → Multiplicative (ZMod p)) ⊕
          { x : Fin n → Multiplicative (ZMod p) // x ≠ 1 } :=
    { toFun := fun q ↦
        if hx : q.1.1 = 1 then Sum.inl q.1.2 else Sum.inr ⟨q.1.1, hx⟩
      invFun := Sum.elim
        (fun y ↦ ⟨(1, y), (tprod_eq_one_fin_zmod_iff 1 y).mpr (Or.inl rfl)⟩)
        (fun x ↦ ⟨(x.1, 1), (tprod_eq_one_fin_zmod_iff x.1 1).mpr (Or.inr rfl)⟩)
      left_inv := fun ⟨⟨x, y⟩, hq⟩ ↦ by
        have hxy := (tprod_eq_one_fin_zmod_iff x y).mp hq
        by_cases hx : x = 1
        · subst hx; simp
        · have hy : y = 1 := hxy.resolve_left hx; subst hy; simp [hx]
      right_inv := fun s ↦ by
        rcases s with y | ⟨x, hx⟩
        · simp
        · simp [hx] }
  rw [Nat.card_congr eqvPairs, Nat.card_sum, hcardE, hcardNe]
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  push_cast [h1]; ring_nf

private lemma wedge_pow_commGroup {G : Type*} [CommGroup G] (x : G) (k : ℕ) :
    wedge x (x ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, wedge_mul_right_of_commGroup, ih, wedge_self, one_mul]

private lemma wedge_eq_one_fin_zmod_iff {p : ℕ} [Fact p.Prime] {n : ℕ}
    (x y : Fin n → Multiplicative (ZMod p)) :
    wedge x y = 1 ↔ x = 1 ∨ ∃ c : ZMod p, ∀ k, (y k).toAdd = c * (x k).toAdd := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hxy; push Not at hxy
    have hxi : ∃ i : Fin n, x i ≠ 1 := by
      by_contra hnone; push Not at hnone; exact hxy.1 (funext hnone)
    obtain ⟨i, hi⟩ := hxi
    have hxi0 : (x i).toAdd ≠ 0 := fun h0 ↦ hi (Multiplicative.toAdd.injective h0)
    let c : ZMod p := (y i).toAdd * ((x i).toAdd)⁻¹
    obtain ⟨j, hj⟩ := hxy.2 c
    have hdet : (x i).toAdd * (y j).toAdd - (y i).toAdd * (x j).toAdd ≠ 0 := by
      have hyi : (y i).toAdd = c * (x i).toAdd := by
        dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hxi0, mul_one]
      rw [hyi, show (x i).toAdd * (y j).toAdd - c * (x i).toAdd * (x j).toAdd =
        (x i).toAdd * ((y j).toAdd - c * (x j).toAdd) by ring]
      exact mul_ne_zero hxi0 (sub_ne_zero.mpr hj)
    let f : (Fin n → Multiplicative (ZMod p)) → (Fin n → Multiplicative (ZMod p)) →
        Multiplicative (ZMod p) :=
      fun a b ↦ Multiplicative.ofAdd ((a i).toAdd * (b j).toAdd - (b i).toAdd * (a j).toAdd)
    have hf : IsCrossedAlternating f := by
      refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a ↦ ?_⟩
      · dsimp only [f]; rw [mul_inv_cancel_comm, mul_inv_cancel_comm]
        simp only [Pi.mul_apply, toAdd_mul, ← ofAdd_add]; congr 1; ring
      · dsimp only [f]; rw [mul_inv_cancel_comm, mul_inv_cancel_comm]
        simp only [Pi.mul_apply, toAdd_mul, ← ofAdd_add]; congr 1; ring
      · dsimp only [f]; rw [mul_comm ((a i).toAdd), sub_self, ofAdd_zero]
    have hzero : (x i).toAdd * (y j).toAdd - (y i).toAdd * (x j).toAdd = 0 := by
      have hΦ := congrArg (NonabelianExteriorSquare.lift f hf) h
      rw [NonabelianExteriorSquare.lift_wedge, map_one] at hΦ
      exact Multiplicative.ofAdd.injective hΦ
    exact hdet hzero
  · rcases h with rfl | ⟨c, hc⟩
    · exact wedge_one_left y
    · have hy : y = x ^ c.val := by
        ext k; apply Multiplicative.toAdd.injective
        simp only [Pi.pow_apply, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]; exact hc k
      rw [hy]; exact wedge_pow_commGroup x c.val

/-- For a finite commutative $p$-group $G$ ($p$ prime) of order $p^n$ ($n \ge 1$) satisfying
$x^p = 1$ for all $x \in G$, the exterior degree is
$d^\wedge(G) = (p^n + p^{n-1} - 1) / p^{2n-1}$. -/
theorem exteriorDegree_elementaryAbelian {p : ℕ} [Fact p.Prime] {G : Type*} [CommGroup G]
    [Finite G] (hG : IsPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n)
    (hexp : ∀ x : G, x ^ p = 1) (hn : 1 ≤ n) :
    exteriorDegree G = ((p : ℚ) ^ n + (p : ℚ) ^ (n - 1) - 1) / (p : ℚ) ^ (2 * n - 1) := by
  classical
  obtain ⟨e⟩ := isPGroup_nonempty_mulEquiv_fin_zmod hG hcard hexp
  rw [exteriorDegree_congr e, exteriorDegree_def]
  have hp : p.Prime := Fact.out
  have hcardE : Nat.card (Fin n → Multiplicative (ZMod p)) = p ^ n := by
    rw [← Nat.card_congr e.toEquiv, hcard]
  have hcardNe := card_ne_one_of_card_eq hcardE
  have huniq : ∀ {x : Fin n → Multiplicative (ZMod p)}, x ≠ 1 →
      ∀ {c₁ c₂ : ZMod p}, (∀ k, c₁ * (x k).toAdd = c₂ * (x k).toAdd) → c₁ = c₂ := by
    intro x hx c₁ c₂ h
    have hxi : ∃ i : Fin n, x i ≠ 1 := by
      by_contra hnone; push Not at hnone; exact hx (funext hnone)
    obtain ⟨i, hi⟩ := hxi
    exact mul_right_cancel₀ (fun h0 ↦ hi (Multiplicative.toAdd.injective h0)) (h i)
  let eqvPairs :
      { q : (Fin n → Multiplicative (ZMod p)) × (Fin n → Multiplicative (ZMod p)) //
        wedge q.1 q.2 = 1 } ≃
        (Fin n → Multiplicative (ZMod p)) ⊕
          ({ x : Fin n → Multiplicative (ZMod p) // x ≠ 1 } × ZMod p) :=
    { toFun := fun q ↦
        if hx : q.1.1 = 1 then Sum.inl q.1.2
        else Sum.inr (⟨q.1.1, hx⟩,
          (((wedge_eq_one_fin_zmod_iff q.1.1 q.1.2).mp q.2).resolve_left hx).choose)
      invFun := Sum.elim
        (fun y ↦ ⟨(1, y), (wedge_eq_one_fin_zmod_iff 1 y).mpr (Or.inl rfl)⟩)
        (fun xc ↦ ⟨(xc.1.1, fun k ↦ Multiplicative.ofAdd (xc.2 * (xc.1.1 k).toAdd)),
          (wedge_eq_one_fin_zmod_iff _ _).mpr (Or.inr ⟨xc.2, fun _ ↦ rfl⟩)⟩)
      left_inv := fun ⟨⟨x, y⟩, hq⟩ ↦ by
        by_cases hx : x = 1
        · subst hx; simp
        · simp only [hx, ↓reduceDIte, Sum.elim_inr]
          ext k
          · rfl
          · have hspec :=
              (((wedge_eq_one_fin_zmod_iff x y).mp hq).resolve_left hx).choose_spec
            exact (hspec k).symm
      right_inv := fun s ↦ by
        rcases s with y | ⟨⟨x, hx⟩, c⟩
        · simp
        · simp only [Sum.elim_inr, hx, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
          apply huniq hx; intro k
          have hspec := (((wedge_eq_one_fin_zmod_iff x _).mp
            ((wedge_eq_one_fin_zmod_iff _ _).mpr (Or.inr ⟨c, fun _ ↦ rfl⟩))).resolve_left
            hx).choose_spec
          exact (hspec k).symm }
  rw [Nat.card_congr eqvPairs, Nat.card_sum, Nat.card_prod, hcardE, hcardNe, Nat.card_zmod]
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn_split : n = (n - 1) + 1 := by omega
  have h2n_split : 2 * n = (2 * n - 1) + 1 := by omega
  have hnum : (p : ℚ) ^ n = (p : ℚ) ^ (n - 1) * (p : ℚ) := by
    conv_lhs => rw [hn_split, pow_succ]
  have hden : (p : ℚ) ^ (2 * n) = (p : ℚ) ^ (2 * n - 1) * (p : ℚ) := by
    conv_lhs => rw [h2n_split, pow_succ]
  push_cast [h1]
  rw [← pow_mul, mul_comm n 2, hden, hnum]
  rw [show (p : ℚ) ^ (n - 1) * (p : ℚ) + ((p : ℚ) ^ (n - 1) * (p : ℚ) - 1) * (p : ℚ) =
      ((p : ℚ) ^ (n - 1) * (p : ℚ) + (p : ℚ) ^ (n - 1) - 1) * (p : ℚ) by ring]
  rw [mul_div_mul_right _ _ hpq, ← hnum]

end ElementaryAbelian

/-! ### 2. Tensor Center of Extraspecial $p$-Groups -/

section ExtraspecialTensorCenter

private lemma pow_natMod_eq_zpow {H : Type*} [Group H] {a : H} {n : ℕ} (hn : 0 < n)
    (han : a ^ n = 1) (k : ℤ) : a ^ (k.natMod n) = a ^ k := by
  have hmod : ((k.natMod n : ℕ) : ℤ) = k % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hn.ne'))
  calc a ^ (k.natMod n) = a ^ ((k.natMod n : ℕ) : ℤ) := (zpow_natCast a _).symm
    _ = (a ^ (n : ℤ)) ^ (k / (n : ℤ)) * a ^ (k % (n : ℤ)) := by
          rw [hmod, zpow_natCast, han, one_zpow, one_mul]
    _ = a ^ k := by rw [← zpow_mul, ← zpow_add, Int.mul_ediv_add_emod]

private lemma exists_pow_eq_of_mem_zpowers {H : Type*} [Group H] {a x : H} {n : ℕ}
    (hn : 0 < n) (han : a ^ n = 1) (hx : x ∈ Subgroup.zpowers a) : ∃ r : ℕ, a ^ r = x := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact ⟨k.natMod n, (pow_natMod_eq_zpow hn han k).trans hk⟩

private lemma mem_zpowers_center_of_ne_one {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    (hH : IsExtraspecialPGroup p H) {g z : H} (hgZ : g ∈ Subgroup.center H)
    (hg1 : g ≠ 1) (hzZ : z ∈ Subgroup.center H) : ∃ k : ℕ, g ^ k = z := by
  obtain ⟨hP, hΦ, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hH
  have _ := hH.finite_center
  have hgp : (⟨g, hgZ⟩ : Subgroup.center H) ^ p = 1 :=
    Subtype.ext (hP.pow_prime_eq_one_of_mem_center hΦ hZ hgZ)
  have hord : orderOf (⟨g, hgZ⟩ : Subgroup.center H) = p := by
    rw [← Subgroup.orderOf_coe]
    exact orderOf_eq_prime (hP.pow_prime_eq_one_of_mem_center hΦ hZ hgZ) hg1
  have htop : Subgroup.zpowers (⟨g, hgZ⟩ : Subgroup.center H) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hZcard])
  obtain ⟨k, hk⟩ := exists_pow_eq_of_mem_zpowers (Fact.out : p.Prime).pos hgp
    (htop ▸ Subgroup.mem_top (⟨z, hzZ⟩ : Subgroup.center H))
  exact ⟨k, congrArg Subtype.val hk⟩

private lemma tensorCenter_le_center_local (G : Type*) [Group G] :
    tensorCenter G ≤ Subgroup.center G := by
  intro z hz; rw [Subgroup.mem_center_iff]; intro y
  have hc : ⁅z, y⁆ = 1 := by
    rw [← NonabelianTensorSquare.commutatorHom_tprod z y, (mem_tensorCenter_iff.mp hz) y, map_one]
  exact (commutatorElement_eq_one_iff_mul_comm.mp hc).symm

private lemma tprod_mem_center_eq_one_of_rank_ge_two {p : ℕ} [Fact p.Prime] {H : Type*}
    [Group H] [Finite H] (hH : IsExtraspecialPGroup p H) {m : ℕ} (hm : 2 ≤ m)
    (hcardQ : Nat.card (H ⧸ Subgroup.center H) = p ^ (2 * m))
    {z : H} (hz : z ∈ Subgroup.center H) (y : H) : tprod z y = 1 := by
  by_cases hz1 : z = 1
  · subst hz1; exact tprod_one_left y
  obtain ⟨hP, hΦ, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hH
  have hp : p.Prime := Fact.out
  let _ := hH.commGroupQuotientCenter
  let _ : Group (H ⧸ Subgroup.center H) := CommGroup.toGroup
  let _ := hH.moduleZModAdditiveQuotientCenter
  let B : LinearMap.BilinForm (ZMod p) (Additive (H ⧸ Subgroup.center H)) :=
    hH.commutatorForm hz hz1
  have hBnd := hH.nondegenerate_commutatorForm hz hz1
  have hdimV : Module.finrank (ZMod p) (Additive (H ⧸ Subgroup.center H)) = 2 * m := by
    have hV := Module.natCard_eq_pow_finrank (K := ZMod p)
      (V := Additive (H ⧸ Subgroup.center H))
    rw [Nat.card_zmod] at hV
    exact Nat.pow_right_injective hp.two_le
      (hV.symm.trans ((Nat.card_congr Additive.toMul).trans hcardQ))
  let v₀ : Additive (H ⧸ Subgroup.center H) := Additive.ofMul (y : H ⧸ Subgroup.center H)
  let K : Submodule (ZMod p) (Additive (H ⧸ Subgroup.center H)) := LinearMap.ker (B v₀)
  have hexists_nonvan : ∃ ubar ∈ K, ∃ vbar ∈ K, B ubar vbar ≠ 0 := by
    by_cases hBv₀ : B v₀ = 0
    · have hKtop : K = ⊤ := LinearMap.ker_eq_top.mpr hBv₀
      have _ : Nontrivial (Additive (H ⧸ Subgroup.center H)) :=
        Module.nontrivial_of_finrank_pos (by rw [hdimV]; omega)
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : Additive (H ⧸ Subgroup.center H))
      have hu₀_ne : B u₀ ≠ 0 := fun h0 ↦ hu₀ (hBnd.1 u₀ fun v ↦ by rw [h0]; rfl)
      obtain ⟨v₀', hv₀'⟩ := DFunLike.ne_iff.mp hu₀_ne
      exact ⟨u₀, hKtop.symm ▸ Submodule.mem_top, v₀', hKtop.symm ▸ Submodule.mem_top, hv₀'⟩
    · obtain ⟨w₀, hw₀⟩ := DFunLike.ne_iff.mp hBv₀
      change B v₀ w₀ ≠ 0 at hw₀
      set c : ZMod p := B v₀ w₀
      by_contra hvan; push Not at hvan
      let ψ : K →ₗ[ZMod p] ZMod p :=
        { toFun := fun u ↦ B u.1 w₀
          map_add' := fun u₁ u₂ ↦ by simp
          map_smul' := fun r u ↦ by simp }
      have hψ_inj : Function.Injective ψ := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨u, huK⟩ hu0
        have huw : B u w₀ = 0 := hu0
        have hu_all : ∀ v : Additive (H ⧸ Subgroup.center H), B u v = 0 := by
          intro v
          have hv' : c • v - (B v₀ v) • w₀ ∈ K := by
            rw [LinearMap.mem_ker, (B v₀).map_sub, (B v₀).map_smul, (B v₀).map_smul,
              smul_eq_mul, smul_eq_mul]
            change B v₀ w₀ * B v₀ v - B v₀ v * B v₀ w₀ = 0; ring
          have h0 : B u (c • v - (B v₀ v) • w₀) = 0 := hvan u huK _ hv'
          rw [(B u).map_sub, (B u).map_smul, (B u).map_smul, smul_eq_mul, smul_eq_mul, huw,
            mul_zero, sub_zero] at h0
          exact (mul_eq_zero.mp h0).resolve_left hw₀
        exact Subtype.ext (hBnd.1 u hu_all)
      have hdimK_le : Module.finrank (ZMod p) K ≤ 1 :=
        (LinearMap.finrank_le_finrank_of_injective hψ_inj).trans_eq (Module.finrank_self (ZMod p))
      have hrk := LinearMap.finrank_range_add_finrank_ker (B v₀)
      have hdimR_le : Module.finrank (ZMod p) (LinearMap.range (B v₀)) ≤ 1 :=
        (Submodule.finrank_le _).trans (Module.finrank_self (ZMod p)).le
      rw [hdimV] at hrk
      change Module.finrank (ZMod p) (LinearMap.range (B v₀)) +
        Module.finrank (ZMod p) K = 2 * m at hrk
      omega
  obtain ⟨ubar, hubarK, vbar, hvbarK, hBuv⟩ := hexists_nonvan
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective ubar.toMul
  obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective vbar.toMul
  have hubar_eq : ubar = Additive.ofMul (u : H ⧸ Subgroup.center H) :=
    (ofMul_toMul ubar).symm.trans (congrArg Additive.ofMul hu.symm)
  have hvbar_eq : vbar = Additive.ofMul (v : H ⧸ Subgroup.center H) :=
    (ofMul_toMul vbar).symm.trans (congrArg Additive.ofMul hv.symm)
  have hcomm_y (wbar : Additive (H ⧸ Subgroup.center H)) (hwK : wbar ∈ K) (w : H)
      (hw_eq : wbar = Additive.ofMul (w : H ⧸ Subgroup.center H)) : Commute w y := by
    have h0 : B v₀ (Additive.ofMul (w : H ⧸ Subgroup.center H)) = 0 :=
      hw_eq ▸ LinearMap.mem_ker.mp hwK
    have hc := (hH.commutatorForm_eq_iff hz hz1 y w 0).mp h0
    rw [ZMod.val_zero, pow_zero] at hc
    exact (commutatorElement_eq_one_iff_mul_comm.mp hc).symm
  have hcomm_uy : Commute u y := hcomm_y ubar hubarK u hubar_eq
  have hcomm_vy : Commute v y := hcomm_y vbar hvbarK v hvbar_eq
  have huv_memZ : ⁅u, v⁆ ∈ Subgroup.center H := hZ.le
    (_root_.commutator_def H ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v))
  have huv_ne1 : ⁅u, v⁆ ≠ 1 := fun h1 ↦ hBuv <| by
    rw [hubar_eq, hvbar_eq]; exact (hH.commutatorForm_eq_iff hz hz1 u v 0).mpr (by simpa using h1)
  obtain ⟨k, hzk⟩ := mem_zpowers_center_of_ne_one hH huv_memZ huv_ne1 hz
  have hz_comm : z = ⁅u ^ k, v⁆ := by
    rw [← hzk, commutatorElement_pow_left_of_commutator_le_center hZ.le]
  rw [hz_comm, NonabelianTensorSquare.tprod_commutatorElement_left (u ^ k) v y, smul_inv',
    NonabelianTensorSquare.smul_tprod]
  have hyu : y * u ^ k * y⁻¹ = u ^ k := by
    rw [(hcomm_uy.pow_left k).symm.eq, mul_inv_cancel_right]
  have hyv : y * v * y⁻¹ = v := by rw [hcomm_vy.symm.eq, mul_inv_cancel_right]
  rw [hyu, hyv, mul_inv_cancel]

private lemma not_isExtraspecialTwo_of_natCard_eight {H : Type*} [Group H] [Finite H]
    (hH : IsExtraspecialPGroup 2 H) (hcard : Nat.card H = 8)
    (hne2 : IsEmpty (H ≃* QuaternionGroup 2)) (hne3 : IsEmpty (H ≃* DihedralGroup 4)) :
    False := by
  have ha_ex : ∃ a : H, a ^ 2 ≠ 1 := by
    by_contra hall; push Not at hall
    exact hH.not_isMulCommutative ⟨⟨fun x y ↦ by
      have hxy := inv_eq_of_mul_eq_one_right (by simpa [sq] using hall (x * y))
      have hx := inv_eq_of_mul_eq_one_right (by simpa [sq] using hall x)
      have hy := inv_eq_of_mul_eq_one_right (by simpa [sq] using hall y)
      rw [← hxy, mul_inv_rev, hx, hy]⟩⟩
  obtain ⟨a, ha2⟩ := ha_ex
  have ha4 : a ^ 4 = 1 := by simpa using hH.pow_prime_sq_eq_one a
  have hord_a : orderOf a = 4 := by
    have hdvd_a : orderOf a ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one (by simpa using ha4)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_a with ⟨k, hk, hkeq⟩
    have hk_ne0 : k ≠ 0 := fun h0 ↦ ha2 (by
      have ha1 : orderOf a = 1 := by simpa [h0] using hkeq
      rw [orderOf_eq_one_iff.mp ha1, one_pow])
    have hk_ne1 : k ≠ 1 := fun h1 ↦ ha2 (by
      have ha2' : orderOf a = 2 := by simpa [h1] using hkeq
      rw [← ha2', pow_orderOf_eq_one])
    have hk2 : k = 2 := by omega
    simpa [hk2] using hkeq
  let A : Subgroup H := Subgroup.zpowers a
  have hA_card : Nat.card A = 4 := by rw [Nat.card_zpowers, hord_a]
  have hA_idx : A.index = 2 := by have hm := A.card_mul_index; rw [hA_card, hcard] at hm; omega
  have hA_norm : A.Normal := Subgroup.normal_of_index_eq_two hA_idx
  obtain ⟨b, hbA⟩ : ∃ b : H, b ∉ A := by
    by_contra hall; push Not at hall
    rw [(Subgroup.eq_top_iff' A).mpr hall, Subgroup.index_top] at hA_idx; omega
  have hclosure_top : Subgroup.closure ({a, b} : Set H) = ⊤ := by
    let C := Subgroup.closure ({a, b} : Set H)
    have hAC : A ≤ C := Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
    have hdvd1 : Nat.card A ∣ Nat.card C := Subgroup.card_dvd_of_le hAC
    have hdvd2 : Nat.card C ∣ Nat.card H := by
      simpa only [Subgroup.card_top] using Subgroup.card_dvd_of_le (le_top : C ≤ ⊤)
    rw [hA_card] at hdvd1; rw [hcard] at hdvd2
    have hne4 : Nat.card C ≠ 4 := fun h4 ↦
      hbA ((Subgroup.eq_of_le_of_card_ge hAC (by rw [hA_card, h4])) ▸
        Subgroup.subset_closure (by simp))
    have hC8 : Nat.card C = 8 := by
      rcases hdvd1 with ⟨t, ht⟩; rw [ht] at hdvd2; obtain ⟨u, hu⟩ := hdvd2
      have htu : t * u = 2 := by nlinarith
      rcases (Nat.prime_two.eq_one_or_self_of_dvd t ⟨u, htu.symm⟩) with rfl | rfl <;> omega
    exact Subgroup.eq_top_of_card_eq C (hC8.trans hcard.symm)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hA_norm.conj_mem a (Subgroup.mem_zpowers a) b)
  have hk_mod : a ^ (k.natMod 4) = b * a * b⁻¹ := (pow_natMod_eq_zpow (by omega) ha4 k).trans hk
  have hconj_inv : b * a * b⁻¹ = a⁻¹ := by
    have hlt : k.natMod 4 < 4 := Int.natMod_lt (by norm_num)
    interval_cases m : k.natMod 4
    · exfalso; rw [pow_zero] at hk_mod
      exact ha2 (by rw [show a = 1 by calc a = b⁻¹ * (b * a * b⁻¹) * b := by group
        _ = 1 := by rw [← hk_mod]; group, one_pow])
    · exfalso; rw [pow_one] at hk_mod
      have hcomm_ab : a * b = b * a := by
        calc a * b = (b * a * b⁻¹) * b := by rw [← hk_mod]
          _ = b * a := by group
      exact hH.not_isMulCommutative ⟨⟨fun x y ↦ by
        have hx : x ∈ Subgroup.closure ({a, b} : Set H) := hclosure_top ▸ Subgroup.mem_top x
        have hy : y ∈ Subgroup.closure ({a, b} : Set H) := hclosure_top ▸ Subgroup.mem_top y
        have hall_y : ∀ u ∈ Subgroup.closure ({a, b} : Set H), Commute a u ∧ Commute b u := by
          intro u hu; induction hu using Subgroup.closure_induction with
          | mem w hw =>
            rcases hw with hwa | hwb
            · rw [hwa]; exact ⟨Commute.refl a, hcomm_ab.symm⟩
            · rw [hwb]; exact ⟨hcomm_ab, Commute.refl b⟩
          | one => exact ⟨Commute.one_right a, Commute.one_right b⟩
          | mul _ _ _ _ ihu ihv => exact ⟨ihu.1.mul_right ihv.1, ihu.2.mul_right ihv.2⟩
          | inv _ _ ihu => exact ⟨ihu.1.inv_right, ihu.2.inv_right⟩
        induction hx using Subgroup.closure_induction with
        | mem w hw =>
          rcases hw with hwa | hwb
          · rw [hwa]; exact (hall_y y hy).1.eq
          · rw [hwb]; exact (hall_y y hy).2.eq
        | one => simp
        | mul _ _ _ _ ihu ihv => rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]
        | inv _ _ ihu => exact (Commute.inv_left ihu).eq⟩⟩
    · exfalso
      have hsq : b * a ^ 2 * b⁻¹ = 1 := by
        calc b * a ^ 2 * b⁻¹ = (b * a * b⁻¹) ^ 2 := by rw [sq, sq]; group
          _ = 1 := by rw [← hk_mod, ← pow_mul]; exact ha4
      exact ha2 (by calc a ^ 2 = b⁻¹ * (b * a ^ 2 * b⁻¹) * b := by group
        _ = 1 := by rw [hsq]; group)
    · rw [← hk_mod]; exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ha4])
  have hb2_mem : b ^ 2 ∈ A := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow,
      show (2 : ℕ) = Nat.card (H ⧸ A) from by rw [← Subgroup.index_eq_card, hA_idx]]
    exact pow_card_eq_one'
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp hb2_mem
  have hb2_pow : b ^ 2 = a ^ (r.natMod 4) :=
    ((pow_natMod_eq_zpow (by omega) ha4 r).trans hr).symm
  have hconj_pow : ∀ j : ℕ, b * a ^ j * b⁻¹ = (a⁻¹) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      calc b * (a ^ j * a) * b⁻¹ = (b * a ^ j * b⁻¹) * (b * a * b⁻¹) := by group
        _ = (a⁻¹) ^ j * a⁻¹ := by rw [ih, hconj_inv]
  have h2r : a ^ (2 * r.natMod 4) = 1 := by
    have hconj_b2 : b * (b ^ 2) * b⁻¹ = b ^ 2 := by group
    have heq : a ^ (r.natMod 4) = (a⁻¹) ^ (r.natMod 4) := by
      rw [← hb2_pow, ← hconj_b2, hb2_pow, hconj_pow]
    calc a ^ (2 * r.natMod 4) = a ^ (r.natMod 4) * a ^ (r.natMod 4) := by rw [two_mul, pow_add]
      _ = 1 := by nth_rw 1 [heq]; rw [inv_pow, inv_mul_cancel]
  have hdvd4 : 4 ∣ 2 * r.natMod 4 := hord_a ▸ orderOf_dvd_of_pow_eq_one h2r
  have hrlt : r.natMod 4 < 4 := Int.natMod_lt (by norm_num)
  have hb2_cases : b ^ 2 = 1 ∨ b ^ 2 = a ^ 2 := by
    obtain ⟨t, ht⟩ := hdvd4
    rcases (show r.natMod 4 = 0 ∨ r.natMod 4 = 1 ∨ r.natMod 4 = 2 ∨ r.natMod 4 = 3 by omega)
      with h | h | h | h <;> rw [h] at ht hb2_pow
    · left; simpa using hb2_pow
    · omega
    · right; exact hb2_pow
    · omega
  rcases hb2_cases with hb2_1 | hb2_a2
  · have hb_ne1 : b ≠ 1 := fun h1 ↦ hbA (h1 ▸ Subgroup.one_mem A)
    have hba_ne1 : b * a ≠ 1 := fun h1 ↦ hbA (by
      rw [eq_inv_of_mul_eq_one_left h1]; exact Subgroup.inv_mem A (Subgroup.mem_zpowers a))
    have hba_sq : (b * a) * (b * a) = 1 := by
      have hba_eq : b * a = a⁻¹ * b := by
        calc b * a = (b * a * b⁻¹) * b := by group
          _ = a⁻¹ * b := by rw [hconj_inv]
      calc (b * a) * (b * a) = (a⁻¹ * b) * (b * a) := by rw [hba_eq]
        _ = a⁻¹ * (b ^ 2) * a := by rw [sq]; group
        _ = 1 := by rw [hb2_1]; group
    have hbb_1 : b * b = 1 := by simpa [sq] using hb2_1
    have hord_prod : orderOf (b * (b * a)) = 4 := by
      rw [← mul_assoc, hbb_1, one_mul, hord_a]
    have hgen_st : Subgroup.closure ({b, b * a} : Set H) = ⊤ := by
      rw [← hclosure_top]; apply le_antisymm <;> rw [Subgroup.closure_le]
      · rintro x (hx | hx) <;> rw [hx]
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))
      · have ha_mem : a ∈ Subgroup.closure ({b, b * a} : Set H) := by
          have hmem : b * (b * a) ∈ Subgroup.closure ({b, b * a} : Set H) :=
            Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
              (Subgroup.subset_closure (by simp))
          rwa [← mul_assoc, hbb_1, one_mul] at hmem
        rintro x (hx | hx) <;> rw [hx]
        · exact ha_mem
        · exact Subgroup.subset_closure (by simp)
    obtain ⟨eD⟩ := TauCeti.nonempty_dihedralGroup_mulEquiv hbb_1 hba_sq hb_ne1 hba_ne1
      hord_prod hgen_st
    exact hne3.false eD.symm
  · obtain ⟨eQ⟩ := QuaternionGroup.nonempty_liftMulEquiv hord_a hb2_a2 hconj_inv hbA hclosure_top
    exact hne2.false eQ.symm

private lemma not_exponent_prime_of_odd_prime_cube {p : ℕ} [Fact p.Prime] {H : Type*}
    [Group H] [Finite H] (hH : IsExtraspecialPGroup p H) (hcard : Nat.card H = p ^ 3)
    (hexp : Monoid.exponent H = p) (hne1 : IsEmpty (H ≃* TauCeti.HeisenbergGroup (ZMod p))) :
    False := by
  obtain ⟨_, _, hZ, _⟩ := isExtraspecialPGroup_iff.mp hH
  have hp : p.Prime := Fact.out
  have _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : H, a * b ≠ b * a := by
    by_contra hall; push Not at hall; exact hH.not_isMulCommutative ⟨⟨hall⟩⟩
  let c : H := ⁅a, b⁆
  have hc_ne1 : c ≠ 1 := fun h1 ↦ hab (commutatorElement_eq_one_iff_mul_comm.mp h1)
  have hcZ : c ∈ Subgroup.center H := hZ.le
    (_root_.commutator_def H ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
      (Subgroup.mem_top b))
  have hap : a ^ p = 1 := by rw [← hexp]; exact Monoid.pow_exponent_eq_one a
  have hbp : b ^ p = 1 := by rw [← hexp]; exact Monoid.pow_exponent_eq_one b
  have hcp : c ^ p = 1 := by rw [← hexp]; exact Monoid.pow_exponent_eq_one c
  have hord_c : orderOf c = p := orderOf_eq_prime hcp hc_ne1
  have hc_comm (k : ℕ) (w : H) : c ^ k * w = w * c ^ k :=
    (Subgroup.mem_center_iff.mp (pow_mem hcZ k) w).symm
  have hcomm_pow (m n : ℕ) : a ^ m * b ^ n = b ^ n * a ^ m * c ^ (m * n) := by
    have hcm : ⁅a ^ m, b ^ n⁆ = c ^ (m * n) := by
      rw [commutatorElement_pow_left_of_commutator_le_center hZ.le,
        commutatorElement_pow_right_of_commutator_le_center hZ.le, ← pow_mul, mul_comm n m]
    calc a ^ m * b ^ n = ⁅a ^ m, b ^ n⁆ * (b ^ n * a ^ m) := by
          rw [commutatorElement_def]; group
      _ = b ^ n * a ^ m * c ^ (m * n) := by rw [hcm, hc_comm]
  have hpow_mod (x : H) (hx : x ^ p = 1) (k : ℕ) : x ^ (k % p) = x ^ k := by
    conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, hx, one_pow, one_mul]
  let φ : TauCeti.HeisenbergGroup (ZMod p) →* H :=
    { toFun := fun g ↦ b ^ g.y.val * a ^ g.x.val * c ^ g.z.val
      map_one' := by
        simp only [TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
          TauCeti.HeisenbergGroup.one_z, ZMod.val_zero, pow_zero, mul_one]
      map_mul' := fun g₁ g₂ ↦ by
        simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
          TauCeti.HeisenbergGroup.mul_z, ZMod.val_add, ZMod.val_mul,
          hpow_mod _ hbp, hpow_mod _ hap, hpow_mod _ hcp, pow_add]
        calc b ^ g₁.y.val * b ^ g₂.y.val * (a ^ g₁.x.val * a ^ g₂.x.val) *
              (c ^ g₁.z.val * c ^ g₂.z.val * c ^ (g₁.x.val * g₂.y.val))
            = b ^ g₁.y.val * (b ^ g₂.y.val * a ^ g₁.x.val * c ^ (g₁.x.val * g₂.y.val)) *
                a ^ g₂.x.val * c ^ g₁.z.val * c ^ g₂.z.val := by
                simp only [mul_assoc]; congr 3
                rw [← mul_assoc (c ^ g₁.z.val),
                  ← hc_comm (g₁.x.val * g₂.y.val) (c ^ g₁.z.val * c ^ g₂.z.val),
                  ← mul_assoc, ← hc_comm (g₁.x.val * g₂.y.val) (a ^ g₂.x.val), mul_assoc]
          _ = (b ^ g₁.y.val * a ^ g₁.x.val * c ^ g₁.z.val) *
                (b ^ g₂.y.val * a ^ g₂.x.val * c ^ g₂.z.val) := by
                rw [← hcomm_pow g₁.x.val g₂.y.val]
                simp only [mul_assoc]; congr 2
                rw [← mul_assoc (a ^ g₂.x.val), ← hc_comm g₁.z.val (a ^ g₂.x.val), mul_assoc,
                  ← mul_assoc (b ^ g₂.y.val), ← hc_comm g₁.z.val (b ^ g₂.y.val), mul_assoc] }
  have val_eq_zero_of_pow (t : ZMod p) (ht : c ^ t.val = 1) : t = 0 := by
    let m : ℕ := t.val
    have hdvd : p ∣ m := hord_c ▸ (orderOf_dvd_of_pow_eq_one ht : orderOf c ∣ m)
    exact ZMod.val_injective p ((Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt t)).trans
      ZMod.val_zero.symm)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro g hg
    change b ^ g.y.val * a ^ g.x.val * c ^ g.z.val = 1 at hg
    have hca : ⁅b ^ g.y.val * a ^ g.x.val * c ^ g.z.val, a⁆ = 1 := by
      rw [hg, commutatorElement_one_left]
    rw [commutatorElement_mul_left_of_commutator_le_center hZ.le,
      commutatorElement_mul_left_of_commutator_le_center hZ.le,
      commutatorElement_pow_left_of_commutator_le_center hZ.le,
      commutatorElement_pow_left_of_commutator_le_center hZ.le,
      commutatorElement_self, one_pow, mul_one,
      commutatorElement_eq_one_iff_mul_comm.mpr (hc_comm g.z.val a), mul_one] at hca
    have hcy : c ^ g.y.val = 1 := by
      rw [(commutatorElement_inv a b).symm, inv_pow, inv_eq_one] at hca; exact hca
    have hy0 : g.y = 0 := val_eq_zero_of_pow g.y hcy
    have hcb : ⁅b ^ g.y.val * a ^ g.x.val * c ^ g.z.val, b⁆ = 1 := by
      rw [hg, commutatorElement_one_left]
    rw [hy0, ZMod.val_zero, pow_zero, one_mul,
      commutatorElement_mul_left_of_commutator_le_center hZ.le,
      commutatorElement_pow_left_of_commutator_le_center hZ.le,
      commutatorElement_eq_one_iff_mul_comm.mpr (hc_comm g.z.val b), mul_one] at hcb
    have hx0 : g.x = 0 := val_eq_zero_of_pow g.x hcb
    simp only [hy0, hx0, ZMod.val_zero, pow_zero, one_mul] at hg
    have hz0 : g.z = 0 := val_eq_zero_of_pow g.z hg
    ext <;> simp [hx0, hy0, hz0]
  let _ := Fintype.ofFinite (TauCeti.HeisenbergGroup (ZMod p))
  let _ := Fintype.ofFinite H
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod, hcard]⟩
  exact hne1.false (MulEquiv.ofBijective φ hbij).symm

private lemma center_le_tensorCenter_of_exponent_sq {p : ℕ} [Fact p.Prime] {H : Type*}
    [Group H] [Finite H] (hp2 : p ≠ 2) (hH : IsExtraspecialPGroup p H)
    (hcard : Nat.card H = p ^ 3) (hexp : Monoid.exponent H = p ^ 2) :
    Subgroup.center H ≤ tensorCenter H := by
  obtain ⟨hP, hΦ, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hH
  have hp : p.Prime := Fact.out
  let Ω : Subgroup H := (⊤ : Subgroup H).ohm p 1
  have hΩ_idx : Ω.index = p := by
    rcases hH.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hp1, _⟩ | ⟨_, hidx⟩
    · exfalso; have : p ^ 2 = p := hexp.symm.trans hp1; nlinarith [hp.two_le]
    · exact hidx
  have hΩ_ne_top : Ω ≠ ⊤ := fun htop ↦ by
    rw [htop, Subgroup.index_top] at hΩ_idx; exact hp.ne_one hΩ_idx.symm
  obtain ⟨a, haΩ⟩ : ∃ a : H, a ∉ Ω := by
    by_contra hall; push Not at hall; exact hΩ_ne_top ((Subgroup.eq_top_iff' Ω).mpr hall)
  have hap_ne1 : a ^ p ≠ 1 := fun h1 ↦ haΩ ((hH.mem_top_ohm_one_iff_of_odd hp2).mpr h1)
  have hapZ : a ^ p ∈ Subgroup.center H := hP.pow_prime_mem_center hΦ hZ a
  have hZ_le_Ω : Subgroup.center H ≤ Ω := fun z hz ↦
    (hH.mem_top_ohm_one_iff_of_odd hp2).mpr (hP.pow_prime_eq_one_of_mem_center hΦ hZ hz)
  have hΩ_card : Nat.card Ω = p ^ 2 := by
    have hm := Ω.card_mul_index; rw [hΩ_idx, hcard, pow_succ] at hm
    exact Nat.mul_right_cancel hp.pos hm
  obtain ⟨b₀, hb₀Ω, hb₀Z⟩ : ∃ b₀ ∈ Ω, b₀ ∉ Subgroup.center H := by
    by_contra hall; push Not at hall
    have hdvd := Subgroup.card_dvd_of_le (hall : Ω ≤ Subgroup.center H)
    rw [hΩ_card, hZcard] at hdvd; have hle_nat : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  have hΩ_coat : IsCoatom Ω := hH.isCoatom_top_ohm_one_of_exponent_sq hp2 hexp
  have sup_center_eq_ohm {x : H} (hxΩ : x ∈ Ω) (hxZ : x ∉ Subgroup.center H) :
      Subgroup.center H ⊔ Subgroup.zpowers x = Ω := by
    let S := Subgroup.center H ⊔ Subgroup.zpowers x
    have hS_le_Ω : S ≤ Ω := sup_le hZ_le_Ω (Subgroup.zpowers_le.mpr hxΩ)
    have hZ_lt_S : Subgroup.center H < S := lt_of_le_of_ne le_sup_left fun heq ↦
      hxZ (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
    have hZS : p < Nat.card S := by
      have hne : Nat.card S ≠ p := fun heq ↦
        hZ_lt_S.ne (Subgroup.eq_of_le_of_card_ge hZ_lt_S.le (by rw [hZcard, heq]))
      exact lt_of_le_of_ne (hZcard ▸ Nat.le_of_dvd Nat.card_pos
        (Subgroup.card_dvd_of_le hZ_lt_S.le)) hne.symm
    rcases (Nat.dvd_prime_pow hp).mp (hΩ_card ▸ Subgroup.card_dvd_of_le hS_le_Ω) with
      ⟨k, hk2, hkeq⟩
    have hk_gt : 1 < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa [hkeq] using hZS)
    exact Subgroup.eq_of_le_of_card_ge hS_le_Ω (by rw [hkeq, show k = 2 by omega, hΩ_card])
  have hab₀_ne1 : ⁅a, b₀⁆ ≠ 1 := by
    intro h1
    have hcomm_ab₀ : Commute a b₀ := commutatorElement_eq_one_iff_mul_comm.mp h1
    have hle_cent : Ω ≤ Subgroup.centralizer {a} := by
      rw [← sup_center_eq_ohm hb₀Ω hb₀Z]
      refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
      · intro z hz x hx; rw [hx]; exact Subgroup.mem_center_iff.mp hz a
      · intro x hx; rw [hx]; exact hcomm_ab₀.eq
    have hcent_top : Subgroup.centralizer {a} = ⊤ := hΩ_coat.2 _ <|
      lt_of_le_of_ne hle_cent fun heq ↦ haΩ (heq ▸ Subgroup.mem_centralizer_iff.mpr fun x hx ↦ by
        rw [hx])
    have haZ : a ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr fun x ↦
      (Subgroup.mem_centralizer_iff.mp (hcent_top ▸ Subgroup.mem_top x) a rfl).symm
    exact haΩ (hZ_le_Ω haZ)
  have hab₀Z : ⁅a, b₀⁆ ∈ Subgroup.center H := hZ.le
    (_root_.commutator_def H ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
      (Subgroup.mem_top b₀))
  obtain ⟨r, hr⟩ := mem_zpowers_center_of_ne_one hH hab₀Z hab₀_ne1 hapZ
  let b : H := b₀ ^ r
  let c : H := a ^ p
  have hbΩ : b ∈ Ω := Ω.pow_mem hb₀Ω r
  have hbp : b ^ p = 1 := (hH.mem_top_ohm_one_iff_of_odd hp2).mp hbΩ
  have hab_c : ⁅a, b⁆ = c := by
    rw [show b = b₀ ^ r from rfl, commutatorElement_pow_right_of_commutator_le_center hZ.le, hr]
  have hcZ : c ∈ Subgroup.center H := hapZ
  have hc_ne1 : c ≠ 1 := hap_ne1
  have hcp : c ^ p = 1 := hP.pow_prime_eq_one_of_mem_center hΦ hZ hcZ
  have hZ_gen_c : Subgroup.zpowers c = Subgroup.center H := by
    apply le_antisymm (Subgroup.zpowers_le.mpr hcZ); intro z hz
    obtain ⟨m, hm⟩ := mem_zpowers_center_of_ne_one hH hcZ hc_ne1 hz
    exact hm ▸ pow_mem (Subgroup.mem_zpowers c) m
  have hbZ : b ∉ Subgroup.center H := fun hbz ↦ hc_ne1 <| hab_c.symm.trans <|
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hbz a)
  have hclosure_top : Subgroup.closure ({a, b} : Set H) = ⊤ := by
    let C := Subgroup.closure ({a, b} : Set H)
    have haC : a ∈ C := Subgroup.subset_closure (by simp)
    have hbC : b ∈ C := Subgroup.subset_closure (by simp)
    have hZC : Subgroup.center H ≤ C := hZ_gen_c ▸ Subgroup.zpowers_le.mpr (C.pow_mem haC p)
    have hΩ_le_C : Ω ≤ C :=
      (sup_center_eq_ohm hbΩ hbZ) ▸ sup_le hZC (Subgroup.zpowers_le.mpr hbC)
    exact hΩ_coat.2 C (lt_of_le_of_ne hΩ_le_C fun heq ↦ haΩ (heq ▸ haC))
  have hca_eq_ac : tprod c a = tprod a c := by
    calc tprod c a = (tprod a a) ^ (p * 1) := by
          simpa using tprod_pow_pow_of_commute (Commute.refl a) p 1
      _ = tprod a (a ^ p) := by
          rw [mul_comm]; simpa using (tprod_pow_pow_of_commute (Commute.refl a) 1 p).symm
  have hconj_ab : a * b * a⁻¹ = c * b := by rw [← hab_c, commutatorElement_def]; group
  have hcomm_cb : Commute c b := (Subgroup.mem_center_iff.mp hcZ b).symm
  have hcomm_ac : Commute a c := Subgroup.mem_center_iff.mp hcZ a
  have htca_sq : (tprod c a) ^ 2 = 1 := by
    have h1 : tprod c a = tprod a b * (a • (tprod a b)⁻¹) := by
      rw [← hab_c, NonabelianTensorSquare.tprod_commutatorElement_left a b a]
    have h2 : a • tprod a b = tprod a c * tprod a b := by
      rw [NonabelianTensorSquare.smul_tprod, mul_inv_cancel_right, hconj_ab,
        tprod_mul_right_of_commute hcomm_cb hcomm_ac]
    rw [smul_inv', h2, mul_inv_rev] at h1
    have hinv : tprod c a = (tprod c a)⁻¹ := by
      calc tprod c a = tprod a b * ((tprod a b)⁻¹ * (tprod a c)⁻¹) := h1
        _ = (tprod c a)⁻¹ := by rw [← hca_eq_ac]; group
    rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel _
  have htca_pow : (tprod c a) ^ p = 1 := by
    have h := tprod_pow_pow_of_commute hcomm_ac.symm p 1
    rw [hcp, tprod_one_left, mul_one] at h; exact h.symm
  have htca : tprod c a = 1 := by
    have hcop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)).symm
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
      (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one htca_sq)
        (orderOf_dvd_of_pow_eq_one htca_pow)))
  have htac : tprod a c = 1 := hca_eq_ac.symm.trans htca
  have hcomm_cb_ab : Commute (tprod c b) (tprod a b) := by
    rw [Commute, SemiconjBy, ← commutatorElement_eq_one_iff_mul_comm,
      commutatorElement_tprod_tprod, commutatorElement_eq_one_iff_mul_comm.mpr hcomm_cb.eq,
      tprod_one_left]
  have htcb_pow : (tprod c b) ^ p = 1 := by
    have h := tprod_pow_pow_of_commute hcomm_cb p 1
    rw [hcp, tprod_one_left, mul_one] at h; exact h.symm
  have hstep_b : ∀ k : ℕ,
      tprod a (b ^ k) = (tprod a b) ^ k * (tprod c b) ^ (-((k.choose 2 : ℕ) : ℤ)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hconj_bk_a : b ^ k * a * (b ^ k)⁻¹ = (c⁻¹) ^ k * a := by
        have hbk : ⁅b ^ k, a⁆ = (c⁻¹) ^ k := by
          rw [commutatorElement_pow_left_of_commutator_le_center hZ.le, ← hab_c,
            commutatorElement_inv]
        calc b ^ k * a * (b ^ k)⁻¹ = ⁅b ^ k, a⁆ * a := by rw [commutatorElement_def]; group
          _ = (c⁻¹) ^ k * a := by rw [hbk]
      have hconj_bk_b : b ^ k * b * (b ^ k)⁻¹ = b := by
        rw [(Commute.pow_self b k).eq, mul_inv_cancel_right]
      have hckZ : (c⁻¹) ^ k ∈ Subgroup.center H := pow_mem (inv_mem hcZ) k
      have hmul_ck : tprod ((c⁻¹) ^ k * a) b = (tprod c b) ^ (-(k : ℤ)) * tprod a b := by
        rw [tprod_mul_left_of_commute (Subgroup.mem_center_iff.mp hckZ a).symm
          (Subgroup.mem_center_iff.mp hckZ b).symm]
        congr 1
        calc tprod ((c⁻¹) ^ k) b = tprod (c ^ (-(k : ℤ))) (b ^ (1 : ℤ)) := by
              rw [zpow_neg, zpow_natCast, inv_pow, zpow_one]
          _ = (tprod c b) ^ (-(k : ℤ)) := by
              rw [tprod_zpow_zpow_of_commute hcomm_cb (-(k : ℤ)) 1, mul_one]
      have hcomm1 : (tprod c b) ^ (-((k.choose 2 : ℕ) : ℤ)) * tprod a b =
          tprod a b * (tprod c b) ^ (-((k.choose 2 : ℕ) : ℤ)) := (hcomm_cb_ab.zpow_left _).eq
      have hcomm2 : (tprod c b) ^ (-(k : ℤ)) * tprod a b =
          tprod a b * (tprod c b) ^ (-(k : ℤ)) := (hcomm_cb_ab.zpow_left _).eq
      have hchoose : ((k + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) + k := by
        exact_mod_cast (by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm] :
          (k + 1).choose 2 = k.choose 2 + k)
      calc tprod a (b ^ (k + 1)) = tprod a (b ^ k * b) := by rw [pow_succ]
        _ = tprod a (b ^ k) * tprod (b ^ k * a * (b ^ k)⁻¹) (b ^ k * b * (b ^ k)⁻¹) :=
              tprod_mul_right a (b ^ k) b
        _ = (tprod a b) ^ k * ((tprod c b) ^ (-((k.choose 2 : ℕ) : ℤ)) *
              ((tprod c b) ^ (-(k : ℤ)) * tprod a b)) := by
              rw [ih, hconj_bk_a, hconj_bk_b, hmul_ck, mul_assoc]
        _ = (tprod a b) ^ k * (tprod a b * ((tprod c b) ^ (-((k.choose 2 : ℕ) : ℤ)) *
              (tprod c b) ^ (-(k : ℤ)))) := by
              congr 1; rw [hcomm2, ← mul_assoc, hcomm1, mul_assoc]
        _ = (tprod a b) ^ (k + 1) * (tprod c b) ^ (-(((k + 1).choose 2 : ℕ) : ℤ)) := by
              rw [← mul_assoc, ← pow_succ, ← zpow_add, hchoose, neg_add]
  have hdvd_choose : p ∣ p.choose 2 := by
    rw [Nat.choose_two_right,
      Nat.mul_div_assoc _ (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one).two_dvd]
    exact dvd_mul_right p _
  have htab_pow : (tprod a b) ^ p = 1 := by
    have hsp := hstep_b p; rw [hbp, tprod_one_right] at hsp
    obtain ⟨q, hq⟩ := hdvd_choose
    have hcb_choose : (tprod c b) ^ (-((p.choose 2 : ℕ) : ℤ)) = 1 := by
      rw [hq, Nat.cast_mul, neg_mul_eq_mul_neg, zpow_mul, zpow_natCast, htcb_pow, one_zpow]
    rw [hcb_choose, mul_one] at hsp; exact hsp.symm
  have hstep_a : ∀ k : ℕ, tprod (a ^ k) b = (tprod a b) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hconj_ak_b : a ^ k * b * (a ^ k)⁻¹ = c ^ k * b := by
        have hak : ⁅a ^ k, b⁆ = c ^ k := by
          rw [commutatorElement_pow_left_of_commutator_le_center hZ.le, hab_c]
        calc a ^ k * b * (a ^ k)⁻¹ = ⁅a ^ k, b⁆ * b := by rw [commutatorElement_def]; group
          _ = c ^ k * b := by rw [hak]
      have hconj_ak_a : a ^ k * a * (a ^ k)⁻¹ = a := by
        rw [(Commute.pow_self a k).eq, mul_inv_cancel_right]
      have hckZ : c ^ k ∈ Subgroup.center H := pow_mem hcZ k
      have hmul_ak : tprod a (c ^ k * b) = tprod a b := by
        rw [tprod_mul_right_of_commute (Subgroup.mem_center_iff.mp hckZ b).symm
          (Subgroup.mem_center_iff.mp hckZ a)]
        calc tprod a (c ^ k) * tprod a b = (tprod a c) ^ (1 * k) * tprod a b := by
              rw [← tprod_pow_pow_of_commute hcomm_ac 1 k, pow_one]
          _ = tprod a b := by rw [htac, one_pow, one_mul]
      calc tprod (a ^ (k + 1)) b = tprod (a ^ k * a) b := by rw [pow_succ]
        _ = tprod (a ^ k * a * (a ^ k)⁻¹) (a ^ k * b * (a ^ k)⁻¹) * tprod (a ^ k) b :=
              tprod_mul_left (a ^ k) a b
        _ = (tprod a b) ^ (k + 1) := by rw [hconj_ak_a, hconj_ak_b, ih, hmul_ak, pow_succ']
  have htcb : tprod c b = 1 := by
    calc tprod c b = (tprod a b) ^ p := hstep_a p
      _ = 1 := htab_pow
  have hcent_top : tensorCentralizer H c = ⊤ := by
    rw [eq_top_iff, ← hclosure_top, Subgroup.closure_le]
    rintro x (hx | hx) <;> rw [hx] <;> apply mem_tensorCentralizer_iff.mpr
    · exact (tprod_eq_one_iff_swap a c).mpr htca
    · exact (tprod_eq_one_iff_swap b c).mpr htcb
  have hc_mem_tcenter : c ∈ tensorCenter H := mem_tensorCenter_iff.mpr fun y ↦
    (tprod_eq_one_iff_swap c y).mpr
      (mem_tensorCentralizer_iff.mp (hcent_top ▸ Subgroup.mem_top y))
  exact hZ_gen_c ▸ Subgroup.zpowers_le.mpr hc_mem_tcenter

/-- For a finite extraspecial $p$-group $H$ ($p$ prime) that is not isomorphic to
$\mathrm{Heisenberg}(\mathbb{Z}/p\mathbb{Z})$, $Q_8$, or $D_8$, the tensor center coincides with
the center and the commutator subgroup: $Z^\otimes(H) = Z(H) = [H, H]$. -/
theorem tensorCenter_eq_center_of_isExtraspecialPGroup {p : ℕ} [Fact p.Prime] {H : Type*}
    [Group H] [Finite H] (hH : IsExtraspecialPGroup p H)
    (hne1 : IsEmpty (H ≃* TauCeti.HeisenbergGroup (ZMod p)))
    (hne2 : IsEmpty (H ≃* QuaternionGroup 2))
    (hne3 : IsEmpty (H ≃* DihedralGroup 4)) :
    tensorCenter H = Subgroup.center H ∧ Subgroup.center H = commutator H := by
  obtain ⟨_, _, hZ, _⟩ := isExtraspecialPGroup_iff.mp hH
  refine ⟨le_antisymm (tensorCenter_le_center_local H) ?_, hZ.symm⟩
  obtain ⟨m, hm1, _, hcardQ, hcardH⟩ := hH.exists_rank_and_natCard
  by_cases hm2 : 2 ≤ m
  · intro z hz
    rw [mem_tensorCenter_iff]
    exact fun y ↦ tprod_mem_center_eq_one_of_rank_ge_two hH hm2 hcardQ hz y
  · have hm_eq : m = 1 := by omega
    rw [hm_eq, mul_one] at hcardH
    by_cases hp2 : p = 2
    · subst hp2
      exact absurd hcardH (fun h8 ↦
        not_isExtraspecialTwo_of_natCard_eight hH (by simpa using h8) hne2 hne3)
    · rcases hH.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hexp, _⟩ | ⟨hexp, _⟩
      · exact False.elim (not_exponent_prime_of_odd_prime_cube hH hcardH hexp hne1)
      · exact center_le_tensorCenter_of_exponent_sq hp2 hH hcardH hexp

end ExtraspecialTensorCenter

end Papers.arxiv_1303_1364
