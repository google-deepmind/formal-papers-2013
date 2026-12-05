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
public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Commutator.CommutingProbability
import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models

/-!
# Tensor, Exterior, and Commutativity Degrees of Dihedral, Quaternion, and Heisenberg Groups

Computes $Z^\otimes(G)$, $d^\otimes(G)$, $d^\wedge(G)$, and $d(G)$ for:
1. Dihedral $2$-groups $D_{2^n} = \mathrm{DihedralGroup}(2^{n-1})$ ($n \ge 3$);
2. Generalized quaternion $2$-groups $Q_{2^n} = \mathrm{QuaternionGroup}(2^{n-2})$ ($n \ge 3$);
3. Heisenberg groups $E_1(p) = \mathrm{TauCeti.HeisenbergGroup}(\mathbb{Z}/p\mathbb{Z})$ for
   primes $p$ ($Z^\otimes, d$ for all $p$; $d^\otimes, d^\wedge$ for $p \neq 2$).

## Source correspondence (`main.tex`)

- Lemma 4.2 (`main.tex:310-313`): `tensorCenter_heisenbergGroup_zmod`,
  `tensorCenter_dihedralGroup_four`, `tensorCenter_quaternionGroup_two`.
- Theorem 4.3(i)–(iii) (`main.tex:317-326`): `tensorDegree_quaternionGroup_two`,
  `tensorDegree_quaternionGroup`, `tensorDegree_dihedralGroup_four`, `tensorDegree_dihedralGroup`,
  `tensorDegree_heisenbergGroup_zmod`.
- Corollary 4.4(i)–(iii) (`main.tex:362-370`): `exteriorDegree_heisenbergGroup_zmod`,
  `commProb_heisenbergGroup_zmod`, `exteriorDegree_quaternionGroup`,
  `commProb_quaternionGroup`, `exteriorDegree_dihedralGroup`, `commProb_dihedralGroup`.
-/

public section

namespace Papers.arxiv_1303_1364

open NonabelianTensorSquare NonabelianExteriorSquare
open scoped commutatorElement

/-! ### 1. General Crossed-Bilinear, Cyclic-Commutator, and Counting Helpers -/

section Helpers

private def abProdBilin {G R : Type*} [Group G] [Ring R]
    (α : G →* Multiplicative R × Multiplicative R) (g h : G) :
    Multiplicative (R × R × R × R) :=
  let u1 := Multiplicative.toAdd (α g).1
  let u2 := Multiplicative.toAdd (α g).2
  let v1 := Multiplicative.toAdd (α h).1
  let v2 := Multiplicative.toAdd (α h).2
  Multiplicative.ofAdd (u1 * v1, u1 * v2, u2 * v1, u2 * v2)

private lemma isCrossedBilinear_abProdBilin {G R : Type*} [Group G] [Ring R]
    (α : G →* Multiplicative R × Multiplicative R) : IsCrossedBilinear (abProdBilin α) := by
  have hconj (a b : G) : α (a * b * a⁻¹) = α b := by
    rw [map_mul, map_mul, map_inv, mul_comm (α a) (α b), mul_inv_cancel_right]
  refine isCrossedBilinear_iff.mpr ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_⟩ <;>
    simp only [abProdBilin, hconj, map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← ofAdd_add]
  · congr 1; simp [add_mul, add_comm]
  · congr 1; simp [mul_add]

private lemma eq_one_or_eq_one_of_abProdBilin {G R : Type*} [Group G] [Field R]
    (α : G →* Multiplicative R × Multiplicative R) {g h : G} (ht : tprod g h = 1) :
    α g = 1 ∨ α h = 1 := by
  have h1 := congrArg (lift (abProdBilin α) (isCrossedBilinear_abProdBilin α)) ht
  rw [lift_tprod, map_one] at h1
  have h2 := Multiplicative.ofAdd.injective h1
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h2
  rcases h2 with ⟨h11, h12, h21, h22⟩
  by_cases hu1 : Multiplicative.toAdd (α g).1 = 0
  · by_cases hu2 : Multiplicative.toAdd (α g).2 = 0
    · exact Or.inl (Prod.ext (Multiplicative.toAdd.injective hu1)
        (Multiplicative.toAdd.injective hu2))
    · exact Or.inr (Prod.ext
        (Multiplicative.toAdd.injective ((mul_eq_zero.mp h21).resolve_left hu2))
        (Multiplicative.toAdd.injective ((mul_eq_zero.mp h22).resolve_left hu2)))
  · exact Or.inr (Prod.ext
      (Multiplicative.toAdd.injective ((mul_eq_zero.mp h11).resolve_left hu1))
      (Multiplicative.toAdd.injective ((mul_eq_zero.mp h12).resolve_left hu1)))

private lemma mul_comm_tensor_of_commutator_eq_zpowers {G : Type*} [Group G] {c : G}
    (hc : commutator G = Subgroup.zpowers c) (u v : NonabelianTensorSquare G) :
    u * v = v * u := by
  rw [← commutatorElement_eq_one_iff_mul_comm, ← tprod_commutatorHom_eq_commutatorElement]
  have hmem (w : NonabelianTensorSquare G) :
      NonabelianTensorSquare.commutatorHom w ∈ Subgroup.zpowers c := by
    rw [← hc, ← NonabelianTensorSquare.range_commutatorHom, MonoidHom.mem_range]
    exact ⟨w, rfl⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hmem u)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hmem v)
  have hcc : tprod c c = 1 :=
    tprod_self_mem_commutator_eq_one (by rw [hc]; exact Subgroup.mem_zpowers c)
  rw [← hi, ← hj, tprod_zpow_zpow_of_commute (Commute.refl c), hcc, one_zpow]

private lemma zmod_add_self_eq_zero_iff {m : ℕ} (hm : m ≠ 0) (i : ZMod (2 * m)) :
    i + i = 0 ↔ i = 0 ∨ i = (m : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero hm⟩
  refine ⟨fun h ↦ ?_, fun
    | .inl h => by rw [h, add_zero]
    | .inr h => by rw [h, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]⟩
  rcases (ZMod.neg_eq_self_iff i).mp (neg_eq_iff_add_eq_zero.mpr h) with rfl | hval
  · exact Or.inl rfl
  · right; rw [← ZMod.natCast_zmod_val i]; congr 1; omega

private lemma zmod_half_ne_zero {m : ℕ} (hm : m ≠ 0) : (m : ZMod (2 * m)) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  intro hdvd; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd; omega

private lemma zmod_castHom_two_eq_zero_iff {n : ℕ} [NeZero n] (h2 : 2 ∣ n) (i : ZMod n) :
    ZMod.castHom h2 (ZMod 2) i = 0 ↔ 2 ∣ i.val := by
  nth_rw 1 [← ZMod.natCast_zmod_val i]; rw [map_natCast, ZMod.natCast_eq_zero_iff]

private lemma tensorCenter_eq_bot_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hH : tensorCenter H = ⊥) : tensorCenter G = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro g hg
  have he : e g ∈ tensorCenter H := by
    rw [mem_tensorCenter_iff]; intro y
    simpa [NonabelianTensorSquare.mapEquiv_apply] using
      congrArg (NonabelianTensorSquare.mapEquiv e) (mem_tensorCenter_iff.mp hg (e.symm y))
  rw [hH, Subgroup.mem_bot] at he; exact (map_eq_one_iff e e.injective).mp he

private lemma natCard_zmod_mod_two {k r : ℕ} (hk : k ≠ 0) (hr : r < 2) :
    Nat.card { i : ZMod (2 * k) // i.val % 2 = r } = k := by
  have : NeZero (2 * k) := ⟨mul_ne_zero two_ne_zero hk⟩
  let e : Fin k ≃ { i : ZMod (2 * k) // i.val % 2 = r } :=
    { toFun := fun t ↦ ⟨((2 * t.1 + r : ℕ) : ZMod (2 * k)), by
        rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩
      invFun := fun i ↦ ⟨i.1.val / 2, by have := i.1.val_lt; omega⟩
      left_inv := fun t ↦ by ext; dsimp; rw [ZMod.val_natCast_of_lt (by omega)]; omega
      right_inv := fun ⟨i, hi⟩ ↦ by
        apply Subtype.ext; dsimp
        conv_rhs => rw [← ZMod.natCast_zmod_val i]
        congr 1; omega }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private def parityTprodCond (m : ℕ) : (ZMod m ⊕ ZMod m) × (ZMod m ⊕ ZMod m) → Prop
  | (.inl i, .inl j) => 2 ∣ i.val ∨ 2 ∣ j.val
  | (.inl i, .inr _) => i = 0
  | (.inr _, .inl j) => j = 0
  | (.inr _, .inr _) => False

private lemma natCard_parityTprodCond {k : ℕ} (hk : k ≠ 0) :
    Nat.card { p : (ZMod (2 * k) ⊕ ZMod (2 * k)) × (ZMod (2 * k) ⊕ ZMod (2 * k)) //
      parityTprodCond (2 * k) p } = 3 * k ^ 2 + 4 * k := by
  have : NeZero (2 * k) := ⟨mul_ne_zero two_ne_zero hk⟩
  let e : { p : (ZMod (2 * k) ⊕ ZMod (2 * k)) × (ZMod (2 * k) ⊕ ZMod (2 * k)) //
        parityTprodCond (2 * k) p } ≃
      ({ i : ZMod (2 * k) // i.val % 2 = 0 } × ZMod (2 * k)) ⊕
        ({ i : ZMod (2 * k) // i.val % 2 = 1 } × { j : ZMod (2 * k) // j.val % 2 = 0 }) ⊕
        ZMod (2 * k) ⊕ ZMod (2 * k) :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ match x, y, h with
        | .inl i, .inl j, h => if hi : i.val % 2 = 0 then .inl (⟨i, hi⟩, j)
            else .inr (.inl (⟨i, by omega⟩, ⟨j, Nat.dvd_iff_mod_eq_zero.mp
              (h.resolve_left (fun hd ↦ hi (Nat.dvd_iff_mod_eq_zero.mp hd)))⟩))
        | .inl _, .inr j, _ => .inr (.inr (.inl j))
        | .inr i, .inl _, _ => .inr (.inr (.inr i))
      invFun := fun
        | .inl (i, j) => ⟨(.inl i.1, .inl j), Or.inl (Nat.dvd_iff_mod_eq_zero.mpr i.2)⟩
        | .inr (.inl (i, j)) => ⟨(.inl i.1, .inl j.1), Or.inr (Nat.dvd_iff_mod_eq_zero.mpr j.2)⟩
        | .inr (.inr (.inl j)) => ⟨(.inl 0, .inr j), rfl⟩
        | .inr (.inr (.inr i)) => ⟨(.inr i, .inl 0), rfl⟩
      left_inv := by
        rintro ⟨⟨i | i, j | j⟩, h⟩
        · by_cases hi : i.val % 2 = 0 <;> simp [hi]
        · obtain rfl : i = 0 := h; rfl
        · obtain rfl : j = 0 := h; rfl
        · exact False.elim h
      right_inv := by rintro (⟨⟨i, hi⟩, j⟩ | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | j | i) <;> simp [*] }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod,
    natCard_zmod_mod_two hk (by decide), natCard_zmod_mod_two hk (by decide), Nat.card_zmod]; ring

end Helpers

/-! ### 2. Dihedral Groups $D_{2^n}$ ($n \ge 3$) -/

section Dihedral

/-- Explicit crossed-alternating map on `DihedralGroup m` into `Multiplicative (ZMod m)`. -/
def dihedralDiffHom {m : ℕ} :
    DihedralGroup m → DihedralGroup m → Multiplicative (ZMod m)
  | .r _, .r _ => 1
  | .r i₁, .sr _ => Multiplicative.ofAdd i₁
  | .sr _, .r i₂ => Multiplicative.ofAdd (-i₂)
  | .sr i₁, .sr i₂ => Multiplicative.ofAdd (i₂ - i₁)

/-- Definitional unfolding of `dihedralDiffHom`. -/
theorem dihedralDiffHom_def {m : ℕ} (g h : DihedralGroup m) :
    dihedralDiffHom g h = match g, h with
      | .r _, .r _ => 1 | .r i₁, .sr _ => Multiplicative.ofAdd i₁
      | .sr _, .r i₂ => Multiplicative.ofAdd (-i₂)
      | .sr i₁, .sr i₂ => Multiplicative.ofAdd (i₂ - i₁) := by rfl

@[simp] theorem dihedralDiffHom_r_r {m : ℕ} (i₁ i₂ : ZMod m) :
    dihedralDiffHom (.r i₁ : DihedralGroup m) (.r i₂) = 1 := by rfl
@[simp] theorem dihedralDiffHom_r_sr {m : ℕ} (i₁ i₂ : ZMod m) :
    dihedralDiffHom (.r i₁ : DihedralGroup m) (.sr i₂) = Multiplicative.ofAdd i₁ := by rfl
@[simp] theorem dihedralDiffHom_sr_r {m : ℕ} (i₁ i₂ : ZMod m) :
    dihedralDiffHom (.sr i₁ : DihedralGroup m) (.r i₂) = Multiplicative.ofAdd (-i₂) := by rfl
@[simp] theorem dihedralDiffHom_sr_sr {m : ℕ} (i₁ i₂ : ZMod m) :
    dihedralDiffHom (.sr i₁ : DihedralGroup m) (.sr i₂) = Multiplicative.ofAdd (i₂ - i₁) := by rfl

private lemma dihedralDiffHom_swap {m : ℕ} (g h : DihedralGroup m) :
    dihedralDiffHom h g = (dihedralDiffHom g h)⁻¹ := by
  rcases g with i₁ | i₁ <;> rcases h with i₂ | i₂ <;> simp [← ofAdd_neg]

/-- `dihedralDiffHom` is crossed-alternating on `DihedralGroup m` for every $m \in \mathbb{N}$. -/
theorem isCrossedAlternating_dihedralDiffHom {m : ℕ} :
    IsCrossedAlternating (dihedralDiffHom (m := m)) := by
  have hleft : ∀ g₁ g₂ h : DihedralGroup m, dihedralDiffHom (g₁ * g₂) h =
      dihedralDiffHom (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * dihedralDiffHom g₁ h := by
    rintro (i₁ | i₁) (i₂ | i₂) (i₃ | i₃) <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, DihedralGroup.inv_r, DihedralGroup.inv_sr,
        dihedralDiffHom_r_r, dihedralDiffHom_r_sr, dihedralDiffHom_sr_r,
        dihedralDiffHom_sr_sr, mul_one, one_mul, ← ofAdd_add] <;>
      exact congrArg Multiplicative.ofAdd (by ring)
  refine isCrossedAlternating_iff.mpr ⟨hleft, fun g h₁ h₂ ↦ ?_, fun g ↦ ?_⟩
  · have h := hleft h₁ h₂ g
    rw [dihedralDiffHom_swap g (h₁ * h₂), dihedralDiffHom_swap (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹),
      dihedralDiffHom_swap g h₁, ← mul_inv_rev] at h
    exact inv_inj.mp h
  · rcases g with i | i <;> simp

private lemma r_one_pow {m : ℕ} (k : ℕ) :
    (DihedralGroup.r (1 : ZMod m)) ^ k = DihedralGroup.r (k : ZMod m) := by
  induction k with
  | zero => rw [pow_zero, DihedralGroup.one_def, Nat.cast_zero]
  | succ k ih => rw [pow_succ, ih, DihedralGroup.r_mul_r, Nat.cast_succ]

private lemma r_one_zpow {m : ℕ} (k : ℤ) :
    (DihedralGroup.r (1 : ZMod m)) ^ k = DihedralGroup.r (k : ZMod m) := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, r_one_pow, Int.cast_natCast]
  | negSucc n =>
    simp only [zpow_negSucc, r_one_pow, DihedralGroup.inv_r]; congr 1; push_cast; ring

private lemma tprod_r_one_r_one_sq (m : ℕ) :
    (tprod (DihedralGroup.r (1 : ZMod m)) (DihedralGroup.r 1)) ^ 2 = 1 := by
  have hcomm := mul_comm_tensor_of_commutator_eq_zpowers
    (DihedralGroup.commutator_eq_zpowers_r_two m)
  have h1 : (1 : NonabelianTensorSquare (DihedralGroup m)) =
      tprod ((DihedralGroup.sr (0 : ZMod m)) * DihedralGroup.sr 0) (DihedralGroup.r 1) := by
    rw [DihedralGroup.sr_mul_sr, sub_self, ← DihedralGroup.one_def, tprod_one_left]
  rw [tprod_mul_left, mul_inv_cancel_right,
    show DihedralGroup.sr (0 : ZMod m) * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ =
      (DihedralGroup.r 1)⁻¹ by simp [DihedralGroup.inv_r, DihedralGroup.inv_sr],
    tprod_inv_right,
    show (DihedralGroup.r (1 : ZMod m))⁻¹ * DihedralGroup.sr 0 * DihedralGroup.r 1 =
      DihedralGroup.sr 0 * DihedralGroup.r 2 by simp [DihedralGroup.inv_r]; ring,
    tprod_mul_left,
    show DihedralGroup.sr (0 : ZMod m) * DihedralGroup.r 2 * (DihedralGroup.sr 0)⁻¹ =
      (DihedralGroup.r 1) ^ (-2 : ℤ) by rw [r_one_zpow]; simp [DihedralGroup.inv_sr],
    show DihedralGroup.sr (0 : ZMod m) * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ =
      (DihedralGroup.r 1) ^ (-1 : ℤ) by rw [r_one_zpow]; simp [DihedralGroup.inv_sr],
    tprod_zpow_zpow_of_commute (Commute.refl _), show (-2 : ℤ) * -1 = 2 by decide, zpow_ofNat,
    mul_inv_rev, hcomm (tprod (DihedralGroup.sr 0) (DihedralGroup.r 1))⁻¹,
    mul_assoc, inv_mul_cancel, mul_one, eq_comm] at h1
  exact inv_eq_one.mp h1

private lemma tprod_eq_one_dihedral_even_iff {m : ℕ} (hm : Even m) [NeZero m]
    (x y : DihedralGroup m) :
    tprod x y = 1 ↔ match x, y with
      | .r i, .r j => 2 ∣ i.val ∨ 2 ∣ j.val | .r i, .sr _ => i = 0
      | .sr _, .r j => j = 0 | .sr _, .sr _ => False := by
  have h2m : 2 ∣ m := even_iff_two_dvd.mp hm
  have hsq := tprod_r_one_r_one_sq m
  rcases x with i | i <;> rcases y with j | j
  · refine ⟨fun ht ↦ ?_, ?_⟩
    · rcases eq_one_or_eq_one_of_abProdBilin (DihedralGroup.evenParityHom hm) ht with h | h <;>
        [left; right] <;>
      · simp only [DihedralGroup.evenParityHom_r, Prod.mk_eq_one, ofAdd_eq_one] at h
        exact (zmod_castHom_two_eq_zero_iff h2m _).mp h.1
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩) <;>
        rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← r_one_pow, ← r_one_pow,
          tprod_pow_pow_of_commute (Commute.refl _), hk] <;>
        [rw [mul_assoc, pow_mul, hsq, one_pow]; rw [mul_left_comm, pow_mul, hsq, one_pow]]
  · exact ⟨fun ht ↦ by simpa using congrArg (NonabelianExteriorSquare.lift dihedralDiffHom
        isCrossedAlternating_dihedralDiffHom ∘ toExteriorSquare) ht,
      fun h ↦ by rw [h, ← DihedralGroup.one_def, tprod_one_left]⟩
  · exact ⟨fun ht ↦ by simpa using congrArg (NonabelianExteriorSquare.lift dihedralDiffHom
        isCrossedAlternating_dihedralDiffHom ∘ toExteriorSquare) ht,
      fun h ↦ by rw [h, ← DihedralGroup.one_def, tprod_one_right]⟩
  · refine ⟨fun ht ↦ ?_, False.elim⟩
    rcases eq_one_or_eq_one_of_abProdBilin (DihedralGroup.evenParityHom hm) ht with h | h <;>
      · rw [DihedralGroup.evenParityHom_sr, Prod.mk_eq_one] at h; exact absurd h.2 (by decide)

/-- Exact characterization of vanishing pure tensors $x \otimes y = 1$ in
`DihedralGroup (2 ^ (n - 1))` for $n \ge 3$. -/
theorem tprod_eq_one_dihedral_iff {n : ℕ} (hn : 3 ≤ n)
    (x y : DihedralGroup (2 ^ (n - 1))) :
    tprod x y = 1 ↔ match x, y with
      | .r i, .r j => 2 ∣ i.val ∨ 2 ∣ j.val | .r i, .sr _ => i = 0
      | .sr _, .r j => j = 0 | .sr _, .sr _ => False := by
  have hm : Even (2 ^ (n - 1)) := by
    rw [show 2 ^ (n - 1) = 2 * 2 ^ (n - 2) by rw [← pow_succ']; congr 1; omega]
    exact even_two_mul _
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  rcases x with i | i <;> rcases y with j | j <;> exact tprod_eq_one_dihedral_even_iff hm _ _

/-- The tensor center of `DihedralGroup (2 ^ (n - 1))` is trivial for every $n \ge 3$. -/
theorem tensorCenter_dihedralGroup {n : ℕ} (hn : 3 ≤ n) :
    tensorCenter (DihedralGroup (2 ^ (n - 1))) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro g hg; rw [mem_tensorCenter_iff] at hg
  rcases g with i | i
  · rw [(tprod_eq_one_dihedral_iff hn (.r i) (.sr 0)).mp (hg (.sr 0)), ← DihedralGroup.one_def]
  · exact absurd ((tprod_eq_one_dihedral_iff hn (.sr i) (.sr 0)).mp (hg (.sr 0))) id

/-- The tensor center of `DihedralGroup 4` ($D_8$) is trivial. -/
theorem tensorCenter_dihedralGroup_four : tensorCenter (DihedralGroup 4) = ⊥ :=
  tensorCenter_dihedralGroup (n := 3) (le_refl 3)

private def dihedralSumEquiv (m : ℕ) : DihedralGroup m ≃ ZMod m ⊕ ZMod m where
  toFun | .r i => .inl i | .sr i => .inr i
  invFun | .inl i => .r i | .inr i => .sr i
  left_inv g := by cases g <;> rfl
  right_inv x := by cases x <;> rfl

private lemma natCard_tprod_dihedral_even {k : ℕ} (hk : k ≠ 0) :
    Nat.card { p : DihedralGroup (2 * k) × DihedralGroup (2 * k) // tprod p.1 p.2 = 1 } =
      3 * k ^ 2 + 4 * k := by
  have : NeZero (2 * k) := ⟨mul_ne_zero two_ne_zero hk⟩
  let heq : { p : DihedralGroup (2 * k) × DihedralGroup (2 * k) // tprod p.1 p.2 = 1 } ≃
      { p : (ZMod (2 * k) ⊕ ZMod (2 * k)) × (ZMod (2 * k) ⊕ ZMod (2 * k)) //
        parityTprodCond (2 * k) p } :=
    Equiv.subtypeEquiv (Equiv.prodCongr (dihedralSumEquiv _) (dihedralSumEquiv _))
      (fun ⟨x, y⟩ ↦ by
        rw [tprod_eq_one_dihedral_even_iff (even_two_mul k)]; cases x <;> cases y <;> rfl)
  rw [Nat.card_congr heq, natCard_parityTprodCond hk]

/-- The tensor degree of `DihedralGroup 4` ($D_8$) equals $5 / 16$. -/
theorem tensorDegree_dihedralGroup_four : tensorDegree (DihedralGroup 4) = 5 / 16 := by
  rw [tensorDegree_def, show (4 : ℕ) = 2 * 2 by rfl,
    natCard_tprod_dihedral_even (by decide), DihedralGroup.nat_card]; norm_num

/-- For $n > 3$, the tensor degree of `DihedralGroup (2 ^ (n - 1))` equals
$(2^{n-3} + 2^{n-4} + 1) / 2^n$. -/
theorem tensorDegree_dihedralGroup {n : ℕ} (hn : 3 < n) :
    tensorDegree (DihedralGroup (2 ^ (n - 1))) =
      ((2 ^ (n - 3) + 2 ^ (n - 4) + 1 : ℕ) : ℚ) / (2 ^ n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n from hn)
  have hk : 2 ^ (2 + m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsplit : 2 ^ (4 + m - 1) = 2 * 2 ^ (2 + m) := by
    rw [show 4 + m - 1 = (2 + m) + 1 by omega, pow_succ']
  rw [tensorDegree_def, DihedralGroup.nat_card, hsplit, natCard_tprod_dihedral_even hk,
    show 4 + m - 3 = m + 1 by omega, show 4 + m - 4 = m by omega,
    show 2 + m = m + 2 by omega, show 4 + m = m + 4 by omega]
  push_cast; have hne : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero; field_simp; ring

/-- Characterization of vanishing exterior products $x \wedge y = 1$ in
`DihedralGroup (2 ^ (n - 1))` for $n \ge 3$. -/
theorem wedge_eq_one_dihedral_iff {n : ℕ} (_hn : 3 ≤ n)
    (x y : DihedralGroup (2 ^ (n - 1))) :
    wedge x y = 1 ↔ Commute x y ∧ dihedralDiffHom x y = 1 := by
  refine ⟨fun hw ↦ ⟨commutatorElement_eq_one_iff_mul_comm.mp
      (by rw [← NonabelianExteriorSquare.commutatorHom_wedge, hw, map_one]), by
      simpa using congrArg (NonabelianExteriorSquare.lift dihedralDiffHom
        isCrossedAlternating_dihedralDiffHom) hw⟩, ?_⟩
  rintro ⟨_, hd⟩; rcases x with i | i <;> rcases y with j | j
  · have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
    have hw := congrArg toExteriorSquare (tprod_pow_pow_of_commute
      (Commute.refl (DihedralGroup.r (1 : ZMod (2 ^ (n - 1))))) i.val j.val)
    rwa [r_one_pow, r_one_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      toExteriorSquare_tprod, map_pow, toExteriorSquare_tprod, wedge_self, one_pow] at hw
  · simp only [dihedralDiffHom_r_sr, ofAdd_eq_one] at hd
    rw [hd, ← DihedralGroup.one_def, wedge_one_left]
  · simp only [dihedralDiffHom_sr_r, ofAdd_eq_one, neg_eq_zero] at hd
    rw [hd, ← DihedralGroup.one_def, wedge_one_right]
  · simp only [dihedralDiffHom_sr_sr, ofAdd_eq_one, sub_eq_zero] at hd; rw [hd, wedge_self]

private lemma natCard_wedge_dihedral (m : ℕ) [NeZero m] :
    Nat.card { p : DihedralGroup m × DihedralGroup m // dihedralDiffHom p.1 p.2 = 1 } =
      m ^ 2 + 3 * m := by
  let e : { p : DihedralGroup m × DihedralGroup m // dihedralDiffHom p.1 p.2 = 1 } ≃
      (ZMod m × ZMod m) ⊕ ZMod m ⊕ ZMod m ⊕ ZMod m :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ match x, y, h with
        | .r i, .r j, _ => .inl (i, j) | .r _, .sr j, _ => .inr (.inl j)
        | .sr i, .r _, _ => .inr (.inr (.inl i)) | .sr i, .sr _, _ => .inr (.inr (.inr i))
      invFun := fun
        | .inl (i, j) => ⟨(.r i, .r j), by rw [dihedralDiffHom_r_r]⟩
        | .inr (.inl j) => ⟨(.r 0, .sr j), by rw [dihedralDiffHom_r_sr, ofAdd_zero]⟩
        | .inr (.inr (.inl i)) =>
          ⟨(.sr i, .r 0), by rw [dihedralDiffHom_sr_r, neg_zero, ofAdd_zero]⟩
        | .inr (.inr (.inr i)) =>
          ⟨(.sr i, .sr i), by rw [dihedralDiffHom_sr_sr, sub_self, ofAdd_zero]⟩
      left_inv := by
        rintro ⟨⟨i | i, j | j⟩, h⟩
        · rfl
        · simp only [dihedralDiffHom_r_sr, ofAdd_eq_one] at h; subst h; rfl
        · simp only [dihedralDiffHom_sr_r, ofAdd_eq_one, neg_eq_zero] at h; subst h; rfl
        · simp only [dihedralDiffHom_sr_sr, ofAdd_eq_one, sub_eq_zero] at h; subst h; rfl
      right_inv := by rintro (⟨i, j⟩ | j | i | i) <;> rfl }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_zmod]
  ring

/-- For $n \ge 3$, the exterior degree of `DihedralGroup (2 ^ (n - 1))` equals
$(2^{n-1} + 3) / 2^{n+1}$. -/
theorem exteriorDegree_dihedralGroup {n : ℕ} (hn : 3 ≤ n) :
    exteriorDegree (DihedralGroup (2 ^ (n - 1))) =
      ((2 ^ (n - 1) + 3 : ℕ) : ℚ) / (2 ^ (n + 1) : ℚ) := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have heq : { p : DihedralGroup (2 ^ (n - 1)) × DihedralGroup (2 ^ (n - 1)) //
        wedge p.1 p.2 = 1 } ≃
      { p : DihedralGroup (2 ^ (n - 1)) × DihedralGroup (2 ^ (n - 1)) //
        dihedralDiffHom p.1 p.2 = 1 } :=
    Equiv.subtypeEquivRight fun p ↦ by
      rw [wedge_eq_one_dihedral_iff hn]; refine ⟨fun ⟨_, hd⟩ ↦ hd, fun hd ↦ ⟨?_, hd⟩⟩
      rcases p with ⟨i | i, j | j⟩
      · rw [commute_iff_eq, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
      · simp only [dihedralDiffHom_r_sr, ofAdd_eq_one] at hd
        rw [hd, ← DihedralGroup.one_def]; exact Commute.one_left _
      · simp only [dihedralDiffHom_sr_r, ofAdd_eq_one, neg_eq_zero] at hd
        rw [hd, ← DihedralGroup.one_def]; exact Commute.one_right _
      · simp only [dihedralDiffHom_sr_sr, ofAdd_eq_one, sub_eq_zero] at hd; rw [hd]
  rw [exteriorDegree_def, Nat.card_congr heq, natCard_wedge_dihedral, DihedralGroup.nat_card]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + m - 1 = m + 2 by omega, show 3 + m + 1 = m + 4 by omega]
  push_cast; have hne : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero; field_simp; ring

/-- The exterior degree of `DihedralGroup 4` ($D_8$) equals $7 / 16$. -/
theorem exteriorDegree_dihedralGroup_four : exteriorDegree (DihedralGroup 4) = 7 / 16 := by
  have h := exteriorDegree_dihedralGroup (n := 3) (le_refl 3); norm_num at h; exact h

/-- For $n \ge 3$, the commutativity degree of `DihedralGroup (2 ^ (n - 1))` equals
$(2^{n-2} + 3) / 2^n$. -/
theorem commProb_dihedralGroup {n : ℕ} (hn : 3 ≤ n) :
    commProb (DihedralGroup (2 ^ (n - 1))) =
      ((2 ^ (n - 2) + 3 : ℕ) : ℚ) / (2 ^ n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm : 2 ^ (1 + m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsplit : 2 ^ (3 + m - 1) = 2 * 2 ^ (1 + m) := by
    rw [show 3 + m - 1 = (1 + m) + 1 by omega, pow_succ']
  rw [commProb_def, hsplit, DihedralGroup.card_commute_even hm, DihedralGroup.nat_card,
    show 3 + m - 2 = 1 + m by omega, show 3 + m = (1 + m) + 2 by omega]
  push_cast; have hne : (2 : ℚ) ^ (1 + m) ≠ 0 := pow_ne_zero _ two_ne_zero; field_simp; ring

/-- `DihedralGroup 4` ($D_8$) is not right unidegree:
$d^\wedge(D_8) = 7/16 \neq 5/8 = d(D_8)$. -/
theorem exteriorDegree_dihedralGroup_four_ne_commProb :
    exteriorDegree (DihedralGroup 4) ≠ commProb (DihedralGroup 4) := by
  rw [exteriorDegree_dihedralGroup_four, DihedralGroup.commProb_four]; norm_num

/-- For every $n \ge 3$, $d^\wedge(D_{2^n}) \neq d(D_{2^n})$. -/
theorem exteriorDegree_dihedralGroup_ne_commProb {n : ℕ} (hn : 3 ≤ n) :
    exteriorDegree (DihedralGroup (2 ^ (n - 1))) ≠
      commProb (DihedralGroup (2 ^ (n - 1))) := by
  rw [exteriorDegree_dihedralGroup hn, commProb_dihedralGroup hn]; intro heq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + m - 1 = m + 2 by omega, show 3 + m - 2 = m + 1 by omega,
    show 3 + m + 1 = m + 4 by omega, show 3 + m = m + 3 by omega,
    div_eq_div_iff (by positivity) (by positivity), pow_succ (2 : ℚ) (m + 3)] at heq
  have h : ((2 ^ (m + 2) + 3 : ℕ) : ℚ) = 2 * ((2 ^ (m + 1) + 3 : ℕ) : ℚ) :=
    mul_right_cancel₀ (pow_ne_zero (m + 3) two_ne_zero) (by linear_combination heq)
  push_cast at h; rw [pow_succ'] at h; linarith

end Dihedral

/-! ### 3. Generalized Quaternion Groups $Q_{2^n}$ ($n \ge 3$) -/

section Quaternion

/-- Explicit crossed-bilinear map on `QuaternionGroup m` (for $m = 2\alpha$ even) into
`Multiplicative (ZMod (2 * m))`. -/
def quatDiffHom {m : ℕ} (α : ℕ) :
    QuaternionGroup m → QuaternionGroup m → Multiplicative (ZMod (2 * m))
  | .a _, .a _ => 1
  | .a i₁, .xa _ => Multiplicative.ofAdd i₁
  | .xa _, .a i₂ => Multiplicative.ofAdd (-i₂)
  | .xa i₁, .xa i₂ => Multiplicative.ofAdd (i₂ - i₁ + (α : ZMod (2 * m)))

/-- Definitional unfolding of `quatDiffHom`. -/
theorem quatDiffHom_def {m : ℕ} (α : ℕ) (g h : QuaternionGroup m) :
    quatDiffHom α g h = match g, h with
      | .a _, .a _ => 1 | .a i₁, .xa _ => Multiplicative.ofAdd i₁
      | .xa _, .a i₂ => Multiplicative.ofAdd (-i₂)
      | .xa i₁, .xa i₂ => Multiplicative.ofAdd (i₂ - i₁ + (α : ZMod (2 * m))) := by rfl

@[simp] theorem quatDiffHom_a_a {m : ℕ} (α : ℕ) (i₁ i₂ : ZMod (2 * m)) :
    quatDiffHom α (.a i₁ : QuaternionGroup m) (.a i₂) = 1 := by rfl
@[simp] theorem quatDiffHom_a_xa {m : ℕ} (α : ℕ) (i₁ i₂ : ZMod (2 * m)) :
    quatDiffHom α (.a i₁ : QuaternionGroup m) (.xa i₂) = Multiplicative.ofAdd i₁ := by rfl
@[simp] theorem quatDiffHom_xa_a {m : ℕ} (α : ℕ) (i₁ i₂ : ZMod (2 * m)) :
    quatDiffHom α (.xa i₁ : QuaternionGroup m) (.a i₂) = Multiplicative.ofAdd (-i₂) := by rfl
@[simp] theorem quatDiffHom_xa_xa {m : ℕ} (α : ℕ) (i₁ i₂ : ZMod (2 * m)) :
    quatDiffHom α (.xa i₁ : QuaternionGroup m) (.xa i₂) =
      Multiplicative.ofAdd (i₂ - i₁ + (α : ZMod (2 * m))) := by rfl

private lemma inv_a_quat {m : ℕ} (i : ZMod (2 * m)) :
    (QuaternionGroup.a i : QuaternionGroup m)⁻¹ = QuaternionGroup.a (-i) :=
  inv_eq_of_mul_eq_one_right (by rw [QuaternionGroup.a_mul_a, add_neg_cancel,
    QuaternionGroup.a_zero])

private lemma inv_xa_quat {m : ℕ} (i : ZMod (2 * m)) :
    (QuaternionGroup.xa i : QuaternionGroup m)⁻¹ =
      QuaternionGroup.xa ((m : ZMod (2 * m)) + i) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [QuaternionGroup.xa_mul_xa, show (m : ZMod (2 * m)) + ((m : ZMod (2 * m)) + i) - i =
    (2 * m : ℕ) by push_cast; ring, ZMod.natCast_self, QuaternionGroup.a_zero]

private lemma a_one_pow_quat {m : ℕ} (k : ℕ) :
    (QuaternionGroup.a (1 : ZMod (2 * m)) : QuaternionGroup m) ^ k =
      QuaternionGroup.a (k : ZMod (2 * m)) := by
  induction k with
  | zero => rw [pow_zero, QuaternionGroup.one_def, Nat.cast_zero]
  | succ k ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_succ]

private lemma a_one_zpow_quat {m : ℕ} (k : ℤ) :
    (QuaternionGroup.a (1 : ZMod (2 * m)) : QuaternionGroup m) ^ k =
      QuaternionGroup.a (k : ZMod (2 * m)) := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, a_one_pow_quat, Int.cast_natCast]
  | negSucc n => simp only [zpow_negSucc, a_one_pow_quat, inv_a_quat]; congr 1; push_cast; ring

private lemma xa_zero_conj_a {m : ℕ} (i : ZMod (2 * m)) :
    (QuaternionGroup.xa (0 : ZMod (2 * m)) : QuaternionGroup m) *
      QuaternionGroup.a i * (QuaternionGroup.xa 0)⁻¹ = QuaternionGroup.a (-i) := by
  have h2m : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  rw [QuaternionGroup.xa_mul_a, inv_xa_quat, QuaternionGroup.xa_mul_xa]
  congr 1; simp only [add_zero, zero_add]; rw [h2m, zero_sub]

/-- Whenever $m = 2\alpha$, `quatDiffHom α` is a crossed-bilinear map on `QuaternionGroup m`. -/
theorem isCrossedBilinear_quatDiffHom {m α : ℕ} (hm : m = 2 * α) :
    IsCrossedBilinear (quatDiffHom (m := m) α) := by
  subst hm
  have h4α : (4 : ZMod (2 * (2 * α))) * (α : ZMod (2 * (2 * α))) = 0 := by
    rw [show (4 : ZMod (2 * (2 * α))) * (α : ZMod (2 * (2 * α))) =
      ((2 * (2 * α) : ℕ) : ZMod (2 * (2 * α))) by push_cast; ring, ZMod.natCast_self]
  refine isCrossedBilinear_iff.mpr ⟨fun g₁ g₂ h ↦ ?_, fun g₁ g₂ h ↦ ?_⟩ <;>
    · rcases g₁ with i₁ | i₁ <;> rcases g₂ with i₂ | i₂ <;> rcases h with i₃ | i₃ <;>
        simp only [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
          QuaternionGroup.xa_mul_xa, inv_a_quat, inv_xa_quat, quatDiffHom_a_a, quatDiffHom_a_xa,
          quatDiffHom_xa_a, quatDiffHom_xa_xa, mul_one, one_mul, ← ofAdd_add] <;>
        exact Multiplicative.toAdd.injective (by
          simp only [toAdd_one, toAdd_ofAdd]
          push_cast; first | ring1 | linear_combination h4α | linear_combination -h4α)

private lemma orderOf_xa_zero_quat_two :
    orderOf (QuaternionGroup.xa (0 : ZMod 4) : QuaternionGroup 2) = 2 * 2 :=
  (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hm4 ↦ by interval_cases m <;> decide⟩

/-- Automorphism of $Q_8 = \mathrm{QuaternionGroup}\ 2$ swapping `a 1` and `xa 0`. -/
noncomputable def quatEightSwapAut : QuaternionGroup 2 ≃* QuaternionGroup 2 :=
  QuaternionGroup.liftMulEquiv
    (c := QuaternionGroup.xa (0 : ZMod 4)) (x := QuaternionGroup.a (1 : ZMod 4))
    orderOf_xa_zero_quat_two (by decide) (by decide)
    (fun h ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      have hk' : (QuaternionGroup.xa (0 : ZMod 4) : QuaternionGroup 2) ^ (k.natMod 4) =
          (QuaternionGroup.a 1 : QuaternionGroup 2) := by
        have hz : (QuaternionGroup.xa (0 : ZMod 4) : QuaternionGroup 2) ^ k =
            (QuaternionGroup.xa (0 : ZMod 4) : QuaternionGroup 2) ^ (k % 4) := by
          rw [zpow_eq_zpow_iff_modEq, orderOf_xa_zero_quat_two]; exact (Int.mod_modEq k 4).symm
        rw [← hk, hz, ← Int.toNat_of_nonneg (Int.emod_nonneg k (by decide)), zpow_natCast]; rfl
      have hlt : k.natMod 4 < 4 := Int.natMod_lt (by decide)
      generalize k.natMod 4 = r at hk' hlt; interval_cases r <;> revert hk' <;> decide)
    (by
      rw [Subgroup.eq_top_iff']; intro g
      let S := Subgroup.closure
        ({QuaternionGroup.xa (0 : ZMod 4), QuaternionGroup.a 1} : Set (QuaternionGroup 2))
      have hxa0 : QuaternionGroup.xa (0 : ZMod 4) ∈ S := Subgroup.subset_closure (by simp)
      have ha1 : QuaternionGroup.a (1 : ZMod 4) ∈ S := Subgroup.subset_closure (by simp)
      rcases g with i | i
      · rw [← ZMod.natCast_zmod_val i, ← a_one_pow_quat]; exact pow_mem ha1 i.val
      · rw [← ZMod.natCast_zmod_val i, ← zero_add (i.val : ZMod 4),
          ← QuaternionGroup.xa_mul_a, ← a_one_pow_quat]
        exact mul_mem hxa0 (pow_mem ha1 i.val))

/-- Action of `quatEightSwapAut` on `a 1`. -/
@[simp] theorem quatEightSwapAut_a_one :
    quatEightSwapAut (QuaternionGroup.a (1 : ZMod 4)) = QuaternionGroup.xa 0 := by
  rw [quatEightSwapAut, QuaternionGroup.liftMulEquiv_apply, QuaternionGroup.liftHom_a_one]

/-- Action of `quatEightSwapAut` on `xa 0`. -/
@[simp] theorem quatEightSwapAut_xa_zero :
    quatEightSwapAut (QuaternionGroup.xa (0 : ZMod 4)) = QuaternionGroup.a 1 := by
  rw [quatEightSwapAut, QuaternionGroup.liftMulEquiv_apply, QuaternionGroup.liftHom_xa_zero]

private lemma quat_a_two_tprod_ne_one_of_odd {j : ZMod 4} (hj : j = 1 ∨ j = 3) :
    tprod (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) (QuaternionGroup.a j) ≠ 1 := by
  intro ht
  have ha2 : quatEightSwapAut (QuaternionGroup.a (2 : ZMod 4)) = QuaternionGroup.a 2 := by
    rw [show (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) = (QuaternionGroup.a 1) ^ 2 by
      decide, map_pow, quatEightSwapAut_a_one]; decide
  have h1 := congrArg ((lift (quatDiffHom (m := 2) 1) (isCrossedBilinear_quatDiffHom rfl)).comp
    (NonabelianTensorSquare.map quatEightSwapAut.toMonoidHom)) ht
  simp only [MonoidHom.comp_apply, map_tprod, MulEquiv.coe_toMonoidHom, ha2, map_one] at h1
  rcases hj with rfl | rfl
  · rw [quatEightSwapAut_a_one, lift_tprod, quatDiffHom_a_xa] at h1; revert h1; decide
  · have ha3 : quatEightSwapAut (QuaternionGroup.a (3 : ZMod 4)) = QuaternionGroup.xa 2 := by
      rw [show (QuaternionGroup.a (3 : ZMod 4) : QuaternionGroup 2) = (QuaternionGroup.a 1) ^ 3 by
        decide, map_pow, quatEightSwapAut_a_one]; decide
    rw [ha3, lift_tprod, quatDiffHom_a_xa] at h1; revert h1; decide

private lemma quat_xa_xa_tprod_ne_one {m α : ℕ} (hm : m = 2 * α) (hα : α ≠ 0)
    (i j : ZMod (2 * m)) :
    tprod (QuaternionGroup.xa i : QuaternionGroup m) (QuaternionGroup.xa j) ≠ 1 := by
  intro ht
  have : NeZero (2 * m) := ⟨by omega⟩
  have h1 := congrArg (lift (quatDiffHom (m := m) α) (isCrossedBilinear_quatDiffHom hm)) ht
  rw [lift_tprod, quatDiffHom_xa_xa, map_one, ofAdd_eq_one] at h1
  have hc := congrArg NonabelianTensorSquare.commutatorHom ht
  rw [commutatorHom_tprod, map_one, commutatorElement_eq_one_iff_mul_comm,
    QuaternionGroup.xa_mul_xa, QuaternionGroup.xa_mul_xa, QuaternionGroup.a.injEq] at hc
  have hcomm : j - i = 0 ∨ j - i = (m : ZMod (2 * m)) :=
    (zmod_add_self_eq_zero_iff (by omega) (j - i)).mp (by
      calc (j - i) + (j - i) = (↑m + j - i) - (↑m + i - j) := by ring
        _ = 0 := sub_eq_zero.mpr hc)
  have hα0 : (α : ZMod (2 * m)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]; intro hd
    have hle := Nat.le_of_dvd (by omega) hd; omega
  have h3α0 : (3 * α : ℕ) % (2 * m) ≠ 0 := by
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases hcomm with hji | hji
  · rw [hji, zero_add] at h1; exact hα0 h1
  · have h1' : (m : ZMod (2 * m)) + α = 0 := by rw [← hji]; exact h1
    have h3 : ((3 * α : ℕ) : ZMod (2 * m)) = 0 := by
      rw [show 3 * α = m + α by omega, Nat.cast_add]; exact h1'
    exact h3α0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h3))

/-- Exact characterization of vanishing pure tensors $x \otimes y = 1$ in
$Q_8 = \mathrm{QuaternionGroup}\ 2$. -/
theorem tprod_eq_one_quaternion_two_iff (x y : QuaternionGroup 2) :
    tprod x y = 1 ↔ x = 1 ∨ y = 1 ∨ (x = QuaternionGroup.a 2 ∧ y = QuaternionGroup.a 2) := by
  constructor
  · intro ht
    have hdiff {u v : QuaternionGroup 2} (huv : tprod u v = 1) :
        quatDiffHom (m := 2) 1 u v = 1 := by
      simpa using congrArg (lift (quatDiffHom (m := 2) 1)
        (isCrossedBilinear_quatDiffHom rfl)) huv
    have htwo {k : ZMod 4} (hk : tprod (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2)
        (QuaternionGroup.a k) = 1) : (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) = 1 ∨
          (QuaternionGroup.a k : QuaternionGroup 2) = 1 ∨
          (QuaternionGroup.a 2 = (QuaternionGroup.a 2 : QuaternionGroup 2) ∧
            QuaternionGroup.a k = (QuaternionGroup.a 2 : QuaternionGroup 2)) := by
      fin_cases k
      · right; left; rfl
      · exact absurd hk (quat_a_two_tprod_ne_one_of_odd (Or.inl rfl))
      · right; right; exact ⟨rfl, rfl⟩
      · exact absurd hk (quat_a_two_tprod_ne_one_of_odd (Or.inr rfl))
    rcases x with i | i <;> rcases y with j | j
    · rcases eq_one_or_eq_one_of_abProdBilin
          (QuaternionGroup.evenAbelianizationHom (n := 2) even_two) ht with h | h <;>
        rw [QuaternionGroup.evenAbelianizationHom_a, Prod.mk_eq_one, ofAdd_eq_one] at h
      · have hd := (zmod_castHom_two_eq_zero_iff (n := 4) (by decide) i).mp h.1
        fin_cases i
        · exact Or.inl rfl
        · exfalso; revert hd; decide
        · exact htwo ht
        · exfalso; revert hd; decide
      · have hd := (zmod_castHom_two_eq_zero_iff (n := 4) (by decide) j).mp h.1
        fin_cases j
        · exact Or.inr (Or.inl rfl)
        · exfalso; revert hd; decide
        · rcases htwo ((tprod_eq_one_iff_swap _ _).mp ht) with h1 | h1 | ⟨_, h1⟩
          · exfalso; revert h1; decide
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, rfl⟩)
        · exfalso; revert hd; decide
    · have h1 := hdiff ht; simp only [quatDiffHom_a_xa, ofAdd_eq_one] at h1
      left; rw [h1]; rfl
    · have h1 := hdiff ht; simp only [quatDiffHom_xa_a, ofAdd_eq_one, neg_eq_zero] at h1
      right; left; rw [h1]; rfl
    · exact absurd ht (quat_xa_xa_tprod_ne_one rfl one_ne_zero i j)
  · rintro (rfl | rfl | ⟨rfl, rfl⟩)
    · exact tprod_one_left y
    · exact tprod_one_right x
    · exact tprod_self_mem_commutator_eq_one
        (QuaternionGroup.commutator_eq_zpowers_a_two 2 ▸ Subgroup.mem_zpowers _)

/-- The tensor center of $Q_8 = \mathrm{QuaternionGroup}\ 2$ is trivial. -/
theorem tensorCenter_quaternionGroup_two : tensorCenter (QuaternionGroup 2) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; intro g hg; rw [mem_tensorCenter_iff] at hg
  rcases (tprod_eq_one_quaternion_two_iff g (QuaternionGroup.a 1)).mp
      (hg (QuaternionGroup.a 1)) with rfl | h | ⟨rfl, h⟩ <;> [rfl; skip; skip] <;>
    (exfalso; revert h; decide)

/-- The tensor degree of $Q_8 = \mathrm{QuaternionGroup}\ 2$ equals $1 / 4$. -/
theorem tensorDegree_quaternionGroup_two : tensorDegree (QuaternionGroup 2) = 1 / 4 := by
  have heq := Equiv.subtypeEquivRight fun p : QuaternionGroup 2 × QuaternionGroup 2 ↦
    tprod_eq_one_quaternion_two_iff p.1 p.2
  have hcard : Nat.card { p : QuaternionGroup 2 × QuaternionGroup 2 //
      p.1 = 1 ∨ p.2 = 1 ∨ (p.1 = QuaternionGroup.a 2 ∧ p.2 = QuaternionGroup.a 2) } = 16 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [tensorDegree_def, Nat.card_congr heq, hcard, QuaternionGroup.nat_card]; norm_num

private lemma tprod_a_one_a_one_sq_of_four_dvd {m : ℕ} (hm4 : 4 ∣ m) (hm0 : m ≠ 0) :
    (tprod (QuaternionGroup.a (1 : ZMod (2 * m)) : QuaternionGroup m)
      (QuaternionGroup.a 1)) ^ 2 = 1 := by
  have hcomm := mul_comm_tensor_of_commutator_eq_zpowers
    (QuaternionGroup.commutator_eq_zpowers_a_two m)
  have hlhs : tprod ((QuaternionGroup.xa (0 : ZMod (2 * m)) : QuaternionGroup m) *
      QuaternionGroup.xa 0) (QuaternionGroup.a 1) =
      (tprod (QuaternionGroup.a 1) (QuaternionGroup.a 1)) ^ m := by
    rw [← sq, QuaternionGroup.xa_sq, ← a_one_pow_quat]
    nth_rw 2 [← pow_one (QuaternionGroup.a (1 : ZMod (2 * m)) : QuaternionGroup m)]
    rw [tprod_pow_pow_of_commute (Commute.refl _), mul_one]
  have hrhs : tprod ((QuaternionGroup.xa (0 : ZMod (2 * m)) : QuaternionGroup m) *
      QuaternionGroup.xa 0) (QuaternionGroup.a 1) =
      (tprod (QuaternionGroup.a 1) (QuaternionGroup.a 1)) ^ (-2 : ℤ) := by
    rw [tprod_mul_left, mul_inv_cancel_right, xa_zero_conj_a, ← inv_a_quat, tprod_inv_right,
      show (QuaternionGroup.a (1 : ZMod (2 * m)) : QuaternionGroup m)⁻¹ *
        QuaternionGroup.xa 0 * QuaternionGroup.a 1 = QuaternionGroup.xa 0 * QuaternionGroup.a 2 by
          rw [inv_a_quat, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
            QuaternionGroup.xa_mul_a]; congr 1; ring,
      tprod_mul_left, xa_zero_conj_a, xa_zero_conj_a,
      show (QuaternionGroup.a (-2 : ZMod (2 * m)) : QuaternionGroup m) =
        (QuaternionGroup.a 1) ^ (-2 : ℤ) by rw [a_one_zpow_quat]; congr 1; push_cast; ring,
      show (QuaternionGroup.a (-1 : ZMod (2 * m)) : QuaternionGroup m) =
        (QuaternionGroup.a 1) ^ (-1 : ℤ) by rw [a_one_zpow_quat]; congr 1; push_cast; ring,
      tprod_zpow_zpow_of_commute (Commute.refl _), show (-2 : ℤ) * -1 = 2 by decide, zpow_ofNat,
      mul_inv_rev, hcomm (tprod (QuaternionGroup.xa 0) (QuaternionGroup.a 1))⁻¹,
      mul_assoc, inv_mul_cancel, mul_one, ← zpow_ofNat _ 2, ← zpow_neg]
  let t := tprod (QuaternionGroup.a (1 : ZMod (2 * m)) : QuaternionGroup m) (QuaternionGroup.a 1)
  have hm2 : t ^ (m + 2) = 1 := by
    have hm_neg : t ^ (m : ℤ) = t ^ (-2 : ℤ) := hlhs.symm.trans hrhs
    rw [← zpow_natCast t (m + 2), Nat.cast_add, zpow_add, hm_neg, ← zpow_add]; norm_num
  have h2m : t ^ (2 * m) = 1 := by
    have ha2m : (QuaternionGroup.a (1 : ZMod (2 * m)) : QuaternionGroup m) ^ (2 * m) = 1 := by
      rw [a_one_pow_quat, ZMod.natCast_self, QuaternionGroup.a_zero]
    have htp := tprod_pow_pow_of_commute
      (Commute.refl (QuaternionGroup.a (1 : ZMod (2 * m)) : QuaternionGroup m)) (2 * m) 1
    rw [ha2m, pow_one, tprod_one_left, mul_one] at htp; exact htp.symm
  have hdvd : orderOf t ∣ Nat.gcd (m + 2) (2 * m) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm2) (orderOf_dvd_of_pow_eq_one h2m)
  have hgcd : Nat.gcd (m + 2) (2 * m) = 2 := by
    obtain ⟨k, rfl⟩ := hm4
    have h1 : 2 ∣ Nat.gcd (4 * k + 2) (2 * (4 * k)) := Nat.dvd_gcd (by omega) (by omega)
    have h2 : Nat.gcd (4 * k + 2) (2 * (4 * k)) ∣ 4 := by
      have hd := Nat.dvd_sub ((Nat.gcd_dvd_left (4 * k + 2) (2 * (4 * k))).mul_left 2)
        (Nat.gcd_dvd_right (4 * k + 2) (2 * (4 * k)))
      rwa [show 2 * (4 * k + 2) - 2 * (4 * k) = 4 by omega] at hd
    have h4 : ¬ 4 ∣ Nat.gcd (4 * k + 2) (2 * (4 * k)) := fun hd4 ↦ by
      have h4d := hd4.trans (Nat.gcd_dvd_left _ _); omega
    have hle := Nat.le_of_dvd (by decide) h2
    have h1le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) h1
    interval_cases g : Nat.gcd (4 * k + 2) (2 * (4 * k)) <;> omega
  rw [hgcd] at hdvd; exact orderOf_dvd_iff_pow_eq_one.mp hdvd

private lemma tprod_eq_one_quaternion_of_four_dvd {m α : ℕ} (hm : m = 2 * α) (hm4 : 4 ∣ m)
    (hm0 : m ≠ 0) (x y : QuaternionGroup m) :
    tprod x y = 1 ↔ match x, y with
      | .a i, .a j => 2 ∣ i.val ∨ 2 ∣ j.val | .a i, .xa _ => i = 0
      | .xa _, .a j => j = 0 | .xa _, .xa _ => False := by
  have heven : Even m := hm ▸ even_two_mul α
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero hm0⟩
  have hα : α ≠ 0 := by omega
  have hsq := tprod_a_one_a_one_sq_of_four_dvd hm4 hm0
  have hdiff {u v : QuaternionGroup m} (huv : tprod u v = 1) : quatDiffHom α u v = 1 := by
    simpa using congrArg (lift (quatDiffHom (m := m) α) (isCrossedBilinear_quatDiffHom hm)) huv
  rcases x with i | i <;> rcases y with j | j
  · refine ⟨fun ht ↦ ?_, ?_⟩
    · rcases eq_one_or_eq_one_of_abProdBilin
          (QuaternionGroup.evenAbelianizationHom heven) ht with h | h <;> [left; right] <;>
      · simp only [QuaternionGroup.evenAbelianizationHom_a, Prod.mk_eq_one, ofAdd_eq_one] at h
        exact (zmod_castHom_two_eq_zero_iff (dvd_mul_right 2 m) _).mp h.1
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩) <;>
        rw [← ZMod.natCast_zmod_val i, ← ZMod.natCast_zmod_val j, ← a_one_pow_quat,
          ← a_one_pow_quat, tprod_pow_pow_of_commute (Commute.refl _), hk] <;>
        [rw [mul_assoc, pow_mul, hsq, one_pow]; rw [mul_left_comm, pow_mul, hsq, one_pow]]
  · exact ⟨fun ht ↦ by simpa using hdiff ht,
      fun h ↦ by rw [h, ← QuaternionGroup.one_def, tprod_one_left]⟩
  · exact ⟨fun ht ↦ by simpa using hdiff ht,
      fun h ↦ by rw [h, ← QuaternionGroup.one_def, tprod_one_right]⟩
  · exact ⟨fun ht ↦ absurd ht (quat_xa_xa_tprod_ne_one hm hα i j), False.elim⟩

/-- Exact characterization of vanishing pure tensors $x \otimes y = 1$ in
`QuaternionGroup (2 ^ (n - 2))` for $n > 3$. -/
theorem tprod_eq_one_quaternion_iff {n : ℕ} (hn : 3 < n)
    (x y : QuaternionGroup (2 ^ (n - 2))) :
    tprod x y = 1 ↔ match x, y with
      | .a i, .a j => 2 ∣ i.val ∨ 2 ∣ j.val | .a i, .xa _ => i = 0
      | .xa _, .a j => j = 0 | .xa _, .xa _ => False := by
  have hm : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  have hm4 : 4 ∣ 2 ^ (n - 2) := by
    rw [show n - 2 = (n - 4) + 2 by omega, pow_add]; exact dvd_mul_left 4 _
  rcases x with i | i <;> rcases y with j | j <;>
    exact tprod_eq_one_quaternion_of_four_dvd hm hm4 (pow_ne_zero _ two_ne_zero) _ _

private def quatSumEquiv (m : ℕ) : QuaternionGroup m ≃ ZMod (2 * m) ⊕ ZMod (2 * m) where
  toFun | .a i => .inl i | .xa i => .inr i
  invFun | .inl i => .a i | .inr i => .xa i
  left_inv g := by cases g <;> rfl
  right_inv x := by cases x <;> rfl

/-- For $n > 3$, the tensor degree of `QuaternionGroup (2 ^ (n - 2))` equals
$(2^{n-3} + 2^{n-4} + 1) / 2^n$. -/
theorem tensorDegree_quaternionGroup {n : ℕ} (hn : 3 < n) :
    tensorDegree (QuaternionGroup (2 ^ (n - 2))) =
      ((2 ^ (n - 3) + 2 ^ (n - 4) + 1 : ℕ) : ℚ) / (2 ^ n : ℚ) := by
  let m := 2 ^ (n - 2)
  have hm0 : m ≠ 0 := pow_ne_zero _ two_ne_zero
  let heq : { p : QuaternionGroup m × QuaternionGroup m // tprod p.1 p.2 = 1 } ≃
      { p : (ZMod (2 * m) ⊕ ZMod (2 * m)) × (ZMod (2 * m) ⊕ ZMod (2 * m)) //
        parityTprodCond (2 * m) p } :=
    Equiv.subtypeEquiv (Equiv.prodCongr (quatSumEquiv m) (quatSumEquiv m))
      (fun ⟨x, y⟩ ↦ by rw [tprod_eq_one_quaternion_iff hn]; cases x <;> cases y <;> rfl)
  rw [tensorDegree_def, Nat.card_congr heq, natCard_parityTprodCond hm0, QuaternionGroup.nat_card]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n from hn)
  rw [show m = 2 ^ (4 + k - 2) from rfl, show 4 + k - 2 = k + 2 by omega,
    show 4 + k - 3 = k + 1 by omega, show 4 + k - 4 = k by omega, show 4 + k = k + 4 by omega]
  push_cast; have hne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero; field_simp; ring

private lemma wedge_a_a_eq_one {m : ℕ} [NeZero m] (i j : ZMod (2 * m)) :
    wedge (QuaternionGroup.a i : QuaternionGroup m) (QuaternionGroup.a j) = 1 := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have h := congrArg toExteriorSquare
    (tprod_pow_pow_of_commute (Commute.refl (QuaternionGroup.a (1 : ZMod (2 * m)) :
      QuaternionGroup m)) i.val j.val)
  rwa [a_one_pow_quat, a_one_pow_quat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    toExteriorSquare_tprod, map_pow, toExteriorSquare_tprod, wedge_self, one_pow] at h

private lemma wedge_a_m_xa_eq_one {m : ℕ} [NeZero m] (j : ZMod (2 * m)) :
    wedge (QuaternionGroup.a (m : ZMod (2 * m)) : QuaternionGroup m) (QuaternionGroup.xa j) =
      1 := by
  have hx0sq : wedge (QuaternionGroup.a (m : ZMod (2 * m)) : QuaternionGroup m)
      (QuaternionGroup.xa 0) = 1 := by
    rw [← QuaternionGroup.xa_sq 0, sq, wedge_mul_left, mul_inv_cancel_right, wedge_self, mul_one]
  have hconj1 : (QuaternionGroup.xa (0 : ZMod (2 * m)) : QuaternionGroup m) *
      QuaternionGroup.a m * (QuaternionGroup.xa 0)⁻¹ = QuaternionGroup.a m := by
    rw [xa_zero_conj_a]; congr 1
    exact neg_eq_iff_add_eq_zero.mpr (by rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self])
  rw [show (QuaternionGroup.xa j : QuaternionGroup m) = QuaternionGroup.xa 0 * QuaternionGroup.a j
      by rw [QuaternionGroup.xa_mul_a, zero_add],
    wedge_mul_right, hconj1, xa_zero_conj_a, hx0sq, wedge_a_a_eq_one, mul_one]

/-- Every commuting pair in `QuaternionGroup (2 ^ (n - 2))` ($n \ge 3$) has trivial exterior
product $x \wedge y = 1$. -/
theorem wedge_eq_one_of_commute_quaternion {n : ℕ} (_hn : 3 ≤ n)
    {x y : QuaternionGroup (2 ^ (n - 2))} (hc : Commute x y) : wedge x y = 1 := by
  let m := 2 ^ (n - 2)
  have hm0 : m ≠ 0 := pow_ne_zero _ two_ne_zero
  have : NeZero m := ⟨hm0⟩
  have h2m : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  rcases x with i | i <;> rcases y with j | j
  · exact wedge_a_a_eq_one i j
  · rw [Commute, SemiconjBy, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
      QuaternionGroup.xa.injEq] at hc
    rcases (zmod_add_self_eq_zero_iff hm0 i).mp (by linear_combination hc.symm) with rfl | rfl
    · rw [← QuaternionGroup.one_def, wedge_one_left]
    · exact wedge_a_m_xa_eq_one j
  · rw [Commute, SemiconjBy, QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa,
      QuaternionGroup.xa.injEq] at hc
    rw [wedge_swap]
    rcases (zmod_add_self_eq_zero_iff hm0 j).mp (by linear_combination hc) with rfl | rfl
    · rw [← QuaternionGroup.one_def, wedge_one_left, inv_one]
    · rw [wedge_a_m_xa_eq_one i, inv_one]
  · rw [Commute, SemiconjBy, QuaternionGroup.xa_mul_xa, QuaternionGroup.xa_mul_xa,
      QuaternionGroup.a.injEq] at hc
    have hdiff : (m : ZMod (2 * m)) + j - i = (m : ZMod (2 * m)) + i - j := hc
    rcases (zmod_add_self_eq_zero_iff hm0 (j - i)).mp (by linear_combination hdiff) with h | h
    · rw [sub_eq_zero.mp h, wedge_self]
    · have hj : j = i - (m : ZMod (2 * m)) := by linear_combination h + h2m
      have hxj : (QuaternionGroup.xa j : QuaternionGroup m) =
          QuaternionGroup.a (m : ZMod (2 * m)) * QuaternionGroup.xa i := by
        rw [QuaternionGroup.a_mul_xa, hj]
      have hconj : (QuaternionGroup.a (m : ZMod (2 * m)) : QuaternionGroup m) *
          QuaternionGroup.xa i * (QuaternionGroup.a m)⁻¹ = QuaternionGroup.xa i := by
        rw [inv_a_quat, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
        congr 1; linear_combination -h2m
      rw [hxj, wedge_mul_right, hconj, wedge_self, mul_one, wedge_swap, wedge_a_m_xa_eq_one,
        inv_one]

/-- For $n \ge 3$, `QuaternionGroup (2 ^ (n - 2))` is right unidegree:
$d^\wedge(Q_{2^n}) = d(Q_{2^n})$. -/
theorem exteriorDegree_quaternionGroup_eq_commProb {n : ℕ} (hn : 3 ≤ n) :
    exteriorDegree (QuaternionGroup (2 ^ (n - 2))) =
      commProb (QuaternionGroup (2 ^ (n - 2))) := by
  have heq : { p : QuaternionGroup (2 ^ (n - 2)) × QuaternionGroup (2 ^ (n - 2)) //
        wedge p.1 p.2 = 1 } ≃
      { p : QuaternionGroup (2 ^ (n - 2)) × QuaternionGroup (2 ^ (n - 2)) //
        Commute p.1 p.2 } :=
    Equiv.subtypeEquivRight fun p ↦
      ⟨fun hw ↦ commutatorElement_eq_one_iff_mul_comm.mp
        (by rw [← NonabelianExteriorSquare.commutatorHom_wedge, hw, map_one]),
       fun hc ↦ wedge_eq_one_of_commute_quaternion hn hc⟩
  rw [exteriorDegree_def, commProb_def, Nat.card_congr heq]

/-- For $n \ge 3$, the commutativity degree of `QuaternionGroup (2 ^ (n - 2))` equals
$(2^{n-2} + 3) / 2^n$. -/
theorem commProb_quaternionGroup {n : ℕ} (hn : 3 ≤ n) :
    commProb (QuaternionGroup (2 ^ (n - 2))) =
      ((2 ^ (n - 2) + 3 : ℕ) : ℚ) / (2 ^ n : ℚ) := by
  let m := 2 ^ (n - 2)
  have hm0 : m ≠ 0 := pow_ne_zero _ two_ne_zero
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero hm0⟩
  have hcomm_a_xa (i j : ZMod (2 * m)) :
      Commute (QuaternionGroup.a i : QuaternionGroup m) (QuaternionGroup.xa j) ↔
        i = 0 ∨ i = (m : ZMod (2 * m)) := by
    rw [commute_iff_eq, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
      QuaternionGroup.xa.injEq, sub_eq_iff_eq_add, add_assoc, left_eq_add]
    exact zmod_add_self_eq_zero_iff hm0 i
  have hcomm_xa_a (i j : ZMod (2 * m)) :
      Commute (QuaternionGroup.xa i : QuaternionGroup m) (QuaternionGroup.a j) ↔
        j = 0 ∨ j = (m : ZMod (2 * m)) := by rw [Commute.symm_iff]; exact hcomm_a_xa j i
  have hcomm_xa_xa (i j : ZMod (2 * m)) :
      Commute (QuaternionGroup.xa i : QuaternionGroup m) (QuaternionGroup.xa j) ↔
        j - i = 0 ∨ j - i = (m : ZMod (2 * m)) := by
    rw [commute_iff_eq, QuaternionGroup.xa_mul_xa, QuaternionGroup.xa_mul_xa,
      QuaternionGroup.a.injEq]
    have hiff : ((m : ZMod (2 * m)) + j - i = (m : ZMod (2 * m)) + i - j) ↔
        (j - i) + (j - i) = 0 :=
      ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
    rw [hiff]; exact zmod_add_self_eq_zero_iff hm0 (j - i)
  let e : { p : QuaternionGroup m × QuaternionGroup m // Commute p.1 p.2 } ≃
      (ZMod (2 * m) × ZMod (2 * m)) ⊕ (Bool × ZMod (2 * m)) ⊕
        (ZMod (2 * m) × Bool) ⊕ (ZMod (2 * m) × Bool) :=
    { toFun := fun
        | ⟨⟨.a i, .a j⟩, _⟩ => .inl (i, j)
        | ⟨⟨.a i, .xa j⟩, _⟩ => .inr (.inl (decide (i = 0), j))
        | ⟨⟨.xa i, .a j⟩, _⟩ => .inr (.inr (.inl (i, decide (j = 0))))
        | ⟨⟨.xa i, .xa j⟩, _⟩ => .inr (.inr (.inr (i, decide (j - i = 0))))
      invFun := fun
        | .inl (i, j) => ⟨⟨.a i, .a j⟩, by
            rw [commute_iff_eq, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a, add_comm]⟩
        | .inr (.inl (b, j)) => ⟨⟨.a (if b then 0 else m), .xa j⟩, by
            rw [hcomm_a_xa]; cases b <;> simp⟩
        | .inr (.inr (.inl (i, b))) => ⟨⟨.xa i, .a (if b then 0 else m)⟩, by
            rw [hcomm_xa_a]; cases b <;> simp⟩
        | .inr (.inr (.inr (i, b))) => ⟨⟨.xa i, .xa (i + if b then 0 else m)⟩, by
            rw [hcomm_xa_xa, add_sub_cancel_left]; cases b <;> simp⟩
      left_inv := by
        have hm' := zmod_half_ne_zero hm0
        rintro ⟨⟨i | i, j | j⟩, h⟩
        · rfl
        · rcases (hcomm_a_xa i j).mp h with rfl | rfl <;> simp [hm']
        · rcases (hcomm_xa_a i j).mp h with rfl | rfl <;> simp [hm']
        · rcases (hcomm_xa_xa i j).mp h with hji | hji
          · obtain rfl := sub_eq_zero.mp hji; simp
          · obtain rfl := eq_add_of_sub_eq' hji; simp [hm']
      right_inv := by
        have hm' := zmod_half_ne_zero hm0
        rintro (⟨i, j⟩ | ⟨b, j⟩ | ⟨i, b⟩ | ⟨i, b⟩) <;> [rfl; cases b; cases b; cases b] <;>
          simp [hm'] }
  have hcard : Nat.card { p : QuaternionGroup m × QuaternionGroup m // Commute p.1 p.2 } =
      4 * m * (m + 3) := by
    rw [Nat.card_congr e]; simp [Nat.card_eq_fintype_card]; ring
  rw [commProb_def, hcard, QuaternionGroup.nat_card]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show m = 2 ^ (3 + k - 2) from rfl, show 3 + k - 2 = k + 1 by omega,
    show 3 + k = k + 3 by omega]
  push_cast; have hne : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero; field_simp; ring

/-- For $n \ge 3$, the exterior degree of `QuaternionGroup (2 ^ (n - 2))` equals
$(2^{n-2} + 3) / 2^n$. -/
theorem exteriorDegree_quaternionGroup {n : ℕ} (hn : 3 ≤ n) :
    exteriorDegree (QuaternionGroup (2 ^ (n - 2))) =
      ((2 ^ (n - 2) + 3 : ℕ) : ℚ) / (2 ^ n : ℚ) := by
  rw [exteriorDegree_quaternionGroup_eq_commProb hn, commProb_quaternionGroup hn]

/-- The commutativity degree of $Q_8 = \mathrm{QuaternionGroup}\ 2$ equals $5 / 8$. -/
theorem commProb_quaternionGroup_two : commProb (QuaternionGroup 2) = 5 / 8 := by
  have h := commProb_quaternionGroup (n := 3) (le_refl 3); norm_num at h; exact h

/-- The exterior degree of $Q_8 = \mathrm{QuaternionGroup}\ 2$ equals $5 / 8$. -/
theorem exteriorDegree_quaternionGroup_two : exteriorDegree (QuaternionGroup 2) = 5 / 8 := by
  simpa using (exteriorDegree_quaternionGroup_eq_commProb (n := 3) (le_refl 3)).trans
    commProb_quaternionGroup_two

end Quaternion

/-! ### 4. Heisenberg Groups over $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime) -/

section Heisenberg

private def heisenbergProjPair (R : Type*) [Ring R] :
    TauCeti.HeisenbergGroup R →* Multiplicative R × Multiplicative R where
  toFun a := (Multiplicative.ofAdd a.x, Multiplicative.ofAdd a.y)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [← ofAdd_add, TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y]

/-- Explicit crossed-alternating map on `TauCeti.HeisenbergGroup (ZMod p)` detecting the
$(x, z)$- and $(x, y)$-pairings for odd primes $p$. -/
def heisenbergCrossedAltX {p : ℕ} (g h : TauCeti.HeisenbergGroup (ZMod p)) :
    Multiplicative (ZMod p) :=
  Multiplicative.ofAdd
    (g.x * h.z - g.z * h.x + (2 : ZMod p)⁻¹ * (g.x ^ 2 * h.y - h.x ^ 2 * g.y))

/-- Definitional unfolding of `heisenbergCrossedAltX`. -/
theorem heisenbergCrossedAltX_def {p : ℕ} (g h : TauCeti.HeisenbergGroup (ZMod p)) :
    heisenbergCrossedAltX g h = Multiplicative.ofAdd
      (g.x * h.z - g.z * h.x + (2 : ZMod p)⁻¹ * (g.x ^ 2 * h.y - h.x ^ 2 * g.y)) := by rfl

private def heisenbergRotHom (R : Type*) [CommRing R] :
    TauCeti.HeisenbergGroup R →* TauCeti.HeisenbergGroup R where
  toFun a := ⟨-a.y, a.x, a.z - a.x * a.y⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp <;> ring

private lemma heisenbergRotHom_apply {R : Type*} [CommRing R] (a : TauCeti.HeisenbergGroup R) :
    heisenbergRotHom R a = ⟨-a.y, a.x, a.z - a.x * a.y⟩ := rfl

/-- Second explicit crossed-alternating map on `TauCeti.HeisenbergGroup (ZMod p)`, obtained by
pulling back `heisenbergCrossedAltX` along $(x, y, z) \mapsto (-y, x, z - xy)$. -/
def heisenbergCrossedAltY {p : ℕ} (g h : TauCeti.HeisenbergGroup (ZMod p)) :
    Multiplicative (ZMod p) :=
  heisenbergCrossedAltX (heisenbergRotHom (ZMod p) g) (heisenbergRotHom (ZMod p) h)

/-- Definitional unfolding of `heisenbergCrossedAltY`. -/
theorem heisenbergCrossedAltY_def {p : ℕ} (g h : TauCeti.HeisenbergGroup (ZMod p)) :
    heisenbergCrossedAltY g h = heisenbergCrossedAltX
      ⟨-g.y, g.x, g.z - g.x * g.y⟩ ⟨-h.y, h.x, h.z - h.x * h.y⟩ := by rfl

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h0))

private lemma heisenbergCrossedAltX_swap {p : ℕ} (g h : TauCeti.HeisenbergGroup (ZMod p)) :
    heisenbergCrossedAltX h g = (heisenbergCrossedAltX g h)⁻¹ := by
  simp only [heisenbergCrossedAltX, ← ofAdd_neg]; exact congrArg Multiplicative.ofAdd (by ring)

/-- For an odd prime $p$, `heisenbergCrossedAltX` is crossed-alternating on
`TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem isCrossedAlternating_heisenbergCrossedAltX {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsCrossedAlternating (heisenbergCrossedAltX (p := p)) := by
  have h2inv : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hp2)
  have hleft : ∀ g₁ g₂ h : TauCeti.HeisenbergGroup (ZMod p),
      heisenbergCrossedAltX (g₁ * g₂) h = heisenbergCrossedAltX (g₁ * g₂ * g₁⁻¹)
        (g₁ * h * g₁⁻¹) * heisenbergCrossedAltX g₁ h := by
    intro g₁ g₂ h; simp only [heisenbergCrossedAltX, ← ofAdd_add]; congr 1
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.inv_x,
      TauCeti.HeisenbergGroup.inv_y, TauCeti.HeisenbergGroup.inv_z]
    linear_combination (g₁.x * g₂.x * h.y) * h2inv
  refine isCrossedAlternating_iff.mpr ⟨hleft, fun g h₁ h₂ ↦ ?_, fun g ↦ ?_⟩
  · have h := hleft h₁ h₂ g
    rw [heisenbergCrossedAltX_swap g (h₁ * h₂),
      heisenbergCrossedAltX_swap (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹),
      heisenbergCrossedAltX_swap g h₁, ← mul_inv_rev] at h
    exact inv_inj.mp h
  · dsimp only [heisenbergCrossedAltX]
    rw [mul_comm g.z g.x, sub_self, sub_self, mul_zero, add_zero, ofAdd_zero]

/-- For an odd prime $p$, `heisenbergCrossedAltY` is crossed-alternating on
`TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem isCrossedAlternating_heisenbergCrossedAltY {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    IsCrossedAlternating (heisenbergCrossedAltY (p := p)) := by
  have hx := isCrossedAlternating_heisenbergCrossedAltX (p := p) hp2
  let φ := heisenbergRotHom (ZMod p)
  refine isCrossedAlternating_iff.mpr ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_, fun g ↦ ?_⟩
  · dsimp only [heisenbergCrossedAltY]
    rw [map_mul φ, hx.map_mul_left, map_mul φ, map_mul φ, map_inv φ, map_mul φ, map_mul φ,
      map_inv φ]
  · dsimp only [heisenbergCrossedAltY]
    rw [map_mul φ, hx.map_mul_right, map_mul φ, map_mul φ, map_inv φ, map_mul φ, map_mul φ,
      map_inv φ]
  · exact hx.map_self _

private lemma heisenberg_tprod_zAxis_zAxis {p : ℕ} [NeZero p]
    {g h : TauCeti.HeisenbergGroup (ZMod p)}
    (hg : g ∈ TauCeti.HeisenbergGroup.zAxis) (hh : h ∈ TauCeti.HeisenbergGroup.zAxis) :
    tprod g h = 1 := by
  obtain ⟨hgx, hgy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hg
  obtain ⟨hhx, hhy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hh
  let z₀ : TauCeti.HeisenbergGroup (ZMod p) := ⟨0, 0, 1⟩
  have hz₀ : z₀ ∈ commutator (TauCeti.HeisenbergGroup (ZMod p)) := by
    rw [TauCeti.HeisenbergGroup.commutator_eq_zAxis, TauCeti.HeisenbergGroup.mem_zAxis_iff]
    exact ⟨rfl, rfl⟩
  have hpow (a : TauCeti.HeisenbergGroup (ZMod p)) (hax : a.x = 0) (hay : a.y = 0) :
      z₀ ^ a.z.val = a := by rw [TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [z₀, hax, hay]
  rw [← hpow g hgx hgy, ← hpow h hhx hhy, tprod_pow_pow_of_commute (Commute.refl z₀),
    tprod_self_mem_commutator_eq_one hz₀, one_pow]

private lemma heisenberg_mem_zAxis_of_crossedAlt {p : ℕ} [Fact p.Prime]
    {g h : TauCeti.HeisenbergGroup (ZMod p)} (hgx : g.x = 0) (hgy : g.y = 0) (hgz : g.z ≠ 0)
    (hX : heisenbergCrossedAltX g h = 1) (hY : heisenbergCrossedAltY g h = 1) :
    h ∈ TauCeti.HeisenbergGroup.zAxis := by
  simp only [heisenbergCrossedAltX, hgx, hgy, zero_mul, sub_zero, zero_sub, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, ofAdd_eq_one,
    neg_eq_zero, mul_eq_zero, hgz, false_or] at hX
  simp only [heisenbergCrossedAltY, heisenbergRotHom_apply, heisenbergCrossedAltX, hgx, hgy,
    neg_zero, zero_mul, sub_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, ofAdd_eq_one, mul_neg, neg_neg, mul_eq_zero, hgz,
    false_or] at hY
  exact TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨hX, hY⟩

private lemma heisenberg_tprod_eq_one_iff_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (g h : TauCeti.HeisenbergGroup (ZMod p)) :
    tprod g h = 1 ↔ g = 1 ∨ h = 1 ∨
      (g ∈ TauCeti.HeisenbergGroup.zAxis ∧ h ∈ TauCeti.HeisenbergGroup.zAxis) := by
  have hx := isCrossedAlternating_heisenbergCrossedAltX (p := p) hp2
  have hy := isCrossedAlternating_heisenbergCrossedAltY (p := p) hp2
  have hX {a b : TauCeti.HeisenbergGroup (ZMod p)} (ht : tprod a b = 1) :
      heisenbergCrossedAltX a b = 1 := by
    simpa using congrArg (NonabelianExteriorSquare.lift heisenbergCrossedAltX hx ∘
      toExteriorSquare) ht
  have hY {a b : TauCeti.HeisenbergGroup (ZMod p)} (ht : tprod a b = 1) :
      heisenbergCrossedAltY a b = 1 := by
    simpa using congrArg (NonabelianExteriorSquare.lift heisenbergCrossedAltY hy ∘
      toExteriorSquare) ht
  refine ⟨fun ht ↦ ?_, by
      rintro (rfl | rfl | ⟨hg, hh⟩)
      · exact tprod_one_left _
      · exact tprod_one_right _
      · exact heisenberg_tprod_zAxis_zAxis hg hh⟩
  have hproj := eq_one_or_eq_one_of_abProdBilin (heisenbergProjPair (ZMod p)) ht
  simp only [Prod.mk_eq_one, heisenbergProjPair, MonoidHom.coe_mk, OneHom.coe_mk,
    ofAdd_eq_one] at hproj
  rcases hproj with ⟨hgx, hgy⟩ | ⟨hhx, hhy⟩
  · by_cases hgz : g.z = 0
    · left; ext <;> simp [hgx, hgy, hgz]
    · exact Or.inr (Or.inr ⟨TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨hgx, hgy⟩,
        heisenberg_mem_zAxis_of_crossedAlt hgx hgy hgz (hX ht) (hY ht)⟩)
  · by_cases hhz : h.z = 0
    · right; left; ext <;> simp [hhx, hhy, hhz]
    · have hts := (tprod_eq_one_iff_swap g h).mp ht
      exact Or.inr (Or.inr ⟨heisenberg_mem_zAxis_of_crossedAlt hhx hhy hhz (hX hts) (hY hts),
        TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨hhx, hhy⟩⟩)

/-- For every prime $p$, the tensor center of `TauCeti.HeisenbergGroup (ZMod p)` is trivial. -/
theorem tensorCenter_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    tensorCenter (TauCeti.HeisenbergGroup (ZMod p)) = ⊥ := by
  by_cases hp2 : p = 2
  · subst hp2
    exact tensorCenter_eq_bot_of_mulEquiv
      ((ExtraspecialPlus.mulEquivHeisenbergGroup 2).symm.trans
        ExtraspecialPlus.mulEquivDihedralGroupFour) tensorCenter_dihedralGroup_four
  · rw [Subgroup.eq_bot_iff_forall]; intro g hg; rw [mem_tensorCenter_iff] at hg
    let e : TauCeti.HeisenbergGroup (ZMod p) := ⟨1, 0, 0⟩
    rcases (heisenberg_tprod_eq_one_iff_of_odd hp2 g e).mp (hg e) with rfl | h | ⟨_, h⟩
    · rfl
    · exact absurd (congrArg TauCeti.HeisenbergGroup.x h) one_ne_zero
    · exact absurd (TauCeti.HeisenbergGroup.mem_zAxis_iff.mp h).1 one_ne_zero

private lemma natCard_ne_zero_zmod (p : ℕ) [NeZero p] :
    Nat.card { z : ZMod p // z ≠ 0 } = p - 1 := by
  have heq : { z : ZMod p // z ≠ 0 } ⊕ Unit ≃ ZMod p :=
    { toFun := fun | .inl z => z.1 | .inr () => 0
      invFun := fun z ↦ if hz : z = 0 then .inr () else .inl ⟨z, hz⟩
      left_inv := by rintro (⟨z, hz⟩ | ⟨⟩) <;> simp [*]
      right_inv := fun z ↦ by by_cases hz : z = 0 <;> simp [hz] }
  have h := Nat.card_congr heq
  rw [Nat.card_sum, Nat.card_zmod, show Nat.card Unit = 1 by simp] at h; omega

private lemma natCard_ne_zero_zmod_prod (p : ℕ) [NeZero p] :
    Nat.card { u : ZMod p × ZMod p // u ≠ (0, 0) } = p ^ 2 - 1 := by
  have heq : { u : ZMod p × ZMod p // u ≠ (0, 0) } ⊕ Unit ≃ ZMod p × ZMod p :=
    { toFun := fun | .inl u => u.1 | .inr () => (0, 0)
      invFun := fun u ↦ if hu : u = (0, 0) then .inr () else .inl ⟨u, hu⟩
      left_inv := by rintro (⟨u, hu⟩ | ⟨⟩) <;> simp [*]
      right_inv := fun u ↦ by by_cases hu : u = (0, 0) <;> simp [hu] }
  have h := Nat.card_congr heq
  rw [Nat.card_sum, Nat.card_prod, Nat.card_zmod, show Nat.card Unit = 1 by simp, ← sq] at h
  omega

private def heisenbergSlope {p : ℕ} [Fact p.Prime] (u v : ZMod p × ZMod p) : ZMod p :=
  if u.1 ≠ 0 then v.1 / u.1 else v.2 / u.2

private lemma heisenbergSlope_smul {p : ℕ} [Fact p.Prime] {u : ZMod p × ZMod p}
    (hu : u ≠ (0, 0)) (c : ZMod p) : heisenbergSlope u (c * u.1, c * u.2) = c := by
  dsimp only [heisenbergSlope]; by_cases h1 : u.1 ≠ 0
  · simp [h1, mul_div_cancel_right₀ _ h1]
  · have h2 : u.2 ≠ 0 := fun h2' ↦ hu (Prod.ext (not_not.mp h1) h2')
    simp [h1, mul_div_cancel_right₀ _ h2]

private lemma eq_smul_of_det_eq_zero {p : ℕ} [Fact p.Prime] {u v : ZMod p × ZMod p}
    (hu : u ≠ (0, 0)) (hdet : u.1 * v.2 = v.1 * u.2) :
    v.1 = heisenbergSlope u v * u.1 ∧ v.2 = heisenbergSlope u v * u.2 := by
  dsimp only [heisenbergSlope]; split_ifs with h1
  · refine ⟨(div_mul_cancel₀ _ h1).symm, mul_left_cancel₀ h1 ?_⟩
    calc u.1 * v.2 = v.1 * u.2 := hdet
      _ = u.1 * (v.1 / u.1 * u.2) := by rw [← mul_assoc, mul_div_cancel₀ _ h1]
  · have h1' : u.1 = 0 := not_not.mp h1
    have h2 : u.2 ≠ 0 := fun h2' ↦ hu (Prod.ext h1' h2')
    have hv1 : v.1 = 0 := (mul_eq_zero.mp (by simpa [h1'] using hdet.symm)).resolve_right h2
    exact ⟨by rw [hv1, h1', mul_zero], (div_mul_cancel₀ _ h2).symm⟩

/-- For an odd prime $p$, the tensor degree of `TauCeti.HeisenbergGroup (ZMod p)` equals
$(2p^2 + p - 2) / p^5$. -/
theorem tensorDegree_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    tensorDegree (TauCeti.HeisenbergGroup (ZMod p)) =
      (2 * (p : ℚ) ^ 2 + p - 2) / (p : ℚ) ^ 5 := by
  let H := TauCeti.HeisenbergGroup (ZMod p)
  have heq := Equiv.subtypeEquivRight
    (fun q : H × H ↦ heisenberg_tprod_eq_one_iff_of_odd hp2 q.1 q.2)
  let e : { q : H × H // q.1 = 1 ∨ q.2 = 1 ∨
        (q.1 ∈ TauCeti.HeisenbergGroup.zAxis ∧ q.2 ∈ TauCeti.HeisenbergGroup.zAxis) } ≃
      H ⊕ ({ z : ZMod p // z ≠ 0 } × ZMod p) ⊕
        ({ u : ZMod p × ZMod p // u ≠ (0, 0) } × ZMod p) :=
    { toFun := fun ⟨⟨g, h⟩, _⟩ ↦
        if hgz : g.x = 0 ∧ g.y = 0 then
          if hgz0 : g.z = 0 then .inl h else .inr (.inl (⟨g.z, hgz0⟩, h.z))
        else .inr (.inr (⟨(g.x, g.y), fun hu ↦ hgz (Prod.ext_iff.mp hu)⟩, g.z))
      invFun := fun
        | .inl h => ⟨⟨1, h⟩, Or.inl rfl⟩
        | .inr (.inl (z₁, z₂)) => ⟨⟨⟨0, 0, z₁.1⟩, ⟨0, 0, z₂⟩⟩, Or.inr (Or.inr
            ⟨TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩,
             TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩)⟩
        | .inr (.inr (u, z₁)) => ⟨⟨⟨u.1.1, u.1.2, z₁⟩, 1⟩, Or.inr (Or.inl rfl)⟩
      left_inv := by
        rintro ⟨⟨g, h⟩, hcond⟩; dsimp only at hcond ⊢; split_ifs with hgz hgz0
        · exact Subtype.ext (Prod.ext (by ext <;> simp [hgz.1, hgz.2, hgz0]) rfl)
        · have hg1 : g ≠ 1 := fun h1 ↦ hgz0 (by subst h1; rfl)
          rcases hcond with h1 | rfl | ⟨_, hh⟩
          · exact absurd h1 hg1
          · exact Subtype.ext (Prod.ext (by ext <;> simp [hgz.1, hgz.2]) rfl)
          · obtain ⟨hhx, hhy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hh
            exact Subtype.ext (Prod.ext (by ext <;> simp [hgz.1, hgz.2])
              (by ext <;> simp [hhx, hhy]))
        · have hg1 : g ≠ 1 := fun h1 ↦ hgz ⟨by subst h1; rfl, by subst h1; rfl⟩
          rcases hcond with h1 | rfl | ⟨hg, _⟩
          · exact absurd h1 hg1
          · rfl
          · exact absurd (TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hg) hgz
      right_inv := by
        rintro (h | ⟨⟨z₁, hz₁⟩, z₂⟩ | ⟨⟨⟨x₁, y₁⟩, hu⟩, z₁⟩)
        · simp [TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
            TauCeti.HeisenbergGroup.one_z]
        · simp [hz₁]
        · have hnz : ¬ (x₁ = 0 ∧ y₁ = 0) := fun hxy ↦ hu (Prod.ext hxy.1 hxy.2)
          simp [hnz] }
  have hcard : Nat.card { q : H × H // tprod q.1 q.2 = 1 } =
      p ^ 3 + (p - 1) * p + (p ^ 2 - 1) * p := by
    rw [Nat.card_congr (heq.trans e), Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod,
      TauCeti.HeisenbergGroup.card_eq, natCard_ne_zero_zmod p, natCard_ne_zero_zmod_prod p,
      Nat.card_zmod]; ring
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le; have hp2_1 : 1 ≤ p ^ 2 := one_le_pow₀ hp1
  rw [tensorDegree_def, hcard, TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  push_cast [hp1, hp2_1]; have hne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp; ring

private lemma choose_two_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    ((k.choose 2 : ℕ) : ZMod p) = (2 : ZMod p)⁻¹ * ((k : ZMod p) ^ 2 - (k : ZMod p)) := by
  have h2ne := two_ne_zero_zmod hp2
  have hnat : 2 * k.choose 2 + k = k * k := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    cases k <;> simp; ring
  have hz : (2 : ZMod p) * ((k.choose 2 : ℕ) : ZMod p) + (k : ZMod p) = (k : ZMod p) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hnat; push_cast at this; rwa [sq]
  apply mul_left_cancel₀ h2ne; rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  linear_combination hz

private lemma heisenberg_wedge_eq_one_iff_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (g h : TauCeti.HeisenbergGroup (ZMod p)) :
    wedge g h = 1 ↔ g = 1 ∨
      (g ∈ TauCeti.HeisenbergGroup.zAxis ∧ g ≠ 1 ∧ h ∈ TauCeti.HeisenbergGroup.zAxis) ∨
      (g ∉ TauCeti.HeisenbergGroup.zAxis ∧ ∃ c : ZMod p, h = g ^ c.val) := by
  have hx := isCrossedAlternating_heisenbergCrossedAltX (p := p) hp2
  have hy := isCrossedAlternating_heisenbergCrossedAltY (p := p) hp2
  have hX {a b : TauCeti.HeisenbergGroup (ZMod p)} (hw : wedge a b = 1) :
      heisenbergCrossedAltX a b = 1 := by
    simpa using congrArg (NonabelianExteriorSquare.lift heisenbergCrossedAltX hx) hw
  have hY {a b : TauCeti.HeisenbergGroup (ZMod p)} (hw : wedge a b = 1) :
      heisenbergCrossedAltY a b = 1 := by
    simpa using congrArg (NonabelianExteriorSquare.lift heisenbergCrossedAltY hy) hw
  refine ⟨fun hw ↦ ?_, by
      rintro (rfl | ⟨hg, _, hh⟩ | ⟨_, c, rfl⟩)
      · exact wedge_one_left _
      · rw [← toExteriorSquare_tprod, heisenberg_tprod_zAxis_zAxis hg hh, map_one]
      · have ht := congrArg toExteriorSquare (tprod_pow_pow_of_commute (Commute.refl g) 1 c.val)
        rwa [pow_one, toExteriorSquare_tprod, map_pow, toExteriorSquare_tprod, wedge_self,
          one_pow] at ht⟩
  have hcomm : g.x * h.y = h.x * g.y := by
    have hc := congrArg NonabelianExteriorSquare.commutatorHom hw
    rw [NonabelianExteriorSquare.commutatorHom_wedge, map_one,
      TauCeti.HeisenbergGroup.commutatorElement_eq] at hc
    exact sub_eq_zero.mp (congrArg TauCeti.HeisenbergGroup.z hc)
  by_cases hgz : g ∈ TauCeti.HeisenbergGroup.zAxis
  · by_cases hg1 : g = 1
    · exact Or.inl hg1
    · obtain ⟨hgx, hgy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hgz
      have hgz0 : g.z ≠ 0 := fun hz0 ↦ hg1 (by ext <;> simp [hgx, hgy, hz0])
      exact Or.inr (Or.inl ⟨hgz, hg1,
        heisenberg_mem_zAxis_of_crossedAlt hgx hgy hgz0 (hX hw) (hY hw)⟩)
  · right; right; refine ⟨hgz, ?_⟩
    have hu : (g.x, g.y) ≠ (0, 0) := fun hu' ↦
      hgz (TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr (Prod.ext_iff.mp hu'))
    obtain ⟨hcx, hcy⟩ := eq_smul_of_det_eq_zero hu (v := (h.x, h.y)) hcomm
    set c := heisenbergSlope (g.x, g.y) (h.x, h.y)
    change h.x = c * g.x at hcx; change h.y = c * g.y at hcy
    have hX1 := hX hw; have hY1 := hY hw
    simp only [heisenbergCrossedAltX, hcx, hcy, ofAdd_eq_one] at hX1
    simp only [heisenbergCrossedAltY, heisenbergRotHom_apply, heisenbergCrossedAltX, hcx, hcy,
      ofAdd_eq_one] at hY1
    have h2inv : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hp2)
    have hXD : g.x * (h.z - (c * g.z + (2 : ZMod p)⁻¹ * (c ^ 2 - c) * (g.x * g.y))) = 0 := by
      linear_combination hX1
    have hYD : g.y * (h.z - (c * g.z + (2 : ZMod p)⁻¹ * (c ^ 2 - c) * (g.x * g.y))) = 0 := by
      linear_combination -(g.y ^ 2 * (c ^ 2 - c) * g.x) * h2inv - hY1
    have hD : h.z = c * g.z + (2 : ZMod p)⁻¹ * (c ^ 2 - c) * (g.x * g.y) := by
      by_cases hx0 : g.x = 0
      · have hy0 : g.y ≠ 0 := fun hy0' ↦ hu (Prod.ext hx0 hy0')
        exact sub_eq_zero.mp ((mul_eq_zero.mp hYD).resolve_left hy0)
      · exact sub_eq_zero.mp ((mul_eq_zero.mp hXD).resolve_left hx0)
    refine ⟨c, ?_⟩; rw [TauCeti.HeisenbergGroup.pow_eq]; ext
    · simp [nsmul_eq_mul, hcx]
    · simp [nsmul_eq_mul, hcy]
    · simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, choose_two_zmod hp2]; rw [hD, mul_assoc]

/-- For an odd prime $p$, the exterior degree of `TauCeti.HeisenbergGroup (ZMod p)` equals
$(p^3 + p^2 - 1) / p^5$. -/
theorem exteriorDegree_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    exteriorDegree (TauCeti.HeisenbergGroup (ZMod p)) =
      ((p : ℚ) ^ 3 + p ^ 2 - 1) / (p : ℚ) ^ 5 := by
  let H := TauCeti.HeisenbergGroup (ZMod p)
  have heq := Equiv.subtypeEquivRight
    (fun q : H × H ↦ heisenberg_wedge_eq_one_iff_of_odd hp2 q.1 q.2)
  let e : { q : H × H // q.1 = 1 ∨
        (q.1 ∈ TauCeti.HeisenbergGroup.zAxis ∧ q.1 ≠ 1 ∧
          q.2 ∈ TauCeti.HeisenbergGroup.zAxis) ∨
        (q.1 ∉ TauCeti.HeisenbergGroup.zAxis ∧ ∃ c : ZMod p, q.2 = q.1 ^ c.val) } ≃
      H ⊕ ({ z : ZMod p // z ≠ 0 } × ZMod p) ⊕
        ({ u : ZMod p × ZMod p // u ≠ (0, 0) } × ZMod p × ZMod p) :=
    { toFun := fun ⟨⟨g, h⟩, _⟩ ↦
        if hgz : g.x = 0 ∧ g.y = 0 then
          if hgz0 : g.z = 0 then .inl h else .inr (.inl (⟨g.z, hgz0⟩, h.z))
        else .inr (.inr (⟨(g.x, g.y), fun hu ↦ hgz (Prod.ext_iff.mp hu)⟩, g.z,
          heisenbergSlope (g.x, g.y) (h.x, h.y)))
      invFun := fun
        | .inl h => ⟨⟨1, h⟩, Or.inl rfl⟩
        | .inr (.inl (z₁, z₂)) => ⟨⟨⟨0, 0, z₁.1⟩, ⟨0, 0, z₂⟩⟩, Or.inr (Or.inl
            ⟨TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩,
             fun h1 ↦ z₁.2 (congrArg TauCeti.HeisenbergGroup.z h1),
             TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩)⟩
        | .inr (.inr (u, z₁, c)) => let g : H := ⟨u.1.1, u.1.2, z₁⟩
          ⟨⟨g, g ^ c.val⟩, Or.inr (Or.inr ⟨fun hg ↦ u.2 (by
            have hm := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hg; exact Prod.ext hm.1 hm.2),
            c, rfl⟩)⟩
      left_inv := by
        rintro ⟨⟨g, h⟩, hcond⟩; dsimp only at hcond ⊢; split_ifs with hgz hgz0
        · exact Subtype.ext (Prod.ext (by ext <;> simp [hgz.1, hgz.2, hgz0]) rfl)
        · have hg1 : g ≠ 1 := fun h1 ↦ hgz0 (by subst h1; rfl)
          rcases hcond with h1 | ⟨_, _, hh⟩ | ⟨hgnot, _⟩
          · exact absurd h1 hg1
          · obtain ⟨hhx, hhy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hh
            exact Subtype.ext (Prod.ext (by ext <;> simp [hgz.1, hgz.2])
              (by ext <;> simp [hhx, hhy]))
          · exact absurd (TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr hgz) hgnot
        · have hg1 : g ≠ 1 := fun h1 ↦ hgz ⟨by subst h1; rfl, by subst h1; rfl⟩
          rcases hcond with h1 | ⟨hg, _, _⟩ | ⟨_, c, hc⟩
          · exact absurd h1 hg1
          · exact absurd (TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hg) hgz
          · have hsc : heisenbergSlope (g.x, g.y) (h.x, h.y) = c := by
              rw [hc, TauCeti.HeisenbergGroup.pow_eq]
              simpa [nsmul_eq_mul] using heisenbergSlope_smul (p := p)
                (fun hu ↦ hgz (Prod.ext_iff.mp hu)) c
            refine Subtype.ext (Prod.ext (by ext <;> rfl) ?_)
            change (⟨g.x, g.y, g.z⟩ : H) ^ (heisenbergSlope (g.x, g.y) (h.x, h.y)).val = h
            rw [hsc]; exact hc.symm
      right_inv := by
        rintro (h | ⟨⟨z₁, hz₁⟩, z₂⟩ | ⟨⟨⟨x₁, y₁⟩, hu⟩, z₁, c⟩)
        · simp [TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
            TauCeti.HeisenbergGroup.one_z]
        · simp [hz₁]
        · have hnz : ¬ (x₁ = 0 ∧ y₁ = 0) := fun hxy ↦ hu (Prod.ext hxy.1 hxy.2)
          have hsc : heisenbergSlope (x₁, y₁)
              (((⟨x₁, y₁, z₁⟩ : H) ^ c.val).x, ((⟨x₁, y₁, z₁⟩ : H) ^ c.val).y) = c := by
            rw [TauCeti.HeisenbergGroup.pow_eq]
            simpa [nsmul_eq_mul] using heisenbergSlope_smul (p := p) hu c
          simp [hnz, hsc] }
  have hcard : Nat.card { q : H × H // wedge q.1 q.2 = 1 } =
      p ^ 3 + (p - 1) * p + (p ^ 2 - 1) * p ^ 2 := by
    rw [Nat.card_congr (heq.trans e), Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod,
      Nat.card_prod, TauCeti.HeisenbergGroup.card_eq, natCard_ne_zero_zmod p,
      natCard_ne_zero_zmod_prod p, Nat.card_zmod]; ring
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_le; have hp2_1 : 1 ≤ p ^ 2 := one_le_pow₀ hp1
  rw [exteriorDegree_def, hcard, TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  push_cast [hp1, hp2_1]; have hne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp; ring

/-- For every prime $p$ (including $p = 2$), the commutativity degree of
`TauCeti.HeisenbergGroup (ZMod p)` equals $(p^2 + p - 1) / p^3$. -/
theorem commProb_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    commProb (TauCeti.HeisenbergGroup (ZMod p)) =
      ((p : ℚ) ^ 2 + p - 1) / (p : ℚ) ^ 3 := by
  let H := TauCeti.HeisenbergGroup (ZMod p)
  have hcomm_iff (g h : H) : Commute g h ↔ g.x * h.y = h.x * g.y := by
    rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm,
      TauCeti.HeisenbergGroup.commutatorElement_eq, TauCeti.HeisenbergGroup.ext_iff]
    simp [sub_eq_zero]
  let e : { q : H × H // Commute q.1 q.2 } ≃
      (ZMod p × H) ⊕ ({ u : ZMod p × ZMod p // u ≠ (0, 0) } × ZMod p × ZMod p × ZMod p) :=
    { toFun := fun ⟨⟨g, h⟩, _⟩ ↦
        if hgz : g.x = 0 ∧ g.y = 0 then .inl (g.z, h)
        else .inr (⟨(g.x, g.y), fun hu ↦ hgz (Prod.ext_iff.mp hu)⟩, g.z,
          heisenbergSlope (g.x, g.y) (h.x, h.y), h.z)
      invFun := fun
        | .inl (z₁, h) => ⟨⟨⟨0, 0, z₁⟩, h⟩, (hcomm_iff _ _).mpr (by simp)⟩
        | .inr (u, z₁, t, z₂) =>
          ⟨⟨⟨u.1.1, u.1.2, z₁⟩, ⟨t * u.1.1, t * u.1.2, z₂⟩⟩, (hcomm_iff _ _).mpr (by ring)⟩
      left_inv := by
        rintro ⟨⟨g, h⟩, hc⟩; dsimp only at hc ⊢; split_ifs with hgz
        · exact Subtype.ext (Prod.ext (by ext <;> simp [hgz.1, hgz.2]) rfl)
        · have hu : (g.x, g.y) ≠ (0, 0) := fun hu' ↦ hgz (Prod.ext_iff.mp hu')
          have hdet : (g.x, g.y).1 * (h.x, h.y).2 = (h.x, h.y).1 * (g.x, g.y).2 :=
            (hcomm_iff g h).mp hc
          obtain ⟨hx, hy⟩ := eq_smul_of_det_eq_zero hu hdet
          exact Subtype.ext (Prod.ext rfl (by ext <;> [exact hx.symm; exact hy.symm; rfl]))
      right_inv := by
        rintro (⟨z₁, h⟩ | ⟨⟨⟨x₁, y₁⟩, hu⟩, z₁, t, z₂⟩)
        · simp
        · have hnz : ¬ (x₁ = 0 ∧ y₁ = 0) := fun hxy ↦ hu (Prod.ext hxy.1 hxy.2)
          simp [hnz, heisenbergSlope_smul (p := p) hu t] }
  have hcard : Nat.card { q : H × H // Commute q.1 q.2 } =
      p ^ 4 + (p ^ 2 - 1) * p ^ 3 := by
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.card_prod, TauCeti.HeisenbergGroup.card_eq, natCard_ne_zero_zmod_prod p, Nat.card_zmod]
    ring
  have hp : p.Prime := Fact.out; have hp2_1 : 1 ≤ p ^ 2 := one_le_pow₀ hp.one_le
  rw [commProb_def, hcard, TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  push_cast [hp2_1]; have hne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp; ring

end Heisenberg

end Papers.arxiv_1303_1364
