module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Kane, Andrew Shallue, "Lifting
   Automorphisms of Quotients by Central Subgroups", arXiv:1304.4632 (v1),
   https://arxiv.org/abs/1304.4632. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1304_4632.MetacyclicGroup

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Automorphism Group Parameterization for the Metacyclic $p$-Group $G$

This module formalizes the complete parameterization and cardinality $(p - 1) p^n$ of the
automorphism group $\mathrm{Aut}(G)$ of the metacyclic $p$-group $G$ ($p$ an odd prime, $n \ge 3$)
used in Section 3 of Ben Kane and Andrew Shallue, *Lifting Automorphisms of Quotients by Central
Subgroups* (`arXiv:1304.4632v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1304_4632.modularAutOfParams`,
  `Papers.arxiv_1304_4632.mulAutModularEquiv`: explicit bijection between
  `MulAut (ModularMaximalCyclicGroup p (n - 3))` and parameter triples
  `(ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p`.
- `Papers.arxiv_1304_4632.finite_mulAut_metacyclicGroup`,
  `Papers.arxiv_1304_4632.card_mulAut_metacyclicGroup`: finiteness and exact cardinality
  $|\mathrm{Aut}(G)| = (p - 1) p^n$.
- `Papers.arxiv_1304_4632.metacyclicAutOfParams`,
  `Papers.arxiv_1304_4632.metacyclicAutOfParams_apply_X`,
  `Papers.arxiv_1304_4632.metacyclicAutOfParams_apply_Y`: transport of parameterized
  automorphisms to `MetacyclicGroup p n` and evaluation on generators $x$ and $y$.

## Source correspondence

Corresponds to the Section 3 structure of $A := \mathrm{Aut}(G)$ (lines 565–586) of
`main.tex` (`arXiv:1304.4632v1`).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3 presentation notes).
-/

public section

namespace Papers.arxiv_1304_4632

section ZModArithmetic

private lemma zmod_pow_k_add_one_sq (p k : ℕ) :
    ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 = 0 := by
  rw [← pow_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact Nat.pow_dvd_pow p (by omega)

private lemma zmod_mul_pow_k_add_one_eq_zero (p k : ℕ) :
    (p : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) = 0 := by
  rw [← pow_succ', ← Nat.cast_pow, ZMod.natCast_self]

private lemma zmod_cast_mul_pow_k_add_one (p k : ℕ) (a b : ℤ) (hab : (a : ZMod p) = (b : ZMod p)) :
    (a : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) =
      (b : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
  have hdvd : (p : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mp (by
    push_cast; rw [hab, sub_self])
  rcases hdvd with ⟨q, hq⟩
  have hsub : (a : ZMod (p ^ (k + 2))) - (b : ZMod (p ^ (k + 2))) =
      (p : ZMod (p ^ (k + 2))) * (q : ZMod (p ^ (k + 2))) := by
    have hq' : a - b = (p : ℤ) * q := hq
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod (p ^ (k + 2))) hq'
  have hp0 := zmod_mul_pow_k_add_one_eq_zero p k
  linear_combination (p : ZMod (p ^ (k + 2))) ^ (k + 1) * hsub + (q : ZMod (p ^ (k + 2))) * hp0

private lemma zmod_val_cast_mul_pow_k_add_one (p k : ℕ) (hp : Nat.Prime p)
    (x : ZMod p) (m : ℕ) (hxm : (m : ZMod p) = x) :
    (x.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) =
      (m : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 : (((x.val : ℕ) : ℤ) : ZMod p) = ((m : ℤ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val, hxm]
  exact_mod_cast zmod_cast_mul_pow_k_add_one p k x.val m h1

private lemma dvd_choose_two_of_dvd {p m : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hpm : p ∣ m) : p ∣ m.choose 2 := by
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel]
    exact (Nat.even_mul_pred_self m).two_dvd
  have hdvd : p ∣ 2 * m.choose 2 := h2 ▸ dvd_mul_of_dvd_left hpm (m - 1)
  exact (hp.dvd_mul.mp hdvd).resolve_left (fun hp2 ↦
    hp_odd ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one))

private lemma dvd_choose_two_of_dvd_pred {p m : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hpm : p ∣ m - 1) : p ∣ m.choose 2 := by
  have h2 : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel]
    exact (Nat.even_mul_pred_self m).two_dvd
  have hdvd : p ∣ 2 * m.choose 2 := h2 ▸ dvd_mul_of_dvd_right hpm m
  exact (hp.dvd_mul.mp hdvd).resolve_left (fun hp2 ↦
    hp_odd ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one))

end ZModArithmetic

section ModularPowers

private lemma modular_mul_mk {p k : ℕ} (hp : Nat.Prime p)
    (a₁ a₂ : ZMod (p ^ (k + 2))) (b₁ b₂ : ZMod p) :
    (⟨Multiplicative.ofAdd a₁, Multiplicative.ofAdd b₁⟩ : ModularMaximalCyclicGroup p k) *
        ⟨Multiplicative.ofAdd a₂, Multiplicative.ofAdd b₂⟩ =
      ⟨Multiplicative.ofAdd (a₁ + (1 + (b₁.val : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * a₂),
        Multiplicative.ofAdd (b₁ + b₂)⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
  rw [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd,
    SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd, toAdd_ofAdd, ZMod.cast_eq_val,
    zpow_natCast, ModularMaximalCyclicGroup.val_scaleUnit_pow]

private lemma modular_pow_of_mul_k_add_one (p k : ℕ) (c : ZMod (p ^ (k + 2))) (b : ZMod p)
    (m : ℕ) :
    (⟨Multiplicative.ofAdd (c * (p : ZMod (p ^ (k + 2))) ^ (k + 1)),
        Multiplicative.ofAdd b⟩ : ModularMaximalCyclicGroup p k) ^ m =
      ⟨Multiplicative.ofAdd ((m : ZMod (p ^ (k + 2))) * c *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)),
        Multiplicative.ofAdd ((m : ZMod p) * b)⟩ := by
  rw [ModularMaximalCyclicGroup.pow_mk]
  refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) rfl
  have hsq := zmod_pow_k_add_one_sq p k
  calc
    c * (p : ZMod (p ^ (k + 2))) ^ (k + 1) *
        ((m : ZMod (p ^ (k + 2))) +
          (m.choose 2 : ZMod (p ^ (k + 2))) * (b.val : ZMod (p ^ (k + 2))) *
            (p : ZMod (p ^ (k + 2))) ^ (k + 1))
      = (m : ZMod (p ^ (k + 2))) * c * (p : ZMod (p ^ (k + 2))) ^ (k + 1) +
          c * (m.choose 2 : ZMod (p ^ (k + 2))) * (b.val : ZMod (p ^ (k + 2))) *
            ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 := by ring
    _ = (m : ZMod (p ^ (k + 2))) * c * (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
        rw [hsq, mul_zero, add_zero]

private lemma modular_eq_inl_pow_mul_inr_pow (p k : ℕ) (hp : Nat.Prime p)
    (g : ModularMaximalCyclicGroup p k) :
    g = (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ (k + 2)))) :
          ModularMaximalCyclicGroup p k) ^ (Multiplicative.toAdd g.left).val *
        (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
          ModularMaximalCyclicGroup p k) ^ (-Multiplicative.toAdd g.right).val := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inr.map_pow]
  have hl : (Multiplicative.ofAdd (1 : ZMod (p ^ (k + 2)))) ^
      (Multiplicative.toAdd g.left).val = g.left := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hr : (Multiplicative.ofAdd (-1 : ZMod p)) ^
      (-Multiplicative.toAdd g.right).val = g.right := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_neg_one, ZMod.natCast_zmod_val, neg_neg]
  rw [hl, hr, SemidirectProduct.inl_left_mul_inr_right]

end ModularPowers

section ModularAutomorphisms

private lemma modularAutOfParamsAux_rels (p k : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (u : (ZMod (p ^ (k + 2)))ˣ) (w c : ZMod p) :
    ∀ r ∈ Set.range (metacyclicRels p (k + 3)),
      FreeGroup.lift (fun i : Fin 2 ↦
        if i = 0 then (⟨Multiplicative.ofAdd u.1, Multiplicative.ofAdd (-w)⟩ :
          ModularMaximalCyclicGroup p k)
        else ⟨Multiplicative.ofAdd ((c.val : ZMod (p ^ (k + 2))) *
            (p : ZMod (p ^ (k + 2))) ^ (k + 1)), Multiplicative.ofAdd (-1)⟩) r = 1 := by
  refine metacyclic_lift_eq_one p (k + 3)
    (⟨Multiplicative.ofAdd u.1, Multiplicative.ofAdd (-w)⟩ : ModularMaximalCyclicGroup p k)
    ⟨Multiplicative.ofAdd ((c.val : ZMod (p ^ (k + 2))) *
        (p : ZMod (p ^ (k + 2))) ^ (k + 1)), Multiplicative.ofAdd (-1)⟩ ?_ ?_ ?_
  · rw [ModularMaximalCyclicGroup.pow_mk]
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_)
      (congrArg Multiplicative.ofAdd ?_)
    · change u.1 * (((p ^ (k + 2) : ℕ) : ZMod (p ^ (k + 2))) +
          ((p ^ (k + 2)).choose 2 : ZMod (p ^ (k + 2))) *
            ((-w).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) = 0
      have hdvd_p : p ∣ p ^ (k + 2) := dvd_pow_self p (by omega)
      rcases dvd_choose_two_of_dvd hp hp_odd hdvd_p with ⟨q, hq⟩
      have hq0 : ((p ^ (k + 2)).choose 2 : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1) = 0 := by
        rw [hq, Nat.cast_mul, mul_comm (p : ZMod (p ^ (k + 2))) (q : ZMod (p ^ (k + 2))),
          mul_assoc, zmod_mul_pow_k_add_one_eq_zero p k, mul_zero]
      rw [ZMod.natCast_self, zero_add]
      calc
        u.1 * (((p ^ (k + 2)).choose 2 : ZMod (p ^ (k + 2))) *
            ((-w).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))
          = u.1 * ((-w).val : ZMod (p ^ (k + 2))) *
              (((p ^ (k + 2)).choose 2 : ZMod (p ^ (k + 2))) *
                (p : ZMod (p ^ (k + 2))) ^ (k + 1)) := by ring
        _ = 0 := by rw [hq0, mul_zero]
    · change ((p ^ (k + 2) : ℕ) : ZMod p) * -w = 0
      have hdvd : p ∣ p ^ (k + 2) := dvd_pow_self p (by omega)
      rw [(ZMod.natCast_eq_zero_iff _ p).mpr hdvd, zero_mul]
  · rw [ModularMaximalCyclicGroup.pow_mk_of_odd (hp.odd_of_ne_two hp_odd)]
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) rfl
    change (p : ZMod (p ^ (k + 2))) * ((c.val : ZMod (p ^ (k + 2))) *
        (p : ZMod (p ^ (k + 2))) ^ (k + 1)) = 0
    rw [← mul_assoc, mul_comm (p : ZMod (p ^ (k + 2))) (c.val : ZMod (p ^ (k + 2))),
      mul_assoc, zmod_mul_pow_k_add_one_eq_zero p k, mul_zero]
  · have hinv : (⟨Multiplicative.ofAdd ((c.val : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)),
        Multiplicative.ofAdd (-1)⟩ : ModularMaximalCyclicGroup p k)⁻¹ =
        ⟨Multiplicative.ofAdd (-(c.val : ZMod (p ^ (k + 2))) *
            (p : ZMod (p ^ (k + 2))) ^ (k + 1)),
          Multiplicative.ofAdd 1⟩ := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [modular_mul_mk hp]
      refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_)
        (congrArg Multiplicative.ofAdd ?_)
      · have : Fact (1 < p) := ⟨hp.one_lt⟩
        rw [ZMod.val_one, Nat.cast_one, one_mul]
        have hsq := zmod_pow_k_add_one_sq p k
        calc
          -(c.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) +
              (1 + (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
                ((c.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))
            = (c.val : ZMod (p ^ (k + 2))) * ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 := by ring
          _ = 0 := by rw [hsq, mul_zero]
      · ring
    rw [hinv, modular_mul_mk hp, modular_mul_mk hp, ModularMaximalCyclicGroup.pow_mk]
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_)
      (congrArg Multiplicative.ofAdd ?_)
    · rw [ZMod.val_one, Nat.cast_one, one_mul,
        zmod_val_cast_mul_pow_k_add_one p k hp (1 + -w) (1 + (-w).val) (by push_cast; simp)]
      have hsq := zmod_pow_k_add_one_sq p k
      have hdvd_p : p ∣ 1 + p ^ (k + 1) - 1 := by
        rw [Nat.add_sub_cancel_left]
        exact dvd_pow_self p (by omega)
      rcases dvd_choose_two_of_dvd_pred hp hp_odd hdvd_p with ⟨q, hq⟩
      have hq0 : ((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1) = 0 := by
        rw [hq, Nat.cast_mul, mul_comm (p : ZMod (p ^ (k + 2))) (q : ZMod (p ^ (k + 2))),
          mul_assoc, zmod_mul_pow_k_add_one_eq_zero p k, mul_zero]
      have hrhs_zero : u.1 * (((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
          ((-w).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) = 0 := by
        calc
          u.1 * (((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
              ((-w).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))
            = u.1 * ((-w).val : ZMod (p ^ (k + 2))) *
                (((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
                  (p : ZMod (p ^ (k + 2))) ^ (k + 1)) := by ring
          _ = 0 := by rw [hq0, mul_zero]
      calc
        -(c.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) +
            (1 + (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * u.1 +
            (1 + (1 + (-w).val : ℕ) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
              ((c.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))
          = (1 + (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * u.1 +
              ((1 + (-w).val : ℕ) : ZMod (p ^ (k + 2))) * (c.val : ZMod (p ^ (k + 2))) *
                ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 := by ring
        _ = u.1 * ((1 + p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) + 0 := by
            rw [hsq, mul_zero, Nat.cast_add, Nat.cast_one, Nat.cast_pow, mul_comm _ u.1]
        _ = u.1 * (((1 + p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) +
              ((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
                ((-w).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) := by
            rw [add_zero, mul_add, hrhs_zero, add_zero]
    · have hdvd : p ∣ p ^ (k + 3 - 2) := dvd_pow_self p (by omega)
      rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ p).mpr hdvd, add_zero, Nat.cast_one]
      ring

private noncomputable def modularEndOfParamsAux (p k : ℕ) (hp : Nat.Prime p)
    (hp_odd : p ≠ 2) (u : (ZMod (p ^ (k + 2)))ˣ) (w c : ZMod p) :
    ModularMaximalCyclicGroup p k →* ModularMaximalCyclicGroup p k :=
  let hhom : MetacyclicGroup p (k + 3) →* ModularMaximalCyclicGroup p k :=
    PresentedGroup.toGroup (modularAutOfParamsAux_rels p k hp hp_odd u w c)
  hhom.comp (metacyclicGroupEquivModular p (k + 3) hp (by omega)).symm.toMonoidHom

private lemma modularEndOfParamsAux_X (p k : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (u : (ZMod (p ^ (k + 2)))ˣ) (w c : ZMod p) :
    modularEndOfParamsAux p k hp hp_odd u w c
        (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
      ⟨Multiplicative.ofAdd u.1, Multiplicative.ofAdd (-w)⟩ := by
  change (PresentedGroup.toGroup (modularAutOfParamsAux_rels p k hp hp_odd u w c) :
      MetacyclicGroup p (k + 3) →* ModularMaximalCyclicGroup p k)
    ((metacyclicGroupEquivModular p (k + 3) hp (by omega)).symm
      (SemidirectProduct.inl (Multiplicative.ofAdd 1))) = _
  rw [← metacyclicGroupEquivModular_X p (k + 3) hp (by omega), MulEquiv.symm_apply_apply]
  exact PresentedGroup.toGroup.of _ (x := 0)

private lemma modularEndOfParamsAux_Y (p k : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (u : (ZMod (p ^ (k + 2)))ˣ) (w c : ZMod p) :
    modularEndOfParamsAux p k hp hp_odd u w c
        (SemidirectProduct.inr (Multiplicative.ofAdd (-1))) =
      ⟨Multiplicative.ofAdd ((c.val : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)), Multiplicative.ofAdd (-1)⟩ := by
  change (PresentedGroup.toGroup (modularAutOfParamsAux_rels p k hp hp_odd u w c) :
      MetacyclicGroup p (k + 3) →* ModularMaximalCyclicGroup p k)
    ((metacyclicGroupEquivModular p (k + 3) hp (by omega)).symm
      (SemidirectProduct.inr (Multiplicative.ofAdd (-1)))) = _
  rw [← metacyclicGroupEquivModular_Y p (k + 3) hp (by omega), MulEquiv.symm_apply_apply]
  exact PresentedGroup.toGroup.of _ (x := 1)

private lemma modularEndOfParamsAux_bijective (p k : ℕ) (hp : Nat.Prime p)
    (hp_odd : p ≠ 2) (u : (ZMod (p ^ (k + 2)))ˣ) (w c : ZMod p) :
    Function.Bijective (modularEndOfParamsAux p k hp hp_odd u w c) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine (Finite.injective_iff_bijective).mp ?_
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  rintro x hx
  rw [MonoidHom.mem_ker] at hx
  conv_lhs at hx => rw [modular_eq_inl_pow_mul_inr_pow p k hp x]
  rw [map_mul, map_pow, map_pow, modularEndOfParamsAux_X, modularEndOfParamsAux_Y,
    ModularMaximalCyclicGroup.pow_mk, modular_pow_of_mul_k_add_one, modular_mul_mk hp] at hx
  have hx' := SemidirectProduct.ext_iff.mp hx
  have hu_eq : u.1 * (((Multiplicative.toAdd x.left).val : ZMod (p ^ (k + 2))) +
        ((Multiplicative.toAdd x.left).val.choose 2 : ZMod (p ^ (k + 2))) *
          ((-w).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) +
      (1 + ((((Multiplicative.toAdd x.left).val : ZMod p) * -w).val : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
        (((-Multiplicative.toAdd x.right).val : ZMod (p ^ (k + 2))) *
          (c.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) = 0 :=
    Multiplicative.ofAdd.injective hx'.1
  have hv_eq : ((Multiplicative.toAdd x.left).val : ZMod p) * -w +
      ((-Multiplicative.toAdd x.right).val : ZMod p) * -1 = 0 :=
    Multiplicative.ofAdd.injective hx'.2
  set xu := Multiplicative.toAdd x.left
  set xv := Multiplicative.toAdd x.right
  have h1 : (p : ZMod (p ^ (k + 2))) * xu = 0 := by
    have hp0 := zmod_mul_pow_k_add_one_eq_zero p k
    have hmul := congrArg (fun z ↦ (↑u⁻¹ : ZMod (p ^ (k + 2))) *
      (p : ZMod (p ^ (k + 2))) * z) hu_eq
    rw [mul_zero] at hmul
    calc
      (p : ZMod (p ^ (k + 2))) * xu
        = (↑u⁻¹ * u.1) * (p : ZMod (p ^ (k + 2))) * (xu.val : ZMod (p ^ (k + 2))) := by
          rw [u.inv_mul, one_mul, ZMod.natCast_zmod_val]
      _ = (↑u⁻¹ : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) *
            (u.1 * ((xu.val : ZMod (p ^ (k + 2))) +
              (xu.val.choose 2 : ZMod (p ^ (k + 2))) *
                ((-w).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) +
              (1 + (((xu.val : ZMod p) * -w).val : ZMod (p ^ (k + 2))) *
                  (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
                (((-xv).val : ZMod (p ^ (k + 2))) * (c.val : ZMod (p ^ (k + 2))) *
                  (p : ZMod (p ^ (k + 2))) ^ (k + 1))) := by
          linear_combination ((↑u⁻¹ : ZMod (p ^ (k + 2))) * u.1 *
            (xu.val.choose 2 : ZMod (p ^ (k + 2))) * ((-w).val : ZMod (p ^ (k + 2))) +
            (↑u⁻¹ : ZMod (p ^ (k + 2))) *
              (1 + (((xu.val : ZMod p) * -w).val : ZMod (p ^ (k + 2))) *
                  (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
                ((-xv).val : ZMod (p ^ (k + 2))) * (c.val : ZMod (p ^ (k + 2)))) * (-hp0)
      _ = 0 := hmul
  have hdvd_p : p ∣ xu.val := by
    have hdvd_pn : p ^ (k + 2) ∣ p * xu.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact h1
    have hpow : p ^ (k + 2) = p * p ^ (k + 1) := by rw [pow_succ']
    have hdvd_pn' : p * p ^ (k + 1) ∣ p * xu.val := hpow ▸ hdvd_pn
    exact dvd_trans (dvd_pow_self p (by omega)) (Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd_pn')
  have hxp : (xu.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd_p
  have hv0 : xv = 0 := by
    rw [hxp, zero_mul, zero_add, ZMod.natCast_zmod_val, mul_neg_one, neg_neg] at hv_eq
    exact hv_eq
  have hx_v_val : (-xv).val = 0 := by rw [hv0, neg_zero, ZMod.val_zero]
  rcases dvd_choose_two_of_dvd hp hp_odd hdvd_p with ⟨q, hq⟩
  have hsum0 : (xu.val.choose 2 : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) = 0 := by
    rw [hq, Nat.cast_mul, mul_comm (p : ZMod (p ^ (k + 2))) (q : ZMod (p ^ (k + 2))),
      mul_assoc, zmod_mul_pow_k_add_one_eq_zero p k, mul_zero]
  rw [hx_v_val, Nat.cast_zero, zero_mul, zero_mul, mul_zero, add_zero] at hu_eq
  have hu0' : u.1 * xu = 0 := by
    calc
      u.1 * xu
        = u.1 * ((xu.val : ZMod (p ^ (k + 2))) +
            (xu.val.choose 2 : ZMod (p ^ (k + 2))) *
              ((-w).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) := by
          rw [ZMod.natCast_zmod_val]
          linear_combination u.1 * ((-w).val : ZMod (p ^ (k + 2))) * (-hsum0)
      _ = 0 := hu_eq
  have hu0 : xu = 0 := by
    calc
      xu = (↑u⁻¹ * u.1) * xu := by rw [u.inv_mul, one_mul]
      _ = ↑u⁻¹ * (u.1 * xu) := mul_assoc _ _ _
      _ = 0 := by rw [hu0', mul_zero]
  rw [Subgroup.mem_bot, SemidirectProduct.ext_iff]
  exact ⟨Multiplicative.toAdd.injective hu0, Multiplicative.toAdd.injective hv0⟩

private noncomputable def modularAutOfParamsAux (p k : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (u : (ZMod (p ^ (k + 2)))ˣ) (w c : ZMod p) : MulAut (ModularMaximalCyclicGroup p k) :=
  MulEquiv.ofBijective (modularEndOfParamsAux p k hp hp_odd u w c)
    (modularEndOfParamsAux_bijective p k hp hp_odd u w c)

private lemma modularAutOfParamsAux_apply_X (p k : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (u : (ZMod (p ^ (k + 2)))ˣ) (w c : ZMod p) :
    modularAutOfParamsAux p k hp hp_odd u w c
        (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
      ⟨Multiplicative.ofAdd u.1, Multiplicative.ofAdd (-w)⟩ :=
  modularEndOfParamsAux_X p k hp hp_odd u w c

private lemma modularAutOfParamsAux_apply_Y (p k : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (u : (ZMod (p ^ (k + 2)))ˣ) (w c : ZMod p) :
    modularAutOfParamsAux p k hp hp_odd u w c
        (SemidirectProduct.inr (Multiplicative.ofAdd (-1))) =
      ⟨Multiplicative.ofAdd ((c.val : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)), Multiplicative.ofAdd (-1)⟩ :=
  modularEndOfParamsAux_Y p k hp hp_odd u w c

private lemma modularAutAux_ext {p k : ℕ} (hp : Nat.Prime p)
    {Φ Ψ : MulAut (ModularMaximalCyclicGroup p k)}
    (hX : Φ (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
      Ψ (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    (hY : Φ (SemidirectProduct.inr (Multiplicative.ofAdd (-1))) =
      Ψ (SemidirectProduct.inr (Multiplicative.ofAdd (-1)))) : Φ = Ψ := by
  refine MulEquiv.ext fun x ↦ ?_
  conv_lhs => rw [modular_eq_inl_pow_mul_inr_pow p k hp x]
  conv_rhs => rw [modular_eq_inl_pow_mul_inr_pow p k hp x]
  rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, hX, hY]

private lemma mulAut_modular_params_spec (p k : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (Φ : MulAut (ModularMaximalCyclicGroup p k)) :
    let X := Φ (SemidirectProduct.inl (Multiplicative.ofAdd 1))
    let Y := Φ (SemidirectProduct.inr (Multiplicative.ofAdd (-1)))
    IsUnit (Multiplicative.toAdd X.left) ∧
      p ^ (k + 1) ∣ (Multiplicative.toAdd Y.left).val ∧
      Multiplicative.toAdd Y.right = -1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set u₀ : ZMod (p ^ (k + 2)) :=
    Multiplicative.toAdd (Φ (SemidirectProduct.inl (Multiplicative.ofAdd 1))).left
  set v₀ : ZMod p :=
    Multiplicative.toAdd (Φ (SemidirectProduct.inl (Multiplicative.ofAdd 1))).right
  set u₁ : ZMod (p ^ (k + 2)) :=
    Multiplicative.toAdd (Φ (SemidirectProduct.inr (Multiplicative.ofAdd (-1)))).left
  set v₁ : ZMod p :=
    Multiplicative.toAdd (Φ (SemidirectProduct.inr (Multiplicative.ofAdd (-1)))).right
  have hX_eq : Φ (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
      ⟨Multiplicative.ofAdd u₀, Multiplicative.ofAdd v₀⟩ := rfl
  have hY_eq : Φ (SemidirectProduct.inr (Multiplicative.ofAdd (-1))) =
      ⟨Multiplicative.ofAdd u₁, Multiplicative.ofAdd v₁⟩ := rfl
  have hYp : (⟨Multiplicative.ofAdd (0 : ZMod (p ^ (k + 2))),
        Multiplicative.ofAdd (-1 : ZMod p)⟩ : ModularMaximalCyclicGroup p k) ^ p = 1 := by
    rw [ModularMaximalCyclicGroup.pow_mk_of_odd (hp.odd_of_ne_two hp_odd), mul_zero, ofAdd_zero,
      SemidirectProduct.inl.map_one]
  have hFYp : (⟨Multiplicative.ofAdd u₁, Multiplicative.ofAdd v₁⟩ :
      ModularMaximalCyclicGroup p k) ^ p = 1 := by
    rw [← hY_eq, ← map_pow]
    change Φ ((⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd (-1)⟩ :
      ModularMaximalCyclicGroup p k) ^ p) = 1
    rw [hYp, map_one]
  rw [ModularMaximalCyclicGroup.pow_mk_of_odd (hp.odd_of_ne_two hp_odd)] at hFYp
  have hu₁_p : (p : ZMod (p ^ (k + 2))) * u₁ = 0 :=
    Multiplicative.ofAdd.injective (SemidirectProduct.ext_iff.mp hFYp).1
  have hdvd_u₁ : p ^ (k + 1) ∣ u₁.val := by
    have hdvd_pn : p ^ (k + 2) ∣ p * u₁.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact hu₁_p
    have hpow : p ^ (k + 2) = p * p ^ (k + 1) := by rw [pow_succ']
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos (hpow ▸ hdvd_pn)
  have hu₀_unit : IsUnit u₀ := by
    rcases Φ.surjective (SemidirectProduct.inl (Multiplicative.ofAdd 1)) with ⟨g, hg⟩
    conv_lhs at hg => rw [modular_eq_inl_pow_mul_inr_pow p k hp g]
    rw [map_mul, map_pow, map_pow, hX_eq, hY_eq, ModularMaximalCyclicGroup.pow_mk,
      ModularMaximalCyclicGroup.pow_mk, modular_mul_mk hp] at hg
    have hu_eq : u₀ * (((Multiplicative.toAdd g.left).val : ZMod (p ^ (k + 2))) +
          ((Multiplicative.toAdd g.left).val.choose 2 : ZMod (p ^ (k + 2))) *
            (v₀.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) +
        (1 + ((((Multiplicative.toAdd g.left).val : ZMod p) * v₀).val : ZMod (p ^ (k + 2))) *
            (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
          (u₁ * (((-Multiplicative.toAdd g.right).val : ZMod (p ^ (k + 2))) +
            ((-Multiplicative.toAdd g.right).val.choose 2 : ZMod (p ^ (k + 2))) *
              (v₁.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))) = 1 :=
      Multiplicative.ofAdd.injective (SemidirectProduct.ext_iff.mp hg).1
    rcases hdvd_u₁ with ⟨c₁, hc₁⟩
    have hu₁_cast : u₁ = (c₁ : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
      rw [← ZMod.natCast_zmod_val u₁, hc₁, Nat.cast_mul, Nat.cast_pow, mul_comm]
    have hsq := zmod_pow_k_add_one_sq p k
    set gu := Multiplicative.toAdd g.left
    set gv := Multiplicative.toAdd g.right
    have hdvd_p1 : (p : ZMod (p ^ (k + 2))) ∣ ((gu.val : ZMod (p ^ (k + 2))) * u₀ - 1) := by
      have hsq_term :
          (1 + (((gu.val : ZMod p) * v₀).val : ZMod (p ^ (k + 2))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
            ((c₁ : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) *
              (((-gv).val : ZMod (p ^ (k + 2))) +
                ((-gv).val.choose 2 : ZMod (p ^ (k + 2))) *
                  (v₁.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))) =
          (1 + (((gu.val : ZMod p) * v₀).val : ZMod (p ^ (k + 2))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
            ((c₁ : ZMod (p ^ (k + 2))) * ((-gv).val : ZMod (p ^ (k + 2)))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
        calc
          (1 + (((gu.val : ZMod p) * v₀).val : ZMod (p ^ (k + 2))) *
                (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
              ((c₁ : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) *
                (((-gv).val : ZMod (p ^ (k + 2))) +
                  ((-gv).val.choose 2 : ZMod (p ^ (k + 2))) *
                    (v₁.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)))
            = (1 + (((gu.val : ZMod p) * v₀).val : ZMod (p ^ (k + 2))) *
                  (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
                ((c₁ : ZMod (p ^ (k + 2))) * ((-gv).val : ZMod (p ^ (k + 2)))) *
                  (p : ZMod (p ^ (k + 2))) ^ (k + 1) +
                (1 + (((gu.val : ZMod p) * v₀).val : ZMod (p ^ (k + 2))) *
                  (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
                  (c₁ : ZMod (p ^ (k + 2))) * ((-gv).val.choose 2 : ZMod (p ^ (k + 2))) *
                  (v₁.val : ZMod (p ^ (k + 2))) *
                  ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 := by ring
          _ = _ := by rw [hsq, mul_zero, add_zero]
      have hu_eq' : u₀ * ((gu.val : ZMod (p ^ (k + 2))) +
          (gu.val.choose 2 : ZMod (p ^ (k + 2))) *
            (v₀.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) +
          (1 + (((gu.val : ZMod p) * v₀).val : ZMod (p ^ (k + 2))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
            ((c₁ : ZMod (p ^ (k + 2))) * ((-gv).val : ZMod (p ^ (k + 2)))) *
              (p : ZMod (p ^ (k + 2))) ^ (k + 1) = 1 := by
        rwa [hu₁_cast, hsq_term] at hu_eq
      have hdiff : (gu.val : ZMod (p ^ (k + 2))) * u₀ - 1 =
          (p : ZMod (p ^ (k + 2))) ^ (k + 1) *
            (-(u₀ * (gu.val.choose 2 : ZMod (p ^ (k + 2))) * (v₀.val : ZMod (p ^ (k + 2)))) -
              (1 + (((gu.val : ZMod p) * v₀).val : ZMod (p ^ (k + 2))) *
                  (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
                ((c₁ : ZMod (p ^ (k + 2))) * ((-gv).val : ZMod (p ^ (k + 2))))) := by
        linear_combination hu_eq'
      rw [hdiff]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rcases hdvd_p1 with ⟨q, hq⟩
    have hcast : ((gu.val * u₀.val : ℕ) : ZMod p) = (1 : ZMod p) := by
      have hpn : p ∣ p ^ (k + 2) := dvd_pow_self p (by omega)
      let π := ZMod.castHom hpn (ZMod p)
      have hq' := congrArg π hq
      rw [map_sub, map_mul, map_natCast, map_one, map_mul, map_natCast, ZMod.natCast_self,
        zero_mul, sub_eq_zero] at hq'
      have hu₀_cast : π u₀ = (u₀.val : ZMod p) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val u₀]
        exact map_natCast π u₀.val
      rw [hu₀_cast, ← Nat.cast_mul] at hq'
      exact hq'
    have hcop_p : Nat.Coprime u₀.val p := by
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      have h0 : (u₀.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      rw [Nat.cast_mul, h0, mul_zero] at hcast
      exact one_ne_zero hcast.symm
    exact (ZMod.isUnit_iff_coprime u₀.val (p ^ (k + 2))).mpr (hcop_p.pow_right _) |> fun hu ↦ by
      rwa [ZMod.natCast_zmod_val] at hu
  have hv₁_eq : v₁ = -1 := by
    have hrel : (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
          ModularMaximalCyclicGroup p k)⁻¹ *
        SemidirectProduct.inl (Multiplicative.ofAdd 1) *
        SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) =
        (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ (k + 2)))) :
          ModularMaximalCyclicGroup p k) ^ (1 + p ^ (k + 1)) := by
      have hs_inv :
          (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
            ModularMaximalCyclicGroup p k)⁻¹ =
          SplitMetacyclicGroup.s (p ^ (k + 2)) p
            (ModularMaximalCyclicGroup.scaleUnit p k)
            (ModularMaximalCyclicGroup.scaleUnit_pow p k) := by
        rw [SplitMetacyclicGroup.s_def, ← SemidirectProduct.inr.map_inv]
        congr 1
        apply Multiplicative.toAdd.injective
        simp
      have hs_self :
          (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
            ModularMaximalCyclicGroup p k) =
            (SplitMetacyclicGroup.s (p ^ (k + 2)) p
              (ModularMaximalCyclicGroup.scaleUnit p k)
              (ModularMaximalCyclicGroup.scaleUnit_pow p k))⁻¹ :=
        inv_eq_iff_eq_inv.mp hs_inv
      rw [hs_inv, hs_self, SplitMetacyclicGroup.conj_s_inl,
        ModularMaximalCyclicGroup.val_scaleUnit, mul_one, ← SemidirectProduct.inl.map_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, Nat.cast_add,
        Nat.cast_one, Nat.cast_pow]
    have hFrel := congrArg Φ hrel
    rw [map_mul, map_mul, map_inv, map_pow, hX_eq, hY_eq] at hFrel
    have hinv_Y : (⟨Multiplicative.ofAdd u₁, Multiplicative.ofAdd v₁⟩ :
        ModularMaximalCyclicGroup p k)⁻¹ =
        ⟨Multiplicative.ofAdd (-((1 + ((-v₁).val : ZMod (p ^ (k + 2))) *
            (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * u₁)),
          Multiplicative.ofAdd (-v₁)⟩ := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [modular_mul_mk hp]
      refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_)
        (congrArg Multiplicative.ofAdd ?_)
      · exact neg_add_cancel _
      · ring
    rw [hinv_Y, modular_mul_mk hp, modular_mul_mk hp, ModularMaximalCyclicGroup.pow_mk] at hFrel
    have hu_rel : -((1 + ((-v₁).val : ZMod (p ^ (k + 2))) *
            (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * u₁) +
          (1 + ((-v₁).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * u₀ +
          (1 + ((-v₁ + v₀).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
            u₁ =
        u₀ * (((1 + p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) +
          ((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
            (v₀.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) :=
      Multiplicative.ofAdd.injective (SemidirectProduct.ext_iff.mp hFrel).1
    rcases hdvd_u₁ with ⟨c₁, hc₁⟩
    have hu₁_cast : u₁ = (c₁ : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1) := by
      rw [← ZMod.natCast_zmod_val u₁, hc₁, Nat.cast_mul, Nat.cast_pow, mul_comm]
    have hsq := zmod_pow_k_add_one_sq p k
    have hdvd_p : p ∣ 1 + p ^ (k + 1) - 1 := by
      rw [Nat.add_sub_cancel_left]
      exact dvd_pow_self p (by omega)
    rcases dvd_choose_two_of_dvd_pred hp hp_odd hdvd_p with ⟨q, hq⟩
    have hq0 : ((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
        (p : ZMod (p ^ (k + 2))) ^ (k + 1) = 0 := by
      rw [hq, Nat.cast_mul, mul_comm (p : ZMod (p ^ (k + 2))) (q : ZMod (p ^ (k + 2))),
        mul_assoc, zmod_mul_pow_k_add_one_eq_zero p k, mul_zero]
    rw [hu₁_cast] at hu_rel
    have hsq_term1 :
        -((1 + ((-v₁).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
            ((c₁ : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))) +
          (1 + ((-v₁).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * u₀ +
          (1 + ((-v₁ + v₀).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
            ((c₁ : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) =
        (1 + ((-v₁).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * u₀ := by
      calc
        -((1 + ((-v₁).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
              ((c₁ : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))) +
            (1 + ((-v₁).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * u₀ +
            (1 + ((-v₁ + v₀).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
              ((c₁ : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))
          = (1 + ((-v₁).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) * u₀ +
              (((-v₁ + v₀).val : ZMod (p ^ (k + 2))) - ((-v₁).val : ZMod (p ^ (k + 2)))) *
                (c₁ : ZMod (p ^ (k + 2))) * ((p : ZMod (p ^ (k + 2))) ^ (k + 1)) ^ 2 := by ring
        _ = (1 + ((-v₁).val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) *
              u₀ := by rw [hsq, mul_zero, add_zero]
    have hsimp : u₀ * (1 + ((-v₁).val : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)) =
        u₀ * ((1 + p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) := by
      rw [mul_comm u₀ _, ← hsq_term1, hu_rel]
      have hrhs0 : u₀ * (((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
          (v₀.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)) = 0 := by
        calc
          u₀ * (((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
              (v₀.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1))
            = u₀ * (v₀.val : ZMod (p ^ (k + 2))) *
                (((1 + p ^ (k + 1)).choose 2 : ZMod (p ^ (k + 2))) *
                  (p : ZMod (p ^ (k + 2))) ^ (k + 1)) := by ring
          _ = 0 := by rw [hq0, mul_zero]
      rw [mul_add, hrhs0, add_zero]
    have hcancel := hu₀_unit.mul_right_inj.mp hsimp
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_right_inj] at hcancel
    have hdiff : (((((-v₁).val : ℤ) - 1) * ((p ^ (k + 1) : ℕ) : ℤ) : ℤ) :
        ZMod (p ^ (k + 2))) = 0 := by
      rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_natCast,
        Nat.cast_pow]
      linear_combination hcancel
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiff
    have hpow : ((p ^ (k + 2) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast (by rw [pow_succ'] : p ^ (k + 2) = p * p ^ (k + 1))
    rw [hpow] at hdiff
    have hp_dvd : (p : ℤ) ∣ ((-v₁).val : ℤ) - 1 :=
      Int.dvd_of_mul_dvd_mul_right (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) hdiff
    have hv_mod : ((-v₁).val : ZMod p) = 1 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd
      push_cast at hz
      exact sub_eq_zero.mp hz
    rw [ZMod.natCast_zmod_val] at hv_mod
    exact neg_eq_iff_eq_neg.mp hv_mod
  exact ⟨hu₀_unit, hdvd_u₁, hv₁_eq⟩

private noncomputable def mulAutModularEquivAux (p k : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    MulAut (ModularMaximalCyclicGroup p k) ≃ (ZMod (p ^ (k + 2)))ˣ × ZMod p × ZMod p where
  toFun Φ :=
    let h := mulAut_modular_params_spec p k hp hp_odd Φ
    let X := Φ (SemidirectProduct.inl (Multiplicative.ofAdd 1))
    let Y := Φ (SemidirectProduct.inr (Multiplicative.ofAdd (-1)))
    (h.1.unit, -(Multiplicative.toAdd X.right),
      (((Multiplicative.toAdd Y.left).val / p ^ (k + 1) : ℕ) : ZMod p))
  invFun t := modularAutOfParamsAux p k hp hp_odd t.1 t.2.1 t.2.2
  left_inv Φ := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have h := mulAut_modular_params_spec p k hp hp_odd Φ
    apply modularAutAux_ext hp
    · rw [modularAutOfParamsAux_apply_X]
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
        (Multiplicative.toAdd.injective ?_)
      · rw [toAdd_ofAdd]
        exact h.1.unit_spec
      · rw [toAdd_ofAdd, neg_neg]
    · rw [modularAutOfParamsAux_apply_Y]
      have hdiv : ((Multiplicative.toAdd
          (Φ (SemidirectProduct.inr (Multiplicative.ofAdd (-1)))).left).val / p ^ (k + 1)) < p :=
        Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact ZMod.val_lt _)
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
        (Multiplicative.toAdd.injective ?_)
      · rw [toAdd_ofAdd, ZMod.val_natCast_of_lt hdiv, ← Nat.cast_pow, ← Nat.cast_mul,
          Nat.div_mul_cancel h.2.1, ZMod.natCast_zmod_val]
      · rw [toAdd_ofAdd]
        exact h.2.2.symm
  right_inv t := by
    rcases t with ⟨u, w, c⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    refine Prod.ext (Units.ext ?_) (Prod.ext ?_ ?_)
    · dsimp only
      rw [IsUnit.unit_spec, modularAutOfParamsAux_apply_X]
      simp
    · dsimp only
      rw [modularAutOfParamsAux_apply_X]
      simp
    · dsimp only
      rw [modularAutOfParamsAux_apply_Y]
      change (((Multiplicative.toAdd
        (Multiplicative.ofAdd ((c.val : ZMod (p ^ (k + 2))) *
          (p : ZMod (p ^ (k + 2))) ^ (k + 1)))).val / p ^ (k + 1) : ℕ) : ZMod p) = c
      rw [toAdd_ofAdd]
      have hc_lt : c.val * p ^ (k + 1) < p ^ (k + 2) := by
        rw [show p ^ (k + 2) = p * p ^ (k + 1) by rw [pow_succ']]
        exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt c) (pow_pos hp.pos _)
      have hval : ((c.val : ZMod (p ^ (k + 2))) * (p : ZMod (p ^ (k + 2))) ^ (k + 1)).val =
          c.val * p ^ (k + 1) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast_of_lt hc_lt]
      rw [hval, Nat.mul_div_cancel _ (pow_pos hp.pos _), ZMod.natCast_zmod_val]

private def zmodModToSub {p n : ℕ} (hn : 3 ≤ n) :
    ZMod (p ^ (n - 3 + 2)) ≃+* ZMod (p ^ (n - 1)) :=
  ZMod.ringEquivCongr (congrArg (p ^ ·) (by omega))

private def unitsModToSub {p n : ℕ} (hn : 3 ≤ n) :
    (ZMod (p ^ (n - 3 + 2)))ˣ ≃* (ZMod (p ^ (n - 1)))ˣ :=
  Units.mapEquiv (zmodModToSub hn).toMulEquiv

private lemma zmodCast_eq_symm_ringEquiv {a b : ℕ} [NeZero b] (h : a = b) (x : ZMod b) :
    (ZMod.cast x : ZMod a) = (ZMod.ringEquivCongr h).symm x := by
  subst h
  simp

private lemma val_zmodCast_of_eq {a b : ℕ} [NeZero b] (h : a = b) (x : ZMod b) :
    (ZMod.cast x : ZMod a).val = x.val := by
  subst h
  simp

private lemma zmodCast_eq_symm_zmodModToSub {p n : ℕ} (hp : Nat.Prime p) (hn : 3 ≤ n)
    (x : ZMod (p ^ (n - 1))) :
    (ZMod.cast x : ZMod (p ^ (n - 3 + 2))) = (zmodModToSub hn).symm x :=
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  zmodCast_eq_symm_ringEquiv (congrArg (p ^ ·) (by omega)) x

private lemma val_zmodCast_eq_val {p n : ℕ} (hp : Nat.Prime p) (hn : 3 ≤ n)
    (x : ZMod (p ^ (n - 1))) :
    (ZMod.cast x : ZMod (p ^ (n - 3 + 2))).val = x.val :=
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  val_zmodCast_of_eq (congrArg (p ^ ·) (by omega)) x

/-- Explicit automorphism of `ModularMaximalCyclicGroup p (n - 3)` parameterized by
`(u, w, c) : (ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p`, mapping `(1, 0) ↦ (u.1, -w)` and
`(0, -1) ↦ (c.val * p ^ (n - 2), -1)`. -/
noncomputable def modularAutOfParams (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (u : (ZMod (p ^ (n - 1)))ˣ) (w c : ZMod p) :
    MulAut (ModularMaximalCyclicGroup p (n - 3)) :=
  modularAutOfParamsAux p (n - 3) hp hp_odd ((unitsModToSub hn).symm u) w c

/-- Evaluation of `modularAutOfParams` on `SemidirectProduct.inl (Multiplicative.ofAdd 1)`. -/
@[simp]
theorem modularAutOfParams_apply_X (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (u : (ZMod (p ^ (n - 1)))ˣ) (w c : ZMod p) :
    modularAutOfParams p n hp hp_odd hn u w c
        (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
      ⟨Multiplicative.ofAdd (ZMod.cast u.1), Multiplicative.ofAdd (-w)⟩ := by
  dsimp [modularAutOfParams]
  rw [modularAutOfParamsAux_apply_X]
  refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_) rfl
  exact (zmodCast_eq_symm_zmodModToSub hp hn u.1).symm

/-- Evaluation of `modularAutOfParams` on `SemidirectProduct.inr (Multiplicative.ofAdd (-1))`. -/
theorem modularAutOfParams_apply_Y (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (u : (ZMod (p ^ (n - 1)))ˣ) (w c : ZMod p) :
    modularAutOfParams p n hp hp_odd hn u w c
        (SemidirectProduct.inr (Multiplicative.ofAdd (-1))) =
      ⟨Multiplicative.ofAdd ((c.val : ZMod (p ^ (n - 3 + 2))) *
          (p : ZMod (p ^ (n - 3 + 2))) ^ (n - 2)), Multiplicative.ofAdd (-1)⟩ := by
  change modularAutOfParamsAux p (n - 3) hp hp_odd ((unitsModToSub hn).symm u) w c
      (SemidirectProduct.inr (Multiplicative.ofAdd (-1))) = _
  rw [show n - 2 = n - 3 + 1 by omega]
  exact modularAutOfParamsAux_apply_Y p (n - 3) hp hp_odd ((unitsModToSub hn).symm u) w c

/-- Two automorphisms of `ModularMaximalCyclicGroup p (n - 3)` agree iff they agree on the
canonical generators `(1, 0)` and `(0, -1)`. -/
theorem modularAut_ext {p n : ℕ} (hp : Nat.Prime p)
    {Φ Ψ : MulAut (ModularMaximalCyclicGroup p (n - 3))}
    (hX : Φ (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
      Ψ (SemidirectProduct.inl (Multiplicative.ofAdd 1)))
    (hY : Φ (SemidirectProduct.inr (Multiplicative.ofAdd (-1))) =
      Ψ (SemidirectProduct.inr (Multiplicative.ofAdd (-1)))) : Φ = Ψ :=
  modularAutAux_ext hp hX hY

/-- Explicit bijection between `MulAut (ModularMaximalCyclicGroup p (n - 3))` and parameter triples
`(ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p`. -/
noncomputable def mulAutModularEquiv (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) :
    MulAut (ModularMaximalCyclicGroup p (n - 3)) ≃ (ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p :=
  (mulAutModularEquivAux p (n - 3) hp hp_odd).trans
    (Equiv.prodCongr (unitsModToSub hn).toEquiv (Equiv.refl _))

/-- Evaluation of `(mulAutModularEquiv ...).symm`. -/
@[simp]
theorem mulAutModularEquiv_symm_apply (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (t : (ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p) :
    (mulAutModularEquiv p n hp hp_odd hn).symm t =
      modularAutOfParams p n hp hp_odd hn t.1 t.2.1 t.2.2 := by
  dsimp [mulAutModularEquiv, modularAutOfParams, mulAutModularEquivAux]
  rfl

/-- `MulAut (MetacyclicGroup p n)` is finite for odd prime $p$ and $n \ge 3$. -/
theorem finite_mulAut_metacyclicGroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : Finite (MulAut (MetacyclicGroup p n)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact Finite.of_equiv ((ZMod (p ^ (n - 1)))ˣ × ZMod p × ZMod p)
    ((mulAutModularEquiv p n hp hp_odd hn).symm.trans
      (MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm).toEquiv)

/-- The automorphism group $\mathrm{Aut}(G)$ of `MetacyclicGroup p n` has cardinality
$(p - 1) p^n$ for odd prime $p$ and $n \ge 3$. -/
theorem card_mulAut_metacyclicGroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : Nat.card (MulAut (MetacyclicGroup p n)) = (p - 1) * p ^ n := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (MulAut.congr (metacyclicGroupEquivModular p n hp hn)).toEquiv,
    Nat.card_congr (mulAutModularEquiv p n hp hp_odd hn),
    Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega), Nat.card_zmod]
  have hsub1 : n - 1 - 1 = n - 2 := by omega
  have hpow : p ^ (n - 2) * (p * p) = p ^ n := by
    have hsub : n = (n - 2) + 1 + 1 := by omega
    conv_rhs => rw [hsub]
    rw [pow_succ, pow_succ]
    ring
  rw [hsub1]
  calc
    p ^ (n - 2) * (p - 1) * (p * p) = (p - 1) * (p ^ (n - 2) * (p * p)) := by ring
    _ = (p - 1) * p ^ n := by rw [hpow]

/-- Parameterized automorphism of `MetacyclicGroup p n` corresponding to
`modularAutOfParams`. -/
noncomputable def metacyclicAutOfParams (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (u : (ZMod (p ^ (n - 1)))ˣ) (w c : ZMod p) :
    MulAut (MetacyclicGroup p n) :=
  MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm
    (modularAutOfParams p n hp hp_odd hn u w c)

private lemma metacyclicGroupEquivModular_symm_mk (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n)
    (i : ZMod (p ^ (n - 3 + 2))) (j : ZMod p) :
    (metacyclicGroupEquivModular p n hp hn).symm
        ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ =
      metacyclicX p n ^ i.val * metacyclicY p n ^ (-j).val := by
  have heq : (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ :
      ModularMaximalCyclicGroup p (n - 3)) =
      (SemidirectProduct.inl (Multiplicative.ofAdd 1)) ^ i.val *
        (SemidirectProduct.inr (Multiplicative.ofAdd (-1))) ^ (-j).val :=
    modular_eq_inl_pow_mul_inr_pow p (n - 3) hp
      ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩
  rw [heq, map_mul, map_pow, map_pow,
    ← metacyclicGroupEquivModular_X p n hp hn, ← metacyclicGroupEquivModular_Y p n hp hn,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

/-- Evaluation of `metacyclicAutOfParams` on generator $x$. -/
@[simp]
theorem metacyclicAutOfParams_apply_X (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (u : (ZMod (p ^ (n - 1)))ˣ) (w c : ZMod p) :
    metacyclicAutOfParams p n hp hp_odd hn u w c (metacyclicX p n) =
      metacyclicX p n ^ u.1.val * metacyclicY p n ^ w.val := by
  change (metacyclicGroupEquivModular p n hp hn).symm
    (modularAutOfParams p n hp hp_odd hn u w c
      (metacyclicGroupEquivModular p n hp hn (metacyclicX p n))) = _
  rw [metacyclicGroupEquivModular_X, modularAutOfParams_apply_X,
    metacyclicGroupEquivModular_symm_mk, val_zmodCast_eq_val hp hn, neg_neg]

/-- Evaluation of `metacyclicAutOfParams` on generator $y$. -/
@[simp]
theorem metacyclicAutOfParams_apply_Y (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (u : (ZMod (p ^ (n - 1)))ˣ) (w c : ZMod p) :
    metacyclicAutOfParams p n hp hp_odd hn u w c (metacyclicY p n) =
      metacyclicX p n ^ (c.val * p ^ (n - 2)) * metacyclicY p n := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (n - 3 + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  change (metacyclicGroupEquivModular p n hp hn).symm
    (modularAutOfParams p n hp hp_odd hn u w c
      (metacyclicGroupEquivModular p n hp hn (metacyclicY p n))) = _
  rw [metacyclicGroupEquivModular_Y, modularAutOfParams_apply_Y,
    metacyclicGroupEquivModular_symm_mk, neg_neg, ZMod.val_one, pow_one]
  have hc_lt : c.val * p ^ (n - 2) < p ^ (n - 3 + 2) := by
    have hpow : p ^ (n - 3 + 2) = p * p ^ (n - 2) := by
      have hsub : n - 3 + 2 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ']
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt c) (pow_pos hp.pos _)
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast_of_lt hc_lt]

end ModularAutomorphisms

end Papers.arxiv_1304_4632
