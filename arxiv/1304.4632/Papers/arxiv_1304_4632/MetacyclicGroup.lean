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

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Metacyclic $p$-Group of Order $p^n$

This module formalizes the metacyclic $p$-group $G$ of order $p^n$ ($p$ prime, $n \ge 3$) from
Section 3 of Ben Kane and Andrew Shallue, *Lifting Automorphisms of Quotients by Central
Subgroups* (`arXiv:1304.4632v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1304_4632.metacyclicRels`, `Papers.arxiv_1304_4632.MetacyclicGroup`,
  `Papers.arxiv_1304_4632.metacyclicX`, `Papers.arxiv_1304_4632.metacyclicY`: presentation
  $\langle x, y \mid x^{p^{n-1}}, y^p, y^{-1} x y x^{-(1 + p^{n-2})} \rangle$ and generators.
- `Papers.arxiv_1304_4632.metacyclicToModular`,
  `Papers.arxiv_1304_4632.modularToMetacyclic`,
  `Papers.arxiv_1304_4632.metacyclicGroupEquivModular`: explicit group isomorphism between
  `MetacyclicGroup p n` and the canonical `PaperLib` modular maximal-cyclic group
  `ModularMaximalCyclicGroup p (n - 3)`.
- `Papers.arxiv_1304_4632.card_metacyclicGroup`: cardinality $|G| = p^n$.
- `Papers.arxiv_1304_4632.orderOf_metacyclicX`,
  `Papers.arxiv_1304_4632.orderOf_metacyclicY`: generator orders $\mathrm{ord}(x) = p^{n-1}$
  and $\mathrm{ord}(y) = p$.
- `Papers.arxiv_1304_4632.metacyclicX_mul_metacyclicY_ne`,
  `Papers.arxiv_1304_4632.metacyclicGroup_nonabelian`: non-commutativity of $G$.

## Source correspondence

Corresponds to the definition of the metacyclic $p$-group $G$ at the opening of Section 3 (lines
565–569) of `main.tex` (`arXiv:1304.4632v1`).
-/

public section

namespace Papers.arxiv_1304_4632

section Metacyclic

/-- The three defining relators of the metacyclic $p$-group of order $p^n$:
$x^{p^{n-1}}$, $y^p$, and $y^{-1} x y x^{-(1 + p^{n-2})}$. -/
@[expose]
def metacyclicRels (p n : ℕ) : Fin 3 → FreeGroup (Fin 2) :=
  let x : FreeGroup (Fin 2) := FreeGroup.of 0
  let y : FreeGroup (Fin 2) := FreeGroup.of 1
  ![x ^ (p ^ (n - 1)), y ^ p, y⁻¹ * x * y * x ^ (-((1 + p ^ (n - 2) : ℕ) : ℤ))]

/-- The metacyclic $p$-group $G = \langle x, y \mid x^{p^{n-1}}, y^p, y^{-1} x y x^{-(1+p^{n-2})}
\rangle$. -/
@[expose]
def MetacyclicGroup (p n : ℕ) : Type :=
  PresentedGroup (Set.range (metacyclicRels p n))

instance instGroupMetacyclicGroup (p n : ℕ) : Group (MetacyclicGroup p n) :=
  inferInstanceAs (Group (PresentedGroup (Set.range (metacyclicRels p n))))

instance instInhabitedMetacyclicGroup (p n : ℕ) : Inhabited (MetacyclicGroup p n) :=
  ⟨1⟩

/-- The first generator $x$ of `MetacyclicGroup p n`. -/
@[expose]
def metacyclicX (p n : ℕ) : MetacyclicGroup p n :=
  PresentedGroup.of 0

/-- The second generator $y$ of `MetacyclicGroup p n`. -/
@[expose]
def metacyclicY (p n : ℕ) : MetacyclicGroup p n :=
  PresentedGroup.of 1

private lemma metacyclicX_pow_eq_one (p n : ℕ) :
    metacyclicX p n ^ (p ^ (n - 1)) = 1 := by
  have h : PresentedGroup.mk (Set.range (metacyclicRels p n))
      (FreeGroup.of 0 ^ (p ^ (n - 1))) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self (0 : Fin 3))
  rw [map_pow] at h
  exact h

private lemma metacyclicY_pow_eq_one (p n : ℕ) :
    metacyclicY p n ^ p = 1 := by
  have h : PresentedGroup.mk (Set.range (metacyclicRels p n)) (FreeGroup.of 1 ^ p) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self (1 : Fin 3))
  rw [map_pow] at h
  exact h

private lemma metacyclicY_inv_mul_X_mul_Y (p n : ℕ) :
    (metacyclicY p n)⁻¹ * metacyclicX p n * metacyclicY p n =
      metacyclicX p n ^ (1 + p ^ (n - 2)) := by
  have h : PresentedGroup.mk (Set.range (metacyclicRels p n))
      ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
        FreeGroup.of 0 ^ (-((1 + p ^ (n - 2) : ℕ) : ℤ))) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self (2 : Fin 3))
  simp only [map_mul, map_inv, zpow_neg, zpow_natCast] at h
  change (metacyclicY p n)⁻¹ * metacyclicX p n * metacyclicY p n *
      (metacyclicX p n ^ (1 + p ^ (n - 2)))⁻¹ = 1 at h
  exact eq_of_mul_inv_eq_one h

/-- Universal property criterion for homomorphisms out of `MetacyclicGroup p n`. -/
lemma metacyclic_lift_eq_one {G : Type*} [Group G] (p n : ℕ) (gx gy : G)
    (hx : gx ^ (p ^ (n - 1)) = 1) (hy : gy ^ p = 1)
    (hxy : gy⁻¹ * gx * gy = gx ^ (1 + p ^ (n - 2))) :
    ∀ r ∈ Set.range (metacyclicRels p n),
      FreeGroup.lift (fun i : Fin 2 ↦ if i = 0 then gx else gy) r = 1 := by
  rintro r ⟨⟨_ | _ | _ | i, hi⟩, rfl⟩
  · simp [metacyclicRels, FreeGroup.lift_apply_of, hx]
  · simp [metacyclicRels, FreeGroup.lift_apply_of, hy]
  · have h2 : (⟨0 + 1 + 1, hi⟩ : Fin 3) = 2 := rfl
    rw [h2]
    simp only [metacyclicRels, Fin.isValue, Matrix.cons_val_two]
    norm_num
    rw [hxy, ← zpow_natCast, ← zpow_add]
    convert zpow_zero gx
    push_cast
    ring
  · omega

/-- Forward homomorphism `MetacyclicGroup p n →* ModularMaximalCyclicGroup p (n - 3)`. -/
def metacyclicToModular (p n : ℕ) (hn : 3 ≤ n) :
    MetacyclicGroup p n →* ModularMaximalCyclicGroup p (n - 3) :=
  let gx : ModularMaximalCyclicGroup p (n - 3) :=
    SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let gy : ModularMaximalCyclicGroup p (n - 3) :=
    SemidirectProduct.inr (Multiplicative.ofAdd (-1))
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then gx else gy) <| by
    refine metacyclic_lift_eq_one p n gx gy ?_ ?_ ?_
    · dsimp [gx]
      rw [← map_pow]
      have hpow : (Multiplicative.ofAdd (1 : ZMod (p ^ (n - 3 + 2)))) ^ (p ^ (n - 1)) = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one,
          show n - 1 = n - 3 + 2 by omega, ZMod.natCast_self]
      rw [hpow, map_one]
    · dsimp [gy]
      have hpow : (Multiplicative.ofAdd (-1 : ZMod p)) ^ p = 1 := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      change SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) ^ p = 1
      rw [← SemidirectProduct.inr.map_pow, hpow, map_one]
    · dsimp [gx, gy]
      have hgy_inv :
          (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
            ModularMaximalCyclicGroup p (n - 3))⁻¹ =
          SplitMetacyclicGroup.s (p ^ (n - 3 + 2)) p
            (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
            (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3)) := by
        rw [← SemidirectProduct.inr.map_inv, SplitMetacyclicGroup.s_def]
        congr 1
        apply Multiplicative.toAdd.injective
        simp
      have hgy_self :
          (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
            ModularMaximalCyclicGroup p (n - 3)) =
            (SplitMetacyclicGroup.s (p ^ (n - 3 + 2)) p
              (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
              (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3)))⁻¹ :=
        inv_eq_iff_eq_inv.mp hgy_inv
      calc
        (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
            ModularMaximalCyclicGroup p (n - 3))⁻¹ *
            SemidirectProduct.inl (Multiplicative.ofAdd 1) *
            SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p))
          = SplitMetacyclicGroup.s (p ^ (n - 3 + 2)) p
              (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
              (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3)) *
              SemidirectProduct.inl (Multiplicative.ofAdd 1) *
              (SplitMetacyclicGroup.s (p ^ (n - 3 + 2)) p
                (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
                (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3)))⁻¹ := by
            rw [hgy_inv, hgy_self]
        _ = SemidirectProduct.inl (Multiplicative.ofAdd (1 + (p : ZMod (p ^ (n - 3 + 2))) ^
              (n - 3 + 1))) := by
            rw [SplitMetacyclicGroup.conj_s_inl, ModularMaximalCyclicGroup.val_scaleUnit, mul_one]
        _ = SemidirectProduct.inl (Multiplicative.ofAdd 1) ^ (1 + p ^ (n - 2)) := by
            rw [← map_pow]
            congr 1
            apply Multiplicative.toAdd.injective
            rw [toAdd_ofAdd, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, Nat.cast_add,
              Nat.cast_one, Nat.cast_pow, show n - 2 = n - 3 + 1 by omega]

/-- Image of generator $x$ under `metacyclicToModular`. -/
@[simp]
theorem metacyclicToModular_X (p n : ℕ) (hn : 3 ≤ n) :
    metacyclicToModular p n hn (metacyclicX p n) =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
  dsimp [metacyclicToModular]
  exact PresentedGroup.toGroup.of _ (x := 0)

/-- Image of generator $y$ under `metacyclicToModular`. -/
@[simp]
theorem metacyclicToModular_Y (p n : ℕ) (hn : 3 ≤ n) :
    metacyclicToModular p n hn (metacyclicY p n) =
      SemidirectProduct.inr (Multiplicative.ofAdd (-1)) := by
  dsimp [metacyclicToModular]
  exact PresentedGroup.toGroup.of _ (x := 1)

private def modularLeftHom (p n : ℕ) (hn : 3 ≤ n) :
    Multiplicative (ZMod (p ^ (n - 3 + 2))) →* MetacyclicGroup p n :=
  (ZMod.lift (p ^ (n - 3 + 2))
    ⟨zmultiplesHom (Additive (MetacyclicGroup p n)) (Additive.ofMul (metacyclicX p n)), by
      apply Additive.toMul.injective
      simp only [zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, toMul_zero,
        show n - 3 + 2 = n - 1 by omega, zpow_natCast]
      exact metacyclicX_pow_eq_one p n⟩).toMultiplicativeLeft

private lemma modularLeftHom_ofAdd_intCast (p n : ℕ) (hn : 3 ≤ n) (z : ℤ) :
    modularLeftHom p n hn (Multiplicative.ofAdd (z : ZMod (p ^ (n - 3 + 2)))) =
      metacyclicX p n ^ z := by
  change Additive.toMul (ZMod.lift (p ^ (n - 3 + 2)) _ (z : ZMod (p ^ (n - 3 + 2)))) = _
  rw [ZMod.lift_coe]
  simp

private def modularRightHom (p n : ℕ) :
    Multiplicative (ZMod p) →* MetacyclicGroup p n :=
  (ZMod.lift p
    ⟨zmultiplesHom (Additive (MetacyclicGroup p n)) (Additive.ofMul (metacyclicY p n)⁻¹), by
      apply Additive.toMul.injective
      simp only [zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, toMul_zero, zpow_natCast,
        inv_pow, metacyclicY_pow_eq_one, inv_one]⟩).toMultiplicativeLeft

private lemma modularRightHom_ofAdd_intCast (p n : ℕ) (z : ℤ) :
    modularRightHom p n (Multiplicative.ofAdd (z : ZMod p)) = (metacyclicY p n)⁻¹ ^ z := by
  change Additive.toMul (ZMod.lift p _ (z : ZMod p)) = _
  rw [ZMod.lift_coe]
  simp

private lemma zmod_mul_lift_ext {m : ℕ} {H : Type*} [Group H]
    (ψ₁ ψ₂ : Multiplicative (ZMod m) →* H)
    (h1 : ψ₁ (Multiplicative.ofAdd 1) = ψ₂ (Multiplicative.ofAdd 1)) : ψ₁ = ψ₂ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  have hx : x = (Multiplicative.ofAdd (1 : ZMod m)) ^ z := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, hz]
  rw [hx, map_zpow, map_zpow, h1]

/-- Backward homomorphism `ModularMaximalCyclicGroup p (n - 3) →* MetacyclicGroup p n`. -/
def modularToMetacyclic (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    ModularMaximalCyclicGroup p (n - 3) →* MetacyclicGroup p n :=
  SemidirectProduct.lift (modularLeftHom p n hn) (modularRightHom p n) <| by
    have hact1 :
        ∀ x : Multiplicative (ZMod (p ^ (n - 3 + 2))),
          modularLeftHom p n hn
              (SplitMetacyclicGroup.action (p ^ (n - 3 + 2)) p
                (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
                (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))
                (Multiplicative.ofAdd 1) x) =
            MulAut.conj (modularRightHom p n (Multiplicative.ofAdd 1))
              (modularLeftHom p n hn x) := by
      intro x
      change ((modularLeftHom p n hn).comp
          (SplitMetacyclicGroup.action (p ^ (n - 3 + 2)) p
            (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
            (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))
            (Multiplicative.ofAdd 1)).toMonoidHom) x =
        ((MulAut.conj (modularRightHom p n (Multiplicative.ofAdd 1))).toMonoidHom.comp
          (modularLeftHom p n hn)) x
      congr 1
      refine zmod_mul_lift_ext _ _ ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
      rw [SplitMetacyclicGroup.action_ofAdd_one, ModularMaximalCyclicGroup.val_scaleUnit, mul_one,
        show (1 + (p : ZMod (p ^ (n - 3 + 2))) ^ (n - 3 + 1)) =
          (((1 + p ^ (n - 2) : ℕ) : ℤ) : ZMod (p ^ (n - 3 + 2))) by
          push_cast [show n - 3 + 1 = n - 2 by omega]; rfl,
        modularLeftHom_ofAdd_intCast,
        show (1 : ZMod (p ^ (n - 3 + 2))) = ((1 : ℤ) : ZMod (p ^ (n - 3 + 2))) by simp,
        modularLeftHom_ofAdd_intCast,
        show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp,
        modularRightHom_ofAdd_intCast]
      rw [zpow_one, zpow_one, MulAut.conj_apply, inv_inv, metacyclicY_inv_mul_X_mul_Y,
        zpow_natCast]
    have hnat : ∀ (r : ℕ) (x : Multiplicative (ZMod (p ^ (n - 3 + 2)))),
        modularLeftHom p n hn
            (SplitMetacyclicGroup.action (p ^ (n - 3 + 2)) p
              (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
              (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))
              ((Multiplicative.ofAdd 1) ^ r) x) =
          MulAut.conj (modularRightHom p n ((Multiplicative.ofAdd 1) ^ r))
            (modularLeftHom p n hn x) := fun r ↦ by
      induction r with
      | zero => intro x; simp
      | succ r ih =>
        intro x
        have hmul := (SplitMetacyclicGroup.action (p ^ (n - 3 + 2)) p
          (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
          (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))).map_mul
          (Multiplicative.ofAdd 1) ((Multiplicative.ofAdd 1) ^ r)
        have hrmul : modularRightHom p n (Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1) ^ r) =
            modularRightHom p n (Multiplicative.ofAdd 1) *
              modularRightHom p n ((Multiplicative.ofAdd 1) ^ r) :=
          (modularRightHom p n).map_mul _ _
        rw [pow_succ' _ r, hmul, hrmul, MulAut.mul_apply, hact1, ih, map_mul, MulAut.mul_apply]
    intro g
    ext x
    have : NeZero p := ⟨hp.ne_zero⟩
    have hg : g = (Multiplicative.ofAdd (1 : ZMod p)) ^ (Multiplicative.toAdd g).val := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hg]
    exact hnat (Multiplicative.toAdd g).val x

/-- Evaluation of `modularToMetacyclic` on `SemidirectProduct.inl (ofAdd 1)`. -/
@[simp]
theorem modularToMetacyclic_inl_one (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    modularToMetacyclic p n hp hn (SemidirectProduct.inl (Multiplicative.ofAdd 1)) =
      metacyclicX p n := by
  dsimp [modularToMetacyclic]
  rw [SemidirectProduct.lift_inl,
    show (1 : ZMod (p ^ (n - 3 + 2))) = ((1 : ℤ) : ZMod (p ^ (n - 3 + 2))) by simp,
    modularLeftHom_ofAdd_intCast, zpow_one]

/-- Evaluation of `modularToMetacyclic` on `SemidirectProduct.inr (ofAdd (-1))`. -/
theorem modularToMetacyclic_inr_neg_one (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    modularToMetacyclic p n hp hn (SemidirectProduct.inr (Multiplicative.ofAdd (-1))) =
      metacyclicY p n := by
  dsimp [modularToMetacyclic]
  rw [SemidirectProduct.lift_inr, map_inv,
    show (Multiplicative.ofAdd (1 : ZMod p)) = Multiplicative.ofAdd ((1 : ℤ) : ZMod p) by simp,
    modularRightHom_ofAdd_intCast, zpow_one, inv_inv]

/-- Explicit group isomorphism `MetacyclicGroup p n ≃* ModularMaximalCyclicGroup p (n - 3)`
mapping $x \mapsto (1, 0)$ and $y \mapsto (0, -1)$. -/
def metacyclicGroupEquivModular (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    MetacyclicGroup p n ≃* ModularMaximalCyclicGroup p (n - 3) :=
  MonoidHom.toMulEquiv
    (metacyclicToModular p n hn)
    (modularToMetacyclic p n hp hn)
    (by
      apply PresentedGroup.ext
      rintro ⟨_ | _ | i, hi⟩
      · change modularToMetacyclic p n hp hn (metacyclicToModular p n hn (metacyclicX p n)) =
          metacyclicX p n
        rw [metacyclicToModular_X, modularToMetacyclic_inl_one]
      · change modularToMetacyclic p n hp hn (metacyclicToModular p n hn (metacyclicY p n)) =
          metacyclicY p n
        rw [metacyclicToModular_Y, modularToMetacyclic_inr_neg_one]
      · omega)
    (by
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero (p ^ (n - 3 + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      ext g
      · have hdecomp : g =
            (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ (n - 3 + 2)))) :
              ModularMaximalCyclicGroup p (n - 3)) ^ (Multiplicative.toAdd g.left).val *
            (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
              ModularMaximalCyclicGroup p (n - 3)) ^ (-Multiplicative.toAdd g.right).val := by
          rw [← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inr.map_pow]
          have hl : (Multiplicative.ofAdd (1 : ZMod (p ^ (n - 3 + 2)))) ^
              (Multiplicative.toAdd g.left).val = g.left := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
          have hr : (Multiplicative.ofAdd (-1 : ZMod p)) ^
              (-Multiplicative.toAdd g.right).val = g.right := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_neg_one, ZMod.natCast_zmod_val, neg_neg]
          rw [hl, hr, SemidirectProduct.inl_left_mul_inr_right]
        have hfix : ((metacyclicToModular p n hn).comp
            (modularToMetacyclic p n hp hn)) g = g := by
          conv_lhs => rw [hdecomp]
          simp only [MonoidHom.comp_apply, map_mul, map_pow,
            modularToMetacyclic_inl_one, modularToMetacyclic_inr_neg_one,
            metacyclicToModular_X, metacyclicToModular_Y]
          rw [← hdecomp]
        exact congrArg (fun x ↦ Multiplicative.toAdd x.left) hfix
      · have hdecomp : g =
            (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ (n - 3 + 2)))) :
              ModularMaximalCyclicGroup p (n - 3)) ^ (Multiplicative.toAdd g.left).val *
            (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
              ModularMaximalCyclicGroup p (n - 3)) ^ (-Multiplicative.toAdd g.right).val := by
          rw [← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inr.map_pow]
          have hl : (Multiplicative.ofAdd (1 : ZMod (p ^ (n - 3 + 2)))) ^
              (Multiplicative.toAdd g.left).val = g.left := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
          have hr : (Multiplicative.ofAdd (-1 : ZMod p)) ^
              (-Multiplicative.toAdd g.right).val = g.right := by
            apply Multiplicative.toAdd.injective
            rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_neg_one, ZMod.natCast_zmod_val, neg_neg]
          rw [hl, hr, SemidirectProduct.inl_left_mul_inr_right]
        have hfix : ((metacyclicToModular p n hn).comp
            (modularToMetacyclic p n hp hn)) g = g := by
          conv_lhs => rw [hdecomp]
          simp only [MonoidHom.comp_apply, map_mul, map_pow,
            modularToMetacyclic_inl_one, modularToMetacyclic_inr_neg_one,
            metacyclicToModular_X, metacyclicToModular_Y]
          rw [← hdecomp]
        exact congrArg (fun x ↦ Multiplicative.toAdd x.right) hfix)

/-- Image of generator $x$ under `metacyclicGroupEquivModular`. -/
@[simp]
theorem metacyclicGroupEquivModular_X (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    metacyclicGroupEquivModular p n hp hn (metacyclicX p n) =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) :=
  metacyclicToModular_X p n hn

/-- Image of generator $y$ under `metacyclicGroupEquivModular`. -/
@[simp]
theorem metacyclicGroupEquivModular_Y (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    metacyclicGroupEquivModular p n hp hn (metacyclicY p n) =
      SemidirectProduct.inr (Multiplicative.ofAdd (-1)) :=
  metacyclicToModular_Y p n hn

/-- The cardinality of `MetacyclicGroup p n` is $p^n$. -/
theorem card_metacyclicGroup (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    Nat.card (MetacyclicGroup p n) = p ^ n := by
  rw [Nat.card_congr (metacyclicGroupEquivModular p n hp hn).toEquiv,
    ModularMaximalCyclicGroup.nat_card, show n - 3 + 3 = n by omega]

/-- The order of the generator $x$ in `MetacyclicGroup p n` is $p^{n-1}$. -/
theorem orderOf_metacyclicX (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    orderOf (metacyclicX p n) = p ^ (n - 1) := by
  have : NeZero (p ^ (n - 3 + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← MulEquiv.orderOf_eq (metacyclicGroupEquivModular p n hp hn),
    metacyclicGroupEquivModular_X, orderOf_injective _ SemidirectProduct.inl_injective,
    orderOf_eq_iff (pow_pos hp.pos _)]
  refine ⟨?_, ?_⟩
  · apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one,
      show n - 1 = n - 3 + 2 by omega, ZMod.natCast_self]
  · intro m hm hm0 hm1
    have h0 : (m : ZMod (p ^ (n - 3 + 2))) = 0 := by
      have h := congrArg Multiplicative.toAdd hm1
      simpa [toAdd_pow, nsmul_eq_mul] using h
    have hdvd : p ^ (n - 3 + 2) ∣ m := (ZMod.natCast_eq_zero_iff m (p ^ (n - 3 + 2))).mp h0
    rw [show n - 3 + 2 = n - 1 by omega] at hdvd
    exact Nat.lt_irrefl m (Nat.lt_of_lt_of_le hm (Nat.le_of_dvd hm0 hdvd))

/-- The order of the generator $y$ in `MetacyclicGroup p n` is $p$. -/
theorem orderOf_metacyclicY (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    orderOf (metacyclicY p n) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← MulEquiv.orderOf_eq (metacyclicGroupEquivModular p n hp hn),
    metacyclicGroupEquivModular_Y, orderOf_injective _ SemidirectProduct.inr_injective,
    orderOf_eq_iff hp.pos]
  refine ⟨?_, ?_⟩
  · apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · intro m hm hm0 hm1
    have h0 : (m : ZMod p) = 0 := by
      have h := congrArg Multiplicative.toAdd hm1
      rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_neg_one, neg_eq_zero] at h
      exact h
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
    exact Nat.lt_irrefl m (Nat.lt_of_lt_of_le hm (Nat.le_of_dvd hm0 hdvd))

/-- The generators $x$ and $y$ of `MetacyclicGroup p n` do not commute. -/
theorem metacyclicX_mul_metacyclicY_ne (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    metacyclicX p n * metacyclicY p n ≠ metacyclicY p n * metacyclicX p n := by
  intro h
  have h1 := congrArg (metacyclicGroupEquivModular p n hp hn) h
  rw [map_mul, map_mul, metacyclicGroupEquivModular_X, metacyclicGroupEquivModular_Y] at h1
  let s := SplitMetacyclicGroup.s (p ^ (n - 3 + 2)) p
    (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
    (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3))
  have hs_inv :
      (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ZMod p)) :
        ModularMaximalCyclicGroup p (n - 3)) = s⁻¹ := by
    dsimp [s]
    rw [SplitMetacyclicGroup.s_def, ← SemidirectProduct.inr.map_inv]
  have hconj : s * SemidirectProduct.inl (Multiplicative.ofAdd 1) * s⁻¹ =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
    rw [hs_inv] at h1
    calc
      s * SemidirectProduct.inl (Multiplicative.ofAdd 1) * s⁻¹
        = s * (SemidirectProduct.inl (Multiplicative.ofAdd 1) * s⁻¹) := mul_assoc _ _ _
      _ = s * (s⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd 1)) := by rw [h1]
      _ = SemidirectProduct.inl (Multiplicative.ofAdd 1) := by group
  dsimp [s] at hconj
  rw [SplitMetacyclicGroup.conj_s_inl, ModularMaximalCyclicGroup.val_scaleUnit, mul_one] at hconj
  have hpow0 : ((p : ZMod (p ^ (n - 3 + 2))) ^ (n - 3 + 1)) = 0 := by
    have hadd := Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective hconj)
    simpa [add_eq_left] using hadd
  have hdvd : p ^ (n - 3 + 2) ∣ p ^ (n - 3 + 1) :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hpow0)
  have hle : n - 3 + 2 ≤ n - 3 + 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  omega

/-- `MetacyclicGroup p n` is non-abelian for any prime $p$ and $n \ge 3$. -/
theorem metacyclicGroup_nonabelian (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    ¬ IsMulCommutative (MetacyclicGroup p n) := by
  intro ⟨hc⟩
  exact ModularMaximalCyclicGroup.not_isMulCommutative hp (n - 3)
    ⟨⟨fun a b ↦ (metacyclicGroupEquivModular p n hp hn).symm.injective (by
      rw [map_mul, map_mul]
      exact hc.comm _ _)⟩⟩

end Metacyclic

end Papers.arxiv_1304_4632
