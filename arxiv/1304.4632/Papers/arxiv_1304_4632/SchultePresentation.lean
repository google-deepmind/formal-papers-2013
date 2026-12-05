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

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Schulte's Presentation and Centrality of $z = x_3^{p-1}$

This module formalizes Schulte's 6-relation presentation $A$ for $\mathrm{Aut}(G)$ from Section 3
of Ben Kane and Andrew Shallue, *Lifting Automorphisms of Quotients by Central Subgroups*
(`arXiv:1304.4632v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1304_4632.schulteRels`, `Papers.arxiv_1304_4632.SchulteAutGroup`,
  `Papers.arxiv_1304_4632.schulteX1`, `Papers.arxiv_1304_4632.schulteX2`,
  `Papers.arxiv_1304_4632.schulteX3`, `Papers.arxiv_1304_4632.schulteZ`: Schulte's 6-relation
  presentation and distinguished element $z = x_3^{p-1}$.
- `Papers.arxiv_1304_4632.schulte_lift_eq_one`: universal property for homomorphisms out of
  `SchulteAutGroup p n a aInv j k`.
- `Papers.arxiv_1304_4632.schulteZ_mem_center`: proof that $z = x_3^{p-1} \in Z(A)$ when $p$ is
  an odd prime, $n \ge 3$, $a$ generates $(\mathbb{Z}/p^{n-1}\mathbb{Z})^\times$,
  $a \cdot a^{-1} \equiv 1 \pmod{p}$, and $p \mid j \lor p \mid k$.
- `Papers.arxiv_1304_4632.schulteZ_not_mem_center_counterexample`: explicit permutation
  counterexample on `Fin 9` showing that $z \notin Z(A)$ for $(p, n, a, a^{-1}, j, k) =
  (3, 3, 2, 2, 1, 2)$ when $p \nmid j$ and $p \nmid k$.

## Source correspondence

Corresponds to Schulte's presentation and centrality claim in Section 3 (lines 571–592) of
`main.tex` (`arXiv:1304.4632v1`).

## Formalization Notes

In `main.tex` (Section 3, lines 583–591), the text states that $a$
generates $(\mathbb{Z}/p^{n-2}\mathbb{Z})^\times$ rather than
$(\mathbb{Z}/p^{n-1}\mathbb{Z})^\times$ (later stated accurately at line 716), and asserts
$\langle x_3^{p-1} \rangle \subseteq Z(A)$ directly from the presentation relations without noting
that $p \mid j$ or $p \mid k$ is required (`schulteZ_not_mem_center_counterexample` exhibits
$x_3^2 \notin Z(A)$ at $(3, 3, 2, 2, 1, 2)$).
-/

public section

namespace Papers.arxiv_1304_4632

section SchultePresentation

/-- The six defining relators of Schulte's presentation for $\mathrm{Aut}(G)$. -/
@[expose]
def schulteRels (p n : ℕ) (a aInv j k : ℤ) : Fin 6 → FreeGroup (Fin 3) :=
  let x₁ : FreeGroup (Fin 3) := FreeGroup.of 0
  let x₂ : FreeGroup (Fin 3) := FreeGroup.of 1
  let x₃ : FreeGroup (Fin 3) := FreeGroup.of 2
  let w : ℤ := ((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)
  ![x₁ ^ p,
    x₂ ^ p,
    x₃ ^ ((p - 1) * p ^ (n - 2)),
    x₁ ^ (-a) * x₃⁻¹ * x₁ * x₃ * x₃ ^ (j * w),
    x₂ ^ (-aInv) * x₃⁻¹ * x₂ * x₃ * x₃ ^ (k * w),
    x₁⁻¹ * x₂⁻¹ * x₁ * x₂ * x₃ ^ (-w)]

/-- Schulte's finitely presented group $A$ for $\mathrm{Aut}(G)$. -/
@[expose]
def SchulteAutGroup (p n : ℕ) (a aInv j k : ℤ) : Type :=
  PresentedGroup (Set.range (schulteRels p n a aInv j k))

instance instGroupSchulteAutGroup (p n : ℕ) (a aInv j k : ℤ) :
    Group (SchulteAutGroup p n a aInv j k) :=
  inferInstanceAs (Group (PresentedGroup (Set.range (schulteRels p n a aInv j k))))

instance instInhabitedSchulteAutGroup (p n : ℕ) (a aInv j k : ℤ) :
    Inhabited (SchulteAutGroup p n a aInv j k) :=
  ⟨1⟩

/-- First generator $x_1$ of `SchulteAutGroup`. -/
@[expose]
def schulteX1 (p n : ℕ) (a aInv j k : ℤ) : SchulteAutGroup p n a aInv j k :=
  PresentedGroup.of 0

/-- Second generator $x_2$ of `SchulteAutGroup`. -/
@[expose]
def schulteX2 (p n : ℕ) (a aInv j k : ℤ) : SchulteAutGroup p n a aInv j k :=
  PresentedGroup.of 1

/-- Third generator $x_3$ of `SchulteAutGroup`. -/
@[expose]
def schulteX3 (p n : ℕ) (a aInv j k : ℤ) : SchulteAutGroup p n a aInv j k :=
  PresentedGroup.of 2

/-- Element $z = x_3^{p-1}$ of `SchulteAutGroup`. -/
@[expose]
def schulteZ (p n : ℕ) (a aInv j k : ℤ) : SchulteAutGroup p n a aInv j k :=
  schulteX3 p n a aInv j k ^ (p - 1)

/-- Universal property criterion for homomorphisms out of `SchulteAutGroup`. -/
lemma schulte_lift_eq_one {G : Type*} [Group G] (p n : ℕ) (a aInv j k : ℤ) (g₁ g₂ g₃ : G)
    (h1 : g₁ ^ p = 1) (h2 : g₂ ^ p = 1) (h3 : g₃ ^ ((p - 1) * p ^ (n - 2)) = 1)
    (h4 : g₃⁻¹ * g₁ * g₃ = g₁ ^ a * g₃ ^ (-(j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))))
    (h5 : g₃⁻¹ * g₂ * g₃ = g₂ ^ aInv * g₃ ^ (-(k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))))
    (h6 : g₁⁻¹ * g₂⁻¹ * g₁ * g₂ = g₃ ^ (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) :
    ∀ r ∈ Set.range (schulteRels p n a aInv j k),
      FreeGroup.lift (fun i : Fin 3 ↦ if i = 0 then g₁ else if i = 1 then g₂ else g₃) r = 1 := by
  rintro r ⟨⟨_ | _ | _ | _ | _ | _ | i, hi⟩, rfl⟩
  · simp [schulteRels, FreeGroup.lift_apply_of, h1]
  · simp [schulteRels, FreeGroup.lift_apply_of, h2]
  · simp [schulteRels, FreeGroup.lift_apply_of, h3]
  · have hidx : (⟨3, hi⟩ : Fin 6) = 3 := rfl
    have hrel : schulteRels p n a aInv j k 3 =
        (FreeGroup.of (0 : Fin 3)) ^ (-a) * (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 *
          FreeGroup.of 2 *
          (FreeGroup.of 2) ^ (j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) := rfl
    rw [hidx, hrel]
    simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
    norm_num
    rw [show (g₁ ^ a)⁻¹ * g₃⁻¹ * g₁ * g₃ = (g₁ ^ a)⁻¹ * (g₃⁻¹ * g₁ * g₃) by group, h4]
    group
  · have hidx : (⟨4, hi⟩ : Fin 6) = 4 := rfl
    have hrel : schulteRels p n a aInv j k 4 =
        (FreeGroup.of (1 : Fin 3)) ^ (-aInv) * (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 *
          FreeGroup.of 2 *
          (FreeGroup.of 2) ^ (k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) := rfl
    rw [hidx, hrel]
    simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
    norm_num
    rw [show (g₂ ^ aInv)⁻¹ * g₃⁻¹ * g₂ * g₃ = (g₂ ^ aInv)⁻¹ * (g₃⁻¹ * g₂ * g₃) by group, h5]
    group
  · have hidx : (⟨5, hi⟩ : Fin 6) = 5 := rfl
    have hrel : schulteRels p n a aInv j k 5 =
        (FreeGroup.of (0 : Fin 3))⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
          (FreeGroup.of 2) ^ (-(((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) := rfl
    rw [hidx, hrel]
    simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of]
    norm_num
    rw [h6, mul_inv_cancel]
  · omega

/-- The $p$-th power of $x_1$ is trivial in `SchulteAutGroup`. -/
theorem schulteX1_pow (p n : ℕ) (a aInv j k : ℤ) :
    schulteX1 p n a aInv j k ^ p = 1 := by
  have h : PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
      (FreeGroup.of 0 ^ p) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self (0 : Fin 6))
  rw [map_pow] at h
  exact h

/-- The $p$-th power of $x_2$ is trivial in `SchulteAutGroup`. -/
theorem schulteX2_pow (p n : ℕ) (a aInv j k : ℤ) :
    schulteX2 p n a aInv j k ^ p = 1 := by
  have h : PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
      (FreeGroup.of 1 ^ p) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self (1 : Fin 6))
  rw [map_pow] at h
  exact h

/-- The $p^{n-2}$-th power of $z = x_3^{p-1}$ is trivial in `SchulteAutGroup`. -/
theorem schulteZ_pow (p n : ℕ) (a aInv j k : ℤ) :
    schulteZ p n a aInv j k ^ (p ^ (n - 2)) = 1 := by
  have h : PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
      (FreeGroup.of 2 ^ ((p - 1) * p ^ (n - 2))) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self (2 : Fin 6))
  rw [map_pow, pow_mul] at h
  exact h

/-- Conjugation relation $x_3^{-1} x_1 x_3 = x_1^a x_3^{-j(p-1)p^{n-3}}$ in `SchulteAutGroup`. -/
theorem schulteX3_inv_mul_X1_mul_X3 (p n : ℕ) (a aInv j k : ℤ) :
    (schulteX3 p n a aInv j k)⁻¹ * schulteX1 p n a aInv j k * schulteX3 p n a aInv j k =
      schulteX1 p n a aInv j k ^ a *
        schulteX3 p n a aInv j k ^ (-(j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) := by
  have hrel : schulteRels p n a aInv j k 3 =
      (FreeGroup.of (0 : Fin 3)) ^ (-a) * (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 *
        (FreeGroup.of 2) ^ (j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) := rfl
  have h : PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
      (schulteRels p n a aInv j k 3) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self (3 : Fin 6))
  rw [hrel] at h
  simp only [map_mul, map_inv, map_zpow] at h
  change schulteX1 p n a aInv j k ^ (-a) * (schulteX3 p n a aInv j k)⁻¹ *
      schulteX1 p n a aInv j k * schulteX3 p n a aInv j k *
      schulteX3 p n a aInv j k ^ (j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) = 1 at h
  calc
    (schulteX3 p n a aInv j k)⁻¹ * schulteX1 p n a aInv j k * schulteX3 p n a aInv j k
      = schulteX1 p n a aInv j k ^ a *
          (schulteX1 p n a aInv j k ^ (-a) * (schulteX3 p n a aInv j k)⁻¹ *
            schulteX1 p n a aInv j k * schulteX3 p n a aInv j k *
            schulteX3 p n a aInv j k ^ (j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) *
          schulteX3 p n a aInv j k ^ (-(j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) := by group
    _ = schulteX1 p n a aInv j k ^ a *
          schulteX3 p n a aInv j k ^ (-(j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) := by
        rw [h, mul_one]

/-- Conjugation relation $x_3^{-1} x_2 x_3 = x_2^{a^{-1}} x_3^{-k(p-1)p^{n-3}}$ in
`SchulteAutGroup`. -/
theorem schulteX3_inv_mul_X2_mul_X3 (p n : ℕ) (a aInv j k : ℤ) :
    (schulteX3 p n a aInv j k)⁻¹ * schulteX2 p n a aInv j k * schulteX3 p n a aInv j k =
      schulteX2 p n a aInv j k ^ aInv *
        schulteX3 p n a aInv j k ^ (-(k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) := by
  have hrel : schulteRels p n a aInv j k 4 =
      (FreeGroup.of (1 : Fin 3)) ^ (-aInv) * (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 *
        FreeGroup.of 2 *
        (FreeGroup.of 2) ^ (k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) := rfl
  have h : PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
      (schulteRels p n a aInv j k 4) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self (4 : Fin 6))
  rw [hrel] at h
  simp only [map_mul, map_inv, map_zpow] at h
  change schulteX2 p n a aInv j k ^ (-aInv) * (schulteX3 p n a aInv j k)⁻¹ *
      schulteX2 p n a aInv j k * schulteX3 p n a aInv j k *
      schulteX3 p n a aInv j k ^ (k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) = 1 at h
  calc
    (schulteX3 p n a aInv j k)⁻¹ * schulteX2 p n a aInv j k * schulteX3 p n a aInv j k
      = schulteX2 p n a aInv j k ^ aInv *
          (schulteX2 p n a aInv j k ^ (-aInv) * (schulteX3 p n a aInv j k)⁻¹ *
            schulteX2 p n a aInv j k * schulteX3 p n a aInv j k *
            schulteX3 p n a aInv j k ^ (k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) *
          schulteX3 p n a aInv j k ^ (-(k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) := by group
    _ = schulteX2 p n a aInv j k ^ aInv *
          schulteX3 p n a aInv j k ^ (-(k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) := by
        rw [h, mul_one]

/-- Commutator identity $[x_1, x_2] = z^{p^{n-3}}$ in `SchulteAutGroup`. -/
theorem schulte_comm_X1_X2 (p n : ℕ) (hp : 1 ≤ p) (a aInv j k : ℤ) :
    (schulteX1 p n a aInv j k)⁻¹ * (schulteX2 p n a aInv j k)⁻¹ *
      schulteX1 p n a aInv j k * schulteX2 p n a aInv j k =
      schulteZ p n a aInv j k ^ (p ^ (n - 3)) := by
  have hrel : schulteRels p n a aInv j k 5 =
      (FreeGroup.of (0 : Fin 3))⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 2) ^ (-(((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) := rfl
  have h : PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
      (schulteRels p n a aInv j k 5) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_range_self (5 : Fin 6))
  rw [hrel] at h
  simp only [map_mul, map_inv, map_zpow] at h
  have hw : (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) = (((p - 1) * p ^ (n - 3) : ℕ) : ℤ) := by
    push_cast [hp]
    rfl
  change (schulteX1 p n a aInv j k)⁻¹ * (schulteX2 p n a aInv j k)⁻¹ *
      schulteX1 p n a aInv j k * schulteX2 p n a aInv j k *
      schulteX3 p n a aInv j k ^ (-(((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) = 1 at h
  rw [hw, zpow_neg, zpow_natCast] at h
  have heq := eq_of_mul_inv_eq_one h
  rw [heq, schulteZ, ← pow_mul]

private lemma one_add_pow_of_sq_zero {R : Type*} [CommRing R] {s : R} (hs : s ^ 2 = 0) (m : ℕ) :
    (1 + s) ^ m = 1 + (m : R) * s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    calc
      (1 + (m : R) * s) * (1 + s) = 1 + ((m : R) + 1) * s + (m : R) * s ^ 2 := by ring
      _ = 1 + ((m + 1 : ℕ) : R) * s := by rw [hs, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]

private lemma zmod_prime_pow_sub_one {p : ℕ} (hp : Nat.Prime p) {x : ZMod p} (hx : x ≠ 0) :
    x ^ (p - 1) = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let u : (ZMod p)ˣ := (isUnit_iff_ne_zero.mpr hx).unit
  have hu : (u : ZMod p) = x := IsUnit.unit_spec _
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rw [← hu, ← Units.val_pow_eq_pow_val, ← hcard, pow_card_eq_one, Units.val_one]

private lemma pow_prime_pow_eq_one_of_zmod_eq_one (p m k : ℕ) (hm : m = k + 1)
    (_hp : Nat.Prime p) (a : ℤ) (ha : (a : ZMod p) = 1) :
    (a : ZMod (p ^ m)) ^ (p ^ k) = 1 := by
  subst hm
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_zero, pow_one]
    exact ha
  | succ k ih =>
    have hdvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ a ^ (p ^ k) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ih, sub_self]
    rcases hdvd with ⟨t, ht⟩
    have ha_eq : (a : ZMod (p ^ (k + 2))) ^ (p ^ k) =
        1 + ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) * (t : ZMod (p ^ (k + 2))) := by
      have ht' : a ^ (p ^ k) = 1 + ((p ^ (k + 1) : ℕ) : ℤ) * t := by omega
      calc
        (a : ZMod (p ^ (k + 2))) ^ (p ^ k)
          = ((a ^ (p ^ k) : ℤ) : ZMod (p ^ (k + 2))) := by push_cast; rfl
        _ = (((1 + ((p ^ (k + 1) : ℕ) : ℤ) * t : ℤ) : ZMod (p ^ (k + 2)))) := by rw [ht']
        _ = 1 + ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) * (t : ZMod (p ^ (k + 2))) := by
            push_cast; rfl
    set s : ZMod (p ^ (k + 2)) :=
      ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) * (t : ZMod (p ^ (k + 2)))
    have hs2 : s ^ 2 = 0 := by
      have hdvd2 : p ^ (k + 2) ∣ p ^ (k + 1) * p ^ (k + 1) := by
        rw [← pow_add]
        exact Nat.pow_dvd_pow p (by omega)
      have hp2 : (((p ^ (k + 1) * p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2)))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
      calc
        s ^ 2 = ((p ^ (k + 1) * p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) *
            (t : ZMod (p ^ (k + 2))) ^ 2 := by
          push_cast [s]
          ring
        _ = 0 := by rw [hp2, zero_mul]
    have hps : (p : ZMod (p ^ (k + 2))) * s = 0 := by
      have hp_eq : (p : ZMod (p ^ (k + 2))) * ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) = 0 := by
        rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
      calc
        (p : ZMod (p ^ (k + 2))) * s
          = ((p : ZMod (p ^ (k + 2))) * ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2)))) *
              (t : ZMod (p ^ (k + 2))) := by
            dsimp [s]
            ring
        _ = 0 := by rw [hp_eq, zero_mul]
    have h1s : (1 + s) ^ p = 1 := by
      rw [one_add_pow_of_sq_zero hs2, hps, add_zero]
    rw [pow_succ p k, pow_mul, ha_eq, h1s]

/-- Reduction modulo $p$ of a primitive root $a$ modulo $p^{n-1}$ has order $p - 1$ in
$(\mathbb{Z}/p\mathbb{Z})^\times$ and is not congruent to $1 \pmod{p}$. -/
theorem orderOf_zmod_prime_of_primitiveRoot (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1))) :
    orderOf (a : ZMod p) = p - 1 ∧ (a : ZMod p) ≠ 1 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hcop : Nat.Coprime a.natAbs p := by
    have hu : IsUnit (a : ZMod (p ^ (n - 1))) :=
      ha.isUnit (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt))
    have hc : Nat.Coprime a.natAbs (p ^ (n - 1)) := by
      rw [← ZMod.isUnit_iff_coprime]
      rcases Int.natAbs_eq a with hpos | hneg
      · rw [← Int.cast_natCast, ← hpos]
        exact hu
      · have hneg' : ((a.natAbs : ℕ) : ZMod (p ^ (n - 1))) = -(a : ZMod (p ^ (n - 1))) := by
          conv_rhs => rw [hneg]
          simp
        rw [hneg']
        exact hu.neg
    exact hc.coprime_dvd_right (dvd_pow_self p (by omega))
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0
    have hdvd' : p ∣ a.natAbs := Int.natCast_dvd.mp hdvd
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd' dvd_rfl)
  have hord : orderOf (a : ZMod p) = p - 1 := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨zmod_prime_pow_sub_one hp ha0, fun d hd hd0 hpow ↦ ?_⟩
    have hpow_pn : (a : ZMod (p ^ (n - 1))) ^ (d * p ^ (n - 2)) = 1 := by
      rw [pow_mul, ← Int.cast_pow]
      exact pow_prime_pow_eq_one_of_zmod_eq_one p (n - 1) (n - 2) (by omega) hp (a ^ d)
        (by push_cast; exact hpow)
    have hdvd_mul : p ^ (n - 2) * (p - 1) ∣ d * p ^ (n - 2) :=
      ha.dvd_of_pow_eq_one _ hpow_pn
    rw [mul_comm d] at hdvd_mul
    have hdvd : p - 1 ∣ d := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdvd_mul
    exact Nat.lt_irrefl d (Nat.lt_of_lt_of_le hd (Nat.le_of_dvd hd0 hdvd))
  refine ⟨hord, fun h1 ↦ ?_⟩
  rw [h1, orderOf_one] at hord
  omega

private lemma commute_of_heisenberg_twist {H : Type*} [Group H] (p : ℕ) (hp : Nat.Prime p)
    (hp_odd : p ≠ 2) (x y z₀ : H) (a m : ℕ) (hm_lt : m < p) (hm_gt : 1 < m)
    (ham : (a : ZMod p) * (m : ZMod p) = 1) (hxp : x ^ p = 1) (hyp : y ^ p = 1)
    (hxz : x * z₀ = z₀ * x) (hcomm : x⁻¹ * y⁻¹ * x * y = z₀)
    (htwist : y⁻¹ ^ m * x ^ a * y ^ m = x ^ a * z₀) :
    y * z₀ = z₀ * y := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hyx : y⁻¹ * x * y = x * z₀ := by
    calc
      y⁻¹ * x * y = x * (x⁻¹ * y⁻¹ * x * y) := by group
      _ = x * z₀ := by rw [hcomm]
  have hcm_xz : Commute x z₀ := hxz
  let φ : Monoid.End H := (MulAut.conj y⁻¹).toMonoidHom
  have hφ_apply : ∀ g : H, φ g = y⁻¹ * g * y := fun g ↦ by
    rw [show φ g = (MulAut.conj y⁻¹) g from rfl, MulAut.conj_apply, inv_inv]
  have hφ_pow : ∀ (r : ℕ) (g : H), (φ ^ r) g = y⁻¹ ^ r * g * y ^ r := by
    intro r g
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ']
      change φ ((φ ^ r) g) = y⁻¹ ^ (r + 1) * g * y ^ (r + 1)
      rw [ih, hφ_apply]
      group
  have hφ_p : ∀ g : H, (φ ^ p) g = g := by
    intro g
    rw [hφ_pow, inv_pow, hyp, inv_one, one_mul, mul_one]
  have hφ_add : ∀ (r s : ℕ) (g : H), (φ ^ (r + s)) g = (φ ^ r) ((φ ^ s) g) :=
    fun r s g ↦ by rw [pow_add]; rfl
  have hφ_mul_p : ∀ (q : ℕ) (g : H), (φ ^ (p * q)) g = g := by
    intro q g
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, hφ_add, hφ_p, ih]
  have hφ_mod : ∀ (r : ℕ) (g : H), (φ ^ r) g = (φ ^ (r % p)) g := by
    intro r g
    conv_lhs => rw [← Nat.div_add_mod r p]
    rw [Nat.add_comm, hφ_add, hφ_mul_p]
  have ham_nat : a * m ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
    exact ham
  have hxam : x ^ (a * m) = x := by
    have hdiv := Nat.div_add_mod (a * m) p
    have hmod1 : a * m % p = 1 := Eq.trans ham_nat (Nat.mod_eq_of_lt hp.one_lt)
    rw [hmod1] at hdiv
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hxp, one_pow, one_mul, pow_one]
  have hφm_x : (φ ^ m) x = x * z₀ ^ m := by
    have h1 : (φ ^ m) (x ^ a) = x ^ a * z₀ := by
      rw [hφ_pow]
      exact htwist
    have h2 : ((φ ^ m) (x ^ a)) ^ m = (x ^ a * z₀) ^ m := congrArg (· ^ m) h1
    rw [← map_pow, ← pow_mul, hxam, (hcm_xz.pow_left a).mul_pow, ← pow_mul, hxam] at h2
    exact h2
  let xseq : ℕ → H := fun r ↦ (φ ^ r) x
  have hxseq_zero : xseq 0 = x := rfl
  have hxseq_one : xseq 1 = x * z₀ := by
    change φ x = x * z₀
    rw [hφ_apply, hyx]
  have hxseq_add : ∀ r s : ℕ, xseq (r + s) = (φ ^ r) (xseq s) :=
    fun r s ↦ hφ_add r s x
  have hxseq_pow_p : ∀ r : ℕ, xseq r ^ p = 1 := fun r ↦ by
    change ((φ ^ r) x) ^ p = 1
    rw [← map_pow, hxp, map_one]
  have hxseq_comm_01 : Commute (xseq 0) (xseq 1) := by
    rw [hxseq_zero, hxseq_one]
    exact (Commute.refl x).mul_right hcm_xz
  have hxseq_step_zero : xseq m = xseq 0 ^ (1 - (m : ℤ)) * xseq 1 ^ m := by
    rw [hxseq_zero, hxseq_one, show xseq m = (φ ^ m) x from rfl, hφm_x, hcm_xz.mul_pow,
      sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, zpow_natCast, mul_assoc,
      ← mul_assoc (x ^ m)⁻¹, inv_mul_cancel, one_mul]
  have hxseq_step : ∀ r : ℕ, xseq (r + m) = xseq r ^ (1 - (m : ℤ)) * xseq (r + 1) ^ m := by
    intro r
    have h := congrArg (φ ^ r) hxseq_step_zero
    rw [← hxseq_add, map_mul, map_zpow, map_pow, ← hxseq_add, ← hxseq_add, Nat.add_zero] at h
    exact h
  have h1m_ne : ((1 - (m : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have hdvd' : (p : ℤ) ∣ ((m - 1 : ℕ) : ℤ) := by
      have hneg : ((m - 1 : ℕ) : ℤ) = -(1 - (m : ℤ)) := by omega
      rw [hneg]
      exact dvd_neg.mpr hdvd
    have hnat : p ∣ m - 1 := Int.natCast_dvd.mp hdvd'
    have hle := Nat.le_of_dvd (by omega) hnat
    omega
  let b : ℕ := (((1 - (m : ℤ) : ℤ) : ZMod p)⁻¹).val
  have h1mb_zpow : ∀ g : H, g ^ p = 1 → (g ^ (1 - (m : ℤ))) ^ b = g := by
    intro g hgp
    have hdvd : (p : ℤ) ∣ (1 - (m : ℤ)) * (b : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [b]
      have h1m_ne' : (1 - (m : ZMod p)) ≠ 0 := by exact_mod_cast h1m_ne
      rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ h1m_ne', sub_self]
    rcases hdvd with ⟨q, hq⟩
    have hexp : (1 - (m : ℤ)) * (b : ℤ) = 1 + (p : ℤ) * q := by omega
    rw [← zpow_natCast, ← zpow_mul, hexp, zpow_add, zpow_one, zpow_mul, zpow_natCast, hgp,
      one_zpow, mul_one]
  have hxseq_zero_from_1m : xseq 0 = (xseq m * (xseq 1 ^ m)⁻¹) ^ b := by
    have h : xseq m * (xseq 1 ^ m)⁻¹ = xseq 0 ^ (1 - (m : ℤ)) := by
      rw [hxseq_step_zero, mul_inv_cancel_right]
    rw [h, h1mb_zpow (xseq 0) (hxseq_pow_p 0)]
  have hcomm_mul_m : ∀ t : ℕ,
      Commute (xseq 0) (xseq (t * m)) ∧ Commute (xseq 0) (xseq (t * m + 1)) := by
    intro t
    induction t with
    | zero =>
      simp only [zero_mul, zero_add]
      exact ⟨Commute.refl _, hxseq_comm_01⟩
    | succ t ih =>
      have h0 : Commute (xseq 0) (xseq ((t + 1) * m)) := by
        rw [Nat.succ_mul, hxseq_step]
        exact (ih.1.zpow_right (1 - (m : ℤ))).mul_right (ih.2.pow_right m)
      have h_1 : Commute (xseq 1) (xseq ((t + 1) * m + 1)) := by
        have h := h0.map (φ ^ 1)
        rw [← hxseq_add 1 0, ← hxseq_add 1 ((t + 1) * m), Nat.add_comm 1 ((t + 1) * m)] at h
        exact h
      have h_m : Commute (xseq m) (xseq ((t + 1) * m + 1)) := by
        have h := ih.2.map (φ ^ m)
        rw [← hxseq_add m 0, ← hxseq_add m (t * m + 1), Nat.add_zero] at h
        have hidx : m + (t * m + 1) = (t + 1) * m + 1 := by ring
        rwa [hidx] at h
      have h1 : Commute (xseq 0) (xseq ((t + 1) * m + 1)) := by
        rw [hxseq_zero_from_1m]
        exact (h_m.mul_left ((h_1.pow_left m).inv_left)).pow_left b
      exact ⟨h0, h1⟩
  have hxseq_comm_zero : ∀ r : ℕ, Commute (xseq 0) (xseq r) := by
    intro r
    have hm_ne : (m : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
    let t : ℕ := ((r : ZMod p) * (m : ZMod p)⁻¹).val
    have hmod : t * m % p = r % p := by
      have hEq : (t * m : ℕ) ≡ r [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
        dsimp [t]
        rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hm_ne, mul_one]
      exact hEq
    have hxr : xseq r = xseq (t * m) := by
      change (φ ^ r) x = (φ ^ (t * m)) x
      rw [hφ_mod r x, hφ_mod (t * m) x, hmod]
    rw [hxr]
    exact (hcomm_mul_m t).1
  have hxseq_comm : ∀ r s : ℕ, Commute (xseq r) (xseq s) := by
    intro r s
    rcases le_total r s with hrs | hsr
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
      have h := (hxseq_comm_zero d).map (φ ^ r)
      rwa [← hxseq_add r 0, ← hxseq_add r d, Nat.add_zero] at h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hsr
      have h := (hxseq_comm_zero d).symm.map (φ ^ s)
      rwa [← hxseq_add s d, ← hxseq_add s 0, Nat.add_zero] at h
  let N : Subgroup H := Subgroup.closure (Set.range xseq)
  have hN_comm_el : ∀ g₁ ∈ N, ∀ g₂ ∈ N, g₁ * g₂ = g₂ * g₁ := by
    intro g₁ hg₁ g₂ hg₂
    refine Subgroup.closure_induction₂ (fun _ _ ⟨r, hr⟩ ⟨s, hs⟩ ↦ ?_)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun u v w _ _ _ huw hvw ↦ by rw [mul_assoc, hvw, ← mul_assoc, huw, mul_assoc])
      (fun u v w _ _ _ huv huw ↦ by rw [← mul_assoc, huv, mul_assoc, huw, ← mul_assoc])
      (fun u v _ _ huv ↦ (Commute.inv_left huv).eq)
      (fun u v _ _ huv ↦ (Commute.inv_right huv).eq) hg₁ hg₂
    rw [← hr, ← hs]
    exact (hxseq_comm r s).eq
  have hN_comm : ∀ g₁ g₂ : N, g₁ * g₂ = g₂ * g₁ :=
    fun g₁ g₂ ↦ Subtype.ext (hN_comm_el g₁.1 g₁.2 g₂.1 g₂.2)
  have hN_pow : ∀ g : N, g ^ p = 1 := by
    rintro ⟨g, hg⟩
    ext
    change g ^ p = 1
    refine Subgroup.closure_induction (fun _ ⟨r, hr⟩ ↦ ?_) (one_pow p)
      (fun u v hu hv hup hvp ↦ by
        have huv : Commute u v := hN_comm_el u hu v hv
        rw [huv.mul_pow, hup, hvp, one_mul])
      (fun u _ hup ↦ by rw [inv_pow, hup, inv_one]) hg
    rw [← hr]
    exact hxseq_pow_p r
  let φN : Monoid.End N :=
    { toFun := fun g ↦ ⟨φ g.1, Subgroup.closure_induction
        (fun _ ⟨r, hr⟩ ↦ Subgroup.subset_closure
          ⟨r + 1, by
            rw [← hr, Nat.add_comm r 1, hxseq_add]
            rfl⟩)
        (by rw [map_one]; exact Subgroup.one_mem _)
        (fun u v _ _ hu hv ↦ by rw [map_mul]; exact Subgroup.mul_mem _ hu hv)
        (fun u _ hu ↦ by rw [map_inv]; exact Subgroup.inv_mem _ hu) g.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun u v ↦ Subtype.ext (map_mul φ u.1 v.1) }
  have hφN_pow : ∀ (r : ℕ) (g : N), ((φN ^ r) g).1 = (φ ^ r) g.1 := by
    intro r g
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', pow_succ']
      change φ ((φN ^ r) g).1 = φ ((φ ^ r) g.1)
      rw [ih]
  let instCG : CommGroup N := { mul_comm := hN_comm }
  let T : AddMonoid.End (Additive N) :=
    { toFun := fun v ↦ Additive.ofMul (φN (Additive.toMul v))
      map_zero' := Additive.toMul.injective (Subtype.ext (map_one φ))
      map_add' := fun u v ↦ Additive.toMul.injective (Subtype.ext (map_mul φ _ _)) }
  have hA_nsmul : ∀ v : Additive N, p • v = 0 := fun v ↦
    Additive.toMul.injective (by simpa [toMul_nsmul] using hN_pow (Additive.toMul v))
  have hT_pow : ∀ (r : ℕ) (v : Additive N),
      (T ^ r) v = Additive.ofMul ((φN ^ r) (Additive.toMul v)) := by
    intro r v
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', pow_succ']
      change T ((T ^ r) v) = Additive.ofMul (φN ((φN ^ r) (Additive.toMul v)))
      rw [ih]
      rfl
  have hT_p : ∀ v : Additive N, (T ^ p) v = v := by
    intro v
    rw [hT_pow]
    apply Additive.toMul.injective
    ext
    change ((φN ^ p) (Additive.toMul v)).1 = (Additive.toMul v).1
    rw [hφN_pow, hφ_p]
  let xA : Additive N := Additive.ofMul ⟨x, Subgroup.subset_closure ⟨0, rfl⟩⟩
  have hTx_sub_x : ((Additive.toMul (T xA - xA) : N) : H) = z₀ := by
    rw [sub_eq_add_neg, toMul_add, toMul_neg, Subgroup.coe_mul, Subgroup.coe_inv]
    change φ x * x⁻¹ = z₀
    rw [hφ_apply, hyx, hcm_xz.eq, mul_inv_cancel_right]
  have hT_m : (T ^ m) xA = xA + m • (T xA - xA) := by
    apply Additive.toMul.injective
    ext
    rw [hT_pow, toMul_add, toMul_nsmul, Subgroup.coe_mul, Subgroup.coe_pow, hTx_sub_x]
    change ((φN ^ m) (Additive.toMul xA)).1 = x * z₀ ^ m
    rw [hφN_pow]
    exact hφm_x
  let D : AddMonoid.End (Additive N) := T - 1
  have hD_comm : Commute D (1 : AddMonoid.End (Additive N)) := Commute.one_right D
  have hT_eq : T = D + 1 := by
    ext v
    simp [D]
  have hend_nat : ∀ (c : ℕ) (w : Additive N),
      ((c : AddMonoid.End (Additive N)) w) = c • w := by
    intro c w
    induction c with
    | zero => simp
    | succ c ihc =>
      rw [Nat.cast_add, Nat.cast_one]
      change (c : AddMonoid.End (Additive N)) w + (1 : AddMonoid.End (Additive N)) w = (c + 1) • w
      rw [ihc]
      change c • w + w = (c + 1) • w
      rw [succ_nsmul]
  have hend_sum : ∀ (s : Finset ℕ) (f : ℕ → AddMonoid.End (Additive N)) (v : Additive N),
      (∑ k ∈ s, f k) v = ∑ k ∈ s, f k v := fun s f v ↦
    Finset.induction_on s rfl fun a s ha ih ↦ by
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (f a v + ·) ih
  have hD_p : ∀ v : Additive N, (D ^ p) v = 0 := by
    intro v
    have hsub : D = T + (-1 : AddMonoid.End (Additive N)) := sub_eq_add_neg T 1
    have hcomm_neg : Commute T (-1 : AddMonoid.End (Additive N)) := (Commute.one_right T).neg_right
    have hpow := hcomm_neg.add_pow p
    rw [← hsub] at hpow
    have happly : (D ^ p) v =
        ∑ k ∈ Finset.range (p + 1),
          Nat.choose p k • (((T ^ k) * ((-1 : AddMonoid.End (Additive N)) ^ (p - k))) v) := by
      rw [hpow, hend_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ((T ^ k * (-1 : AddMonoid.End (Additive N)) ^ (p - k))
        ((Nat.choose p k : AddMonoid.End (Additive N)) v)) = _
      rw [hend_nat, map_nsmul]
    rw [happly, Finset.sum_range_succ]
    have hmid : ∑ k ∈ Finset.range (p - 1),
        Nat.choose p (k + 1) •
          (((T ^ (k + 1)) * ((-1 : AddMonoid.End (Additive N)) ^ (p - (k + 1)))) v) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero k) (by omega)
      rw [hq, mul_comm p q, mul_smul, hA_nsmul, smul_zero]
    have hlast : Nat.choose p p •
        (((T ^ p) * ((-1 : AddMonoid.End (Additive N)) ^ (p - p))) v) = v := by
      rw [Nat.choose_self, one_smul, Nat.sub_self, pow_zero, mul_one, hT_p]
    have hfirst : Nat.choose p 0 •
        (((T ^ 0) * ((-1 : AddMonoid.End (Additive N)) ^ (p - 0))) v) = -v := by
      rw [Nat.choose_zero_right, one_smul, pow_zero, one_mul, Nat.sub_zero]
      have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
      have hneg : ∀ (r : ℕ) (w : Additive N),
          ((-1 : AddMonoid.End (Additive N)) ^ r) w = (-1 : ℤ) ^ r • w := by
        intro r w
        induction r with
        | zero => simp
        | succ r ihr =>
          have hmul : ((-1 : AddMonoid.End (Additive N)) ^ (r + 1)) w =
              (-1 : AddMonoid.End (Additive N)) (((-1 : AddMonoid.End (Additive N)) ^ r) w) := by
            rw [pow_succ']
            rfl
          have h1 : (-1 : AddMonoid.End (Additive N)) (((-1 : ℤ) ^ r) • w) =
              - (((-1 : ℤ) ^ r) • w) := rfl
          rw [hmul, ihr, h1, pow_succ', mul_smul, neg_one_smul]
      rw [hneg, hp_odd'.neg_one_pow, neg_one_smul]
    have hsum_split : ∑ k ∈ Finset.range p,
        Nat.choose p k • (((T ^ k) * ((-1 : AddMonoid.End (Additive N)) ^ (p - k))) v) =
        (∑ k ∈ Finset.range (p - 1),
          Nat.choose p (k + 1) •
            (((T ^ (k + 1)) * ((-1 : AddMonoid.End (Additive N)) ^ (p - (k + 1)))) v)) +
        Nat.choose p 0 • (((T ^ 0) * ((-1 : AddMonoid.End (Additive N)) ^ (p - 0))) v) := by
      have hp1 : Finset.range p = Finset.range ((p - 1) + 1) := congrArg Finset.range (by omega)
      rw [hp1, Finset.sum_range_succ']
    rw [hsum_split, hmid, zero_add, hfirst, hlast, neg_add_cancel]
  have hD_add : ∀ (a b : ℕ) (v : Additive N), (D ^ a) ((D ^ b) v) = (D ^ (a + b)) v :=
    fun a b v ↦ by rw [pow_add]; rfl
  have hD_ge_p : ∀ (r : ℕ) (v : Additive N), p ≤ r → (D ^ r) v = 0 := by
    intro r v hr
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm, ← hD_add, hD_p, map_zero]
  have hD_sum_zero : ∑ k ∈ Finset.range (m - 1), Nat.choose m (k + 2) • (D ^ (k + 2)) xA = 0 := by
    have hbin : (T ^ m) xA = ∑ k ∈ Finset.range (m + 1), Nat.choose m k • (D ^ k) xA := by
      rw [hT_eq, hD_comm.add_pow m, hend_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one]
      change (D ^ k) ((Nat.choose m k : AddMonoid.End (Additive N)) xA) =
        Nat.choose m k • (D ^ k) xA
      rw [hend_nat, map_nsmul]
    have hm1 : Finset.range (m + 1) = Finset.range ((m - 1) + 2) :=
      congrArg Finset.range (by omega)
    rw [hm1, Finset.sum_range_succ', Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, one_smul, pow_zero] at hbin
    have hD0 : (1 : AddMonoid.End (Additive N)) xA = xA := rfl
    have hD1 : (D ^ 1) xA = D xA := by rw [pow_one]
    have hmc1 : Nat.choose m 1 = m := Nat.choose_one_right m
    rw [hD0, hD1, hmc1, hT_m] at hbin
    have hsum_eq : (∑ k ∈ Finset.range (m - 1), Nat.choose m (k + 2) • (D ^ (k + 2)) xA) +
        (xA + m • D xA) = xA + m • D xA := by
      calc
        (∑ k ∈ Finset.range (m - 1), Nat.choose m (k + 2) • (D ^ (k + 2)) xA) + (xA + m • D xA)
          = (∑ k ∈ Finset.range (m - 1), Nat.choose m (k + 2) • (D ^ (k + 2)) xA + m • D xA) +
              xA := by abel
        _ = xA + m • (T xA - xA) := hbin.symm
        _ = xA + m • D xA := rfl
    calc
      ∑ k ∈ Finset.range (m - 1), Nat.choose m (k + 2) • (D ^ (k + 2)) xA
        = ((∑ k ∈ Finset.range (m - 1), Nat.choose m (k + 2) • (D ^ (k + 2)) xA) +
            (xA + m • D xA)) - (xA + m • D xA) := (add_sub_cancel_right _ _).symm
      _ = (xA + m • D xA) - (xA + m • D xA) := by rw [hsum_eq]
      _ = 0 := sub_self _
  have hcop_choose : Nat.Coprime (Nat.choose m 2) p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have h2c : 2 * Nat.choose m 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
    have hdvd' : p ∣ m * (m - 1) := h2c ▸ dvd_mul_of_dvd_right hdvd 2
    rcases hp.dvd_mul.mp hdvd' with hm_dvd | hm1_dvd
    · exact absurd (Nat.le_of_dvd (by omega) hm_dvd) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) hm1_dvd) (by omega)
  have hcancel_cop : ∀ (c : ℕ) (v : Additive N), Nat.Coprime c p → c • v = 0 → v = 0 := by
    intro c v hcp hcv
    have hc0 : (c : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hp.coprime_iff_not_dvd.mp hcp.symm
    set u_inv : ℕ := ((c : ZMod p)⁻¹).val
    have hu_mod : u_inv * c ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
      exact inv_mul_cancel₀ hc0
    have hu_inv : (u_inv * c) % p = 1 := by
      rw [Nat.ModEq] at hu_mod
      simpa [Nat.mod_eq_of_lt hp.one_lt] using hu_mod
    have hdiv := Nat.div_add_mod (u_inv * c) p
    rw [hu_inv] at hdiv
    calc
      v = 1 • v := (one_smul ℕ v).symm
      _ = (p * (u_inv * c / p) + 1) • v := by
          rw [add_smul (p * (u_inv * c / p)) 1 v, mul_smul, hA_nsmul, zero_add]
      _ = (u_inv * c) • v := by rw [hdiv]
      _ = u_inv • (c • v) := mul_smul u_inv c v
      _ = 0 := by rw [hcv, smul_zero]
  have hD_high : ∀ t : ℕ, t ≤ p - 3 → (D ^ (p - 1 - t)) xA = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      have happly := congrArg (D ^ (p - 3 - t)) hD_sum_zero
      rw [map_zero, map_sum] at happly
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      rw [hm2, Finset.sum_range_succ'] at happly
      have hrest : ∑ k ∈ Finset.range (m - 2),
          (D ^ (p - 3 - t)) (Nat.choose m (k + 1 + 2) • (D ^ (k + 1 + 2)) xA) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_nsmul, hD_add]
        rcases le_or_gt (k + 1) t with hkt | hkt
        · have heq : p - 3 - t + (k + 1 + 2) = p - 1 - (t - (k + 1)) := by omega
          rw [heq, ih (t - (k + 1)) (by omega) (by omega), smul_zero]
        · rw [hD_ge_p _ _ (by omega), smul_zero]
      rw [hrest, zero_add, map_nsmul, hD_add] at happly
      have hexp : p - 3 - t + (0 + 2) = p - 1 - t := by omega
      rw [hexp] at happly
      exact hcancel_cop (Nat.choose m 2) _ hcop_choose happly
  have hD2 : (D ^ 2) xA = 0 := by
    have h := hD_high (p - 3) le_rfl
    have hexp : p - 1 - (p - 3) = 2 := by omega
    rwa [hexp] at h
  have hT_zA : T (T xA - xA) = T xA - xA := by
    have h1 : D (D xA) = 0 := by
      rw [← hD2, pow_two]
      rfl
    have h2 : T (D xA) - D xA = 0 := h1
    exact sub_eq_zero.mp h2
  have hφz : φ z₀ = z₀ := by
    have h := congrArg (fun v : Additive N ↦ (Additive.toMul v : N).1) hT_zA
    change φ ((Additive.toMul (T xA - xA) : N) : H) =
      ((Additive.toMul (T xA - xA) : N) : H) at h
    rwa [hTx_sub_x] at h
  calc
    y * z₀ = y * (y⁻¹ * z₀ * y) := by rw [← hφ_apply, hφz]
    _ = z₀ * y := by group

private lemma schulteZ_comm_generators {A : Type*} [Group A] (p n : ℕ) (hp : Nat.Prime p)
    (hp_odd : p ≠ 2) (hn : 3 ≤ n) (x₁ x₂ x₃ z : A) (c₁ c₂ j₁ j₂ : ℤ)
    (hx1p : x₁ ^ p = 1) (hx2p : x₂ ^ p = 1) (hzp : z ^ (p ^ (n - 2)) = 1)
    (hz3 : x₃ ^ (p - 1) = z ∨ x₃ ^ (p - 1) = z⁻¹) (hx3z : x₃ * z = z * x₃)
    (hc12 : (c₁ : ZMod p) * (c₂ : ZMod p) = 1) (hc1_ne1 : (c₁ : ZMod p) ≠ 1)
    (hrel4 : x₃⁻¹ * x₁ * x₃ = x₁ ^ c₁ * z ^ (-j₁ * (p ^ (n - 3) : ℕ)))
    (hrel5 : x₃⁻¹ * x₂ * x₃ = x₂ ^ c₂ * z ^ (-j₂ * (p ^ (n - 3) : ℕ)))
    (hcomm12 : x₁⁻¹ * x₂⁻¹ * x₁ * x₂ = z ^ (p ^ (n - 3)))
    (hj1 : (j₁ : ZMod p) = 0) :
    x₁ * z = z * x₁ ∧ x₂ * z = z * x₂ := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hc2_ne1 : (c₂ : ZMod p) ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hc12
    exact hc1_ne1 hc12
  have hc1_0 : (c₁ : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hc12
    exact one_ne_zero hc12.symm
  have hc2_0 : (c₂ : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc12
    exact one_ne_zero hc12.symm
  have hpow_nat_zmod : ∀ (g : A) (c : ℤ), g ^ p = 1 → g ^ c = g ^ (c : ZMod p).val := by
    intro g c hgp
    have hdvd : (p : ℤ) ∣ c - ((c : ZMod p).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    rcases hdvd with ⟨q, hq⟩
    have hc : c = ((c : ZMod p).val : ℤ) + (p : ℤ) * q := by omega
    conv_lhs => rw [hc]
    rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hgp, one_zpow, mul_one]
  have hz_pow_mul_p : ∀ (m : ℤ), z ^ (m * (p : ℤ) * (p ^ (n - 3) : ℕ)) = 1 := by
    intro m
    have hexp : m * (p : ℤ) * (p ^ (n - 3) : ℕ) = ((p ^ (n - 2) : ℕ) : ℤ) * m := by
      have hsub : (p : ℤ) * (p ^ (n - 3) : ℕ) = ((p ^ (n - 2) : ℕ) : ℤ) := by
        have hn2 : n - 2 = (n - 3) + 1 := by omega
        exact_mod_cast (by rw [hn2, pow_succ'] : p * p ^ (n - 3) = p ^ (n - 2))
      linear_combination m * hsub
    rw [hexp, zpow_mul, zpow_natCast, hzp, one_zpow]
  have hconj_step : ∀ (g : A) (c : ℤ) (s : ℤ), Commute g (z ^ s) →
      x₃⁻¹ * g * x₃ = g ^ c * z ^ s →
      ∀ r : ℕ, x₃⁻¹ ^ r * g * x₃ ^ r =
        g ^ (c ^ r) * z ^ (s * ∑ i ∈ Finset.range r, c ^ i) := by
    intro g c s hgzs hstep r
    induction r with
    | zero => simp
    | succ r ih =>
      have hx3_comm_zp : ∀ m : ℤ, x₃⁻¹ * z ^ m * x₃ = z ^ m := by
        intro m
        have hcm : Commute x₃ z := hx3z
        rw [mul_assoc x₃⁻¹, ← (hcm.zpow_right m).eq, ← mul_assoc, inv_mul_cancel, one_mul]
      have hconj_pow : x₃⁻¹ * g ^ (c ^ r) * x₃ = (x₃⁻¹ * g * x₃) ^ (c ^ r) := by
        simpa [MulAut.conj_apply] using map_zpow (MulAut.conj x₃⁻¹) g (c ^ r)
      calc
        x₃⁻¹ ^ (r + 1) * g * x₃ ^ (r + 1)
          = x₃⁻¹ * (x₃⁻¹ ^ r * g * x₃ ^ r) * x₃ := by
            rw [pow_succ, pow_succ']
            group
        _ = x₃⁻¹ * (g ^ (c ^ r) * z ^ (s * ∑ i ∈ Finset.range r, c ^ i)) * x₃ := by rw [ih]
        _ = (x₃⁻¹ * g ^ (c ^ r) * x₃) * (x₃⁻¹ * z ^ (s * ∑ i ∈ Finset.range r, c ^ i) * x₃) := by
            group
        _ = (x₃⁻¹ * g * x₃) ^ (c ^ r) * (x₃⁻¹ * z ^ (s * ∑ i ∈ Finset.range r, c ^ i) * x₃) := by
            rw [hconj_pow]
        _ = (g ^ c * z ^ s) ^ (c ^ r) * z ^ (s * ∑ i ∈ Finset.range r, c ^ i) := by
            rw [hstep, hx3_comm_zp]
        _ = g ^ (c ^ (r + 1)) * z ^ (s * ∑ i ∈ Finset.range (r + 1), c ^ i) := by
            rw [(hgzs.zpow_left c).mul_zpow, ← zpow_mul, ← zpow_mul, mul_assoc (g ^ _),
              ← zpow_add, Finset.sum_range_succ, pow_succ, mul_add, mul_comm c (c ^ r),
              add_comm (s * c ^ r)]
  have hconj_pow_sub_one : ∀ (g : A) (c : ℤ) (hc0 : (c : ZMod p) ≠ 0) (hc1 : (c : ZMod p) ≠ 1)
      (k₀ : ℤ), g ^ p = 1 → Commute g (z ^ (-k₀ * (p ^ (n - 3) : ℕ))) →
      x₃⁻¹ * g * x₃ = g ^ c * z ^ (-k₀ * (p ^ (n - 3) : ℕ)) →
      g * z = z * g := by
    intro g c hc0 hc1 k₀ hgp hcomm_zs hstep
    have hconj := hconj_step g c (-k₀ * (p ^ (n - 3) : ℕ)) hcomm_zs hstep (p - 1)
    have hcp : (c : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hc0
    have hgp_pow : g ^ (c ^ (p - 1)) = g := by
      rw [hpow_nat_zmod g (c ^ (p - 1)) hgp]
      push_cast
      rw [hcp, ZMod.val_one, pow_one]
    have hsum_dvd : (p : ℤ) ∣ ∑ i ∈ Finset.range (p - 1), c ^ i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hgeom : (∑ i ∈ Finset.range (p - 1), (c : ZMod p) ^ i) * ((c : ZMod p) - 1) = 0 := by
        rw [geom_sum_mul, hcp, sub_self]
      push_cast
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hc1)
    rcases hsum_dvd with ⟨q, hq⟩
    have hz_one : z ^ (-k₀ * (p ^ (n - 3) : ℕ) * ∑ i ∈ Finset.range (p - 1), c ^ i) = 1 := by
      have hexp : -k₀ * (p ^ (n - 3) : ℕ) * ∑ i ∈ Finset.range (p - 1), c ^ i =
          (-k₀ * q) * (p : ℤ) * (p ^ (n - 3) : ℕ) := by
        rw [hq]
        ring
      rw [hexp, hz_pow_mul_p]
    rw [hgp_pow, hz_one, mul_one] at hconj
    rcases hz3 with hz3 | hz3
    · have hinv3 : x₃⁻¹ ^ (p - 1) = z⁻¹ := by rw [inv_pow, hz3]
      have hconj' : z⁻¹ * g * z = g := by rwa [hinv3, hz3] at hconj
      calc
        g * z = z * (z⁻¹ * g * z) := by group
        _ = z * g := by rw [hconj']
    · have hinv3 : x₃⁻¹ ^ (p - 1) = z := by rw [inv_pow, hz3, inv_inv]
      have hconj' : z * g * z⁻¹ = g := by rwa [hinv3, hz3] at hconj
      calc
        g * z = (z * g * z⁻¹) * z := by rw [hconj']
        _ = z * g := by group
  obtain ⟨qj, hqj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j₁ p).mp hj1
  have hz_j : z ^ (-j₁ * (p ^ (n - 3) : ℕ)) = 1 := by
    have hexp : -j₁ * (p ^ (n - 3) : ℕ) = (-qj) * (p : ℤ) * (p ^ (n - 3) : ℕ) := by
      rw [hqj]
      ring
    rw [hexp, hz_pow_mul_p]
  have hrel4' : x₃⁻¹ * x₁ * x₃ = x₁ ^ c₁ * z ^ (-(0 : ℤ) * (p ^ (n - 3) : ℕ)) := by
    rw [hrel4, hz_j]
    simp only [neg_zero, zero_mul, zpow_zero]
  have hx1z : x₁ * z = z * x₁ :=
    hconj_pow_sub_one x₁ c₁ hc1_0 hc1_ne1 0 hx1p (by simp) hrel4'
  have hcm1z : Commute x₁ z := hx1z
  have hx1zP : Commute x₁ (z ^ (p ^ (n - 3))) := hcm1z.pow_right _
  let c1_nat : ℕ := (c₁ : ZMod p).val
  let m : ℕ := (c₂ : ZMod p).val
  have hm_lt : m < p := ZMod.val_lt _
  have hm_gt : 1 < m := by
    rcases Nat.lt_trichotomy m 1 with hm0 | hm1 | hm1
    · have hm0' : m = 0 := by omega
      have h0 : (c₂ : ZMod p) = 0 := by
        rw [← ZMod.natCast_zmod_val (c₂ : ZMod p)]
        change (m : ZMod p) = 0
        rw [hm0', Nat.cast_zero]
      exact absurd h0 hc2_0
    · have h1 : (c₂ : ZMod p) = 1 := by
        rw [← ZMod.natCast_zmod_val (c₂ : ZMod p)]
        change (m : ZMod p) = 1
        rw [hm1, Nat.cast_one]
      exact absurd h1 hc2_ne1
    · exact hm1
  have ham_nat : (c1_nat : ZMod p) * (m : ZMod p) = 1 := by
    dsimp [c1_nat, m]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hc12]
  have hx1a : x₁ ^ c₁ = x₁ ^ c1_nat := hpow_nat_zmod x₁ c₁ hx1p
  have hx2m : x₂ ^ c₂ = x₂ ^ m := hpow_nat_zmod x₂ c₂ hx2p
  have h1_conj : x₃⁻¹ * x₁ * x₃ = x₁ ^ c1_nat := by
    rw [hrel4, hz_j, mul_one, hx1a]
  have htwist : x₂⁻¹ ^ m * x₁ ^ c1_nat * x₂ ^ m = x₁ ^ c1_nat * z ^ (p ^ (n - 3)) := by
    have hconj_rel6 : x₃⁻¹ * (x₂⁻¹ * x₁ * x₂) * x₃ = x₃⁻¹ * (x₁ * z ^ (p ^ (n - 3))) * x₃ := by
      have h212 : x₂⁻¹ * x₁ * x₂ = x₁ * z ^ (p ^ (n - 3)) := by
        calc
          x₂⁻¹ * x₁ * x₂ = x₁ * (x₁⁻¹ * x₂⁻¹ * x₁ * x₂) := by group
          _ = x₁ * z ^ (p ^ (n - 3)) := by rw [hcomm12]
      rw [h212]
    have h323 : x₃⁻¹ * x₂ * x₃ = x₂ ^ m * z ^ (-j₂ * (p ^ (n - 3) : ℕ)) := by
      rwa [hx2m] at hrel5
    have h323_inv : x₃⁻¹ * x₂⁻¹ * x₃ = z ^ (j₂ * (p ^ (n - 3) : ℕ)) * x₂⁻¹ ^ m := by
      calc
        x₃⁻¹ * x₂⁻¹ * x₃ = (x₃⁻¹ * x₂ * x₃)⁻¹ := by group
        _ = (x₂ ^ m * z ^ (-j₂ * (p ^ (n - 3) : ℕ)))⁻¹ := by rw [h323]
        _ = (z ^ (-j₂ * (p ^ (n - 3) : ℕ)))⁻¹ * (x₂ ^ m)⁻¹ := mul_inv_rev _ _
        _ = z ^ (j₂ * (p ^ (n - 3) : ℕ)) * x₂⁻¹ ^ m := by
            rw [← zpow_neg, ← neg_mul, neg_neg, inv_pow]
    have hlhs : x₃⁻¹ * (x₂⁻¹ * x₁ * x₂) * x₃ =
        z ^ (j₂ * (p ^ (n - 3) : ℕ)) * (x₂⁻¹ ^ m * x₁ ^ c1_nat * x₂ ^ m) *
          z ^ (-j₂ * (p ^ (n - 3) : ℕ)) := by
      calc
        x₃⁻¹ * (x₂⁻¹ * x₁ * x₂) * x₃
          = (x₃⁻¹ * x₂⁻¹ * x₃) * (x₃⁻¹ * x₁ * x₃) * (x₃⁻¹ * x₂ * x₃) := by group
        _ = (z ^ (j₂ * (p ^ (n - 3) : ℕ)) * x₂⁻¹ ^ m) * x₁ ^ c1_nat *
              (x₂ ^ m * z ^ (-j₂ * (p ^ (n - 3) : ℕ))) := by
            rw [h323_inv, h1_conj, h323]
        _ = z ^ (j₂ * (p ^ (n - 3) : ℕ)) * (x₂⁻¹ ^ m * x₁ ^ c1_nat * x₂ ^ m) *
              z ^ (-j₂ * (p ^ (n - 3) : ℕ)) := by group
    have hcm3 : Commute x₃ z := hx3z
    have hrhs : x₃⁻¹ * (x₁ * z ^ (p ^ (n - 3))) * x₃ = x₁ ^ c1_nat * z ^ (p ^ (n - 3)) := by
      calc
        x₃⁻¹ * (x₁ * z ^ (p ^ (n - 3))) * x₃
          = (x₃⁻¹ * x₁ * x₃) * (x₃⁻¹ * (z ^ (p ^ (n - 3)) * x₃)) := by group
        _ = (x₃⁻¹ * x₁ * x₃) * (x₃⁻¹ * (x₃ * z ^ (p ^ (n - 3)))) := by
            rw [(hcm3.pow_right (p ^ (n - 3))).eq]
        _ = x₁ ^ c1_nat * z ^ (p ^ (n - 3)) := by
            rw [h1_conj]
            group
    rw [hlhs, hrhs, ← zpow_natCast z (p ^ (n - 3))] at hconj_rel6
    rw [← zpow_natCast z (p ^ (n - 3))]
    calc
      x₂⁻¹ ^ m * x₁ ^ c1_nat * x₂ ^ m
        = z ^ (-j₂ * (p ^ (n - 3) : ℕ) + j₂ * (p ^ (n - 3) : ℕ)) *
            (x₂⁻¹ ^ m * x₁ ^ c1_nat * x₂ ^ m) *
            z ^ (-j₂ * (p ^ (n - 3) : ℕ) + j₂ * (p ^ (n - 3) : ℕ)) := by
            rw [← add_mul, neg_add_cancel, zero_mul, zpow_zero, one_mul, mul_one]
      _ = z ^ (-j₂ * (p ^ (n - 3) : ℕ)) *
            (z ^ (j₂ * (p ^ (n - 3) : ℕ)) * (x₂⁻¹ ^ m * x₁ ^ c1_nat * x₂ ^ m) *
              z ^ (-j₂ * (p ^ (n - 3) : ℕ))) *
            z ^ (j₂ * (p ^ (n - 3) : ℕ)) := by
            simp only [zpow_add, mul_assoc]
      _ = z ^ (-j₂ * (p ^ (n - 3) : ℕ)) *
            (x₁ ^ c1_nat * z ^ ((p ^ (n - 3) : ℕ) : ℤ)) *
            z ^ (j₂ * (p ^ (n - 3) : ℕ)) := by rw [hconj_rel6]
      _ = z ^ (-j₂ * (p ^ (n - 3) : ℕ)) *
            ((x₁ ^ c1_nat * z ^ (j₂ * (p ^ (n - 3) : ℕ))) * z ^ ((p ^ (n - 3) : ℕ) : ℤ)) := by
            rw [mul_assoc (z ^ (-j₂ * _)), mul_assoc (x₁ ^ c1_nat), ← zpow_add,
              add_comm ((p ^ (n - 3) : ℕ) : ℤ), zpow_add, ← mul_assoc (x₁ ^ c1_nat)]
      _ = z ^ (-j₂ * (p ^ (n - 3) : ℕ)) *
            ((z ^ (j₂ * (p ^ (n - 3) : ℕ)) * x₁ ^ c1_nat) * z ^ ((p ^ (n - 3) : ℕ) : ℤ)) := by
            rw [((hcm1z.pow_left c1_nat).zpow_right _).eq]
      _ = x₁ ^ c1_nat * z ^ ((p ^ (n - 3) : ℕ) : ℤ) := by
            rw [← mul_assoc (z ^ (-j₂ * _)), ← mul_assoc (z ^ (-j₂ * _)), ← zpow_add,
              ← add_mul, neg_add_cancel, zero_mul, zpow_zero, one_mul]
  have hx2zP : x₂ * z ^ (p ^ (n - 3)) = z ^ (p ^ (n - 3)) * x₂ :=
    commute_of_heisenberg_twist p hp hp_odd x₁ x₂ (z ^ (p ^ (n - 3))) c1_nat m hm_lt hm_gt
      ham_nat hx1p hx2p hx1zP.eq hcomm12 htwist
  have hcm2zP : Commute x₂ (z ^ (-j₂ * (p ^ (n - 3) : ℕ))) := by
    have hcm2 : Commute x₂ (z ^ ((p ^ (n - 3) : ℕ) : ℤ)) := by
      rw [zpow_natCast]
      exact hx2zP
    rw [mul_comm (-j₂), zpow_mul]
    exact hcm2.zpow_right (-j₂)
  have hx2z : x₂ * z = z * x₂ :=
    hconj_pow_sub_one x₂ c₂ hc2_0 hc2_ne1 j₂ hx2p hcm2zP hrel5
  exact ⟨hx1z, hx2z⟩

/-- For any odd prime $p$ and $n \ge 3$ with $p \mid j$ or $p \mid k$, the element
$z = x_3^{p-1}$ lies in the center of `SchulteAutGroup p n a aInv j k`. -/
theorem schulteZ_mem_center (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    schulteZ p n a aInv j k ∈ Subgroup.center (SchulteAutGroup p n a aInv j k) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  let x₁ := schulteX1 p n a aInv j k
  let x₂ := schulteX2 p n a aInv j k
  let x₃ := schulteX3 p n a aInv j k
  let z := schulteZ p n a aInv j k
  have hx1p : x₁ ^ p = 1 := schulteX1_pow p n a aInv j k
  have hx2p : x₂ ^ p = 1 := schulteX2_pow p n a aInv j k
  have hzp : z ^ (p ^ (n - 2)) = 1 := schulteZ_pow p n a aInv j k
  have hx3z : x₃ * z = z * x₃ := by
    dsimp [z, schulteZ, x₃]
    rw [← pow_succ', ← pow_succ]
  have hpow_z : ∀ (c : ℤ),
      x₃ ^ (c * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) = z ^ (c * (p ^ (n - 3) : ℕ)) := by
    intro c
    have hz_def : z = x₃ ^ ((p - 1 : ℕ) : ℤ) := by rw [zpow_natCast]; rfl
    rw [hz_def, ← zpow_mul]
    congr 1
    push_cast [hp.one_le]
    ring
  have hrel4 : x₃⁻¹ * x₁ * x₃ = x₁ ^ a * z ^ (-j * (p ^ (n - 3) : ℕ)) := by
    have h := schulteX3_inv_mul_X1_mul_X3 p n a aInv j k
    rwa [← neg_mul, hpow_z] at h
  have hrel5 : x₃⁻¹ * x₂ * x₃ = x₂ ^ aInv * z ^ (-k * (p ^ (n - 3) : ℕ)) := by
    have h := schulteX3_inv_mul_X2_mul_X3 p n a aInv j k
    rwa [← neg_mul, hpow_z] at h
  have hrel6 : x₁⁻¹ * x₂⁻¹ * x₁ * x₂ = z ^ (p ^ (n - 3)) :=
    schulte_comm_X1_X2 p n hp.one_le a aInv j k
  obtain ⟨_, ha_ne1⟩ := orderOf_zmod_prime_of_primitiveRoot p n hp hp_odd hn a ha
  have haInv_ne1 : (aInv : ZMod p) ≠ 1 := by
    intro h1
    rw [h1, mul_one] at haInv
    exact ha_ne1 haInv
  have hx1z_and_hx2z : x₁ * z = z * x₁ ∧ x₂ * z = z * x₂ := by
    rcases hjk with hj0 | hk0
    · exact schulteZ_comm_generators p n hp hp_odd hn x₁ x₂ x₃ z a aInv j k
        hx1p hx2p hzp (Or.inl rfl) hx3z haInv ha_ne1 hrel4 hrel5 hrel6 hj0
    · have hzp_inv : (z⁻¹) ^ (p ^ (n - 2)) = 1 := by rw [inv_pow, hzp, inv_one]
      have hcm3z : Commute x₃ z := hx3z
      have hx3z_inv : x₃ * z⁻¹ = z⁻¹ * x₃ := hcm3z.inv_right.eq
      have hinv_zpow_neg : ∀ m : ℤ,
          z ^ (-m * (p ^ (n - 3) : ℕ)) = (z⁻¹) ^ (-(-m) * (p ^ (n - 3) : ℕ)) := fun m ↦ by
        rw [neg_neg, inv_zpow, ← zpow_neg, neg_mul]
      have hrel4_inv : x₃⁻¹ * x₂ * x₃ = x₂ ^ aInv * (z⁻¹) ^ (-(-k) * (p ^ (n - 3) : ℕ)) := by
        rw [hrel5, hinv_zpow_neg k]
      have hrel5_inv : x₃⁻¹ * x₁ * x₃ = x₁ ^ a * (z⁻¹) ^ (-(-j) * (p ^ (n - 3) : ℕ)) := by
        rw [hrel4, hinv_zpow_neg j]
      have hcomm21 : x₂⁻¹ * x₁⁻¹ * x₂ * x₁ = (z⁻¹) ^ (p ^ (n - 3)) := by
        rw [inv_pow, ← hrel6]
        group
      have hk0' : ((-k : ℤ) : ZMod p) = 0 := by push_cast; rw [hk0, neg_zero]
      obtain ⟨hx2z_inv, hx1z_inv⟩ := schulteZ_comm_generators p n hp hp_odd hn x₂ x₁ x₃ z⁻¹
        aInv a (-k) (-j) hx2p hx1p hzp_inv (Or.inr (inv_inv z).symm) hx3z_inv
        (mul_comm (a : ZMod p) (aInv : ZMod p) ▸ haInv) haInv_ne1
        hrel4_inv hrel5_inv hcomm21 hk0'
      have hcm1 : Commute x₁ z⁻¹ := hx1z_inv
      have hcm2 : Commute x₂ z⁻¹ := hx2z_inv
      exact ⟨by simpa using hcm1.inv_right.eq, by simpa using hcm2.inv_right.eq⟩
  let π : FreeGroup (Fin 3) →* SchulteAutGroup p n a aInv j k :=
    PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
  have hword : ∀ w : FreeGroup (Fin 3), π w * z = z * π w := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i =>
      fin_cases i
      · exact hx1z_and_hx2z.1
      · exact hx1z_and_hx2z.2
      · exact hx3z
    | inv_of i =>
      have hcm : Commute (π (FreeGroup.of i)) z := by
        fin_cases i
        · exact hx1z_and_hx2z.1
        · exact hx1z_and_hx2z.2
        · exact hx3z
      rw [map_inv]
      exact hcm.inv_left.eq
    | mul w₁ w₂ ih₁ ih₂ =>
      rw [map_mul]
      exact Commute.mul_left ih₁ ih₂
  rw [Subgroup.mem_center_iff]
  intro g
  rcases QuotientGroup.mk_surjective g with ⟨w, rfl⟩
  exact hword w

private def counterPerm9 (f g : Fin 9 → Fin 9) (hfg : ∀ i : Fin 9, g (f i) = i)
    (hgf : ∀ i : Fin 9, f (g i) = i) : Equiv.Perm (Fin 9) where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf

/-- Counterexample showing that the hypothesis $p \mid j \lor p \mid k$ in
`schulteZ_mem_center` is necessary: for $(p, n, a, a^{-1}, j, k) = (3, 3, 2, 2, 1, 2)$, all
parameter conditions hold ($2$ is a primitive root modulo $9$ and $2 \cdot 2 \equiv 1 \pmod{3}$),
yet $z = x_3^2$ is not central in `SchulteAutGroup 3 3 2 2 1 2` (witnessed by a faithful
transitive action on $9$ cosets). -/
theorem schulteZ_not_mem_center_counterexample :
    Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ 3 ≤ (3 : ℕ) ∧
      IsPrimitiveRoot ((2 : ℤ) : ZMod (3 ^ (3 - 1))) (3 ^ (3 - 2) * (3 - 1)) ∧
      ((2 : ℤ) : ZMod 3) * ((2 : ℤ) : ZMod 3) = 1 ∧
      schulteZ 3 3 2 2 1 2 ∉ Subgroup.center (SchulteAutGroup 3 3 2 2 1 2) := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_⟩
  · rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun d hd ↦ ?_⟩
    have hpow : ((2 : ℤ) : ZMod (3 ^ (3 - 1))) ^ (d % 6) = 1 := by
      have h26 : ((2 : ℤ) : ZMod (3 ^ (3 - 1))) ^ 6 = 1 := by decide
      calc
        ((2 : ℤ) : ZMod (3 ^ (3 - 1))) ^ (d % 6)
          = (((2 : ℤ) : ZMod (3 ^ (3 - 1))) ^ 6) ^ (d / 6) *
              ((2 : ℤ) : ZMod (3 ^ (3 - 1))) ^ (d % 6) := by
            rw [h26, one_pow, one_mul]
        _ = ((2 : ℤ) : ZMod (3 ^ (3 - 1))) ^ (6 * (d / 6) + d % 6) := by
            rw [← pow_mul, ← pow_add]
        _ = ((2 : ℤ) : ZMod (3 ^ (3 - 1))) ^ d := by rw [Nat.div_add_mod]
        _ = 1 := hd
    have hmod0 : d % 6 = 0 := by
      have hfin : ∀ r : Fin 6, ((2 : ℤ) : ZMod (3 ^ (3 - 1))) ^ r.1 = 1 → r.1 = 0 := by decide
      exact hfin ⟨d % 6, Nat.mod_lt d (by decide)⟩ hpow
    exact Nat.dvd_of_mod_eq_zero hmod0
  · let g₁ : Equiv.Perm (Fin 9) :=
      counterPerm9 ![0, 1, 5, 2, 4, 3, 6, 7, 8] ![0, 1, 3, 5, 4, 2, 6, 7, 8]
        (by decide) (by decide)
    let g₂ : Equiv.Perm (Fin 9) :=
      counterPerm9 ![1, 2, 0, 8, 5, 7, 3, 4, 6] ![2, 0, 1, 6, 7, 4, 8, 5, 3]
        (by decide) (by decide)
    let g₃ : Equiv.Perm (Fin 9) :=
      counterPerm9 ![0, 3, 1, 4, 5, 6, 2, 8, 7] ![0, 2, 6, 1, 3, 4, 5, 8, 7]
        (by decide) (by decide)
    let φ : SchulteAutGroup 3 3 2 2 1 2 →* Equiv.Perm (Fin 9) :=
      PresentedGroup.toGroup
          (f := fun i : Fin 3 ↦ if i = 0 then g₁ else if i = 1 then g₂ else g₃) <| by
        refine schulte_lift_eq_one 3 3 2 2 1 2 g₁ g₂ g₃ ?_ ?_ ?_ ?_ ?_ ?_
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
    intro hz
    have hcomm := Subgroup.mem_center_iff.mp hz (schulteX2 3 3 2 2 1 2)
    have himg := congrArg φ hcomm
    have hx2 : φ (schulteX2 3 3 2 2 1 2) = g₂ := PresentedGroup.toGroup.of _ (x := 1)
    have hz_img : φ (schulteZ 3 3 2 2 1 2) = g₃ ^ 2 := by
      change φ (schulteX3 3 3 2 2 1 2 ^ (3 - 1)) = g₃ ^ 2
      rw [map_pow]
      have hx3 : φ (schulteX3 3 3 2 2 1 2) = g₃ := PresentedGroup.toGroup.of _ (x := 2)
      rw [hx3]
    rw [map_mul, map_mul, hx2, hz_img] at himg
    exact (by decide : g₂ * g₃ ^ 2 ≠ g₃ ^ 2 * g₂) himg

end SchultePresentation

end Papers.arxiv_1304_4632
