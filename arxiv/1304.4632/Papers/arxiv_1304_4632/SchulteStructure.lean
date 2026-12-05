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

public import PaperLib.GroupTheory.Automorphism.Outer
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_1304_4632.MetacyclicGroup
public import Papers.arxiv_1304_4632.SchulteAutomorphismIso
public import Papers.arxiv_1304_4632.SchultePresentation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Structure of Schulte's Automorphism Group $A \cong \mathrm{Aut}(G)$ and Center Identification

This module formalizes the structural properties of Schulte's presentation $A$ for
$\mathrm{Aut}(G)$ from Section 3 of Ben Kane and Andrew Shallue, *Lifting Automorphisms of
Quotients by Central Subgroups* (`arXiv:1304.4632v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1304_4632.schulte_normal_form`,
  `Papers.arxiv_1304_4632.schulte_normal_form_unique`,
  `Papers.arxiv_1304_4632.finite_schulteAutGroup`,
  `Papers.arxiv_1304_4632.card_schulteAutGroup`: normal form $x_1^c x_2^d x_3^t$, finiteness,
  and cardinality $|A| = (p - 1) p^n$.
- `Papers.arxiv_1304_4632.schulteAutEquivMulAut`: explicit isomorphism
  `SchulteAutGroup p n a aInv j k ≃* MulAut (MetacyclicGroup p n)`.
- `Papers.arxiv_1304_4632.schulteInnSubgroup`,
  `Papers.arxiv_1304_4632.orderOf_conj_metacyclicX`,
  `Papers.arxiv_1304_4632.orderOf_conj_metacyclicY`,
  `Papers.arxiv_1304_4632.zpowers_conj_metacyclicX_eq`,
  `Papers.arxiv_1304_4632.zpowers_conj_metacyclicY_eq`,
  `Papers.arxiv_1304_4632.map_schulteInnSubgroup_eq_innerAut`: identification of
  $I = \langle x_1, x_3^{(p-1)p^{n-3}} \rangle$ with $\mathrm{Inn}(G)$ when $j \equiv 0 \pmod{p}$.
- `Papers.arxiv_1304_4632.schulteZSubgroup`, `Papers.arxiv_1304_4632.SchulteQuotModel`,
  `Papers.arxiv_1304_4632.schulteQuotZEquiv`, `Papers.arxiv_1304_4632.orderOf_schulteZ`,
  `Papers.arxiv_1304_4632.center_schulteQuotZ_eq_bot`,
  `Papers.arxiv_1304_4632.center_schulteAutGroup_eq_zpowers`: semidirect product quotient
  $A / \langle z \rangle \cong (C_p \times C_p) \rtimes C_{p-1}$, triviality of its center,
  $\mathrm{ord}(z) = p^{n-2}$, and $Z(A) = \langle z \rangle$.

## Source correspondence

Corresponds to Section 3, lines 571–595 of `main.tex`
(`arXiv:1304.4632v1`).
-/

public section

namespace Papers.arxiv_1304_4632

section NormalForm

private lemma schulteX3_pow (p n : ℕ) (a aInv j k : ℤ) :
    schulteX3 p n a aInv j k ^ ((p - 1) * p ^ (n - 2)) = 1 := by
  rw [pow_mul]; exact schulteZ_pow p n a aInv j k
private lemma pow_zmod_val_eq_zpow {G : Type*} [Group G] {m : ℕ} [NeZero m] {g : G}
    (hg : g ^ m = 1) (e : ℤ) : g ^ (e : ZMod m).val = g ^ e := by
  have hdvd : (m : ℤ) ∣ e - ((e : ZMod m).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨q, hq⟩
  conv_rhs => rw [show e = ((e : ZMod m).val : ℤ) + (m : ℤ) * q by omega]
  rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hg, one_zpow, mul_one]
private def schulteNormalTuple (p n : ℕ) (a aInv j k : ℤ)
    (q : Fin p × Fin p × Fin ((p - 1) * p ^ (n - 2))) : SchulteAutGroup p n a aInv j k :=
  schulteX1 p n a aInv j k ^ q.1.1 * schulteX2 p n a aInv j k ^ q.2.1.1 *
    schulteX3 p n a aInv j k ^ q.2.2.1
private lemma schulteNormalTuple_surjective (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Function.Surjective (schulteNormalTuple p n a aInv j k) := by
  set M := (p - 1) * p ^ (n - 2)
  have hp_pos : 0 < p := hp.pos
  have hM_pos : 0 < M := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)
  have : NeZero p := ⟨hp_pos.ne'⟩; have : NeZero M := ⟨hM_pos.ne'⟩
  let x₁ := schulteX1 p n a aInv j k; let x₂ := schulteX2 p n a aInv j k
  let x₃ := schulteX3 p n a aInv j k; let z := schulteZ p n a aInv j k
  have hx1p : x₁ ^ p = 1 := schulteX1_pow p n a aInv j k
  have hx2p : x₂ ^ p = 1 := schulteX2_pow p n a aInv j k
  have hx3M : x₃ ^ M = 1 := schulteX3_pow p n a aInv j k
  have hz_mem : z ∈ Subgroup.center (SchulteAutGroup p n a aInv j k) :=
    schulteZ_mem_center p n hp hp_odd hn a aInv j k ha haInv hjk
  have hz_comm : ∀ (m : ℤ) (g : SchulteAutGroup p n a aInv j k), Commute (z ^ m) g := fun m g ↦
    Commute.zpow_left (Subgroup.mem_center_iff.mp hz_mem g).symm m
  let S : Set (SchulteAutGroup p n a aInv j k) := Set.range (schulteNormalTuple p n a aInv j k)
  have h1S : (1 : SchulteAutGroup p n a aInv j k) ∈ S :=
    ⟨(⟨0, hp_pos⟩, ⟨0, hp_pos⟩, ⟨0, hM_pos⟩), by simp [schulteNormalTuple]⟩
  let T : Submonoid (SchulteAutGroup p n a aInv j k) :=
    { carrier := { g | ∀ s ∈ S, g * s ∈ S }, one_mem' := fun s hs ↦ by simpa using hs
      mul_mem' := fun hg₁ hg₂ s hs ↦ by rw [mul_assoc]; exact hg₁ _ (hg₂ s hs) }
  have hmk_S : ∀ c d t : ℤ, x₁ ^ c * x₂ ^ d * x₃ ^ t ∈ S := fun c d t ↦ by
    refine ⟨(⟨(c : ZMod p).val, ZMod.val_lt _⟩, ⟨(d : ZMod p).val, ZMod.val_lt _⟩,
      ⟨(t : ZMod M).val, ZMod.val_lt _⟩), ?_⟩; dsimp [schulteNormalTuple]
    rw [pow_zmod_val_eq_zpow hx1p c, pow_zmod_val_eq_zpow hx2p d, pow_zmod_val_eq_zpow hx3M t]
  have hz_x3 : ∀ m : ℤ, z ^ m = x₃ ^ (((p - 1 : ℕ) : ℤ) * m) := fun m ↦ by
    change (x₃ ^ (p - 1)) ^ m = _; rw [← zpow_natCast, ← zpow_mul]
  have hx1_T : x₁ ∈ T := fun _ ⟨⟨c, d, t⟩, hq⟩ ↦ by
    subst hq; dsimp [schulteNormalTuple]
    rw [show x₁ * (x₁ ^ c.1 * x₂ ^ d.1 * x₃ ^ t.1) = x₁ ^ ((c.1 : ℤ) + 1) * x₂ ^ (d.1 : ℤ) *
      x₃ ^ (t.1 : ℤ) by rw [zpow_add, zpow_one, zpow_natCast, zpow_natCast, zpow_natCast]; group]
    exact hmk_S _ _ _
  have hx2_inv_T : x₂⁻¹ ∈ T := fun _ ⟨⟨c, d, t⟩, hq⟩ ↦ by
    subst hq; dsimp [schulteNormalTuple]
    have h212 : x₂⁻¹ * x₁ * x₂ = x₁ * z ^ (p ^ (n - 3)) := by
      rw [← schulte_comm_X1_X2 p n hp.one_le a aInv j k]; dsimp [x₁, x₂]; group
    have hconj : x₂⁻¹ * x₁ ^ c.1 * x₂ = x₁ ^ c.1 * z ^ (c.1 * p ^ (n - 3)) := by
      have hp_conj : x₂⁻¹ * x₁ ^ c.1 * x₂ = (x₂⁻¹ * x₁ * x₂) ^ c.1 := by
        simpa [MulAut.conj_apply] using map_pow (MulAut.conj x₂⁻¹) x₁ c.1
      rw [hp_conj, h212, (Commute.pow_right (Subgroup.mem_center_iff.mp hz_mem x₁)
        (p ^ (n - 3))).mul_pow, ← pow_mul, mul_comm (p ^ (n - 3)) c.1]
    have hcm_z2 : z ^ (c.1 * p ^ (n - 3)) * (x₂⁻¹ * x₂ ^ d.1) =
        (x₂⁻¹ * x₂ ^ d.1) * z ^ (c.1 * p ^ (n - 3)) :=
      (Commute.pow_left (Subgroup.mem_center_iff.mp hz_mem (x₂⁻¹ * x₂ ^ d.1)).symm _).eq
    have heq : x₂⁻¹ * (x₁ ^ c.1 * x₂ ^ d.1 * x₃ ^ t.1) =
        x₁ ^ (c.1 : ℤ) * x₂ ^ ((d.1 : ℤ) - 1) *
          x₃ ^ (((p - 1 : ℕ) : ℤ) * ((c.1 * p ^ (n - 3) : ℕ) : ℤ) + (t.1 : ℤ)) := by
      rw [show x₂⁻¹ * (x₁ ^ c.1 * x₂ ^ d.1 * x₃ ^ t.1) =
        (x₂⁻¹ * x₁ ^ c.1 * x₂) * (x₂⁻¹ * x₂ ^ d.1) * x₃ ^ t.1 by group,
        hconj, mul_assoc (x₁ ^ c.1), hcm_z2, ← zpow_natCast z, hz_x3, sub_eq_add_neg, zpow_add x₂,
        zpow_neg, zpow_one, zpow_add x₃, zpow_natCast, zpow_natCast, zpow_natCast]; group
    rw [heq]; exact hmk_S _ _ _
  have hx3_inv_T : x₃⁻¹ ∈ T := fun _ ⟨⟨c, d, t⟩, hq⟩ ↦ by
    subst hq; dsimp [schulteNormalTuple]
    let w : ℤ := ((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)
    have hconj3 : ∀ (g : SchulteAutGroup p n a aInv j k) (e s : ℤ) (m : ℕ),
        x₃⁻¹ * g * x₃ = g ^ e * x₃ ^ (-(s * w)) →
        x₃⁻¹ * g ^ m * x₃ = g ^ (e * (m : ℤ)) * z ^ (-(s * (m : ℤ)) * (p ^ (n - 3) : ℕ)) := by
      intro g e s m hr
      have hp_conj : x₃⁻¹ * g ^ m * x₃ = (x₃⁻¹ * g * x₃) ^ m := by
        simpa [MulAut.conj_apply] using map_pow (MulAut.conj x₃⁻¹) g m
      have hw_z : x₃ ^ ((-s) * w) = z ^ ((-s) * (p ^ (n - 3) : ℕ)) := by
        rw [hz_x3]; congr 1; push_cast [hp.one_le]; ring
      rw [← neg_mul s, hw_z] at hr
      rw [hp_conj, hr, ((hz_comm _ _).symm).mul_pow, ← zpow_natCast (g ^ e), ← zpow_mul,
        ← zpow_natCast (z ^ _), ← zpow_mul]; congr 2; ring
    have h313 := hconj3 x₁ a j c.1 (schulteX3_inv_mul_X1_mul_X3 p n a aInv j k)
    have h323 := hconj3 x₂ aInv k d.1 (schulteX3_inv_mul_X2_mul_X3 p n a aInv j k)
    set e₁ : ℤ := -(j * (c.1 : ℤ)) * (p ^ (n - 3) : ℕ)
    set e₂ : ℤ := -(k * (d.1 : ℤ)) * (p ^ (n - 3) : ℕ)
    have heq : x₃⁻¹ * (x₁ ^ c.1 * x₂ ^ d.1 * x₃ ^ t.1) =
        x₁ ^ (a * (c.1 : ℤ)) * x₂ ^ (aInv * (d.1 : ℤ)) *
          x₃ ^ (((p - 1 : ℕ) : ℤ) * (e₁ + e₂) + ((t.1 : ℤ) - 1)) := by
      rw [show x₃⁻¹ * (x₁ ^ c.1 * x₂ ^ d.1 * x₃ ^ t.1) =
        (x₃⁻¹ * x₁ ^ c.1 * x₃) * (x₃⁻¹ * x₂ ^ d.1 * x₃) * (x₃⁻¹ * x₃ ^ t.1) by group,
        h313, h323, show x₁ ^ (a * ↑c.1) * z ^ e₁ * (x₂ ^ (aInv * ↑d.1) * z ^ e₂) *
        (x₃⁻¹ * x₃ ^ t.1) = x₁ ^ (a * ↑c.1) * (z ^ e₁ * x₂ ^ (aInv * ↑d.1)) * z ^ e₂ *
        (x₃⁻¹ * x₃ ^ t.1) by group, (hz_comm e₁ _).eq,
        show x₁ ^ (a * ↑c.1) * (x₂ ^ (aInv * ↑d.1) * z ^ e₁) * z ^ e₂ * (x₃⁻¹ * x₃ ^ t.1) =
        x₁ ^ (a * ↑c.1) * x₂ ^ (aInv * ↑d.1) * (z ^ e₁ * z ^ e₂ * (x₃⁻¹ * x₃ ^ t.1)) by group,
        ← zpow_add, hz_x3, sub_eq_add_neg, zpow_add x₃, zpow_add x₃, zpow_neg, zpow_one,
        zpow_natCast]; group
    rw [heq]; exact hmk_S _ _ _
  have hT_inv : ∀ (g : SchulteAutGroup p n a aInv j k) (m : ℕ),
      0 < m → g ∈ T → g ^ m = 1 → g⁻¹ ∈ T := fun g m hm hg hpow ↦
    eq_inv_of_mul_eq_one_left (show g ^ (m - 1) * g = 1 by
      rw [← pow_succ, Nat.sub_add_cancel hm, hpow]) ▸ T.pow_mem hg (m - 1)
  have hx1_inv_T : x₁⁻¹ ∈ T := hT_inv _ _ hp_pos hx1_T hx1p
  have hx2_T : x₂ ∈ T := inv_inv x₂ ▸ hT_inv _ _ hp_pos hx2_inv_T (by rw [inv_pow, hx2p, inv_one])
  have hx3_T : x₃ ∈ T := inv_inv x₃ ▸ hT_inv _ _ hM_pos hx3_inv_T (by rw [inv_pow, hx3M, inv_one])
  let π : FreeGroup (Fin 3) →* SchulteAutGroup p n a aInv j k :=
    PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
  have hword : ∀ w : FreeGroup (Fin 3), π w ∈ T := fun w ↦ by
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact T.one_mem
    | of i => fin_cases i <;> assumption
    | inv_of i => rw [map_inv]; fin_cases i <;> assumption
    | mul w₁ w₂ ih₁ ih₂ => rw [map_mul]; exact T.mul_mem ih₁ ih₂
  intro g; rcases QuotientGroup.mk_surjective g with ⟨w, rfl⟩
  have hgS : π w * 1 ∈ S := hword w 1 h1S; rwa [mul_one] at hgS

/-- Every element of `SchulteAutGroup p n a aInv j k` admits a normal-form factorization
$x_1^c x_2^d x_3^t$ with $0 \le c, d < p$ and $0 \le t < (p - 1) p^{n-2}$. -/
theorem schulte_normal_form (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (g : SchulteAutGroup p n a aInv j k) :
    ∃ (c d : Fin p) (t : Fin ((p - 1) * p ^ (n - 2))),
      g = schulteX1 p n a aInv j k ^ c.1 * schulteX2 p n a aInv j k ^ d.1 *
        schulteX3 p n a aInv j k ^ t.1 := by
  rcases schulteNormalTuple_surjective p n hp hp_odd hn a aInv j k ha haInv hjk g with
    ⟨⟨c, d, t⟩, hq⟩; exact ⟨c, d, t, hq.symm⟩

/-- `SchulteAutGroup p n a aInv j k` is finite when $p$ is an odd prime, $n \ge 3$, $a$ is a
primitive root modulo $p^{n-1}$, $a \cdot a^{-1} \equiv 1 \pmod{p}$, and
$p \mid j \lor p \mid k$. -/
theorem finite_schulteAutGroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Finite (SchulteAutGroup p n a aInv j k) :=
  Finite.of_surjective _ (schulteNormalTuple_surjective p n hp hp_odd hn a aInv j k ha haInv hjk)

/-- The cardinality of `SchulteAutGroup p n a aInv j k` is at most $(p - 1) p^n$. -/
theorem card_schulteAutGroup_le (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Nat.card (SchulteAutGroup p n a aInv j k) ≤ (p - 1) * p ^ n := by
  have hle := Nat.card_le_card_of_surjective _
    (schulteNormalTuple_surjective p n hp hp_odd hn a aInv j k ha haInv hjk)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin] at hle
  refine hle.trans_eq (by (conv_rhs => rw [show n = (n - 2) + 2 by omega, pow_add]); ring)

end NormalForm

section AutomorphismGroupIso

private def zmodShift (p n : ℕ) (c : ZMod p) : ZMod (p ^ (n - 1)) :=
  (c.val : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) ^ (n - 2)
private lemma pow_sub_two_sq_eq_zero (p n : ℕ) (hn : 3 ≤ n) :
    ((p : ZMod (p ^ (n - 1))) ^ (n - 2)) ^ 2 = 0 := by
  rw [← pow_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact Nat.pow_dvd_pow p (by omega)
private lemma one_add_pow_sub_two_pow' (p n : ℕ) (hn : 3 ≤ n) (m : ℕ) :
    (1 + (p : ZMod (p ^ (n - 1))) ^ (n - 2)) ^ m =
      1 + (m : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) ^ (n - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    linear_combination (m : ZMod (p ^ (n - 1))) * pow_sub_two_sq_eq_zero p n hn
private lemma intCast_mul_pow_sub_two_eq_zmodShift (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n)
    (m : ℤ) : (m : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) ^ (n - 2) =
      zmodShift p n (m : ZMod p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdvd : (p : ℤ) ∣ m - (((m : ZMod p).val : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hm : (m : ZMod (p ^ (n - 1))) = ((m : ZMod p).val : ZMod (p ^ (n - 1))) +
      (p : ZMod (p ^ (n - 1))) * (q : ZMod (p ^ (n - 1))) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod (p ^ (n - 1)))
      (show m = (((m : ZMod p).val : ℕ) : ℤ) + (p : ℤ) * q by omega)
  have hp0 : (p : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) ^ (n - 2) = 0 := by
    rw [← pow_succ', show n - 2 + 1 = n - 1 by omega, ← Nat.cast_pow, ZMod.natCast_self]
  rw [hm, zmodShift]; linear_combination (q : ZMod (p ^ (n - 1))) * hp0
private lemma natCast_mul_pow_sub_two_eq_zmodShift (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n)
    (m : ℕ) : (m : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) ^ (n - 2) =
      zmodShift p n (m : ZMod p) := by
  simpa using intCast_mul_pow_sub_two_eq_zmodShift p n hp hn m
private lemma zmodShift_zero (p n : ℕ) : zmodShift p n 0 = 0 := by simp [zmodShift]
private lemma zmodShift_add (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) (c₁ c₂ : ZMod p) :
    zmodShift p n (c₁ + c₂) = zmodShift p n c₁ + zmodShift p n c₂ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 := natCast_mul_pow_sub_two_eq_zmodShift p n hp hn (c₁.val + c₂.val)
  rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val c₁, ZMod.natCast_zmod_val c₂] at h1
  rw [← h1, add_mul, zmodShift, zmodShift]
private lemma zmodShift_neg (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) (c : ZMod p) :
    zmodShift p n (-c) = -zmodShift p n c :=
  eq_neg_of_add_eq_zero_left (by rw [← zmodShift_add p n hp hn, neg_add_cancel, zmodShift_zero])
private lemma zmodShift_sub (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) (c₁ c₂ : ZMod p) :
    zmodShift p n (c₁ - c₂) = zmodShift p n c₁ - zmodShift p n c₂ := by
  rw [sub_eq_add_neg, zmodShift_add p n hp hn, zmodShift_neg p n hp hn, sub_eq_add_neg]
private lemma zmodShift_mul_zmodShift (p n : ℕ) (hn : 3 ≤ n) (c₁ c₂ : ZMod p) :
    zmodShift p n c₁ * zmodShift p n c₂ = 0 := by
  dsimp [zmodShift]; linear_combination
    (c₁.val : ZMod (p ^ (n - 1))) * (c₂.val : ZMod (p ^ (n - 1))) * pow_sub_two_sq_eq_zero p n hn
private lemma mul_zmodShift (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n)
    (x : ZMod (p ^ (n - 1))) (c : ZMod p) : x * zmodShift p n c =
      zmodShift p n (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x * c) := by
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p)
  have hx : π x = (x.val : ZMod p) := by
    (conv_lhs => rw [← ZMod.natCast_zmod_val x]); exact map_natCast π x.val
  (conv_lhs => rw [← ZMod.natCast_zmod_val x])
  rw [zmodShift, ← mul_assoc, ← Nat.cast_mul, natCast_mul_pow_sub_two_eq_zmodShift p n hp hn,
    Nat.cast_mul, ZMod.natCast_zmod_val, hx]
private lemma castHom_zmodShift (p n : ℕ) (hn : 3 ≤ n) (c : ZMod p) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (zmodShift p n c) = 0 := by
  let π := ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p)
  change π ((c.val : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) ^ (n - 2)) = 0
  rw [map_mul, map_pow, map_natCast, map_natCast, ZMod.natCast_self, zero_pow (by omega), mul_zero]
private lemma zmodShift_injective (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) :
    Function.Injective (zmodShift p n) := by
  have : NeZero p := ⟨hp.ne_zero⟩; intro c₁ c₂ h
  have hlt : ∀ c : ZMod p, c.val * p ^ (n - 2) < p ^ (n - 1) := fun c ↦ by
    rw [show p ^ (n - 1) = p * p ^ (n - 2) by rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']]
    exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt c) (pow_pos hp.pos _)
  have hval : ∀ c : ZMod p, (zmodShift p n c).val = c.val * p ^ (n - 2) := fun c ↦ by
    dsimp [zmodShift]; rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_natCast_of_lt (hlt c)]
  have heq : c₁.val * p ^ (n - 2) = c₂.val * p ^ (n - 2) := by rw [← hval c₁, ← hval c₂, h]
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) heq)
private def unitShift (p n : ℕ) (hn : 3 ≤ n) (c : ZMod p) : (ZMod (p ^ (n - 1)))ˣ :=
  ⟨1 + zmodShift p n c, 1 - zmodShift p n c,
    by linear_combination -zmodShift_mul_zmodShift p n hn c c,
    by linear_combination -zmodShift_mul_zmodShift p n hn c c⟩
private lemma unitShift_zero (p n : ℕ) (hn : 3 ≤ n) : unitShift p n hn 0 = 1 := by
  ext; simp [unitShift, zmodShift_zero]
private lemma unitShift_add (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) (c₁ c₂ : ZMod p) :
    unitShift p n hn (c₁ + c₂) = unitShift p n hn c₁ * unitShift p n hn c₂ := by
  ext; change 1 + zmodShift p n (c₁ + c₂) = (1 + zmodShift p n c₁) * (1 + zmodShift p n c₂)
  rw [zmodShift_add p n hp hn]; linear_combination -zmodShift_mul_zmodShift p n hn c₁ c₂
private noncomputable def unitAddShift (p n : ℕ) (hn : 3 ≤ n)
    (u : (ZMod (p ^ (n - 1)))ˣ) (s : ZMod p) : (ZMod (p ^ (n - 1)))ˣ :=
  u * unitShift p n hn ((ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p) u.1)⁻¹ * s)
private lemma unitAddShift_val (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n)
    (u : (ZMod (p ^ (n - 1)))ˣ) (s : ZMod p) :
    (unitAddShift p n hn u s).1 = u.1 + zmodShift p n s := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let π := ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p)
  have hu_ne : π u.1 ≠ 0 := fun h0 ↦ by
    have h1 : π (u.1 * (↑u⁻¹ : ZMod (p ^ (n - 1)))) = 0 := by rw [map_mul, h0, zero_mul]
    rw [u.mul_inv, map_one] at h1; exact one_ne_zero h1
  change u.1 * (1 + zmodShift p n ((π u.1)⁻¹ * s)) = u.1 + zmodShift p n s
  rw [mul_add, mul_one, mul_zmodShift p n hp hn]
  change u.1 + zmodShift p n (π u.1 * ((π u.1)⁻¹ * s)) = u.1 + zmodShift p n s
  rw [← mul_assoc, mul_inv_cancel₀ hu_ne, one_mul]
private def zmodModToSub {p n : ℕ} (hn : 3 ≤ n) :
    ZMod (p ^ (n - 3 + 2)) ≃+* ZMod (p ^ (n - 1)) :=
  ZMod.ringEquivCongr (congrArg (p ^ ·) (by omega))
private lemma zmodCast_eq_symm_zmodModToSub {p n : ℕ} (hp : Nat.Prime p) (hn : 3 ≤ n)
    (x : ZMod (p ^ (n - 1))) :
    (ZMod.cast x : ZMod (p ^ (n - 3 + 2))) = (zmodModToSub hn).symm x := by
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h : ∀ (a b : ℕ) [NeZero b] (hab : a = b) (y : ZMod b),
      (ZMod.cast y : ZMod a) = (ZMod.ringEquivCongr hab).symm y :=
    fun a b _ hab y ↦ by subst hab; simp
  exact h _ _ (congrArg (p ^ ·) (by omega)) x
private lemma zmodModToSub_symm_zmodShift (p n : ℕ) (hn : 3 ≤ n) (c : ZMod p) :
    (zmodModToSub hn).symm (zmodShift p n c) =
      (c.val : ZMod (p ^ (n - 3 + 2))) * (p : ZMod (p ^ (n - 3 + 2))) ^ (n - 2) := by
  simp [zmodShift, zmodModToSub]
private lemma modular_inl_eq (p n : ℕ) (hn : 3 ≤ n) (x : ZMod (p ^ (n - 1))) :
    (SemidirectProduct.inl (Multiplicative.ofAdd ((zmodModToSub hn).symm x)) :
      ModularMaximalCyclicGroup p (n - 3)) =
      ⟨Multiplicative.ofAdd ((zmodModToSub hn).symm x), Multiplicative.ofAdd 0⟩ :=
  SemidirectProduct.ext rfl (by simp)
private lemma modular_inr_eq (p n : ℕ) (hn : 3 ≤ n) (y : ZMod p) :
    (SemidirectProduct.inr (Multiplicative.ofAdd y) : ModularMaximalCyclicGroup p (n - 3)) =
      ⟨Multiplicative.ofAdd ((zmodModToSub hn).symm 0), Multiplicative.ofAdd y⟩ :=
  SemidirectProduct.ext (by simp) rfl
private lemma modular_mul_mk_mod (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n)
    (a₁ a₂ : ZMod (p ^ (n - 1))) (b₁ b₂ : ZMod p) :
    (⟨Multiplicative.ofAdd ((zmodModToSub hn).symm a₁), Multiplicative.ofAdd b₁⟩ :
        ModularMaximalCyclicGroup p (n - 3)) *
      ⟨Multiplicative.ofAdd ((zmodModToSub hn).symm a₂), Multiplicative.ofAdd b₂⟩ =
      ⟨Multiplicative.ofAdd ((zmodModToSub hn).symm
          (a₁ + (1 + (p : ZMod (p ^ (n - 1))) ^ (n - 2)) ^ b₁.val * a₂)),
        Multiplicative.ofAdd (b₁ + b₂)⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
  rw [SemidirectProduct.mul_left, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd,
    SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd, toAdd_ofAdd, ZMod.cast_eq_val,
    zpow_natCast, ModularMaximalCyclicGroup.val_scaleUnit_pow, one_add_pow_sub_two_pow' p n hn]
  simp only [map_add, map_mul, map_one, map_natCast, map_pow, show n - 2 = n - 3 + 1 by omega]
private lemma modular_pow_mk_mod (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n)
    (a : ZMod (p ^ (n - 1))) (b : ZMod p) (m : ℕ) :
    (⟨Multiplicative.ofAdd ((zmodModToSub hn).symm a), Multiplicative.ofAdd b⟩ :
        ModularMaximalCyclicGroup p (n - 3)) ^ m =
      ⟨Multiplicative.ofAdd ((zmodModToSub hn).symm (a * ((m : ZMod (p ^ (n - 1))) +
          zmodShift p n ((m.choose 2 : ZMod p) * b)))),
        Multiplicative.ofAdd ((m : ZMod p) * b)⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ModularMaximalCyclicGroup.pow_mk]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl
  rw [toAdd_ofAdd, toAdd_ofAdd]
  have h1 := natCast_mul_pow_sub_two_eq_zmodShift p n hp hn (m.choose 2 * b.val)
  rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val] at h1
  have h2 : (zmodModToSub hn).symm (zmodShift p n ((m.choose 2 : ZMod p) * b)) =
      (m.choose 2 : ZMod (p ^ (n - 3 + 2))) * (b.val : ZMod (p ^ (n - 3 + 2))) *
        (p : ZMod (p ^ (n - 3 + 2))) ^ (n - 3 + 1) := by
    rw [← h1]; simp only [map_mul, map_natCast, map_pow, show n - 2 = n - 3 + 1 by omega]
  simp only [map_mul, map_add, map_natCast, h2]
private lemma modularAutOfParams_mul (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (u₁ u₂ : (ZMod (p ^ (n - 1)))ˣ) (w₁ c₁ w₂ c₂ : ZMod p) :
    modularAutOfParams p n hp hp_odd hn u₁ w₁ c₁ *
        modularAutOfParams p n hp hp_odd hn u₂ w₂ c₂ =
      let π := ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p)
      modularAutOfParams p n hp hp_odd hn
        (unitAddShift p n hn (u₁ * u₂)
          (w₂ * c₁ - (2 : ZMod p)⁻¹ * π u₁.1 * π u₂.1 * (π u₂.1 - 1) * w₁))
        (w₂ + π u₂.1 * w₁) (c₁ + π u₁.1 * c₂) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p)
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ hp_odd
    ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
      |>.resolve_left hp.ne_one)
  have hdecomp : ∀ (a : ZMod (p ^ (n - 1))) (b : ZMod p),
      (⟨Multiplicative.ofAdd ((zmodModToSub hn).symm a), Multiplicative.ofAdd b⟩ :
        ModularMaximalCyclicGroup p (n - 3)) =
      (SemidirectProduct.inl (Multiplicative.ofAdd 1) :
        ModularMaximalCyclicGroup p (n - 3)) ^ a.val *
        (SemidirectProduct.inr (Multiplicative.ofAdd (-1)) :
          ModularMaximalCyclicGroup p (n - 3)) ^ (-b).val := fun a b ↦ by
    rw [show (1 : ZMod (p ^ (n - 3 + 2))) = (zmodModToSub hn).symm 1 from (map_one _).symm,
      modular_inl_eq p n hn, modular_inr_eq p n hn, modular_pow_mk_mod p n hp hn,
      modular_pow_mk_mod p n hp hn, modular_mul_mk_mod p n hp hn]
    exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd (congrArg (zmodModToSub hn).symm
      (by simp [zmodShift_zero]))) (congrArg Multiplicative.ofAdd (by simp))
  have hsum_eq : ∀ m : ℕ, (m.choose 2 : ZMod p) =
      (2 : ZMod p)⁻¹ * (m : ZMod p) * ((m : ZMod p) - 1) := fun m ↦ by
    have h2 : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
    have hcast : (2 : ZMod p) * (m.choose 2 : ZMod p) = (m : ZMod p) * ((m : ZMod p) - 1) := by
      rcases m with _ | m; · simp
      · simpa [Nat.cast_mul, Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) h2
    rw [← inv_mul_cancel_left₀ h2_ne (m.choose 2 : ZMod p), hcast, mul_assoc]
  apply modularAut_ext hp
  · rw [MulAut.mul_apply, modularAutOfParams_apply_X, modularAutOfParams_apply_X,
      zmodCast_eq_symm_zmodModToSub hp hn u₂.1, hdecomp u₂.1 (-w₂), map_mul, map_pow, map_pow,
      modularAutOfParams_apply_X, modularAutOfParams_apply_Y,
      zmodCast_eq_symm_zmodModToSub hp hn u₁.1, ← zmodModToSub_symm_zmodShift p n hn c₁,
      neg_neg, modular_pow_mk_mod p n hp hn, modular_pow_mk_mod p n hp hn,
      modular_mul_mk_mod p n hp hn, zmodCast_eq_symm_zmodModToSub hp hn]
    have hu₂_π : (u₂.1.val : ZMod p) = π u₂.1 := by
      (conv_rhs => rw [← ZMod.natCast_zmod_val u₂.1]); exact (map_natCast π _).symm
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd (congrArg (zmodModToSub hn).symm
      ?_)) (congrArg Multiplicative.ofAdd ?_)
    · rw [unitAddShift_val p n hp hn, Units.val_mul, ZMod.natCast_zmod_val u₂.1,
        hsum_eq u₂.1.val, hsum_eq w₂.val, ZMod.natCast_zmod_val w₂, hu₂_π,
        one_add_pow_sub_two_pow' p n hn, natCast_mul_pow_sub_two_eq_zmodShift p n hp hn]
      have hsecond : (1 + zmodShift p n (((π u₂.1 * -w₁).val : ℕ) : ZMod p)) *
          (zmodShift p n c₁ * ((w₂.val : ZMod (p ^ (n - 1))) +
            zmodShift p n ((2 : ZMod p)⁻¹ * w₂ * (w₂ - 1) * -1))) = zmodShift p n (w₂ * c₁) := by
        have h1 : zmodShift p n c₁ * ((w₂.val : ZMod (p ^ (n - 1))) +
            zmodShift p n ((2 : ZMod p)⁻¹ * w₂ * (w₂ - 1) * -1)) = zmodShift p n (w₂ * c₁) := by
          rw [mul_add, mul_comm (zmodShift p n c₁) (w₂.val : ZMod (p ^ (n - 1))),
            mul_zmodShift p n hp hn, zmodShift_mul_zmodShift p n hn, add_zero,
            map_natCast, ZMod.natCast_zmod_val]
        rw [h1, add_mul, one_mul, zmodShift_mul_zmodShift p n hn, add_zero]
      rw [hsecond, mul_add, mul_zmodShift p n hp hn, zmodShift_sub p n hp hn,
        show π u₁.1 * ((2 : ZMod p)⁻¹ * π u₂.1 * (π u₂.1 - 1) * -w₁) =
          -((2 : ZMod p)⁻¹ * π u₁.1 * π u₂.1 * (π u₂.1 - 1) * w₁) by ring,
        zmodShift_neg p n hp hn]; ring
    · change (u₂.1.val : ZMod p) * -w₁ + (w₂.val : ZMod p) * -1 = -(w₂ + π u₂.1 * w₁)
      rw [hu₂_π, ZMod.natCast_zmod_val]; ring
  · rw [MulAut.mul_apply, modularAutOfParams_apply_Y, modularAutOfParams_apply_Y,
      ← zmodModToSub_symm_zmodShift p n hn c₂, hdecomp (zmodShift p n c₂) (-1),
      map_mul, map_pow, map_pow, modularAutOfParams_apply_X, modularAutOfParams_apply_Y,
      zmodCast_eq_symm_zmodModToSub hp hn u₁.1, ← zmodModToSub_symm_zmodShift p n hn c₁]
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    rw [show (- -1 : ZMod p).val = 1 by rw [neg_neg, ZMod.val_one], pow_one,
      modular_pow_mk_mod p n hp hn, modular_mul_mk_mod p n hp hn,
      ← zmodModToSub_symm_zmodShift p n hn]
    have hz_mod : ((zmodShift p n c₂).val : ZMod p) = 0 := by
      have h0 := castHom_zmodShift p n hn c₂
      (conv_lhs at h0 => rw [← ZMod.natCast_zmod_val (zmodShift p n c₂)])
      rwa [map_natCast] at h0
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd (congrArg (zmodModToSub hn).symm
      ?_)) (congrArg Multiplicative.ofAdd ?_)
    · rw [ZMod.natCast_zmod_val, hsum_eq, hz_mod]
      simp only [mul_zero, zero_mul, zmodShift_zero, add_zero, ZMod.val_zero, pow_zero, one_mul]
      rw [mul_zmodShift p n hp hn, zmodShift_add p n hp hn, add_comm]
    · rw [hz_mod, zero_mul, zero_add]
private lemma bijective_of_surjective_of_natCard_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hf : Function.Surjective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  cases nonempty_fintype α; cases nonempty_fintype β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  exact (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩
private lemma modularAutOfParams_one (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : modularAutOfParams p n hp hp_odd hn 1 0 0 = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply modularAut_ext hp
  · rw [modularAutOfParams_apply_X, MulAut.one_apply,
      show (1 : ZMod (p ^ (n - 3 + 2))) = (zmodModToSub hn).symm 1 from (map_one _).symm,
      modular_inl_eq p n hn, zmodCast_eq_symm_zmodModToSub hp hn]; simp
  · rw [modularAutOfParams_apply_Y, MulAut.one_apply, modular_inr_eq p n hn]; simp
private lemma unitAddShift_zero (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n)
    (u : (ZMod (p ^ (n - 1)))ˣ) : unitAddShift p n hn u 0 = u := by
  ext; rw [unitAddShift_val p n hp hn, zmodShift_zero, add_zero]
private lemma zmod_cast_one (p n : ℕ) (hn : 3 ≤ n) :
    ((1 : ZMod (p ^ (n - 1))).cast : ZMod p) = 1 := by
  rw [← ZMod.castHom_apply (h := dvd_pow_self p (by omega : n - 1 ≠ 0)), map_one]
private noncomputable def modelAutCHom (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : Multiplicative (ZMod p) →* MulAut (ModularMaximalCyclicGroup p (n - 3)) where
  toFun x := modularAutOfParams p n hp hp_odd hn 1 0 (Multiplicative.toAdd x)
  map_one' := modularAutOfParams_one p n hp hp_odd hn
  map_mul' x y := by
    rw [modularAutOfParams_mul]; dsimp only
    simp [unitAddShift_zero p n hp hn, zmod_cast_one p n hn, toAdd_mul]
private noncomputable def modelAutUHom (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : Multiplicative (ZMod p) →* MulAut (ModularMaximalCyclicGroup p (n - 3)) where
  toFun x := modularAutOfParams p n hp hp_odd hn
    (unitShift p n hn (Multiplicative.toAdd x)) 0 0
  map_one' := by
    change modularAutOfParams p n hp hp_odd hn (unitShift p n hn 0) 0 0 = 1
    rw [unitShift_zero, modularAutOfParams_one]
  map_mul' x y := by
    change modularAutOfParams p n hp hp_odd hn
      (unitShift p n hn (Multiplicative.toAdd x + Multiplicative.toAdd y)) 0 0 = _
    rw [unitShift_add p n hp hn, modularAutOfParams_mul]; dsimp only
    simp [unitAddShift_zero p n hp hn]
private lemma modularAut_c_zpow (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (c : ZMod p) (m : ℤ) :
    modularAutOfParams p n hp hp_odd hn 1 0 c ^ m =
      modularAutOfParams p n hp hp_odd hn 1 0 ((m : ZMod p) * c) := by
  simpa [modelAutCHom, zsmul_eq_mul] using
    (map_zpow (modelAutCHom p n hp hp_odd hn) (Multiplicative.ofAdd c) m).symm
private lemma modularAut_w_zpow (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (w : ZMod p) (m : ℤ) :
    modularAutOfParams p n hp hp_odd hn 1 w 0 ^ m =
      modularAutOfParams p n hp hp_odd hn 1 ((m : ZMod p) * w) 0 := by
  let f : Multiplicative (ZMod p) →* MulAut (ModularMaximalCyclicGroup p (n - 3)) :=
    { toFun := fun x ↦ modularAutOfParams p n hp hp_odd hn 1 (Multiplicative.toAdd x) 0
      map_one' := modularAutOfParams_one p n hp hp_odd hn
      map_mul' := fun x y ↦ by
        rw [modularAutOfParams_mul]; dsimp only
        simp only [ZMod.castHom_apply, Units.val_one, zmod_cast_one p n hn, sub_self, mul_zero,
          zero_mul, one_mul, unitAddShift_zero p n hp hn, add_zero, toAdd_mul]
        rw [add_comm (Multiplicative.toAdd x)] }
  simpa [f, zsmul_eq_mul] using (map_zpow f (Multiplicative.ofAdd w) m).symm
private lemma modularAut_u0_pow (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (u : (ZMod (p ^ (n - 1)))ˣ) (c : ZMod p) (m : ℕ) :
    modularAutOfParams p n hp hp_odd hn u 0 c ^ m =
      let π := ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p)
      modularAutOfParams p n hp hp_odd hn (u ^ m) 0
        (c * ∑ i ∈ Finset.range m, (π u.1) ^ i) := by
  induction m with
  | zero => simp [modularAutOfParams_one]
  | succ m ih =>
    rw [pow_succ' _ m, ih, modularAutOfParams_mul]; dsimp only
    simp only [mul_zero, zero_mul, sub_zero, unitAddShift_zero p n hp hn, zero_add,
      Finset.sum_range_succ', pow_zero, pow_succ', ZMod.castHom_apply]
    congr 1; rw [← Finset.mul_sum]; ring
private lemma modularAut_unitShift_zpow (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (s : ZMod p) (m : ℤ) :
    modularAutOfParams p n hp hp_odd hn (unitShift p n hn s) 0 0 ^ m =
      modularAutOfParams p n hp hp_odd hn (unitShift p n hn ((m : ZMod p) * s)) 0 0 := by
  simpa [modelAutUHom, zsmul_eq_mul] using
    (map_zpow (modelAutUHom p n hp hp_odd hn) (Multiplicative.ofAdd s) m).symm
private lemma modularAut_u0_inv (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (u : (ZMod (p ^ (n - 1)))ˣ) (c : ZMod p) :
    (modularAutOfParams p n hp hp_odd hn u 0 c)⁻¹ =
      let π := ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p)
      modularAutOfParams p n hp hp_odd hn u⁻¹ 0 (-(π (u⁻¹).1 * c)) :=
  (eq_inv_of_mul_eq_one_left (by
    rw [modularAutOfParams_mul]
    simp [unitAddShift_zero p n hp hn, modularAutOfParams_one])).symm
private noncomputable def schulteUnitU3 (p n : ℕ) (hp : Nat.Prime p) (a : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1))) :
    (ZMod (p ^ (n - 1)))ˣ :=
  ((ha.isUnit (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt))).unit)⁻¹
private lemma schulteUnitU3_spec (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) (a : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1))) :
    let u₃ := schulteUnitU3 p n hp a ha
    ((u₃⁻¹ : (ZMod (p ^ (n - 1)))ˣ) : ZMod (p ^ (n - 1))) = (a : ZMod (p ^ (n - 1))) ∧
      orderOf u₃ = (p - 1) * p ^ (n - 2) ∧ Function.Surjective (fun t : ℕ ↦ u₃ ^ t) ∧
      (∃ r : ZMod p, r ≠ 0 ∧ unitShift p n hn r = u₃ ^ ((p - 1) * p ^ (n - 3))) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set u_a := (ha.isUnit
    (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt))).unit
  set u₃ : (ZMod (p ^ (n - 1)))ˣ := u_a⁻¹
  have hua_val : (u_a : ZMod (p ^ (n - 1))) = (a : ZMod (p ^ (n - 1))) := IsUnit.unit_spec _
  have hu3_inv : ((u₃⁻¹ : (ZMod (p ^ (n - 1)))ˣ) : ZMod (p ^ (n - 1))) =
      (a : ZMod (p ^ (n - 1))) := by rw [inv_inv, hua_val]
  have hord : orderOf u₃ = (p - 1) * p ^ (n - 2) := by
    rw [← ((IsPrimitiveRoot.coe_units_iff.mp (hua_val ▸ ha)).inv).eq_orderOf, mul_comm]
  have hzpow_top : Subgroup.zpowers u₃ = ⊤ := Subgroup.eq_of_le_of_card_ge le_top (by
    rw [Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega), show n - 1 - 1 = n - 2 by omega, Nat.card_zpowers,
      hord, mul_comm])
  have hsurj : Function.Surjective (fun t : ℕ ↦ u₃ ^ t) := fun u ↦ by
    rcases Subgroup.mem_zpowers_iff.mp (hzpow_top ▸ Subgroup.mem_top u) with ⟨z, rfl⟩
    set M := (p - 1) * p ^ (n - 2)
    have : NeZero M := ⟨(Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)).ne'⟩
    exact ⟨(z : ZMod M).val, pow_zmod_val_eq_zpow (hord ▸ pow_orderOf_eq_one u₃) z⟩
  set w := (p - 1) * p ^ (n - 3)
  have hw_mul : w * p = (p - 1) * p ^ (n - 2) := by
    dsimp [w]; rw [show n - 2 = (n - 3) + 1 by omega, pow_succ]; ring
  let f : Multiplicative (ZMod p) →* (ZMod (p ^ (n - 1)))ˣ :=
    { toFun := fun x ↦ unitShift p n hn (Multiplicative.toAdd x)
      map_one' := unitShift_zero p n hn, map_mul' := fun _ _ ↦ unitShift_add p n hp hn _ _ }
  have hf_inj : Function.Injective f := fun x y hxy ↦ Multiplicative.toAdd.injective
    (zmodShift_injective p n hp hn (add_left_cancel (congrArg Units.val hxy)))
  have hle : f.range ≤ Subgroup.zpowers (u₃ ^ w) := by
    rintro _ ⟨x, rfl⟩; rcases hsurj (f x) with ⟨t, ht⟩; dsimp only at ht
    have hfp : (f x) ^ p = 1 := by
      rw [← map_pow, show x ^ p = 1 from Multiplicative.toAdd.injective (by simp [toAdd_pow]),
        map_one]
    have hdvd : w * p ∣ t * p := by
      rw [hw_mul, ← hord]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, ht, hfp])
    rcases Nat.dvd_of_mul_dvd_mul_right hp.pos hdvd with ⟨q, hq⟩
    rw [← ht, hq, pow_mul u₃ w q]; exact Subgroup.npow_mem_zpowers (u₃ ^ w) q
  have hcard_range : Nat.card f.range = p := by
    change Nat.card (Set.range f) = p
    rw [Nat.card_congr (Equiv.ofInjective f hf_inj).symm, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
  have hcard_zpow_le : Nat.card (Subgroup.zpowers (u₃ ^ w)) ≤ p := by
    rw [Nat.card_zpowers]; exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (by
      rw [← pow_mul, hw_mul, ← hord, pow_orderOf_eq_one]))
  have heq_sub : f.range = Subgroup.zpowers (u₃ ^ w) :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hcard_range]; exact hcard_zpow_le)
  rcases (heq_sub ▸ Subgroup.mem_zpowers (u₃ ^ w) : u₃ ^ w ∈ f.range) with ⟨x, hx⟩
  refine ⟨hu3_inv, hord, hsurj, Multiplicative.toAdd x, fun hr0 ↦ ?_, hx⟩
  rw [toAdd_eq_zero.mp hr0, map_one] at hx
  have hdvd_w : (p - 1) * p ^ (n - 2) ∣ w := hord ▸ orderOf_dvd_of_pow_eq_one hx.symm
  have hw_pos : 0 < w := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le
    (hw_mul ▸ lt_mul_of_one_lt_right hw_pos hp.one_lt) (Nat.le_of_dvd hw_pos hdvd_w))
private noncomputable def schulteShiftR (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) (a : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1))) : ZMod p :=
  Classical.choose (schulteUnitU3_spec p n hp hn a ha).2.2.2
private lemma schulteShiftR_spec (p n : ℕ) (hp : Nat.Prime p) (hn : 3 ≤ n) (a : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1))) :
    schulteShiftR p n hp hn a ha ≠ 0 ∧ unitShift p n hn (schulteShiftR p n hp hn a ha) =
      schulteUnitU3 p n hp a ha ^ ((p - 1) * p ^ (n - 3)) :=
  Classical.choose_spec (schulteUnitU3_spec p n hp hn a ha).2.2.2
private noncomputable def schulteModelG1 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1))) :
    MulAut (ModularMaximalCyclicGroup p (n - 3)) :=
  modularAutOfParams p n hp hp_odd hn 1 0 (schulteShiftR p n hp hn a ha)
private noncomputable def schulteModelG2 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : MulAut (ModularMaximalCyclicGroup p (n - 3)) :=
  modularAutOfParams p n hp hp_odd hn 1 1 0
private noncomputable def schulteModelG3 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1))) :
    MulAut (ModularMaximalCyclicGroup p (n - 3)) :=
  modularAutOfParams p n hp hp_odd hn (schulteUnitU3 p n hp a ha) 0
    ((k : ZMod p) * schulteShiftR p n hp hn a ha - (2 : ZMod p)⁻¹ * ((aInv : ZMod p) - 1))
private lemma schulteModelGen_raw (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) :
    let g₁ := schulteModelG1 p n hp hp_odd hn a ha
    let g₂ := schulteModelG2 p n hp hp_odd hn
    let g₃ := schulteModelG3 p n hp hp_odd hn a aInv k ha
    let w : ℤ := ((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)
    g₁ ^ p = 1 ∧ g₂ ^ p = 1 ∧ g₃ ^ ((p - 1) * p ^ (n - 2)) = 1 ∧ g₃⁻¹ * g₁ * g₃ = g₁ ^ a ∧
    g₃⁻¹ * g₂ * g₃ = g₂ ^ aInv * g₃ ^ (-(k * w)) ∧ g₁⁻¹ * g₂⁻¹ * g₁ * g₂ = g₃ ^ w ∧
    Subgroup.closure ({g₁, g₂, g₃} : Set (MulAut (ModularMaximalCyclicGroup p (n - 3)))) = ⊤ ∧
    g₃ ^ ((p - 1) * p ^ (n - 3)) = modularAutOfParams p n hp hp_odd hn
      (unitShift p n hn (schulteShiftR p n hp hn a ha)) 0 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p)
  let P := modularAutOfParams p n hp hp_odd hn
  obtain ⟨hu3_inv, hord_u3, hsurj_u3, _⟩ := schulteUnitU3_spec p n hp hn a ha
  obtain ⟨hr_ne, hr_eq⟩ := schulteShiftR_spec p n hp hn a ha
  set u₃ := schulteUnitU3 p n hp a ha; set r := schulteShiftR p n hp hn a ha
  set c₃ : ZMod p := (k : ZMod p) * r - (2 : ZMod p)⁻¹ * ((aInv : ZMod p) - 1)
  let g₁ := schulteModelG1 p n hp hp_odd hn a ha; let g₂ := schulteModelG2 p n hp hp_odd hn
  let g₃ := schulteModelG3 p n hp hp_odd hn a aInv k ha
  have hπ_u3_inv : ((u₃⁻¹).1.cast : ZMod p) = (a : ZMod p) := by
    rw [← ZMod.castHom_apply (h := dvd_pow_self p (by omega : n - 1 ≠ 0)), hu3_inv, map_intCast]
  have hπ_u3 : (u₃.1.cast : ZMod p) = (aInv : ZMod p) := by
    have hmul : π (u₃⁻¹).1 * π u₃.1 = 1 := by rw [← map_mul, u₃.inv_mul, map_one]
    rw [ZMod.castHom_apply, ZMod.castHom_apply, hπ_u3_inv] at hmul
    exact mul_left_cancel₀ (fun h0 ↦ one_ne_zero (α := ZMod p) (by simpa [h0] using haInv.symm))
      (hmul.trans haInv.symm)
  obtain ⟨_, ha_ne1⟩ := orderOf_zmod_prime_of_primitiveRoot p n hp hp_odd hn a ha
  have haInv_ne1 : (aInv : ZMod p) ≠ 1 := fun h1 ↦ ha_ne1 (by simpa [h1] using haInv)
  have haInv_ne0 : (aInv : ZMod p) ≠ 0 :=
    fun h0 ↦ one_ne_zero (α := ZMod p) (by simpa [h0] using haInv.symm)
  have hg3_p1 : g₃ ^ (p - 1) = P (u₃ ^ (p - 1)) 0 0 := by
    change P u₃ 0 c₃ ^ (p - 1) = _; rw [modularAut_u0_pow]; simp only [ZMod.castHom_apply, hπ_u3]
    have hgeom : (∑ i ∈ Finset.range (p - 1), (aInv : ZMod p) ^ i) * ((aInv : ZMod p) - 1) = 0 := by
      rw [geom_sum_mul, ZMod.pow_card_sub_one_eq_one haInv_ne0, sub_self]
    rw [(mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr haInv_ne1), mul_zero]
  have hg3_w : g₃ ^ ((p - 1) * p ^ (n - 3)) = P (unitShift p n hn r) 0 0 := by
    rw [pow_mul, hg3_p1, modularAut_u0_pow]; simp [← pow_mul, hr_eq]; rfl
  have hg3_M : g₃ ^ ((p - 1) * p ^ (n - 2)) = 1 := by
    rw [pow_mul, hg3_p1, modularAut_u0_pow]
    simp [← pow_mul, hord_u3 ▸ pow_orderOf_eq_one u₃, modularAutOfParams_one]
  have hg1_p : g₁ ^ p = 1 := by
    simpa [g₁, schulteModelG1, modularAutOfParams_one] using modularAut_c_zpow p n hp hp_odd hn r p
  have hg2_p : g₂ ^ p = 1 := by
    simpa [g₂, schulteModelG2, modularAutOfParams_one] using modularAut_w_zpow p n hp hp_odd hn 1 p
  have hw_int : (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) = (((p - 1) * p ^ (n - 3) : ℕ) : ℤ) := by
    push_cast [hp.one_le]; rfl
  have hcast_shift : ∀ s : ZMod p, ((unitShift p n hn s).1.cast : ZMod p) = 1 := fun s ↦ by
    rw [← ZMod.castHom_apply (h := dvd_pow_self p (by omega : n - 1 ≠ 0))]
    change π (1 + zmodShift p n s) = 1; rw [map_add, map_one, castHom_zmodShift p n hn, add_zero]
  have hcast_add : ∀ (u : (ZMod (p ^ (n - 1)))ˣ) (s : ZMod p),
      ((unitAddShift p n hn u s).1.cast : ZMod p) = (u.1.cast : ZMod p) := fun u s ↦ by
    rw [← ZMod.castHom_apply (h := dvd_pow_self p (by omega : n - 1 ≠ 0)),
      ← ZMod.castHom_apply (h := dvd_pow_self p (by omega : n - 1 ≠ 0)),
      unitAddShift_val p n hp hn, map_add, castHom_zmodShift p n hn, add_zero]
  have hrel4 : g₃⁻¹ * g₁ * g₃ = g₁ ^ a := by
    change (P u₃ 0 c₃)⁻¹ * P 1 0 r * P u₃ 0 c₃ = P 1 0 r ^ a
    rw [modularAut_u0_inv, modularAutOfParams_mul, modularAutOfParams_mul,
      modularAut_c_zpow]; dsimp only
    simp only [ZMod.castHom_apply, mul_zero, zero_mul, sub_zero, unitAddShift_zero p n hp hn,
      mul_one, inv_mul_cancel, Units.val_one, zmod_cast_one p n hn, add_zero, hπ_u3_inv]
    congr 1; ring
  have hrel5 : g₃⁻¹ * g₂ * g₃ =
      g₂ ^ aInv * g₃ ^ (- (k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) := by
    rw [hw_int, ← neg_mul, zpow_mul', zpow_natCast, hg3_w, modularAut_unitShift_zpow]
    change (P u₃ 0 c₃)⁻¹ * P 1 1 0 * P u₃ 0 c₃ =
      P 1 1 0 ^ aInv * P (unitShift p n hn (((-k : ℤ) : ZMod p) * r)) 0 0
    rw [modularAut_w_zpow, modularAut_u0_inv, modularAutOfParams_mul,
      modularAutOfParams_mul, modularAutOfParams_mul]; dsimp only
    simp only [ZMod.castHom_apply, one_mul, mul_one, mul_zero, zero_mul, add_zero, zero_add,
      sub_self, hcast_shift, hcast_add, unitAddShift_zero p n hp hn, Units.val_one,
      zmod_cast_one p n hn, hπ_u3, hπ_u3_inv]
    congr 1
    · ext; rw [unitAddShift_val p n hp hn, Units.val_mul, unitAddShift_val p n hp hn, add_mul,
        u₃.inv_mul, mul_comm (zmodShift p n _) u₃.1, mul_zmodShift p n hp hn, ZMod.castHom_apply,
        hπ_u3]
      change 1 + zmodShift p n ((aInv : ZMod p) * (-((a : ZMod p) * c₃) - 0)) +
          zmodShift p n (0 - (2 : ZMod p)⁻¹ * (a : ZMod p) * (aInv : ZMod p) *
            ((aInv : ZMod p) - 1)) = 1 + zmodShift p n (((-k : ℤ) : ZMod p) * r)
      rw [add_assoc, ← zmodShift_add p n hp hn]; congr 2; dsimp [c₃]; push_cast
      linear_combination (-(2 : ZMod p)⁻¹ * ((aInv : ZMod p) - 1) - c₃) * haInv
    · ring
  have hrel6 : g₁⁻¹ * g₂⁻¹ * g₁ * g₂ = g₃ ^ (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) := by
    rw [hw_int, zpow_natCast, hg3_w]
    have hg1_inv : g₁⁻¹ = P 1 0 (-r) := by
      simpa [g₁, schulteModelG1] using modularAut_c_zpow p n hp hp_odd hn r (-1)
    have hg2_inv : g₂⁻¹ = P 1 (-1) 0 := by
      simpa [g₂, schulteModelG2] using modularAut_w_zpow p n hp hp_odd hn 1 (-1)
    rw [hg1_inv, hg2_inv]; change P 1 0 (-r) * P 1 (-1) 0 * P 1 0 r * P 1 1 0 = _
    rw [modularAutOfParams_mul, modularAutOfParams_mul,
      modularAutOfParams_mul]; dsimp only
    simp only [ZMod.castHom_apply, Units.val_one, zmod_cast_one p n hn, one_mul, mul_one, sub_self,
      mul_zero, zero_mul, sub_zero, add_zero, zero_add, hcast_add, unitAddShift_zero p n hp hn]
    congr 1
    · ext; rw [unitAddShift_val p n hp hn, unitAddShift_val p n hp hn, Units.val_one]
      change 1 + zmodShift p n (-1 * -r) + zmodShift p n (-r + r) = 1 + zmodShift p n r
      simp [zmodShift_zero]
    · ring
    · ring
  refine ⟨hg1_p, hg2_p, hg3_M, hrel4, hrel5, hrel6, ?_, hg3_w⟩
  rw [eq_top_iff]; intro Φ _
  set t := mulAutModularEquiv p n hp hp_odd hn Φ
  have hΦ := (mulAutModularEquiv p n hp hp_odd hn).symm_apply_apply Φ
  rw [mulAutModularEquiv_symm_apply] at hΦ; rw [← hΦ]
  let H := Subgroup.closure ({g₁, g₂, g₃} : Set (MulAut (ModularMaximalCyclicGroup p (n - 3))))
  have hc_mem : ∀ d : ZMod p, P 1 0 d ∈ H := fun d ↦ by
    have hz : g₁ ^ (((d * r⁻¹).val : ℕ) : ℤ) ∈ H :=
      H.zpow_mem (Subgroup.subset_closure (by simp [g₁])) _
    dsimp only [g₁, schulteModelG1] at hz
    rwa [modularAut_c_zpow, Int.cast_natCast, ZMod.natCast_zmod_val,
      mul_assoc, inv_mul_cancel₀ hr_ne, mul_one] at hz
  have hw_mem : ∀ w : ZMod p, P 1 w 0 ∈ H := fun w ↦ by
    have hz : g₂ ^ ((w.val : ℕ) : ℤ) ∈ H := H.zpow_mem (Subgroup.subset_closure (by simp [g₂])) _
    dsimp only [g₂, schulteModelG2] at hz
    rwa [modularAut_w_zpow, Int.cast_natCast, ZMod.natCast_zmod_val, mul_one] at hz
  have hu_mem : ∀ u : (ZMod (p ^ (n - 1)))ˣ, P u 0 0 ∈ H := fun u ↦ by
    rcases hsurj_u3 u with ⟨m, rfl⟩
    have hm_H : g₃ ^ m ∈ H := H.pow_mem (Subgroup.subset_closure (by simp [g₃])) m
    change P u₃ 0 c₃ ^ m ∈ H at hm_H; rw [modularAut_u0_pow] at hm_H
    set cm := c₃ * ∑ i ∈ Finset.range m, (π u₃.1) ^ i
    have hprod := H.mul_mem (hc_mem (-cm)) hm_H; rw [modularAutOfParams_mul] at hprod
    simpa [unitAddShift_zero p n hp hn, zmod_cast_one p n hn, ZMod.castHom_apply, π, cm] using hprod
  have hu_ne : (t.1.1.cast : ZMod p) ≠ 0 := fun h0 ↦ by
    have h1 : π (t.1.1 * (↑t.1⁻¹ : ZMod (p ^ (n - 1)))) = 0 := by
      rw [map_mul, ZMod.castHom_apply, h0, zero_mul]
    rw [t.1.mul_inv, map_one] at h1; exact one_ne_zero h1
  have hprod := H.mul_mem (H.mul_mem (hu_mem t.1) (hw_mem t.2.1))
    (hc_mem ((t.1.1.cast : ZMod p)⁻¹ * t.2.2))
  rw [modularAutOfParams_mul, modularAutOfParams_mul] at hprod
  simpa [unitAddShift_zero p n hp hn, zmod_cast_one p n hn, mul_inv_cancel_left₀ hu_ne] using hprod
private lemma zpow_mul_w_eq_one_of_zmod_zero {G : Type*} [Group G] {p n : ℕ}
    (hp : Nat.Prime p) (hn : 3 ≤ n) {g : G} (hg : g ^ ((p - 1) * p ^ (n - 2)) = 1)
    {m : ℤ} (hm : (m : ZMod p) = 0) :
    g ^ (-(m * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) = 1 := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
  have hexp : -(m * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) =
      (((p - 1) * p ^ (n - 2) : ℕ) : ℤ) * (-q) := by
    have hn2 : (p : ℤ) * (p : ℤ) ^ (n - 3) = (p : ℤ) ^ (n - 2) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
    push_cast [hp.one_le]; rw [hq]; linear_combination -(q * ((p : ℤ) - 1) * hn2)
  rw [hexp, zpow_mul, zpow_natCast, hg, one_zpow]
private lemma schulteModelGen_spec_j (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hj : (j : ZMod p) = 0) :
    let g₁ := schulteModelG1 p n hp hp_odd hn a ha
    let g₂ := schulteModelG2 p n hp hp_odd hn
    let g₃ := schulteModelG3 p n hp hp_odd hn a aInv k ha
    (∀ r ∈ Set.range (schulteRels p n a aInv j k),
      FreeGroup.lift (fun i : Fin 3 ↦ if i = 0 then g₁ else if i = 1 then g₂ else g₃) r = 1) ∧
    Subgroup.closure ({g₁, g₂, g₃} : Set (MulAut (ModularMaximalCyclicGroup p (n - 3)))) = ⊤ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hcl, _⟩ := schulteModelGen_raw p n hp hp_odd hn a aInv k ha haInv
  have h4' : (schulteModelG3 p n hp hp_odd hn a aInv k ha)⁻¹ *
      schulteModelG1 p n hp hp_odd hn a ha * schulteModelG3 p n hp hp_odd hn a aInv k ha =
      schulteModelG1 p n hp hp_odd hn a ha ^ a * schulteModelG3 p n hp hp_odd hn a aInv k ha ^
        (-(j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) := by
    rw [zpow_mul_w_eq_one_of_zmod_zero hp hn h3 hj, mul_one, h4]
  exact ⟨schulte_lift_eq_one p n a aInv j k _ _ _ h1 h2 h3 h4' h5 h6, hcl⟩
private lemma schulteModelGen_spec_k (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hk : (k : ZMod p) = 0) :
    ∃ g₁ g₂ g₃ : MulAut (ModularMaximalCyclicGroup p (n - 3)),
      (∀ r ∈ Set.range (schulteRels p n a aInv j k),
        FreeGroup.lift (fun i : Fin 3 ↦ if i = 0 then g₁ else if i = 1 then g₂ else g₃) r = 1) ∧
      Subgroup.closure
        ({g₁, g₂, g₃} : Set (MulAut (ModularMaximalCyclicGroup p (n - 3)))) = ⊤ := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩; have : NeZero p := ⟨hp.ne_zero⟩
  let u₃ := schulteUnitU3 p n hp a ha; let a' : ℤ := (u₃.1.val : ℤ)
  have ha'_cast : (a' : ZMod (p ^ (n - 1))) = u₃.1 := by
    dsimp [a']; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have ha' : IsPrimitiveRoot (a' : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)) := by
    set u_a := (ha.isUnit
      (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt))).unit
    rw [ha'_cast, IsPrimitiveRoot.coe_units_iff]
    exact (IsPrimitiveRoot.coe_units_iff.mp (by rw [IsUnit.unit_spec]; exact ha)).inv
  let π := ZMod.castHom (dvd_pow_self p (by omega : n - 1 ≠ 0)) (ZMod p)
  have ha'Inv : (a' : ZMod p) * (a : ZMod p) = 1 := by
    obtain ⟨hu3_inv, _, _, _⟩ := schulteUnitU3_spec p n hp hn a ha
    have h1 : π (a' : ZMod (p ^ (n - 1))) * π (u₃⁻¹).1 = 1 := by
      rw [ha'_cast, ← map_mul, u₃.mul_inv, map_one]
    rwa [map_intCast, hu3_inv, map_intCast] at h1
  have ha'_mod : (a' : ZMod p) = (aInv : ZMod p) := by
    have ha0 : (a : ZMod p) ≠ 0 :=
      fun h0 ↦ one_ne_zero (α := ZMod p) (by simpa [h0] using haInv.symm)
    exact mul_right_cancel₀ ha0 (ha'Inv.trans (mul_comm (a : ZMod p) _ ▸ haInv).symm)
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hcl, hh3_w⟩ :=
    schulteModelGen_raw p n hp hp_odd hn a' a (-j) ha' ha'Inv
  set h₁ := schulteModelG1 p n hp hp_odd hn a' ha'; set h₂ := schulteModelG2 p n hp hp_odd hn
  set h₃ := schulteModelG3 p n hp hp_odd hn a' a (-j) ha'
  have hcm_h2_w : Commute h₂ (h₃ ^ (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) := by
    rw [show (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) = (((p - 1) * p ^ (n - 3) : ℕ) : ℤ) by
      push_cast [hp.one_le]; rfl, zpow_natCast, hh3_w]
    change Commute (modularAutOfParams p n hp hp_odd hn 1 1 0)
      (modularAutOfParams p n hp hp_odd hn (unitShift p n hn _) 0 0)
    rw [Commute, SemiconjBy, modularAutOfParams_mul, modularAutOfParams_mul]
    have hcast_s : ((unitShift p n hn (schulteShiftR p n hp hn a' ha')).1.cast : ZMod p) = 1 := by
      rw [← ZMod.castHom_apply (h := dvd_pow_self p (by omega : n - 1 ≠ 0))]
      change π (1 + zmodShift p n _) = 1; rw [map_add, map_one, castHom_zmodShift p n hn, add_zero]
    simp [hcast_s, zmod_cast_one p n hn, unitAddShift_zero p n hp hn]
  refine ⟨h₂⁻¹, h₁, h₃, schulte_lift_eq_one p n a aInv j k h₂⁻¹ h₁ h₃
    (by rw [inv_pow, hr2, inv_one]) hr1 hr3 ?_ ?_ ?_, ?_⟩
  · have hinv_conj : h₃⁻¹ * h₂⁻¹ * h₃ = (h₃⁻¹ * h₂ * h₃)⁻¹ := by group
    have hr5' : h₃⁻¹ * h₂ * h₃ = h₂ ^ a * h₃ ^ (j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) := by
      simpa [neg_mul] using hr5
    rw [hinv_conj, hr5', mul_comm j, zpow_mul, ((hcm_h2_w.zpow_right j).zpow_left a).mul_inv,
      inv_zpow, ← zpow_mul, ← zpow_neg, ← zpow_neg]
  · rw [zpow_mul_w_eq_one_of_zmod_zero hp hn hr3 hk, mul_one, hr4,
      ← pow_zmod_val_eq_zpow hr1 a', ← pow_zmod_val_eq_zpow hr1 aInv, ha'_mod]
  · have h1 : h₁⁻¹ * h₂⁻¹ * h₁ = h₃ ^ (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) * h₂⁻¹ := by
      rw [← hr6]; group
    rw [show (h₂⁻¹)⁻¹ * h₁⁻¹ * h₂⁻¹ * h₁ = h₂ * (h₁⁻¹ * h₂⁻¹ * h₁) by group, h1, ← mul_assoc,
      hcm_h2_w.eq, mul_inv_cancel_right]
  · rw [eq_top_iff, ← hcl, Subgroup.closure_le]; rintro g (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
    · rw [← inv_inv h₂]; exact Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl rfl))
    · exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
private noncomputable def schulteToModelHom (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    SchulteAutGroup p n a aInv j k →* MulAut (ModularMaximalCyclicGroup p (n - 3)) :=
  if hj : (j : ZMod p) = 0 then
    PresentedGroup.toGroup (schulteModelGen_spec_j p n hp hp_odd hn a aInv j k ha haInv hj).1
  else PresentedGroup.toGroup (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (schulteModelGen_spec_k p n hp hp_odd hn a aInv j k ha haInv (hjk.resolve_left hj))))).1
private lemma schulteToModelHom_surjective (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Function.Surjective (schulteToModelHom p n hp hp_odd hn a aInv j k ha haInv hjk) := by
  have hgen : ∀ (g₁ g₂ g₃ : MulAut (ModularMaximalCyclicGroup p (n - 3)))
      (hr : ∀ r ∈ Set.range (schulteRels p n a aInv j k),
        FreeGroup.lift (fun i : Fin 3 ↦ if i = 0 then g₁ else if i = 1 then g₂ else g₃) r = 1),
      Subgroup.closure ({g₁, g₂, g₃} : Set (MulAut (ModularMaximalCyclicGroup p (n - 3)))) = ⊤ →
      (PresentedGroup.toGroup hr :
        SchulteAutGroup p n a aInv j k →* MulAut (ModularMaximalCyclicGroup p (n - 3))).range =
          ⊤ := fun g₁ g₂ g₃ hr hcl ↦ by
    rw [eq_top_iff, ← hcl, Subgroup.closure_le]; rintro g (rfl | rfl | rfl)
    · exact ⟨schulteX1 p n a aInv j k, PresentedGroup.toGroup.of _ (x := 0)⟩
    · exact ⟨schulteX2 p n a aInv j k, PresentedGroup.toGroup.of _ (x := 1)⟩
    · exact ⟨schulteX3 p n a aInv j k, PresentedGroup.toGroup.of _ (x := 2)⟩
  rw [← MonoidHom.range_eq_top]
  by_cases hj : (j : ZMod p) = 0 <;> simp only [schulteToModelHom, hj, ↓reduceDIte]
  · exact hgen _ _ _ _ (schulteModelGen_spec_j p n hp hp_odd hn a aInv j k ha haInv hj).2
  · set hspec := schulteModelGen_spec_k p n hp hp_odd hn a aInv j k ha haInv (hjk.resolve_left hj)
    exact hgen _ _ _ _
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec))).2

/-- The cardinality of `SchulteAutGroup p n a aInv j k` is $(p - 1) p^n$. -/
theorem card_schulteAutGroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Nat.card (SchulteAutGroup p n a aInv j k) = (p - 1) * p ^ n := by
  have : Finite _ := finite_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk
  have : Finite (MulAut (MetacyclicGroup p n)) := finite_mulAut_metacyclicGroup p n hp hp_odd hn
  have hge := Nat.card_le_card_of_surjective
    ((MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm).toMonoidHom.comp
      (schulteToModelHom p n hp hp_odd hn a aInv j k ha haInv hjk))
    ((MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm).surjective.comp
      (schulteToModelHom_surjective p n hp hp_odd hn a aInv j k ha haInv hjk))
  rw [card_mulAut_metacyclicGroup p n hp hp_odd hn] at hge
  exact le_antisymm (card_schulteAutGroup_le p n hp hp_odd hn a aInv j k ha haInv hjk) hge

/-- Explicit group isomorphism `SchulteAutGroup p n a aInv j k ≃* MulAut (MetacyclicGroup p n)`. -/
noncomputable def schulteAutEquivMulAut (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    SchulteAutGroup p n a aInv j k ≃* MulAut (MetacyclicGroup p n) :=
  MulEquiv.ofBijective
    ((MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm).toMonoidHom.comp
      (schulteToModelHom p n hp hp_odd hn a aInv j k ha haInv hjk))
    (by
      have : Finite _ := finite_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk
      have : Finite (MulAut (MetacyclicGroup p n)) := finite_mulAut_metacyclicGroup p n hp hp_odd hn
      refine bijective_of_surjective_of_natCard_eq
        ((MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm).surjective.comp
          (schulteToModelHom_surjective p n hp hp_odd hn a aInv j k ha haInv hjk)) ?_
      rw [card_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk,
        card_mulAut_metacyclicGroup p n hp hp_odd hn])

/-- Uniqueness of the normal-form exponents in `SchulteAutGroup p n a aInv j k`. -/
theorem schulte_normal_form_unique (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    {c₁ c₂ d₁ d₂ : Fin p} {t₁ t₂ : Fin ((p - 1) * p ^ (n - 2))}
    (h : schulteX1 p n a aInv j k ^ c₁.1 * schulteX2 p n a aInv j k ^ d₁.1 *
        schulteX3 p n a aInv j k ^ t₁.1 =
      schulteX1 p n a aInv j k ^ c₂.1 * schulteX2 p n a aInv j k ^ d₂.1 *
        schulteX3 p n a aInv j k ^ t₂.1) :
    c₁ = c₂ ∧ d₁ = d₂ ∧ t₁ = t₂ := by
  have : Finite _ := finite_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk
  have heq : (c₁, d₁, t₁) = (c₂, d₂, t₂) := (bijective_of_surjective_of_natCard_eq
    (schulteNormalTuple_surjective p n hp hp_odd hn a aInv j k ha haInv hjk) (by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin,
        card_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk]
      (conv_rhs => rw [show n = (n - 2) + 2 by omega, pow_add]); ring)).1 h
  exact ⟨(Prod.ext_iff.mp heq).1, (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1,
    (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2⟩

end AutomorphismGroupIso

section InnerAutomorphisms

/-- The subgroup $I = \langle x_1, x_3^{(p-1)p^{n-3}} \rangle$ of `SchulteAutGroup`,
corresponding to $\mathrm{Inn}(G)$ when $j \equiv 0 \pmod{p}$. -/
def schulteInnSubgroup (p n : ℕ) (a aInv j k : ℤ) : Subgroup (SchulteAutGroup p n a aInv j k) :=
  Subgroup.closure {schulteX1 p n a aInv j k, schulteX3 p n a aInv j k ^ ((p - 1) * p ^ (n - 3))}

/-- Unfolded definition of `schulteInnSubgroup`. -/
theorem schulteInnSubgroup_def (p n : ℕ) (a aInv j k : ℤ) :
    schulteInnSubgroup p n a aInv j k = Subgroup.closure
      {schulteX1 p n a aInv j k, schulteX3 p n a aInv j k ^ ((p - 1) * p ^ (n - 3))} := by rfl

private lemma closure_metacyclicX_Y_eq_top (p n : ℕ) :
    Subgroup.closure ({metacyclicX p n, metacyclicY p n} : Set (MetacyclicGroup p n)) = ⊤ := by
  let π : FreeGroup (Fin 2) →* MetacyclicGroup p n :=
    PresentedGroup.mk (Set.range (metacyclicRels p n))
  let H := Subgroup.closure ({metacyclicX p n, metacyclicY p n} : Set (MetacyclicGroup p n))
  have hw : ∀ w : FreeGroup (Fin 2), π w ∈ H := fun w ↦ by
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact H.one_mem
    | of i => fin_cases i <;> [exact Subgroup.subset_closure (Or.inl rfl);
        exact Subgroup.subset_closure (Or.inr rfl)]
    | inv_of i => rw [map_inv]; refine H.inv_mem ?_; fin_cases i <;>
        [exact Subgroup.subset_closure (Or.inl rfl); exact Subgroup.subset_closure (Or.inr rfl)]
    | mul _ _ ih₁ ih₂ => rw [map_mul]; exact H.mul_mem ih₁ ih₂
  rw [eq_top_iff]; rintro g _; rcases QuotientGroup.mk_surjective g with ⟨w, rfl⟩; exact hw w
private lemma conj_modular_X (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n) :
    MulAut.conj (SemidirectProduct.inl (Multiplicative.ofAdd 1) :
        ModularMaximalCyclicGroup p (n - 3)) =
      modularAutOfParams p n hp hp_odd hn 1 0 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : Fact (1 < p) := ⟨hp.one_lt⟩
  have h1 : (1 : ZMod (p ^ (n - 3 + 2))) = (zmodModToSub hn).symm 1 := (map_one _).symm
  have hinv : (SemidirectProduct.inl (Multiplicative.ofAdd 1) :
      ModularMaximalCyclicGroup p (n - 3))⁻¹ =
      ⟨Multiplicative.ofAdd ((zmodModToSub hn).symm (-1)), Multiplicative.ofAdd 0⟩ := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [h1, modular_inl_eq p n hn, modular_mul_mk_mod p n hp hn]
    exact SemidirectProduct.ext (by simp) (by simp)
  apply modularAut_ext hp
  · rw [MulAut.conj_apply, mul_inv_cancel_right, modularAutOfParams_apply_X,
      zmodCast_eq_symm_zmodModToSub hp hn, h1, modular_inl_eq p n hn]; simp
  · rw [MulAut.conj_apply, hinv, modularAutOfParams_apply_Y, h1, modular_inl_eq p n hn,
      modular_inr_eq p n hn, modular_mul_mk_mod p n hp hn, modular_mul_mk_mod p n hp hn,
      ← zmodModToSub_symm_zmodShift p n hn]
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd (congrArg (zmodModToSub hn).symm
      ?_)) (congrArg Multiplicative.ofAdd (by simp))
    rw [ZMod.val_zero, pow_zero, mul_zero, add_zero, zero_add,
      one_add_pow_sub_two_pow' p n hn, natCast_mul_pow_sub_two_eq_zmodShift p n hp hn,
      ZMod.natCast_zmod_val, zmodShift_neg p n hp hn]; ring
private lemma conj_modular_Y (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n) :
    MulAut.conj (SemidirectProduct.inr (Multiplicative.ofAdd (-1)) :
        ModularMaximalCyclicGroup p (n - 3)) =
      modularAutOfParams p n hp hp_odd hn (unitShift p n hn (-1)) 0 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 : (1 : ZMod (p ^ (n - 3 + 2))) = (zmodModToSub hn).symm 1 := (map_one _).symm
  have hinv : (SemidirectProduct.inr (Multiplicative.ofAdd (-1)) :
      ModularMaximalCyclicGroup p (n - 3))⁻¹ =
      ⟨Multiplicative.ofAdd ((zmodModToSub hn).symm 0), Multiplicative.ofAdd 1⟩ := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [modular_inr_eq p n hn, modular_mul_mk_mod p n hp hn]
    exact SemidirectProduct.ext (by simp) (congrArg Multiplicative.ofAdd (add_neg_cancel 1))
  apply modularAut_ext hp
  · rw [MulAut.conj_apply, hinv, modularAutOfParams_apply_X, h1, modular_inl_eq p n hn,
      modular_inr_eq p n hn, modular_mul_mk_mod p n hp hn, modular_mul_mk_mod p n hp hn,
      zmodCast_eq_symm_zmodModToSub hp hn, unitShift]
    refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd (congrArg (zmodModToSub hn).symm
      ?_)) (congrArg Multiplicative.ofAdd (by simp))
    rw [mul_one, zero_add, mul_zero, add_zero, one_add_pow_sub_two_pow' p n hn,
      natCast_mul_pow_sub_two_eq_zmodShift p n hp hn, ZMod.natCast_zmod_val]
  · rw [MulAut.conj_apply, mul_inv_cancel_right, modularAutOfParams_apply_Y,
      modular_inr_eq p n hn]; simp
private lemma mulAut_congr_symm_conj {G M : Type*} [Group G] [Group M] (e : G ≃* M) (g : G) :
    MulAut.congr e.symm (MulAut.conj (e g)) = MulAut.conj g := by
  ext h; simp [MulAut.congr_apply, MulAut.conj_apply]
private noncomputable def metacyclicAutCHom (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : Multiplicative (ZMod p) →* MulAut (MetacyclicGroup p n) :=
  (MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm).toMonoidHom.comp
    (modelAutCHom p n hp hp_odd hn)
private lemma metacyclicAutCHom_injective (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : Function.Injective (metacyclicAutCHom p n hp hp_odd hn) := fun x y hxy ↦ by
  have hm : modularAutOfParams p n hp hp_odd hn 1 0 (Multiplicative.toAdd x) =
      modularAutOfParams p n hp hp_odd hn 1 0 (Multiplicative.toAdd y) :=
    (MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm).injective hxy
  rw [← mulAutModularEquiv_symm_apply p n hp hp_odd hn (1, 0, Multiplicative.toAdd x),
    ← mulAutModularEquiv_symm_apply p n hp hp_odd hn (1, 0, Multiplicative.toAdd y)] at hm
  have ht := (mulAutModularEquiv p n hp hp_odd hn).symm.injective hm
  exact Multiplicative.toAdd.injective (Prod.ext_iff.mp (Prod.ext_iff.mp ht).2).2
private noncomputable def metacyclicAutUHom (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : Multiplicative (ZMod p) →* MulAut (MetacyclicGroup p n) :=
  (MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm).toMonoidHom.comp
    (modelAutUHom p n hp hp_odd hn)
private lemma metacyclicAutUHom_injective (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : Function.Injective (metacyclicAutUHom p n hp hp_odd hn) := fun x y hxy ↦ by
  set sx := unitShift p n hn (Multiplicative.toAdd x)
  set sy := unitShift p n hn (Multiplicative.toAdd y)
  have hm : modularAutOfParams p n hp hp_odd hn sx 0 0 =
      modularAutOfParams p n hp hp_odd hn sy 0 0 :=
    (MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm).injective hxy
  rw [← mulAutModularEquiv_symm_apply p n hp hp_odd hn (sx, 0, 0),
    ← mulAutModularEquiv_symm_apply p n hp hp_odd hn (sy, 0, 0)] at hm
  have hu := congrArg Units.val
    (Prod.ext_iff.mp ((mulAutModularEquiv p n hp hp_odd hn).symm.injective hm)).1
  exact Multiplicative.toAdd.injective (zmodShift_injective p n hp hn (add_left_cancel hu))
private lemma orderOf_and_zpowers_of_zmod_hom {H : Type*} [Group H] {p : ℕ} (hp : Nat.Prime p)
    (ψ : Multiplicative (ZMod p) →* H) (hψ : Function.Injective ψ) {s₁ s₂ : ZMod p}
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) : orderOf (ψ (Multiplicative.ofAdd s₁)) = p ∧
      Subgroup.zpowers (ψ (Multiplicative.ofAdd s₁)) =
        Subgroup.zpowers (ψ (Multiplicative.ofAdd s₂)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  have hord := (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one (by
    rw [← map_pow, show Multiplicative.ofAdd s₁ ^ p = 1 from
      Multiplicative.toAdd.injective (by simp [toAdd_pow]), map_one]))).resolve_left
    (orderOf_eq_one_iff.not.mpr fun h1 ↦
      hs₁ (Multiplicative.ofAdd.injective (hψ (h1.trans ψ.map_one.symm))))
  have hmem : ∀ {a b : ZMod p}, a ≠ 0 →
      ψ (Multiplicative.ofAdd b) ∈ Subgroup.zpowers (ψ (Multiplicative.ofAdd a)) := by
    intro a b ha; refine ⟨((b * a⁻¹).val : ℤ), ?_⟩; dsimp only; rw [zpow_natCast, ← map_pow]
    congr 1; apply Multiplicative.toAdd.injective; simp [toAdd_pow, mul_assoc, inv_mul_cancel₀ ha]
  exact ⟨hord, le_antisymm (Subgroup.zpowers_le.mpr (hmem hs₂))
    (Subgroup.zpowers_le.mpr (hmem hs₁))⟩
private lemma metacyclicAutCHom_one (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n) :
    metacyclicAutCHom p n hp hp_odd hn (Multiplicative.ofAdd 1) =
      MulAut.conj (metacyclicX p n) := by
  change MulAut.congr _ (modularAutOfParams p n hp hp_odd hn 1 0 1) = _
  rw [← conj_modular_X p n hp hp_odd hn, ← metacyclicGroupEquivModular_X p n hp hn,
    mulAut_congr_symm_conj]
private lemma metacyclicAutUHom_neg_one (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) : metacyclicAutUHom p n hp hp_odd hn (Multiplicative.ofAdd (-1)) =
      MulAut.conj (metacyclicY p n) := by
  change MulAut.congr _ (modularAutOfParams p n hp hp_odd hn (unitShift p n hn (-1)) 0 0) = _
  rw [← conj_modular_Y p n hp hp_odd hn, ← metacyclicGroupEquivModular_Y p n hp hn,
    mulAut_congr_symm_conj]

/-- Conjugation by generator $x$ in `MetacyclicGroup p n` has order $p$. -/
theorem orderOf_conj_metacyclicX (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n) :
    orderOf (MulAut.conj (metacyclicX p n)) = p := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  rw [← metacyclicAutCHom_one p n hp hp_odd hn]
  exact (orderOf_and_zpowers_of_zmod_hom hp _
    (metacyclicAutCHom_injective p n hp hp_odd hn) one_ne_zero one_ne_zero).1

/-- Conjugation by generator $y$ in `MetacyclicGroup p n` has order $p$. -/
theorem orderOf_conj_metacyclicY (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n) :
    orderOf (MulAut.conj (metacyclicY p n)) = p := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hneg1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [← metacyclicAutUHom_neg_one p n hp hp_odd hn]
  exact (orderOf_and_zpowers_of_zmod_hom hp _
    (metacyclicAutUHom_injective p n hp hp_odd hn) hneg1 hneg1).1

/-- When $j \equiv 0 \pmod{p}$, conjugation by $x$ generates the same cyclic subgroup of
$\mathrm{Aut}(G)$ as the image of $x_1$ under `schulteAutEquivMulAut`. -/
theorem zpowers_conj_metacyclicX_eq (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hj : (j : ZMod p) = 0) :
    Subgroup.zpowers (MulAut.conj (metacyclicX p n)) =
      Subgroup.zpowers (schulteAutEquivMulAut p n hp hp_odd hn a aInv j k ha haInv (Or.inl hj)
        (schulteX1 p n a aInv j k)) := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hfg1 : metacyclicAutCHom p n hp hp_odd hn
      (Multiplicative.ofAdd (schulteShiftR p n hp hn a ha)) =
      schulteAutEquivMulAut p n hp hp_odd hn a aInv j k ha haInv (Or.inl hj)
        (schulteX1 p n a aInv j k) := by
    rw [schulteAutEquivMulAut, MulEquiv.ofBijective_apply, MonoidHom.comp_apply]
    simp only [schulteToModelHom, hj, ↓reduceDIte]
    change _ = MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm
      (PresentedGroup.toGroup _ (PresentedGroup.of 0))
    rw [PresentedGroup.toGroup.of]; rfl
  rw [← metacyclicAutCHom_one p n hp hp_odd hn, ← hfg1]
  exact (orderOf_and_zpowers_of_zmod_hom hp _ (metacyclicAutCHom_injective p n hp hp_odd hn)
    one_ne_zero (schulteShiftR_spec p n hp hn a ha).1).2

/-- When $j \equiv 0 \pmod{p}$, conjugation by $y$ generates the same cyclic subgroup of
$\mathrm{Aut}(G)$ as the image of $x_3^{(p-1)p^{n-3}}$ under `schulteAutEquivMulAut`. -/
theorem zpowers_conj_metacyclicY_eq (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hj : (j : ZMod p) = 0) :
    Subgroup.zpowers (MulAut.conj (metacyclicY p n)) =
      Subgroup.zpowers (schulteAutEquivMulAut p n hp hp_odd hn a aInv j k ha haInv (Or.inl hj)
        (schulteX3 p n a aInv j k ^ ((p - 1) * p ^ (n - 3)))) := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hfg3 : metacyclicAutUHom p n hp hp_odd hn
      (Multiplicative.ofAdd (schulteShiftR p n hp hn a ha)) =
      schulteAutEquivMulAut p n hp hp_odd hn a aInv j k ha haInv (Or.inl hj)
        (schulteX3 p n a aInv j k ^ ((p - 1) * p ^ (n - 3))) := by
    rw [map_pow, schulteAutEquivMulAut, MulEquiv.ofBijective_apply, MonoidHom.comp_apply]
    simp only [schulteToModelHom, hj, ↓reduceDIte]
    change _ = (MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm
      (PresentedGroup.toGroup _ (PresentedGroup.of 2))) ^ ((p - 1) * p ^ (n - 3))
    rw [PresentedGroup.toGroup.of, ← map_pow]
    change _ = MulAut.congr (metacyclicGroupEquivModular p n hp hn).symm
      (schulteModelG3 p n hp hp_odd hn a aInv k ha ^ _)
    rw [(schulteModelGen_raw p n hp hp_odd hn a aInv k ha haInv).2.2.2.2.2.2.2]; rfl
  rw [← metacyclicAutUHom_neg_one p n hp hp_odd hn, ← hfg3]
  exact (orderOf_and_zpowers_of_zmod_hom hp _ (metacyclicAutUHom_injective p n hp hp_odd hn)
    (neg_ne_zero.mpr one_ne_zero) (schulteShiftR_spec p n hp hn a ha).1).2

/-- When $j \equiv 0 \pmod{p}$, `schulteAutEquivMulAut` maps `schulteInnSubgroup` onto the inner
automorphism subgroup `MulAut.innerAut (MetacyclicGroup p n)`. -/
theorem map_schulteInnSubgroup_eq_innerAut (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hj : (j : ZMod p) = 0) :
    (schulteInnSubgroup p n a aInv j k).map
        (schulteAutEquivMulAut p n hp hp_odd hn a aInv j k ha haInv (Or.inl hj)).toMonoidHom =
      MulAut.innerAut (MetacyclicGroup p n) := by
  rw [schulteInnSubgroup_def, MonoidHom.map_closure, Set.image_pair, Set.insert_eq,
    Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← Subgroup.zpowers_eq_closure]
  simp only [MulEquiv.coe_toMonoidHom]
  rw [← zpowers_conj_metacyclicX_eq p n hp hp_odd hn a aInv j k ha haInv hj,
    ← zpowers_conj_metacyclicY_eq p n hp hp_odd hn a aInv j k ha haInv hj,
    Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure, ← Subgroup.closure_union,
    ← Set.insert_eq, ← Set.image_pair, ← MonoidHom.map_closure, closure_metacyclicX_Y_eq_top,
    ← MonoidHom.range_eq_map, ← MulAut.innerAut_def]

end InnerAutomorphisms

section QuotientAndCenter

/-- The central cyclic subgroup $\langle z \rangle = \langle x_3^{p-1} \rangle$ of
`SchulteAutGroup p n a aInv j k`. -/
def schulteZSubgroup (p n : ℕ) (a aInv j k : ℤ) : Subgroup (SchulteAutGroup p n a aInv j k) :=
  Subgroup.zpowers (schulteZ p n a aInv j k)

/-- Unfolded definition of `schulteZSubgroup`. -/
theorem schulteZSubgroup_def (p n : ℕ) (a aInv j k : ℤ) :
    schulteZSubgroup p n a aInv j k = Subgroup.zpowers (schulteZ p n a aInv j k) := by rfl

/-- Membership in `schulteZSubgroup` holds iff an element is an integer power of `schulteZ`. -/
@[simp]
theorem mem_schulteZSubgroup_iff (p n : ℕ) (a aInv j k : ℤ) (g : SchulteAutGroup p n a aInv j k) :
    g ∈ schulteZSubgroup p n a aInv j k ↔ g ∈ Subgroup.zpowers (schulteZ p n a aInv j k) := by rfl

/-- `schulteZSubgroup` is normal in `SchulteAutGroup p n a aInv j k`. -/
theorem normal_schulteZSubgroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    (schulteZSubgroup p n a aInv j k).Normal := by
  have hz := Subgroup.zpowers_le.mpr (schulteZ_mem_center p n hp hp_odd hn a aInv j k ha haInv hjk)
  exact ⟨fun x hx g ↦ by rwa [Subgroup.mem_center_iff.mp (hz hx) g, mul_inv_cancel_right]⟩

private def diagAutZModProd (p : ℕ) :
    (ZMod p)ˣ × (ZMod p)ˣ →* MulAut (Multiplicative (ZMod p × ZMod p)) where
  toFun uv := AddEquiv.toMultiplicative
    { toFun := fun xy ↦ (uv.1.1 * xy.1, uv.2.1 * xy.2)
      invFun := fun xy ↦ ((↑uv.1⁻¹ : ZMod p) * xy.1, (↑uv.2⁻¹ : ZMod p) * xy.2)
      left_inv := fun _ ↦ by simp [← mul_assoc], right_inv := fun _ ↦ by simp [← mul_assoc]
      map_add' := fun _ _ ↦ by simp [mul_add] }
  map_one' := by ext <;> simp [AddEquiv.toMultiplicative]
  map_mul' _ _ := by ext <;> simp [AddEquiv.toMultiplicative, mul_assoc]

/-- Diagonal action of $C_{p-1}$ on $C_p \times C_p$ where $1 \in \mathbb{Z}/(p-1)\mathbb{Z}$ acts
by $(u, v) \mapsto (a u, a^{-1} v) \pmod{p}$. -/
def schulteQuotAction (p : ℕ) (a aInv : ℤ) :
    Multiplicative (ZMod (p - 1)) →* MulAut (Multiplicative (ZMod p × ZMod p)) :=
  if h : Nat.Prime p ∧ (a : ZMod p) * (aInv : ZMod p) = 1 then
    have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt h.1.one_lt⟩
    let u_a : (ZMod p)ˣ := ⟨(a : ZMod p), (aInv : ZMod p), h.2, mul_comm (a : ZMod p) _ ▸ h.2⟩
    (diagAutZModProd p).comp
      { toFun := fun t ↦ (u_a, u_a⁻¹) ^ (Multiplicative.toAdd t).val, map_one' := by simp
        map_mul' := fun t₁ t₂ ↦ by
          have : Fact (Nat.Prime p) := ⟨h.1⟩
          have hqp : (u_a, u_a⁻¹) ^ (p - 1) = 1 := by
            ext <;> simp [Prod.pow_def, ZMod.units_pow_card_sub_one_eq_one]
          rw [toAdd_mul, ZMod.val_add, ← pow_add]
          nth_rw 2 [← Nat.div_add_mod
            ((Multiplicative.toAdd t₁).val + (Multiplicative.toAdd t₂).val) (p - 1)]
          rw [pow_add, pow_mul, hqp, one_pow, one_mul] }
  else 1

/-- Evaluation of `schulteQuotAction` on additive coordinates. -/
@[simp]
theorem schulteQuotAction_apply (p : ℕ) (hp : Nat.Prime p) (a aInv : ℤ)
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (t : ZMod (p - 1)) (uv : ZMod p × ZMod p) :
    schulteQuotAction p a aInv (Multiplicative.ofAdd t) (Multiplicative.ofAdd uv) =
      Multiplicative.ofAdd ((a : ZMod p) ^ t.val * uv.1, (aInv : ZMod p) ^ t.val * uv.2) := by
  have h : Nat.Prime p ∧ (a : ZMod p) * (aInv : ZMod p) = 1 := ⟨hp, haInv⟩
  rw [← Multiplicative.toAdd.injective.eq_iff]
  ext <;> simp [schulteQuotAction, h, diagAutZModProd, AddEquiv.toMultiplicative, Prod.pow_def]

/-- Explicit semidirect-product model $(C_p \times C_p) \rtimes C_{p-1}$ for the quotient
$A / \langle z \rangle$. -/
abbrev SchulteQuotModel (p : ℕ) (a aInv : ℤ) : Type :=
  Multiplicative (ZMod p × ZMod p) ⋊[schulteQuotAction p a aInv] Multiplicative (ZMod (p - 1))

private lemma schulteQuotModel_inl_zpow (p : ℕ) (a aInv : ℤ) (uv : ZMod p × ZMod p) (m : ℤ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd uv) : SchulteQuotModel p a aInv) ^ m =
      SemidirectProduct.inl (Multiplicative.ofAdd ((m : ZMod p) * uv.1, (m : ZMod p) * uv.2)) := by
  rw [← map_zpow]; congr 1; rw [← Multiplicative.toAdd.injective.eq_iff]
  exact Prod.ext (by simp [toAdd_zpow, zsmul_eq_mul]) (by simp [toAdd_zpow, zsmul_eq_mul])
private lemma schulteQuotModel_inr_zpow (p : ℕ) (a aInv : ℤ) (t : ZMod (p - 1)) (m : ℤ) :
    (SemidirectProduct.inr (Multiplicative.ofAdd t) : SchulteQuotModel p a aInv) ^ m =
      SemidirectProduct.inr (Multiplicative.ofAdd ((m : ZMod (p - 1)) * t)) := by
  rw [← map_zpow]; congr 1; rw [← Multiplicative.toAdd.injective.eq_iff]
  simp [toAdd_zpow, zsmul_eq_mul]
private lemma schulteToQuotModelHom_rels (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (a aInv j k : ℤ) (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) :
    ∀ r ∈ Set.range (schulteRels p n a aInv j k),
      FreeGroup.lift (fun i : Fin 3 ↦ if i = 0 then
          (SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) : SchulteQuotModel p a aInv)
        else if i = 1 then SemidirectProduct.inl (Multiplicative.ofAdd (0, 1))
        else SemidirectProduct.inr (Multiplicative.ofAdd (-1))) r = 1 := by
  let q₁ : SchulteQuotModel p a aInv := SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))
  let q₂ : SchulteQuotModel p a aInv := SemidirectProduct.inl (Multiplicative.ofAdd (0, 1))
  let q₃ : SchulteQuotModel p a aInv := SemidirectProduct.inr (Multiplicative.ofAdd (-1))
  have : Fact (1 < p - 1) := ⟨by have := hp.two_le; omega⟩
  have hq3_p1 : q₃ ^ (p - 1) = 1 := by rw [← zpow_natCast, schulteQuotModel_inr_zpow]; simp
  have hq3_w : ∀ s : ℤ, q₃ ^ (s * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) = 1 := fun s ↦ by
    have hp1 : ((p : ℤ) - 1) = ((p - 1 : ℕ) : ℤ) := by simpa using (Int.ofNat_sub hp.one_le).symm
    rw [hp1, mul_comm s, mul_assoc, zpow_mul, zpow_natCast, hq3_p1, one_zpow]
  have hq3_inv : q₃⁻¹ = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
    rw [← zpow_neg_one, schulteQuotModel_inr_zpow]; simp
  refine schulte_lift_eq_one p n a aInv j k q₁ q₂ q₃
    (by rw [← zpow_natCast, schulteQuotModel_inl_zpow]; simp [Prod.mk_zero_zero])
    (by rw [← zpow_natCast, schulteQuotModel_inl_zpow]; simp [Prod.mk_zero_zero])
    (by rw [pow_mul, hq3_p1, one_pow]) ?_ ?_ ?_
  · rw [← neg_mul, hq3_w (-j), mul_one, hq3_inv]; dsimp only [q₁, q₃]
    rw [show Multiplicative.ofAdd (-1 : ZMod (p - 1)) = (Multiplicative.ofAdd 1)⁻¹ from rfl,
      ← SemidirectProduct.inl_aut, schulteQuotAction_apply p hp a aInv haInv, ZMod.val_one,
      pow_one, mul_one, mul_zero, schulteQuotModel_inl_zpow]; simp
  · rw [← neg_mul, hq3_w (-k), mul_one, hq3_inv]; dsimp only [q₂, q₃]
    rw [show Multiplicative.ofAdd (-1 : ZMod (p - 1)) = (Multiplicative.ofAdd 1)⁻¹ from rfl,
      ← SemidirectProduct.inl_aut, schulteQuotAction_apply p hp a aInv haInv, ZMod.val_one,
      pow_one, mul_zero, mul_one, schulteQuotModel_inl_zpow]; simp
  · have hcm : Commute q₁ q₂ := (Commute.all _ _).map SemidirectProduct.inl
    rw [show q₃ ^ (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) = 1 from by simpa using hq3_w 1,
      show q₁⁻¹ * q₂⁻¹ * q₁ * q₂ = q₁⁻¹ * (q₂⁻¹ * q₁) * q₂ by group, hcm.symm.inv_left.eq]; group
private def schulteToQuotModelHom (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (a aInv j k : ℤ)
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) :
    SchulteAutGroup p n a aInv j k →* SchulteQuotModel p a aInv :=
  PresentedGroup.toGroup (schulteToQuotModelHom_rels p n hp hp_odd a aInv j k haInv)
private def schulteQuotZHom (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (a aInv j k : ℤ)
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) [(schulteZSubgroup p n a aInv j k).Normal] :
    (SchulteAutGroup p n a aInv j k ⧸ schulteZSubgroup p n a aInv j k) →*
      SchulteQuotModel p a aInv :=
  QuotientGroup.lift (schulteZSubgroup p n a aInv j k)
    (schulteToQuotModelHom p n hp hp_odd a aInv j k haInv) (by
      rintro _ ⟨m, rfl⟩; rw [MonoidHom.mem_ker]; dsimp only; rw [map_zpow]
      change (schulteToQuotModelHom p n hp hp_odd a aInv j k haInv
        (schulteX3 p n a aInv j k ^ (p - 1))) ^ m = 1
      rw [map_pow, show schulteToQuotModelHom p n hp hp_odd a aInv j k haInv
          (schulteX3 p n a aInv j k) = SemidirectProduct.inr (Multiplicative.ofAdd (-1)) from
        PresentedGroup.toGroup.of _ (x := 2), ← zpow_natCast, schulteQuotModel_inr_zpow]; simp)
private lemma schulteQuotZHom_surjective (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (a aInv j k : ℤ) (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    [(schulteZSubgroup p n a aInv j k).Normal] :
    Function.Surjective (schulteQuotZHom p n hp hp_odd a aInv j k haInv) := fun s ↦ by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  let uv := Multiplicative.toAdd s.left; let t := Multiplicative.toAdd s.right
  refine ⟨QuotientGroup.mk (schulteX1 p n a aInv j k ^ uv.1.val *
    schulteX2 p n a aInv j k ^ uv.2.val * schulteX3 p n a aInv j k ^ (-t).val), ?_⟩
  let φ := schulteToQuotModelHom p n hp hp_odd a aInv j k haInv
  have h1 : φ (schulteX1 p n a aInv j k) = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
    PresentedGroup.toGroup.of _ (x := 0)
  have h2 : φ (schulteX2 p n a aInv j k) = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) :=
    PresentedGroup.toGroup.of _ (x := 1)
  have h3 : φ (schulteX3 p n a aInv j k) = SemidirectProduct.inr (Multiplicative.ofAdd (-1)) :=
    PresentedGroup.toGroup.of _ (x := 2)
  rw [schulteQuotZHom, QuotientGroup.lift_mk, map_mul, map_mul, map_pow, map_pow, map_pow, h1, h2,
    h3, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, schulteQuotModel_inl_zpow,
    schulteQuotModel_inl_zpow, schulteQuotModel_inr_zpow, ← map_mul]
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective (Prod.ext (by simp [uv])
    (by simp [uv]))) (Multiplicative.toAdd.injective (by simp [t]))
private def schulteQuotModelEquiv (p : ℕ) (a aInv : ℤ) :
    SchulteQuotModel p a aInv ≃ (ZMod p × ZMod p) × ZMod (p - 1) :=
  ⟨fun s ↦ (Multiplicative.toAdd s.left, Multiplicative.toAdd s.right),
    fun x ↦ ⟨Multiplicative.ofAdd x.1, Multiplicative.ofAdd x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma card_schulteQuotModel (p : ℕ) (hp : Nat.Prime p) (a aInv : ℤ) :
    Nat.card (SchulteQuotModel p a aInv) = (p - 1) * p ^ 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  rw [Nat.card_congr (schulteQuotModelEquiv p a aInv), Nat.card_prod, Nat.card_prod,
    Nat.card_zmod, Nat.card_zmod]; ring

/-- The quotient `SchulteAutGroup p n a aInv j k ⧸ schulteZSubgroup p n a aInv j k` has
cardinality $(p - 1) p^2$. -/
theorem card_schulteQuotZ (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Nat.card (SchulteAutGroup p n a aInv j k ⧸ schulteZSubgroup p n a aInv j k) =
      (p - 1) * p ^ 2 := by
  have : (schulteZSubgroup p n a aInv j k).Normal :=
    normal_schulteZSubgroup p n hp hp_odd hn a aInv j k ha haInv hjk
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  let f : Fin p × Fin p × Fin (p - 1) →
      SchulteAutGroup p n a aInv j k ⧸ schulteZSubgroup p n a aInv j k := fun q ↦
    QuotientGroup.mk (schulteX1 p n a aInv j k ^ q.1.1 *
      schulteX2 p n a aInv j k ^ q.2.1.1 * schulteX3 p n a aInv j k ^ q.2.2.1)
  have hf_surj : Function.Surjective f := fun y ↦ by
    rcases QuotientGroup.mk_surjective y with ⟨g, rfl⟩
    obtain ⟨c, d, t, rfl⟩ := schulte_normal_form p n hp hp_odd hn a aInv j k ha haInv hjk g
    refine ⟨(c, d, ⟨t.1 % (p - 1), Nat.mod_lt _ hp1_pos⟩), ?_⟩; dsimp [f]
    have hz1 : (QuotientGroup.mk (schulteZ p n a aInv j k) :
        SchulteAutGroup p n a aInv j k ⧸ schulteZSubgroup p n a aInv j k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    (conv_rhs => rw [← Nat.div_add_mod t.1 (p - 1)])
    rw [pow_add, pow_mul]; change _ = QuotientGroup.mk (schulteX1 p n a aInv j k ^ c.1 *
      schulteX2 p n a aInv j k ^ d.1 * (schulteZ p n a aInv j k ^ (t.1 / (p - 1)) *
        schulteX3 p n a aInv j k ^ (t.1 % (p - 1))))
    simp [hz1]
  have : Finite _ := Finite.of_surjective f hf_surj
  have hle := Nat.card_le_card_of_surjective f hf_surj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin] at hle
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p - 1) := ⟨hp1_pos.ne'⟩
  have : Finite (SchulteQuotModel p a aInv) :=
    Finite.of_equiv _ (schulteQuotModelEquiv p a aInv).symm
  have hge := Nat.card_le_card_of_surjective (schulteQuotZHom p n hp hp_odd a aInv j k haInv)
    (schulteQuotZHom_surjective p n hp hp_odd a aInv j k haInv)
  rw [card_schulteQuotModel p hp a aInv] at hge; exact le_antisymm (hle.trans_eq (by ring)) hge

/-- Explicit semidirect-product isomorphism
$A / \langle z \rangle \cong (C_p \times C_p) \rtimes C_{p-1}$. -/
noncomputable def schulteQuotZEquiv (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    [(schulteZSubgroup p n a aInv j k).Normal] :
    (SchulteAutGroup p n a aInv j k ⧸ schulteZSubgroup p n a aInv j k) ≃*
      SchulteQuotModel p a aInv :=
  MulEquiv.ofBijective (schulteQuotZHom p n hp hp_odd a aInv j k haInv) (by
    have : Finite _ := finite_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk
    have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
    have : Finite (SchulteQuotModel p a aInv) :=
      Finite.of_equiv _ (schulteQuotModelEquiv p a aInv).symm
    exact bijective_of_surjective_of_natCard_eq
      (schulteQuotZHom_surjective p n hp hp_odd a aInv j k haInv)
      (by rw [card_schulteQuotZ p n hp hp_odd hn a aInv j k ha haInv hjk,
        card_schulteQuotModel p hp a aInv]))

/-- Image of $\overline{x_1}$ under `schulteQuotZEquiv`. -/
@[simp] theorem schulteQuotZEquiv_mk_X1 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    [(schulteZSubgroup p n a aInv j k).Normal] :
    schulteQuotZEquiv p n hp hp_odd hn a aInv j k ha haInv hjk
        (QuotientGroup.mk (schulteX1 p n a aInv j k)) =
      SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) :=
  PresentedGroup.toGroup.of (schulteToQuotModelHom_rels p n hp hp_odd a aInv j k haInv) (x := 0)

/-- Image of $\overline{x_2}$ under `schulteQuotZEquiv`. -/
@[simp] theorem schulteQuotZEquiv_mk_X2 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    [(schulteZSubgroup p n a aInv j k).Normal] :
    schulteQuotZEquiv p n hp hp_odd hn a aInv j k ha haInv hjk
        (QuotientGroup.mk (schulteX2 p n a aInv j k)) =
      SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) :=
  PresentedGroup.toGroup.of (schulteToQuotModelHom_rels p n hp hp_odd a aInv j k haInv) (x := 1)

/-- Image of $\overline{x_3}$ under `schulteQuotZEquiv`. -/
@[simp] theorem schulteQuotZEquiv_mk_X3 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    [(schulteZSubgroup p n a aInv j k).Normal] :
    schulteQuotZEquiv p n hp hp_odd hn a aInv j k ha haInv hjk
        (QuotientGroup.mk (schulteX3 p n a aInv j k)) =
      SemidirectProduct.inr (Multiplicative.ofAdd (-1)) :=
  PresentedGroup.toGroup.of (schulteToQuotModelHom_rels p n hp hp_odd a aInv j k haInv) (x := 2)

/-- The subgroup `schulteZSubgroup p n a aInv j k` has cardinality $p^{n-2}$. -/
theorem card_schulteZSubgroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Nat.card (schulteZSubgroup p n a aInv j k) = p ^ (n - 2) := by
  have hmul := Subgroup.card_mul_index (schulteZSubgroup p n a aInv j k)
  rw [Subgroup.index_eq_card, card_schulteQuotZ p n hp hp_odd hn a aInv j k ha haInv hjk,
    card_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk] at hmul
  have hrhs : (p - 1) * p ^ n = p ^ (n - 2) * ((p - 1) * p ^ 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega]
    rw [pow_add]; ring
  rw [hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos 2))
    hmul

/-- The element $z = x_3^{p-1}$ in `SchulteAutGroup p n a aInv j k` has order $p^{n-2}$. -/
theorem orderOf_schulteZ (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    orderOf (schulteZ p n a aInv j k) = p ^ (n - 2) := by
  rw [← Nat.card_zpowers, ← schulteZSubgroup_def]
  exact card_schulteZSubgroup p n hp hp_odd hn a aInv j k ha haInv hjk

/-- The center of the quotient $A / \langle z \rangle$ is trivial. -/
theorem center_schulteQuotZ_eq_bot (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    [(schulteZSubgroup p n a aInv j k).Normal] :
    Subgroup.center (SchulteAutGroup p n a aInv j k ⧸ schulteZSubgroup p n a aInv j k) = ⊥ := by
  have : Fact (Nat.Prime p) := ⟨hp⟩; have : Fact (1 < p - 1) := ⟨by have := hp.two_le; omega⟩
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  obtain ⟨hord_a, ha_ne1⟩ := orderOf_zmod_prime_of_primitiveRoot p n hp hp_odd hn a ha
  have haInv_ne1 : (aInv : ZMod p) ≠ 1 := fun h1 ↦ ha_ne1 (by simpa [h1] using haInv)
  let e := schulteQuotZEquiv p n hp hp_odd hn a aInv j k ha haInv hjk
  rw [eq_bot_iff]; intro y hy; suffices hs : e y = 1 from e.injective (hs.trans e.map_one.symm)
  set s := e y
  have hs_comm : ∀ r : SchulteQuotModel p a aInv, r * s = s * r := fun r ↦ by
    rw [← e.apply_symm_apply r, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hy (e.symm r)]
  let uv := Multiplicative.toAdd s.left; let t := Multiplicative.toAdd s.right
  have hs_eq : s = ⟨Multiplicative.ofAdd uv, Multiplicative.ofAdd t⟩ := rfl
  have hc1 := congrArg (fun q ↦ (Multiplicative.toAdd q.left).1)
    (hs_comm (SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))))
  simp only [hs_eq, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, map_one, MulAut.one_apply,
    schulteQuotAction_apply p hp a aInv haInv, toAdd_mul, toAdd_ofAdd, mul_one, Prod.fst_add] at hc1
  have ht0 : t = 0 := by
    have hdvd := orderOf_dvd_of_pow_eq_one (by linear_combination -hc1 : (a : ZMod p) ^ t.val = 1)
    rw [hord_a] at hdvd
    exact (ZMod.val_eq_zero t).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt t))
  have hc2 := congrArg (fun q ↦ Multiplicative.toAdd q.left)
    (hs_comm (SemidirectProduct.inr (Multiplicative.ofAdd 1)))
  simp only [hs_eq, ht0, ofAdd_zero, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, map_one, mul_one, one_mul,
    schulteQuotAction_apply p hp a aInv haInv, ZMod.val_one, pow_one, toAdd_ofAdd] at hc2
  have hu0 : uv.1 = 0 := mul_eq_zero.mp
    (show ((a : ZMod p) - 1) * uv.1 = 0 by linear_combination (Prod.ext_iff.mp hc2).1)
    |>.resolve_left (sub_ne_zero.mpr ha_ne1)
  have hv0 : uv.2 = 0 := mul_eq_zero.mp
    (show ((aInv : ZMod p) - 1) * uv.2 = 0 by linear_combination (Prod.ext_iff.mp hc2).2)
    |>.resolve_left (sub_ne_zero.mpr haInv_ne1)
  exact SemidirectProduct.ext (Multiplicative.toAdd.injective (Prod.ext (by simp [uv, hu0])
    (by simp [uv, hv0]))) (Multiplicative.toAdd.injective (by simp [t, ht0]))

/-- The center of `SchulteAutGroup p n a aInv j k` is $\langle z \rangle$ where $z = x_3^{p-1}$. -/
theorem center_schulteAutGroup_eq_zpowers (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Subgroup.center (SchulteAutGroup p n a aInv j k) = schulteZSubgroup p n a aInv j k := by
  have : (schulteZSubgroup p n a aInv j k).Normal :=
    normal_schulteZSubgroup p n hp hp_odd hn a aInv j k ha haInv hjk
  refine le_antisymm (fun g hg ↦ ?_)
    (Subgroup.zpowers_le.mpr (schulteZ_mem_center p n hp hp_odd hn a aInv j k ha haInv hjk))
  have hmk_mem : (QuotientGroup.mk g :
      SchulteAutGroup p n a aInv j k ⧸ schulteZSubgroup p n a aInv j k) ∈ Subgroup.center _ := by
    rw [Subgroup.mem_center_iff]; intro y; rcases QuotientGroup.mk_surjective y with ⟨x, rfl⟩
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp hg x]
  rwa [center_schulteQuotZ_eq_bot p n hp hp_odd hn a aInv j k ha haInv hjk,
    Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hmk_mem

/-- The center of `SchulteAutGroup p n a aInv j k` has cardinality $p^{n-2}$. -/
theorem card_center_schulteAutGroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ) (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Nat.card (Subgroup.center (SchulteAutGroup p n a aInv j k)) = p ^ (n - 2) := by
  rw [center_schulteAutGroup_eq_zpowers p n hp hp_odd hn a aInv j k ha haInv hjk]
  exact card_schulteZSubgroup p n hp hp_odd hn a aInv j k ha haInv hjk

end QuotientAndCenter

end Papers.arxiv_1304_4632
