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

public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_1304_4632.SchulteStructure
public import Papers.arxiv_1304_4632.SchulteSubgroupK
public import TauCeti.GroupTheory.QuotientGroup.MulAut

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Papers.arxiv_1304_4632.AutomorphicLifts

/-!
# Surjectivity of $\mathrm{Aut}(A) \to \mathrm{Aut}(A/Z)$ and Non-Characteristic $\mathrm{Inn}(G)$

This module completes Section 3 of Ben Kane and Andrew Shallue, *Lifting Automorphisms of Quotients
by Central Subgroups* (`arXiv:1304.4632v1`), proved under standard Lean axioms. For every odd prime
$p$ and integer $n \ge 3$, let $G$ be the metacyclic $p$-group of order $p^n$, $A$ Schulte's
automorphism presentation for $\mathrm{Aut}(G)$, $Z = Z(A)$, $K = \langle x_1, x_2 \rangle$, and
$I = \langle x_1, x_3^{(p-1)p^{n-3}} \rangle$. We establish $Z(K) = Z \cap K$, prove that $KZ / Z$
is the unique (hence characteristic) Sylow $p$-subgroup of $A / Z$, count the exact $p^{n-3}$
homomorphic and automorphic lifts of every $\varphi \in \mathrm{Aut}(A / Z)$ to prove surjectivity
of $\mathrm{Aut}(A) \to \mathrm{Aut}(A / Z)$, construct the explicit swap automorphism of $A / Z$
moving $IZ / Z$, and conclude that $\mathrm{Inn}(G)$ is not characteristic in $\mathrm{Aut}(G)$.

## Main declarations

- `Papers.arxiv_1304_4632.card_schulteK_eq`,
  `Papers.arxiv_1304_4632.schulteK_inf_center`,
  `Papers.arxiv_1304_4632.center_schulteK_eq_center_inf`,
  `Papers.arxiv_1304_4632.center_schulteK_eq_subgroupOf_center`,
  `Papers.arxiv_1304_4632.commute_schulteK_iff`: cardinality $|K| = p^3$ (under the Section 3
  parameter hypotheses via `orderOf_schulteZ`), center equality
  $Z(K) = Z \cap K = \langle z^{p^{n-3}} \rangle$, and centralizer formula
  $C_K(h) = \langle h \rangle (Z \cap K)$ for $h \in K \setminus Z(K)$.
- `Papers.arxiv_1304_4632.schulteKZQuot`,
  `Papers.arxiv_1304_4632.schulteKZSylow`,
  `Papers.arxiv_1304_4632.sylow_quotient_center_eq_schulteKZQuot`,
  `Papers.arxiv_1304_4632.characteristic_schulteKZQuot`,
  `Papers.arxiv_1304_4632.exists_coset_reps_in_schulteK`: uniqueness and characteristicity of
  $KZ / Z$ as a Sylow $p$-subgroup of $A / Z$, and existence of coset representatives in $K$.
- `Papers.arxiv_1304_4632.card_lift_center_schulteAutGroup`,
  `Papers.arxiv_1304_4632.not_commute_lift_X1_X2`,
  `Papers.arxiv_1304_4632.lift_center_schulteAutGroup_bijective`,
  `Papers.arxiv_1304_4632.card_autLift_center_schulteAutGroup`,
  `Papers.arxiv_1304_4632.mapQuotient_center_schulteAutGroup_surjective`: exact count $p^{n-3}$ of
  homomorphic and automorphic lifts of every $\varphi \in \mathrm{Aut}(A / Z)$, bijectivity of every
  homomorphic lift, and surjectivity of $\mathrm{Aut}(A) \to \mathrm{Aut}(A / Z)$.
- `Papers.arxiv_1304_4632.schulteQuotSwapTuple`,
  `Papers.arxiv_1304_4632.extendsToHom_schulteQuotSwapTuple`,
  `Papers.arxiv_1304_4632.closure_range_schulteQuotSwapTuple_eq_top`,
  `Papers.arxiv_1304_4632.schulteQuotSwapAut`,
  `Papers.arxiv_1304_4632.not_characteristic_schulteInnQuot`,
  `Papers.arxiv_1304_4632.not_characteristic_schulteInnSupCenter`,
  `Papers.arxiv_1304_4632.not_characteristic_schulteInnSubgroup`,
  `Papers.arxiv_1304_4632.not_characteristic_innerAut_metacyclicGroup`: explicit swap
  automorphism of $A / Z$ moving $IZ / Z$ and non-characteristicity of $\mathrm{Inn}(G)$ in
  $\mathrm{Aut}(G)$.

## Source correspondence

Corresponds to Section 3 (`\section{An Application of the Above Techniques}`, lines 565–569 and
597–767) of `main.tex` (`arXiv:1304.4632v1`):

- Main application statement (lines 565–569 and 601–605):
  `Papers.arxiv_1304_4632.not_characteristic_schulteInnSupCenter`,
  `Papers.arxiv_1304_4632.not_characteristic_schulteInnSubgroup`,
  `Papers.arxiv_1304_4632.not_characteristic_innerAut_metacyclicGroup`.
- Theorem `\label{inng}` (lines 608–747):
  `Papers.arxiv_1304_4632.characteristic_schulteKZQuot`,
  `Papers.arxiv_1304_4632.exists_coset_reps_in_schulteK`,
  `Papers.arxiv_1304_4632.card_lift_center_schulteAutGroup`,
  `Papers.arxiv_1304_4632.lift_center_schulteAutGroup_bijective`,
  `Papers.arxiv_1304_4632.card_autLift_center_schulteAutGroup`,
  `Papers.arxiv_1304_4632.mapQuotient_center_schulteAutGroup_surjective`.
- Inner Lemma $Z(K) = Z \cap K$ and centralizer formula (lines 726–743):
  `Papers.arxiv_1304_4632.center_schulteK_eq_center_inf`,
  `Papers.arxiv_1304_4632.center_schulteK_eq_subgroupOf_center`,
  `Papers.arxiv_1304_4632.commute_schulteK_iff`.
- Swap automorphism on $A / Z$ moving $IZ / Z$ (lines 749–767):
  `Papers.arxiv_1304_4632.extendsToHom_schulteQuotSwapTuple`,
  `Papers.arxiv_1304_4632.closure_range_schulteQuotSwapTuple_eq_top`,
  `Papers.arxiv_1304_4632.schulteQuotSwapAut`,
  `Papers.arxiv_1304_4632.not_characteristic_schulteInnQuot`.
-/

namespace Papers.arxiv_1304_4632

open scoped Matrix

public section

section SubgroupKAndCenter

/-- Cardinality $|K| = p^3$ of $K = \langle x_1, x_2 \rangle$, proved from the parameter
hypotheses by discharging $\mathrm{ord}(x_3^{p-1}) = p^{n-2}$. -/
theorem card_schulteK_eq (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Nat.card (schulteK p n a aInv j k) = p ^ 3 :=
  card_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk
    (orderOf_schulteZ p n hp hp_odd hn a aInv j k ha haInv hjk)

/-- Intersection identity $K \cap Z(A) = \langle z^{p^{n-3}} \rangle$. -/
theorem schulteK_inf_center (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    schulteK p n a aInv j k ⊓ Subgroup.center (SchulteAutGroup p n a aInv j k) =
      Subgroup.zpowers (schulteZ p n a aInv j k ^ (p ^ (n - 3))) := by
  rw [center_schulteAutGroup_eq_zpowers p n hp hp_odd hn a aInv j k ha haInv hjk,
    schulteZSubgroup_def]
  exact schulteK_inf_zpowers_schulteZ p n hp hp_odd hn a aInv j k ha haInv hjk
    (orderOf_schulteZ p n hp hp_odd hn a aInv j k ha haInv hjk)

/-- The center of $K = \langle x_1, x_2 \rangle$, mapped into $A$, equals $Z(A) \cap K$. -/
theorem center_schulteK_eq_center_inf (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    (Subgroup.center (schulteK p n a aInv j k)).map (schulteK p n a aInv j k).subtype =
      Subgroup.center (SchulteAutGroup p n a aInv j k) ⊓ schulteK p n a aInv j k := by
  have h := (center_schulteK_map_subtype p n hp hp_odd hn a aInv j k ha haInv hjk
    (orderOf_schulteZ p n hp hp_odd hn a aInv j k ha haInv hjk)).2
  rw [← schulteZSubgroup_def,
    ← center_schulteAutGroup_eq_zpowers p n hp hp_odd hn a aInv j k ha haInv hjk,
    inf_comm] at h
  exact h

/-- Subgroup-level equality $Z(K) = Z(A) \cap K$ inside `schulteK`. -/
theorem center_schulteK_eq_subgroupOf_center (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Subgroup.center (schulteK p n a aInv j k) =
      (Subgroup.center (SchulteAutGroup p n a aInv j k)).subgroupOf
        (schulteK p n a aInv j k) := by
  let K := schulteK p n a aInv j k
  have hmap := center_schulteK_eq_center_inf p n hp hp_odd hn a aInv j k ha haInv hjk
  ext ⟨x, hx⟩
  have hmem : (⟨x, hx⟩ : K) ∈ Subgroup.center K ↔ x ∈ (Subgroup.center K).map K.subtype :=
    ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨y, hy⟩, hcent, hyx⟩ ↦ by
      cases hyx
      exact hcent⟩
  rw [hmem, hmap, Subgroup.mem_inf, Subgroup.mem_subgroupOf]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

/-- Centralizer characterization in $K$: for $h \in K \setminus (Z(A) \cap K)$ and $g \in K$,
$g$ commutes with $h$ if and only if $g \in \langle h \rangle \sqcup (Z(A) \cap K)$. -/
theorem commute_schulteK_iff (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    {h g : SchulteAutGroup p n a aInv j k}
    (hh : h ∈ schulteK p n a aInv j k)
    (hh_not_z :
      h ∉ Subgroup.center (SchulteAutGroup p n a aInv j k) ⊓ schulteK p n a aInv j k)
    (hg : g ∈ schulteK p n a aInv j k) :
    Commute g h ↔
      g ∈ Subgroup.zpowers h ⊔
        (Subgroup.center (SchulteAutGroup p n a aInv j k) ⊓ schulteK p n a aInv j k) := by
  have hinf : Subgroup.center (SchulteAutGroup p n a aInv j k) ⊓ schulteK p n a aInv j k =
      Subgroup.zpowers (schulteZ p n a aInv j k ^ (p ^ (n - 3))) := by
    rw [inf_comm]
    exact schulteK_inf_center p n hp hp_odd hn a aInv j k ha haInv hjk
  rw [hinf] at hh_not_z ⊢
  exact commute_iff_mem_zpowers_sup_center_of_mem_schulteK p n hp hp_odd hn a aInv j k
    ha haInv hjk (orderOf_schulteZ p n hp hp_odd hn a aInv j k ha haInv hjk) hh hh_not_z hg

end SubgroupKAndCenter

section SylowKZQuotAndCosetReps

/-- The image $KZ / Z$ of $K = \langle x_1, x_2 \rangle$ in the central quotient
$A / Z(A)$. -/
def schulteKZQuot (p n : ℕ) (a aInv j k : ℤ) :
    Subgroup (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)) :=
  (schulteK p n a aInv j k).map
    (QuotientGroup.mk' (Subgroup.center (SchulteAutGroup p n a aInv j k)))

/-- Definitional unfolding of `schulteKZQuot`. -/
theorem schulteKZQuot_def (p n : ℕ) (a aInv j k : ℤ) :
    schulteKZQuot p n a aInv j k =
      (schulteK p n a aInv j k).map
        (QuotientGroup.mk' (Subgroup.center (SchulteAutGroup p n a aInv j k))) := by
  rfl

/-- Membership characterization for `schulteKZQuot`. -/
@[simp, grind =]
theorem mem_schulteKZQuot_iff (p n : ℕ) (a aInv j k : ℤ)
    (q : SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)) :
    q ∈ schulteKZQuot p n a aInv j k ↔
      ∃ x ∈ schulteK p n a aInv j k,
        (x : SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)) = q := by
  rfl

/-- `schulteKZQuot` is normal in $A / Z(A)$. -/
theorem normal_schulteKZQuot (p n : ℕ) (hp : Nat.Prime p) (a aInv j k : ℤ) :
    (schulteKZQuot p n a aInv j k).Normal := by
  have : (schulteK p n a aInv j k).Normal := schulteK_normal p n hp a aInv j k
  rw [schulteKZQuot_def]
  exact Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)

/-- The central quotient $A / Z(A)$ has cardinality $(p - 1) p^2$. -/
theorem card_quotient_center_schulteAutGroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Nat.card (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)) = (p - 1) * p ^ 2 := by
  let Z := Subgroup.center (SchulteAutGroup p n a aInv j k)
  have hmul := Subgroup.card_mul_index Z
  rw [Subgroup.index_eq_card,
    card_center_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk,
    card_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk] at hmul
  have hrhs : (p - 1) * p ^ n = p ^ (n - 2) * ((p - 1) * p ^ 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega]
    rw [pow_add]
    ring
  rw [hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul

/-- The subgroup $KZ / Z$ has cardinality $p^2$. -/
theorem card_schulteKZQuot (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Nat.card (schulteKZQuot p n a aInv j k) = p ^ 2 := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let K := schulteK p n a aInv j k
  let Q := schulteKZQuot p n a aInv j k
  let f : K →* Q :=
    { toFun := fun x ↦ ⟨(x.1 : A ⧸ Z), (mem_schulteKZQuot_iff p n a aInv j k _).mpr ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨q, hq⟩
    obtain ⟨x, hx, rfl⟩ := (mem_schulteKZQuot_iff p n a aInv j k q).mp hq
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : f.ker = Subgroup.center K := by
    rw [center_schulteK_eq_subgroupOf_center p n hp hp_odd hn a aInv j k ha haInv hjk]
    ext x
    simp [f, Z, A, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff,
      QuotientGroup.eq_one_iff]
  have eQuot : K ⧸ f.ker ≃* Q :=
    QuotientGroup.quotientKerEquivOfSurjective f hf_surj
  have hcard_ker : Nat.card f.ker = p := by
    rw [hker]
    have hinj : Function.Injective K.subtype := Subtype.val_injective
    have heq_map := (center_schulteK_map_subtype p n hp hp_odd hn a aInv j k ha haInv hjk
      (orderOf_schulteZ p n hp hp_odd hn a aInv j k ha haInv hjk)).1
    have hcard_map : Nat.card ((Subgroup.center K).map K.subtype) =
        Nat.card (Subgroup.center K) :=
      Nat.card_congr (Subgroup.equivMapOfInjective (Subgroup.center K) K.subtype hinj).symm.toEquiv
    rw [← hcard_map, heq_map, Nat.card_zpowers]
    exact orderOf_schulteZ_pow p n hp hn a aInv j k
      (orderOf_schulteZ p n hp hp_odd hn a aInv j k ha haInv hjk)
  have hprod := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [card_schulteK_eq p n hp hp_odd hn a aInv j k ha haInv hjk,
    Nat.card_congr eQuot.toEquiv, hcard_ker] at hprod
  have hp3 : p ^ 3 = p ^ 2 * p := by ring
  rw [hp3] at hprod
  exact (Nat.eq_of_mul_eq_mul_right hp.pos hprod).symm

/-- The subgroup $KZ / Z$ has index $p - 1$ in $A / Z(A)$. -/
theorem index_schulteKZQuot (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    (schulteKZQuot p n a aInv j k).index = p - 1 := by
  have hmul := Subgroup.card_mul_index (schulteKZQuot p n a aInv j k)
  rw [card_schulteKZQuot p n hp hp_odd hn a aInv j k ha haInv hjk,
    card_quotient_center_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk,
    mul_comm (p - 1) (p ^ 2)] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hmul

/-- `schulteKZQuot` packaged as a Sylow $p$-subgroup of $A / Z(A)$. -/
noncomputable def schulteKZSylow (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Sylow p (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)) :=
  @IsPGroup.toSylow p _ _ ⟨hp⟩ (schulteKZQuot p n a aInv j k)
    (IsPGroup.of_card (card_schulteKZQuot p n hp hp_odd hn a aInv j k ha haInv hjk))
    (by
      rw [index_schulteKZQuot p n hp hp_odd hn a aInv j k ha haInv hjk]
      exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos one_pos))

/-- Underlying subgroup of `schulteKZSylow`. -/
@[simp, grind =]
theorem coe_schulteKZSylow (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    (schulteKZSylow p n hp hp_odd hn a aInv j k ha haInv hjk :
      Subgroup (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k))) =
      schulteKZQuot p n a aInv j k := by
  rfl

/-- Every Sylow $p$-subgroup of $A / Z(A)$ equals `schulteKZQuot`. -/
theorem sylow_quotient_center_eq_schulteKZQuot (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (P : Sylow p (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k))) :
    (P : Subgroup (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k))) =
      schulteKZQuot p n a aInv j k := by
  let S := schulteKZSylow p n hp hp_odd hn a aInv j k ha haInv hjk
  have : (schulteKZQuot p n a aInv j k).Normal := normal_schulteKZQuot p n hp a aInv j k
  have hP_sub : IsPGroup p (schulteKZQuot p n a aInv j k) :=
    IsPGroup.of_card (card_schulteKZQuot p n hp hp_odd hn a aInv j k ha haInv hjk)
  have hle : S.toSubgroup ≤ P.toSubgroup := by
    rw [coe_schulteKZSylow]
    exact hP_sub.le_sylow_of_normal P
  have heq : S.toSubgroup = P.toSubgroup :=
    S.maximal_isPGroup.eq_of_le P.isPGroup hle
  rwa [coe_schulteKZSylow, eq_comm] at heq

/-- Because $KZ / Z$ is the unique Sylow $p$-subgroup of $A / Z(A)$, it is characteristic in
$A / Z(A)$. -/
theorem characteristic_schulteKZQuot (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    (schulteKZQuot p n a aInv j k).Characteristic := by
  let S := schulteKZSylow p n hp hp_odd hn a aInv j k ha haInv hjk
  have : Subsingleton (Sylow p (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k))) :=
    ⟨fun P₁ P₂ ↦ Sylow.ext (by
      rw [sylow_quotient_center_eq_schulteKZQuot p n hp hp_odd hn a aInv j k ha haInv hjk P₁,
        sylow_quotient_center_eq_schulteKZQuot p n hp hp_odd hn a aInv j k ha haInv hjk P₂])⟩
  have hchar := Sylow.characteristic_of_subsingleton S
  rwa [coe_schulteKZSylow] at hchar

/-- For every quotient automorphism $\varphi \in \mathrm{Aut}(A / Z(A))$, there exists a tuple of
coset representatives $\overline{x} : \mathrm{Fin}\,3 \to A$ of $\varphi(x_i Z)$ with
$\overline{x}_0, \overline{x}_1 \in K$. -/
theorem exists_coset_reps_in_schulteK (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k))) :
    ∃ xbar : Fin 3 → SchulteAutGroup p n a aInv j k,
      (∀ i : Fin 3,
        (xbar i : SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)) =
          φ (QuotientGroup.mk (s := Subgroup.center (SchulteAutGroup p n a aInv j k))
            (PresentedGroup.of i))) ∧
      xbar 0 ∈ schulteK p n a aInv j k ∧
      xbar 1 ∈ schulteK p n a aInv j k := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let K := schulteK p n a aInv j k
  let KZ := schulteKZQuot p n a aInv j k
  have hchar := characteristic_schulteKZQuot p n hp hp_odd hn a aInv j k ha haInv hjk
  have hmap : KZ.map φ.toMonoidHom = KZ :=
    Subgroup.characteristic_iff_map_eq.mp hchar φ
  have h0_mem : φ (QuotientGroup.mk (s := Z) (PresentedGroup.of 0)) ∈ KZ := by
    rw [← hmap]
    exact ⟨QuotientGroup.mk (s := Z) (PresentedGroup.of 0),
      (mem_schulteKZQuot_iff p n a aInv j k _).mpr
        ⟨schulteX1 p n a aInv j k, schulteX1_mem_schulteK p n a aInv j k, rfl⟩, rfl⟩
  have h1_mem : φ (QuotientGroup.mk (s := Z) (PresentedGroup.of 1)) ∈ KZ := by
    rw [← hmap]
    exact ⟨QuotientGroup.mk (s := Z) (PresentedGroup.of 1),
      (mem_schulteKZQuot_iff p n a aInv j k _).mpr
        ⟨schulteX2 p n a aInv j k, schulteX2_mem_schulteK p n a aInv j k, rfl⟩, rfl⟩
  obtain ⟨k₀, hk₀K, hk₀⟩ := (mem_schulteKZQuot_iff p n a aInv j k _).mp h0_mem
  obtain ⟨k₁, hk₁K, hk₁⟩ := (mem_schulteKZQuot_iff p n a aInv j k _).mp h1_mem
  obtain ⟨k₂, hk₂⟩ :=
    QuotientGroup.mk_surjective (φ (QuotientGroup.mk (s := Z) (PresentedGroup.of 2)))
  refine ⟨![k₀, k₁, k₂], fun i ↦ ?_, hk₀K, hk₁K⟩
  fin_cases i
  · exact hk₀
  · exact hk₁
  · exact hk₂

end SylowKZQuotAndCosetReps

section LiftsAndSurjectivityOfMapQuotient

private noncomputable def quotCenterEquivModel (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)) ≃*
      SchulteQuotModel p a aInv := by
  have : (schulteZSubgroup p n a aInv j k).Normal :=
    normal_schulteZSubgroup p n hp hp_odd hn a aInv j k ha haInv hjk
  have hZ := center_schulteAutGroup_eq_zpowers p n hp hp_odd hn a aInv j k ha haInv hjk
  exact (QuotientGroup.congr
      (Subgroup.center (SchulteAutGroup p n a aInv j k))
      (schulteZSubgroup p n a aInv j k)
      (MulEquiv.refl (SchulteAutGroup p n a aInv j k))
      (by simp [hZ])).trans
    (schulteQuotZEquiv p n hp hp_odd hn a aInv j k ha haInv hjk)

private lemma quotCenterEquivModel_mk_X1 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    quotCenterEquivModel p n hp hp_odd hn a aInv j k ha haInv hjk
        (schulteX1 p n a aInv j k) =
      SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) := by
  have : (schulteZSubgroup p n a aInv j k).Normal :=
    normal_schulteZSubgroup p n hp hp_odd hn a aInv j k ha haInv hjk
  simp [quotCenterEquivModel]

private lemma quotCenterEquivModel_mk_X2 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    quotCenterEquivModel p n hp hp_odd hn a aInv j k ha haInv hjk
        (schulteX2 p n a aInv j k) =
      SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) := by
  have : (schulteZSubgroup p n a aInv j k).Normal :=
    normal_schulteZSubgroup p n hp hp_odd hn a aInv j k ha haInv hjk
  simp [quotCenterEquivModel]

private lemma exists_schulte_relator_exponents (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)))
    (xbar : Fin 3 → SchulteAutGroup p n a aInv j k)
    (hxbar : ∀ i : Fin 3,
      (xbar i : SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) =
        φ (QuotientGroup.mk (s := Subgroup.center (SchulteAutGroup p n a aInv j k))
          (PresentedGroup.of i)))
    (hx0 : xbar 0 ∈ schulteK p n a aInv j k)
    (hx1 : xbar 1 ∈ schulteK p n a aInv j k) :
    ∃ w : Fin 6 → ℤ,
      (∀ r : Fin 6,
        FreeGroup.lift xbar (schulteRels p n a aInv j k r) =
          schulteZ p n a aInv j k ^ (-w r)) ∧
      w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 ∧
      ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 3 ∧
      ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 4 ∧
      ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 5 := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let K := schulteK p n a aInv j k
  let z := schulteZ p n a aInv j k
  let π : A →* A ⧸ Z := QuotientGroup.mk' Z
  let mkA : FreeGroup (Fin 3) →* A := PresentedGroup.mk (Set.range (schulteRels p n a aInv j k))
  have hrel_Z : ∀ r : Fin 6, FreeGroup.lift xbar (schulteRels p n a aInv j k r) ∈ Z := by
    intro r
    have hhom : π.comp (FreeGroup.lift xbar) = φ.toMonoidHom.comp (π.comp mkA) := by
      ext i
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact hxbar i
    have h1 := DFunLike.congr_fun hhom (schulteRels p n a aInv j k r)
    have hmk1 : mkA (schulteRels p n a aInv j k r) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_range_self r)
    change π (FreeGroup.lift xbar (schulteRels p n a aInv j k r)) =
      φ (π (mkA (schulteRels p n a aInv j k r))) at h1
    rw [hmk1, map_one, map_one] at h1
    exact (QuotientGroup.eq_one_iff _).mp h1
  have hinf := schulteK_inf_center p n hp hp_odd hn a aInv j k ha haInv hjk
  have hex_tail : ∀ r : Fin 6, r ∈ ({3, 4, 5} : Set (Fin 6)) →
      ∃ t : ℤ, FreeGroup.lift xbar (schulteRels p n a aInv j k r) =
        z ^ (-(((p ^ (n - 3) : ℕ) : ℤ) * t)) := by
    intro r hr
    have hmem : FreeGroup.lift xbar (schulteRels p n a aInv j k r) ∈ K ⊓ Z :=
      ⟨schulteRels_lift_mem_schulteK p n hp a aInv j k xbar hx0 hx1 r hr, hrel_Z r⟩
    rw [hinf] at hmem
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
    refine ⟨-t, ?_⟩
    rw [← ht, ← zpow_natCast z, ← zpow_mul]
    congr 1
    ring
  obtain ⟨t₃, ht₃⟩ := hex_tail 3 (by simp)
  obtain ⟨t₄, ht₄⟩ := hex_tail 4 (by simp)
  obtain ⟨t₅, ht₅⟩ := hex_tail 5 (by simp)
  let q : ℤ := ((p ^ (n - 3) : ℕ) : ℤ)
  refine ⟨![0, 0, 0, q * t₃, q * t₄, q * t₅], fun r ↦ ?_, rfl, rfl, rfl,
    ⟨t₃, rfl⟩, ⟨t₄, rfl⟩, ⟨t₅, rfl⟩⟩
  fin_cases r
  · simpa using schulteRels_lift_zero_eq_one p n hp hp_odd hn a aInv j k ha haInv hjk xbar hx0
  · simpa using schulteRels_lift_one_eq_one p n hp hp_odd hn a aInv j k ha haInv hjk xbar hx1
  · simpa using schulteRels_lift_two_eq_one p n hp hp_odd hn a aInv j k ha haInv hjk xbar
  · exact ht₃
  · exact ht₄
  · exact ht₅

private lemma card_and_dvd_matrix_solutions_of_eq (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (M : ℕ) (hM : M = p ^ (n - 2))
    (w : Fin 6 → ℤ) (hw0 : w 0 = 0) (hw1 : w 1 = 0) (hw2 : w 2 = 0)
    (hw3 : ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 3)
    (hw4 : ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 4)
    (hw5 : ((p ^ (n - 3) : ℕ) : ℤ) ∣ w 5) :
    (∀ v : Fin 3 → ZMod M,
      (relExpMatrix (schulteRels p n a aInv j k)).map Int.cast *ᵥ v =
        (fun r ↦ (w r : ZMod M)) →
        p ^ (n - 3) ∣ (v 0).val ∧ p ^ (n - 3) ∣ (v 1).val) ∧
      Nat.card
        {v : Fin 3 → ZMod M //
          (relExpMatrix (schulteRels p n a aInv j k)).map Int.cast *ᵥ v =
            fun r ↦ (w r : ZMod M)} =
        p ^ (n - 3) := by
  subst hM
  exact card_schulteMatrixSolutions p n hp hp_odd hn a aInv j k ha haInv w
    hw0 hw1 hw2 hw3 hw4 hw5

/-- Every quotient automorphism $\varphi \in \mathrm{Aut}(A / Z(A))$ admits exactly $p^{n-3}$
homomorphic lifts to $A$. -/
theorem card_lift_center_schulteAutGroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k))) :
    Nat.card (Lift (Subgroup.center (SchulteAutGroup p n a aInv j k))
      (φ : (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) →*
        (SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)))) =
      p ^ (n - 3) := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  obtain ⟨xbar, hxbar, hx0, hx1⟩ :=
    exists_coset_reps_in_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk φ
  obtain ⟨w, hw, hw0, hw1, hw2, hw3, hw4, hw5⟩ :=
    exists_schulte_relator_exponents p n hp hp_odd hn a aInv j k ha haInv hjk φ
      xbar hxbar hx0 hx1
  have hz : Subgroup.zpowers (schulteZ p n a aInv j k) = Z :=
    (schulteZSubgroup_def p n a aInv j k).symm.trans
      (center_schulteAutGroup_eq_zpowers p n hp hp_odd hn a aInv j k ha haInv hjk).symm
  let eLift := liftEquivMatrixZMod (schulteRels p n a aInv j k) (MulEquiv.refl A) Z le_rfl
    (schulteZ p n a aInv j k) hz (φ : (A ⧸ Z) →* (A ⧸ Z)) xbar hxbar w hw
  rw [Nat.card_congr eLift]
  exact (card_and_dvd_matrix_solutions_of_eq p n hp hp_odd hn a aInv j k ha haInv
    (Nat.card Z) (card_center_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk)
    w hw0 hw1 hw2 hw3 hw4 hw5).2

private lemma lift_X1_and_X2_mem_schulteK (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)))
    (ψ : Lift (Subgroup.center (SchulteAutGroup p n a aInv j k))
      (φ : (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) →*
        (SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)))) :
    (ψ : SchulteAutGroup p n a aInv j k →* SchulteAutGroup p n a aInv j k)
        (schulteX1 p n a aInv j k) ∈ schulteK p n a aInv j k ∧
      (ψ : SchulteAutGroup p n a aInv j k →* SchulteAutGroup p n a aInv j k)
        (schulteX2 p n a aInv j k) ∈ schulteK p n a aInv j k := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let K := schulteK p n a aInv j k
  let z := schulteZ p n a aInv j k
  obtain ⟨xbar, hxbar, hx0, hx1⟩ :=
    exists_coset_reps_in_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk φ
  obtain ⟨w, hw, hw0, hw1, hw2, hw3, hw4, hw5⟩ :=
    exists_schulte_relator_exponents p n hp hp_odd hn a aInv j k ha haInv hjk φ
      xbar hxbar hx0 hx1
  have hz : Subgroup.zpowers z = Z :=
    (schulteZSubgroup_def p n a aInv j k).symm.trans
      (center_schulteAutGroup_eq_zpowers p n hp hp_odd hn a aInv j k ha haInv hjk).symm
  have hcardZ : Nat.card Z = p ^ (n - 2) :=
    card_center_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk
  have hordZ : orderOf z = Nat.card Z :=
    (orderOf_schulteZ p n hp hp_odd hn a aInv j k ha haInv hjk).trans hcardZ.symm
  have : NeZero (Nat.card Z) := ⟨by rw [hcardZ]; exact pow_ne_zero _ hp.ne_zero⟩
  let v := liftEquivMatrixZMod (schulteRels p n a aInv j k) (MulEquiv.refl A) Z le_rfl
    z hz (φ : (A ⧸ Z) →* (A ⧸ Z)) xbar hxbar w hw ψ
  obtain ⟨hd0, hd1⟩ :=
    (card_and_dvd_matrix_solutions_of_eq p n hp hp_odd hn a aInv j k ha haInv
      (Nat.card Z) hcardZ w hw0 hw1 hw2 hw3 hw4 hw5).1 v.1 v.2
  have hz_mem_of_dvd : ∀ c : ZMod (Nat.card Z), p ^ (n - 3) ∣ c.val →
      z ^ (ZMod.cast c : ℤ) ∈ K := by
    intro c ⟨d, hd⟩
    have hpow_eq : z ^ (ZMod.cast c : ℤ) = z ^ (c.val : ℤ) := by
      rw [zpow_eq_zpow_iff_zmod z hordZ, ZMod.intCast_zmod_cast, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    rw [hpow_eq, zpow_natCast, hd, pow_mul]
    exact Subgroup.pow_mem K (schulteZ_pow_mem_schulteK p n hp.one_le a aInv j k) d
  have happ0 := liftEquivMatrixZMod_apply (schulteRels p n a aInv j k) (MulEquiv.refl A) Z
    le_rfl z hz (φ : (A ⧸ Z) →* (A ⧸ Z)) xbar hxbar w hw ψ 0
  have happ1 := liftEquivMatrixZMod_apply (schulteRels p n a aInv j k) (MulEquiv.refl A) Z
    le_rfl z hz (φ : (A ⧸ Z) →* (A ⧸ Z)) xbar hxbar w hw ψ 1
  exact ⟨happ0 ▸ Subgroup.mul_mem K hx0 (hz_mem_of_dvd (v.1 0) hd0),
    happ1 ▸ Subgroup.mul_mem K hx1 (hz_mem_of_dvd (v.1 1) hd1)⟩

/-- Every homomorphic lift of $\varphi \in \mathrm{Aut}(A / Z(A))$ maps $x_1$ into $K$. -/
theorem lift_schulteX1_mem_schulteK (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)))
    (ψ : Lift (Subgroup.center (SchulteAutGroup p n a aInv j k))
      (φ : (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) →*
        (SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)))) :
    (ψ : SchulteAutGroup p n a aInv j k →* SchulteAutGroup p n a aInv j k)
      (schulteX1 p n a aInv j k) ∈ schulteK p n a aInv j k :=
  (lift_X1_and_X2_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk φ ψ).1

/-- Every homomorphic lift of $\varphi \in \mathrm{Aut}(A / Z(A))$ maps $x_2$ into $K$. -/
theorem lift_schulteX2_mem_schulteK (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)))
    (ψ : Lift (Subgroup.center (SchulteAutGroup p n a aInv j k))
      (φ : (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) →*
        (SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)))) :
    (ψ : SchulteAutGroup p n a aInv j k →* SchulteAutGroup p n a aInv j k)
      (schulteX2 p n a aInv j k) ∈ schulteK p n a aInv j k :=
  (lift_X1_and_X2_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk φ ψ).2

/-- For every $\varphi \in \mathrm{Aut}(A / Z(A))$ and every homomorphic lift $\psi$ of $\varphi$,
the images $\psi(x_1)$ and $\psi(x_2)$ do not commute. -/
theorem not_commute_lift_X1_X2 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)))
    (ψ : Lift (Subgroup.center (SchulteAutGroup p n a aInv j k))
      (φ : (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) →*
        (SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)))) :
    ¬ Commute
      ((ψ : SchulteAutGroup p n a aInv j k →* SchulteAutGroup p n a aInv j k)
        (schulteX1 p n a aInv j k))
      ((ψ : SchulteAutGroup p n a aInv j k →* SchulteAutGroup p n a aInv j k)
        (schulteX2 p n a aInv j k)) := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let K := schulteK p n a aInv j k
  let x₁ := schulteX1 p n a aInv j k
  let x₂ := schulteX2 p n a aInv j k
  let g := (ψ : A →* A) x₁
  let h := (ψ : A →* A) x₂
  let eQ := quotCenterEquivModel p n hp hp_odd hn a aInv j k ha haInv hjk
  have hgK : g ∈ K := lift_schulteX1_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk φ ψ
  have hhK : h ∈ K := lift_schulteX2_mem_schulteK p n hp hp_odd hn a aInv j k ha haInv hjk φ ψ
  have hh_not_z : h ∉ Z ⊓ K := by
    rintro ⟨hhZ, _⟩
    have hq1 : (h : A ⧸ Z) = 1 := (QuotientGroup.eq_one_iff h).mpr hhZ
    have hφ2 : φ (x₂ : A ⧸ Z) = 1 := (ψ.apply_mk_quot x₂).symm.trans hq1
    have hx2_1 : (x₂ : A ⧸ Z) = 1 := φ.injective (hφ2.trans φ.map_one.symm)
    have hm := congrArg eQ hx2_1
    rw [quotCenterEquivModel_mk_X2 p n hp hp_odd hn a aInv j k ha haInv hjk, map_one] at hm
    have hcoord := congrArg (fun s ↦ (Multiplicative.toAdd s.left).2) hm
    exact one_ne_zero (α := ZMod p) hcoord
  intro hcomm
  have hmem :=
    (commute_schulteK_iff p n hp hp_odd hn a aInv j k ha haInv hjk hhK hh_not_z hgK).mp hcomm
  let π : A →* A ⧸ Z := QuotientGroup.mk' Z
  have hmap_mem : π g ∈ (Subgroup.zpowers h ⊔ (Z ⊓ K)).map π := ⟨g, hmem, rfl⟩
  have hbot : (Z ⊓ K).map π = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨u, ⟨huZ, _⟩, rfl⟩
    exact (QuotientGroup.eq_one_iff u).mpr huZ
  rw [Subgroup.map_sup, MonoidHom.map_zpowers, hbot, sup_bot_eq] at hmap_mem
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmap_mem
  have hm_quot : φ (x₁ : A ⧸ Z) = φ ((x₂ : A ⧸ Z) ^ m) := by
    calc
      φ (x₁ : A ⧸ Z) = (g : A ⧸ Z) := (ψ.apply_mk_quot x₁).symm
      _ = (h : A ⧸ Z) ^ m := hm.symm
      _ = (φ (x₂ : A ⧸ Z)) ^ m := by rw [ψ.apply_mk_quot x₂]; rfl
      _ = φ ((x₂ : A ⧸ Z) ^ m) := (map_zpow φ (x₂ : A ⧸ Z) m).symm
  have hx1_pow : (x₁ : A ⧸ Z) = (x₂ : A ⧸ Z) ^ m := φ.injective hm_quot
  have heQ := congrArg eQ hx1_pow
  rw [quotCenterEquivModel_mk_X1 p n hp hp_odd hn a aInv j k ha haInv hjk, map_zpow,
    quotCenterEquivModel_mk_X2 p n hp hp_odd hn a aInv j k ha haInv hjk,
    ← map_zpow] at heQ
  have hcoord := congrArg (fun s ↦ (Multiplicative.toAdd s.left).1) heQ
  simp only [SemidirectProduct.left_inl, toAdd_zpow, toAdd_ofAdd, Prod.smul_fst,
    zsmul_zero] at hcoord
  exact one_ne_zero (α := ZMod p) hcoord

/-- For every $\varphi \in \mathrm{Aut}(A / Z(A))$ and every homomorphic lift $\psi$ of $\varphi$,
$\psi(z)^{p^{n-3}} \neq 1$. -/
theorem lift_schulteZ_pow_ne_one (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)))
    (ψ : Lift (Subgroup.center (SchulteAutGroup p n a aInv j k))
      (φ : (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) →*
        (SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)))) :
    ((ψ : SchulteAutGroup p n a aInv j k →* SchulteAutGroup p n a aInv j k)
        (schulteZ p n a aInv j k)) ^ (p ^ (n - 3)) ≠ 1 := by
  let f : SchulteAutGroup p n a aInv j k →* SchulteAutGroup p n a aInv j k := ψ
  let x₁ := schulteX1 p n a aInv j k
  let x₂ := schulteX2 p n a aInv j k
  intro hpow1
  have hcomm_eq := congrArg f (schulte_comm_X1_X2 p n hp.one_le a aInv j k)
  simp only [map_mul, map_inv, map_pow] at hcomm_eq
  rw [hpow1] at hcomm_eq
  have hcm : Commute (f x₁) (f x₂) := by
    change f x₁ * f x₂ = f x₂ * f x₁
    calc
      f x₁ * f x₂ = f x₂ * f x₁ * ((f x₁)⁻¹ * (f x₂)⁻¹ * f x₁ * f x₂) := by group
      _ = f x₂ * f x₁ := by rw [hcomm_eq, mul_one]
  exact not_commute_lift_X1_X2 p n hp hp_odd hn a aInv j k ha haInv hjk φ ψ hcm

/-- Every homomorphic lift $\psi$ of $\varphi \in \mathrm{Aut}(A / Z(A))$ is bijective (hence an
automorphism of $A$). -/
theorem lift_center_schulteAutGroup_bijective (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)))
    (ψ : Lift (Subgroup.center (SchulteAutGroup p n a aInv j k))
      (φ : (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) →*
        (SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)))) :
    Function.Bijective
      (ψ : SchulteAutGroup p n a aInv j k →* SchulteAutGroup p n a aInv j k) := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let z := schulteZ p n a aInv j k
  have : Finite A := finite_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk
  have hz : Subgroup.zpowers z = Z :=
    (schulteZSubgroup_def p n a aInv j k).symm.trans
      (center_schulteAutGroup_eq_zpowers p n hp hp_odd hn a aInv j k ha haInv hjk).symm
  rw [lift_bijective_iff_orderOf_eq Z z hz φ ψ,
    card_center_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk]
  let f : A →* A := ψ
  have hf_pow : (f z) ^ (p ^ (n - 2)) = 1 := by
    rw [← map_pow, schulteZ_pow, map_one]
  obtain ⟨s, hs_le, hord_s⟩ :=
    (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hf_pow)
  have hs_eq : s = n - 2 := by
    by_contra hs_ne
    have hs_lt : s ≤ n - 3 := by omega
    have hdvd : orderOf (f z) ∣ p ^ (n - 3) := by
      rw [hord_s]
      exact Nat.pow_dvd_pow p hs_lt
    exact lift_schulteZ_pow_ne_one p n hp hp_odd hn a aInv j k ha haInv hjk φ ψ
      (orderOf_dvd_iff_pow_eq_one.mp hdvd)
  rw [hord_s, hs_eq]

/-- Every quotient automorphism $\varphi \in \mathrm{Aut}(A / Z(A))$ admits exactly $p^{n-3}$
automorphic lifts in $\mathrm{Aut}(A)$. -/
theorem card_autLift_center_schulteAutGroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0)
    (φ : MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k))) :
    Nat.card (AutLift (Subgroup.center (SchulteAutGroup p n a aInv j k)) φ) =
      p ^ (n - 3) := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let eAll : {ψ : Lift Z (φ : (A ⧸ Z) →* (A ⧸ Z)) // Function.Bijective (ψ : A →* A)} ≃
      Lift Z (φ : (A ⧸ Z) →* (A ⧸ Z)) :=
    { toFun := Subtype.val
      invFun := fun ψ ↦
        ⟨ψ, lift_center_schulteAutGroup_bijective p n hp hp_odd hn a aInv j k ha haInv hjk φ ψ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr ((autLiftEquivBijectiveLift Z φ).trans eAll)]
  exact card_lift_center_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk φ

/-- The canonical projection $\mathrm{Aut}(A) \to \mathrm{Aut}(A / Z(A))$ is surjective. -/
theorem mapQuotient_center_schulteAutGroup_surjective (p n : ℕ) (hp : Nat.Prime p)
    (hp_odd : p ≠ 2) (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    Function.Surjective
      (MulAut.mapQuotient (Subgroup.center (SchulteAutGroup p n a aInv j k))) := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  intro φ
  have hpos : 0 < Nat.card (AutLift Z φ) := by
    rw [card_autLift_center_schulteAutGroup p n hp hp_odd hn a aInv j k ha haInv hjk]
    exact pow_pos hp.pos _
  have : Nonempty (AutLift Z φ) := Nat.card_pos_iff.mp hpos |>.1
  obtain ⟨⟨ψ, hψ⟩⟩ := this
  refine ⟨ψ, MulEquiv.ext fun q ↦ ?_⟩
  rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
  rw [MulAut.mapQuotient_mk]
  exact hψ g

end LiftsAndSurjectivityOfMapQuotient

section SwapAutomorphismAndMainTheorem

/-- The swap generator tuple $(\overline{x}_2^{a^{-1}}, \overline{x}_1^a, \overline{x}_3^{-1})$
in $A / Z(A)$. -/
def schulteQuotSwapTuple (p n : ℕ) (a aInv j k : ℤ) :
    Fin 3 →
      (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) :=
  ![((schulteX2 p n a aInv j k ^ aInv : SchulteAutGroup p n a aInv j k) :
      SchulteAutGroup p n a aInv j k ⧸ Subgroup.center (SchulteAutGroup p n a aInv j k)),
    ((schulteX1 p n a aInv j k ^ a : SchulteAutGroup p n a aInv j k) :
      SchulteAutGroup p n a aInv j k ⧸ Subgroup.center (SchulteAutGroup p n a aInv j k)),
    (((schulteX3 p n a aInv j k)⁻¹ : SchulteAutGroup p n a aInv j k) :
      SchulteAutGroup p n a aInv j k ⧸ Subgroup.center (SchulteAutGroup p n a aInv j k))]

/-- Definitional unfolding of `schulteQuotSwapTuple`. -/
theorem schulteQuotSwapTuple_def (p n : ℕ) (a aInv j k : ℤ) :
    schulteQuotSwapTuple p n a aInv j k =
      ![((schulteX2 p n a aInv j k ^ aInv : SchulteAutGroup p n a aInv j k) :
          SchulteAutGroup p n a aInv j k ⧸ Subgroup.center (SchulteAutGroup p n a aInv j k)),
        ((schulteX1 p n a aInv j k ^ a : SchulteAutGroup p n a aInv j k) :
          SchulteAutGroup p n a aInv j k ⧸ Subgroup.center (SchulteAutGroup p n a aInv j k)),
        (((schulteX3 p n a aInv j k)⁻¹ : SchulteAutGroup p n a aInv j k) :
          SchulteAutGroup p n a aInv j k ⧸ Subgroup.center (SchulteAutGroup p n a aInv j k))] := by
  rfl

/-- First entry of `schulteQuotSwapTuple`. -/
@[simp, grind =]
theorem schulteQuotSwapTuple_zero (p n : ℕ) (a aInv j k : ℤ) :
    schulteQuotSwapTuple p n a aInv j k 0 =
      ((schulteX2 p n a aInv j k ^ aInv : SchulteAutGroup p n a aInv j k) :
        SchulteAutGroup p n a aInv j k ⧸ Subgroup.center (SchulteAutGroup p n a aInv j k)) := by
  rfl

/-- Second entry of `schulteQuotSwapTuple`. -/
@[simp, grind =]
theorem schulteQuotSwapTuple_one (p n : ℕ) (a aInv j k : ℤ) :
    schulteQuotSwapTuple p n a aInv j k 1 =
      ((schulteX1 p n a aInv j k ^ a : SchulteAutGroup p n a aInv j k) :
        SchulteAutGroup p n a aInv j k ⧸ Subgroup.center (SchulteAutGroup p n a aInv j k)) := by
  rfl

/-- Third entry of `schulteQuotSwapTuple`. -/
@[simp, grind =]
theorem schulteQuotSwapTuple_two (p n : ℕ) (a aInv j k : ℤ) :
    schulteQuotSwapTuple p n a aInv j k 2 =
      (((schulteX3 p n a aInv j k)⁻¹ : SchulteAutGroup p n a aInv j k) :
        SchulteAutGroup p n a aInv j k ⧸ Subgroup.center (SchulteAutGroup p n a aInv j k)) := by
  rfl

private lemma zpow_mul_inv_eq_self_of_pow_prime {G : Type*} [Group G] {p : ℕ} {u : G}
    (hu : u ^ p = 1) {a b : ℤ} (hab : (a : ZMod p) * (b : ZMod p) = 1) :
    u ^ (a * b) = u := by
  have hdvd : (p : ℤ) ∣ a * b - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hab, sub_self]
  rcases hdvd with ⟨q, hq⟩
  have hab_eq : a * b = 1 + (p : ℤ) * q := by omega
  rw [hab_eq, zpow_add, zpow_one, zpow_mul, zpow_natCast, hu, one_zpow, mul_one]

/-- The tuple `schulteQuotSwapTuple` satisfies all six relators of `schulteRels` in $A / Z(A)$. -/
theorem extendsToHom_schulteQuotSwapTuple (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    ExtendsToHom (schulteRels p n a aInv j k) (schulteQuotSwapTuple p n a aInv j k) := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let π : A →* A ⧸ Z := QuotientGroup.mk' Z
  let u₁ : A ⧸ Z := π (schulteX1 p n a aInv j k)
  let u₂ : A ⧸ Z := π (schulteX2 p n a aInv j k)
  let u₃ : A ⧸ Z := π (schulteX3 p n a aInv j k)
  have hu1_p : u₁ ^ p = 1 := by rw [← map_pow, schulteX1_pow, map_one]
  have hu2_p : u₂ ^ p = 1 := by rw [← map_pow, schulteX2_pow, map_one]
  have hz_mem : schulteZ p n a aInv j k ∈ Z :=
    schulteZ_mem_center p n hp hp_odd hn a aInv j k ha haInv hjk
  have hu3_p1 : u₃ ^ (p - 1) = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (schulteZ p n a aInv j k)).mpr hz_mem
  have hu3_w : ∀ s : ℤ, u₃ ^ (s * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3))) = 1 := fun s ↦ by
    have hexp : s * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) =
        ((p - 1 : ℕ) : ℤ) * (s * (p : ℤ) ^ (n - 3)) := by push_cast [hp.one_le]; ring
    rw [hexp, zpow_mul, zpow_natCast, hu3_p1, one_zpow]
  have hconj1' : u₃ * u₁ ^ a * u₃⁻¹ = u₁ := by
    have h4 := congrArg π (schulteX3_inv_mul_X1_mul_X3 p n a aInv j k)
    simp only [map_mul, map_inv, map_zpow] at h4
    change u₃⁻¹ * u₁ * u₃ = u₁ ^ a * u₃ ^ (-(j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) at h4
    rw [← neg_mul, hu3_w (-j), mul_one] at h4
    rw [← h4]
    group
  have hconj2' : u₃ * u₂ ^ aInv * u₃⁻¹ = u₂ := by
    have h5 := congrArg π (schulteX3_inv_mul_X2_mul_X3 p n a aInv j k)
    simp only [map_mul, map_inv, map_zpow] at h5
    change u₃⁻¹ * u₂ * u₃ = u₂ ^ aInv * u₃ ^ (-(k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) at h5
    rw [← neg_mul, hu3_w (-k), mul_one] at h5
    rw [← h5]
    group
  have hcm12 : Commute u₁ u₂ := by
    have h6 := congrArg π (schulte_comm_X1_X2 p n hp.one_le a aInv j k)
    have hz0_mem : schulteZ p n a aInv j k ^ (p ^ (n - 3)) ∈ Z :=
      Subgroup.pow_mem Z hz_mem (p ^ (n - 3))
    have hz0_1 : π (schulteZ p n a aInv j k ^ (p ^ (n - 3))) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hz0_mem
    rw [hz0_1] at h6
    simp only [map_mul, map_inv] at h6
    change u₁⁻¹ * u₂⁻¹ * u₁ * u₂ = 1 at h6
    change u₁ * u₂ = u₂ * u₁
    calc
      u₁ * u₂ = u₂ * u₁ * (u₁⁻¹ * u₂⁻¹ * u₁ * u₂) := by group
      _ = u₂ * u₁ := by rw [h6, mul_one]
  have htuple : schulteQuotSwapTuple p n a aInv j k =
      fun i : Fin 3 ↦ if i = 0 then u₂ ^ aInv else if i = 1 then u₁ ^ a else u₃⁻¹ := by
    ext i
    fin_cases i
    · change π (schulteX2 p n a aInv j k ^ aInv) = u₂ ^ aInv
      exact map_zpow π _ aInv
    · change π (schulteX1 p n a aInv j k ^ a) = u₁ ^ a
      exact map_zpow π _ a
    · change π ((schulteX3 p n a aInv j k)⁻¹) = u₃⁻¹
      exact map_inv π _
  rw [extendsToHom_iff, htuple]
  intro r
  refine schulte_lift_eq_one p n a aInv j k (u₂ ^ aInv) (u₁ ^ a) u₃⁻¹ ?_ ?_ ?_ ?_ ?_ ?_
    (schulteRels p n a aInv j k r) (Set.mem_range_self r)
  · rw [← zpow_natCast, ← zpow_mul, mul_comm aInv, zpow_mul, zpow_natCast, hu2_p, one_zpow]
  · rw [← zpow_natCast, ← zpow_mul, mul_comm a, zpow_mul, zpow_natCast, hu1_p, one_zpow]
  · rw [inv_pow, pow_mul, hu3_p1, one_pow, inv_one]
  · have hw_inv : (u₃⁻¹) ^ (-(j * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) = 1 := by
      rw [inv_zpow, ← neg_mul, hu3_w (-j), inv_one]
    have hba : (aInv : ZMod p) * (a : ZMod p) = 1 := mul_comm (aInv : ZMod p) _ ▸ haInv
    rw [hw_inv, mul_one, inv_inv, hconj2', ← zpow_mul,
      zpow_mul_inv_eq_self_of_pow_prime hu2_p hba]
  · have hw_inv : (u₃⁻¹) ^ (-(k * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)))) = 1 := by
      rw [inv_zpow, ← neg_mul, hu3_w (-k), inv_one]
    rw [hw_inv, mul_one, inv_inv, hconj1', ← zpow_mul,
      zpow_mul_inv_eq_self_of_pow_prime hu1_p haInv]
  · have hw_inv : (u₃⁻¹) ^ (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) = 1 := by
      rw [inv_zpow, show (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) =
        1 * (((p : ℤ) - 1) * (p : ℤ) ^ (n - 3)) by ring, hu3_w 1, inv_one]
    have hcm_pow : Commute (u₂ ^ aInv) (u₁ ^ a) := (hcm12.symm.zpow_left aInv).zpow_right a
    rw [hw_inv, show (u₂ ^ aInv)⁻¹ * (u₁ ^ a)⁻¹ * u₂ ^ aInv * u₁ ^ a =
      (u₂ ^ aInv)⁻¹ * ((u₁ ^ a)⁻¹ * u₂ ^ aInv) * u₁ ^ a by group,
      hcm_pow.symm.inv_left.eq]
    group

/-- The entries of `schulteQuotSwapTuple` generate the entire quotient $A / Z(A)$. -/
theorem closure_range_schulteQuotSwapTuple_eq_top (p n : ℕ) (a aInv j k : ℤ)
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1) :
    Subgroup.closure (Set.range (schulteQuotSwapTuple p n a aInv j k)) = ⊤ := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let C := Subgroup.closure (Set.range (schulteQuotSwapTuple p n a aInv j k))
  let π : A →* A ⧸ Z := QuotientGroup.mk' Z
  have hu1_p : (π (schulteX1 p n a aInv j k)) ^ p = 1 := by
    rw [← map_pow, schulteX1_pow, map_one]
  have hu2_p : (π (schulteX2 p n a aInv j k)) ^ p = 1 := by
    rw [← map_pow, schulteX2_pow, map_one]
  have hba : (aInv : ZMod p) * (a : ZMod p) = 1 := mul_comm (aInv : ZMod p) _ ▸ haInv
  have hx1_C : π (schulteX1 p n a aInv j k) ∈ C := by
    have h1 : (π (schulteX1 p n a aInv j k)) ^ a ∈ C := by
      rw [← map_zpow]
      exact Subgroup.subset_closure ⟨1, rfl⟩
    have h2 := Subgroup.zpow_mem C h1 aInv
    rwa [← zpow_mul, zpow_mul_inv_eq_self_of_pow_prime hu1_p haInv] at h2
  have hx2_C : π (schulteX2 p n a aInv j k) ∈ C := by
    have h1 : (π (schulteX2 p n a aInv j k)) ^ aInv ∈ C := by
      rw [← map_zpow]
      exact Subgroup.subset_closure ⟨0, rfl⟩
    have h2 := Subgroup.zpow_mem C h1 a
    rwa [← zpow_mul, zpow_mul_inv_eq_self_of_pow_prime hu2_p hba] at h2
  have hx3_C : π (schulteX3 p n a aInv j k) ∈ C := by
    have h1 : (π (schulteX3 p n a aInv j k))⁻¹ ∈ C := by
      rw [← map_inv]
      exact Subgroup.subset_closure ⟨2, rfl⟩
    simpa using Subgroup.inv_mem C h1
  let ρ : FreeGroup (Fin 3) →* A ⧸ Z :=
    π.comp (PresentedGroup.mk (Set.range (schulteRels p n a aInv j k)))
  have hword : ∀ w : FreeGroup (Fin 3), ρ w ∈ C := fun w ↦ by
    induction w using FreeGroup.induction_on with
    | one => rw [map_one]; exact C.one_mem
    | of i => fin_cases i <;> assumption
    | inv_of i => rw [map_inv]; refine C.inv_mem ?_; fin_cases i <;> assumption
    | mul _ _ ih₁ ih₂ => rw [map_mul]; exact C.mul_mem ih₁ ih₂
  rw [eq_top_iff]
  rintro q _
  rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
  rcases QuotientGroup.mk_surjective g with ⟨w, rfl⟩
  exact hword w

private def schulteQuotSwapHom (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)) →*
      (SchulteAutGroup p n a aInv j k ⧸
        Subgroup.center (SchulteAutGroup p n a aInv j k)) :=
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let f : A →* A ⧸ Z :=
    extendHom (schulteRels p n a aInv j k) (schulteQuotSwapTuple p n a aInv j k)
      (extendsToHom_schulteQuotSwapTuple p n hp hp_odd hn a aInv j k ha haInv hjk)
  QuotientGroup.lift Z f (by
    intro g hg
    dsimp only [Z, A] at hg
    rw [center_schulteAutGroup_eq_zpowers p n hp hp_odd hn a aInv j k ha haInv hjk,
      schulteZSubgroup_def] at hg
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [MonoidHom.mem_ker, map_zpow]
    change (f (schulteX3 p n a aInv j k ^ (p - 1))) ^ m = 1
    rw [map_pow]
    have hf3 : f (schulteX3 p n a aInv j k) =
        (((schulteX3 p n a aInv j k)⁻¹ : A) : A ⧸ Z) :=
      extendHom_of _ _ _ 2
    have hz_mem : schulteZ p n a aInv j k ∈ Z :=
      schulteZ_mem_center p n hp hp_odd hn a aInv j k ha haInv hjk
    have hz1 : ((schulteZ p n a aInv j k : A) : A ⧸ Z) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hz_mem
    rw [hf3, QuotientGroup.mk_inv, inv_pow, ← QuotientGroup.mk_pow]
    change ((schulteZ p n a aInv j k : A) : A ⧸ Z)⁻¹ ^ m = 1
    rw [hz1, inv_one, one_zpow])

private lemma schulteQuotSwapHom_comp_self (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    (schulteQuotSwapHom p n hp hp_odd hn a aInv j k ha haInv hjk).comp
      (schulteQuotSwapHom p n hp hp_odd hn a aInv j k ha haInv hjk) =
      MonoidHom.id _ := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let π : A →* A ⧸ Z := QuotientGroup.mk' Z
  let f := schulteQuotSwapHom p n hp hp_odd hn a aInv j k ha haInv hjk
  have hf1 : f (π (schulteX1 p n a aInv j k)) = (π (schulteX2 p n a aInv j k)) ^ aInv := by
    rw [← map_zpow]
    exact extendHom_of (schulteRels p n a aInv j k) (schulteQuotSwapTuple p n a aInv j k)
      (extendsToHom_schulteQuotSwapTuple p n hp hp_odd hn a aInv j k ha haInv hjk) 0
  have hf2 : f (π (schulteX2 p n a aInv j k)) = (π (schulteX1 p n a aInv j k)) ^ a := by
    rw [← map_zpow]
    exact extendHom_of (schulteRels p n a aInv j k) (schulteQuotSwapTuple p n a aInv j k)
      (extendsToHom_schulteQuotSwapTuple p n hp hp_odd hn a aInv j k ha haInv hjk) 1
  have hf3 : f (π (schulteX3 p n a aInv j k)) = (π (schulteX3 p n a aInv j k))⁻¹ := by
    rw [← map_inv]
    exact extendHom_of (schulteRels p n a aInv j k) (schulteQuotSwapTuple p n a aInv j k)
      (extendsToHom_schulteQuotSwapTuple p n hp hp_odd hn a aInv j k ha haInv hjk) 2
  have hu1_p : (π (schulteX1 p n a aInv j k)) ^ p = 1 := by
    rw [← map_pow, schulteX1_pow, map_one]
  have hu2_p : (π (schulteX2 p n a aInv j k)) ^ p = 1 := by
    rw [← map_pow, schulteX2_pow, map_one]
  have hba : (aInv : ZMod p) * (a : ZMod p) = 1 := mul_comm (aInv : ZMod p) _ ▸ haInv
  have hcomp_π : (f.comp f).comp π = π := by
    refine PresentedGroup.ext fun i ↦ ?_
    fin_cases i
    · change f (f (π (schulteX1 p n a aInv j k))) = π (schulteX1 p n a aInv j k)
      rw [hf1, map_zpow, hf2, ← zpow_mul, mul_comm a,
        zpow_mul_inv_eq_self_of_pow_prime hu1_p hba]
    · change f (f (π (schulteX2 p n a aInv j k))) = π (schulteX2 p n a aInv j k)
      rw [hf2, map_zpow, hf1, ← zpow_mul, mul_comm aInv,
        zpow_mul_inv_eq_self_of_pow_prime hu2_p haInv]
    · change f (f (π (schulteX3 p n a aInv j k))) = π (schulteX3 p n a aInv j k)
      rw [hf3, map_inv, hf3, inv_inv]
  ext q
  exact DFunLike.congr_fun hcomp_π q

/-- Explicit involutive automorphism of $A / Z(A)$ mapping $\overline{x}_1 \mapsto
\overline{x}_2^{a^{-1}}$, $\overline{x}_2 \mapsto \overline{x}_1^a$, and
$\overline{x}_3 \mapsto \overline{x}_3^{-1}$. -/
def schulteQuotSwapAut (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    MulAut (SchulteAutGroup p n a aInv j k ⧸
      Subgroup.center (SchulteAutGroup p n a aInv j k)) :=
  let f := schulteQuotSwapHom p n hp hp_odd hn a aInv j k ha haInv hjk
  have hinv := schulteQuotSwapHom_comp_self p n hp hp_odd hn a aInv j k ha haInv hjk
  { toFun := f
    invFun := f
    left_inv := fun q ↦ DFunLike.congr_fun hinv q
    right_inv := fun q ↦ DFunLike.congr_fun hinv q
    map_mul' := map_mul f }

/-- Action of `schulteQuotSwapAut` on the coset of $x_1$. -/
@[simp, grind =]
theorem schulteQuotSwapAut_mk_X1 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    schulteQuotSwapAut p n hp hp_odd hn a aInv j k ha haInv hjk
        (schulteX1 p n a aInv j k :
          SchulteAutGroup p n a aInv j k ⧸
            Subgroup.center (SchulteAutGroup p n a aInv j k)) =
      ((schulteX2 p n a aInv j k ^ aInv : SchulteAutGroup p n a aInv j k) :
        SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)) := by
  exact extendHom_of (schulteRels p n a aInv j k) (schulteQuotSwapTuple p n a aInv j k)
    (extendsToHom_schulteQuotSwapTuple p n hp hp_odd hn a aInv j k ha haInv hjk) 0

/-- Action of `schulteQuotSwapAut` on the coset of $x_2$. -/
@[simp, grind =]
theorem schulteQuotSwapAut_mk_X2 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    schulteQuotSwapAut p n hp hp_odd hn a aInv j k ha haInv hjk
        (schulteX2 p n a aInv j k :
          SchulteAutGroup p n a aInv j k ⧸
            Subgroup.center (SchulteAutGroup p n a aInv j k)) =
      ((schulteX1 p n a aInv j k ^ a : SchulteAutGroup p n a aInv j k) :
        SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)) := by
  exact extendHom_of (schulteRels p n a aInv j k) (schulteQuotSwapTuple p n a aInv j k)
    (extendsToHom_schulteQuotSwapTuple p n hp hp_odd hn a aInv j k ha haInv hjk) 1

/-- Action of `schulteQuotSwapAut` on the coset of $x_3$. -/
@[simp, grind =]
theorem schulteQuotSwapAut_mk_X3 (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hn : 3 ≤ n)
    (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    schulteQuotSwapAut p n hp hp_odd hn a aInv j k ha haInv hjk
        (schulteX3 p n a aInv j k :
          SchulteAutGroup p n a aInv j k ⧸
            Subgroup.center (SchulteAutGroup p n a aInv j k)) =
      (((schulteX3 p n a aInv j k)⁻¹ : SchulteAutGroup p n a aInv j k) :
        SchulteAutGroup p n a aInv j k ⧸
          Subgroup.center (SchulteAutGroup p n a aInv j k)) := by
  exact extendHom_of (schulteRels p n a aInv j k) (schulteQuotSwapTuple p n a aInv j k)
    (extendsToHom_schulteQuotSwapTuple p n hp hp_odd hn a aInv j k ha haInv hjk) 2

private lemma schulteQuotSwapAut_X1_not_mem_innQuot (p n : ℕ) (hp : Nat.Prime p)
    (hp_odd : p ≠ 2) (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    schulteQuotSwapAut p n hp hp_odd hn a aInv j k ha haInv hjk
        (schulteX1 p n a aInv j k :
          SchulteAutGroup p n a aInv j k ⧸
            Subgroup.center (SchulteAutGroup p n a aInv j k)) ∉
      (schulteInnSubgroup p n a aInv j k).map
        (QuotientGroup.mk' (Subgroup.center (SchulteAutGroup p n a aInv j k))) := by
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let π : A →* A ⧸ Z := QuotientGroup.mk' Z
  let I := schulteInnSubgroup p n a aInv j k
  let eQ := quotCenterEquivModel p n hp hp_odd hn a aInv j k ha haInv hjk
  have hz0_Z : schulteX3 p n a aInv j k ^ ((p - 1) * p ^ (n - 3)) ∈ Z := by
    rw [pow_mul]
    exact Subgroup.pow_mem Z
      (schulteZ_mem_center p n hp hp_odd hn a aInv j k ha haInv hjk) (p ^ (n - 3))
  have hI_le : I.map π ≤ Subgroup.zpowers (π (schulteX1 p n a aInv j k)) := by
    dsimp only [I]
    rw [schulteInnSubgroup_def, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg, rfl⟩
    rcases Set.mem_insert_iff.mp hg with rfl | hg2
    · exact Subgroup.mem_zpowers _
    · rw [Set.mem_singleton_iff.mp hg2,
        show π (schulteX3 p n a aInv j k ^ ((p - 1) * p ^ (n - 3))) = 1 from
          (QuotientGroup.eq_one_iff _).mpr hz0_Z]
      exact Subgroup.one_mem _
  intro hmem
  have hpow := Subgroup.zpow_mem _ (hI_le hmem) a
  rw [schulteQuotSwapAut_mk_X1, ← QuotientGroup.mk_zpow, ← zpow_mul] at hpow
  have hx2_eq : schulteX2 p n a aInv j k ^ (aInv * a) = schulteX2 p n a aInv j k :=
    zpow_mul_inv_eq_self_of_pow_prime (schulteX2_pow p n a aInv j k)
      (mul_comm (aInv : ZMod p) _ ▸ haInv)
  rw [hx2_eq] at hpow
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hpow
  have heQ := congrArg eQ hm.symm
  dsimp only [eQ, π] at heQ
  rw [QuotientGroup.mk'_apply,
    quotCenterEquivModel_mk_X2 p n hp hp_odd hn a aInv j k ha haInv hjk, map_zpow,
    quotCenterEquivModel_mk_X1 p n hp hp_odd hn a aInv j k ha haInv hjk,
    ← map_zpow] at heQ
  have hcoord := congrArg (fun s ↦ (Multiplicative.toAdd s.left).2) heQ
  simp only [SemidirectProduct.left_inl, toAdd_zpow, toAdd_ofAdd, Prod.smul_snd,
    zsmul_zero] at hcoord
  exact one_ne_zero (α := ZMod p) hcoord

/-- The quotient image $IZ / Z$ of `schulteInnSubgroup` is not characteristic in $A / Z(A)$. -/
theorem not_characteristic_schulteInnQuot (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    ¬ ((schulteInnSubgroup p n a aInv j k).map
        (QuotientGroup.mk'
          (Subgroup.center (SchulteAutGroup p n a aInv j k)))).Characteristic := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let π : A →* A ⧸ Z := QuotientGroup.mk' Z
  let IQ := (schulteInnSubgroup p n a aInv j k).map π
  let φ := schulteQuotSwapAut p n hp hp_odd hn a aInv j k ha haInv hjk
  have hx1_I : schulteX1 p n a aInv j k ∈ schulteInnSubgroup p n a aInv j k := by
    rw [schulteInnSubgroup_def]
    exact Subgroup.subset_closure (Or.inl rfl)
  intro hchar
  have hmap := Subgroup.characteristic_iff_map_eq.mp hchar φ
  have hx1_IQ : (schulteX1 p n a aInv j k : A ⧸ Z) ∈ IQ :=
    ⟨schulteX1 p n a aInv j k, hx1_I, rfl⟩
  have hφ_mem : φ (schulteX1 p n a aInv j k : A ⧸ Z) ∈ IQ := by
    dsimp only [IQ, π, Z, A]
    rw [← hmap]
    exact ⟨_, hx1_IQ, rfl⟩
  exact schulteQuotSwapAut_X1_not_mem_innQuot p n hp hp_odd hn a aInv j k ha haInv hjk hφ_mem

/-- The product subgroup $IZ = I \sqcup Z(A)$ is not characteristic in `SchulteAutGroup`. -/
theorem not_characteristic_schulteInnSupCenter (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    ¬ (schulteInnSubgroup p n a aInv j k ⊔
        Subgroup.center (SchulteAutGroup p n a aInv j k)).Characteristic := by
  let A := SchulteAutGroup p n a aInv j k
  let Z := Subgroup.center A
  let I := schulteInnSubgroup p n a aInv j k
  let π : A →* A ⧸ Z := QuotientGroup.mk' Z
  let φ := schulteQuotSwapAut p n hp hp_odd hn a aInv j k ha haInv hjk
  have hx1_I : schulteX1 p n a aInv j k ∈ I := by
    dsimp only [I]
    rw [schulteInnSubgroup_def]
    exact Subgroup.subset_closure (Or.inl rfl)
  intro hchar
  obtain ⟨ψ, hψ⟩ :=
    mapQuotient_center_schulteAutGroup_surjective p n hp hp_odd hn a aInv j k ha haInv hjk φ
  have hmap := Subgroup.characteristic_iff_map_eq.mp hchar ψ
  have hx1_IZ : schulteX1 p n a aInv j k ∈ I ⊔ Z :=
    Subgroup.mem_sup_left hx1_I
  have hψ_x1 : ψ (schulteX1 p n a aInv j k) ∈ I ⊔ Z := by
    rw [← hmap]
    exact ⟨_, hx1_IZ, rfl⟩
  have hπ_mem : π (ψ (schulteX1 p n a aInv j k)) ∈ (I ⊔ Z).map π :=
    ⟨_, hψ_x1, rfl⟩
  have hZ_bot : Z.map π = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨z, hz, rfl⟩
    exact (QuotientGroup.eq_one_iff z).mpr hz
  rw [Subgroup.map_sup, hZ_bot, sup_bot_eq] at hπ_mem
  have hπ_eq : π (ψ (schulteX1 p n a aInv j k)) = φ (schulteX1 p n a aInv j k : A ⧸ Z) := by
    change ((ψ (schulteX1 p n a aInv j k) : A) : A ⧸ Z) = _
    rw [← MulAut.mapQuotient_mk Z ψ, hψ]
  rw [hπ_eq] at hπ_mem
  exact schulteQuotSwapAut_X1_not_mem_innQuot p n hp hp_odd hn a aInv j k ha haInv hjk hπ_mem

/-- The inner-automorphism model subgroup $I = \langle x_1, x_3^{(p-1)p^{n-3}} \rangle$ is not
characteristic in `SchulteAutGroup`. -/
theorem not_characteristic_schulteInnSubgroup (p n : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hn : 3 ≤ n) (a aInv j k : ℤ)
    (ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)))
    (haInv : (a : ZMod p) * (aInv : ZMod p) = 1)
    (hjk : (j : ZMod p) = 0 ∨ (k : ZMod p) = 0) :
    ¬ (schulteInnSubgroup p n a aInv j k).Characteristic := by
  intro hchar
  exact not_characteristic_schulteInnSupCenter p n hp hp_odd hn a aInv j k ha haInv hjk
    Subgroup.characteristic_sup

private lemma characteristic_of_map_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {H : Subgroup G₁} (hchar : (H.map e.toMonoidHom).Characteristic) :
    H.Characteristic := by
  refine Subgroup.characteristic_iff_map_eq.mpr fun α ↦ ?_
  let β : G₂ ≃* G₂ := (e.symm.trans α).trans e
  have hβ := Subgroup.characteristic_iff_map_eq.mp hchar β
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hmem : β (e y) ∈ (H.map e.toMonoidHom).map β.toMonoidHom :=
      ⟨e y, ⟨y, hy, rfl⟩, rfl⟩
    rw [hβ] at hmem
    obtain ⟨w, hw, hwe⟩ := hmem
    have hαy : β (e y) = e (α y) := by simp [β]
    rw [hαy] at hwe
    exact (e.injective hwe) ▸ hw
  · intro hx
    have hmem : e x ∈ (H.map e.toMonoidHom).map β.toMonoidHom := by
      rw [hβ]
      exact ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hye⟩ := hmem
    change β (e y) = e x at hye
    have hαy : β (e y) = e (α y) := by simp [β]
    rw [hαy] at hye
    exact ⟨y, hy, e.injective hye⟩

/-- For every odd prime $p$ and integer $n \ge 3$, the inner automorphism subgroup
$\mathrm{Inn}(G)$ of the metacyclic $p$-group $G$ of order $p^n$ is not characteristic in
$\mathrm{Aut}(G)$. -/
theorem not_characteristic_innerAut_metacyclicGroup (p n : ℕ) (hp : Nat.Prime p)
    (hp_odd : p ≠ 2) (hn : 3 ≤ n) :
    ¬ (MulAut.innerAut (MetacyclicGroup p n)).Characteristic := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcyc : IsCyclic (ZMod (p ^ (n - 1)))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp hp_odd (n - 1)
  obtain ⟨u, hu_ord⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hcard_u : Nat.card (ZMod (p ^ (n - 1)))ˣ = p ^ (n - 2) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega : 0 < n - 1),
      show n - 1 - 1 = n - 2 by omega]
  rw [hcard_u] at hu_ord
  let a : ℤ := ((u : ZMod (p ^ (n - 1))).val : ℤ)
  have ha_cast : (a : ZMod (p ^ (n - 1))) = (u : ZMod (p ^ (n - 1))) := by
    dsimp only [a]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have ha : IsPrimitiveRoot (a : ZMod (p ^ (n - 1))) (p ^ (n - 2) * (p - 1)) := by
    rw [ha_cast, IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
    exact hu_ord
  obtain ⟨hord_ap, _⟩ := orderOf_zmod_prime_of_primitiveRoot p n hp hp_odd hn a ha
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, orderOf_zero] at hord_ap
    have := hp.two_le
    omega
  let aInv : ℤ := (((a : ZMod p)⁻¹).val : ℤ)
  have haInv_cast : (aInv : ZMod p) = (a : ZMod p)⁻¹ := by
    conv_lhs =>
      rw [show aInv = (((a : ZMod p)⁻¹.val : ℕ) : ℤ) from rfl,
        Int.cast_natCast, ZMod.natCast_zmod_val]
  have haInv : (a : ZMod p) * (aInv : ZMod p) = 1 := by
    rw [haInv_cast]
    exact mul_inv_cancel₀ ha0
  have hj : ((0 : ℤ) : ZMod p) = 0 := Int.cast_zero
  let eIso := schulteAutEquivMulAut p n hp hp_odd hn a aInv 0 0 ha haInv (Or.inl hj)
  have hmap_inn := map_schulteInnSubgroup_eq_innerAut p n hp hp_odd hn a aInv 0 0 ha haInv hj
  intro hchar
  rw [← hmap_inn] at hchar
  exact not_characteristic_schulteInnSubgroup p n hp hp_odd hn a aInv 0 0 ha haInv (Or.inl hj)
    (characteristic_of_map_mulEquiv eIso hchar)

end SwapAutomorphismAndMainTheorem

end

end Papers.arxiv_1304_4632
