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

public import PaperLib.GroupTheory.Quotient.Hopfian
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_1304_4632.HomomorphicLifts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 2 (Part 1): Automorphic Lifts in the Cyclic and Squarefree Cases

This module formalizes the first part of Section 2 ("Automorphic Lifts", lines 375–516) of
Ben Kane and Andrew Shallue's preprint *Lifting Automorphisms of Quotients by Central Subgroups*
(`arXiv:1304.4632v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Given a group $G$ and a central subgroup $N \trianglelefteq G$, we characterize when
homomorphic lifts $\psi \in \mathrm{Lift}(N, \varphi)$ of a quotient automorphism
$\varphi \in \mathrm{Aut}(G/N)$ are automorphisms of $G$, prove kernel splitting when $\#N$ is
finite and squarefree, and establish matrix characterizations when $N = \langle z \rangle$ is
cyclic and central. The non-cyclic internal direct product generalization (repaired Corollary 2
and concluding remark, lines 517–556) is formalized in
`Papers.arxiv_1304_4632.AutomorphicDirectProduct`.

## Main declarations

- `Papers.arxiv_1304_4632.surjective_injective_of_isMulCommutative_fg`,
  `Papers.arxiv_1304_4632.isHopfian_of_isMulCommutative_fg`: every surjective endomorphism of a
  finitely generated abelian group is injective (Hopficity).
- `Papers.arxiv_1304_4632.Lift.ker_le`, `Papers.arxiv_1304_4632.Lift.surjective_iff_map_eq`,
  `Papers.arxiv_1304_4632.lift_bijective_iff_map_eq`,
  `Papers.arxiv_1304_4632.exists_autLift_iff_map_eq`,
  `Papers.arxiv_1304_4632.lift_bijective_iff_zpowers_eq`,
  `Papers.arxiv_1304_4632.lift_bijective_iff_orderOf_eq`: a homomorphic lift $\psi$ of
  $\varphi \in \mathrm{Aut}(G/N)$ is an automorphism if and only if $\psi(N) = N$ (and in the
  cyclic case $N = \langle z \rangle$, iff $\langle \psi(z) \rangle = N$ or, when finite,
  $\mathrm{orderOf}(\psi(z)) = \#N$).
- `Papers.arxiv_1304_4632.nonempty_autLift_iff_nonempty_lift_of_squarefree`: when $N$ is finite,
  central, and $\#N$ is squarefree, $\varphi \in \mathrm{Aut}(G/N)$ admits an automorphic lift
  if and only if it admits a homomorphic lift.
- `Papers.arxiv_1304_4632.augExpMatrix`, `Papers.arxiv_1304_4632.augExpMatrixScaled`,
  `Papers.arxiv_1304_4632.autLiftEquivBijectiveLift`,
  `Papers.arxiv_1304_4632.autLiftEquivMatrixInt`,
  `Papers.arxiv_1304_4632.autLiftEquivMatrixFin`,
  `Papers.arxiv_1304_4632.autLiftEquivMatrixFin_forall_prime`,
  `Papers.arxiv_1304_4632.autLiftEquivMatrixPrimePow`: matrix characterizations of automorphic
  lifts when $N = \langle z \rangle$ is cyclic and central, in the infinite cyclic, general finite
  cyclic, and prime-power cyclic (repaired RHS) cases.
- `Papers.arxiv_1304_4632.thm4_rhs_factor_counterexample`,
  `Papers.arxiv_1304_4632.thm4_composite_order_counterexample`: explicit counterexamples on
  $C_4$ and $C_6$ to the unrepaired RHS and smallest-prime order criterion in Theorem 4.

## Source correspondence

Corresponds to Section 2 (`\section{Automorphic Lifts}`, lines 375–516) of
`main.tex`:

- Unlabeled Hopfian lemma (lines 381–387):
  `Papers.arxiv_1304_4632.surjective_injective_of_isMulCommutative_fg`,
  `Papers.arxiv_1304_4632.isHopfian_of_isMulCommutative_fg`.
- `\label{homtoaut}` (Lemma, lines 389–410):
  `Papers.arxiv_1304_4632.lift_bijective_iff_map_eq`,
  `Papers.arxiv_1304_4632.exists_autLift_iff_map_eq`,
  `Papers.arxiv_1304_4632.lift_bijective_iff_zpowers_eq`,
  `Papers.arxiv_1304_4632.lift_bijective_iff_orderOf_eq`.
- `\label{sqrfree}` (Theorem, lines 416–438):
  `Papers.arxiv_1304_4632.nonempty_autLift_iff_nonempty_lift_of_squarefree`.
- `\label{autmatrix}` (Theorem 4, lines 440–515, with finite-case repairs):
  `Papers.arxiv_1304_4632.autLiftEquivMatrixInt`,
  `Papers.arxiv_1304_4632.autLiftEquivMatrixFin`,
  `Papers.arxiv_1304_4632.autLiftEquivMatrixFin_forall_prime`,
  `Papers.arxiv_1304_4632.autLiftEquivMatrixPrimePow`.

## Formalization Notes

1. In Theorem 4 (`\label{autmatrix}`, lines 468 and 510 of `arXiv:1304.4632v1`), line 468 omits
   the factor `#N/p` on `w_{m+1}` in `w_{m+1}^{(k)} := w_{m+1} + k(#N/p)` while line 510 derives
   `-(#N/p)w_{m+1} + (#N/p) ∑ m_{m+1,j} v_j ≠ 0 (mod #N)`; `autLiftEquivMatrixPrimePow` uses the
   repaired RHS `(Nat.card N / p) * (wm1 + (k + 1))` and `thm4_rhs_factor_counterexample` refutes
   the literal line 468 RHS on $C_4$.
2. In Theorem 4 (lines 467 and 508 of `arXiv:1304.4632v1`), checking `ψ(z)^(#N/p) ≠ 1` for only
   the smallest prime `p ∣ #N` characterizes `orderOf (ψ z) = #N` for prime powers `#N = p^s`
   (`s ≥ 1`), not arbitrary finite cyclic `N` (`thm4_composite_order_counterexample` on $C_6$);
   `autLiftEquivMatrixFin` and `autLiftEquivMatrixFin_forall_prime` give the repaired general
   finite cyclic characterizations.
-/

namespace Papers.arxiv_1304_4632

open scoped Matrix

public section

section AbelianFGAndHopfian

private lemma surjective_injective_commGroup_fg {N : Type*} [CommGroup N] [Group.FG N]
    (ψ : N →* N) (hsurj : Function.Surjective ψ) : Function.Injective ψ := by
  have hfg : AddGroup.FG (Additive N) := GroupFG.iff_add_fg.mp ‹Group.FG N›
  have hfin : Module.Finite ℤ (Additive N) := Module.Finite.iff_addGroup_fg.mpr hfg
  let f : Additive N →ₗ[ℤ] Additive N := (MonoidHom.toAdditive ψ).toIntLinearMap
  have hf_surj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj (Additive.toMul y)
    exact ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩
  have hf_inj := IsNoetherian.injective_of_surjective_endomorphism f hf_surj
  intro a b hab
  exact Additive.ofMul.injective (hf_inj (congrArg Additive.ofMul hab))

/-- Every surjective group endomorphism of a finitely generated abelian group is injective. -/
theorem surjective_injective_of_isMulCommutative_fg {N : Type*} [Group N]
    [IsMulCommutative N] [Group.FG N] (ψ : N →* N) (hsurj : Function.Surjective ψ) :
    Function.Injective ψ := by
  let _ : CommGroup N := { ‹Group N› with mul_comm := mul_comm' }
  exact surjective_injective_commGroup_fg ψ hsurj

/-- Every finitely generated abelian group is Hopfian (proved as a theorem rather than an orphan
global instance on Mathlib typeclasses). -/
theorem isHopfian_of_isMulCommutative_fg (N : Type*) [Group N]
    [IsMulCommutative N] [Group.FG N] : Group.IsHopfian N :=
  ⟨fun _ hψ ↦ surjective_injective_of_isMulCommutative_fg _ hψ⟩

end AbelianFGAndHopfian

section HomToAut

variable {G : Type*} [Group G]

/-- The kernel of any homomorphic lift of $\varphi \in \mathrm{Aut}(G/N)$ is contained in $N$. -/
theorem Lift.ker_le (N : Subgroup G) [N.Normal] (φ : MulAut (G ⧸ N))
    (ψ : Lift N (φ : G ⧸ N →* G ⧸ N)) : (ψ : G →* G).ker ≤ N := by
  intro g hg
  have h1 : ((ψ : G →* G) g : G ⧸ N) = φ (g : G ⧸ N) := ψ.apply_mk_quot g
  have hq : φ (g : G ⧸ N) = 1 := by
    rw [← h1, MonoidHom.mem_ker.mp hg, QuotientGroup.mk_one]
  exact (QuotientGroup.eq_one_iff g).mp (φ.injective (hq.trans (map_one φ).symm))

/-- A homomorphic lift $\psi$ of $\varphi \in \mathrm{Aut}(G/N)$ is surjective if and only if
$\psi(N) = N$. -/
theorem Lift.surjective_iff_map_eq (N : Subgroup G) [N.Normal] (φ : MulAut (G ⧸ N))
    (ψ : Lift N (φ : G ⧸ N →* G ⧸ N)) :
    Function.Surjective (ψ : G →* G) ↔ N.map (ψ : G →* G) = N := by
  constructor
  · intro hsurj
    refine le_antisymm (fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ ψ.map_mem_of_mem hx) fun y hy ↦ ?_
    obtain ⟨g, rfl⟩ := hsurj y
    have h1 : ((ψ : G →* G) g : G ⧸ N) = φ (g : G ⧸ N) := ψ.apply_mk_quot g
    have hq : φ (g : G ⧸ N) = 1 := h1.symm.trans ((QuotientGroup.eq_one_iff _).mpr hy)
    exact ⟨g, (QuotientGroup.eq_one_iff g).mp (φ.injective (hq.trans (map_one φ).symm)), rfl⟩
  · intro hmap y
    obtain ⟨q, hq⟩ := φ.surjective (y : G ⧸ N)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hmem : ((ψ : G →* G) x)⁻¹ * y ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      have h1 : (((ψ : G →* G) x : G) : G ⧸ N) = φ (x : G ⧸ N) := ψ.apply_mk_quot x
      rw [h1, hq, inv_mul_cancel]
    have hmem' : ((ψ : G →* G) x)⁻¹ * y ∈ N.map (ψ : G →* G) := hmap.symm ▸ hmem
    obtain ⟨n, _, hn⟩ := hmem'
    exact ⟨x * n, by rw [map_mul, hn, mul_inv_cancel_left]⟩

/-- For a finitely generated abelian normal subgroup $N$, a homomorphic lift $\psi$ of
$\varphi \in \mathrm{Aut}(G/N)$ is bijective if and only if $\psi(N) = N$. -/
theorem lift_bijective_iff_map_eq (N : Subgroup G) [N.Normal] [IsMulCommutative N] [Group.FG N]
    (φ : MulAut (G ⧸ N)) (ψ : Lift N (φ : G ⧸ N →* G ⧸ N)) :
    Function.Bijective (ψ : G →* G) ↔ N.map (ψ : G →* G) = N := by
  refine ⟨fun hbij ↦ (Lift.surjective_iff_map_eq N φ ψ).mp hbij.2, fun hmap ↦ ?_⟩
  refine ⟨?_, (Lift.surjective_iff_map_eq N φ ψ).mpr hmap⟩
  let ψN : N →* N :=
    { toFun := fun x ↦ ⟨(ψ : G →* G) x.1, ψ.map_mem_of_mem x.2⟩
      map_one' := Subtype.ext (map_one (ψ : G →* G))
      map_mul' := fun x y ↦ Subtype.ext (map_mul (ψ : G →* G) x.1 y.1) }
  have hsurjN : Function.Surjective ψN := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ N.map (ψ : G →* G) := hmap.symm ▸ hy
    obtain ⟨x, hx, rfl⟩ := hy'
    exact ⟨⟨x, hx⟩, rfl⟩
  have hinjN := surjective_injective_of_isMulCommutative_fg ψN hsurjN
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  have h1 : ψN ⟨g, Lift.ker_le N φ ψ hg⟩ = ψN 1 :=
    Subtype.ext ((MonoidHom.mem_ker.mp hg).trans (map_one _).symm)
  exact congrArg Subtype.val (hinjN h1)

/-- Existence of an automorphic lift $\psi' \in \mathrm{AutLift}(N, \varphi)$ underlying a
homomorphic lift $\psi$ is equivalent to $\psi(N) = N$. -/
theorem exists_autLift_iff_map_eq (N : Subgroup G) [N.Normal] [IsMulCommutative N] [Group.FG N]
    (φ : MulAut (G ⧸ N)) (ψ : Lift N (φ : G ⧸ N →* G ⧸ N)) :
    (∃ ψ' : AutLift N φ, ψ'.toLift = ψ) ↔ N.map (ψ : G →* G) = N := by
  constructor
  · rintro ⟨ψ', rfl⟩
    exact (lift_bijective_iff_map_eq N φ ψ'.toLift).mp (ψ' : MulAut G).bijective
  · intro hmap
    have hbij := (lift_bijective_iff_map_eq N φ ψ).mpr hmap
    exact ⟨⟨MulEquiv.ofBijective (ψ : G →* G) hbij, fun g ↦ ψ.apply_mk_quot g⟩, by ext g; rfl⟩

private lemma isMulCommutative_and_fg_of_zpowers_eq {N : Subgroup G} {z : G}
    (hz : Subgroup.zpowers z = N) : IsMulCommutative N ∧ Group.FG N := by
  subst hz
  let _ : CommGroup (Subgroup.zpowers z) := IsCyclic.commGroup
  refine ⟨inferInstance, Group.fg_iff.mpr ⟨{⟨z, Subgroup.mem_zpowers z⟩}, ?_,
    Set.finite_singleton _⟩⟩
  rw [eq_top_iff]; rintro ⟨x, hx⟩ _
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hmem := Subgroup.zpow_mem (Subgroup.closure ({⟨z, Subgroup.mem_zpowers z⟩} :
    Set (Subgroup.zpowers z))) (Subgroup.subset_closure rfl) k
  rwa [show (⟨z ^ k, hx⟩ : Subgroup.zpowers z) =
    (⟨z, Subgroup.mem_zpowers z⟩ : Subgroup.zpowers z) ^ k from Subtype.ext (by simp)]

/-- When $N = \langle z \rangle$ is cyclic and normal, a homomorphic lift $\psi$ of
$\varphi \in \mathrm{Aut}(G/N)$ is bijective iff $\langle \psi(z) \rangle = N$. -/
theorem lift_bijective_iff_zpowers_eq (N : Subgroup G) [N.Normal] (z : G)
    (hz : Subgroup.zpowers z = N) (φ : MulAut (G ⧸ N))
    (ψ : Lift N (φ : G ⧸ N →* G ⧸ N)) :
    Function.Bijective (ψ : G →* G) ↔ Subgroup.zpowers ((ψ : G →* G) z) = N := by
  obtain ⟨hcomm, hfg⟩ := isMulCommutative_and_fg_of_zpowers_eq hz
  rw [lift_bijective_iff_map_eq N φ ψ]
  let f : G →* G := ψ
  change N.map f = N ↔ Subgroup.zpowers (f z) = N
  rw [← hz, MonoidHom.map_zpowers]

/-- When $N = \langle z \rangle$ is finite cyclic and normal, a homomorphic lift $\psi$ of
$\varphi \in \mathrm{Aut}(G/N)$ is bijective iff $\mathrm{orderOf}(\psi(z)) = \#N$. -/
theorem lift_bijective_iff_orderOf_eq (N : Subgroup G) [N.Normal] [Finite N] (z : G)
    (hz : Subgroup.zpowers z = N) (φ : MulAut (G ⧸ N))
    (ψ : Lift N (φ : G ⧸ N →* G ⧸ N)) :
    Function.Bijective (ψ : G →* G) ↔ orderOf ((ψ : G →* G) z) = Nat.card N := by
  rw [lift_bijective_iff_zpowers_eq N z hz φ ψ]
  refine ⟨fun h ↦ by rw [← Nat.card_zpowers ((ψ : G →* G) z), h], fun hord ↦ ?_⟩
  have hle : Subgroup.zpowers ((ψ : G →* G) z) ≤ N :=
    Subgroup.zpowers_le.mpr (ψ.map_mem_of_mem (hz ▸ Subgroup.mem_zpowers z))
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hord])

end HomToAut

section SquarefreeKernelSplitting

variable {G : Type*} [Group G]

/-- If $N$ is a finite central subgroup of $G$ of squarefree order, then
$\varphi \in \mathrm{Aut}(G/N)$ lifts to an automorphism of $G$ if and only if it lifts to an
endomorphism of $G$. -/
theorem nonempty_autLift_iff_nonempty_lift_of_squarefree (N : Subgroup G) [N.Normal]
    (hN_le : N ≤ Subgroup.center G) [Finite N] (hsq : Squarefree (Nat.card N))
    (φ : MulAut (G ⧸ N)) :
    Nonempty (AutLift N φ) ↔ Nonempty (Lift N (φ : G ⧸ N →* G ⧸ N)) := by
  refine ⟨fun ⟨ψ⟩ ↦ ⟨ψ.toLift⟩, fun ⟨ψ⟩ ↦ ?_⟩
  let f : G →* G := (ψ : G →* G)
  let K : Subgroup G := f.ker; let H : Subgroup G := f.range; let HN : Subgroup G := N.map f
  have hK_le : K ≤ N := Lift.ker_le N φ ψ
  have hHN_le : HN ≤ N := by rintro _ ⟨x, hx, rfl⟩; exact ψ.map_mem_of_mem hx
  let ψN : N →* HN :=
    { toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.1 y.1) }
  have hψN_surj : Function.Surjective ψN := by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let KN : Subgroup N := K.subgroupOf N
  have hker_eq : ψN.ker = KN := by
    ext x; simp [ψN, KN, K, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, f, Subtype.ext_iff]
  have hcard_KN : Nat.card KN = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_le).toEquiv
  have eQuot : N ⧸ ψN.ker ≃* HN :=
    ((QuotientGroup.quotientKerEquivRange ψN).trans
      (MulEquiv.subgroupCongr (MonoidHom.range_eq_top.mpr hψN_surj))).trans Subgroup.topEquiv
  have hcard_mul : Nat.card K * Nat.card HN = Nat.card N := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup ψN.ker
    rw [Nat.card_congr eQuot.toEquiv, hker_eq, hcard_KN, mul_comm] at h; exact h.symm
  have hcop : Nat.Coprime (Nat.card K) (Nat.card HN) :=
    Nat.coprime_iff_isRelPrime.mpr (IsRelPrime.of_squarefree_mul (hcard_mul ▸ hsq))
  have hdisj_KHN : Disjoint K HN := Subgroup.disjoint_of_coprime_natCard hcop
  have hdisj_sub : Disjoint KN (HN.subgroupOf N) := by
    rw [disjoint_iff]; ext ⟨x, hx⟩
    simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_bot, KN]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hinf : x ∈ K ⊓ HN := h
      rw [hdisj_KHN.eq_bot] at hinf; exact Subtype.ext hinf
    · have hx1 : x = 1 := congrArg Subtype.val h
      subst hx1; exact ⟨K.one_mem, HN.one_mem⟩
  have hcard_HN : Nat.card (HN.subgroupOf N) = Nat.card HN :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHN_le).toEquiv
  have hcomp_N : KN.IsComplement' (HN.subgroupOf N) :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj_sub (by
      have hcard_comp := Subgroup.isComplement'_of_coprime (H := KN) (K := HN.subgroupOf N)
        (by rw [hcard_KN, hcard_HN, hcard_mul]) (by rw [hcard_KN, hcard_HN]; exact hcop)
      exact Set.eq_univ_iff_forall.mpr fun x ↦ by
        obtain ⟨⟨k, h⟩, hkh⟩ := hcard_comp.2 x
        exact ⟨k.1, k.2, h.1, h.2, hkh⟩)
  have hN_mul : ∀ n ∈ N, ∃ k ∈ K, ∃ h ∈ HN, n = k * h := fun n hn ↦ by
    obtain ⟨⟨⟨k, hk⟩, ⟨h, hh⟩⟩, hkh⟩ := hcomp_N.2 ⟨n, hn⟩
    exact ⟨k, hk, h, hh, (congrArg Subtype.val hkh).symm⟩
  have hdisj_HK : Disjoint H K := by
    rw [disjoint_iff, eq_bot_iff]; rintro x ⟨⟨g, rfl⟩, hxK⟩
    have hgN : g ∈ N := by
      have h1 : (f g : G ⧸ N) = φ (g : G ⧸ N) := ψ.apply_mk_quot g
      have hq : φ (g : G ⧸ N) = 1 := h1.symm.trans ((QuotientGroup.eq_one_iff _).mpr (hK_le hxK))
      exact (QuotientGroup.eq_one_iff g).mp (φ.injective (hq.trans (map_one φ).symm))
    have hinf : f g ∈ K ⊓ HN := ⟨hxK, ⟨g, hgN, rfl⟩⟩
    rw [hdisj_KHN.eq_bot] at hinf; exact hinf
  have hcomp_G : H.IsComplement' K := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj_HK
      (Set.eq_univ_iff_forall.mpr fun g ↦ ?_)
    obtain ⟨q, hq⟩ := φ.surjective (g : G ⧸ N); obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hmem : (f x)⁻¹ * g ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      have h1 : (f x : G ⧸ N) = φ (x : G ⧸ N) := ψ.apply_mk_quot x
      rw [h1, hq, inv_mul_cancel]
    obtain ⟨k, hk, h, ⟨n, hn, rfl⟩, hmul⟩ := hN_mul _ hmem
    have hk_comm : Commute k (f n) := (Subgroup.mem_center_iff.mp (hN_le (hK_le hk)) _).symm
    refine ⟨f (x * n), ⟨x * n, rfl⟩, k, hk, ?_⟩
    calc f (x * n) * k = f x * (f n * k) := by rw [map_mul, mul_assoc]
      _ = f x * (k * f n) := by rw [hk_comm.eq]
      _ = f x * ((f x)⁻¹ * g) := by rw [← hmul]
      _ = g := mul_inv_cancel_left _ _
  let eHK : H × K ≃* G :=
    { toFun := fun hk ↦ hk.1.1 * hk.2.1
      invFun := hcomp_G.equiv
      left_inv := hcomp_G.equiv.right_inv
      right_inv := hcomp_G.equiv.left_inv
      map_mul' := fun a b ↦ by
        have hc : Commute a.2.1 b.1.1 :=
          (Subgroup.mem_center_iff.mp (hN_le (hK_le a.2.2)) b.1.1).symm
        calc (a.1.1 * b.1.1) * (a.2.1 * b.2.1) = a.1.1 * (b.1.1 * a.2.1) * b.2.1 := by
              simp only [mul_assoc]
          _ = a.1.1 * (a.2.1 * b.1.1) * b.2.1 := by rw [hc.symm.eq]
          _ = (a.1.1 * a.2.1) * (b.1.1 * b.2.1) := by simp only [mul_assoc] }
  let ψH : H →* H :=
    { toFun := fun h ↦ ⟨f h.1, ⟨h.1, rfl⟩⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b ↦ Subtype.ext (map_mul f a.1 b.1) }
  have hψH_inj : Function.Injective ψH := fun a b hab ↦ by
    have hf : f a.1 = f b.1 := congrArg Subtype.val hab
    have hker : a.1 * b.1⁻¹ ∈ K := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hf, mul_inv_cancel]
    have hinf : a.1 * b.1⁻¹ ∈ H ⊓ K := ⟨H.mul_mem a.2 (H.inv_mem b.2), hker⟩
    rw [hdisj_HK.eq_bot] at hinf; exact Subtype.ext (mul_inv_eq_one.mp hinf)
  have hψH_surj : Function.Surjective ψH := by
    rintro ⟨_, g, rfl⟩; obtain ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, hhk⟩ := hcomp_G.2 g
    have h1 : f k = 1 := hk
    refine ⟨⟨h, hh⟩, Subtype.ext ?_⟩
    calc f h = f h * f k := by rw [h1, mul_one]
      _ = f (h * k) := (map_mul f h k).symm
      _ = f g := by rw [show h * k = g from hhk]
  let eψH : MulAut H := MulEquiv.ofBijective ψH ⟨hψH_inj, hψH_surj⟩
  let ψ' : MulAut G := (eHK.symm.trans (eψH.prodCongr (MulEquiv.refl K))).trans eHK
  refine ⟨⟨ψ', fun g ↦ ?_⟩⟩
  obtain ⟨⟨⟨h, hh⟩, ⟨k, hk⟩⟩, hhk⟩ := hcomp_G.2 g
  have hhk' : h * k = g := hhk
  have hpair : eHK.symm g = (⟨h, hh⟩, ⟨k, hk⟩) :=
    eHK.injective ((eHK.apply_symm_apply g).trans hhk'.symm)
  have hψ'g : ψ' g = f h * k := by
    change eHK ((eψH.prodCongr (MulEquiv.refl K)) (eHK.symm g)) = f h * k; rw [hpair]; rfl
  have hkN : (k : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff k).mpr (hK_le hk)
  have hg_mk : (g : G ⧸ N) = (h : G ⧸ N) := by rw [← hhk', QuotientGroup.mk_mul, hkN, mul_one]
  change ((ψ' g : G) : G ⧸ N) = φ (g : G ⧸ N)
  rw [hψ'g, QuotientGroup.mk_mul, hkN, mul_one]
  exact (ψ.apply_mk_quot h).trans (congrArg φ hg_mk.symm)

end SquarefreeKernelSplitting

section AutomorphicMatrixCharacterization

variable {α β G : Type*} [Group G]

/-- The augmented exponent-sum matrix `M'` formed by appending the `fz` exponent-sum row
(`none`) to `relExpMatrix r` (`some k`). -/
noncomputable def augExpMatrix (r : β → FreeGroup α) (fz : FreeGroup α) :
    Matrix (Option β) α ℤ :=
  Matrix.of fun row j ↦ match row with
    | some k => relExpMatrix r k j | none => FreeGroup.expSum j fz

/-- Definitional unfolding of `augExpMatrix`. -/
theorem augExpMatrix_def (r : β → FreeGroup α) (fz : FreeGroup α) :
    augExpMatrix r fz = Matrix.of fun row j ↦ match row with
      | some k => relExpMatrix r k j | none => FreeGroup.expSum j fz := by rfl

/-- Entrywise evaluation of `augExpMatrix` on a relator row `some k`. -/
@[simp, grind =]
theorem augExpMatrix_apply_some (r : β → FreeGroup α) (fz : FreeGroup α) (k : β) (j : α) :
    augExpMatrix r fz (some k) j = relExpMatrix r k j := by rfl

/-- Entrywise evaluation of `augExpMatrix` on the extra generator row `none`. -/
@[simp, grind =]
theorem augExpMatrix_apply_none (r : β → FreeGroup α) (fz : FreeGroup α) (j : α) :
    augExpMatrix r fz none j = FreeGroup.expSum j fz := by rfl

/-- The scaled augmented exponent-sum matrix `M'` whose extra row `none` is scaled by `c : ℤ`. -/
noncomputable def augExpMatrixScaled (r : β → FreeGroup α) (fz : FreeGroup α) (c : ℤ) :
    Matrix (Option β) α ℤ :=
  Matrix.of fun row j ↦ match row with
    | some k => relExpMatrix r k j | none => c * FreeGroup.expSum j fz

/-- Definitional unfolding of `augExpMatrixScaled`. -/
theorem augExpMatrixScaled_def (r : β → FreeGroup α) (fz : FreeGroup α) (c : ℤ) :
    augExpMatrixScaled r fz c = Matrix.of fun row j ↦ match row with
      | some k => relExpMatrix r k j | none => c * FreeGroup.expSum j fz := by rfl

/-- Entrywise evaluation of `augExpMatrixScaled` on a relator row `some k`. -/
@[simp, grind =]
theorem augExpMatrixScaled_apply_some (r : β → FreeGroup α) (fz : FreeGroup α) (c : ℤ)
    (k : β) (j : α) : augExpMatrixScaled r fz c (some k) j = relExpMatrix r k j := by rfl

/-- Entrywise evaluation of `augExpMatrixScaled` on the scaled extra row `none`. -/
@[simp, grind =]
theorem augExpMatrixScaled_apply_none (r : β → FreeGroup α) (fz : FreeGroup α) (c : ℤ) (j : α) :
    augExpMatrixScaled r fz c none j = c * FreeGroup.expSum j fz := by rfl

/-- Equivalence between `AutLift N φ` and bijective homomorphic lifts in `Lift N φ`. -/
noncomputable def autLiftEquivBijectiveLift (N : Subgroup G) [N.Normal] (φ : MulAut (G ⧸ N)) :
    AutLift N φ ≃ {ψ : Lift N (φ : G ⧸ N →* G ⧸ N) // Function.Bijective (ψ : G →* G)} where
  toFun ψ := ⟨ψ.toLift, (ψ : MulAut G).bijective⟩
  invFun ψ := ⟨MulEquiv.ofBijective (ψ.1 : G →* G) ψ.2, fun g ↦ ψ.1.apply_mk_quot g⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Evaluating `autLiftEquivBijectiveLift` yields the underlying homomorphic lift. -/
@[simp, grind =]
theorem autLiftEquivBijectiveLift_apply (N : Subgroup G) [N.Normal] (φ : MulAut (G ⧸ N))
    (ψ : AutLift N φ) : (autLiftEquivBijectiveLift N φ ψ).1 = ψ.toLift := by rfl

/-- Evaluating the inverse of `autLiftEquivBijectiveLift` yields the underlying lift action. -/
@[simp, grind =]
theorem autLiftEquivBijectiveLift_symm_apply (N : Subgroup G) [N.Normal] (φ : MulAut (G ⧸ N))
    (ψ : {ψ : Lift N (φ : G ⧸ N →* G ⧸ N) // Function.Bijective (ψ : G →* G)}) (g : G) :
    ((autLiftEquivBijectiveLift N φ).symm ψ : MulAut G) g = (ψ.1 : G →* G) g := by rfl

private lemma sigma_subtype_ext {ι α : Type*} {Q : ι → α → Prop}
    {x y : Σ i : ι, {a : α // Q i a}} (hi : x.1 = y.1) (ha : x.2.1 = y.2.1) :
    x = y := by
  rcases x with ⟨i₁, a₁, h₁⟩
  rcases y with ⟨i₂, a₂, h₂⟩
  dsimp only at hi ha
  subst hi; subst ha
  rfl

private lemma eval_fz_of_lift_int [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Infinite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1))
    (ψ : Lift N (φ : G ⧸ N →* G ⧸ N)) :
    (ψ : G →* G) z = z ^ (-wm1 + (augExpMatrix r fz *ᵥ (liftEquivMatrixInt r e N hN_le z hz
      (φ : G ⧸ N →* G ⧸ N) xbar (fun i ↦ hxbar i) w hw ψ).1) none) := by
  let v := (liftEquivMatrixInt r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun i ↦ hxbar i) w hw ψ).1
  have hcomp : FreeGroup.lift (fun i ↦ (ψ : G →* G) (e (PresentedGroup.of i))) fz =
      (ψ : G →* G) (e (PresentedGroup.mk (Set.range r) fz)) :=
    PaperLib.PresentedGroup.lift_of_apply ((ψ : G →* G).comp e.toMonoidHom) fz
  have hgen : (fun i ↦ (ψ : G →* G) (e (PresentedGroup.of i))) = fun i ↦ xbar i * z ^ v i :=
    funext fun i ↦ (liftEquivMatrixInt_apply r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
      (fun j ↦ hxbar j) w hw ψ i).symm
  have hz_center : z ∈ Subgroup.center G := hN_le (hz ▸ Subgroup.mem_zpowers z)
  calc (ψ : G →* G) z = (ψ : G →* G) (e (PresentedGroup.mk (Set.range r) fz)) := by rw [hfz]
    _ = FreeGroup.lift (fun i ↦ (ψ : G →* G) (e (PresentedGroup.of i))) fz := hcomp.symm
    _ = FreeGroup.lift (fun i ↦ xbar i * z ^ v i) fz := by rw [hgen]
    _ = FreeGroup.lift xbar fz * z ^ (∑ i : α, FreeGroup.expSum i fz * v i) :=
      freeGroup_lift_mul_central_zpow hz_center xbar v fz
    _ = z ^ (-wm1) * z ^ (augExpMatrix r fz *ᵥ v) none := by
      rw [hwm1, Matrix.mulVec_apply_eq_sum]; simp [augExpMatrix_apply_none, v]
    _ = z ^ (-wm1 + (augExpMatrix r fz *ᵥ v) none) := (zpow_add z _ _).symm

private lemma zpow_infinite_zpowers_eq_iff (z : G) {N : Subgroup G} [Infinite N]
    (hz : Subgroup.zpowers z = N) (k : ℤ) : Subgroup.zpowers (z ^ k) = N ↔ k = 1 ∨ k = -1 := by
  have hord : orderOf z = 0 := (Nat.card_zpowers z).symm.trans
    ((congrArg (fun S : Subgroup G ↦ Nat.card S) hz).trans Nat.card_eq_zero_of_infinite)
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (h ▸ hz ▸ Subgroup.mem_zpowers z)
    have hpow : z ^ (k * m) = z ^ (1 : ℤ) := by simpa [zpow_mul] using hm
    have heq : k * m = 1 := by
      rwa [zpow_eq_zpow_iff_modEq, hord, Nat.cast_zero, Int.modEq_zero_iff] at hpow
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp heq with ⟨hk, _⟩ | ⟨hk, _⟩
    · exact Or.inl hk
    · exact Or.inr hk
  · rintro (rfl | rfl)
    · simpa using hz
    · simpa [Subgroup.zpowers_inv] using hz

/-- When $N = \langle z \rangle$ is infinite cyclic and central, automorphic lifts of
$\varphi \in \mathrm{Aut}(G/N)$ correspond bijectively to integer solutions of $M' v = w^{(s)}$
for $s \in \mathrm{Fin}\,2$, with extra row RHS $w_{m+1} + 1$ ($s = 0$) and $w_{m+1} - 1$
($s = 1$). -/
noncomputable def autLiftEquivMatrixInt [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Infinite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1)) :
    AutLift N φ ≃ Σ s : Fin 2, {v : α → ℤ // augExpMatrix r fz *ᵥ v =
      fun row ↦ Option.elim row (if s = 0 then wm1 + 1 else wm1 - 1) w} := by
  let eLift := liftEquivMatrixInt r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun i ↦ hxbar i) w hw
  have hcond : ∀ ψ : Lift N (φ : G ⧸ N →* G ⧸ N), Function.Bijective (ψ : G →* G) ↔
      (augExpMatrix r fz *ᵥ (eLift ψ).1) none = wm1 + 1 ∨
        (augExpMatrix r fz *ᵥ (eLift ψ).1) none = wm1 - 1 := fun ψ ↦ by
    rw [lift_bijective_iff_zpowers_eq N z hz φ ψ, eval_fz_of_lift_int r e N hN_le z hz fz hfz
      φ xbar hxbar w hw wm1 hwm1 ψ, zpow_infinite_zpowers_eq_iff z hz]
    change -wm1 + (augExpMatrix r fz *ᵥ (eLift ψ).1) none = 1 ∨
        -wm1 + (augExpMatrix r fz *ᵥ (eLift ψ).1) none = -1 ↔ _
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> omega
  let splitEquiv :
      {v : {v : α → ℤ // relExpMatrix r *ᵥ v = w} //
        (augExpMatrix r fz *ᵥ v.1) none = wm1 + 1 ∨
          (augExpMatrix r fz *ᵥ v.1) none = wm1 - 1} ≃
        Σ s : Fin 2, {v : α → ℤ // augExpMatrix r fz *ᵥ v =
          fun row ↦ Option.elim row (if s = 0 then wm1 + 1 else wm1 - 1) w} :=
    { toFun := fun ⟨v, hv⟩ ↦ by
        classical
        exact ⟨if (augExpMatrix r fz *ᵥ v.1) none = wm1 + 1 then 0 else 1,
          ⟨v.1, funext fun row ↦ match row with
            | some k => congrFun v.2 k
            | none => by
              by_cases h0 : (augExpMatrix r fz *ᵥ v.1) none = wm1 + 1
              · simp [h0]
              · simp [hv.resolve_left h0]⟩⟩
      invFun := fun ⟨s, v⟩ ↦
        ⟨⟨v.1, funext fun k ↦ by
          have hs := congrFun v.2 (some k)
          simpa [Matrix.mulVec_apply_eq_sum] using hs⟩, by
          have hnone := congrFun v.2 none
          fin_cases s <;> [exact Or.inl hnone; exact Or.inr hnone]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨s, v⟩ ↦ by
        refine sigma_subtype_ext ?_ rfl
        have hnone := congrFun v.2 none
        dsimp only
        fin_cases s
        · have h1 : (augExpMatrix r fz *ᵥ v.1) none = wm1 + 1 := by simpa using hnone
          simp [h1]
        · have h1 : (augExpMatrix r fz *ᵥ v.1) none = wm1 - 1 := by simpa using hnone
          have hne : (augExpMatrix r fz *ᵥ v.1) none ≠ wm1 + 1 := by omega
          simp [hne] }
  refine ((autLiftEquivBijectiveLift N φ).trans ?_).trans splitEquiv
  exact Equiv.subtypeEquiv eLift (q := fun v ↦
    (augExpMatrix r fz *ᵥ v.1) none = wm1 + 1 ∨ (augExpMatrix r fz *ᵥ v.1) none = wm1 - 1) hcond

/-- Evaluating the inverse of `autLiftEquivMatrixInt` at $e(\mathrm{of}(i))$ yields
$\overline{x}_i z^{v_i}$. -/
@[simp, grind =]
theorem autLiftEquivMatrixInt_symm_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Infinite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1))
    (sv : Σ s : Fin 2, {v : α → ℤ // augExpMatrix r fz *ᵥ v =
      fun row ↦ Option.elim row (if s = 0 then wm1 + 1 else wm1 - 1) w}) (i : α) :
    ((autLiftEquivMatrixInt r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1).symm sv :
        MulAut G) (e (PresentedGroup.of i)) = xbar i * z ^ sv.2.1 i := by
  let vRel : {v : α → ℤ // relExpMatrix r *ᵥ v = w} :=
    ⟨sv.2.1, funext fun k ↦ by
      have hs := congrFun sv.2.2 (some k)
      simpa [Matrix.mulVec_apply_eq_sum] using hs⟩
  change ((liftEquivMatrixInt r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun j ↦ hxbar j) w hw).symm vRel : G →* G) (e (PresentedGroup.of i)) = _
  exact liftEquivMatrixInt_symm_apply r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun j ↦ hxbar j) w hw vRel i

/-- Recovering $\psi(e(\mathrm{of}(i)))$ from `autLiftEquivMatrixInt`. -/
theorem autLiftEquivMatrixInt_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Infinite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1)) (ψ : AutLift N φ) (i : α) :
    xbar i * z ^ ((autLiftEquivMatrixInt r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1
      ψ).2.1 i) = (ψ : MulAut G) (e (PresentedGroup.of i)) := by
  let eqv := autLiftEquivMatrixInt r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1
  have h := autLiftEquivMatrixInt_symm_apply r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1
    (eqv ψ) i
  rw [eqv.symm_apply_apply] at h; exact h.symm

private lemma eval_fz_of_lift_zmod [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1))
    (ψ : Lift N (φ : G ⧸ N →* G ⧸ N)) :
    (ψ : G →* G) z = z ^ (ZMod.cast (-(wm1 : ZMod (Nat.card N)) +
      (fun j ↦ (FreeGroup.expSum j fz : ZMod (Nat.card N))) ⬝ᵥ (liftEquivMatrixZMod r e N hN_le
        z hz (φ : G ⧸ N →* G ⧸ N) xbar (fun i ↦ hxbar i) w hw ψ).1) : ℤ) := by
  let v := (liftEquivMatrixZMod r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun i ↦ hxbar i) w hw ψ).1
  have hcomp : FreeGroup.lift (fun i ↦ (ψ : G →* G) (e (PresentedGroup.of i))) fz =
      (ψ : G →* G) (e (PresentedGroup.mk (Set.range r) fz)) :=
    PaperLib.PresentedGroup.lift_of_apply ((ψ : G →* G).comp e.toMonoidHom) fz
  have hgen : (fun i ↦ (ψ : G →* G) (e (PresentedGroup.of i))) =
      fun i ↦ xbar i * z ^ (ZMod.cast (v i) : ℤ) :=
    funext fun i ↦ (liftEquivMatrixZMod_apply r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
      (fun j ↦ hxbar j) w hw ψ i).symm
  have hz_center : z ∈ Subgroup.center G := hN_le (hz ▸ Subgroup.mem_zpowers z)
  have hord : orderOf z = Nat.card N :=
    (Nat.card_zpowers z).symm.trans (congrArg (fun S : Subgroup G ↦ Nat.card S) hz)
  have hraw : (ψ : G →* G) z =
      z ^ (-wm1 + ∑ i : α, FreeGroup.expSum i fz * (ZMod.cast (v i) : ℤ)) := by
    calc (ψ : G →* G) z = (ψ : G →* G) (e (PresentedGroup.mk (Set.range r) fz)) := by rw [hfz]
      _ = FreeGroup.lift (fun i ↦ (ψ : G →* G) (e (PresentedGroup.of i))) fz := hcomp.symm
      _ = FreeGroup.lift (fun i ↦ xbar i * z ^ (ZMod.cast (v i) : ℤ)) fz := by rw [hgen]
      _ = FreeGroup.lift xbar fz *
            z ^ (∑ i : α, FreeGroup.expSum i fz * (ZMod.cast (v i) : ℤ)) :=
        freeGroup_lift_mul_central_zpow hz_center xbar _ fz
      _ = z ^ (-wm1 + ∑ i : α, FreeGroup.expSum i fz * (ZMod.cast (v i) : ℤ)) := by
        rw [hwm1, zpow_add]
  rw [hraw, zpow_eq_zpow_iff_zmod z hord]; push_cast; simp [dotProduct, v]

private lemma orderOf_zpow_cast_eq_card_iff {z : G} {N : Subgroup G} [Finite N]
    (hord : orderOf z = Nat.card N) (c : ZMod (Nat.card N)) :
    orderOf (z ^ (ZMod.cast c : ℤ)) = Nat.card N ↔ IsUnit c := by
  have hpos : 0 < Nat.card N := Nat.card_pos
  have hne : NeZero (Nat.card N) := ⟨hpos.ne'⟩
  have hunit : IsUnit c ↔ c.val.Coprime (Nat.card N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact ZMod.isUnit_iff_coprime c.val (Nat.card N)
  rw [ZMod.cast_eq_val c, zpow_natCast, hunit]
  by_cases hc : c.val = 0
  · rw [hc, pow_zero, orderOf_one, Nat.coprime_zero_left, eq_comm]
  · rw [orderOf_pow' z hc, hord,
      Nat.div_eq_iff_eq_mul_left (Nat.gcd_pos_of_pos_left _ hpos) (Nat.gcd_dvd_left _ _),
      Nat.Coprime, Nat.gcd_comm]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by rw [h, mul_one]⟩

/-- When $N = \langle z \rangle$ is finite cyclic and central, automorphic lifts of
$\varphi \in \mathrm{Aut}(G/N)$ correspond bijectively to solutions
$v : \alpha \to \mathbb{Z}/(\#N)\mathbb{Z}$ of $M v \equiv w \pmod{\#N}$ with
$-w_{m+1} + M_{m+1} \cdot v \in (\mathbb{Z}/(\#N)\mathbb{Z})^\times$. -/
noncomputable def autLiftEquivMatrixFin [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Finite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1)) :
    AutLift N φ ≃ {v : α → ZMod (Nat.card N) //
      (relExpMatrix r).map Int.cast *ᵥ v = (fun k ↦ (w k : ZMod (Nat.card N))) ∧
        IsUnit (-(wm1 : ZMod (Nat.card N)) +
          (fun j ↦ (FreeGroup.expSum j fz : ZMod (Nat.card N))) ⬝ᵥ v)} := by
  let eLift := liftEquivMatrixZMod r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun i ↦ hxbar i) w hw
  have hord : orderOf z = Nat.card N :=
    (Nat.card_zpowers z).symm.trans (congrArg (fun S : Subgroup G ↦ Nat.card S) hz)
  have hcond : ∀ ψ : Lift N (φ : G ⧸ N →* G ⧸ N), Function.Bijective (ψ : G →* G) ↔
      IsUnit (-(wm1 : ZMod (Nat.card N)) +
        (fun j ↦ (FreeGroup.expSum j fz : ZMod (Nat.card N))) ⬝ᵥ (eLift ψ).1) := fun ψ ↦ by
    rw [lift_bijective_iff_orderOf_eq N z hz φ ψ,
      eval_fz_of_lift_zmod r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1 ψ,
      orderOf_zpow_cast_eq_card_iff hord]
  exact ((autLiftEquivBijectiveLift N φ).trans
    (Equiv.subtypeEquiv eLift (q := fun v ↦ IsUnit (-(wm1 : ZMod (Nat.card N)) +
      (fun j ↦ (FreeGroup.expSum j fz : ZMod (Nat.card N))) ⬝ᵥ v.1)) hcond)).trans
    { toFun := fun v ↦ ⟨v.1.1, v.1.2, v.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Evaluating the inverse of `autLiftEquivMatrixFin` at $e(\mathrm{of}(i))$ yields
$\overline{x}_i z^{v_i}$. -/
@[simp, grind =]
theorem autLiftEquivMatrixFin_symm_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Finite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1))
    (v : {v : α → ZMod (Nat.card N) //
      (relExpMatrix r).map Int.cast *ᵥ v = (fun k ↦ (w k : ZMod (Nat.card N))) ∧
        IsUnit (-(wm1 : ZMod (Nat.card N)) +
          (fun j ↦ (FreeGroup.expSum j fz : ZMod (Nat.card N))) ⬝ᵥ v)}) (i : α) :
    ((autLiftEquivMatrixFin r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1).symm v :
        MulAut G) (e (PresentedGroup.of i)) = xbar i * z ^ (ZMod.cast (v.1 i) : ℤ) := by
  change ((liftEquivMatrixZMod r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun j ↦ hxbar j) w hw).symm ⟨v.1, v.2.1⟩ : G →* G) (e (PresentedGroup.of i)) = _
  exact liftEquivMatrixZMod_symm_apply r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun j ↦ hxbar j) w hw ⟨v.1, v.2.1⟩ i

/-- Recovering $\psi(e(\mathrm{of}(i)))$ from `autLiftEquivMatrixFin`. -/
theorem autLiftEquivMatrixFin_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Finite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1)) (ψ : AutLift N φ) (i : α) :
    xbar i * z ^ (ZMod.cast ((autLiftEquivMatrixFin r e N hN_le z hz fz hfz φ xbar hxbar w hw
      wm1 hwm1 ψ).1 i) : ℤ) = (ψ : MulAut G) (e (PresentedGroup.of i)) := by
  let eqv := autLiftEquivMatrixFin r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1
  have h := autLiftEquivMatrixFin_symm_apply r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1
    (eqv ψ) i
  rw [eqv.symm_apply_apply] at h; exact h.symm

private lemma isUnit_zmod_iff_forall_prime {z : G} {N : Subgroup G} [Finite N]
    (hord : orderOf z = Nat.card N) (c : ZMod (Nat.card N)) :
    IsUnit c ↔ ∀ q : ℕ, q.Prime → q ∣ Nat.card N →
      ((Nat.card N / q : ℕ) : ZMod (Nat.card N)) * c ≠ 0 := by
  rw [← orderOf_zpow_cast_eq_card_iff hord c]
  have hzN : z ^ Nat.card N = 1 := hord ▸ pow_orderOf_eq_one z
  have hpowN : (z ^ (ZMod.cast c : ℤ)) ^ Nat.card N = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hzN, one_zpow]
  have hdiv_iff : ∀ q : ℕ, q.Prime → q ∣ Nat.card N →
      (((Nat.card N / q : ℕ) : ZMod (Nat.card N)) * c ≠ 0 ↔
        (z ^ (ZMod.cast c : ℤ)) ^ (Nat.card N / q) ≠ 1) := fun q _ _ ↦ by
    rw [ne_eq, ne_eq, not_iff_not, ← zpow_natCast, ← zpow_mul, mul_comm (ZMod.cast c : ℤ),
      ← zpow_zero z, zpow_eq_zpow_iff_zmod z hord]
    rw [Int.cast_mul, Int.cast_natCast, ZMod.intCast_zmod_cast, Int.cast_zero]
  constructor
  · intro hordc q hq hdvd
    rw [hdiv_iff q hq hdvd]
    have hpos : 0 < Nat.card N / q := Nat.div_pos (Nat.le_of_dvd Nat.card_pos hdvd) hq.pos
    exact pow_ne_one_of_lt_orderOf hpos.ne'
      (hordc.symm ▸ Nat.div_lt_self Nat.card_pos hq.one_lt)
  · intro hq
    exact orderOf_eq_of_pow_and_pow_div_prime hpowN fun q hqp hdvd ↦
      (hdiv_iff q hqp hdvd).mp (hq q hqp hdvd)

/-- When $N = \langle z \rangle$ is finite cyclic and central, automorphic lifts of
$\varphi \in \mathrm{Aut}(G/N)$ correspond bijectively to solutions
$v : \alpha \to \mathbb{Z}/(\#N)\mathbb{Z}$ of $M v \equiv w \pmod{\#N}$ satisfying
$\frac{\#N}{q}(-w_{m+1} + M_{m+1} \cdot v) \not\equiv 0 \pmod{\#N}$ for every prime
$q \mid \#N$. -/
noncomputable def autLiftEquivMatrixFin_forall_prime [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Finite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1)) :
    AutLift N φ ≃ {v : α → ZMod (Nat.card N) //
      (relExpMatrix r).map Int.cast *ᵥ v = (fun k ↦ (w k : ZMod (Nat.card N))) ∧
        ∀ q : ℕ, q.Prime → q ∣ Nat.card N → ((Nat.card N / q : ℕ) : ZMod (Nat.card N)) *
          (-(wm1 : ZMod (Nat.card N)) +
            (fun j ↦ (FreeGroup.expSum j fz : ZMod (Nat.card N))) ⬝ᵥ v) ≠ 0} := by
  have hord : orderOf z = Nat.card N :=
    (Nat.card_zpowers z).symm.trans (congrArg (fun S : Subgroup G ↦ Nat.card S) hz)
  refine (autLiftEquivMatrixFin r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1).trans ?_
  exact Equiv.subtypeEquivRight fun v ↦ and_congr_right fun _ ↦ isUnit_zmod_iff_forall_prime hord _

/-- Evaluating the inverse of `autLiftEquivMatrixFin_forall_prime` at $e(\mathrm{of}(i))$ yields
$\overline{x}_i z^{v_i}$. -/
@[simp, grind =]
theorem autLiftEquivMatrixFin_forall_prime_symm_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Finite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1))
    (v : {v : α → ZMod (Nat.card N) //
      (relExpMatrix r).map Int.cast *ᵥ v = (fun k ↦ (w k : ZMod (Nat.card N))) ∧
        ∀ q : ℕ, q.Prime → q ∣ Nat.card N → ((Nat.card N / q : ℕ) : ZMod (Nat.card N)) *
          (-(wm1 : ZMod (Nat.card N)) +
            (fun j ↦ (FreeGroup.expSum j fz : ZMod (Nat.card N))) ⬝ᵥ v) ≠ 0}) (i : α) :
    ((autLiftEquivMatrixFin_forall_prime r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1
        hwm1).symm v : MulAut G) (e (PresentedGroup.of i)) =
      xbar i * z ^ (ZMod.cast (v.1 i) : ℤ) := by
  change ((liftEquivMatrixZMod r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun j ↦ hxbar j) w hw).symm ⟨v.1, v.2.1⟩ : G →* G) (e (PresentedGroup.of i)) = _
  exact liftEquivMatrixZMod_symm_apply r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun j ↦ hxbar j) w hw ⟨v.1, v.2.1⟩ i

/-- Recovering $\psi(e(\mathrm{of}(i)))$ from `autLiftEquivMatrixFin_forall_prime`. -/
theorem autLiftEquivMatrixFin_forall_prime_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Finite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z) (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1)) (ψ : AutLift N φ) (i : α) :
    xbar i * z ^ (ZMod.cast ((autLiftEquivMatrixFin_forall_prime r e N hN_le z hz fz hfz φ xbar
      hxbar w hw wm1 hwm1 ψ).1 i) : ℤ) = (ψ : MulAut G) (e (PresentedGroup.of i)) := by
  let eqv := autLiftEquivMatrixFin_forall_prime r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1 hwm1
  have h := autLiftEquivMatrixFin_forall_prime_symm_apply r e N hN_le z hz fz hfz φ xbar hxbar w hw
    wm1 hwm1 (eqv ψ) i
  rw [eqv.symm_apply_apply] at h; exact h.symm

private lemma primePow_split {M p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hcard : M = p ^ s) :
    M = (M / p) * p ∧ 0 < M / p := by
  have hM : M = (M / p) * p := by
    rw [hcard, ← pow_sub_mul_pow p hs, pow_one, Nat.mul_div_cancel _ hp.pos]
  have hpos : 0 < M / p := by
    rw [hcard, ← pow_sub_mul_pow p hs, pow_one, Nat.mul_div_cancel _ hp.pos]
    exact pow_pos hp.pos _
  exact ⟨hM, hpos⟩

private lemma primePow_mul_mod_eq {M p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hcard : M = p ^ s)
    (c : ZMod M) : ((M / p : ℕ) : ZMod M) * c =
      ((M / p : ℕ) : ZMod M) * ((c.val % p : ℕ) : ZMod M) := by
  obtain ⟨hM, _⟩ := primePow_split hp hs hcard
  have : NeZero M := ⟨hcard ▸ (pow_pos hp.pos s).ne'⟩
  calc ((M / p : ℕ) : ZMod M) * c = ((M / p * c.val : ℕ) : ZMod M) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    _ = ((M / p * (p * (c.val / p) + c.val % p) : ℕ) : ZMod M) := by rw [Nat.div_add_mod]
    _ = (((M / p * p) * (c.val / p) + (M / p) * (c.val % p) : ℕ) : ZMod M) := by ring_nf
    _ = ((M / p : ℕ) : ZMod M) * ((c.val % p : ℕ) : ZMod M) := by
      rw [← hM]; push_cast; rw [ZMod.natCast_self, zero_mul, zero_add]

private lemma primePow_factor_ne_zero {M p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hcard : M = p ^ s)
    (k : Fin (p - 1)) : ((M / p : ℕ) : ZMod M) * ((k.1 + 1 : ℕ) : ZMod M) ≠ 0 := by
  obtain ⟨hM, hpos_q⟩ := primePow_split hp hs hcard
  have hlt : (M / p) * (k.1 + 1) < M :=
    (Nat.mul_lt_mul_of_pos_left (by omega) hpos_q).trans_eq hM.symm
  rw [← Nat.cast_mul, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hpos_q (Nat.succ_pos _)) hlt

private lemma primePow_factor_inj {M p s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hcard : M = p ^ s)
    {k₁ k₂ : Fin (p - 1)}
    (h : ((M / p : ℕ) : ZMod M) * ((k₁.1 + 1 : ℕ) : ZMod M) =
      ((M / p : ℕ) : ZMod M) * ((k₂.1 + 1 : ℕ) : ZMod M)) : k₁ = k₂ := by
  obtain ⟨hM, hpos_q⟩ := primePow_split hp hs hcard
  have hlt₁ : (M / p) * (k₁.1 + 1) < M :=
    (Nat.mul_lt_mul_of_pos_left (by omega) hpos_q).trans_eq hM.symm
  have hlt₂ : (M / p) * (k₂.1 + 1) < M :=
    (Nat.mul_lt_mul_of_pos_left (by omega) hpos_q).trans_eq hM.symm
  have hval := congrArg ZMod.val h
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hval
  exact Fin.ext (by nlinarith)

/-- When $N = \langle z \rangle$ is finite cyclic of prime-power order $\#N = p^s$ ($s \ge 1$),
automorphic lifts of $\varphi \in \mathrm{Aut}(G/N)$ correspond bijectively to solutions
$v : \alpha \to \mathbb{Z}/(\#N)\mathbb{Z}$ for $k \in \mathrm{Fin}(p - 1)$ of $M' v = w^{(k)}$
with repaired extra row RHS $\frac{\#N}{p}(w_{m+1} + (k + 1)) \pmod{\#N}$. -/
noncomputable def autLiftEquivMatrixPrimePow [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Finite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z)
    (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (hcard : Nat.card N = p ^ s)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1)) :
    AutLift N φ ≃ Σ k : Fin (p - 1), {v : α → ZMod (Nat.card N) //
      (augExpMatrixScaled r fz (Nat.card N / p : ℕ)).map Int.cast *ᵥ v =
        fun row ↦ Option.elim row (((Nat.card N / p : ℕ) : ZMod (Nat.card N)) *
          ((wm1 : ZMod (Nat.card N)) + ((k.1 + 1 : ℕ) : ZMod (Nat.card N))))
          (fun j ↦ (w j : ZMod (Nat.card N)))} := by
  let m1 : α → ZMod (Nat.card N) := fun j ↦ (FreeGroup.expSum j fz : ZMod (Nat.card N))
  let q0 : ZMod (Nat.card N) := ((Nat.card N / p : ℕ) : ZMod (Nat.card N))
  have hmulVec_some : ∀ (v : α → ZMod (Nat.card N)) (j : β),
      ((augExpMatrixScaled r fz (Nat.card N / p : ℕ)).map Int.cast *ᵥ v) (some j) =
        ((relExpMatrix r).map Int.cast *ᵥ v) j := fun v j ↦ by simp [Matrix.mulVec_apply_eq_sum]
  have hmulVec_none : ∀ v : α → ZMod (Nat.card N),
      ((augExpMatrixScaled r fz (Nat.card N / p : ℕ)).map Int.cast *ᵥ v) none = q0 * (m1 ⬝ᵥ v) :=
    fun v ↦ by
      simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, augExpMatrixScaled_apply_none,
        Int.cast_mul, Int.cast_natCast, mul_assoc, ← Finset.mul_sum, dotProduct, q0, m1]
  have hprime_cond : ∀ c : ZMod (Nat.card N),
      (∀ q : ℕ, q.Prime → q ∣ Nat.card N →
          ((Nat.card N / q : ℕ) : ZMod (Nat.card N)) * c ≠ 0) ↔ q0 * c ≠ 0 := fun c ↦
    ⟨fun h ↦ h p hp (hcard ▸ dvd_pow_self p (by omega)), fun h q hqp hdvd ↦ by
      have hqp_eq := (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow (hcard ▸ hdvd))
      simpa [hqp_eq, q0] using h⟩
  have hsplit :
      {v : α → ZMod (Nat.card N) //
        (relExpMatrix r).map Int.cast *ᵥ v = (fun j ↦ (w j : ZMod (Nat.card N))) ∧
          ∀ q : ℕ, q.Prime → q ∣ Nat.card N → ((Nat.card N / q : ℕ) : ZMod (Nat.card N)) *
            (-(wm1 : ZMod (Nat.card N)) + m1 ⬝ᵥ v) ≠ 0} ≃
        Σ k : Fin (p - 1), {v : α → ZMod (Nat.card N) //
          (augExpMatrixScaled r fz (Nat.card N / p : ℕ)).map Int.cast *ᵥ v =
            fun row ↦ Option.elim row (q0 * ((wm1 : ZMod (Nat.card N)) +
              ((k.1 + 1 : ℕ) : ZMod (Nat.card N)))) (fun j ↦ (w j : ZMod (Nat.card N)))} :=
    { toFun := fun ⟨v, hv1, hv2⟩ ↦
        let c : ZMod (Nat.card N) := -(wm1 : ZMod (Nat.card N)) + m1 ⬝ᵥ v
        have hc_ne : q0 * c ≠ 0 := (hprime_cond c).mp hv2
        have hc_mod := primePow_mul_mod_eq hp hs hcard c
        have hmod_ne : c.val % p ≠ 0 := fun h0 ↦ hc_ne (by rw [hc_mod, h0, Nat.cast_zero, mul_zero])
        have hlt : c.val % p < p := Nat.mod_lt _ hp.pos
        let k : Fin (p - 1) := ⟨c.val % p - 1, by omega⟩
        have heq_none : q0 * (m1 ⬝ᵥ v) =
            q0 * ((wm1 : ZMod (Nat.card N)) + ((k.1 + 1 : ℕ) : ZMod (Nat.card N))) := by
          have hk_eq : k.1 + 1 = c.val % p := by dsimp [k]; omega
          have hc_eq : q0 * c = q0 * ((k.1 + 1 : ℕ) : ZMod (Nat.card N)) := by
            rw [hc_mod, hk_eq]
          dsimp [c] at hc_eq; linear_combination hc_eq
        ⟨k, ⟨v, funext fun row ↦ match row with
          | some j => (hmulVec_some v j).trans (congrFun hv1 j)
          | none => (hmulVec_none v).trans heq_none⟩⟩
      invFun := fun ⟨k, v⟩ ↦
        have hv1 := funext fun j ↦ (hmulVec_some v.1 j).symm.trans (congrFun v.2 (some j))
        have hv_none : q0 * (m1 ⬝ᵥ v.1) =
            q0 * ((wm1 : ZMod (Nat.card N)) + ((k.1 + 1 : ℕ) : ZMod (Nat.card N))) :=
          (hmulVec_none v.1).symm.trans (congrFun v.2 none)
        have hc_eq : q0 * (-(wm1 : ZMod (Nat.card N)) + m1 ⬝ᵥ v.1) =
            q0 * ((k.1 + 1 : ℕ) : ZMod (Nat.card N)) := by linear_combination hv_none
        ⟨v.1, hv1, (hprime_cond _).mpr (hc_eq ▸ primePow_factor_ne_zero hp hs hcard k)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨k, v⟩ ↦ by
        dsimp only
        have hv_none : q0 * (m1 ⬝ᵥ v.1) =
            q0 * ((wm1 : ZMod (Nat.card N)) + ((k.1 + 1 : ℕ) : ZMod (Nat.card N))) :=
          (hmulVec_none v.1).symm.trans (congrFun v.2 none)
        let c : ZMod (Nat.card N) := -(wm1 : ZMod (Nat.card N)) + m1 ⬝ᵥ v.1
        have hc_eq : q0 * c = q0 * ((k.1 + 1 : ℕ) : ZMod (Nat.card N)) := by
          dsimp [c]; linear_combination hv_none
        have hc_mod := primePow_mul_mod_eq hp hs hcard c
        have hlt : c.val % p < p := Nat.mod_lt _ hp.pos
        have hmod_ne : c.val % p ≠ 0 := fun h0 ↦ primePow_factor_ne_zero hp hs hcard k
          (by rw [← hc_eq, hc_mod, h0, Nat.cast_zero, mul_zero])
        have hk' : (⟨c.val % p - 1, by omega⟩ : Fin (p - 1)) = k :=
          primePow_factor_inj hp hs hcard (by
            have hk_eq : (⟨c.val % p - 1, by omega⟩ : Fin (p - 1)).1 + 1 = c.val % p := by
              dsimp; omega
            rw [hk_eq, ← hc_mod, hc_eq])
        exact sigma_subtype_ext hk' rfl }
  exact (autLiftEquivMatrixFin_forall_prime r e N hN_le z hz fz hfz φ xbar hxbar w hw wm1
    hwm1).trans hsplit

/-- Evaluating the inverse of `autLiftEquivMatrixPrimePow` at $e(\mathrm{of}(i))$ yields
$\overline{x}_i z^{v_i}$. -/
@[simp, grind =]
theorem autLiftEquivMatrixPrimePow_symm_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Finite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z)
    (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (hcard : Nat.card N = p ^ s)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1))
    (kv : Σ k : Fin (p - 1), {v : α → ZMod (Nat.card N) //
      (augExpMatrixScaled r fz (Nat.card N / p : ℕ)).map Int.cast *ᵥ v =
        fun row ↦ Option.elim row (((Nat.card N / p : ℕ) : ZMod (Nat.card N)) *
          ((wm1 : ZMod (Nat.card N)) + ((k.1 + 1 : ℕ) : ZMod (Nat.card N))))
          (fun j ↦ (w j : ZMod (Nat.card N)))}) (i : α) :
    ((autLiftEquivMatrixPrimePow r e N hN_le z hz fz hfz p s hp hs hcard φ xbar hxbar w hw wm1
        hwm1).symm kv : MulAut G) (e (PresentedGroup.of i)) =
      xbar i * z ^ (ZMod.cast (kv.2.1 i) : ℤ) := by
  let vRel : {v : α → ZMod (Nat.card N) //
      (relExpMatrix r).map Int.cast *ᵥ v = fun j ↦ (w j : ZMod (Nat.card N))} :=
    ⟨kv.2.1, funext fun j ↦ by
      have hj := congrFun kv.2.2 (some j); simpa [Matrix.mulVec_apply_eq_sum] using hj⟩
  change ((liftEquivMatrixZMod r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun j ↦ hxbar j) w hw).symm vRel : G →* G) (e (PresentedGroup.of i)) = _
  exact liftEquivMatrixZMod_symm_apply r e N hN_le z hz (φ : G ⧸ N →* G ⧸ N) xbar
    (fun j ↦ hxbar j) w hw vRel i

/-- Recovering $\psi(e(\mathrm{of}(i)))$ from `autLiftEquivMatrixPrimePow`. -/
theorem autLiftEquivMatrixPrimePow_apply [Fintype α]
    (r : β → FreeGroup α) (e : PresentedGroup (Set.range r) ≃* G)
    (N : Subgroup G) [N.Normal] [Finite N] (hN_le : N ≤ Subgroup.center G)
    (z : G) (hz : Subgroup.zpowers z = N) (fz : FreeGroup α)
    (hfz : e (PresentedGroup.mk (Set.range r) fz) = z)
    (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (hcard : Nat.card N = p ^ s)
    (φ : MulAut (G ⧸ N)) (xbar : α → G)
    (hxbar : ∀ i, (xbar i : G ⧸ N) = φ (e (PresentedGroup.of i) : G ⧸ N))
    (w : β → ℤ) (hw : ∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k))
    (wm1 : ℤ) (hwm1 : FreeGroup.lift xbar fz = z ^ (-wm1)) (ψ : AutLift N φ) (i : α) :
    xbar i * z ^ (ZMod.cast ((autLiftEquivMatrixPrimePow r e N hN_le z hz fz hfz p s hp hs hcard
        φ xbar hxbar w hw wm1 hwm1 ψ).2.1 i) : ℤ) =
      (ψ : MulAut G) (e (PresentedGroup.of i)) := by
  let eqv := autLiftEquivMatrixPrimePow r e N hN_le z hz fz hfz p s hp hs hcard φ xbar hxbar w
    hw wm1 hwm1
  have h := autLiftEquivMatrixPrimePow_symm_apply r e N hN_le z hz fz hfz p s hp hs hcard φ xbar
    hxbar w hw wm1 hwm1 (eqv ψ) i
  rw [eqv.symm_apply_apply] at h; exact h.symm

/-- On $G = C_4 = N$ with generator $z = x_1$, coset representative $\overline{x}_1 = z$
($w_2 = -1$), and $p = 2$, $\mathrm{AutLift}(N, \mathrm{id})$ is nonempty (`AutLift.id N`),
whereas the unscaled extra-row RHS $w_2 + k \frac{\#N}{p} = -1 + 2 \equiv 1 \pmod 4$ yields
$2 v \equiv 1 \pmod 4$, which has no solutions in $\mathbb{Z}/4\mathbb{Z}$. -/
theorem thm4_rhs_factor_counterexample :
    let G := Multiplicative (ZMod 4)
    let N : Subgroup G := ⊤
    let z : G := Multiplicative.ofAdd 1
    let r : Fin 1 → FreeGroup (Fin 1) := fun _ ↦ (FreeGroup.of 0) ^ (4 : ℤ)
    let fz : FreeGroup (Fin 1) := FreeGroup.of 0
    let xbar : Fin 1 → G := fun _ ↦ z
    let w : Fin 1 → ℤ := fun _ ↦ 0
    let wm1 : ℤ := -1
    (∃ e : PresentedGroup (Set.range r) ≃* G,
      e (PresentedGroup.mk (Set.range r) fz) = z ∧ Subgroup.zpowers z = N ∧ Nat.card N = 2 ^ 2 ∧
        (∀ k, FreeGroup.lift xbar (r k) = z ^ (-w k)) ∧ FreeGroup.lift xbar fz = z ^ (-wm1)) ∧
      Nonempty (AutLift N (MulEquiv.refl (G ⧸ N))) ∧
      (∀ k : Fin (2 - 1), IsEmpty {v : Fin 1 → ZMod 4 //
        (augExpMatrixScaled r fz (4 / 2 : ℕ)).map Int.cast *ᵥ v = fun row ↦ Option.elim row
          ((wm1 : ZMod 4) + ((k.1 + 1 : ℕ) : ZMod 4) * ((4 / 2 : ℕ) : ZMod 4))
          (fun j ↦ (w j : ZMod 4))}) := by
  intro G N z r fz xbar w wm1
  have hz_pow4 : z ^ (4 : ℤ) = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_one, z]
    decide
  have hg_pow4 : (PresentedGroup.of (0 : Fin 1) : PresentedGroup (Set.range r)) ^ 4 = 1 := by
    have h1 := PresentedGroup.one_of_mem (rels := Set.range r) (Set.mem_range_self (0 : Fin 1))
    change PresentedGroup.mk (Set.range r) ((FreeGroup.of 0) ^ (4 : ℤ)) = 1 at h1
    rw [map_zpow] at h1
    exact zpow_natCast (PresentedGroup.of (0 : Fin 1) : PresentedGroup (Set.range r)) 4 ▸ h1
  let toG : PresentedGroup (Set.range r) →* G := PresentedGroup.toGroup (f := xbar) fun _ hw ↦ by
    obtain ⟨_, rfl⟩ := hw
    simpa [r, xbar] using hz_pow4
  let ofG : G →* PresentedGroup (Set.range r) :=
    { toFun := fun g ↦ (PresentedGroup.of 0) ^ (ZMod.val (Multiplicative.toAdd g))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        change (PresentedGroup.of 0) ^
          (ZMod.val (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
        rw [ZMod.val_add, ← pow_add]
        exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _).symm hg_pow4).symm }
  let e : PresentedGroup (Set.range r) ≃* G :=
    MonoidHom.toMulEquiv toG ofG
      (PresentedGroup.ext fun i ↦ by
        fin_cases i
        change ofG (toG (PresentedGroup.of 0)) = PresentedGroup.of 0
        have h0 : toG (PresentedGroup.of 0) = z := PresentedGroup.toGroup.of _
        have hv1 : ZMod.val (1 : ZMod 4) = 1 := rfl
        rw [h0]; simp [ofG, z, hv1])
      (MonoidHom.ext fun g ↦ by
        change toG (ofG g) = g
        simp only [ofG, MonoidHom.coe_mk, OneHom.coe_mk, map_pow]
        have h0 : toG (PresentedGroup.of 0) = z := PresentedGroup.toGroup.of _
        rw [h0]
        apply Multiplicative.toAdd.injective
        dsimp only [z]
        rw [toAdd_pow, toAdd_ofAdd, nsmul_one, ZMod.natCast_zmod_val])
  have hcardN : Nat.card N = 2 ^ 2 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
    rfl
  have he0 : e (PresentedGroup.mk (Set.range r) fz) = z := by
    change toG (PresentedGroup.of 0) = z
    exact PresentedGroup.toGroup.of _
  refine ⟨⟨e, he0, ?_, hcardN, ?_, ?_⟩, ⟨AutLift.id N⟩, ?_⟩
  · rw [eq_top_iff]; intro g _
    refine Subgroup.mem_zpowers_iff.mpr ⟨(ZMod.val (Multiplicative.toAdd g) : ℤ), ?_⟩
    apply Multiplicative.toAdd.injective
    dsimp only [z]
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  · intro _
    simpa [r, xbar, w] using hz_pow4
  · simp [fz, xbar, wm1]
  · intro k; refine ⟨fun ⟨v, hv⟩ ↦ ?_⟩
    have hnone := congrFun hv none
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, augExpMatrixScaled_apply_none,
      Fin.sum_univ_one, Fin.isValue, Option.elim_none, fz, FreeGroup.expSum_of, ↓reduceIte,
      mul_one, wm1] at hnone
    fin_cases k
    have hbad : (2 : ZMod 4) * v 0 = 1 := by
      simpa using hnone.trans (by decide : ((-1 : ℤ) : ZMod 4) + ((0 + 1 : ℕ) : ZMod 4) *
        ((4 / 2 : ℕ) : ZMod 4) = 1)
    have hmul2 := congrArg (· * (2 : ZMod 4)) hbad
    have hzero : (2 : ZMod 4) * v 0 * 2 = 0 := by
      have h22 : (2 : ZMod 4) * 2 = 0 := by decide
      calc (2 : ZMod 4) * v 0 * 2 = (2 * 2 : ZMod 4) * v 0 := by ring
        _ = 0 := by rw [h22, zero_mul]
    rw [hzero, one_mul] at hmul2
    exact absurd hmul2 (by decide)

/-- On composite cyclic order $C_6$ with smallest prime $p = 2$, $y = z^3$ satisfies
$y^{6 / 2} = (z^3)^3 \ne 1$, yet $\mathrm{orderOf}(y) = 2 \ne 6$. -/
theorem thm4_composite_order_counterexample :
    let z : Multiplicative (ZMod 6) := Multiplicative.ofAdd 1
    let y : Multiplicative (ZMod 6) := z ^ (3 : ℕ)
    y ^ (6 / 2 : ℕ) ≠ 1 ∧ orderOf y ≠ 6 := by
  intro z y
  have h1 : y ^ (6 / 2 : ℕ) ≠ 1 := fun h ↦ by
    have ha := congrArg Multiplicative.toAdd h
    simp only [toAdd_pow, toAdd_one, y, z] at ha
    revert ha; decide
  have hy2 : y ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow, toAdd_one, y, z]
    decide
  have hle : orderOf y ≤ 2 := orderOf_le_of_pow_eq_one (by decide) hy2
  exact ⟨h1, by omega⟩

end AutomorphicMatrixCharacterization

end

end Papers.arxiv_1304_4632
