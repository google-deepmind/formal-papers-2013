module

public import Papers.arxiv_1309_0409.Introduction

import PaperLib.Algebra.Module.BaerInjective
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence
import TauCeti.Algebra.Module.Injective.Hom
import TauCeti.RingTheory.Jacobson.Basic

/-!
# The Endomorphism Ring of a Square-Free Injective Module: Main Results

This module formalizes Section 2 and the main abstract equivalence of Mai Hoang Bien,
*The endomorphism ring of a square-free injective module* (`arXiv:1309.0409v1`), over an arbitrary
associative unital ring `R` and injective right `R`-module `M` (`[Module Rᵐᵒᵖ M]`):

* **Necessity under one-sided quasi-duo endomorphism rings**: if `S = Module.End Rᵐᵒᵖ M` is either
  left quasi-duo (`Papers.arxiv_1309_0409.isSquareFree_of_isLeftQuasiDuo_end`) or right quasi-duo
  (`Papers.arxiv_1309_0409.isSquareFree_of_isRightQuasiDuo_end`), then `M` is square-free
  (`Papers.arxiv_1309_0409.isSquareFree_of_isLeftOrRightQuasiDuo_end`).
* **Direct-summand intersection-envelope lemmas**: isomorphic direct summands `N₁, N₂` of a
  square-free injective right `R`-module `M` are injective envelopes of `N₁ ⊓ N₂`
  (`Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_of_isSquareFree`), and for any decomposition
  `M = M₁ ⊕ M₂` and direct summand `N` of `M`, `N` is an injective envelope of
  `(N ⊓ M₁) ⊕ (N ⊓ M₂)`
  (`Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_sup_inf_of_isSquareFree`).
* **Utumi decompositions, idempotent principal ideals, and Osofsky–Utumi left congruence**:
  simultaneous left and right idempotent-plus-radical decompositions for any `f ∈ S`
  (`Papers.arxiv_1309_0409.exists_idempotent_mul_add_mem_jacobson_both`), range characterization
  of `f ∈ eS` (`Papers.arxiv_1309_0409.exists_eq_mul_iff_range_le_op`), and essential-kernel
  characterization of `g = h * f + j` with `j ∈ J(S)`
  (`Papers.arxiv_1309_0409.exists_eq_mul_add_mem_jacobson_iff_op`).
* **Two-sidedness of all one-sided ideals above `J(S)` and sufficiency**: if `M` is square-free and
  injective, every right ideal of `S` containing `J(S)` is two-sided, so `S` is right quasi-duo
  (`Papers.arxiv_1309_0409.mul_mem_rightIdeal_of_jacobson_le`,
  `Papers.arxiv_1309_0409.isTwoSided_rightIdeal_op_of_jacobson_le`,
  `Papers.arxiv_1309_0409.isRightQuasiDuo_end_of_isSquareFree`); dually, every left ideal of `S`
  containing `J(S)` is two-sided, so `S` is left quasi-duo
  (`Papers.arxiv_1309_0409.isTwoSided_leftIdeal_of_jacobson_le`,
  `Papers.arxiv_1309_0409.isLeftQuasiDuo_end_of_isSquareFree`).
* **Main equivalence** (Abstract & Section 1): for any injective right `R`-module `M`,
  `Module.End Rᵐᵒᵖ M` is quasi-duo (equivalently left quasi-duo, equivalently right quasi-duo) if
  and only if `M` is square-free
  (`Papers.arxiv_1309_0409.isQuasiDuo_end_iff_isSquareFree`,
  `Papers.arxiv_1309_0409.isLeftQuasiDuo_end_iff_isSquareFree`,
  `Papers.arxiv_1309_0409.isRightQuasiDuo_end_iff_isSquareFree`).

## Main declarations

* `Papers.arxiv_1309_0409.isSquareFree_of_isLeftQuasiDuo_end`,
  `Papers.arxiv_1309_0409.isSquareFree_of_isRightQuasiDuo_end`,
  `Papers.arxiv_1309_0409.isSquareFree_of_isLeftOrRightQuasiDuo_end`
* `Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_of_isSquareFree`,
  `Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_sup_inf_of_isSquareFree`
* `Papers.arxiv_1309_0409.exists_idempotent_mul_add_mem_jacobson_both`,
  `Papers.arxiv_1309_0409.exists_eq_mul_iff_range_le_op`,
  `Papers.arxiv_1309_0409.exists_eq_mul_add_mem_jacobson_iff_op`
* `Papers.arxiv_1309_0409.mul_mem_rightIdeal_of_jacobson_le`,
  `Papers.arxiv_1309_0409.isTwoSided_rightIdeal_op_of_jacobson_le`,
  `Papers.arxiv_1309_0409.isRightQuasiDuo_end_of_isSquareFree`,
  `Papers.arxiv_1309_0409.isTwoSided_leftIdeal_of_jacobson_le`,
  `Papers.arxiv_1309_0409.isLeftQuasiDuo_end_of_isSquareFree`,
  `Papers.arxiv_1309_0409.isQuasiDuo_end_iff_isSquareFree`,
  `Papers.arxiv_1309_0409.isLeftQuasiDuo_end_iff_isSquareFree`,
  `Papers.arxiv_1309_0409.isRightQuasiDuo_end_iff_isSquareFree`

## Source correspondence

* `main.tex`, Abstract (line 109), Section 1 (line 116), and
  Section 2 (lines 120–181):
  * Theorem 2.1 (lines 121–135): `Papers.arxiv_1309_0409.isSquareFree_of_isLeftQuasiDuo_end`,
    `Papers.arxiv_1309_0409.isSquareFree_of_isRightQuasiDuo_end`,
    `Papers.arxiv_1309_0409.isSquareFree_of_isLeftOrRightQuasiDuo_end`.
  * Lemma 2.2 (lines 137–139):
    `Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_of_isSquareFree`.
  * Lemma 2.3 (lines 141–144):
    `Papers.arxiv_1309_0409.isInjectiveEnvelope_inf_sup_inf_of_isSquareFree`.
  * Lemma 2.4 (lines 146–149):
    `Papers.arxiv_1309_0409.exists_idempotent_mul_add_mem_jacobson_both`.
  * Lemma 2.5 (lines 151–154): `Papers.arxiv_1309_0409.exists_eq_mul_iff_range_le_op`.
  * Theorem 2.6 (lines 156–160):
    `Papers.arxiv_1309_0409.mul_mem_rightIdeal_of_jacobson_le`,
    `Papers.arxiv_1309_0409.isTwoSided_rightIdeal_op_of_jacobson_le`,
    `Papers.arxiv_1309_0409.isRightQuasiDuo_end_of_isSquareFree`.
  * Lemma 2.7 (lines 162–173):
    `Papers.arxiv_1309_0409.exists_eq_mul_add_mem_jacobson_iff_op`.
  * Theorem 2.8 (lines 175–180):
    `Papers.arxiv_1309_0409.isTwoSided_leftIdeal_of_jacobson_le`,
    `Papers.arxiv_1309_0409.isLeftQuasiDuo_end_of_isSquareFree`.
  * Abstract & Section 1 main equivalence (lines 109, 116):
    `Papers.arxiv_1309_0409.isQuasiDuo_end_iff_isSquareFree`,
    `Papers.arxiv_1309_0409.isLeftQuasiDuo_end_iff_isSquareFree`,
    `Papers.arxiv_1309_0409.isRightQuasiDuo_end_iff_isSquareFree`.

## Formalization Notes

See `Papers/arxiv_1309_0409/README.md` (`## Formalization Notes`) and
`Papers/arxiv_1309_0409/Witnesses.lean` for the repaired statement of Lemma 2.7 (`j ∈ J(S)` in
place of the typo `j ∈ J(R)` at `main.tex` line 162) and the local proof-step notes on Lemma 2.3
and Theorem 2.8.
-/

public section

namespace Papers.arxiv_1309_0409

universe u v

/-! ### 1. Necessity: One-Sided Quasi-Duo Endomorphism Ring Implies Square-Free -/

section Necessity

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

private lemma isCompl_left_of_disjoint_isCompl {A B C : Submodule Rᵐᵒᵖ M}
    (hAB : A ⊓ B = ⊥) (hABC : IsCompl (A ⊔ B) C) : IsCompl A (B ⊔ C) := by
  refine ⟨?_, codisjoint_iff.mpr (by rw [← sup_assoc, hABC.sup_eq_top])⟩
  rw [Submodule.disjoint_def]
  intro a ha hbc
  obtain ⟨b, hb, c, hc, hbc_eq⟩ := Submodule.mem_sup.mp hbc
  have hc0 : c = 0 := by
    have hc_in : c ∈ (A ⊔ B) ⊓ C := by
      refine ⟨?_, hc⟩
      have hc_eq : c = a - b := eq_sub_of_add_eq' hbc_eq
      rw [hc_eq]
      exact (A ⊔ B).sub_mem (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)
    rwa [hABC.inf_eq_bot, Submodule.mem_bot] at hc_in
  rw [hc0, add_zero] at hbc_eq
  have hab : a ∈ A ⊓ B := ⟨ha, hbc_eq ▸ hb⟩
  rwa [hAB, Submodule.mem_bot] at hab

private lemma exists_end_sf_gs_injective [Module.Injective Rᵐᵒᵖ M] {A B C : Submodule Rᵐᵒᵖ M}
    (hAB : A ⊓ B = ⊥) (hABC : IsCompl (A ⊔ B) C) (α : A ≃ₗ[Rᵐᵒᵖ] B) :
    let hA_BC := isCompl_left_of_disjoint_isCompl hAB hABC
    let s : Module.End Rᵐᵒᵖ M := (B ⊔ C).projection A hA_BC.symm
    ∃ f g h : Module.End Rᵐᵒᵖ M, h * (s * f + g * s) = 1 := by
  intro hA_BC s
  let hB_AC := isCompl_left_of_disjoint_isCompl (inf_comm A B ▸ hAB) (sup_comm A B ▸ hABC)
  let πA : M →ₗ[Rᵐᵒᵖ] A := A.projectionOnto (B ⊔ C) hA_BC
  let πB : M →ₗ[Rᵐᵒᵖ] B := B.projectionOnto (A ⊔ C) hB_AC
  let pC : Module.End Rᵐᵒᵖ M := C.projection (A ⊔ B) hABC.symm
  let f : Module.End Rᵐᵒᵖ M := B.subtype ∘ₗ α.toLinearMap ∘ₗ πA
  let g : Module.End Rᵐᵒᵖ M := A.subtype ∘ₗ α.symm.toLinearMap ∘ₗ πB + pC
  have hinj : Function.Injective (s * f + g * s) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx_top : x ∈ (A ⊔ B) ⊔ C := hABC.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨ab, hab, c, hcC, rfl⟩ := Submodule.mem_sup.mp hx_top
    obtain ⟨a, haA, b, hbB, rfl⟩ := Submodule.mem_sup.mp hab
    have hbc : b + c ∈ B ⊔ C := Submodule.add_mem_sup hbB hcC
    have hsf_abc : (s * f) (a + b + c) = (α ⟨a, haA⟩ : M) := by
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, add_assoc]
      have hπA : πA (a + (b + c)) = ⟨a, haA⟩ := by
        rw [map_add, Submodule.projectionOnto_apply_of_mem_left hA_BC haA,
          Submodule.projectionOnto_apply_of_mem_right hA_BC hbc, add_zero]
      change s (B.subtype (α (πA (a + (b + c))))) = (α ⟨a, haA⟩ : M)
      rw [hπA]
      exact (B ⊔ C).projection_apply_of_mem_left hA_BC.symm
        (Submodule.mem_sup_left (α ⟨a, haA⟩).2)
    have hgs_abc : (g * s) (a + b + c) = (α.symm ⟨b, hbB⟩ : M) + c := by
      have hs_abc : s (a + (b + c)) = b + c := by
        rw [map_add, (B ⊔ C).projection_apply_of_mem_right hA_BC.symm haA,
          (B ⊔ C).projection_apply_of_mem_left hA_BC.symm hbc, zero_add]
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, add_assoc, hs_abc]
      change (A.subtype (α.symm (πB (b + c)))) + pC (b + c) = (α.symm ⟨b, hbB⟩ : M) + c
      have hπB : πB (b + c) = ⟨b, hbB⟩ := by
        rw [map_add, Submodule.projectionOnto_apply_of_mem_left hB_AC hbB,
          Submodule.projectionOnto_apply_of_mem_right hB_AC (Submodule.mem_sup_right hcC), add_zero]
      have hpC : pC (b + c) = c := by
        rw [map_add, C.projection_apply_of_mem_right hABC.symm (Submodule.mem_sup_right hbB),
          C.projection_apply_of_mem_left hABC.symm hcC, zero_add]
      rw [hπB, hpC]
      rfl
    have heval : (s * f + g * s) (a + b + c) = (α ⟨a, haA⟩ : M) + (α.symm ⟨b, hbB⟩ : M) + c := by
      change (s * f) (a + b + c) + (g * s) (a + b + c) = _
      rw [hsf_abc, hgs_abc, add_assoc]
    rw [heval] at hx
    have hc0 : c = 0 := by
      have hc_in : c ∈ (A ⊔ B) ⊓ C := by
        refine ⟨?_, hcC⟩
        have hneg : c = -((α ⟨a, haA⟩ : M) + (α.symm ⟨b, hbB⟩ : M)) :=
          eq_neg_of_add_eq_zero_right hx
        rw [hneg]
        exact (A ⊔ B).neg_mem ((A ⊔ B).add_mem
          (Submodule.mem_sup_right (α ⟨a, haA⟩).2)
          (Submodule.mem_sup_left (α.symm ⟨b, hbB⟩).2))
      rwa [hABC.inf_eq_bot, Submodule.mem_bot] at hc_in
    rw [hc0, add_zero] at hx ⊢
    have hb_in : (α ⟨a, haA⟩ : M) ∈ A ⊓ B := by
      refine ⟨?_, (α ⟨a, haA⟩).2⟩
      have hneg : (α ⟨a, haA⟩ : M) = -(α.symm ⟨b, hbB⟩ : M) := eq_neg_of_add_eq_zero_left hx
      rw [hneg]
      exact A.neg_mem (α.symm ⟨b, hbB⟩).2
    rw [hAB, Submodule.mem_bot] at hb_in
    have ha0 : a = 0 := by
      have hα0 : α ⟨a, haA⟩ = 0 := Subtype.ext hb_in
      exact congrArg Subtype.val (α.injective (hα0.trans (map_zero α).symm))
    rw [hb_in, zero_add] at hx
    have hb0 : b = 0 := by
      have hαs0 : α.symm ⟨b, hbB⟩ = 0 := Subtype.ext hx
      exact congrArg Subtype.val (α.symm.injective (hαs0.trans (map_zero α.symm).symm))
    rw [ha0, hb0, add_zero]
  obtain ⟨h, hh⟩ := Module.Injective.out (s * f + g * s) hinj LinearMap.id
  exact ⟨f, g, h, LinearMap.ext hh⟩

/-- If `M` is an injective right `R`-module whose endomorphism ring `Module.End Rᵐᵒᵖ M` is left
quasi-duo, then `M` is square-free. -/
theorem isSquareFree_of_isLeftQuasiDuo_end [Module.Injective Rᵐᵒᵖ M]
    (hS : Ring.IsLeftQuasiDuo (Module.End Rᵐᵒᵖ M)) : Module.IsSquareFree Rᵐᵒᵖ M := by
  rw [Module.isSquareFree_iff]
  intro A B C hAB hABC ⟨α⟩
  by_contra hA_ne
  let hA_BC := isCompl_left_of_disjoint_isCompl hAB hABC
  let s : Module.End Rᵐᵒᵖ M := (B ⊔ C).projection A hA_BC.symm
  obtain ⟨f, g, h, hmul_one⟩ := exists_end_sf_gs_injective hAB hABC α
  have hs_ne_top : Ideal.span {s} ≠ (⊤ : Ideal (Module.End Rᵐᵒᵖ M)) := by
    intro htop
    obtain ⟨a, haA, ha0⟩ := (Submodule.ne_bot_iff A).mp hA_ne
    have h1 : (1 : Module.End Rᵐᵒᵖ M) ∈ Ideal.span {s} := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
    have hua := LinearMap.congr_fun hu a
    have hsa : s a = 0 := (B ⊔ C).projection_apply_of_mem_right hA_BC.symm haA
    change u (s a) = a at hua
    rw [hsa, map_zero] at hua
    exact ha0 hua.symm
  obtain ⟨I, hI_max, hI_le⟩ := Ideal.exists_le_maximal (Ideal.span {s}) hs_ne_top
  have hsI : s ∈ I := hI_le (Ideal.mem_span_singleton_self s)
  have hI_two : I.IsTwoSided := @hS.isTwoSided_of_isMaximal I hI_max
  have hsf_mem : s * f ∈ I := @Ideal.IsTwoSided.mul_mem_of_left _ _ I hI_two s f hsI
  have hgs_mem : g * s ∈ I := I.mul_mem_left g hsI
  have hsum_mem : s * f + g * s ∈ I := I.add_mem hsf_mem hgs_mem
  have h1I : (1 : Module.End Rᵐᵒᵖ M) ∈ I := hmul_one ▸ I.mul_mem_left h hsum_mem
  exact hI_max.ne_top ((Ideal.eq_top_iff_one I).mpr h1I)

/-- If `M` is an injective right `R`-module whose endomorphism ring `Module.End Rᵐᵒᵖ M` is right
quasi-duo, then `M` is square-free. -/
theorem isSquareFree_of_isRightQuasiDuo_end [Module.Injective Rᵐᵒᵖ M]
    (hS : Ring.IsRightQuasiDuo (Module.End Rᵐᵒᵖ M)) : Module.IsSquareFree Rᵐᵒᵖ M := by
  rw [Module.isSquareFree_iff]
  intro A B C hAB hABC ⟨α⟩
  by_contra hA_ne
  let hA_BC := isCompl_left_of_disjoint_isCompl hAB hABC
  let s : Module.End Rᵐᵒᵖ M := (B ⊔ C).projection A hA_BC.symm
  obtain ⟨f, g, h, hmul_one⟩ := exists_end_sf_gs_injective hAB hABC α
  have hs_op_ne_top :
      Ideal.span {MulOpposite.op s} ≠ (⊤ : Ideal (Module.End Rᵐᵒᵖ M)ᵐᵒᵖ) := by
    intro htop
    obtain ⟨a, haA, ha0⟩ := (Submodule.ne_bot_iff A).mp hA_ne
    have h1 : (1 : (Module.End Rᵐᵒᵖ M)ᵐᵒᵖ) ∈ Ideal.span {MulOpposite.op s} :=
      htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
    have hu' : s * u.unop = 1 := by
      simpa [← MulOpposite.op_mul] using congrArg MulOpposite.unop hu
    have hm : (s * u.unop) a = a := by rw [hu', one_apply_eq_self]
    have hm_in : a ∈ B ⊔ C := by
      rw [← hm]
      exact ((B ⊔ C).projectionOnto A hA_BC.symm (u.unop a)).2
    exact ha0 (Submodule.disjoint_def.mp hA_BC.disjoint a haA hm_in)
  obtain ⟨I, hI_max, hI_le⟩ :=
    Ideal.exists_le_maximal (Ideal.span {MulOpposite.op s}) hs_op_ne_top
  have hsI : MulOpposite.op s ∈ I := hI_le (Ideal.mem_span_singleton_self _)
  have hI_two : I.IsTwoSided := @hS.isTwoSided_of_isMaximal_mop I hI_max
  have hsf_op : MulOpposite.op (s * f) ∈ I :=
    MulOpposite.op_mul s f ▸ I.mul_mem_left (MulOpposite.op f) hsI
  have hgs_op : MulOpposite.op (g * s) ∈ I :=
    MulOpposite.op_mul g s ▸
      @Ideal.IsTwoSided.mul_mem_of_left _ _ I hI_two (MulOpposite.op s) (MulOpposite.op g) hsI
  have hsum_op : MulOpposite.op (s * f + g * s) ∈ I :=
    MulOpposite.op_add (s * f) (g * s) ▸ I.add_mem hsf_op hgs_op
  have h1I : (1 : (Module.End Rᵐᵒᵖ M)ᵐᵒᵖ) ∈ I := by
    have hop : MulOpposite.op (s * f + g * s) * MulOpposite.op h = 1 := by
      rw [← MulOpposite.op_mul, hmul_one, MulOpposite.op_one]
    exact hop ▸ @Ideal.IsTwoSided.mul_mem_of_left _ _ I hI_two _ (MulOpposite.op h) hsum_op
  exact hI_max.ne_top ((Ideal.eq_top_iff_one I).mpr h1I)

/-- Disjunctive necessity theorem: if the endomorphism ring `Module.End Rᵐᵒᵖ M` of an injective
right `R`-module `M` is either left quasi-duo or right quasi-duo, then `M` is square-free. -/
theorem isSquareFree_of_isLeftOrRightQuasiDuo_end [Module.Injective Rᵐᵒᵖ M]
    (hS : Ring.IsLeftQuasiDuo (Module.End Rᵐᵒᵖ M) ∨ Ring.IsRightQuasiDuo (Module.End Rᵐᵒᵖ M)) :
    Module.IsSquareFree Rᵐᵒᵖ M :=
  hS.elim isSquareFree_of_isLeftQuasiDuo_end isSquareFree_of_isRightQuasiDuo_end

end Necessity

/-! ### 2. Intersection Envelopes, Idempotent Decompositions, and Sufficiency -/

section Sufficiency

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

private lemma isEssential_comap_of_envelope_range {X : Type*} [AddCommGroup X]
    [Module Rᵐᵒᵖ X] {A E : Submodule Rᵐᵒᵖ X} (hAE : LinearMap.range A.subtype ≤ E)
    (hEnv : TauCeti.IsInjectiveEnvelope (A.subtype.codRestrict E fun x ↦ hAE ⟨x, rfl⟩)) :
    TauCeti.IsEssential (A.comap E.subtype) := by
  have hEq : LinearMap.range (A.subtype.codRestrict E fun x ↦ hAE ⟨x, rfl⟩) =
      A.comap E.subtype := by
    ext ⟨y, hy⟩
    exact ⟨fun ⟨⟨a, ha⟩, hya⟩ ↦ by
        have hval : a = y := congrArg Subtype.val hya
        exact hval ▸ ha,
      fun hy' ↦ ⟨⟨y, hy'⟩, rfl⟩⟩
  exact hEq ▸ hEnv.isEssential_range

private lemma injective_sup_of_disjoint {A B : Submodule Rᵐᵒᵖ M} (hAB : Disjoint A B)
    (hA : Module.Injective Rᵐᵒᵖ A) (hB : Module.Injective Rᵐᵒᵖ B) :
    Module.Injective Rᵐᵒᵖ ↥(A ⊔ B) := by
  let eSum : (↥A × ↥B) ≃ₗ[Rᵐᵒᵖ] ↥(A ⊔ B) :=
    LinearEquiv.ofBijective
      ((A.subtype.codRestrict (A ⊔ B) fun x ↦ Submodule.mem_sup_left x.2).coprod
        (B.subtype.codRestrict (A ⊔ B) fun x ↦ Submodule.mem_sup_right x.2))
      ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy ↦ by
        have hcoe := congrArg Subtype.val hxy
        change (x₁ : M) + (x₂ : M) = (y₁ : M) + (y₂ : M) at hcoe
        have hsub : (x₁ : M) - (y₁ : M) = (y₂ : M) - (x₂ : M) :=
          sub_eq_sub_iff_add_eq_add.mpr (by rw [hcoe, add_comm])
        have hx1y1 : (x₁ : M) = (y₁ : M) := sub_eq_zero.mp
          (Submodule.disjoint_def.mp hAB _ (A.sub_mem x₁.2 y₁.2)
            (hsub ▸ B.sub_mem y₂.2 x₂.2))
        exact Prod.ext (Subtype.ext hx1y1)
          (Subtype.ext (add_left_cancel (by rwa [hx1y1] at hcoe))),
      fun ⟨z, hz⟩ ↦ by
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
        exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩⟩
  have hprod : Module.Injective Rᵐᵒᵖ (↥A × ↥B) :=
    ⟨fun _ _ _ _ _ _ u hu v ↦ by
      obtain ⟨l₁, hl₁⟩ := hA.out u hu ((LinearMap.fst _ _ _).comp v)
      obtain ⟨l₂, hl₂⟩ := hB.out u hu ((LinearMap.snd _ _ _).comp v)
      exact ⟨l₁.prod l₂, fun x ↦ Prod.ext (hl₁ x) (hl₂ x)⟩⟩
  exact Module.Injective.of_leftInverse hprod eSum.symm.toLinearMap eSum.toLinearMap
    eSum.apply_symm_apply

private lemma isEssential_sup3_of_isCompl {N N' N₁ N₂ K₁ K₂ : Submodule Rᵐᵒᵖ M}
    (hNN' : IsCompl N N') (hN_sup : N₁ ⊔ N₂ = N) (hN₁₂ : Disjoint N₁ N₂)
    (hK₁ : K₁ ≤ N₁) (hK₂ : K₂ ≤ N₂)
    (hK₁_ess : TauCeti.IsEssential (K₁.comap N₁.subtype))
    (hK₂_ess : TauCeti.IsEssential (K₂.comap N₂.subtype)) :
    TauCeti.IsEssential ((K₁ ⊔ K₂) ⊔ N') := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro x hx0
  have hx_top : x ∈ (N₁ ⊔ N₂) ⊔ N' := by rw [hN_sup, hNN'.sup_eq_top]; trivial
  obtain ⟨n₁₂, hn₁₂, n', hn', rfl⟩ := Submodule.mem_sup.mp hx_top
  obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp hn₁₂
  rw [TauCeti.isEssential_comap_subtype_iff] at hK₁_ess hK₂_ess
  by_cases hn₁0 : n₁ = 0
  · by_cases hn₂0 : n₂ = 0
    · have hn'0 : n' ≠ 0 := fun h0 ↦ hx0 (by simp [hn₁0, hn₂0, h0])
      refine ⟨1, ?_, by simpa [hn₁0, hn₂0] using hn'0⟩
      simpa [hn₁0, hn₂0] using Submodule.mem_sup_right hn'
    · obtain ⟨s, hs, hs0⟩ := hK₂_ess n₂ hn₂ hn₂0
      refine ⟨s, ?_, ?_⟩
      · rw [hn₁0, zero_add, smul_add]
        exact Submodule.add_mem_sup (Submodule.mem_sup_right hs) (N'.smul_mem s hn')
      · intro hsum0
        rw [hn₁0, zero_add, smul_add] at hsum0
        have hsn'0 : s • n' = 0 := by
          have hin : s • n' ∈ N ⊓ N' :=
            ⟨eq_neg_of_add_eq_zero_right hsum0 ▸
              N.neg_mem ((le_sup_right.trans hN_sup.le) (N₂.smul_mem s hn₂)),
             N'.smul_mem s hn'⟩
          rwa [hNN'.inf_eq_bot, Submodule.mem_bot] at hin
        rw [hsn'0, add_zero] at hsum0
        exact hs0 hsum0
  · obtain ⟨s₁, hs₁, hs₁0⟩ := hK₁_ess n₁ hn₁ hn₁0
    by_cases hsn₂0 : s₁ • n₂ = 0
    · refine ⟨s₁, ?_, ?_⟩
      · rw [smul_add, smul_add, hsn₂0, add_zero]
        exact Submodule.add_mem_sup (Submodule.mem_sup_left hs₁) (N'.smul_mem s₁ hn')
      · intro hsum0
        rw [smul_add, smul_add, hsn₂0, add_zero] at hsum0
        have hsn'0 : s₁ • n' = 0 := by
          have hin : s₁ • n' ∈ N ⊓ N' :=
            ⟨eq_neg_of_add_eq_zero_right hsum0 ▸
              N.neg_mem ((le_sup_left.trans hN_sup.le) (N₁.smul_mem s₁ hn₁)),
             N'.smul_mem s₁ hn'⟩
          rwa [hNN'.inf_eq_bot, Submodule.mem_bot] at hin
        rw [hsn'0, add_zero] at hsum0
        exact hs₁0 hsum0
    · obtain ⟨s₂, hs₂, hs₂0⟩ := hK₂_ess (s₁ • n₂) (N₂.smul_mem s₁ hn₂) hsn₂0
      refine ⟨s₂ * s₁, ?_, ?_⟩
      · rw [mul_smul, smul_add, smul_add, smul_add, smul_add]
        exact Submodule.add_mem_sup
          (Submodule.add_mem_sup (K₁.smul_mem s₂ hs₁) hs₂)
          (N'.smul_mem s₂ (N'.smul_mem s₁ hn'))
      · intro hsum0
        rw [mul_smul, smul_add, smul_add, smul_add, smul_add] at hsum0
        have hsn'0 : s₂ • (s₁ • n') = 0 := by
          have hin : s₂ • (s₁ • n') ∈ N ⊓ N' :=
            ⟨eq_neg_of_add_eq_zero_right hsum0 ▸ N.neg_mem (N.add_mem
              ((le_sup_left.trans hN_sup.le) (N₁.smul_mem s₂ (hK₁ hs₁)))
              ((le_sup_right.trans hN_sup.le) (N₂.smul_mem s₂ (N₂.smul_mem s₁ hn₂)))),
             N'.smul_mem s₂ (N'.smul_mem s₁ hn')⟩
          rwa [hNN'.inf_eq_bot, Submodule.mem_bot] at hin
        rw [hsn'0, add_zero] at hsum0
        have hsn₂_in : s₂ • (s₁ • n₂) ∈ N₁ ⊓ N₂ :=
          ⟨eq_neg_of_add_eq_zero_right hsum0 ▸
            N₁.neg_mem (N₁.smul_mem s₂ (hK₁ hs₁)),
           hK₂ hs₂⟩
        rw [hN₁₂.eq_bot, Submodule.mem_bot] at hsn₂_in
        exact hs₂0 hsn₂_in

/-- If `M` is a square-free injective right `R`-module and `N₁, N₂` are isomorphic direct summands
of `M`, then `N₁` and `N₂` are injective envelopes of `N₁ ⊓ N₂`. -/
theorem isInjectiveEnvelope_inf_of_isSquareFree [Module.Injective Rᵐᵒᵖ M]
    (hM : Module.IsSquareFree Rᵐᵒᵖ M) {N₁ N₂ K₁ K₂ : Submodule Rᵐᵒᵖ M}
    (hNK₁ : IsCompl N₁ K₁) (hNK₂ : IsCompl N₂ K₂) (e : N₁ ≃ₗ[Rᵐᵒᵖ] N₂) :
    TauCeti.IsInjectiveEnvelope ((N₁ ⊓ N₂).comap N₁.subtype).subtype ∧
      TauCeti.IsInjectiveEnvelope ((N₁ ⊓ N₂).comap N₂.subtype).subtype :=
  hM.isInjectiveEnvelope_inf_of_equiv hNK₁ hNK₂ e

/-- If `M` is a square-free injective right `R`-module with decomposition `M = M₁ ⊕ M₂` and `N` is
a direct summand of `M`, then `N` is an injective envelope of `(N ⊓ M₁) ⊔ (N ⊓ M₂)`. -/
theorem isInjectiveEnvelope_inf_sup_inf_of_isSquareFree [Module.Injective Rᵐᵒᵖ M]
    (hM : Module.IsSquareFree Rᵐᵒᵖ M) {M₁ M₂ N K : Submodule Rᵐᵒᵖ M}
    (hM₁₂ : IsCompl M₁ M₂) (hNK : IsCompl N K) :
    TauCeti.IsInjectiveEnvelope (((N ⊓ M₁) ⊔ (N ⊓ M₂)).comap N.subtype).subtype :=
  hM.isInjectiveEnvelope_inf_sup_inf_of_isCompl hM₁₂ hNK

/-- Simultaneous right and left Utumi decomposition for an injective right `R`-module `M`: for any
`f ∈ S = Module.End Rᵐᵒᵖ M`, there exist idempotents `e₁, e₂ ∈ S`, elements `g₁, g₂, h₁, h₂ ∈ S`,
and radical elements `i₁, i₂, j₁, j₂ ∈ J(S)` such that `e₁ = f g₁ + i₁`, `f = e₁ h₁ + j₁`,
`e₂ = g₂ f + i₂`, and `f = h₂ e₂ + j₂`. -/
theorem exists_idempotent_mul_add_mem_jacobson_both [Module.Injective Rᵐᵒᵖ M]
    (f : Module.End Rᵐᵒᵖ M) :
    ∃ (e₁ e₂ g₁ g₂ h₁ h₂ i₁ i₂ j₁ j₂ : Module.End Rᵐᵒᵖ M),
      IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧
        i₁ ∈ Ring.jacobson (Module.End Rᵐᵒᵖ M) ∧
        i₂ ∈ Ring.jacobson (Module.End Rᵐᵒᵖ M) ∧
        j₁ ∈ Ring.jacobson (Module.End Rᵐᵒᵖ M) ∧
        j₂ ∈ Ring.jacobson (Module.End Rᵐᵒᵖ M) ∧
        e₁ = f * g₁ + i₁ ∧ f = e₁ * h₁ + j₁ ∧
        e₂ = g₂ * f + i₂ ∧ f = h₂ * e₂ + j₂ := by
  obtain ⟨e₁, g₁, h₁, i₁, j₁, he₁, hi₁, hj₁, hfg₁, heh₁⟩ :=
    Module.End.exists_isIdempotentElem_eq_mul_add_mem_jacobson_right f
  obtain ⟨e₂, g₂, h₂, i₂, j₂, he₂, hi₂, hj₂, hgf₂, hhe₂⟩ :=
    Module.End.exists_isIdempotentElem_eq_mul_add_mem_jacobson_left f
  exact ⟨e₁, e₂, g₁, g₂, h₁, h₂, i₁, i₂, j₁, j₂, he₁, he₂, hi₁, hi₂, hj₁, hj₂,
    hfg₁, heh₁, hgf₂, hhe₂⟩

/-- For any right `R`-module `M`, an idempotent `e ∈ S = Module.End Rᵐᵒᵖ M`, and any `f ∈ S`,
`f ∈ eS` holds if and only if `f(M) ⊆ e(M)` (holding without requiring injectivity of `M`). -/
theorem exists_eq_mul_iff_range_le_op
    {e f : Module.End Rᵐᵒᵖ M} (he : IsIdempotentElem e) :
    (∃ h : Module.End Rᵐᵒᵖ M, f = e * h) ↔ LinearMap.range f ≤ LinearMap.range e :=
  Module.End.mem_mul_top_iff_range_le he

/-- If `M` is a square-free injective right `R`-module and `I` is any right ideal of
`S = Module.End Rᵐᵒᵖ M` (modeled as `I : Submodule Sᵐᵒᵖ S`) containing `J(S)`, then `I` is closed
under left multiplication by all elements of `S` (i.e. `I` is a two-sided ideal of `S`). -/
theorem mul_mem_rightIdeal_of_jacobson_le [Module.Injective Rᵐᵒᵖ M]
    (hM : Module.IsSquareFree Rᵐᵒᵖ M) {I : Submodule (Module.End Rᵐᵒᵖ M)ᵐᵒᵖ (Module.End Rᵐᵒᵖ M)}
    (hJI : ∀ j ∈ Ring.jacobson (Module.End Rᵐᵒᵖ M), j ∈ I)
    (φ : Module.End Rᵐᵒᵖ M) {f : Module.End Rᵐᵒᵖ M} (hf : f ∈ I) :
    φ * f ∈ I := by
  let S := Module.End Rᵐᵒᵖ M
  have hmul_right : ∀ {x : S} (hx : x ∈ I) (y : S), x * y ∈ I := fun hx y ↦ by
    simpa using I.smul_mem (MulOpposite.op y) hx
  obtain ⟨e, g, h, i, j, he, hi, hj, he_eq, hf_eq⟩ :=
    Module.End.exists_isIdempotentElem_eq_mul_add_mem_jacobson_right f
  have heI : e ∈ I := he_eq ▸ I.add_mem (hmul_right hf g) (hJI i hi)
  suffices hφe : φ * e ∈ I by
    have hφeh : φ * e * h ∈ I := hmul_right hφe h
    have hφj : φ * j ∈ I := hJI (φ * j) (Ideal.mul_mem_left _ φ hj)
    have hdecomp : φ * f = φ * e * h + φ * j := by rw [hf_eq, mul_add, mul_assoc]
    exact hdecomp ▸ I.add_mem hφeh hφj
  let N : Submodule Rᵐᵒᵖ M := LinearMap.range e
  let N' : Submodule Rᵐᵒᵖ M := LinearMap.ker e
  have hNN' : IsCompl N N' := LinearMap.IsIdempotentElem.isCompl he
  obtain ⟨M₁, hM₁_range, hEnv_M₁⟩ :=
    (LinearMap.ker φ).subtype.exists_isInjectiveEnvelope_submodule (Submodule.injective_subtype _)
  have hkerφ_le_M₁ : LinearMap.ker φ ≤ M₁ := by rwa [Submodule.range_subtype] at hM₁_range
  have : Module.Injective Rᵐᵒᵖ M₁ := hEnv_M₁.moduleInjective
  obtain ⟨rM₁, hrM₁⟩ := this.out M₁.subtype (Submodule.injective_subtype _) LinearMap.id
  let M₂ : Submodule Rᵐᵒᵖ M := LinearMap.ker rM₁
  have hM₁₂ : IsCompl M₁ M₂ := LinearMap.isCompl_of_proj hrM₁
  have hN_inj : Module.Injective Rᵐᵒᵖ N := Module.Injective.of_isCompl hNN'
  obtain ⟨N₁_sub, hN₁_range, hEnv_N₁⟩ :=
    ((N ⊓ M₁).comap N.subtype).subtype.exists_isInjectiveEnvelope_submodule
      (Submodule.injective_subtype _)
  obtain ⟨N₂_sub, hN₂_range, hEnv_N₂⟩ :=
    ((N ⊓ M₂).comap N.subtype).subtype.exists_isInjectiveEnvelope_submodule
      (Submodule.injective_subtype _)
  have hNM₁_le : (N ⊓ M₁).comap N.subtype ≤ N₁_sub := by rwa [Submodule.range_subtype] at hN₁_range
  have hNM₂_le : (N ⊓ M₂).comap N.subtype ≤ N₂_sub := by rwa [Submodule.range_subtype] at hN₂_range
  have hess_N₁ : TauCeti.IsEssential (((N ⊓ M₁).comap N.subtype).comap N₁_sub.subtype) :=
    isEssential_comap_of_envelope_range hN₁_range hEnv_N₁
  have hess_N₂ : TauCeti.IsEssential (((N ⊓ M₂).comap N.subtype).comap N₂_sub.subtype) :=
    isEssential_comap_of_envelope_range hN₂_range hEnv_N₂
  have hN₁₂_disj : Disjoint N₁_sub N₂_sub := by
    have h₁ : ((N ⊓ M₁).comap N.subtype ⊓ N₂_sub).comap N₂_sub.subtype = ⊥ := by
      refine TauCeti.isEssential_iff.mp hess_N₂ _ ?_
      rw [← Submodule.comap_inf]
      refine (Submodule.eq_bot_iff _).mpr fun ⟨y, hy₂⟩ ⟨⟨_, hyM₂⟩, ⟨_, hyM₁⟩, _⟩ ↦ ?_
      exact Subtype.ext (Subtype.ext (Submodule.disjoint_def.mp hM₁₂.disjoint y hyM₁ hyM₂))
    have h₂ : (N ⊓ M₁).comap N.subtype ⊓ N₂_sub = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun y ⟨hy₁, hy₂⟩ ↦ ?_
      have hmem : (⟨y, hy₂⟩ : N₂_sub) ∈
          ((N ⊓ M₁).comap N.subtype ⊓ N₂_sub).comap N₂_sub.subtype := ⟨hy₁, hy₂⟩
      rw [h₁, Submodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    have h₃ : (N₁_sub ⊓ N₂_sub).comap N₁_sub.subtype = ⊥ := by
      refine TauCeti.isEssential_iff.mp hess_N₁ _ ?_
      rw [← Submodule.comap_inf]
      refine (Submodule.eq_bot_iff _).mpr fun ⟨y, hy₁⟩ ⟨hyNM₁, _, hy₂⟩ ↦ ?_
      have hmem : y ∈ (N ⊓ M₁).comap N.subtype ⊓ N₂_sub := ⟨hyNM₁, hy₂⟩
      rw [h₂, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    rw [Submodule.disjoint_def]
    intro y hy₁ hy₂
    have hmem : (⟨y, hy₁⟩ : N₁_sub) ∈ (N₁_sub ⊓ N₂_sub).comap N₁_sub.subtype := ⟨hy₁, hy₂⟩
    rw [h₃, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hN_sum_ess : TauCeti.IsEssential (((N ⊓ M₁) ⊔ (N ⊓ M₂)).comap N.subtype) :=
    TauCeti.isInjectiveEnvelope_subtype_iff.mp
      (hM.isInjectiveEnvelope_inf_sup_inf_of_isCompl hM₁₂ hNN')
  have hN₁₂_inj : Module.Injective Rᵐᵒᵖ ↥(N₁_sub ⊔ N₂_sub) :=
    injective_sup_of_disjoint hN₁₂_disj hEnv_N₁.moduleInjective hEnv_N₂.moduleInjective
  obtain ⟨rN₁₂, hrN₁₂⟩ := hN₁₂_inj.out (N₁_sub ⊔ N₂_sub).subtype (Submodule.injective_subtype _)
    LinearMap.id
  have hcompl_N₁₂ := LinearMap.isCompl_of_proj hrN₁₂
  have hsum_le : ((N ⊓ M₁) ⊔ (N ⊓ M₂)).comap N.subtype ≤ N₁_sub ⊔ N₂_sub := by
    rintro ⟨y, hyN⟩ hy
    obtain ⟨u, hu₁, v, hv₂, huv⟩ := Submodule.mem_sup.mp hy
    have hy_eq : (⟨y, hyN⟩ : N) = ⟨u, hu₁.1⟩ + ⟨v, hv₂.1⟩ := Subtype.ext huv.symm
    rw [hy_eq]
    exact Submodule.add_mem_sup (hNM₁_le hu₁) (hNM₂_le hv₂)
  have hker_rN₁₂ : LinearMap.ker rN₁₂ = ⊥ :=
    TauCeti.isEssential_iff.mp (hN_sum_ess.mono hsum_le) _ hcompl_N₁₂.inf_eq_bot
  have hN₁₂_top : N₁_sub ⊔ N₂_sub = ⊤ := by simpa [hker_rN₁₂] using hcompl_N₁₂.sup_eq_top
  let N₁ : Submodule Rᵐᵒᵖ M := N₁_sub.map N.subtype
  let N₂ : Submodule Rᵐᵒᵖ M := N₂_sub.map N.subtype
  have hN₁_sup_N₂ : N₁ ⊔ N₂ = N := by
    rw [← Submodule.map_sup, hN₁₂_top, Submodule.map_top, Submodule.range_subtype]
  have hN₁_disj_N₂ : Disjoint N₁ N₂ := by
    rw [disjoint_iff, ← Submodule.map_inf N.subtype N.injective_subtype,
      hN₁₂_disj.eq_bot, Submodule.map_bot]
  have hN₂_compl : IsCompl N₂ (N₁ ⊔ N') := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxN₂ hxN₁'
      obtain ⟨n₁, hn₁, n', hn', h_eq⟩ := Submodule.mem_sup.mp hxN₁'
      have hn'N : n' ∈ N := by
        have hsub : n' = x - n₁ := eq_sub_of_add_eq' h_eq
        rw [hsub]
        exact N.sub_mem ((Submodule.map_subtype_le N _) hxN₂) ((Submodule.map_subtype_le N _) hn₁)
      have hn'0 : n' = 0 := Submodule.disjoint_def.mp hNN'.symm.disjoint n' hn' hn'N
      rw [hn'0, add_zero] at h_eq
      exact Submodule.disjoint_def.mp hN₁_disj_N₂.symm x hxN₂ (h_eq ▸ hn₁)
    · rw [codisjoint_iff, ← sup_assoc, sup_comm N₂ N₁, hN₁_sup_N₂, hNN'.sup_eq_top]
  have hN₂_disj_kerφ : Disjoint N₂ (LinearMap.ker φ) := by
    have hcomap_bot : (N₂_sub ⊓ (LinearMap.ker φ).comap N.subtype).comap N₂_sub.subtype = ⊥ := by
      refine TauCeti.isEssential_iff.mp hess_N₂ _ ?_
      rw [← Submodule.comap_inf]
      refine (Submodule.eq_bot_iff _).mpr fun ⟨y, hy₂⟩ ⟨⟨_, hyM₂⟩, _, hyker⟩ ↦ ?_
      exact Subtype.ext (Subtype.ext
        (Submodule.disjoint_def.mp hM₁₂.disjoint y (hkerφ_le_M₁ hyker) hyM₂))
    rw [Submodule.disjoint_def]
    rintro x ⟨y, hy₂, rfl⟩ hxker
    have hmem : (⟨y, hy₂⟩ : N₂_sub) ∈
        (N₂_sub ⊓ (LinearMap.ker φ).comap N.subtype).comap N₂_sub.subtype := ⟨hy₂, hxker⟩
    rw [hcomap_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val (congrArg Subtype.val hmem)
  have hφN₂_inj : Function.Injective (φ ∘ₗ N₂.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ← Submodule.disjoint_iff_comap_eq_bot]
    exact hN₂_disj_kerφ
  have hN₂_inj : Module.Injective Rᵐᵒᵖ N₂ := Module.Injective.of_isCompl hN₂_compl
  let imgN₂ : Submodule Rᵐᵒᵖ M := LinearMap.range (φ ∘ₗ N₂.subtype)
  obtain ⟨rImg, hrImg⟩ := hN₂_inj.out (φ ∘ₗ N₂.subtype) hφN₂_inj LinearMap.id
  have hImg_compl : IsCompl imgN₂ (LinearMap.ker rImg) := by
    let rImg' : M →ₗ[Rᵐᵒᵖ] imgN₂ := (LinearEquiv.ofInjective _ hφN₂_inj).toLinearMap ∘ₗ rImg
    have hrImg' : ∀ x : imgN₂, rImg' x = x := fun ⟨x, b, hb⟩ ↦ by
      apply Subtype.ext
      change (φ ∘ₗ N₂.subtype) (rImg x) = x
      rw [← hb, hrImg b, LinearMap.id_apply]
    have hker : LinearMap.ker rImg' = LinearMap.ker rImg := by
      ext y; simp [rImg', LinearMap.mem_ker]
    exact hker ▸ LinearMap.isCompl_of_proj hrImg'
  have : Module.Injective Rᵐᵒᵖ imgN₂ := Module.Injective.of_isCompl hImg_compl
  let eN₂Img : N₂ ≃ₗ[Rᵐᵒᵖ] imgN₂ := LinearEquiv.ofInjective (φ ∘ₗ N₂.subtype) hφN₂_inj
  have hA_ess : TauCeti.IsEssential ((N₂ ⊓ imgN₂).comap N₂.subtype) :=
    TauCeti.isInjectiveEnvelope_subtype_iff.mp
      (hM.isInjectiveEnvelope_inf_of_equiv hN₂_compl hImg_compl eN₂Img).1
  let A_sub : Submodule Rᵐᵒᵖ N₂ := (N₂ ⊓ imgN₂).comap N₂.subtype
  let A_img : Submodule Rᵐᵒᵖ imgN₂ := (N₂ ⊓ imgN₂).comap imgN₂.subtype
  let φ_N₂ : N₂ →ₗ[Rᵐᵒᵖ] M := φ ∘ₗ N₂.subtype
  let B_sub : Submodule Rᵐᵒᵖ N₂ := A_sub ⊓ (N₂.comap φ_N₂)
  have hB_ess : TauCeti.IsEssential B_sub := by
    have hpre_ess : TauCeti.IsEssential (N₂.comap φ_N₂) := by
      have hEq : N₂.comap φ_N₂ = A_img.map eN₂Img.symm.toLinearMap := by
        ext x
        simp only [φ_N₂, A_img, Submodule.mem_comap, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mem_inf, Submodule.mem_map]
        constructor
        · intro hxN₂
          have hxImg : φ x ∈ imgN₂ := ⟨x, rfl⟩
          refine ⟨⟨φ x, hxImg⟩, ⟨hxN₂, hxImg⟩, ?_⟩
          apply eN₂Img.injective
          rw [LinearEquiv.coe_toLinearMap, eN₂Img.apply_symm_apply]
          rfl
        · rintro ⟨⟨y, hyImg⟩, ⟨hyN₂, _⟩, hxy⟩
          have hx_eq : eN₂Img x = ⟨y, hyImg⟩ := by
            rw [← hxy, LinearEquiv.coe_toLinearMap, eN₂Img.apply_symm_apply]
          have hval : φ x = y := congrArg Subtype.val hx_eq
          exact hval ▸ hyN₂
      rw [hEq, TauCeti.isEssential_map_equiv_iff]
      exact TauCeti.isInjectiveEnvelope_subtype_iff.mp
        (hM.isInjectiveEnvelope_inf_of_equiv hN₂_compl hImg_compl eN₂Img).2
    exact hA_ess.inf hpre_ess
  let φ_B : B_sub →ₗ[Rᵐᵒᵖ] N₂ :=
    (φ_N₂ ∘ₗ B_sub.subtype).codRestrict N₂ fun ⟨_, hb⟩ ↦ hb.2
  obtain ⟨ψ, hψ⟩ := hN₂_inj.out B_sub.subtype (Submodule.injective_subtype _) φ_B
  let πN₂ : M →ₗ[Rᵐᵒᵖ] N₂ := N₂.projectionOnto (N₁ ⊔ N') hN₂_compl
  let ψ' : Module.End Rᵐᵒᵖ M := N₂.subtype ∘ₗ ψ ∘ₗ πN₂
  have hψ'_range : LinearMap.range ψ' ≤ N :=
    (LinearMap.range_comp_le_range _ _).trans
      (by rw [Submodule.range_subtype]; exact le_sup_right.trans hN₁_sup_N₂.le)
  obtain ⟨k, hψ'_eq⟩ := (Module.End.mem_mul_top_iff_range_le he).mpr hψ'_range
  have hψ'I : ψ' ∈ I := hψ'_eq ▸ hmul_right heI k
  have hdiff_J : φ * e - ψ' ∈ Ring.jacobson S := by
    rw [Module.End.mem_jacobson_iff_isEssential_ker]
    let K₁ : Submodule Rᵐᵒᵖ M := LinearMap.ker φ ⊓ N₁
    let K₂ : Submodule Rᵐᵒᵖ M := B_sub.map N₂.subtype
    have hK₁_ess_N₁ : TauCeti.IsEssential (K₁.comap N₁.subtype) := by
      have hkerφ_ess_M₁ : TauCeti.IsEssential ((LinearMap.ker φ).comap M₁.subtype) :=
        isEssential_comap_of_envelope_range hM₁_range hEnv_M₁
      rw [TauCeti.isEssential_comap_subtype_iff] at hess_N₁ hkerφ_ess_M₁ ⊢
      intro x hxN₁ hx0
      obtain ⟨y, hyN₁_sub, rfl⟩ := hxN₁
      have hy0 : y ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
      obtain ⟨s₁, hs₁, hs₁0⟩ := hess_N₁ y hyN₁_sub hy0
      have hs₁_val0 : ((s₁ • y : N) : M) ≠ 0 := fun h ↦ hs₁0 (Subtype.ext h)
      obtain ⟨s₂, hs₂, hs₂0⟩ := hkerφ_ess_M₁ ((s₁ • y : N) : M) hs₁.2 hs₁_val0
      refine ⟨s₂ * s₁, ?_, ?_⟩
      · refine ⟨?_, N₁.smul_mem (s₂ * s₁) ⟨y, hyN₁_sub, rfl⟩⟩
        rw [mul_smul]
        exact hs₂
      · rw [mul_smul]
        exact hs₂0
    have hK₂_ess_N₂ : TauCeti.IsEssential (K₂.comap N₂.subtype) := by
      rwa [Submodule.comap_map_eq_of_injective N₂.injective_subtype B_sub]
    have hsum_ess : TauCeti.IsEssential ((K₁ ⊔ K₂) ⊔ N') :=
      isEssential_sup3_of_isCompl hNN' hN₁_sup_N₂ hN₁_disj_N₂ inf_le_right
        (Submodule.map_subtype_le N₂ _) hK₁_ess_N₁ hK₂_ess_N₂
    refine hsum_ess.mono (sup_le (sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)) (fun x hx ↦ ?_))
    · rw [LinearMap.mem_ker]
      change φ (e x) - ψ' x = 0
      have hxN : x ∈ N := (le_sup_left.trans hN₁_sup_N₂.le) hx.2
      obtain ⟨y, rfl⟩ := hxN
      have hey : e (e y) = e y := LinearMap.congr_fun he.eq y
      have hπ0 : πN₂ (e y) = 0 :=
        Submodule.projectionOnto_apply_of_mem_right hN₂_compl (Submodule.mem_sup_left hx.2)
      have hψ'0 : ψ' (e y) = 0 := by
        change N₂.subtype (ψ (πN₂ (e y))) = 0
        rw [hπ0, map_zero, map_zero]
      rw [hey, LinearMap.mem_ker.mp hx.1, hψ'0, sub_self]
    · obtain ⟨b, hbB, rfl⟩ := hx
      rw [LinearMap.mem_ker]
      change φ (e (b : M)) - ψ' (b : M) = 0
      have hbN : (b : M) ∈ N := (le_sup_right.trans hN₁_sup_N₂.le) b.2
      obtain ⟨y, hy⟩ := hbN
      have heb : e (b : M) = (b : M) := by rw [← hy]; exact LinearMap.congr_fun he.eq y
      have hπb : πN₂ (b : M) = b := Submodule.projectionOnto_apply_of_mem_left hN₂_compl b.2
      have hψb : (ψ b : M) = φ (b : M) := congrArg Subtype.val (hψ ⟨b, hbB⟩)
      have hψ'b : ψ' (b : M) = φ (b : M) := by
        change (ψ (πN₂ (b : M)) : M) = φ (b : M)
        rw [hπb, hψb]
      rw [heb, hψ'b, sub_self]
    · rw [LinearMap.mem_ker]
      change φ (e x) - ψ' x = 0
      have hex : e x = 0 := LinearMap.mem_ker.mp hx
      have hπ0 : πN₂ x = 0 :=
        Submodule.projectionOnto_apply_of_mem_right hN₂_compl (Submodule.mem_sup_right hx)
      have hψ'0 : ψ' x = 0 := by
        change N₂.subtype (ψ (πN₂ x)) = 0
        rw [hπ0, map_zero, map_zero]
      rw [hex, map_zero, hψ'0, sub_self]
  have hdiff_I : φ * e - ψ' ∈ I := hJI _ hdiff_J
  simpa [sub_add_cancel] using I.add_mem hdiff_I hψ'I

/-- Right-ideal two-sidedness above the Jacobson radical, formulated for `I : Ideal Sᵐᵒᵖ`: if
`M` is a square-free injective right `R`-module, every right ideal `I` of `S = Module.End Rᵐᵒᵖ M`
containing `J(S)` (`Ring.jacobson Sᵐᵒᵖ ≤ I`) is a two-sided ideal. -/
theorem isTwoSided_rightIdeal_op_of_jacobson_le [Module.Injective Rᵐᵒᵖ M]
    (hM : Module.IsSquareFree Rᵐᵒᵖ M) {I : Ideal (Module.End Rᵐᵒᵖ M)ᵐᵒᵖ}
    (hJI : Ring.jacobson (Module.End Rᵐᵒᵖ M)ᵐᵒᵖ ≤ I) :
    I.IsTwoSided := by
  let S := Module.End Rᵐᵒᵖ M
  let φ_op : Submodule Sᵐᵒᵖ S ≃o Ideal Sᵐᵒᵖ :=
    Submodule.orderIsoMapComap (MulOpposite.opLinearEquiv Sᵐᵒᵖ)
  have hJ_sub : ∀ j ∈ Ring.jacobson S, j ∈ φ_op.symm I := fun j hj ↦ by
    have hj_op : MulOpposite.op j ∈ Ring.jacobson Sᵐᵒᵖ := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
      intro y
      have hu : IsUnit (1 + j * y.unop) :=
        (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hj) y.unop
      obtain ⟨u, hu_eq⟩ := hu
      refine ⟨⟨1 + y * MulOpposite.op j, MulOpposite.op (↑u⁻¹), ?_, ?_⟩, rfl⟩
      · apply MulOpposite.unop_injective
        change u⁻¹ * (1 + j * y.unop) = 1
        rw [← hu_eq, Units.inv_mul]
      · apply MulOpposite.unop_injective
        change (1 + j * y.unop) * u⁻¹ = 1
        rw [← hu_eq, Units.mul_inv]
    exact hJI hj_op
  refine ⟨fun {x} y hx ↦ ?_⟩
  induction x using MulOpposite.rec' with | _ x =>
  induction y using MulOpposite.rec' with | _ y =>
  rw [← MulOpposite.op_mul]
  exact mul_mem_rightIdeal_of_jacobson_le hM hJ_sub y hx

/-- Corollary of `mul_mem_rightIdeal_of_jacobson_le`: if an injective right `R`-module `M` is
square-free, then `Module.End Rᵐᵒᵖ M` is right quasi-duo. -/
theorem isRightQuasiDuo_end_of_isSquareFree [Module.Injective Rᵐᵒᵖ M]
    (hM : Module.IsSquareFree Rᵐᵒᵖ M) : Ring.IsRightQuasiDuo (Module.End Rᵐᵒᵖ M) := by
  rw [Ring.isRightQuasiDuo_iff]
  intro I hI
  refine isTwoSided_rightIdeal_op_of_jacobson_le hM ?_
  rw [← Ideal.jacobson_bot]
  exact sInf_le ⟨bot_le, hI⟩

/-- Osofsky–Utumi left-congruence lemma modulo `J(S)`: for an injective right `R`-module `M` and
`f, g ∈ S = Module.End Rᵐᵒᵖ M`, `g = h * f + j` for some `h ∈ S` and `j ∈ J(S)` if and only if
`ker f ⊓ A ≤ ker g` for some essential submodule `A` of `M`. -/
theorem exists_eq_mul_add_mem_jacobson_iff_op [Module.Injective Rᵐᵒᵖ M]
    {f g : Module.End Rᵐᵒᵖ M} :
    (∃ (h j : Module.End Rᵐᵒᵖ M),
      j ∈ Ring.jacobson (Module.End Rᵐᵒᵖ M) ∧ g = h * f + j) ↔
      ∃ A : Submodule Rᵐᵒᵖ M, TauCeti.IsEssential A ∧ LinearMap.ker f ⊓ A ≤ LinearMap.ker g :=
  Module.End.exists_sub_mul_mem_jacobson_iff_exists_isEssential_ker_inf_le

private lemma isEssential_map_sup_of_isCompl {N₁ N₂ : Submodule Rᵐᵒᵖ M}
    (hN₁₂ : IsCompl N₁ N₂) {A : Submodule Rᵐᵒᵖ N₁} (hA : TauCeti.IsEssential A) :
    TauCeti.IsEssential (A.map N₁.subtype ⊔ N₂) := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro x hx0
  have hx_top : x ∈ N₁ ⊔ N₂ := hN₁₂.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp hx_top
  by_cases hn₁0 : n₁ = 0
  · refine ⟨1, ?_, by simpa [hn₁0] using hx0⟩
    simpa [hn₁0] using Submodule.mem_sup_right hn₂
  · have hn₁_sub0 : (⟨n₁, hn₁⟩ : N₁) ≠ 0 := fun h ↦ hn₁0 (congrArg Subtype.val h)
    obtain ⟨s, hsA, hs0⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp hA ⟨n₁, hn₁⟩ hn₁_sub0
    refine ⟨s, ?_, ?_⟩
    · rw [smul_add]
      exact Submodule.add_mem_sup ⟨s • ⟨n₁, hn₁⟩, hsA, rfl⟩ (N₂.smul_mem s hn₂)
    · intro hsum0
      rw [smul_add] at hsum0
      have hsn₂0 : s • n₂ = 0 := by
        have hin : s • n₂ ∈ N₁ ⊓ N₂ :=
          ⟨eq_neg_of_add_eq_zero_right hsum0 ▸ N₁.neg_mem (N₁.smul_mem s hn₁),
           N₂.smul_mem s hn₂⟩
        rwa [hN₁₂.inf_eq_bot, Submodule.mem_bot] at hin
      rw [hsn₂0, add_zero] at hsum0
      exact hs0 (Subtype.ext hsum0)

/-- If `M` is a square-free injective right `R`-module, then every left ideal `I` of
`S = Module.End Rᵐᵒᵖ M` containing `J(S)` is a two-sided ideal of `S`. -/
theorem isTwoSided_leftIdeal_of_jacobson_le [Module.Injective Rᵐᵒᵖ M]
    (hM : Module.IsSquareFree Rᵐᵒᵖ M) {I : Ideal (Module.End Rᵐᵒᵖ M)}
    (hJI : Ring.jacobson (Module.End Rᵐᵒᵖ M) ≤ I) :
    I.IsTwoSided := by
  let S := Module.End Rᵐᵒᵖ M
  refine ⟨fun {f} φ hf ↦ ?_⟩
  obtain ⟨e, g, h, i, j, he, hi, hj, he_eq, hf_eq⟩ :=
    Module.End.exists_isIdempotentElem_eq_mul_add_mem_jacobson_left f
  have heI : e ∈ I := he_eq ▸ I.add_mem (I.mul_mem_left g hf) (hJI hi)
  have hjφ_J : j * φ ∈ Ring.jacobson S := by
    rw [← Ideal.jacobson_bot] at hj ⊢
    exact @Ideal.IsTwoSided.mul_mem_of_left S _ _ inferInstance j φ hj
  suffices heφ : e * φ ∈ I by
    have hdecomp : f * φ = h * (e * φ) + j * φ := by rw [hf_eq, add_mul, mul_assoc]
    exact hdecomp ▸ I.add_mem (I.mul_mem_left h heφ) (hJI hjφ_J)
  let N₁ : Submodule Rᵐᵒᵖ M := LinearMap.ker e
  let N₂ : Submodule Rᵐᵒᵖ M := LinearMap.range e
  have hN₁₂ : IsCompl N₁ N₂ := (LinearMap.IsIdempotentElem.isCompl he).symm
  let πN₂ : M →ₗ[Rᵐᵒᵖ] N₂ := N₂.projectionOnto N₁ hN₁₂.symm
  let ψ : N₁ →ₗ[Rᵐᵒᵖ] N₂ := πN₂ ∘ₗ φ ∘ₗ N₁.subtype
  let A_sub : Submodule Rᵐᵒᵖ N₁ := LinearMap.ker ψ
  have hN₁_inj : Module.Injective Rᵐᵒᵖ N₁ := Module.Injective.of_isCompl hN₁₂
  have hN₂_inj : Module.Injective Rᵐᵒᵖ N₂ := Module.Injective.of_isCompl hN₁₂.symm
  obtain ⟨N₁', hN₁'_range, hEnv_N₁'⟩ :=
    A_sub.subtype.exists_isInjectiveEnvelope_submodule (Submodule.injective_subtype _)
  have hA_le_N₁' : A_sub ≤ N₁' := by rwa [Submodule.range_subtype] at hN₁'_range
  have : Module.Injective Rᵐᵒᵖ N₁' := hEnv_N₁'.moduleInjective
  obtain ⟨rN₁', hrN₁'⟩ := this.out N₁'.subtype (Submodule.injective_subtype _) LinearMap.id
  let N₁'' : Submodule Rᵐᵒᵖ N₁ := LinearMap.ker rN₁'
  have hN₁'_compl : IsCompl N₁' N₁'' := LinearMap.isCompl_of_proj hrN₁'
  have hψ_inj : Function.Injective (ψ ∘ₗ N₁''.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ← Submodule.disjoint_iff_comap_eq_bot,
      Submodule.disjoint_def]
    intro x hx'' hxA
    exact Submodule.disjoint_def.mp hN₁'_compl.symm.disjoint x hx'' (hA_le_N₁' hxA)
  have hN₁''_inj : Module.Injective Rᵐᵒᵖ N₁'' := Module.Injective.of_isCompl hN₁'_compl.symm
  obtain ⟨rC, hrC⟩ := hN₁''_inj.out (ψ ∘ₗ N₁''.subtype) hψ_inj LinearMap.id
  let C_sub : Submodule Rᵐᵒᵖ N₂ := LinearMap.range (ψ ∘ₗ N₁''.subtype)
  have hC_compl : IsCompl C_sub (LinearMap.ker rC) := by
    let rC' : N₂ →ₗ[Rᵐᵒᵖ] C_sub := (LinearEquiv.ofInjective _ hψ_inj).toLinearMap ∘ₗ rC
    have hrC' : ∀ x : C_sub, rC' x = x := fun ⟨x, b, hb⟩ ↦ by
      apply Subtype.ext
      change (ψ ∘ₗ N₁''.subtype) (rC x) = x
      rw [← hb, hrC b, LinearMap.id_apply]
    have hker : LinearMap.ker rC' = LinearMap.ker rC := by ext y; simp [rC', LinearMap.mem_ker]
    exact hker ▸ LinearMap.isCompl_of_proj hrC'
  let B' : Submodule Rᵐᵒᵖ M := N₁''.map N₁.subtype
  let C' : Submodule Rᵐᵒᵖ M := C_sub.map N₂.subtype
  have hBC'_disj : B' ⊓ C' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxB, hxC⟩
    exact Submodule.disjoint_def.mp hN₁₂.disjoint x
      ((Submodule.map_subtype_le N₁ _) hxB) ((Submodule.map_subtype_le N₂ _) hxC)
  let K_compl : Submodule Rᵐᵒᵖ M := N₁'.map N₁.subtype ⊔ (LinearMap.ker rC).map N₂.subtype
  have hN₁_split : N₁'.map N₁.subtype ⊔ B' = N₁ := by
    rw [← Submodule.map_sup, hN₁'_compl.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hN₁_disj : Disjoint (N₁'.map N₁.subtype) B' := by
    rw [disjoint_iff, ← Submodule.map_inf N₁.subtype N₁.injective_subtype,
      hN₁'_compl.inf_eq_bot, Submodule.map_bot]
  have hN₂_split : C' ⊔ (LinearMap.ker rC).map N₂.subtype = N₂ := by
    rw [← Submodule.map_sup, hC_compl.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  have hN₂_disj : Disjoint C' ((LinearMap.ker rC).map N₂.subtype) := by
    rw [disjoint_iff, ← Submodule.map_inf N₂.subtype N₂.injective_subtype,
      hC_compl.inf_eq_bot, Submodule.map_bot]
  have hBC_compl : IsCompl (B' ⊔ C') K_compl := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxBC hxK
      obtain ⟨b, hbB, c, hcC, rfl⟩ := Submodule.mem_sup.mp hxBC
      obtain ⟨n₁', hn₁', d, hdD, h_eq⟩ := Submodule.mem_sup.mp hxK
      have hsub : b - n₁' = d - c := sub_eq_sub_iff_add_eq_add.mpr (by rw [← h_eq, add_comm])
      have hbn_zero : b - n₁' = 0 := Submodule.disjoint_def.mp hN₁₂.disjoint _
        (N₁.sub_mem ((Submodule.map_subtype_le N₁ _) hbB) ((Submodule.map_subtype_le N₁ _) hn₁'))
        (hsub ▸ N₂.sub_mem ((Submodule.map_subtype_le N₂ _) hdD)
          ((Submodule.map_subtype_le N₂ _) hcC))
      have hbn : b = n₁' := sub_eq_zero.mp hbn_zero
      have hb0 : b = 0 := Submodule.disjoint_def.mp hN₁_disj.symm b hbB (hbn ▸ hn₁')
      rw [hb0, zero_add] at h_eq ⊢
      have hdc : d = c := by
        have hn₁'0 : n₁' = 0 := hbn.symm.trans hb0
        rwa [hn₁'0, zero_add] at h_eq
      exact Submodule.disjoint_def.mp hN₂_disj c hcC (hdc ▸ hdD)
    · rw [codisjoint_iff_le_sup, top_le_iff, eq_top_iff]
      intro x _
      have hx_top : x ∈ N₁ ⊔ N₂ := hN₁₂.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨n₁, hn₁, n₂, hn₂, rfl⟩ := Submodule.mem_sup.mp hx_top
      have hn₁' : n₁ ∈ N₁'.map N₁.subtype ⊔ B' := hN₁_split.symm ▸ hn₁
      obtain ⟨n₁', hn₁'m, b, hb, rfl⟩ := Submodule.mem_sup.mp hn₁'
      have hn₂' : n₂ ∈ C' ⊔ (LinearMap.ker rC).map N₂.subtype := hN₂_split.symm ▸ hn₂
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hn₂'
      rw [show (n₁' + b) + (c + d) = (b + c) + (n₁' + d) by abel]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup hb hc) (Submodule.add_mem_sup hn₁'m hd)
  let eB : N₁'' ≃ₗ[Rᵐᵒᵖ] B' := N₁''.equivMapOfInjective N₁.subtype N₁.injective_subtype
  let eBC : N₁'' ≃ₗ[Rᵐᵒᵖ] C_sub := LinearEquiv.ofInjective (ψ ∘ₗ N₁''.subtype) hψ_inj
  let eC : C_sub ≃ₗ[Rᵐᵒᵖ] C' := C_sub.equivMapOfInjective N₂.subtype N₂.injective_subtype
  have hB'_bot : B' = ⊥ := hM B' C' K_compl hBC'_disj hBC_compl ⟨eB.symm.trans (eBC.trans eC)⟩
  have hN₁''_bot : N₁'' = ⊥ := by
    refine (Submodule.eq_bot_iff N₁'').mpr fun y hy ↦ ?_
    have hy' : (y : M) ∈ B' := ⟨y, hy, rfl⟩
    rw [hB'_bot, Submodule.mem_bot] at hy'
    exact Subtype.ext hy'
  have hN₁'_top : N₁' = ⊤ := by simpa [hN₁''_bot] using hN₁'_compl.sup_eq_top
  have hA_ess_N₁ : TauCeti.IsEssential A_sub := by
    have hess' := hN₁'_top ▸ isEssential_comap_of_envelope_range hN₁'_range hEnv_N₁'
    rw [TauCeti.isEssential_comap_subtype_iff] at hess'
    exact TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx0 ↦ hess' x trivial hx0
  let A_M : Submodule Rᵐᵒᵖ M := A_sub.map N₁.subtype ⊔ N₂
  have hAM_ess : TauCeti.IsEssential A_M := isEssential_map_sup_of_isCompl hN₁₂ hA_ess_N₁
  have hker_le : LinearMap.ker e ⊓ A_M ≤ LinearMap.ker (e * φ) := by
    rintro x ⟨hxN₁, hxAM⟩
    obtain ⟨a, ⟨y, hyA, rfl⟩, n₂, hn₂, hay⟩ := Submodule.mem_sup.mp hxAM
    have hn₂0 : n₂ = 0 := by
      have hin : n₂ ∈ N₁ ⊓ N₂ := ⟨eq_sub_of_add_eq' hay ▸ N₁.sub_mem hxN₁ y.2, hn₂⟩
      rwa [hN₁₂.inf_eq_bot, Submodule.mem_bot] at hin
    rw [hn₂0, add_zero] at hay
    subst hay
    have hπ0 : πN₂ (φ (y : M)) = 0 := hyA
    exact (Submodule.projectionOnto_apply_eq_zero_iff hN₁₂.symm).mp hπ0
  obtain ⟨h', j', hj', heφ_eq⟩ := exists_eq_mul_add_mem_jacobson_iff_op.mpr ⟨A_M, hAM_ess, hker_le⟩
  exact heφ_eq ▸ I.add_mem (I.mul_mem_left h' heI) (hJI hj')

/-- Corollary of `isTwoSided_leftIdeal_of_jacobson_le`: if an injective right `R`-module `M` is
square-free, then `Module.End Rᵐᵒᵖ M` is left quasi-duo. -/
theorem isLeftQuasiDuo_end_of_isSquareFree [Module.Injective Rᵐᵒᵖ M]
    (hM : Module.IsSquareFree Rᵐᵒᵖ M) : Ring.IsLeftQuasiDuo (Module.End Rᵐᵒᵖ M) := by
  rw [Ring.isLeftQuasiDuo_iff]
  intro I hI
  refine isTwoSided_leftIdeal_of_jacobson_le hM fun j hj ↦ ?_
  rw [← Ideal.jacobson_bot] at hj
  exact Ideal.mem_sInf.mp hj ⟨bot_le, hI⟩

/-- **Bien's main theorem**: for any injective right `R`-module `M`, its endomorphism ring
`Module.End Rᵐᵒᵖ M` is quasi-duo if and only if `M` is square-free. -/
theorem isQuasiDuo_end_iff_isSquareFree [Module.Injective Rᵐᵒᵖ M] :
    Ring.IsQuasiDuo (Module.End Rᵐᵒᵖ M) ↔ Module.IsSquareFree Rᵐᵒᵖ M :=
  ⟨fun h ↦ isSquareFree_of_isLeftQuasiDuo_end h.toIsLeftQuasiDuo,
   fun h ↦ { toIsLeftQuasiDuo := isLeftQuasiDuo_end_of_isSquareFree h
             toIsRightQuasiDuo := isRightQuasiDuo_end_of_isSquareFree h }⟩

/-- Left-sided equivalence: for an injective right `R`-module `M`, `Module.End Rᵐᵒᵖ M` is left
quasi-duo if and only if `M` is square-free. -/
theorem isLeftQuasiDuo_end_iff_isSquareFree [Module.Injective Rᵐᵒᵖ M] :
    Ring.IsLeftQuasiDuo (Module.End Rᵐᵒᵖ M) ↔ Module.IsSquareFree Rᵐᵒᵖ M :=
  ⟨isSquareFree_of_isLeftQuasiDuo_end, isLeftQuasiDuo_end_of_isSquareFree⟩

/-- Right-sided equivalence: for an injective right `R`-module `M`, `Module.End Rᵐᵒᵖ M` is right
quasi-duo if and only if `M` is square-free. -/
theorem isRightQuasiDuo_end_iff_isSquareFree [Module.Injective Rᵐᵒᵖ M] :
    Ring.IsRightQuasiDuo (Module.End Rᵐᵒᵖ M) ↔ Module.IsSquareFree Rᵐᵒᵖ M :=
  ⟨isSquareFree_of_isRightQuasiDuo_end, isRightQuasiDuo_end_of_isSquareFree⟩

end Sufficiency

end Papers.arxiv_1309_0409
