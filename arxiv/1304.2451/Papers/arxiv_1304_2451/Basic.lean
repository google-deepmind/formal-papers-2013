module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro Cioletti, José Antônio Freitas,
   Dimas José Gonçalves, "Multihomogeneous Normed Algebras and Polynomial Identities",
   arXiv:1304.2451 (v1), https://arxiv.org/abs/1304.2451. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1304_2451.Defs
public import TauCeti.Analysis.Normed.Ring.Completion

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Basic Results on Multihomogeneous Normed Algebras and Completions

This module formalizes the Section 1–3 structural results of Cioletti–Freitas–Gonçalves
(`arXiv:1304.2451v1`) inside `namespace Papers.«arxiv-1304.2451»`:

1. **The $\ell^1$ MN-algebra witness (`l1FreeNorm`)**: the norm `∑ m, ‖α_m‖` on
   `NonUnitalFreeAlgebra F ℕ` is a multihomogeneous algebra norm
   (`isMultihomogeneousNorm_l1FreeNorm`) inducing a nontrivial normed structure
   (`instNontrivialWithL1FreeNorm`).
2. **Completion invariance of polynomial identities (Proposition 1, `identities-of-C(A)`)**:
   `coeCompletionNonUnitalAlgHom`, `satisfiesPoly_completion_iff`,
   `ordinaryTIdeal_completion_eq`, `isPI_completion_iff`, and `identities_of_completion_of_isPI`.
3. **Padding/truncation conventions and component convergence (Lemma 8,
   `multihomogenous-convergence`)**: `tupleMultidegreePart_eq_truncate`,
   `tupleMultidegreePart_eq_pad`, `tendsto_multidegreePart_of_isMultihomogeneousNorm`, and
   `tendsto_tupleMultidegreePart_of_isMultihomogeneousNorm`.
4. **Closedness of `Id(A)` in an MN-algebra (Proposition 9, `prop-multigraded`)**:
   `isClosed_idIdeal`, `isClosed_idIdeal_and_ne_bot_of_isPI`, and the quotient-norm formula
   `quotient_norm_eq`.

## Main declarations

- `Papers.«arxiv-1304.2451».l1FreeNorm`,
  `Papers.«arxiv-1304.2451».isMultihomogeneousNorm_l1FreeNorm`
- `Papers.«arxiv-1304.2451».coeCompletionNonUnitalAlgHom`,
  `Papers.«arxiv-1304.2451».ordinaryTIdeal_completion_eq`,
  `Papers.«arxiv-1304.2451».isPI_completion_iff`,
  `Papers.«arxiv-1304.2451».identities_of_completion_of_isPI`
- `Papers.«arxiv-1304.2451».tupleMultidegreePart_eq_truncate`,
  `Papers.«arxiv-1304.2451».tupleMultidegreePart_eq_pad`,
  `Papers.«arxiv-1304.2451».tendsto_multidegreePart_of_isMultihomogeneousNorm`,
  `Papers.«arxiv-1304.2451».tendsto_tupleMultidegreePart_of_isMultihomogeneousNorm`
- `Papers.«arxiv-1304.2451».isClosed_idIdeal`,
  `Papers.«arxiv-1304.2451».isClosed_idIdeal_and_ne_bot_of_isPI`,
  `Papers.«arxiv-1304.2451».quotient_norm_eq`

## Source correspondence

- `main.tex` (`arXiv:1304.2451v1`):
  - Example (`L214-L217`): `l1FreeNorm`, `isMultihomogeneousNorm_l1FreeNorm`.
  - Proposition 1 (`\ref{identities-of-C(A)}`, `L189-L191`, `L326-L332`):
    `ordinaryTIdeal_completion_eq`, `identities_of_completion_of_isPI`.
  - Padding/truncation conventions (`L334-L339`): `tupleMultidegreePart_eq_truncate`,
    `tupleMultidegreePart_eq_pad`.
  - Lemma 8 (`\ref{multihomogenous-convergence}`, `L342-L347`, `L350-L355`):
    `tendsto_multidegreePart_of_isMultihomogeneousNorm`,
    `tendsto_tupleMultidegreePart_of_isMultihomogeneousNorm`.
  - Proposition 9 (`\ref{prop-multigraded}`, `L357-L377`) & quotient norm (`L379-L382`):
    `isClosed_idIdeal`, `isClosed_idIdeal_and_ne_bot_of_isPI`, `quotient_norm_eq`.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_1304_2451

/-! ### 1. The l¹ MN-algebra norm on NonUnitalFreeAlgebra F ℕ -/

section L1FreeNorm

private noncomputable def l1Sum {F : Type*} [NormedField F] (f : NonUnitalFreeAlgebra F ℕ) : ℝ :=
  ∑ w ∈ f.coeff.support, ‖f.coeff w‖

private lemma l1Sum_eq_sum_of_subset {F : Type*} [NormedField F] (f : NonUnitalFreeAlgebra F ℕ)
    {s : Finset (FreeSemigroup ℕ)} (hs : f.coeff.support ⊆ s) :
    l1Sum f = ∑ w ∈ s, ‖f.coeff w‖ := by
  unfold l1Sum
  refine Finset.sum_subset hs fun w _ hnot ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hnot, norm_zero]

private lemma l1Sum_add_le {F : Type*} [NormedField F] (f g : NonUnitalFreeAlgebra F ℕ) :
    l1Sum (f + g) ≤ l1Sum f + l1Sum g := by
  classical
  let s := f.coeff.support ∪ g.coeff.support
  have hfg : (f + g).coeff.support ⊆ s := by
    intro w hw
    rw [Finsupp.mem_support_iff] at hw
    by_cases hf : f.coeff w = 0
    · refine Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr fun hg ↦ hw ?_)
      simp [MonoidAlgebra.coeff_add, hf, hg]
    · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hf)
  rw [l1Sum_eq_sum_of_subset (f + g) hfg, l1Sum_eq_sum_of_subset f Finset.subset_union_left,
    l1Sum_eq_sum_of_subset g Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact norm_add_le _ _

private lemma l1Sum_finset_sum_le {F ι : Type*} [NormedField F] (s : Finset ι)
    (φ : ι → NonUnitalFreeAlgebra F ℕ) :
    l1Sum (∑ i ∈ s, φ i) ≤ ∑ i ∈ s, l1Sum (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Sum]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1Sum_add_le _ _).trans (add_le_add le_rfl ih)

private lemma l1Sum_single {F : Type*} [NormedField F] (w : FreeSemigroup ℕ) (c : F) :
    l1Sum (MonoidAlgebra.single w c : NonUnitalFreeAlgebra F ℕ) = ‖c‖ := by
  classical
  by_cases hc : c = 0
  · subst hc; simp [l1Sum]
  · have hsub : (MonoidAlgebra.single w c : NonUnitalFreeAlgebra F ℕ).coeff.support ⊆ {w} := by
      intro u hu
      rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hu
      by_cases hwu : w = u
      · subst hwu; simp
      · exact absurd (ite_eq_right hwu) hu
    rw [l1Sum_eq_sum_of_subset _ hsub, Finset.sum_singleton, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same]

/-- The $\ell^1$ algebra norm `‖∑_m α_m m‖ = ∑_m ‖α_m‖` on `NonUnitalFreeAlgebra F ℕ`. -/
noncomputable def l1FreeNorm (F : Type*) [NormedField F] :
    NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ) where
  toFun := l1Sum
  map_zero' := by simp [l1Sum]
  add_le' := l1Sum_add_le
  neg' f := by
    unfold l1Sum
    have hsupp : (-f).coeff.support = f.coeff.support := by
      ext w; simp [MonoidAlgebra.coeff_neg]
    rw [hsupp]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [MonoidAlgebra.coeff_neg]
  mul_le' f g := by
    classical
    have hdecomp : ∀ h : NonUnitalFreeAlgebra F ℕ,
        h = ∑ w ∈ h.coeff.support, MonoidAlgebra.single w (h.coeff w) := fun h ↦ by
      ext u
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hu : u ∈ h.coeff.support
      · rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hwu; simp [MonoidAlgebra.coeff_single, hwu]
        · exact fun hnot ↦ absurd hu hnot
      · rw [Finsupp.notMem_support_iff.mp hu]
        exact (Finset.sum_eq_zero fun w hw ↦ by
          simp [MonoidAlgebra.coeff_single, show w ≠ u from fun he ↦ hu (he ▸ hw)]).symm
    have hmul : f * g = ∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
        (MonoidAlgebra.single (u * v) (f.coeff u * g.coeff v) :
          NonUnitalFreeAlgebra F ℕ) := by
      conv_lhs => rw [hdecomp f, hdecomp g]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [MonoidAlgebra.single_mul_single]
    calc
      l1Sum (f * g) = l1Sum (∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
          (MonoidAlgebra.single (u * v) (f.coeff u * g.coeff v) :
            NonUnitalFreeAlgebra F ℕ)) := by rw [hmul]
      _ ≤ ∑ u ∈ f.coeff.support, l1Sum (∑ v ∈ g.coeff.support,
          (MonoidAlgebra.single (u * v) (f.coeff u * g.coeff v) :
            NonUnitalFreeAlgebra F ℕ)) := l1Sum_finset_sum_le _ _
      _ ≤ ∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
          l1Sum (MonoidAlgebra.single (u * v) (f.coeff u * g.coeff v) :
            NonUnitalFreeAlgebra F ℕ) :=
          Finset.sum_le_sum fun u _ ↦ l1Sum_finset_sum_le _ _
      _ = ∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support, ‖f.coeff u‖ * ‖g.coeff v‖ := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [l1Sum_single, norm_mul]
      _ = l1Sum f * l1Sum g := by
          unfold l1Sum
          exact (Finset.sum_mul_sum _ _ _ _).symm
  eq_zero_of_map_eq_zero' f hf := by
    unfold l1Sum at hf
    have hzero : ∀ w ∈ f.coeff.support, ‖f.coeff w‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp hf
    ext w
    rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hw : w ∈ f.coeff.support
    · exact norm_eq_zero.mp (hzero w hw)
    · exact Finsupp.notMem_support_iff.mp hw
  smul' r f := by
    by_cases hr : r = 0
    · subst hr; simp [l1Sum]
    · have hsub : (r • f).coeff.support ⊆ f.coeff.support := by
        intro w hw
        rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          smul_eq_mul] at hw
        exact Finsupp.mem_support_iff.mpr fun h0 ↦ hw (by rw [h0, mul_zero])
      rw [l1Sum_eq_sum_of_subset (r • f) hsub]
      unfold l1Sum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]

/-- Definitional formula for `l1FreeNorm F f`. -/
theorem l1FreeNorm_def (F : Type*) [NormedField F] (f : NonUnitalFreeAlgebra F ℕ) :
    l1FreeNorm F f = ∑ w ∈ f.coeff.support, ‖f.coeff w‖ := by
  change l1Sum f = _
  unfold l1Sum; rfl

@[simp]
theorem l1FreeNorm_single (F : Type*) [NormedField F] (w : FreeSemigroup ℕ) (c : F) :
    l1FreeNorm F (MonoidAlgebra.single w c) = ‖c‖ :=
  l1Sum_single w c

@[simp]
theorem l1FreeNorm_of (F : Type*) [NormedField F] (x : ℕ) :
    l1FreeNorm F (NonUnitalFreeAlgebra.of x) = 1 := by
  rw [NonUnitalFreeAlgebra.of_def, l1FreeNorm_single, norm_one]

/-- The $\ell^1$ algebra norm on `NonUnitalFreeAlgebra F ℕ` is multihomogeneous. -/
theorem isMultihomogeneousNorm_l1FreeNorm (F : Type*) [NormedField F] :
    IsMultihomogeneousNorm (l1FreeNorm F) := by
  classical
  rw [isMultihomogeneousNorm_def]
  intro f d
  rw [l1FreeNorm_def, l1FreeNorm_def]
  have hsub : (NonUnitalFreeAlgebra.multidegreePart f d).coeff.support ⊆ f.coeff.support := by
    intro w hw
    rw [Finsupp.mem_support_iff, NonUnitalFreeAlgebra.coeff_multidegreePart] at hw
    by_cases hwd : w.wordMultidegree = d
    · exact Finsupp.mem_support_iff.mpr fun h0 ↦ hw (by rw [h0, ite_self])
    · exact absurd (ite_eq_right hwd) hw
  calc
    ∑ w ∈ (NonUnitalFreeAlgebra.multidegreePart f d).coeff.support,
        ‖(NonUnitalFreeAlgebra.multidegreePart f d).coeff w‖
        = ∑ w ∈ (NonUnitalFreeAlgebra.multidegreePart f d).coeff.support, ‖f.coeff w‖ := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [Finsupp.mem_support_iff, NonUnitalFreeAlgebra.coeff_multidegreePart] at hw
          by_cases hwd : w.wordMultidegree = d
          · rw [NonUnitalFreeAlgebra.coeff_multidegreePart_of_eq f hwd]
          · exact absurd (ite_eq_right hwd) hw
    _ ≤ ∑ w ∈ f.coeff.support, ‖f.coeff w‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _

/-- `WithAlgebraNorm (l1FreeNorm F)` is nontrivial over any normed field `F`. -/
instance instNontrivialWithL1FreeNorm (F : Type*) [NormedField F] :
    Nontrivial (WithAlgebraNorm (l1FreeNorm F)) :=
  ⟨⟨WithAlgebraNorm.toWith (l1FreeNorm F) (NonUnitalFreeAlgebra.of 0), 0, fun h ↦ by
    have hnorm := congrArg norm h
    simp only [WithAlgebraNorm.norm_toWith, l1FreeNorm_of, norm_zero] at hnorm
    linarith⟩⟩

end L1FreeNorm

/-! ### 2. Completion invariance of polynomial identities (Proposition 1) -/

section CompletionIdentities

section CoeHom

variable {F A : Type*} [NormedField F] [NonUnitalNormedRing A] [NormedSpace F A]

variable (F A) in
/-- Canonical embedding `A →ₙₐ[F] UniformSpace.Completion A` as a non-unital `F`-algebra
homomorphism. -/
noncomputable def coeCompletionNonUnitalAlgHom : A →ₙₐ[F] UniformSpace.Completion A where
  toFun := ((↑) : A → UniformSpace.Completion A)
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' _ _ := UniformSpace.Completion.coe_add _ _
  map_mul' _ _ := UniformSpace.Completion.coe_mul' _ _
  map_smul' _ _ := UniformSpace.Completion.coe_smul _ _

@[simp]
theorem coeCompletionNonUnitalAlgHom_apply (a : A) :
    coeCompletionNonUnitalAlgHom F A a = (a : UniformSpace.Completion A) := by
  unfold coeCompletionNonUnitalAlgHom; rfl

/-- The canonical completion embedding `coeCompletionNonUnitalAlgHom F A` is injective. -/
theorem coeCompletionNonUnitalAlgHom_injective :
    Function.Injective (coeCompletionNonUnitalAlgHom F A) := fun _ _ h ↦ by
  simpa using UniformSpace.Completion.coe_inj.mp h

end CoeHom

variable {F A : Type*} [NormedField F] [NonUnitalNormedRing A] [NormedSpace F A]
  [IsScalarTower F A A] [SMulCommClass F A A]

private lemma continuous_lift_update {X : Type*} [DecidableEq X]
    (v : X → UniformSpace.Completion A) (x₀ : X) (w : FreeSemigroup X) :
    Continuous fun z : UniformSpace.Completion A ↦
      FreeSemigroup.lift (Function.update v x₀ z) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x =>
    simp only [FreeSemigroup.lift_of]
    by_cases hx : x = x₀
    · subst hx
      simp only [Function.update_self]
      exact continuous_id
    · simp only [Function.update_of_ne hx]
      exact continuous_const
  | ih2 x u _ ih =>
    simp only [map_mul, FreeSemigroup.lift_of]
    by_cases hx : x = x₀
    · subst hx
      simp only [Function.update_self]
      exact continuous_id.mul ih
    · simp only [Function.update_of_ne hx]
      exact continuous_const.mul ih

private lemma continuous_eval_update {X : Type*} [DecidableEq X]
    (v : X → UniformSpace.Completion A) (x₀ : X) (f : NonUnitalFreeAlgebra F X) :
    Continuous fun z : UniformSpace.Completion A ↦
      NonUnitalFreeAlgebra.eval (Function.update v x₀ z) f := by
  have hdecomp : f = ∑ w ∈ f.coeff.support, MonoidAlgebra.single w (f.coeff w) := by
    ext u
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hu : u ∈ f.coeff.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hwu; simp [MonoidAlgebra.coeff_single, hwu]
      · exact fun hnot ↦ absurd hu hnot
    · rw [Finsupp.notMem_support_iff.mp hu]
      exact (Finset.sum_eq_zero fun w hw ↦ by
        simp [MonoidAlgebra.coeff_single, show w ≠ u from fun he ↦ hu (he ▸ hw)]).symm
  have heq : (fun z : UniformSpace.Completion A ↦
      NonUnitalFreeAlgebra.eval (Function.update v x₀ z) f) =
      fun z ↦ ∑ w ∈ f.coeff.support,
        f.coeff w • FreeSemigroup.lift (Function.update v x₀ z) w := by
    funext z
    conv_lhs => rw [hdecomp, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [NonUnitalFreeAlgebra.eval_single]
  rw [heq]
  have hsum : ∀ s : Finset (FreeSemigroup X),
      Continuous fun z : UniformSpace.Completion A ↦
        ∑ w ∈ s, f.coeff w • FreeSemigroup.lift (Function.update v x₀ z) w := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_lift_update v x₀ a).const_smul (f.coeff a)).add ih
  exact hsum f.coeff.support

private lemma eval_eq_of_eqOn {X B : Type*} [NonUnitalRing B] [Module F B]
    [IsScalarTower F B B] [SMulCommClass F B B]
    (f : NonUnitalFreeAlgebra F X) {v₁ v₂ : X → B}
    (hv : ∀ w ∈ f.coeff.support, ∀ x ∈ (FreeSemigroup.toFreeMonoid w).toList, v₁ x = v₂ x) :
    NonUnitalFreeAlgebra.eval (R := F) v₁ f = NonUnitalFreeAlgebra.eval (R := F) v₂ f := by
  classical
  have hdecomp : f = ∑ w ∈ f.coeff.support, MonoidAlgebra.single w (f.coeff w) := by
    ext u
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hu : u ∈ f.coeff.support
    · rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hwu; simp [MonoidAlgebra.coeff_single, hwu]
      · exact fun hnot ↦ absurd hu hnot
    · rw [Finsupp.notMem_support_iff.mp hu]
      exact (Finset.sum_eq_zero fun w hw ↦ by
        simp [MonoidAlgebra.coeff_single, show w ≠ u from fun he ↦ hu (he ▸ hw)]).symm
  have hword : ∀ w : FreeSemigroup X,
      (∀ x ∈ (FreeSemigroup.toFreeMonoid w).toList, v₁ x = v₂ x) →
        FreeSemigroup.lift v₁ w = FreeSemigroup.lift v₂ w := fun w hw ↦ by
    induction w using FreeSemigroup.recOnMul with
    | ih1 x => exact hw x (by simp)
    | ih2 x u _ ih =>
      rw [map_mul, map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of]
      have hx : v₁ x = v₂ x := hw x (by rw [FreeSemigroup.toFreeMonoid_mk_eq_cons]; simp)
      have hu : ∀ z ∈ (FreeSemigroup.toFreeMonoid u).toList, v₁ z = v₂ z := fun z hz ↦ hw z (by
        rw [map_mul, FreeMonoid.toList_mul, FreeSemigroup.toFreeMonoid_of, FreeMonoid.toList_of]
        exact List.mem_append_right _ hz)
      rw [hx, ih hu]
  conv_lhs => rw [hdecomp, map_sum]
  conv_rhs => rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [NonUnitalFreeAlgebra.eval_single, NonUnitalFreeAlgebra.eval_single, hword w (hv w hw)]

private lemma eval_completion_eq_zero_of_list {X : Type*} {f : NonUnitalFreeAlgebra F X}
    (hf : NonUnitalAlgebra.SatisfiesPoly F A f) (L : List X)
    (v : X → UniformSpace.Completion A)
    (hv : ∀ x ∉ L, ∃ a : A, v x = (a : UniformSpace.Completion A)) :
    NonUnitalFreeAlgebra.eval (R := F) v f = 0 := by
  classical
  induction L generalizing v with
  | nil =>
    choose u hu using fun x ↦ hv x List.not_mem_nil
    have hv_eq : v = coeCompletionNonUnitalAlgHom F A ∘ u := funext fun x ↦ by
      simp [hu x]
    rw [hv_eq, ← NonUnitalFreeAlgebra.comp_eval, NonUnitalAlgHom.comp_apply, hf u, map_zero]
  | cons x₀ xs ih =>
    have hfun : ∀ a : A, NonUnitalFreeAlgebra.eval (R := F) (Function.update v x₀ a) f = 0 :=
      fun a ↦ by
      refine ih (Function.update v x₀ a) fun x hx ↦ ?_
      by_cases hxx₀ : x = x₀
      · subst hxx₀; exact ⟨a, by simp⟩
      · have hnot : x ∉ x₀ :: xs := by
          simp only [List.mem_cons, not_or]
          exact ⟨hxx₀, hx⟩
        obtain ⟨a', ha'⟩ := hv x hnot
        exact ⟨a', by simpa [Function.update, hxx₀] using ha'⟩
    have hclosed : IsClosed {z : UniformSpace.Completion A |
        NonUnitalFreeAlgebra.eval (R := F) (Function.update v x₀ z) f = 0} :=
      isClosed_eq (continuous_eval_update v x₀ f) continuous_const
    have hall : ∀ z : UniformSpace.Completion A,
        NonUnitalFreeAlgebra.eval (R := F) (Function.update v x₀ z) f = 0 := fun z ↦
      UniformSpace.Completion.induction_on z hclosed hfun
    simpa [Function.update_eq_self] using hall (v x₀)

/-- A non-unital polynomial `f` is satisfied by the completion `UniformSpace.Completion A`
if and only if it is satisfied by `A`. -/
theorem satisfiesPoly_completion_iff {X : Type*} {f : NonUnitalFreeAlgebra F X} :
    NonUnitalAlgebra.SatisfiesPoly F (UniformSpace.Completion A) f ↔
      NonUnitalAlgebra.SatisfiesPoly F A f := by
  classical
  refine ⟨fun hC ↦ hC.of_injective (coeCompletionNonUnitalAlgHom F A)
      coeCompletionNonUnitalAlgHom_injective, fun hA v ↦ ?_⟩
  let S : Finset X :=
    f.coeff.support.biUnion fun w ↦ (FreeSemigroup.toFreeMonoid w).toList.toFinset
  let v' : X → UniformSpace.Completion A := fun x ↦ if x ∈ S then v x else 0
  have hv' : ∀ x ∉ S.toList, ∃ a : A, v' x = (a : UniformSpace.Completion A) := fun x hx ↦ by
    have hnot : x ∉ S := fun hmem ↦ hx (Finset.mem_toList.mpr hmem)
    exact ⟨0, by simp [v', hnot]⟩
  have heq : NonUnitalFreeAlgebra.eval (R := F) v f =
      NonUnitalFreeAlgebra.eval (R := F) v' f := by
    refine eval_eq_of_eqOn f fun w hw x hx ↦ ?_
    have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr hx⟩
    simp [v', hxS]
  rw [heq]
  exact eval_completion_eq_zero_of_list hA S.toList v' hv'

/-- Unconditional equality of ordinary $T$-ideals: `Id(C(A)) = Id(A)` on any alphabet `X`. -/
theorem ordinaryTIdeal_completion_eq (X : Type*) :
    NonUnitalAlgebra.ordinaryTIdeal F (UniformSpace.Completion A) X =
      NonUnitalAlgebra.ordinaryTIdeal F A X := by
  ext f
  simp only [NonUnitalAlgebra.mem_ordinaryTIdeal_iff, satisfiesPoly_completion_iff]

/-- A normed algebra `A` is a PI-algebra iff its completion `UniformSpace.Completion A` is
a PI-algebra. -/
theorem isPI_completion_iff :
    NonUnitalAlgebra.IsPI F (UniformSpace.Completion A) ↔ NonUnitalAlgebra.IsPI F A := by
  constructor
  · rintro ⟨d, f, hunit, hsat⟩
    exact ⟨d, f, hunit, satisfiesPoly_completion_iff.mp hsat⟩
  · rintro ⟨d, f, hunit, hsat⟩
    exact ⟨d, f, hunit, satisfiesPoly_completion_iff.mpr hsat⟩

/-- If `A` is a normed PI-algebra, then its completion `UniformSpace.Completion A` is a Banach
PI-algebra with `Id(C(A)) = Id(A)`. -/
theorem identities_of_completion_of_isPI (hPI : NonUnitalAlgebra.IsPI F A) :
    NonUnitalAlgebra.IsPI F (UniformSpace.Completion A) ∧
      NonUnitalAlgebra.ordinaryTIdeal F (UniformSpace.Completion A) ℕ =
        NonUnitalAlgebra.ordinaryTIdeal F A ℕ :=
  ⟨isPI_completion_iff.mpr hPI, ordinaryTIdeal_completion_eq ℕ⟩

end CompletionIdentities

/-! ### 3. Padding/truncation conventions and component convergence (Lemma 8) -/

section Convergence

/-- Truncating a finite multidegree tuple with trailing zeros leaves `tupleToMultidegree`
unchanged. -/
theorem tupleToMultidegree_eq_of_zero_tail {m t : ℕ} (hmt : m ≤ t) (d : Fin t → ℕ)
    (hzero : ∀ i : Fin t, m ≤ i.1 → d i = 0) :
    tupleToMultidegree d = tupleToMultidegree (fun i : Fin m ↦ d (Fin.castLE hmt i)) := by
  ext k
  by_cases hkm : k < m
  · have hkt : k < t := lt_of_lt_of_le hkm hmt
    rw [tupleToMultidegree_apply_lt d hkt, tupleToMultidegree_apply_lt _ hkm]
    rfl
  · by_cases hkt : k < t
    · rw [tupleToMultidegree_apply_lt d hkt,
        tupleToMultidegree_apply_ge _ (Nat.le_of_not_lt hkm)]
      exact hzero ⟨k, hkt⟩ (Nat.le_of_not_lt hkm)
    · rw [tupleToMultidegree_apply_ge d (Nat.le_of_not_lt hkt),
        tupleToMultidegree_apply_ge _ (Nat.le_of_not_lt hkm)]

/-- If `m ≤ t` and `d i = 0` for `m ≤ i`, then
`tupleMultidegreePart g d = tupleMultidegreePart g (d ∘ Fin.castLE hmt)`. -/
theorem tupleMultidegreePart_eq_truncate {R : Type*} [CommSemiring R] {m t : ℕ} (hmt : m ≤ t)
    (g : NonUnitalFreeAlgebra R ℕ) (d : Fin t → ℕ)
    (hzero : ∀ i : Fin t, m ≤ i.1 → d i = 0) :
    tupleMultidegreePart g d =
      tupleMultidegreePart g (fun i : Fin m ↦ d (Fin.castLE hmt i)) := by
  rw [tupleMultidegreePart_def, tupleMultidegreePart_def,
    tupleToMultidegree_eq_of_zero_tail hmt d hzero]

/-- Padding a finite multidegree tuple with trailing zeros leaves `tupleToMultidegree`
unchanged. -/
theorem tupleToMultidegree_pad_zero {t m : ℕ} (htm : t ≤ m) (d : Fin t → ℕ) :
    tupleToMultidegree d =
      tupleToMultidegree (fun i : Fin m ↦ if hi : i.1 < t then d ⟨i.1, hi⟩ else 0) := by
  ext k
  by_cases hkt : k < t
  · have hkm : k < m := lt_of_lt_of_le hkt htm
    rw [tupleToMultidegree_apply_lt d hkt, tupleToMultidegree_apply_lt _ hkm]
    simp [hkt]
  · by_cases hkm : k < m
    · rw [tupleToMultidegree_apply_ge d (Nat.le_of_not_lt hkt),
        tupleToMultidegree_apply_lt _ hkm]
      simp [hkt]
    · rw [tupleToMultidegree_apply_ge d (Nat.le_of_not_lt hkt),
        tupleToMultidegree_apply_ge _ (Nat.le_of_not_lt hkm)]

/-- For `t ≤ m`, `tupleMultidegreePart g d` equals the component of `g` at the zero-padded
`m`-tuple `(d₀, ..., d_{t-1}, 0, ..., 0)`. -/
theorem tupleMultidegreePart_eq_pad {R : Type*} [CommSemiring R] {t m : ℕ} (htm : t ≤ m)
    (g : NonUnitalFreeAlgebra R ℕ) (d : Fin t → ℕ) :
    tupleMultidegreePart g d =
      tupleMultidegreePart g (fun i : Fin m ↦ if hi : i.1 < t then d ⟨i.1, hi⟩ else 0) := by
  rw [tupleMultidegreePart_def, tupleMultidegreePart_def, tupleToMultidegree_pad_zero htm d]

/-- In an MN-algebra `NonUnitalFreeAlgebra F ℕ` with multihomogeneous norm `p`, if `f_n → f`,
then `f_n^{(d)} → f^{(d)}` for every `d : ℕ →₀ ℕ`. -/
theorem tendsto_multidegreePart_of_isMultihomogeneousNorm {F : Type*} [NormedField F]
    {p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)} (hp : IsMultihomogeneousNorm p)
    {f_n : ℕ → NonUnitalFreeAlgebra F ℕ} {f : NonUnitalFreeAlgebra F ℕ}
    (htend : Filter.Tendsto (fun n ↦ WithAlgebraNorm.toWith p (f_n n))
      Filter.atTop (𝓝 (WithAlgebraNorm.toWith p f)))
    (d : ℕ →₀ ℕ) :
    Filter.Tendsto
      (fun n ↦ WithAlgebraNorm.toWith p (NonUnitalFreeAlgebra.multidegreePart (f_n n) d))
      Filter.atTop (𝓝 (WithAlgebraNorm.toWith p (NonUnitalFreeAlgebra.multidegreePart f d))) := by
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist : dist (WithAlgebraNorm.toWith p (f_n n)) (WithAlgebraNorm.toWith p f) < ε := hN n hn
  rw [dist_eq_norm, ← map_sub, WithAlgebraNorm.norm_toWith] at hdist
  rw [dist_eq_norm, ← map_sub, WithAlgebraNorm.norm_toWith,
    ← NonUnitalFreeAlgebra.multidegreePart_sub]
  rw [isMultihomogeneousNorm_def] at hp
  exact (hp (f_n n - f) d).trans_lt hdist

/-- If `f_n → f` under a multihomogeneous norm `p`, then
`tupleMultidegreePart (f_n n) d → tupleMultidegreePart f d` for every tuple `d : Fin m → ℕ`. -/
theorem tendsto_tupleMultidegreePart_of_isMultihomogeneousNorm {F : Type*} [NormedField F]
    {p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)} (hp : IsMultihomogeneousNorm p)
    {f_n : ℕ → NonUnitalFreeAlgebra F ℕ} {f : NonUnitalFreeAlgebra F ℕ}
    (htend : Filter.Tendsto (fun n ↦ WithAlgebraNorm.toWith p (f_n n))
      Filter.atTop (𝓝 (WithAlgebraNorm.toWith p f)))
    {m : ℕ} (d : Fin m → ℕ) :
    Filter.Tendsto (fun n ↦ WithAlgebraNorm.toWith p (tupleMultidegreePart (f_n n) d))
      Filter.atTop (𝓝 (WithAlgebraNorm.toWith p (tupleMultidegreePart f d))) := by
  simp_rw [tupleMultidegreePart_def]
  exact tendsto_multidegreePart_of_isMultihomogeneousNorm hp htend (tupleToMultidegree d)

end Convergence

/-! ### 4. Closedness of Id(A) and quotient norm (Proposition 9) -/

section ClosedIdeal

/-- Every nontrivially normed field is infinite. -/
theorem infinite_of_nontriviallyNormedField (F : Type*) [NontriviallyNormedField F] :
    Infinite F := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm F
  have hinj : Function.Injective (fun n : ℕ ↦ c ^ n) := fun m n hmn ↦ by
    have hnorm : ‖c‖ ^ m = ‖c‖ ^ n := by
      simpa [norm_pow] using congrArg norm hmn
    exact (pow_right_strictMono₀ hc).injective hnorm
  exact Infinite.of_injective _ hinj

/-- If `p` is a multihomogeneous norm on `NonUnitalFreeAlgebra F ℕ` over a complete nontrivially
normed field `F`, then `idIdeal F A p` is a closed two-sided ideal of `WithAlgebraNorm p`. -/
theorem isClosed_idIdeal {F A : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) (hp : IsMultihomogeneousNorm p) :
    IsClosed (idIdeal F A p : Set (WithAlgebraNorm p)) := by
  classical
  have : Infinite F := infinite_of_nontriviallyNormedField F
  refine IsSeqClosed.isClosed fun u f hu htend ↦ ?_
  have hcomp : ∀ d : ℕ →₀ ℕ,
      NonUnitalFreeAlgebra.multidegreePart f.val d ∈ NonUnitalAlgebra.ordinaryTIdeal F A ℕ := by
    intro d
    let idSub : Submodule F (WithAlgebraNorm p) :=
      (NonUnitalAlgebra.ordinaryTIdeal F A ℕ).map
        (WithAlgebraNorm.toWithLinearEquiv p).toLinearMap
    let M_d : Submodule F (WithAlgebraNorm p) :=
      (NonUnitalFreeAlgebra.multidegreeSubmodule F ℕ d).map
        (WithAlgebraNorm.toWithLinearEquiv p).toLinearMap
    let I_d : Submodule F (WithAlgebraNorm p) := idSub ⊓ M_d
    have hfinM : Module.Finite F M_d := Module.Finite.map _ _
    have hfinI : Module.Finite F I_d :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_right)
        (Submodule.inclusion_injective inf_le_right)
    have hclosed : IsClosed (I_d : Set (WithAlgebraNorm p)) :=
      Submodule.isClosed_of_finiteDimensional I_d
    let v : ℕ → WithAlgebraNorm p :=
      fun n ↦ WithAlgebraNorm.toWith p (NonUnitalFreeAlgebra.multidegreePart (u n).val d)
    have hv_mem : ∀ n : ℕ, v n ∈ (I_d : Set (WithAlgebraNorm p)) := fun n ↦ by
      have hun : (u n).val ∈ NonUnitalAlgebra.ordinaryTIdeal F A ℕ :=
        (mem_idIdeal_iff.mp (hu n))
      refine ⟨?_, ?_⟩
      · exact ⟨NonUnitalFreeAlgebra.multidegreePart (u n).val d,
          NonUnitalAlgebra.ordinaryTIdeal_multidegreePart_mem hun d, by simp [v]⟩
      · exact ⟨NonUnitalFreeAlgebra.multidegreePart (u n).val d,
          NonUnitalFreeAlgebra.multidegreePart_mem_multidegreeSubmodule (u n).val d, by simp [v]⟩
    have htend_u : Filter.Tendsto (fun n ↦ WithAlgebraNorm.toWith p (u n).val)
        Filter.atTop (𝓝 (WithAlgebraNorm.toWith p f.val)) := by
      simpa only [WithAlgebraNorm.toWith_val_eq] using htend
    have htend_v := tendsto_multidegreePart_of_isMultihomogeneousNorm hp htend_u d
    have hlim : WithAlgebraNorm.toWith p (NonUnitalFreeAlgebra.multidegreePart f.val d) ∈
        (I_d : Set (WithAlgebraNorm p)) :=
      hclosed.mem_of_tendsto htend_v (Filter.Eventually.of_forall hv_mem)
    obtain ⟨g, hg_mem, hg_eq⟩ := hlim.1
    simp only [LinearEquiv.coe_coe, WithAlgebraNorm.toWithLinearEquiv_apply] at hg_eq
    exact (WithAlgebraNorm.toWith_injective p hg_eq) ▸ hg_mem
  change f ∈ idIdeal F A p
  rw [mem_idIdeal_iff]
  change f.val ∈ NonUnitalAlgebra.ordinaryTIdeal F A ℕ
  rw [← NonUnitalFreeAlgebra.sum_multidegreePart_support f.val]
  exact Submodule.sum_mem _ fun d _ ↦ hcomp d

/-- When `A` is a PI-algebra and `p` is multihomogeneous over a complete nontrivially normed field
`F`, `idIdeal F A p` is a nonzero closed two-sided ideal of `WithAlgebraNorm p`. -/
theorem isClosed_idIdeal_and_ne_bot_of_isPI {F A : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hPI : NonUnitalAlgebra.IsPI F A)
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) (hp : IsMultihomogeneousNorm p) :
    IsClosed (idIdeal F A p : Set (WithAlgebraNorm p)) ∧ idIdeal F A p ≠ ⊥ := by
  refine ⟨isClosed_idIdeal p hp, fun hbot ↦ ?_⟩
  have hne : NonUnitalAlgebra.ordinaryTIdeal F A ℕ ≠ ⊥ :=
    (NonUnitalAlgebra.isPI_iff_ordinaryTIdeal_ne_bot F A).mp hPI
  obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hmem : WithAlgebraNorm.toWith p f ∈ idIdeal F A p := by
    rw [mem_idIdeal_iff, WithAlgebraNorm.toWith_val]
    exact hf_mem
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem
  exact hf_ne (WithAlgebraNorm.toWith_injective p
    (hmem.trans (map_zero (WithAlgebraNorm.toWith p)).symm))

/-- Explicit quotient-norm formula on `WithAlgebraNorm p ⧸ idIdeal F A p`:
`‖mk (idIdeal F A p) f‖ = sInf {‖f + g‖ | g ∈ idIdeal F A p}`. -/
theorem quotient_norm_eq {F A : Type*} [NormedField F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A]
    (p : NonUnitalAlgebraNorm F (NonUnitalFreeAlgebra F ℕ)) (f : WithAlgebraNorm p) :
    ‖TwoSidedIdeal.Quotient.mk (idIdeal F A p) f‖ =
      sInf ((fun g ↦ ‖f + g‖) '' (idIdeal F A p : Set (WithAlgebraNorm p))) :=
  TwoSidedIdeal.Quotient.norm_mk_eq (idIdeal F A p) f

end ClosedIdeal

end Papers.arxiv_1304_2451
