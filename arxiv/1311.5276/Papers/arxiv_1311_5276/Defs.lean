module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanfang Zhang, Jinchuan Hou, Xiaofei Qi,
   "Characterizing derivations for any nest algebras on Banach spaces by their behaviors at an
   injective operator", arXiv:1311.5276 (v1), https://arxiv.org/abs/1311.5276. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NestAlgebra.BanachNest
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Definitions, Rank-One Algebra, and Dimension Helpers (`arXiv:1311.5276v1`)

This module introduces the paper-level concepts of derivations, derivable points, and
all-derivable points (`main.tex:58-77`), states Lemma 2.1 (`main.tex:203-206`), and develops
rank-two, infinite-dimensional, finite-rank, and rank-one resolvent helper lemmas used across
Sections 2 and 3 of Yanfang Zhang, Jinchuan Hou, and Xiaofei Qi, *Characterizing derivations for
any nest algebras on Banach spaces by their behaviors at an injective operator*
(`arXiv:1311.5276v1`).

## Main declarations

- `Papers.«arxiv-1311.5276».IsDerivation`: linear map `δ : A →ₗ[𝕜] A` satisfying the Leibniz
  rule `δ (a * b) = δ a * b + a * δ b`.
- `Papers.«arxiv-1311.5276».IsDerivableAt`: linear map `δ` satisfying `δ a * b + a * δ b = δ z`
  whenever `a * b = z`.
- `Papers.«arxiv-1311.5276».IsAllDerivablePoint`: element `z : A` at which every derivable linear
  map is a derivation.
- `Papers.«arxiv-1311.5276».lemma_2_1`: Ringrose–Spivac rank-one membership criterion for
  `BanachNest.nestAlgebra 𝒩`.
- `Papers.«arxiv-1311.5276».eq_smul_id_of_forall_mem_span`,
  `Papers.«arxiv-1311.5276».coeff_eq_zero_of_smul_eq_finset_sum_smulRight`,
  `Papers.«arxiv-1311.5276».one_sub_smulRight_mul_inv`: linear-algebraic and resolvent tools.

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Section 1 (`main.tex:58-77`): `IsDerivation`, `IsDerivableAt`, `IsAllDerivablePoint`.
- Lemma 2.1 (`main.tex:203-206`): `lemma_2_1`.
- Rank-two, finite-rank, and rank-one resolvent helpers (`main.tex:210-1295`).
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap
open scoped Ring

/-! ### Derivations, Derivable Points, and All-Derivable Points -/

section DerivationDefs

variable {𝕜 A : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]

/-- A `𝕜`-linear map `δ : A →ₗ[𝕜] A` is a **derivation** if `δ (a * b) = δ a * b + a * δ b`
for all `a, b : A`. -/
def IsDerivation (δ : A →ₗ[𝕜] A) : Prop :=
  ∀ a b : A, δ (a * b) = δ a * b + a * δ b

lemma isDerivation_def (δ : A →ₗ[𝕜] A) :
    IsDerivation δ = (∀ a b : A, δ (a * b) = δ a * b + a * δ b) := by
  unfold IsDerivation
  rfl

@[simp]
lemma isDerivation_iff {δ : A →ₗ[𝕜] A} :
    IsDerivation δ ↔ ∀ a b : A, δ (a * b) = δ a * b + a * δ b := by
  unfold IsDerivation
  exact Iff.rfl

/-- A `𝕜`-linear map `δ : A →ₗ[𝕜] A` is **derivable at** `z : A` if
`δ a * b + a * δ b = δ z` for all `a, b : A` with `a * b = z`. -/
def IsDerivableAt (δ : A →ₗ[𝕜] A) (z : A) : Prop :=
  ∀ a b : A, a * b = z → δ a * b + a * δ b = δ z

lemma isDerivableAt_def (δ : A →ₗ[𝕜] A) (z : A) :
    IsDerivableAt δ z = (∀ a b : A, a * b = z → δ a * b + a * δ b = δ z) := by
  unfold IsDerivableAt
  rfl

@[simp]
lemma isDerivableAt_iff {δ : A →ₗ[𝕜] A} {z : A} :
    IsDerivableAt δ z ↔ ∀ a b : A, a * b = z → δ a * b + a * δ b = δ z := by
  unfold IsDerivableAt
  exact Iff.rfl

/-- Every derivation is derivable at every element `z : A`. -/
theorem IsDerivation.isDerivableAt {δ : A →ₗ[𝕜] A} (hδ : IsDerivation δ) (z : A) :
    IsDerivableAt δ z :=
  fun a b hab ↦ by rw [← hab, hδ a b]

end DerivationDefs

section AllDerivableDefs

/-- An element `z : A` is an **all-derivable point** if every `𝕜`-linear map `δ : A →ₗ[𝕜] A`
derivable at `z` is a derivation. -/
def IsAllDerivablePoint (𝕜 : Type*) {A : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    (z : A) : Prop :=
  ∀ δ : A →ₗ[𝕜] A, IsDerivableAt δ z → IsDerivation δ

lemma isAllDerivablePoint_def (𝕜 : Type*) {A : Type*} [CommSemiring 𝕜] [Semiring A]
    [Algebra 𝕜 A] (z : A) :
    IsAllDerivablePoint 𝕜 z = (∀ δ : A →ₗ[𝕜] A, IsDerivableAt δ z → IsDerivation δ) := by
  unfold IsAllDerivablePoint
  rfl

@[simp]
lemma isAllDerivablePoint_iff (𝕜 : Type*) {A : Type*} [CommSemiring 𝕜] [Semiring A]
    [Algebra 𝕜 A] {z : A} :
    IsAllDerivablePoint 𝕜 z ↔ ∀ δ : A →ₗ[𝕜] A, IsDerivableAt δ z → IsDerivation δ := by
  unfold IsAllDerivablePoint
  exact Iff.rfl

end AllDerivableDefs

/-! ### Lemma 2.1 and Nest Algebra Coercion Helpers -/

section NestAlgebraHelpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

/-- **Lemma 2.1** (`main.tex:203-206`): a rank-one operator `f.smulRight x` belongs to
`BanachNest.nestAlgebra 𝒩` iff there exists `N ∈ 𝒩` with `x ∈ N` and
`f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 N)`. -/
theorem lemma_2_1 (h𝒩 : BanachNest.IsNest 𝒩) (x : X) (f : StrongDual 𝕜 X) :
    f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 ↔
      ∃ N ∈ 𝒩, x ∈ N ∧ f ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 N) :=
  BanachNest.smulRight_mem_nestAlgebra_iff h𝒩 x f

lemma isIdempotentElem_nestAlgebra_iff {P : X →L[𝕜] X}
    (hP : P ∈ BanachNest.nestAlgebra 𝒩) :
    IsIdempotentElem (⟨P, hP⟩ : BanachNest.nestAlgebra 𝒩) ↔ IsIdempotentElem P := by
  simp [IsIdempotentElem, Subtype.ext_iff]

lemma sq_eq_zero_nestAlgebra_iff {N : X →L[𝕜] X} (hN : N ∈ BanachNest.nestAlgebra 𝒩) :
    (⟨N, hN⟩ : BanachNest.nestAlgebra 𝒩) ^ 2 = 0 ↔ N ^ 2 = 0 := by
  simp [sq, Subtype.ext_iff]

lemma coe_delta_add (δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩)
    {A B : X →L[𝕜] X} (hA : A ∈ BanachNest.nestAlgebra 𝒩)
    (hB : B ∈ BanachNest.nestAlgebra 𝒩) :
    (δ ⟨A + B, add_mem hA hB⟩ : X →L[𝕜] X) =
      (δ ⟨A, hA⟩ : X →L[𝕜] X) + (δ ⟨B, hB⟩ : X →L[𝕜] X) := by
  have h : (⟨A + B, add_mem hA hB⟩ : BanachNest.nestAlgebra 𝒩) = ⟨A, hA⟩ + ⟨B, hB⟩ := rfl
  rw [h, map_add]
  rfl

lemma coe_delta_sub (δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩)
    {A B : X →L[𝕜] X} (hA : A ∈ BanachNest.nestAlgebra 𝒩)
    (hB : B ∈ BanachNest.nestAlgebra 𝒩) :
    (δ ⟨A - B, sub_mem hA hB⟩ : X →L[𝕜] X) =
      (δ ⟨A, hA⟩ : X →L[𝕜] X) - (δ ⟨B, hB⟩ : X →L[𝕜] X) := by
  have h : (⟨A - B, sub_mem hA hB⟩ : BanachNest.nestAlgebra 𝒩) = ⟨A, hA⟩ - ⟨B, hB⟩ := rfl
  rw [h, map_sub]
  rfl

lemma coe_delta_smul (δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩)
    (c : 𝕜) {A : X →L[𝕜] X} (hA : A ∈ BanachNest.nestAlgebra 𝒩) :
    (δ ⟨c • A, (BanachNest.nestAlgebra 𝒩).smul_mem hA c⟩ : X →L[𝕜] X) =
      c • (δ ⟨A, hA⟩ : X →L[𝕜] X) := by
  have h : (⟨c • A, (BanachNest.nestAlgebra 𝒩).smul_mem hA c⟩ : BanachNest.nestAlgebra 𝒩) =
      c • ⟨A, hA⟩ := rfl
  rw [h, map_smul]
  rfl

lemma coe_delta_zero (δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩) :
    (δ ⟨0, zero_mem _⟩ : X →L[𝕜] X) = 0 := by
  have h : (⟨0, zero_mem _⟩ : BanachNest.nestAlgebra 𝒩) = 0 := rfl
  rw [h, map_zero]
  rfl

lemma comp_smulRight (T : X →L[𝕜] X) (x : X) (f : StrongDual 𝕜 X) :
    T * f.smulRight x = f.smulRight (T x) := by
  ext y
  simp [mul_apply_eq_comp]

lemma smulRight_comp (x : X) (f : StrongDual 𝕜 X) (T : X →L[𝕜] X) :
    f.smulRight x * T = (ContinuousLinearMap.precomp 𝕜 T f).smulRight x := by
  ext y
  simp [mul_apply_eq_comp]

end NestAlgebraHelpers

/-! ### Rank-Two, Duality, Scalar-Identity, and Finite-Rank Helpers -/

section LinearAlgebraHelpers

/-- Any vector space of rank at least `2` is nontrivial. -/
theorem nontrivial_of_two_le_rank {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (h : 2 ≤ Module.rank 𝕜 E) : Nontrivial E := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hr0 : Module.rank 𝕜 E = 0 := rank_subsingleton' 𝕜 E
  rw [hr0] at h
  norm_num at h

/-- In a vector space of rank at least `2`, no single vector spans the whole space. -/
theorem exists_not_mem_span_singleton {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (h : 2 ≤ Module.rank 𝕜 E) (x : E) :
    ∃ y : E, y ∉ Submodule.span 𝕜 {x} := by
  by_contra hnone
  push Not at hnone
  have htop : Submodule.span 𝕜 {x} = ⊤ := top_le_iff.mp fun y _ ↦ hnone y
  have hle : Module.rank 𝕜 (Submodule.span 𝕜 ({x} : Set E)) ≤ 1 := by
    calc Module.rank 𝕜 (Submodule.span 𝕜 ({x} : Set E))
        ≤ Cardinal.mk ({x} : Set E) := rank_span_le _
      _ = 1 := Cardinal.mk_singleton x
  have hle' : Module.rank 𝕜 E ≤ 1 := by
    rwa [← rank_top 𝕜 E, ← htop]
  exact not_le_of_gt (lt_of_le_of_lt hle' (by norm_num : (1 : Cardinal) < 2)) h

section RankNullityDual

universe u v

/-- Every continuous linear functional on a normed space of rank at least `2` has a nonzero
vector in its kernel. -/
theorem exists_apply_eq_zero_ne_zero {𝕜 : Type u} {X : Type v} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (h : 2 ≤ Module.rank 𝕜 X) (f : StrongDual 𝕜 X) :
    ∃ y : X, f y = 0 ∧ y ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hker : LinearMap.ker (f : X →ₗ[𝕜] 𝕜) = ⊥ := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    exact ⟨fun hy ↦ hnone y hy, fun hy ↦ by rw [hy, map_zero]⟩
  have hsum := LinearMap.lift_rank_range_add_rank_ker (f : X →ₗ[𝕜] 𝕜)
  rw [hker, rank_bot, Cardinal.lift_zero, add_zero] at hsum
  have hr : Cardinal.lift.{v, u} (Module.rank 𝕜 (LinearMap.range (f : X →ₗ[𝕜] 𝕜))) ≤ 1 := by
    calc Cardinal.lift.{v, u} (Module.rank 𝕜 (LinearMap.range (f : X →ₗ[𝕜] 𝕜)))
        ≤ Cardinal.lift.{v, u} (Module.rank 𝕜 𝕜) := Cardinal.lift_le.mpr (Submodule.rank_le _)
      _ = 1 := by simp [Module.rank_self]
  rw [hsum] at hr
  have h2 : (2 : Cardinal.{max u v}) ≤ Cardinal.lift.{u, v} (Module.rank 𝕜 X) := by
    simpa using Cardinal.lift_le.{u, v}.mpr h
  exact not_le_of_gt (lt_of_le_of_lt hr (by norm_num : (1 : Cardinal) < 2)) h2

end RankNullityDual

/-- Inside any infinite-dimensional submodule `S`, there is a vector outside the span of any
finite set of vectors. -/
theorem exists_mem_not_mem_span_finset {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {S : Submodule 𝕜 E} (hS : ¬ FiniteDimensional 𝕜 S) (s : Finset E) :
    ∃ y ∈ S, y ∉ Submodule.span 𝕜 (s : Set E) := by
  by_contra hnone
  push Not at hnone
  have hle : S ≤ Submodule.span 𝕜 (s : Set E) := fun y hy ↦ hnone y hy
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (s : Set E)) :=
    FiniteDimensional.span_of_finite 𝕜 s.finite_toSet
  exact hS (Submodule.finiteDimensional_of_le hle)

/-- In the dual of a normed space of rank at least `2`, no single functional spans `StrongDual 𝕜 X`.
-/
theorem exists_dual_not_mem_span_singleton {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (h : 2 ≤ Module.rank 𝕜 X) (f : StrongDual 𝕜 X) :
    ∃ g : StrongDual 𝕜 X, g ∉ Submodule.span 𝕜 {f} := by
  obtain ⟨y, hfy, hy0⟩ := exists_apply_eq_zero_ne_zero h f
  have hy_bot : y ∉ (⊥ : ClosedSubmodule 𝕜 X) := by
    simpa [ClosedSubmodule.mem_bot] using hy0
  obtain ⟨g, -, hgy⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hy_bot
  refine ⟨g, fun hg ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hg
  obtain ⟨c, rfl⟩ := hg
  simp [hfy] at hgy

/-- The dual space `StrongDual 𝕜 X` has rank at least `2` whenever `X` has rank at least `2`. -/
theorem two_le_rank_dual {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (h : 2 ≤ Module.rank 𝕜 X) : 2 ≤ Module.rank 𝕜 (StrongDual 𝕜 X) := by
  have : Nontrivial X := nontrivial_of_two_le_rank h
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx_bot : x ∉ (⊥ : ClosedSubmodule 𝕜 X) := by
    simpa [ClosedSubmodule.mem_bot] using hx
  obtain ⟨f, -, hfx⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hx_bot
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hfx
  obtain ⟨g, hg⟩ := exists_dual_not_mem_span_singleton h f
  have hli : LinearIndependent 𝕜 ![f, g] := by
    refine Fintype.linearIndependent_iff.mpr fun l hl ↦ ?_
    have hsum : l 0 • f + l 1 • g = 0 := by
      simpa [Fin.sum_univ_two] using hl
    have hl1 : l 1 = 0 := by
      by_contra h1
      have hg_span : g ∈ Submodule.span 𝕜 {f} := by
        rw [Submodule.mem_span_singleton]
        refine ⟨-(l 1)⁻¹ * l 0, ?_⟩
        have heq : l 1 • g = -(l 0 • f) := eq_neg_of_add_eq_zero_right hsum
        calc (-(l 1)⁻¹ * l 0) • f
            = (l 1)⁻¹ • (-(l 0 • f)) := by rw [neg_mul, neg_smul, mul_smul, smul_neg]
          _ = (l 1)⁻¹ • (l 1 • g) := by rw [← heq]
          _ = g := inv_smul_smul₀ h1 g
      exact hg hg_span
    have hl0 : l 0 = 0 := by
      rw [hl1, zero_smul, add_zero, smul_eq_zero] at hsum
      exact hsum.resolve_right hf0
    intro i
    fin_cases i <;> simp [hl0, hl1]
  have hcard := hli.cardinal_lift_le_rank
  simpa using hcard

/-- Biorthogonal functionals for two linearly independent vectors `x₁ ≠ 0` and `x₂ ∉ span {x₁}`.
-/
theorem exists_dual_eq_one_eq_zero {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {x₁ x₂ : X} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ∉ Submodule.span 𝕜 {x₁}) :
    ∃ f₁ f₂ : StrongDual 𝕜 X, f₁ x₁ = 1 ∧ f₁ x₂ = 0 ∧ f₂ x₁ = 0 ∧ f₂ x₂ = 1 := by
  let S₁ : ClosedSubmodule 𝕜 X :=
    ⟨Submodule.span 𝕜 {x₁}, Submodule.isClosed_of_finiteDimensional _⟩
  let S₂ : ClosedSubmodule 𝕜 X :=
    ⟨Submodule.span 𝕜 {x₂}, Submodule.isClosed_of_finiteDimensional _⟩
  have hx₂S₁ : x₂ ∉ S₁ := hx₂
  have hx₁S₂ : x₁ ∉ S₂ := by
    intro hmem
    rw [ClosedSubmodule.mem_mk, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c ≠ 0 := fun h0 ↦ hx₁ (by rw [← hc, h0, zero_smul])
    apply hx₂
    rw [Submodule.mem_span_singleton]
    exact ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩
  obtain ⟨f₂, hf₂S₁, hf₂x₂⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hx₂S₁
  obtain ⟨f₁, hf₁S₂, hf₁x₁⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hx₁S₂
  have hf₂x₁ : f₂ x₁ = 0 :=
    (BanachNest.mem_dualAnnihilator_iff.mp hf₂S₁) x₁ (Submodule.subset_span (Set.mem_singleton _))
  have hf₁x₂ : f₁ x₂ = 0 :=
    (BanachNest.mem_dualAnnihilator_iff.mp hf₁S₂) x₂ (Submodule.subset_span (Set.mem_singleton _))
  exact ⟨f₁, f₂, hf₁x₁, hf₁x₂, hf₂x₁, hf₂x₂⟩

/-- If `g ∉ span {f}`, there exists `y : X` with `f y = 0` and `g y = 1`. -/
theorem exists_apply_zero_apply_one_of_dual {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {f g : StrongDual 𝕜 X} (hg : g ∉ Submodule.span 𝕜 {f}) :
    ∃ y : X, f y = 0 ∧ g y = 1 := by
  have hker : ∃ z : X, f z = 0 ∧ g z ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hg
    rw [Submodule.mem_span_singleton]
    by_cases hf0 : f = 0
    · refine ⟨0, ContinuousLinearMap.ext fun z ↦ ?_⟩
      simpa using (hnone z (by simp [hf0])).symm
    · obtain ⟨u, hu⟩ := ContinuousLinearMap.exists_ne_zero hf0
      refine ⟨g u * (f u)⁻¹, ContinuousLinearMap.ext fun z ↦ ?_⟩
      have hdiff : f (z - (f z * (f u)⁻¹) • u) = 0 := by
        simp [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu]
      have hgz := hnone (z - (f z * (f u)⁻¹) • u) hdiff
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hgz
      simp only [smul_apply, smul_eq_mul]
      rw [hgz]
      ring
  obtain ⟨z, hfz, hgz⟩ := hker
  refine ⟨(g z)⁻¹ • z, by simp [map_smul, hfz], ?_⟩
  simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hgz]

/-- Biorthogonal vectors for two linearly independent functionals `f₁ ≠ 0` and
`f₂ ∉ span {f₁}`. -/
theorem exists_pair_eq_one_eq_zero_of_dual {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {f₁ f₂ : StrongDual 𝕜 X} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ∉ Submodule.span 𝕜 {f₁}) :
    ∃ x₁ x₂ : X, f₁ x₁ = 1 ∧ f₁ x₂ = 0 ∧ f₂ x₁ = 0 ∧ f₂ x₂ = 1 := by
  have hf₁' : f₁ ∉ Submodule.span 𝕜 {f₂} := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c ≠ 0 := fun h0 ↦ hf₁ (by rw [← hc, h0, zero_smul])
    apply hf₂
    rw [Submodule.mem_span_singleton]
    exact ⟨c⁻¹, by rw [← hc, inv_smul_smul₀ hc0]⟩
  obtain ⟨x₁, hf₂x₁, hf₁x₁⟩ := exists_apply_zero_apply_one_of_dual hf₁'
  obtain ⟨x₂, hf₁x₂, hf₂x₂⟩ := exists_apply_zero_apply_one_of_dual hf₂
  exact ⟨x₁, x₂, hf₁x₁, hf₁x₂, hf₂x₁, hf₂x₂⟩

/-- If `x₁ ≠ 0`, `x₂ ∉ span {x₁}`, and `f₁.smulRight x₁ + f₂.smulRight x₂ = 0`, then
`f₁ = 0` and `f₂ = 0`. -/
theorem eq_zero_of_smulRight_add_smulRight_left {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x₁ x₂ : X} {f₁ f₂ : StrongDual 𝕜 X}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ∉ Submodule.span 𝕜 {x₁})
    (hsum : f₁.smulRight x₁ + f₂.smulRight x₂ = 0) :
    f₁ = 0 ∧ f₂ = 0 := by
  have hpt : ∀ y : X, f₁ y = 0 ∧ f₂ y = 0 := fun y ↦ by
    have hev : f₁ y • x₁ + f₂ y • x₂ = 0 := by
      simpa using DFunLike.congr_fun hsum y
    have hf₂y : f₂ y = 0 := by
      by_contra h2
      apply hx₂
      rw [Submodule.mem_span_singleton]
      refine ⟨-(f₂ y)⁻¹ * f₁ y, ?_⟩
      have h1 : f₂ y • x₂ = -(f₁ y • x₁) := eq_neg_of_add_eq_zero_right hev
      calc (-(f₂ y)⁻¹ * f₁ y) • x₁
          = (f₂ y)⁻¹ • (-(f₁ y • x₁)) := by rw [neg_mul, neg_smul, mul_smul, smul_neg]
        _ = (f₂ y)⁻¹ • (f₂ y • x₂) := by rw [← h1]
        _ = x₂ := inv_smul_smul₀ h2 x₂
    have hf₁y : f₁ y = 0 := by
      rw [hf₂y, zero_smul, add_zero, smul_eq_zero] at hev
      exact hev.resolve_right hx₁
    exact ⟨hf₁y, hf₂y⟩
  exact ⟨ContinuousLinearMap.ext fun y ↦ (hpt y).1, ContinuousLinearMap.ext fun y ↦ (hpt y).2⟩

/-- If `f₁ ≠ 0`, `f₂ ∉ span {f₁}`, and `f₁.smulRight x₁ + f₂.smulRight x₂ = 0`, then
`x₁ = 0` and `x₂ = 0`. -/
theorem eq_zero_of_smulRight_add_smulRight_right {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {x₁ x₂ : X} {f₁ f₂ : StrongDual 𝕜 X}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ∉ Submodule.span 𝕜 {f₁})
    (hsum : f₁.smulRight x₁ + f₂.smulRight x₂ = 0) :
    x₁ = 0 ∧ x₂ = 0 := by
  obtain ⟨y₁, y₂, h11, h12, h21, h22⟩ := exists_pair_eq_one_eq_zero_of_dual hf₁ hf₂
  have hy₁ : x₁ = 0 := by
    have hev := DFunLike.congr_fun hsum y₁
    simpa [h11, h21] using hev
  have hy₂ : x₂ = 0 := by
    have hev := DFunLike.congr_fun hsum y₂
    simpa [h12, h22] using hev
  exact ⟨hy₁, hy₂⟩

/-- If `T x ∈ span {x}` for every `x` in a submodule `S`, then `T` acts as scalar multiplication
on `S`. -/
theorem eq_smul_id_of_forall_mem_span {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (S : Submodule 𝕜 E) (T : E →ₗ[𝕜] E)
    (hT : ∀ x ∈ S, T x ∈ Submodule.span 𝕜 {x}) :
    ∃ β : 𝕜, ∀ x ∈ S, T x = β • x := by
  have hscalar : ∀ x : E, x ∈ S → ∃ c : 𝕜, T x = c • x := fun x hx ↦ by
    have hmem := hT x hx
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  by_cases hbot : S = ⊥
  · refine ⟨0, fun x hx ↦ ?_⟩
    rw [hbot, Submodule.mem_bot] at hx
    simp [hx]
  · obtain ⟨u₀, hu₀S, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨β, hβ⟩ := hscalar u₀ hu₀S
    refine ⟨β, fun x hx ↦ ?_⟩
    have h_indep : ∀ (a b : E), a ∈ S → b ∈ S → a ≠ 0 → b ∉ Submodule.span 𝕜 {a} →
        ∀ (ca cb cab : 𝕜), T a = ca • a → T b = cb • b → T (a + b) = cab • (a + b) →
          ca = cb := fun a b _ _ ha0 hba ca cb cab hca hcb hcab ↦ by
      have hlin : (cab - ca) • a + (cab - cb) • b = 0 := by
        calc (cab - ca) • a + (cab - cb) • b
            = cab • (a + b) - (ca • a + cb • b) := by simp only [sub_smul, smul_add]; abel
          _ = T (a + b) - (T a + T b) := by rw [hcab, hca, hcb]
          _ = 0 := by rw [map_add, sub_self]
      have hcb_eq : cab - cb = 0 := by
        by_contra hnz
        apply hba
        rw [Submodule.mem_span_singleton]
        refine ⟨-(cab - cb)⁻¹ * (cab - ca), ?_⟩
        have h1 : (cab - cb) • b = -((cab - ca) • a) := eq_neg_of_add_eq_zero_right hlin
        calc (-(cab - cb)⁻¹ * (cab - ca)) • a
            = (cab - cb)⁻¹ • (-((cab - ca) • a)) := by rw [neg_mul, neg_smul, mul_smul, smul_neg]
          _ = (cab - cb)⁻¹ • ((cab - cb) • b) := by rw [← h1]
          _ = b := inv_smul_smul₀ hnz b
      have hca_eq : cab - ca = 0 := by
        rw [hcb_eq, zero_smul, add_zero, smul_eq_zero] at hlin
        exact hlin.resolve_right ha0
      calc ca = cab := (sub_eq_zero.mp hca_eq).symm
        _ = cb := sub_eq_zero.mp hcb_eq
    obtain ⟨cx, hcx⟩ := hscalar x hx
    by_cases hx_span : x ∈ Submodule.span 𝕜 {u₀}
    · rw [Submodule.mem_span_singleton] at hx_span
      obtain ⟨r, rfl⟩ := hx_span
      calc T (r • u₀) = r • T u₀ := map_smul T r u₀
        _ = r • (β • u₀) := by rw [hβ]
        _ = β • (r • u₀) := smul_comm r β u₀
    · obtain ⟨cux, hcux⟩ := hscalar (u₀ + x) (add_mem hu₀S hx)
      have hβ_eq := h_indep u₀ x hu₀S hx hu₀0 hx_span β cx cux hβ hcx hcux
      rw [hcx, hβ_eq]

/-- On an infinite-dimensional normed space, a surjective bounded operator cannot equal a nonzero
scalar multiple of a finite-rank sum of rank-one operators; hence any scalar `c` with `c • W` a
finite sum of rank-one operators vanishes. -/
theorem coeff_eq_zero_of_smul_eq_finset_sum_smulRight {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hinf : ¬ FiniteDimensional 𝕜 X)
    {W : X →L[𝕜] X} (hW : Function.Surjective W) {c : 𝕜}
    {ι : Type*} (s : Finset ι) (u : ι → X) (g : ι → StrongDual 𝕜 X)
    (heq : c • W = ∑ i ∈ s, (g i).smulRight (u i)) :
    c = 0 := by
  classical
  by_contra hc0
  have hrange_fin : FiniteDimensional 𝕜 (LinearMap.range ((c • W : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
    rw [heq]
    have hle : LinearMap.range ((∑ i ∈ s, (g i).smulRight (u i) : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤
        Submodule.span 𝕜 ((s.image u : Finset X) : Set X) := by
      rintro y ⟨x, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
        smulRight_apply]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 ((s.image u : Finset X) : Set X)) :=
      FiniteDimensional.span_of_finite 𝕜 (s.image u).finite_toSet
    exact Submodule.finiteDimensional_of_le hle
  have hrange_top : LinearMap.range ((c • W : X →L[𝕜] X) : X →ₗ[𝕜] X) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨x, hx⟩ := hW (c⁻¹ • y)
    exact ⟨x, by simp [hx, smul_smul, mul_inv_cancel₀ hc0]⟩
  rw [hrange_top] at hrange_fin
  exact hinf (Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule 𝕜 X) rfl))

end LinearAlgebraHelpers

/-! ### Rank-One Resolvent Inversion Helpers -/

section ResolventHelpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Explicit inverse of `1 - f.smulRight u` whenever `f u ≠ 1`. -/
theorem one_sub_smulRight_mul_inv (u : X) (f : StrongDual 𝕜 X) (hfu : f u ≠ 1) :
    (1 - f.smulRight u) * (1 + (1 - f u)⁻¹ • f.smulRight u) = 1 := by
  have h1 : 1 - f u ≠ 0 := sub_ne_zero.mpr hfu.symm
  have hcoeff : (1 - f u)⁻¹ - 1 - (1 - f u)⁻¹ * f u = 0 := by
    field_simp [h1]
    ring
  ext z
  simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self,
    smul_apply, smulRight_apply, map_add, map_smul]
  calc z - f z • u + (1 - f u)⁻¹ • f z • (u - f u • u)
      = z + (f z * ((1 - f u)⁻¹ - 1 - (1 - f u)⁻¹ * f u)) • u := by module
    _ = z := by rw [hcoeff, mul_zero, zero_smul, add_zero]

/-- Left inverse of `1 - f.smulRight u` whenever `f u ≠ 1`. -/
theorem inv_mul_one_sub_smulRight (u : X) (f : StrongDual 𝕜 X) (hfu : f u ≠ 1) :
    (1 + (1 - f u)⁻¹ • f.smulRight u) * (1 - f.smulRight u) = 1 := by
  have h1 : 1 - f u ≠ 0 := sub_ne_zero.mpr hfu.symm
  have hcoeff : (1 - f u)⁻¹ - 1 - (1 - f u)⁻¹ * f u = 0 := by
    field_simp [h1]
    ring
  calc (1 + (1 - f u)⁻¹ • f.smulRight u) * (1 - f.smulRight u)
      = 1 + (1 - f u)⁻¹ • f.smulRight u - f.smulRight u -
          (1 - f u)⁻¹ • (f.smulRight u * f.smulRight u) := by
        simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc]
        abel
    _ = 1 + ((1 - f u)⁻¹ - 1 - (1 - f u)⁻¹ * f u) • f.smulRight u := by
        rw [BanachNest.smulRight_sq]
        simp only [smul_smul, sub_smul, one_smul]
        abel
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

/-- For `‖T‖ + ‖x‖ * ‖f‖ < ‖μ‖`, `1 - f ((μ • 1 - T)⁻¹ʳ x) ≠ 0` and `(μ • 1 - T - f.smulRight x)`
is invertible in `BanachNest.nestAlgebra 𝒩` with inverse
`(1 + (1 - f (W x))⁻¹ • f.smulRight (W x)) * W` where `W = (μ • 1 - T)⁻¹ʳ`. -/
theorem smul_one_sub_smulRight_inv_spec [CompleteSpace X]
    {𝒩 : Set (ClosedSubmodule 𝕜 X)} {T : X →L[𝕜] X}
    (hT : T ∈ BanachNest.nestAlgebra 𝒩) {x : X} {f : StrongDual 𝕜 X}
    (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩) {μ : 𝕜}
    (hμ : ‖T‖ + ‖x‖ * ‖f‖ < ‖μ‖) :
    let W := (μ • (1 : X →L[𝕜] X) - T)⁻¹ʳ
    let B := (1 + (1 - f (W x))⁻¹ • f.smulRight (W x)) * W
    W ∈ BanachNest.nestAlgebra 𝒩 ∧
    1 - f (W x) ≠ 0 ∧
    B ∈ BanachNest.nestAlgebra 𝒩 ∧
    (μ • (1 : X →L[𝕜] X) - T - f.smulRight x) * B = 1 ∧
    B * (μ • (1 : X →L[𝕜] X) - T - f.smulRight x) = 1 := by
  intro W B
  have hTμ : ‖T‖ < ‖μ‖ := lt_of_le_of_lt
    (le_add_of_nonneg_right (mul_nonneg (norm_nonneg x) (norm_nonneg f))) hμ
  have hW_mem : W ∈ BanachNest.nestAlgebra 𝒩 :=
    BanachNest.inv_smul_one_sub_mem_nestAlgebra hT hTμ
  have hunitW : IsUnit (μ • (1 : X →L[𝕜] X) - T) :=
    BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ
  have hMW : (μ • (1 : X →L[𝕜] X) - T) * W = 1 :=
    Ring.mul_inverse_cancel _ hunitW
  have hWM : W * (μ • (1 : X →L[𝕜] X) - T) = 1 :=
    Ring.inverse_mul_cancel _ hunitW
  have hW_norm : ‖W‖ ≤ (‖μ‖ - ‖T‖)⁻¹ := BanachNest.norm_inv_smul_one_sub_le hTμ
  have hμT_pos : 0 < ‖μ‖ - ‖T‖ := sub_pos.mpr hTμ
  have hfx_lt : ‖f (W x)‖ < 1 := by
    calc ‖f (W x)‖ ≤ ‖f‖ * ‖W x‖ := f.le_opNorm (W x)
      _ ≤ ‖f‖ * (‖W‖ * ‖x‖) := by
          gcongr
          exact W.le_opNorm x
      _ = ‖x‖ * ‖f‖ * ‖W‖ := by ring
      _ ≤ ‖x‖ * ‖f‖ * (‖μ‖ - ‖T‖)⁻¹ := by
          gcongr
      _ < (‖μ‖ - ‖T‖) * (‖μ‖ - ‖T‖)⁻¹ := by
          have hxf_lt : ‖x‖ * ‖f‖ < ‖μ‖ - ‖T‖ := lt_sub_iff_add_lt'.mpr hμ
          exact mul_lt_mul_of_pos_right hxf_lt (inv_pos.mpr hμT_pos)
      _ = 1 := mul_inv_cancel₀ hμT_pos.ne'
  have hfu_ne : f (W x) ≠ 1 := fun h1 ↦ by
    rw [h1, norm_one] at hfx_lt
    exact lt_irrefl 1 hfx_lt
  have h1_sub_ne : 1 - f (W x) ≠ 0 := sub_ne_zero.mpr hfu_ne.symm
  have hWxf_mem : f.smulRight (W x) ∈ BanachNest.nestAlgebra 𝒩 := by
    rw [← comp_smulRight]
    exact mul_mem hW_mem hxf
  have hB_mem : B ∈ BanachNest.nestAlgebra 𝒩 :=
    mul_mem (add_mem (one_mem _) ((BanachNest.nestAlgebra 𝒩).smul_mem hWxf_mem _)) hW_mem
  have hfac : μ • (1 : X →L[𝕜] X) - T - f.smulRight x =
      (μ • (1 : X →L[𝕜] X) - T) * (1 - f.smulRight (W x)) := by
    rw [mul_sub, mul_one, comp_smulRight]
    have hMWx : (μ • (1 : X →L[𝕜] X) - T) (W x) = x := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hMW x
    rw [hMWx]
  have hAB : (μ • (1 : X →L[𝕜] X) - T - f.smulRight x) * B = 1 := by
    rw [hfac, mul_assoc]
    calc (μ • (1 : X →L[𝕜] X) - T) *
          ((1 - f.smulRight (W x)) * ((1 + (1 - f (W x))⁻¹ • f.smulRight (W x)) * W))
        = (μ • (1 : X →L[𝕜] X) - T) *
            (((1 - f.smulRight (W x)) * (1 + (1 - f (W x))⁻¹ • f.smulRight (W x))) * W) := by
          rw [mul_assoc]
      _ = (μ • (1 : X →L[𝕜] X) - T) * (1 * W) := by
          rw [one_sub_smulRight_mul_inv (W x) f hfu_ne]
      _ = 1 := by rw [one_mul, hMW]
  have hBA : B * (μ • (1 : X →L[𝕜] X) - T - f.smulRight x) = 1 := by
    rw [hfac]
    calc ((1 + (1 - f (W x))⁻¹ • f.smulRight (W x)) * W) *
          ((μ • (1 : X →L[𝕜] X) - T) * (1 - f.smulRight (W x)))
        = (1 + (1 - f (W x))⁻¹ • f.smulRight (W x)) *
            ((W * (μ • (1 : X →L[𝕜] X) - T)) * (1 - f.smulRight (W x))) := by
          simp only [mul_assoc]
      _ = (1 + (1 - f (W x))⁻¹ • f.smulRight (W x)) * (1 - f.smulRight (W x)) := by
          rw [hWM, one_mul]
      _ = 1 := inv_mul_one_sub_smulRight (W x) f hfu_ne
  exact ⟨hW_mem, h1_sub_ne, hB_mem, hAB, hBA⟩

end ResolventHelpers

end Papers.arxiv_1311_5276
