module

public import PaperLib.Analysis.BanachAlgebra.NonUnitalGKZ
public import PaperLib.Analysis.CStarAlgebra.BidualMultiplier
public import PaperLib.Analysis.CStarAlgebra.ZeroProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_1312_6850.Defs
public import Papers.arxiv_1312_6850.Examples

import PaperLib.Analysis.VonNeumannAlgebra.LocalHom
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# Main Theorems on Local and 2-Local Representations of C*-Algebras

This file formalizes the main structural theorems, multiplier/bidual extensions, projection
predicates, representations, linearity equivalence, and concrete connections of Section 2 and
Section 3 of Antonio M. Peralta, *"A note on 2-local representations of C*-algebras"*
(`arXiv:1312.6850v2`):

1. **Bitranspose of Jordan and Jordan `⋆`-homomorphisms**: bounded Jordan homomorphisms and
   (not a priori bounded) Jordan `⋆`-homomorphisms between `C*`-algebras lift via
   `envelopingBitranspose` to Jordan (respectively Jordan `⋆`-) homomorphisms between their
   enveloping von Neumann algebras (`IsJordanHom.envelopingBitranspose`,
   `IsJordanStarHom.envelopingBitranspose_clm`, `IsJordanStarHom.envelopingBitranspose`).
2. **Local homomorphisms into commutative `C*`-algebras**: for any linear local homomorphism
   `T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)`, each point-evaluation composition `δ_s ∘ T` is a non-unital
   `⋆`-homomorphism (uniquely a point evaluation `δ_t` when nonzero on locally compact Hausdorff
   `L₁`), and `T` itself is a non-unital `⋆`-homomorphism
   (`IsLocalHom.evalCompNonUnitalStarAlgHom`,
   `IsLocalHom.existsUnique_eval_of_eval_comp_ne_zero`,
   `IsLocalHom.toNonUnitalStarAlgHomZeroAtInfty`). More generally, any linear local homomorphism
   from an arbitrary `C*`-algebra `A` into a commutative `C*`-algebra `B` is a non-unital
   `⋆`-homomorphism and hence a continuous Jordan `⋆`-homomorphism
   (`IsLocalHom.toNonUnitalStarAlgHomOfCommCodomain`,
   `IsLocalHom.isJordanStarHom_of_commCodomain`,
   `IsLocalHom.continuous_of_commCodomain`).
3. **Local homomorphisms on von Neumann algebras**: every bounded linear local homomorphism from a
   von Neumann algebra `M` into a `C*`-algebra `B` is a Jordan homomorphism, and every linear local
   `⋆`-homomorphism `M →ₗ[ℂ] B` is a continuous Jordan `⋆`-homomorphism
   (`IsLocalHom.isJordanHom_vonNeumann`, `IsLocalStarHom.isJordanStarHom_vonNeumann`).
4. **Zero-product preservation on the multiplier algebra**: the restriction `bidualMultiplierMap T`
   of `T**` to `𝓜(ℂ, A) →L[ℂ] envelopingVonNeumann B` preserves zero products whenever `T`
   preserves zero products (`PreservesZeroProducts.bidualMultiplierMap`, together with the bidual
   Arens-product formulation `PreservesZeroProducts.arensMul_bidualMultiplier`).
5. **Compact-`G_δ` projections, range projections, and bounded Jordan zero-product preservers**:
   definitions and non-vacuity of `IsCompactGDeltaProj` and `IsRangeProj` in
   `envelopingVonNeumann A`, multiplicativity of bounded Jordan homomorphisms preserving zero
   products on unital `C*`-algebras (`IsJordanHom.map_mul_of_preservesZeroProducts`,
   `IsJordanHom.toNonUnitalAlgHomOfPreservesZeroProducts`), and the intermediate bidual
   identities (`IsJordanHom.envelopingBitranspose_idempotent_identities`,
   `IsJordanHom.map_mul_mid_of_mul_eq_zero`,
   `IsJordanHom.envelopingBitranspose_map_mul`).
6. **2-local homomorphisms, 2-local `⋆`-homomorphisms, representations, and linearity problem**:
   every bounded linear 2-local homomorphism between (possibly non-unital) `C*`-algebras is a
   homomorphism (`IsTwoLocalHom.map_mul`, `IsTwoLocalHom.toNonUnitalAlgHom`), every linear 2-local
   `⋆`-homomorphism is a `⋆`-homomorphism (`IsTwoLocalStarHom.map_mul`,
   `IsTwoLocalStarHom.map_star`, `IsTwoLocalStarHom.toNonUnitalStarAlgHom`), every 2-local
   (`⋆`-)representation on a Hilbert space is a (`⋆`-)representation
   (`IsTwoLocalRep.map_mul`, `IsTwoLocalRep.toNonUnitalAlgHom`,
   `IsTwoLocalStarRep.toNonUnitalStarAlgHom`), and the equivalence of dropping linearity on 2-local
   (`⋆`-)homomorphisms with automatic linearity
   (`IsTwoLocalStarHom.exists_nonUnitalStarAlgHom_iff_isLinearMap`,
   `IsTwoLocalHom.exists_continuous_nonUnitalAlgHom_iff_isLinearMap`).
7. **Connections to concrete matrix and `C₀(ℝ, ℂ)` maps**: predicate verifications for
   `matrixTwoTransposeMap`, `popMap`, and a non-degenerate translation `⋆`-automorphism on the
   non-unital infinite-dimensional algebra `C₀(ℝ, ℂ)`.

## Main declarations

In `namespace Papers.«arxiv-1312.6850»`:

* `IsJordanHom.envelopingBitranspose`, `IsJordanStarHom.envelopingBitranspose_clm`,
  `IsJordanStarHom.envelopingBitranspose`
* `evalZeroAtInftyLinearMap`, `IsLocalHom.evalCompNonUnitalStarAlgHom`,
  `IsLocalHom.existsUnique_eval_of_eval_comp_ne_zero`,
  `IsLocalHom.toNonUnitalStarAlgHomZeroAtInfty`, `IsLocalHom.toNonUnitalStarAlgHomOfCommCodomain`,
  `IsLocalHom.isJordanStarHom_of_commCodomain`, `IsLocalHom.continuous_of_commCodomain`
* `IsLocalHom.isJordanHom_vonNeumann`, `IsLocalStarHom.isJordanStarHom_vonNeumann`
* `envelopingMultiplierCLM`, `bidualMultiplierMap`, `PreservesZeroProducts.bidualMultiplierMap`,
  `PreservesZeroProducts.arensMul_bidualMultiplier`
* `IsCompactGDeltaProj`, `IsRangeProj`, `isCompactGDeltaProj_one`, `isRangeProj_one`,
  `IsJordanHom.map_mul_of_preservesZeroProducts`,
  `IsJordanHom.toNonUnitalAlgHomOfPreservesZeroProducts`,
  `IsJordanHom.envelopingBitranspose_idempotent_identities`,
  `IsJordanHom.map_mul_mid_of_mul_eq_zero`, `IsJordanHom.envelopingBitranspose_map_mul`
* `IsTwoLocalHom.map_mul`, `IsTwoLocalHom.toNonUnitalAlgHom`, `IsTwoLocalStarHom.map_mul`,
  `IsTwoLocalStarHom.map_star`, `IsTwoLocalStarHom.toNonUnitalStarAlgHom`,
  `IsTwoLocalRep.map_mul`, `IsTwoLocalRep.toNonUnitalAlgHom`, `IsTwoLocalStarRep.map_mul`,
  `IsTwoLocalStarRep.map_star`, `IsTwoLocalStarRep.toNonUnitalStarAlgHom`,
  `IsTwoLocalStarHom.exists_nonUnitalStarAlgHom_iff_isLinearMap`,
  `IsTwoLocalHom.exists_continuous_nonUnitalAlgHom_iff_isLinearMap`
* `matrixTwoTransposeMap_isLocalStarHom_pred`, `matrixTwoTransposeMap_isJordanStarHom`,
  `matrixTwoTransposeMap_not_preservesZeroProducts`, `matrixTwoTransposeMap_not_isTwoLocalHom`,
  `matrixTwoTransposeMap_not_isTwoLocalStarHom`, `popMap_isJordanStarHom`,
  `popMap_isLocalStarHom_pred`, `popMap_not_preservesZeroProducts_pred`, `popMap_not_isTwoLocalHom`,
  `popMap_not_isTwoLocalStarHom`, `realShiftStarAlgHom`, `realShiftStarAlgHom_isTwoLocalStarHom`,
  `realShiftStarAlgHom_ne_zero_and_ne_id`

## Source correspondence

* Section 2 (`main.tex` line 156): `IsJordanHom.envelopingBitranspose`,
  `IsJordanStarHom.envelopingBitranspose_clm`, `IsJordanStarHom.envelopingBitranspose`.
* Proposition 3.2 (`main.tex` lines 193–197):
  `evalZeroAtInftyLinearMap`, `IsLocalHom.evalCompNonUnitalStarAlgHom`,
  `IsLocalHom.existsUnique_eval_of_eval_comp_ne_zero`,
  `IsLocalHom.toNonUnitalStarAlgHomZeroAtInfty`.
* Corollary 3.3 (`main.tex` lines 199–205):
  `IsLocalHom.toNonUnitalStarAlgHomOfCommCodomain`,
  `IsLocalHom.isJordanStarHom_of_commCodomain`,
  `IsLocalHom.continuous_of_commCodomain`.
* Real `C([0, 1], ℝ)` remark (`main.tex` lines 207–208):
  `realUnitIntervalIntegral`, `realUnitIntervalIntegral_exists_eval`,
  `realUnitIntervalIntegral_isLocalHom`, `realUnitIntervalIntegral_not_multiplicative`
  (re-exported from `PaperLib.Analysis.BanachAlgebra.NonUnitalGKZ`).
* Corollary 3.5 (`main.tex` lines 220–224):
  `IsLocalHom.isJordanHom_vonNeumann`, `IsLocalStarHom.isJordanStarHom_vonNeumann`.
* Proposition 3.7 (`main.tex` lines 253–263):
  `envelopingMultiplierCLM`, `bidualMultiplierMap`,
  `PreservesZeroProducts.bidualMultiplierMap`,
  `PreservesZeroProducts.arensMul_bidualMultiplier`.
* Compact-`G_δ` and range projections (`main.tex` line 265):
  `IsCompactGDeltaProj`, `IsRangeProj`, `isCompactGDeltaProj_one`, `isRangeProj_one`.
* Theorem 3.8 (`main.tex` lines 269–304, including Eqs. (3.3), (3.4), and (3.9)):
  `IsJordanHom.map_mul_of_preservesZeroProducts`,
  `IsJordanHom.toNonUnitalAlgHomOfPreservesZeroProducts`,
  `IsJordanHom.envelopingBitranspose_idempotent_identities`,
  `IsJordanHom.map_mul_mid_of_mul_eq_zero`,
  `IsJordanHom.envelopingBitranspose_map_mul`.
* Theorem 3.9 (`main.tex` lines 308–316):
  `IsTwoLocalHom.map_mul`, `IsTwoLocalHom.toNonUnitalAlgHom`,
  `IsTwoLocalStarHom.map_mul`, `IsTwoLocalStarHom.map_star`,
  `IsTwoLocalStarHom.toNonUnitalStarAlgHom`.
* Corollary 3.10 (`main.tex` lines 320–323):
  `IsTwoLocalRep.map_mul`, `IsTwoLocalRep.toNonUnitalAlgHom`,
  `IsTwoLocalStarRep.map_mul`, `IsTwoLocalStarRep.map_star`,
  `IsTwoLocalStarRep.toNonUnitalStarAlgHom`.
* Remark 3.11 (`main.tex` line 326):
  `CStarAlgebra.map_one_mul_map_mul_of_mul_eq_zero`,
  `CStarAlgebra.map_one_mul_of_jordan_of_mul_eq_zero`,
  `CStarAlgebra.mul_map_one_of_jordan_of_mul_eq_zero`,
  `CStarAlgebra.map_mul_of_jordan_of_mul_eq_zero`
  (re-exported from `PaperLib.Analysis.CStarAlgebra.ZeroProduct`).
* Problem 3.12 (`main.tex` line 329):
  `IsTwoLocalStarHom.exists_nonUnitalStarAlgHom_iff_isLinearMap`,
  `IsTwoLocalHom.exists_continuous_nonUnitalAlgHom_iff_isLinearMap`.
* Examples 3.13 & 3.14 (`main.tex` lines 336–560):
  `popMap_isJordanStarHom`, `popMap_isLocalStarHom_pred`,
  `popMap_not_preservesZeroProducts_pred`, `popMap_not_isTwoLocalHom`,
  `popMap_not_isTwoLocalStarHom`, `matrixTwoTransposeMap_isLocalStarHom_pred`,
  `matrixTwoTransposeMap_isJordanStarHom`, `matrixTwoTransposeMap_not_preservesZeroProducts`,
  `matrixTwoTransposeMap_not_isTwoLocalHom`, `matrixTwoTransposeMap_not_isTwoLocalStarHom`.

## Formalization Notes

In Example 3.13 (`main.tex` lines 350–540), Pop's map is in fact a local `⋆`-homomorphism
(`popMap_isLocalStarHom_pred`), while still failing zero-product preservation
(`popMap_not_preservesZeroProducts_pred`) and 2-locality (`popMap_not_isTwoLocalHom`).
-/

public section

namespace Papers.arxiv_1312_6850

open CStarAlgebra Filter Set Topology
open scoped ZeroAtInfty MultiplierAlgebra NNReal

/-! ### 1. Bitranspose of Jordan and Jordan `⋆`-homomorphisms -/

section JordanBitranspose

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The enveloping bitranspose of a bounded Jordan homomorphism between `C*`-algebras is a Jordan
homomorphism between their enveloping von Neumann algebras. -/
theorem IsJordanHom.envelopingBitranspose {T : A →L[ℂ] B} (hT : IsJordanHom T.toLinearMap) :
    IsJordanHom (CStarAlgebra.envelopingBitranspose T).toLinearMap :=
  (isJordanHom_iff _).mpr
    (envelopingBitranspose_mul_self_of_jordan T ((isJordanHom_iff _).mp hT))

/-- The enveloping bitranspose of a bounded Jordan `⋆`-homomorphism between `C*`-algebras is a
Jordan `⋆`-homomorphism between their enveloping von Neumann algebras. -/
theorem IsJordanStarHom.envelopingBitranspose_clm {T : A →L[ℂ] B}
    (hT : IsJordanStarHom T.toLinearMap) :
    IsJordanStarHom (CStarAlgebra.envelopingBitranspose T).toLinearMap := by
  obtain ⟨hJ, hstar⟩ := (isJordanStarHom_iff_map_star _).mp hT
  exact (isJordanStarHom_iff_map_star _).mpr
    ⟨hJ.envelopingBitranspose, envelopingBitranspose_star_of_map_star T hstar⟩

/-- Every Jordan `⋆`-homomorphism `T : A →ₗ[ℂ] B` between `C*`-algebras (automatically continuous)
lifts via `envelopingBitranspose` to a Jordan `⋆`-homomorphism between their enveloping von Neumann
algebras. -/
theorem IsJordanStarHom.envelopingBitranspose {T : A →ₗ[ℂ] B} (hT : IsJordanStarHom T) :
    IsJordanStarHom (CStarAlgebra.envelopingBitranspose hT.toContinuousLinearMap).toLinearMap := by
  refine IsJordanStarHom.envelopingBitranspose_clm (T := hT.toContinuousLinearMap) ?_
  have hJ := (isJordanHom_iff _).mp ((isJordanStarHom_iff _).mp hT).1
  have hstar := ((isJordanStarHom_iff_map_star _).mp hT).2
  exact (isJordanStarHom_iff_map_star _).mpr
    ⟨(isJordanHom_iff _).mpr fun a ↦ by simpa using hJ a, fun a ↦ by simpa using hstar a⟩

end JordanBitranspose

/-! ### 2. Local homomorphisms on `C₀(L, ℂ)` and into commutative `C*`-algebras -/

section AbelianCodomain

/-- Point evaluation at `s : L` as a `ℂ`-linear functional `C₀(L, ℂ) →ₗ[ℂ] ℂ`. -/
def evalZeroAtInftyLinearMap {L : Type*} [TopologicalSpace L] (s : L) : C₀(L, ℂ) →ₗ[ℂ] ℂ where
  toFun f := f s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `evalZeroAtInftyLinearMap`. -/
theorem evalZeroAtInftyLinearMap_def {L : Type*} [TopologicalSpace L] (s : L) (f : C₀(L, ℂ)) :
    evalZeroAtInftyLinearMap s f = f s := by rfl

@[simp, grind =]
theorem evalZeroAtInftyLinearMap_apply {L : Type*} [TopologicalSpace L] (s : L) (f : C₀(L, ℂ)) :
    evalZeroAtInftyLinearMap s f = f s := by rfl

/-- For any `ℂ`-linear local homomorphism `T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)` and `s : L₂`, the
composed functional `f ↦ T f s` is a non-unital `⋆`-algebra homomorphism `C₀(L₁, ℂ) →⋆ₙₐ[ℂ] ℂ`. -/
noncomputable def IsLocalHom.evalCompNonUnitalStarAlgHom {L₁ L₂ : Type*} [TopologicalSpace L₁]
    [TopologicalSpace L₂] {T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)} (hT : IsLocalHom T) (s : L₂) :
    C₀(L₁, ℂ) →⋆ₙₐ[ℂ] ℂ :=
  LinearMap.toNonUnitalStarAlgHomOfLocalComplex
    (φ := (evalZeroAtInftyLinearMap s).comp T)
    (fun f ↦ by
      obtain ⟨Ψ, hΨ⟩ := (isLocalHom_iff T).mp hT f
      exact ⟨(ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom s).toNonUnitalAlgHom.comp Ψ, by
        simp [hΨ]⟩)

/-- Definitional unfolding of `IsLocalHom.evalCompNonUnitalStarAlgHom`. -/
theorem IsLocalHom.evalCompNonUnitalStarAlgHom_def {L₁ L₂ : Type*} [TopologicalSpace L₁]
    [TopologicalSpace L₂] {T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)} (hT : IsLocalHom T) (s : L₂)
    (f : C₀(L₁, ℂ)) :
    hT.evalCompNonUnitalStarAlgHom s f = T f s := by
  simp [IsLocalHom.evalCompNonUnitalStarAlgHom]

@[simp, grind =]
theorem IsLocalHom.evalCompNonUnitalStarAlgHom_apply {L₁ L₂ : Type*} [TopologicalSpace L₁]
    [TopologicalSpace L₂] {T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)} (hT : IsLocalHom T) (s : L₂)
    (f : C₀(L₁, ℂ)) :
    hT.evalCompNonUnitalStarAlgHom s f = T f s := by
  simp [IsLocalHom.evalCompNonUnitalStarAlgHom]

/-- On a locally compact Hausdorff space `L₁`, if `T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)` is a local
homomorphism and `δ_s ∘ T ≠ 0` at `s : L₂`, then `f ↦ T f s` is evaluation at a unique `t : L₁`. -/
theorem IsLocalHom.existsUnique_eval_of_eval_comp_ne_zero {L₁ L₂ : Type*} [TopologicalSpace L₁]
    [LocallyCompactSpace L₁] [T2Space L₁] [TopologicalSpace L₂]
    {T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)} (hT : IsLocalHom T) {s : L₂}
    (hs : (evalZeroAtInftyLinearMap s).comp T ≠ 0) :
    ∃! t : L₁, ∀ f : C₀(L₁, ℂ), T f s = f t := by
  simpa using ZeroAtInftyContinuousMap.existsUnique_eval_of_local_ne_zero
    (φ := (evalZeroAtInftyLinearMap s).comp T)
    (fun f ↦ by
      obtain ⟨Ψ, hΨ⟩ := (isLocalHom_iff T).mp hT f
      exact ⟨(ZeroAtInftyContinuousMap.evalNonUnitalStarAlgHom s).toNonUnitalAlgHom.comp Ψ, by
        simp [hΨ]⟩)
    hs

/-- Every `ℂ`-linear local homomorphism `T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)` between `C₀`-algebras is a
non-unital `⋆`-algebra homomorphism. -/
noncomputable def IsLocalHom.toNonUnitalStarAlgHomZeroAtInfty {L₁ L₂ : Type*} [TopologicalSpace L₁]
    [TopologicalSpace L₂] {T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)} (hT : IsLocalHom T) :
    C₀(L₁, ℂ) →⋆ₙₐ[ℂ] C₀(L₂, ℂ) where
  toFun := T
  map_zero' := map_zero T
  map_add' := map_add T
  map_smul' := map_smul T
  map_mul' f g := by
    ext s
    have h := map_mul (hT.evalCompNonUnitalStarAlgHom s) f g
    simpa using h
  map_star' f := by
    ext s
    have h := map_star (hT.evalCompNonUnitalStarAlgHom s) f
    simpa using h

/-- Definitional unfolding of `IsLocalHom.toNonUnitalStarAlgHomZeroAtInfty`. -/
theorem IsLocalHom.toNonUnitalStarAlgHomZeroAtInfty_def {L₁ L₂ : Type*} [TopologicalSpace L₁]
    [TopologicalSpace L₂] {T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)} (hT : IsLocalHom T) (f : C₀(L₁, ℂ)) :
    hT.toNonUnitalStarAlgHomZeroAtInfty f = T f := by rfl

@[simp, grind =]
theorem IsLocalHom.toNonUnitalStarAlgHomZeroAtInfty_apply {L₁ L₂ : Type*} [TopologicalSpace L₁]
    [TopologicalSpace L₂] {T : C₀(L₁, ℂ) →ₗ[ℂ] C₀(L₂, ℂ)} (hT : IsLocalHom T) (f : C₀(L₁, ℂ)) :
    hT.toNonUnitalStarAlgHomZeroAtInfty f = T f := by rfl

section CommCodomainGeneral

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCommCStarAlgebra B]

private noncomputable def inrCharacterNonUnitalAlgHom
    (χ : WeakDual.characterSpace ℂ (Unitization ℂ B)) : B →ₙₐ[ℂ] ℂ where
  toFun b := χ (b : Unitization ℂ B)
  map_zero' := by simp
  map_add' x y := by simp
  map_smul' c x := by
    change (WeakDual.CharacterSpace.equivAlgHom χ) ((c • x : B) : Unitization ℂ B) =
      c • (WeakDual.CharacterSpace.equivAlgHom χ) (x : Unitization ℂ B)
    rw [Unitization.inr_smul, map_smul]
  map_mul' x y := by
    change (WeakDual.CharacterSpace.equivAlgHom χ) ((x * y : B) : Unitization ℂ B) =
      (WeakDual.CharacterSpace.equivAlgHom χ) (x : Unitization ℂ B) *
        (WeakDual.CharacterSpace.equivAlgHom χ) (y : Unitization ℂ B)
    rw [Unitization.inr_mul, map_mul]

private noncomputable def inrCharacterLinearMap
    (χ : WeakDual.characterSpace ℂ (Unitization ℂ B)) : B →ₗ[ℂ] ℂ where
  toFun := inrCharacterNonUnitalAlgHom χ
  map_add' := map_add (inrCharacterNonUnitalAlgHom χ)
  map_smul' := map_smul (inrCharacterNonUnitalAlgHom χ)

@[simp]
private lemma inrCharacterLinearMap_apply (χ : WeakDual.characterSpace ℂ (Unitization ℂ B))
    (b : B) : inrCharacterLinearMap χ b = inrCharacterNonUnitalAlgHom χ b := rfl

private lemma eq_of_forall_inrCharacter (x y : B)
    (h : ∀ χ : WeakDual.characterSpace ℂ (Unitization ℂ B),
      inrCharacterNonUnitalAlgHom χ x = inrCharacterNonUnitalAlgHom χ y) :
    x = y := by
  apply Unitization.inr_injective (R := ℂ)
  apply (gelfandTransform_isometry (Unitization ℂ B)).injective
  ext χ
  simpa [WeakDual.gelfandTransform_apply_apply, inrCharacterNonUnitalAlgHom] using h χ

/-- Every `ℂ`-linear local homomorphism from a `C*`-algebra `A` into a commutative `C*`-algebra `B`
is a non-unital `⋆`-algebra homomorphism. -/
noncomputable def IsLocalHom.toNonUnitalStarAlgHomOfCommCodomain {T : A →ₗ[ℂ] B}
    (hT : IsLocalHom T) : A →⋆ₙₐ[ℂ] B where
  toFun := T
  map_zero' := map_zero T
  map_add' := map_add T
  map_smul' := map_smul T
  map_mul' a₁ a₂ := by
    refine eq_of_forall_inrCharacter _ _ fun χ ↦ ?_
    let ψ : A →⋆ₙₐ[ℂ] ℂ :=
      LinearMap.toNonUnitalStarAlgHomOfLocalComplex
        (φ := (inrCharacterLinearMap χ).comp T)
        (fun a ↦ by
          obtain ⟨Φ, hΦ⟩ := (isLocalHom_iff T).mp hT a
          exact ⟨(inrCharacterNonUnitalAlgHom χ).comp Φ, by simp [hΦ]⟩)
    have hψ (x : A) : ψ x = inrCharacterNonUnitalAlgHom χ (T x) := by simp [ψ]
    calc
      inrCharacterNonUnitalAlgHom χ (T (a₁ * a₂)) = ψ (a₁ * a₂) := (hψ (a₁ * a₂)).symm
      _ = ψ a₁ * ψ a₂ := map_mul ψ a₁ a₂
      _ = inrCharacterNonUnitalAlgHom χ (T a₁) * inrCharacterNonUnitalAlgHom χ (T a₂) := by
        rw [hψ a₁, hψ a₂]
      _ = inrCharacterNonUnitalAlgHom χ (T a₁ * T a₂) :=
        (map_mul (inrCharacterNonUnitalAlgHom χ) (T a₁) (T a₂)).symm
  map_star' a := by
    refine eq_of_forall_inrCharacter _ _ fun χ ↦ ?_
    let ψ : A →⋆ₙₐ[ℂ] ℂ :=
      LinearMap.toNonUnitalStarAlgHomOfLocalComplex
        (φ := (inrCharacterLinearMap χ).comp T)
        (fun x ↦ by
          obtain ⟨Φ, hΦ⟩ := (isLocalHom_iff T).mp hT x
          exact ⟨(inrCharacterNonUnitalAlgHom χ).comp Φ, by simp [hΦ]⟩)
    have hψ (x : A) : ψ x = inrCharacterNonUnitalAlgHom χ (T x) := by simp [ψ]
    calc
      inrCharacterNonUnitalAlgHom χ (T (star a)) = ψ (star a) := (hψ (star a)).symm
      _ = star (ψ a) := map_star ψ a
      _ = star (inrCharacterNonUnitalAlgHom χ (T a)) := by rw [hψ a]
      _ = inrCharacterNonUnitalAlgHom χ (star (T a)) :=
        ((inrCharacterNonUnitalAlgHom χ).map_star_complex (T a)).symm

/-- Definitional unfolding of `IsLocalHom.toNonUnitalStarAlgHomOfCommCodomain`. -/
theorem IsLocalHom.toNonUnitalStarAlgHomOfCommCodomain_def {T : A →ₗ[ℂ] B} (hT : IsLocalHom T)
    (a : A) : hT.toNonUnitalStarAlgHomOfCommCodomain a = T a := by rfl

@[simp, grind =]
theorem IsLocalHom.toNonUnitalStarAlgHomOfCommCodomain_apply {T : A →ₗ[ℂ] B} (hT : IsLocalHom T)
    (a : A) : hT.toNonUnitalStarAlgHomOfCommCodomain a = T a := by rfl

/-- Every `ℂ`-linear local homomorphism from a `C*`-algebra `A` into a commutative `C*`-algebra `B`
is a Jordan `⋆`-homomorphism. -/
theorem IsLocalHom.isJordanStarHom_of_commCodomain {T : A →ₗ[ℂ] B} (hT : IsLocalHom T) :
    IsJordanStarHom T := by
  rw [isJordanStarHom_iff_map_star, isJordanHom_iff]
  exact ⟨fun a ↦ map_mul hT.toNonUnitalStarAlgHomOfCommCodomain a a,
    fun a ↦ map_star hT.toNonUnitalStarAlgHomOfCommCodomain a⟩

/-- Automatic continuity of `ℂ`-linear local homomorphisms from a `C*`-algebra into a commutative
`C*`-algebra. -/
theorem IsLocalHom.continuous_of_commCodomain {T : A →ₗ[ℂ] B} (hT : IsLocalHom T) :
    Continuous T :=
  hT.isJordanStarHom_of_commCodomain.continuous

end CommCodomainGeneral

end AbelianCodomain

/-! ### 3. Local homomorphisms on von Neumann algebras -/

section VonNeumannLocal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {B : Type*} [NonUnitalCStarAlgebra B]

/-- Every bounded linear local homomorphism from a von Neumann algebra `M` into a `C*`-algebra `B`
is a Jordan homomorphism. -/
theorem IsLocalHom.isJordanHom_vonNeumann {T : M →L[ℂ] B} (hT : IsLocalHom T) :
    IsJordanHom T.toLinearMap :=
  (isJordanHom_iff _).mpr (VonNeumannAlgebra.localHom_map_sq T ((isLocalHom_iff _).mp hT))

/-- Every `ℂ`-linear local `⋆`-homomorphism from a von Neumann algebra `M` into a `C*`-algebra `B`
(without assuming continuity) is a Jordan `⋆`-homomorphism. -/
theorem IsLocalStarHom.isJordanStarHom_vonNeumann {T : M →ₗ[ℂ] B} (hT : IsLocalStarHom T) :
    IsJordanStarHom T := by
  obtain ⟨-, -, hstar, hsq⟩ :=
    VonNeumannAlgebra.localStarHom_isJordanStarHom T ((isLocalStarHom_iff _).mp hT)
  exact (isJordanStarHom_iff_map_star T).mpr ⟨(isJordanHom_iff _).mpr hsq, hstar⟩

end VonNeumannLocal

/-! ### 4. Multiplier algebra restriction of the bitranspose and zero products -/

section MultiplierBitranspose

/-- The canonical isometric `⋆`-embedding `𝓜(ℂ, A) →⋆ₐ[ℂ] envelopingVonNeumann A` bundled as a
continuous `ℂ`-linear map. -/
noncomputable def envelopingMultiplierCLM (A : Type*) [NonUnitalCStarAlgebra A] :
    𝓜(ℂ, A) →L[ℂ] envelopingVonNeumann A :=
  LinearMap.mkContinuous (envelopingMultiplierRep A).toLinearMap 1 fun m ↦ by
    rw [one_mul]
    exact (norm_envelopingMultiplierRep A m).le

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Definitional unfolding of `envelopingMultiplierCLM`. -/
theorem envelopingMultiplierCLM_def (m : 𝓜(ℂ, A)) :
    envelopingMultiplierCLM A m = envelopingMultiplierRep A m := by rfl

@[simp, grind =]
theorem envelopingMultiplierCLM_apply (m : 𝓜(ℂ, A)) :
    envelopingMultiplierCLM A m = envelopingMultiplierRep A m := by rfl

/-- The restriction `T**|_{M(A)} : 𝓜(ℂ, A) →L[ℂ] envelopingVonNeumann B` of the enveloping
bitranspose of `T : A →L[ℂ] B` to the multiplier algebra `𝓜(ℂ, A)`. -/
noncomputable def bidualMultiplierMap (T : A →L[ℂ] B) :
    𝓜(ℂ, A) →L[ℂ] envelopingVonNeumann B :=
  (envelopingBitranspose T).comp (envelopingMultiplierCLM A)

/-- Definitional unfolding of `bidualMultiplierMap`. -/
theorem bidualMultiplierMap_def (T : A →L[ℂ] B) :
    bidualMultiplierMap T = (envelopingBitranspose T).comp (envelopingMultiplierCLM A) := by rfl

@[simp, grind =]
theorem bidualMultiplierMap_apply (T : A →L[ℂ] B) (m : 𝓜(ℂ, A)) :
    bidualMultiplierMap T m = envelopingBitranspose T (envelopingMultiplierRep A m) := by rfl

/-- Compatibility of `bidualMultiplierMap T` with the canonical embeddings of `A` and `B`. -/
@[grind =]
theorem bidualMultiplierMap_coe (T : A →L[ℂ] B) (a : A) :
    bidualMultiplierMap T (a : 𝓜(ℂ, A)) = toEnveloping B (T a) := by
  rw [bidualMultiplierMap_apply, envelopingMultiplierRep_coe, envelopingBitranspose_toEnveloping]

/-- If `T : A →L[ℂ] B` preserves zero products on `A`, then its multiplier-algebra bitranspose
restriction `bidualMultiplierMap T : 𝓜(ℂ, A) →L[ℂ] envelopingVonNeumann B` preserves zero products
on `𝓜(ℂ, A)`. -/
theorem PreservesZeroProducts.bidualMultiplierMap {T : A →L[ℂ] B}
    (hT : PreservesZeroProducts T) :
    PreservesZeroProducts (Papers.arxiv_1312_6850.bidualMultiplierMap T) := by
  rw [preservesZeroProducts_iff] at hT ⊢
  intro m n hmn
  let u : 𝓜(ℂ, A) := tripleCubeRoot m
  let v : 𝓜(ℂ, A) := tripleCubeRoot n
  have huv : u * v = 0 := tripleCubeRoot_mul_tripleCubeRoot_eq_zero hmn
  have hu_cube : u * star u * u = m := tripleCubeRoot_mul_star_mul m
  have hv_cube : v * star v * v = n := tripleCubeRoot_mul_star_mul n
  let p : A → A := fun x ↦ u.toProd.2 (u.toProd.1 (star x))
  let q : A → A := fun y ↦ v.toProd.2 (v.toProd.1 (star y))
  have hp_coe (x : A) : (p x : 𝓜(ℂ, A)) = u * star (x : 𝓜(ℂ, A)) * u := by
    dsimp [p]
    rw [← DoubleCentralizer.coe_mul_eq_coe_snd, ← DoubleCentralizer.mul_coe_eq_coe_fst,
      DoubleCentralizer.coe_star]
  have hq_coe (y : A) : (q y : 𝓜(ℂ, A)) = v * star (y : 𝓜(ℂ, A)) * v := by
    dsimp [q]
    rw [← DoubleCentralizer.coe_mul_eq_coe_snd, ← DoubleCentralizer.mul_coe_eq_coe_fst,
      DoubleCentralizer.coe_star]
  have hpq_zero (x y : A) : p x * q y = 0 := by
    apply DoubleCentralizer.coe_injective (𝕜 := ℂ)
    rw [DoubleCentralizer.coe_mul, DoubleCentralizer.coe_zero, hp_coe, hq_coe]
    calc
      (u * star (x : 𝓜(ℂ, A)) * u) * (v * star (y : 𝓜(ℂ, A)) * v)
        = (u * star (x : 𝓜(ℂ, A))) * (u * v) * (star (y : 𝓜(ℂ, A)) * v) := by
          simp only [mul_assoc]
      _ = 0 := by rw [huv, mul_zero, zero_mul]
  let U : envelopingVonNeumann A := envelopingMultiplierRep A u
  let V : envelopingVonNeumann A := envelopingMultiplierRep A v
  have hp_env (x : A) : toEnveloping A (p x) = U * star (toEnveloping A x) * U := by
    rw [← envelopingMultiplierRep_coe, hp_coe, map_mul, map_mul, map_star,
      envelopingMultiplierRep_coe]
  have hq_env (y : A) : toEnveloping A (q y) = V * star (toEnveloping A y) * V := by
    rw [← envelopingMultiplierRep_coe, hq_coe, map_mul, map_mul, map_star,
      envelopingMultiplierRep_coe]
  have hT_uw : VonNeumannAlgebra.IsUltraweakContinuous (envelopingBitranspose T) :=
    isUltraweakContinuous_envelopingBitranspose T
  have h0_uw : VonNeumannAlgebra.IsUltraweakContinuous
      (fun _ : envelopingVonNeumann A ↦ (0 : envelopingVonNeumann B)) :=
    (VonNeumannAlgebra.isUltraweakContinuous_iff _).mpr continuous_const
  have hstep1 (x : A) :
      envelopingBitranspose T (U * star (toEnveloping A x) * U) *
        Papers.arxiv_1312_6850.bidualMultiplierMap T n = 0 := by
    have hVn : V * star V * V = envelopingMultiplierRep A n := by
      rw [← hv_cube, map_mul, map_mul, map_star]
    rw [bidualMultiplierMap_apply, ← hVn]
    have h_all (z : envelopingVonNeumann A) :
        envelopingBitranspose T (U * star (toEnveloping A x) * U) *
          envelopingBitranspose T (V * star z * V) = 0 := by
      refine eq_of_isUltraweakContinuous_of_toEnveloping_eq
        ((hT_uw.comp
          (((VonNeumannAlgebra.isUltraweakContinuous_id _).star.const_mul V).mul_const V)).const_mul
          (envelopingBitranspose T (U * star (toEnveloping A x) * U)))
        h0_uw
        (fun y ↦ ?_) z
      dsimp only [Function.comp_def, id_eq]
      rw [← hp_env x, ← hq_env y, envelopingBitranspose_toEnveloping,
        envelopingBitranspose_toEnveloping, ← map_mul, hT (p x) (q y) (hpq_zero x y), map_zero]
    exact h_all V
  have hUm : U * star U * U = envelopingMultiplierRep A m := by
    rw [← hu_cube, map_mul, map_mul, map_star]
  rw [bidualMultiplierMap_apply T m, ← hUm]
  have h_all2 (w : envelopingVonNeumann A) :
      envelopingBitranspose T (U * star w * U) *
        Papers.arxiv_1312_6850.bidualMultiplierMap T n = 0 :=
    eq_of_isUltraweakContinuous_of_toEnveloping_eq
      ((hT_uw.comp
        (((VonNeumannAlgebra.isUltraweakContinuous_id _).star.const_mul U).mul_const U)).mul_const
        (Papers.arxiv_1312_6850.bidualMultiplierMap T n))
      h0_uw
      (fun x ↦ by simpa only [Function.comp_def, id_eq] using hstep1 x) w
  exact h_all2 U

/-- Equivalent formulation in the Banach bidual `StrongDual ℂ (StrongDual ℂ B)` equipped with the
Arens product `TauCeti.arensMul ℂ B`: if `T : A →L[ℂ] B` preserves zero products on `A`, then the
bidual images of orthogonal multipliers `m * n = 0` in `𝓜(ℂ, A)` have zero Arens product. -/
theorem PreservesZeroProducts.arensMul_bidualMultiplier {T : A →L[ℂ] B}
    (hT : PreservesZeroProducts T) {m n : 𝓜(ℂ, A)} (hmn : m * n = 0) :
    TauCeti.arensMul ℂ B
        (shermanTakedaEquiv B (Papers.arxiv_1312_6850.bidualMultiplierMap T m))
        (shermanTakedaEquiv B (Papers.arxiv_1312_6850.bidualMultiplierMap T n)) = 0 := by
  have hzero := (preservesZeroProducts_iff _).mp hT.bidualMultiplierMap m n hmn
  rw [← shermanTakedaEquiv_mul, hzero, map_zero]

end MultiplierBitranspose

/-! ### 5. Compact-`G_δ` projections, range projections, and Jordan zero-product preservers -/

section ProjectionsAndUnitalJordan

/-- A projection `p` in `envelopingVonNeumann A` is *compact-`G_δ`* (relative to `A`) if `p` is a
star projection and there exists a positive norm-one element `a : A` whose positive integer powers
`a ^ (n + 1)` converge ultraweakly in `envelopingVonNeumann A` to `p`. -/
def IsCompactGDeltaProj {A : Type*} [NonUnitalCStarAlgebra A] (p : envelopingVonNeumann A) :
    Prop :=
  let _ := CStarAlgebra.spectralOrder A
  IsStarProjection p ∧ ∃ a : A, 0 ≤ a ∧ ‖a‖ = 1 ∧
    Tendsto (fun n : ℕ ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (((toEnveloping A a ^ (n + 1) : envelopingVonNeumann A) :
          EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)))
      atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (p : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)))

/-- Definitional unfolding of `IsCompactGDeltaProj`. -/
theorem isCompactGDeltaProj_def {A : Type*} [NonUnitalCStarAlgebra A]
    (p : envelopingVonNeumann A) :
    IsCompactGDeltaProj p =
      (let _ := CStarAlgebra.spectralOrder A
       IsStarProjection p ∧ ∃ a : A, 0 ≤ a ∧ ‖a‖ = 1 ∧
        Tendsto (fun n : ℕ ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
            (((toEnveloping A a ^ (n + 1) : envelopingVonNeumann A) :
              EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)))
          atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
            (p : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)))) := by rfl

@[simp, grind =]
theorem isCompactGDeltaProj_iff {A : Type*} [NonUnitalCStarAlgebra A]
    (p : envelopingVonNeumann A) :
    IsCompactGDeltaProj p ↔
      (let _ := CStarAlgebra.spectralOrder A
       IsStarProjection p ∧ ∃ a : A, 0 ≤ a ∧ ‖a‖ = 1 ∧
        Tendsto (fun n : ℕ ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
            (((toEnveloping A a ^ (n + 1) : envelopingVonNeumann A) :
              EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)))
          atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
            (p : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)))) := Iff.rfl

/-- A projection `p` in `envelopingVonNeumann A` is a *range projection* (relative to `A`) if `p`
is a star projection and there exists a positive norm-one element `a : A` whose roots
`a ^ ((n + 1)⁻¹)` converge ultraweakly in `envelopingVonNeumann A` to `p`. -/
def IsRangeProj {A : Type*} [NonUnitalCStarAlgebra A] (p : envelopingVonNeumann A) : Prop :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  IsStarProjection p ∧ ∃ a : A, 0 ≤ a ∧ ‖a‖ = 1 ∧
    Tendsto (fun n : ℕ ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
        ((toEnveloping A (cfcₙ (fun t : ℝ≥0 ↦ t ^ (((n : ℝ) + 1)⁻¹)) a) : envelopingVonNeumann A) :
          EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A))
      atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
        (p : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)))

/-- Definitional unfolding of `IsRangeProj`. -/
theorem isRangeProj_def {A : Type*} [NonUnitalCStarAlgebra A] (p : envelopingVonNeumann A) :
    IsRangeProj p =
      (let _ := CStarAlgebra.spectralOrder A
       have _ := CStarAlgebra.spectralOrderedRing A
       IsStarProjection p ∧ ∃ a : A, 0 ≤ a ∧ ‖a‖ = 1 ∧
        Tendsto (fun n : ℕ ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
            ((toEnveloping A (cfcₙ (fun t : ℝ≥0 ↦ t ^ (((n : ℝ) + 1)⁻¹)) a) :
              envelopingVonNeumann A) : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A))
          atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
            (p : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)))) := by rfl

@[simp, grind =]
theorem isRangeProj_iff {A : Type*} [NonUnitalCStarAlgebra A] (p : envelopingVonNeumann A) :
    IsRangeProj p ↔
      (let _ := CStarAlgebra.spectralOrder A
       have _ := CStarAlgebra.spectralOrderedRing A
       IsStarProjection p ∧ ∃ a : A, 0 ≤ a ∧ ‖a‖ = 1 ∧
        Tendsto (fun n : ℕ ↦ TauCeti.ContinuousLinearMapUltraweak.ofCLM
            ((toEnveloping A (cfcₙ (fun t : ℝ≥0 ↦ t ^ (((n : ℝ) + 1)⁻¹)) a) :
              envelopingVonNeumann A) : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A))
          atTop (𝓝 (TauCeti.ContinuousLinearMapUltraweak.ofCLM
            (p : EnvelopingHilbert A →L[ℂ] EnvelopingHilbert A)))) := Iff.rfl

/-- Non-vacuity of `IsCompactGDeltaProj`: in any nontrivial unital `C*`-algebra `A`, the identity
projection `1 : envelopingVonNeumann A` is a compact-`G_δ` projection. -/
theorem isCompactGDeltaProj_one (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    IsCompactGDeltaProj (1 : envelopingVonNeumann A) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  refine ⟨IsStarProjection.one (envelopingVonNeumann A), 1, zero_le_one, norm_one, ?_⟩
  simp only [toEnveloping_one, one_pow]
  exact tendsto_const_nhds

/-- Non-vacuity of `IsRangeProj`: in any nontrivial unital `C*`-algebra `A`, the identity
projection `1 : envelopingVonNeumann A` is a range projection. -/
theorem isRangeProj_one (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    IsRangeProj (1 : envelopingVonNeumann A) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  refine ⟨IsStarProjection.one (envelopingVonNeumann A), 1, zero_le_one, norm_one, ?_⟩
  have hcfc (n : ℕ) : cfcₙ (fun t : ℝ≥0 ↦ t ^ (((n : ℝ) + 1)⁻¹)) (1 : A) = 1 := by
    refine (cfcₙ_congr (g := id) fun t ht ↦ ?_).trans (cfcₙ_id ℝ≥0 (1 : A))
    rw [quasispectrum_eq_spectrum_union_zero ℝ≥0 (1 : A)] at ht
    rcases ht with ht1 | ht0
    · have ht_real : (t : ℝ) ∈ spectrum ℝ (1 : A) := spectrum.algebraMap_mem ℝ ht1
      have ht_eq : (t : ℝ) = 1 := by
        by_contra hne
        have hu : IsUnit (algebraMap ℝ A (t : ℝ) - 1) := by
          rw [← map_one (algebraMap ℝ A), ← map_sub]
          exact (IsUnit.mk0 ((t : ℝ) - 1) (sub_ne_zero.mpr hne)).map (algebraMap ℝ A)
        exact spectrum.mem_iff.mp ht_real hu
      have ht1' : t = 1 := NNReal.eq ht_eq
      simp [ht1']
    · rw [Set.mem_singleton_iff.mp ht0]
      exact NNReal.zero_rpow (by positivity)
  simp only [hcfc, toEnveloping_one]
  exact tendsto_const_nhds

section UnitalJordanZeroProd

variable {A B : Type*} [CStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Every bounded Jordan homomorphism `J : A →L[ℂ] B` from a unital `C*`-algebra `A` into a
`C*`-algebra `B` that preserves zero products is multiplicative. -/
theorem IsJordanHom.map_mul_of_preservesZeroProducts {J : A →L[ℂ] B}
    (hJ : IsJordanHom J.toLinearMap) (hz : PreservesZeroProducts J) (x y : A) :
    J (x * y) = J x * J y :=
  CStarAlgebra.map_mul_of_jordan_of_mul_eq_zero J ((isJordanHom_iff _).mp hJ)
    ((preservesZeroProducts_iff _).mp hz) x y

/-- Bundled non-unital `ℂ`-algebra homomorphism `A →ₙₐ[ℂ] B` associated to a bounded Jordan
homomorphism `J : A →L[ℂ] B` preserving zero products on a unital `C*`-algebra `A`. -/
def IsJordanHom.toNonUnitalAlgHomOfPreservesZeroProducts {J : A →L[ℂ] B}
    (hJ : IsJordanHom J.toLinearMap) (hz : PreservesZeroProducts J) : A →ₙₐ[ℂ] B :=
  CStarAlgebra.toNonUnitalAlgHomOfJordanZeroProd J ((isJordanHom_iff _).mp hJ)
    ((preservesZeroProducts_iff _).mp hz)

/-- Definitional unfolding of `IsJordanHom.toNonUnitalAlgHomOfPreservesZeroProducts`. -/
theorem IsJordanHom.toNonUnitalAlgHomOfPreservesZeroProducts_def {J : A →L[ℂ] B}
    (hJ : IsJordanHom J.toLinearMap) (hz : PreservesZeroProducts J) (x : A) :
    hJ.toNonUnitalAlgHomOfPreservesZeroProducts hz x = J x := by rfl

@[simp, grind =]
theorem IsJordanHom.toNonUnitalAlgHomOfPreservesZeroProducts_apply {J : A →L[ℂ] B}
    (hJ : IsJordanHom J.toLinearMap) (hz : PreservesZeroProducts J) (x : A) :
    hJ.toNonUnitalAlgHomOfPreservesZeroProducts hz x = J x := by rfl

/-- For any bounded Jordan homomorphism `J : A →L[ℂ] B` on a unital `C*`-algebra `A`, `e = J 1`
is an idempotent whose image in `envelopingVonNeumann B` acts as a two-sided identity on the range
of `envelopingBitranspose J`. -/
theorem IsJordanHom.envelopingBitranspose_idempotent_identities {J : A →L[ℂ] B}
    (hJ : IsJordanHom J.toLinearMap) (x : envelopingVonNeumann A) :
    let e : envelopingVonNeumann B := toEnveloping B (J 1)
    e * e = e ∧
      CStarAlgebra.envelopingBitranspose J x = e * CStarAlgebra.envelopingBitranspose J x * e ∧
      CStarAlgebra.envelopingBitranspose J x = e * CStarAlgebra.envelopingBitranspose J x ∧
      CStarAlgebra.envelopingBitranspose J x = CStarAlgebra.envelopingBitranspose J x * e := by
  dsimp only
  have he_eq : toEnveloping B (J 1) = CStarAlgebra.envelopingBitranspose J 1 := by
    rw [← toEnveloping_one (B := A), envelopingBitranspose_toEnveloping]
  have hJ_env : IsJordanHom (CStarAlgebra.envelopingBitranspose J).toLinearMap :=
    hJ.envelopingBitranspose
  have he_idem : toEnveloping B (J 1) * toEnveloping B (J 1) = toEnveloping B (J 1) := by
    have h1 : J (1 * 1) = J 1 * J 1 := (isJordanHom_iff _).mp hJ 1
    rw [← map_mul, ← h1, one_mul]
  have hquad : CStarAlgebra.envelopingBitranspose J x =
      toEnveloping B (J 1) * CStarAlgebra.envelopingBitranspose J x * toEnveloping B (J 1) := by
    rw [he_eq]
    simpa [one_mul, mul_one] using hJ_env.map_quadraticOp 1 x
  have hsum : (2 : ℂ) • CStarAlgebra.envelopingBitranspose J x =
      toEnveloping B (J 1) * CStarAlgebra.envelopingBitranspose J x +
        CStarAlgebra.envelopingBitranspose J x * toEnveloping B (J 1) := by
    rw [he_eq]
    have h1 := (isJordanHom_iff_map_mul_add_mul _).mp hJ_env 1 x
    simpa [one_mul, mul_one, two_smul] using h1
  have hleft : toEnveloping B (J 1) * CStarAlgebra.envelopingBitranspose J x =
      toEnveloping B (J 1) * CStarAlgebra.envelopingBitranspose J x * toEnveloping B (J 1) := by
    have hmul_l := congrArg (toEnveloping B (J 1) * ·) hsum
    rw [mul_smul_comm, two_smul, mul_add, ← mul_assoc, he_idem, ← mul_assoc] at hmul_l
    exact add_left_cancel hmul_l
  have hright : CStarAlgebra.envelopingBitranspose J x * toEnveloping B (J 1) =
      toEnveloping B (J 1) * CStarAlgebra.envelopingBitranspose J x * toEnveloping B (J 1) := by
    have hmul_r := congrArg (· * toEnveloping B (J 1)) hsum
    rw [smul_mul_assoc, two_smul, add_mul,
      mul_assoc (CStarAlgebra.envelopingBitranspose J x) (toEnveloping B (J 1))
        (toEnveloping B (J 1)),
      he_idem] at hmul_r
    exact add_right_cancel hmul_r
  exact ⟨he_idem, hquad, hquad.trans hleft.symm, hquad.trans hright.symm⟩

/-- Elementary algebraic zero-product Jordan identity: for any Jordan homomorphism `J : C →ₗ[ℂ] D`
preserving zero products between (possibly non-unital) `C*`-algebras and `a, b, z : C` with
`a * b = 0`, one has `J (b * z * a) = J (b * z) * J a` and `J (b * z * a) = J b * J (z * a)`. -/
theorem IsJordanHom.map_mul_mid_of_mul_eq_zero {C D : Type*} [NonUnitalCStarAlgebra C]
    [NonUnitalCStarAlgebra D] {J : C →ₗ[ℂ] D} (hJ : IsJordanHom J)
    (hz : PreservesZeroProducts J) {a b : C} (hab : a * b = 0) (z : C) :
    J (b * z * a) = J (b * z) * J a ∧ J (b * z * a) = J b * J (z * a) := by
  have hz' := (preservesZeroProducts_iff _).mp hz
  have hswap {u v : C} (huv : u * v = 0) : J (v * u) = J v * J u := by
    have h1 := (isJordanHom_iff_map_mul_add_mul J).mp hJ u v
    rw [huv, zero_add, hz' u v huv, zero_add] at h1
    exact h1
  have habz : a * (b * z) = 0 := by rw [← mul_assoc, hab, zero_mul]
  have hzab : (z * a) * b = 0 := by rw [mul_assoc, hab, mul_zero]
  refine ⟨hswap habz, ?_⟩
  simpa only [mul_assoc] using hswap hzab

/-- Bidual multiplicativity for bounded Jordan zero-product preservers on a unital `C*`-algebra:
`envelopingBitranspose J (p * z) = envelopingBitranspose J p * envelopingBitranspose J z` for all
`p, z : envelopingVonNeumann A` (in particular whenever `IsCompactGDeltaProj p`). -/
theorem IsJordanHom.envelopingBitranspose_map_mul {J : A →L[ℂ] B}
    (hJ : IsJordanHom J.toLinearMap) (hz : PreservesZeroProducts J)
    (p z : envelopingVonNeumann A) :
    CStarAlgebra.envelopingBitranspose J (p * z) =
      CStarAlgebra.envelopingBitranspose J p * CStarAlgebra.envelopingBitranspose J z :=
  envelopingBitranspose_mul_of_map_mul J (hJ.map_mul_of_preservesZeroProducts hz) p z

end UnitalJordanZeroProd

end ProjectionsAndUnitalJordan

/-! ### 6. Main theorems on 2-local homomorphisms, representations, and linearity -/

section TwoLocalMain

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- Every bounded linear 2-local homomorphism between (possibly non-unital) `C*`-algebras is
multiplicative. -/
theorem IsTwoLocalHom.map_mul {T : A →L[ℂ] B} (hT : IsTwoLocalHom T) (x y : A) :
    T (x * y) = T x * T y := by
  have hT_lin : IsTwoLocalHom T.toLinearMap := hT
  have hJ_T : IsJordanHom T.toLinearMap := hT_lin.isJordanHom
  have hJ_env := (isJordanHom_iff _).mp hJ_T.envelopingBitranspose
  have hJ_mult : IsJordanHom (bidualMultiplierMap T).toLinearMap :=
    (isJordanHom_iff _).mpr fun m ↦ by
      simp only [ContinuousLinearMap.coe_coe, bidualMultiplierMap_apply, _root_.map_mul]
      exact hJ_env (envelopingMultiplierRep A m)
  have hz_mult : PreservesZeroProducts (bidualMultiplierMap T) :=
    hT.preservesZeroProducts.bidualMultiplierMap
  have hmul := hJ_mult.map_mul_of_preservesZeroProducts hz_mult (x : 𝓜(ℂ, A)) (y : 𝓜(ℂ, A))
  rw [← DoubleCentralizer.coe_mul, bidualMultiplierMap_coe, bidualMultiplierMap_coe,
    bidualMultiplierMap_coe, ← _root_.map_mul] at hmul
  exact injective_toEnveloping B hmul

/-- Every bounded linear 2-local homomorphism `T : A →L[ℂ] B` between `C*`-algebras bundled as a
non-unital `ℂ`-algebra homomorphism `A →ₙₐ[ℂ] B`. -/
def IsTwoLocalHom.toNonUnitalAlgHom {T : A →L[ℂ] B} (hT : IsTwoLocalHom T) : A →ₙₐ[ℂ] B where
  toFun := T
  map_zero' := map_zero T
  map_add' := map_add T
  map_smul' := map_smul T
  map_mul' := hT.map_mul

/-- Definitional unfolding of `IsTwoLocalHom.toNonUnitalAlgHom`. -/
theorem IsTwoLocalHom.toNonUnitalAlgHom_def {T : A →L[ℂ] B} (hT : IsTwoLocalHom T) (x : A) :
    hT.toNonUnitalAlgHom x = T x := by rfl

@[simp, grind =]
theorem IsTwoLocalHom.toNonUnitalAlgHom_apply {T : A →L[ℂ] B} (hT : IsTwoLocalHom T) (x : A) :
    hT.toNonUnitalAlgHom x = T x := by rfl

/-- Every `ℂ`-linear 2-local `⋆`-homomorphism `T : A →ₗ[ℂ] B` between `C*`-algebras (without
assuming continuity) is multiplicative. -/
theorem IsTwoLocalStarHom.map_mul {T : A →ₗ[ℂ] B} (hT : IsTwoLocalStarHom T) (x y : A) :
    T (x * y) = T x * T y := by
  let Tc : A →L[ℂ] B := hT.isLocalStarHom.toContinuousLinearMap
  have hTc : IsTwoLocalHom Tc := by
    rw [isTwoLocalHom_iff]
    intro a b
    obtain ⟨Φ, ha, hb⟩ := (isTwoLocalHom_iff T).mp hT.isTwoLocalHom a b
    exact ⟨Φ, by simpa [Tc] using ha, by simpa [Tc] using hb⟩
  simpa [Tc] using hTc.map_mul x y

/-- Every `ℂ`-linear 2-local `⋆`-homomorphism `T : A →ₗ[ℂ] B` between `C*`-algebras preserves
`star`. -/
theorem IsTwoLocalStarHom.map_star {T : A →ₗ[ℂ] B} (hT : IsTwoLocalStarHom T) (x : A) :
    T (star x) = star (T x) :=
  ((isJordanStarHom_iff_map_star T).mp hT.isJordanStarHom).2 x

/-- Every `ℂ`-linear 2-local `⋆`-homomorphism `T : A →ₗ[ℂ] B` between `C*`-algebras bundled as a
non-unital `⋆`-algebra homomorphism `A →⋆ₙₐ[ℂ] B`. -/
def IsTwoLocalStarHom.toNonUnitalStarAlgHom {T : A →ₗ[ℂ] B} (hT : IsTwoLocalStarHom T) :
    A →⋆ₙₐ[ℂ] B where
  toFun := T
  map_zero' := map_zero T
  map_add' := map_add T
  map_smul' := map_smul T
  map_mul' := hT.map_mul
  map_star' := hT.map_star

/-- Definitional unfolding of `IsTwoLocalStarHom.toNonUnitalStarAlgHom`. -/
theorem IsTwoLocalStarHom.toNonUnitalStarAlgHom_def {T : A →ₗ[ℂ] B} (hT : IsTwoLocalStarHom T)
    (x : A) : hT.toNonUnitalStarAlgHom x = T x := by rfl

@[simp, grind =]
theorem IsTwoLocalStarHom.toNonUnitalStarAlgHom_apply {T : A →ₗ[ℂ] B} (hT : IsTwoLocalStarHom T)
    (x : A) : hT.toNonUnitalStarAlgHom x = T x := by rfl

section Representations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every 2-local representation `T : A →L[ℂ] (H →L[ℂ] H)` of a `C*`-algebra `A` on a complex
Hilbert space `H` is multiplicative. -/
theorem IsTwoLocalRep.map_mul {T : A →L[ℂ] (H →L[ℂ] H)} (hT : IsTwoLocalRep T) (x y : A) :
    T (x * y) = T x * T y :=
  IsTwoLocalHom.map_mul ((isTwoLocalRep_iff T).mp hT) x y

/-- Every 2-local representation `T : A →L[ℂ] (H →L[ℂ] H)` bundled as a representation
`A →ₙₐ[ℂ] (H →L[ℂ] H)`. -/
noncomputable def IsTwoLocalRep.toNonUnitalAlgHom {T : A →L[ℂ] (H →L[ℂ] H)}
    (hT : IsTwoLocalRep T) : A →ₙₐ[ℂ] (H →L[ℂ] H) :=
  IsTwoLocalHom.toNonUnitalAlgHom ((isTwoLocalRep_iff T).mp hT)

/-- Definitional unfolding of `IsTwoLocalRep.toNonUnitalAlgHom`. -/
theorem IsTwoLocalRep.toNonUnitalAlgHom_def {T : A →L[ℂ] (H →L[ℂ] H)} (hT : IsTwoLocalRep T)
    (x : A) : hT.toNonUnitalAlgHom x = T x := by rfl

@[simp, grind =]
theorem IsTwoLocalRep.toNonUnitalAlgHom_apply {T : A →L[ℂ] (H →L[ℂ] H)} (hT : IsTwoLocalRep T)
    (x : A) : hT.toNonUnitalAlgHom x = T x := by rfl

/-- Every 2-local `⋆`-representation `T : A →L[ℂ] (H →L[ℂ] H)` is multiplicative. -/
theorem IsTwoLocalStarRep.map_mul {T : A →L[ℂ] (H →L[ℂ] H)} (hT : IsTwoLocalStarRep T) (x y : A) :
    T (x * y) = T x * T y :=
  IsTwoLocalStarHom.map_mul (T := T.toLinearMap) ((isTwoLocalStarRep_iff T).mp hT) x y

/-- Every 2-local `⋆`-representation `T : A →L[ℂ] (H →L[ℂ] H)` preserves `star`. -/
theorem IsTwoLocalStarRep.map_star {T : A →L[ℂ] (H →L[ℂ] H)} (hT : IsTwoLocalStarRep T) (x : A) :
    T (star x) = star (T x) :=
  IsTwoLocalStarHom.map_star (T := T.toLinearMap) ((isTwoLocalStarRep_iff T).mp hT) x

/-- Every 2-local `⋆`-representation `T : A →L[ℂ] (H →L[ℂ] H)` bundled as a `⋆`-representation
`A →⋆ₙₐ[ℂ] (H →L[ℂ] H)`. -/
noncomputable def IsTwoLocalStarRep.toNonUnitalStarAlgHom {T : A →L[ℂ] (H →L[ℂ] H)}
    (hT : IsTwoLocalStarRep T) : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  IsTwoLocalStarHom.toNonUnitalStarAlgHom (T := T.toLinearMap) ((isTwoLocalStarRep_iff T).mp hT)

/-- Definitional unfolding of `IsTwoLocalStarRep.toNonUnitalStarAlgHom`. -/
theorem IsTwoLocalStarRep.toNonUnitalStarAlgHom_def {T : A →L[ℂ] (H →L[ℂ] H)}
    (hT : IsTwoLocalStarRep T) (x : A) : hT.toNonUnitalStarAlgHom x = T x := by rfl

@[simp, grind =]
theorem IsTwoLocalStarRep.toNonUnitalStarAlgHom_apply {T : A →L[ℂ] (H →L[ℂ] H)}
    (hT : IsTwoLocalStarRep T) (x : A) : hT.toNonUnitalStarAlgHom x = T x := by rfl

end Representations

section LinearityEquivalence

/-- Equivalence for the linearity problem on 2-local `⋆`-homomorphisms: a (not a priori linear)
2-local `⋆`-homomorphism `T : A → B` between `C*`-algebras is a `⋆`-homomorphism if and only if
`T` is `ℂ`-linear. -/
theorem IsTwoLocalStarHom.exists_nonUnitalStarAlgHom_iff_isLinearMap {T : A → B}
    (hT : IsTwoLocalStarHom T) :
    (∃ Φ : A →⋆ₙₐ[ℂ] B, ∀ x : A, T x = Φ x) ↔ IsLinearMap ℂ T := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ ?_, fun hlin ↦ ?_⟩
  · have hEq : T = Φ := funext hΦ
    rw [hEq]
    exact ⟨map_add Φ, map_smul Φ⟩
  · let L : A →ₗ[ℂ] B := hlin.mk' T
    have hL : IsTwoLocalStarHom L := hT
    exact ⟨hL.toNonUnitalStarAlgHom, fun _ ↦ rfl⟩

/-- Equivalence for the linearity problem on continuous 2-local homomorphisms: a continuous
2-local homomorphism `T : A → B` between `C*`-algebras is a continuous algebra homomorphism if and
only if `T` is `ℂ`-linear. -/
theorem IsTwoLocalHom.exists_continuous_nonUnitalAlgHom_iff_isLinearMap {T : A → B}
    (hT : IsTwoLocalHom T) (hcont : Continuous T) :
    (∃ Φ : A →ₙₐ[ℂ] B, Continuous Φ ∧ ∀ x : A, T x = Φ x) ↔ IsLinearMap ℂ T := by
  refine ⟨fun ⟨Φ, _, hΦ⟩ ↦ ?_, fun hlin ↦ ?_⟩
  · have hEq : T = Φ := funext hΦ
    rw [hEq]
    exact ⟨map_add Φ, map_smul Φ⟩
  · let L : A →L[ℂ] B := ⟨hlin.mk' T, hcont⟩
    have hL : IsTwoLocalHom L := hT
    exact ⟨hL.toNonUnitalAlgHom, hcont, fun _ ↦ rfl⟩

end LinearityEquivalence

end TwoLocalMain

/-! ### 7. Connections to concrete matrix and `C₀(ℝ, ℂ)` benchmark objects -/

section ConcreteBenchmarks

open scoped Matrix.Norms.L2Operator

/-- The transpose endomorphism `matrixTwoTransposeMap` on `M₂(ℂ)` satisfies `IsLocalStarHom`. -/
theorem matrixTwoTransposeMap_isLocalStarHom_pred : IsLocalStarHom matrixTwoTransposeMap :=
  (isLocalStarHom_iff _).mpr matrixTwoTransposeMap_isLocalStarHom

/-- The transpose endomorphism `matrixTwoTransposeMap` on `M₂(ℂ)` satisfies `IsJordanStarHom`. -/
theorem matrixTwoTransposeMap_isJordanStarHom : IsJordanStarHom matrixTwoTransposeMap := by
  rw [isJordanStarHom_iff_map_star, isJordanHom_iff]
  exact ⟨fun A ↦ matrixTwoTransposeMap_isStarAntiHom.2 A A, matrixTwoTransposeMap_isStarAntiHom.1⟩

/-- The transpose endomorphism `matrixTwoTransposeMap` on `M₂(ℂ)` fails `PreservesZeroProducts`. -/
theorem matrixTwoTransposeMap_not_preservesZeroProducts :
    ¬ PreservesZeroProducts matrixTwoTransposeMap := by
  intro hz
  exact not_mul_eq_zero_matrixTransposeCLM_fin2 fun X Y hXY ↦ by
    simpa only [matrixTransposeCLM_apply, ← matrixTwoTransposeMap_apply] using
      (preservesZeroProducts_iff _).mp hz X Y hXY

/-- The transpose endomorphism `matrixTwoTransposeMap` on `M₂(ℂ)` is not a 2-local homomorphism. -/
theorem matrixTwoTransposeMap_not_isTwoLocalHom : ¬ IsTwoLocalHom matrixTwoTransposeMap :=
  fun h2 ↦ matrixTwoTransposeMap_not_preservesZeroProducts h2.preservesZeroProducts

/-- The transpose endomorphism `matrixTwoTransposeMap` on `M₂(ℂ)` is not a 2-local
`⋆`-homomorphism. -/
theorem matrixTwoTransposeMap_not_isTwoLocalStarHom : ¬ IsTwoLocalStarHom matrixTwoTransposeMap :=
  fun h2 ↦ matrixTwoTransposeMap_not_isTwoLocalHom h2.isTwoLocalHom

/-- Pop's map `popMap : M₂(ℂ) →ₗ[ℂ] M₄(ℂ)` satisfies `IsJordanStarHom`. -/
theorem popMap_isJordanStarHom : IsJordanStarHom popMap := by
  rw [isJordanStarHom_iff_map_star, isJordanHom_iff]
  exact ⟨popMap_sq, popMap_star⟩

/-- Pop's map `popMap : M₂(ℂ) →ₗ[ℂ] M₄(ℂ)` satisfies `IsLocalStarHom` (refuting the claim in the
source example that `popMap` fails to be a local `⋆`-homomorphism). -/
theorem popMap_isLocalStarHom_pred : IsLocalStarHom popMap := by
  rw [isLocalStarHom_iff]
  intro X
  obtain ⟨Φ, hΦ⟩ := popMap_isLocalStarHom X
  exact ⟨Φ.toNonUnitalStarAlgHom, hΦ⟩

/-- Pop's map `popMap : M₂(ℂ) →ₗ[ℂ] M₄(ℂ)` fails `PreservesZeroProducts`. -/
theorem popMap_not_preservesZeroProducts_pred : ¬ PreservesZeroProducts popMap := by
  intro hz
  have h := popMap_not_preservesZeroProducts
  dsimp only at h
  exact h.2 ((preservesZeroProducts_iff _).mp hz _ _ h.1)

/-- Pop's map `popMap : M₂(ℂ) →ₗ[ℂ] M₄(ℂ)` is not a 2-local homomorphism. -/
theorem popMap_not_isTwoLocalHom : ¬ IsTwoLocalHom popMap :=
  fun h2 ↦ popMap_not_preservesZeroProducts_pred h2.preservesZeroProducts

/-- Pop's map `popMap : M₂(ℂ) →ₗ[ℂ] M₄(ℂ)` is not a 2-local `⋆`-homomorphism. -/
theorem popMap_not_isTwoLocalStarHom : ¬ IsTwoLocalStarHom popMap :=
  fun h2 ↦ popMap_not_isTwoLocalHom h2.isTwoLocalHom

/-- Unit translation `f ↦ (x ↦ f (x + 1))` as a non-degenerate non-unital `⋆`-endomorphism on the
infinite-dimensional non-unital `C*`-algebra `C₀(ℝ, ℂ)`. -/
noncomputable def realShiftStarAlgHom : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(ℝ, ℂ) where
  toFun f :=
    ⟨⟨fun x ↦ f (x + 1), f.continuous.comp (continuous_id.add continuous_const)⟩, by
      have hf : Tendsto f (cocompact ℝ) (𝓝 0) := f.zero_at_infty'
      rw [cocompact_eq_atBot_atTop, tendsto_sup] at hf ⊢
      exact ⟨hf.1.comp (tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id),
        hf.2.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)⟩⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

/-- Definitional unfolding of `realShiftStarAlgHom`. -/
theorem realShiftStarAlgHom_def (f : C₀(ℝ, ℂ)) (x : ℝ) :
    realShiftStarAlgHom f x = f (x + 1) := by rfl

@[simp, grind =]
theorem realShiftStarAlgHom_apply (f : C₀(ℝ, ℂ)) (x : ℝ) :
    realShiftStarAlgHom f x = f (x + 1) := by rfl

/-- `realShiftStarAlgHom` satisfies `IsTwoLocalStarHom` on the infinite-dimensional non-unital
algebra `C₀(ℝ, ℂ)`. -/
theorem realShiftStarAlgHom_isTwoLocalStarHom : IsTwoLocalStarHom realShiftStarAlgHom :=
  (isTwoLocalStarHom_iff _).mpr fun _ _ ↦ ⟨realShiftStarAlgHom, rfl, rfl⟩

/-- Non-degeneracy of `realShiftStarAlgHom`: it is neither zero nor the identity map on
`C₀(ℝ, ℂ)`. -/
theorem realShiftStarAlgHom_ne_zero_and_ne_id :
    (realShiftStarAlgHom : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(ℝ, ℂ)) ≠ 0 ∧
      (realShiftStarAlgHom : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(ℝ, ℂ)) ≠ NonUnitalStarAlgHom.id ℂ C₀(ℝ, ℂ) := by
  let g : C(ℝ, ℂ) :=
    ⟨fun x : ℝ ↦ ((max 0 (1 - |x|) : ℝ) : ℂ), by fun_prop⟩
  have hg_zero : Tendsto g (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
      have h1 : 1 ≤ |x| := by rw [abs_of_nonpos (by linarith)]; linarith
      simp [g, max_eq_left (by linarith : 1 - |x| ≤ 0)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have h1 : 1 ≤ |x| := by rw [abs_of_nonneg (by linarith)]; linarith
      simp [g, max_eq_left (by linarith : 1 - |x| ≤ 0)]
  let f : C₀(ℝ, ℂ) := ⟨g, hg_zero⟩
  constructor
  · intro h0
    have hval := congrArg (fun φ : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(ℝ, ℂ) ↦ φ f (-1)) h0
    simp [f, g] at hval
  · intro hid
    have hval := congrArg (fun φ : C₀(ℝ, ℂ) →⋆ₙₐ[ℂ] C₀(ℝ, ℂ) ↦ φ f 0) hid
    simp [f, g] at hval

end ConcreteBenchmarks

end Papers.arxiv_1312_6850
