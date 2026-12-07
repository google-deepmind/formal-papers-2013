module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v4,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1301_6349.DimFourOrbits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of 4-Dimensional Nilpotent Jordan Algebras Over `ℝ`

Formalizes the classification of 4-dimensional nilpotent commutative Jordan algebras over `ℝ` and
identifies the associative subclass (`main.tex`, `arXiv:1301.6349v4`,
Section 7.4).

## Source notation correspondence

In Section 7.4, the intermediate orbit tables label `J_{4,8}(ℝ)` once and shift the subsequent
indices (`J_{4,9}(ℝ)`..`J_{4,15}(ℝ)`), whereas the final real classification theorems re-index
them with `α = ±1`. The correspondence with `ModelsDimFour`'s models is:

- `J_{4,1}..J_{4,4}`: `J41 ℝ, J42 ℝ, J43 ℝ 1, J43 ℝ (-1), J44 ℝ`
- `J_{4,5}..J_{4,7}`: `J45 ℝ 1, J45 ℝ (-1), J46 ℝ, J47 ℝ`
- `J_{4,8}(ℝ)` (Orbit 3) / `J_{4,8}^{α=1}` (final theorem): `J48 ℝ 1`
- `J_{4,9}(ℝ)` (Orbit 3) / `J_{4,8}^{α=-1}` (final theorem): `J48 ℝ (-1)`
- `J_{4,10}(ℝ)` (Orbit 3) / `J_{4,9}` (final theorem): `J49 ℝ`
- `J_{4,11}(ℝ)` (Orbit 3) / `J_{4,10}` (final theorem): `J410 ℝ`
- `J_{4,12}(ℝ)` (Orbit 4) / `J_{4,11}` (final theorem): `J411 ℝ`
- `J_{4,13}(ℝ)` (Orbit 5) / `J_{4,12}` (final theorem): `J412 ℝ`
- `J_{4,14}(ℝ)` (Orbit 5) / `J_{4,13}^{α=1}` (final theorem): `J413 ℝ 1`
- `J_{4,15}(ℝ)` (Orbit 5) / `J_{4,13}^{α=-1}` (final theorem): `J413 ℝ (-1)`

## Main declarations

- `realDimFourRep`, `realDimFourRep_models`: the 17 representative 4-dimensional nilpotent
  commutative Jordan `ℝ`-algebras.
- Separation theorems (`not_equiv_J43_real_one_neg_one`, `not_equiv_J45_real_one_neg_one`,
  `not_equiv_J412_J413_real`, `not_equiv_J413_real_one_neg_one`,
  `not_equiv_J48_real_one_neg_one`, `not_equiv_J48_neg_one_J49`, `not_equiv_J48_neg_one_J410`,
  `not_equiv_J49_J410`) and `pairwise_non_equiv_dim_four_real`.
- `nonempty_equiv_split_dim_four_real_of_hasCentralComponent`, `classification_dim_four_real`,
  `quotientFiniteNilpotentJordanFourEquivReal`, `card_quotient_finiteNilpotentJordan_four_real`.
- `isAssociative_dim_four_real_iff`, `classification_dim_four_assoc_real`,
  `quotientFiniteNilpotentAssocFourEquivReal`, `card_quotient_finiteNilpotentAssoc_four_real`.

## Source correspondence

- `main.tex` (`arXiv:1301.6349v4`, Section 7.4, real dimension-4
  classification theorems).

## Formalization Notes

None (see `DimFourOrbitsPart1.lean` for the Orbit 4 table-header typo).
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg)
open NonAssocAlgebra (annihilator squareSubmodule)

universe v

section Helpers

private theorem bilinAlg_ext_fin4 {K : Type*} [CommRing K]
    {μ : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)} {x y : BilinAlg μ}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) (h2 : x.val 2 = y.val 2)
    (h3 : x.val 3 = y.val 3) : x = y :=
  BilinAlg.ext (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2; exact h3])

private def prodAlgCongr {R L₁ L₂ M₁ M₂ : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing L₁] [Module R L₁] [NonUnitalNonAssocCommRing L₂] [Module R L₂]
    [NonUnitalNonAssocCommRing M₁] [Module R M₁] [NonUnitalNonAssocCommRing M₂] [Module R M₂]
    (eL : L₁ ≃ₙₐ[R] L₂) (eM : M₁ ≃ₙₐ[R] M₂) : ProdAlg L₁ M₁ ≃ₙₐ[R] ProdAlg L₂ M₂ where
  toFun p := ⟨eL p.fst, eM p.snd⟩
  invFun p := ⟨eL.symm p.fst, eM.symm p.snd⟩
  left_inv p := ProdAlg.ext (eL.symm_apply_apply p.fst) (eM.symm_apply_apply p.snd)
  right_inv p := ProdAlg.ext (eL.apply_symm_apply p.fst) (eM.apply_symm_apply p.snd)
  map_mul' p q := ProdAlg.ext (map_mul eL p.fst q.fst) (map_mul eM p.snd q.snd)
  map_add' p q := ProdAlg.ext (map_add eL p.fst q.fst) (map_add eM p.snd q.snd)
  map_smul' r p := ProdAlg.ext (map_smul eL r p.fst) (map_smul eM r p.snd)

private theorem mul_assoc_of_equiv {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [NonUnitalNonAssocCommRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (hassoc : ∀ x y z : B, (x * y) * z = x * (y * z)) :
    ∀ x y z : A, (x * y) * z = x * (y * z) := fun x y z ↦
  e.injective (by simp only [map_mul]; exact hassoc (e x) (e y) (e z))

private theorem mul_assoc_iff_congr {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [NonUnitalNonAssocCommRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) :
    (∀ x y z : A, (x * y) * z = x * (y * z)) ↔ (∀ x y z : B, (x * y) * z = x * (y * z)) :=
  ⟨mul_assoc_of_equiv e.symm, mul_assoc_of_equiv e⟩

private theorem finrank_annihilator_congr {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) :
    Module.finrank K (annihilator K A) = Module.finrank K (annihilator K B) := by
  rw [← NonAssocAlgebra.annihilator_map e, (NonAssocAlgebra.toLinearEquiv e).finrank_map_eq]

private theorem finrank_squareSubmodule_congr {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [NonUnitalNonAssocCommRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) :
    Module.finrank K (squareSubmodule K A) = Module.finrank K (squareSubmodule K B) := by
  rw [← NonAssocAlgebra.squareSubmodule_map e, (NonAssocAlgebra.toLinearEquiv e).finrank_map_eq]

private def mkObj4 (J : Type)
    [NonUnitalNonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
    [IsCommJordan J] [Module.Finite ℝ J]
    (hdim : Module.finrank ℝ J = 4) (hnil : NonAssocAlgebra.IsNilpotent ℝ J) :
    FiniteNilpotentJordan ℝ 4 :=
  ⟨⟨J, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, hdim, hnil⟩

end Helpers

/-! ### Representatives and Separating Invariants Over `ℝ` -/

section RepresentativesAndSeparations

/-- Canonical family of the `17` representative 4-dimensional nilpotent commutative Jordan
`ℝ`-algebras (`J41 ℝ` through `J413 ℝ (-1)`). -/
def realDimFourRep : Fin 17 → FiniteNilpotentJordan ℝ 4 :=
  ![mkObj4 (J41 ℝ) (finrank_J41 ℝ) (isNilpotent_J41 ℝ),
    mkObj4 (J42 ℝ) (finrank_J42 ℝ) (isNilpotent_J42 ℝ),
    mkObj4 (J43 ℝ 1) (finrank_J43 ℝ 1) (isNilpotent_J43 ℝ 1),
    mkObj4 (J43 ℝ (-1)) (finrank_J43 ℝ (-1)) (isNilpotent_J43 ℝ (-1)),
    mkObj4 (J44 ℝ) (finrank_J44 ℝ) (isNilpotent_J44 ℝ),
    mkObj4 (J45 ℝ 1) (finrank_J45 ℝ 1) (isNilpotent_J45 ℝ 1),
    mkObj4 (J45 ℝ (-1)) (finrank_J45 ℝ (-1)) (isNilpotent_J45 ℝ (-1)),
    mkObj4 (J46 ℝ) (finrank_J46 ℝ) (isNilpotent_J46 ℝ),
    mkObj4 (J47 ℝ) (finrank_J47 ℝ) (isNilpotent_J47 ℝ),
    mkObj4 (J48 ℝ 1) (finrank_J48 ℝ 1) (isNilpotent_J48 ℝ 1),
    mkObj4 (J48 ℝ (-1)) (finrank_J48 ℝ (-1)) (isNilpotent_J48 ℝ (-1)),
    mkObj4 (J49 ℝ) (finrank_J49 ℝ) (isNilpotent_J49 ℝ),
    mkObj4 (J410 ℝ) (finrank_J410 ℝ) (isNilpotent_J410 ℝ),
    mkObj4 (J411 ℝ) (finrank_J411 ℝ) (isNilpotent_J411 ℝ),
    mkObj4 (J412 ℝ) (finrank_J412 ℝ) (isNilpotent_J412 ℝ),
    mkObj4 (J413 ℝ 1) (finrank_J413 ℝ 1) (isNilpotent_J413 ℝ 1),
    mkObj4 (J413 ℝ (-1)) (finrank_J413 ℝ (-1)) (isNilpotent_J413 ℝ (-1))]

/-- Explicit model identification of the `17` indices of `realDimFourRep`. -/
theorem realDimFourRep_models :
    Nonempty ((realDimFourRep 0).1 ≃ₙₐ[ℝ] J41 ℝ) ∧
      Nonempty ((realDimFourRep 1).1 ≃ₙₐ[ℝ] J42 ℝ) ∧
      Nonempty ((realDimFourRep 2).1 ≃ₙₐ[ℝ] J43 ℝ 1) ∧
      Nonempty ((realDimFourRep 3).1 ≃ₙₐ[ℝ] J43 ℝ (-1)) ∧
      Nonempty ((realDimFourRep 4).1 ≃ₙₐ[ℝ] J44 ℝ) ∧
      Nonempty ((realDimFourRep 5).1 ≃ₙₐ[ℝ] J45 ℝ 1) ∧
      Nonempty ((realDimFourRep 6).1 ≃ₙₐ[ℝ] J45 ℝ (-1)) ∧
      Nonempty ((realDimFourRep 7).1 ≃ₙₐ[ℝ] J46 ℝ) ∧
      Nonempty ((realDimFourRep 8).1 ≃ₙₐ[ℝ] J47 ℝ) ∧
      Nonempty ((realDimFourRep 9).1 ≃ₙₐ[ℝ] J48 ℝ 1) ∧
      Nonempty ((realDimFourRep 10).1 ≃ₙₐ[ℝ] J48 ℝ (-1)) ∧
      Nonempty ((realDimFourRep 11).1 ≃ₙₐ[ℝ] J49 ℝ) ∧
      Nonempty ((realDimFourRep 12).1 ≃ₙₐ[ℝ] J410 ℝ) ∧
      Nonempty ((realDimFourRep 13).1 ≃ₙₐ[ℝ] J411 ℝ) ∧
      Nonempty ((realDimFourRep 14).1 ≃ₙₐ[ℝ] J412 ℝ) ∧
      Nonempty ((realDimFourRep 15).1 ≃ₙₐ[ℝ] J413 ℝ 1) ∧
      Nonempty ((realDimFourRep 16).1 ≃ₙₐ[ℝ] J413 ℝ (-1)) := by
  dsimp [realDimFourRep, mkObj4]
  exact ⟨⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩,
    ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩,
    ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩, ⟨.refl ℝ _⟩⟩

/-- Over `ℝ`, `J43 ℝ 1` and `J43 ℝ (-1)` are not isomorphic by canceling the central factor. -/
theorem not_equiv_J43_real_one_neg_one : ¬ Nonempty (J43 ℝ 1 ≃ₙₐ[ℝ] J43 ℝ (-1)) := by
  rintro ⟨Φ⟩
  exact not_equiv_J33_real_one_neg_one (CommJordan.equiv_of_prodAlg_abelian_equiv
    ((j43EquivProdAlg ℝ 1).symm.trans (Φ.trans (j43EquivProdAlg ℝ (-1)))))

private theorem forall_sq_eq_zero_imp_mem_annihilator_J45_one :
    ∀ x : J45 ℝ 1, x * x = 0 → x ∈ annihilator ℝ (J45 ℝ 1) := by
  intro x hx
  have h3 := congrArg (fun z : J45 ℝ 1 ↦ z.val 3) hx
  simp only [BilinAlg.mul_val, j45Mul_apply_3, one_mul, BilinAlg.zero_val, Pi.zero_apply] at h3
  have hx0 : x.val 0 = 0 := by nlinarith [mul_self_nonneg (x.val 1), mul_self_nonneg (x.val 2)]
  have hx1 : x.val 1 = 0 := by nlinarith [mul_self_nonneg (x.val 0), mul_self_nonneg (x.val 2)]
  have hx2 : x.val 2 = 0 := by nlinarith [mul_self_nonneg (x.val 0), mul_self_nonneg (x.val 1)]
  rw [NonAssocAlgebra.mem_annihilator_iff]
  intro y
  have hxy : x * y = 0 := bilinAlg_ext_fin4 (by simp) (by simp) (by simp) (by simp [hx0, hx1, hx2])
  exact ⟨hxy, (mul_comm y x).trans hxy⟩

private theorem not_forall_sq_eq_zero_imp_mem_annihilator_J45_neg_one :
    ¬ ∀ x : J45 ℝ (-1), x * x = 0 → x ∈ annihilator ℝ (J45 ℝ (-1)) := by
  intro h
  let w : J45 ℝ (-1) := ⟨![1, 0, 1, 0]⟩
  have hw2 : w * w = 0 := bilinAlg_ext_fin4 (by simp) (by simp) (by simp) (by simp [w])
  have hmul := (NonAssocAlgebra.mem_annihilator_iff.mp (h w hw2) (j45Basis ℝ (-1) 0)).1
  simpa [w] using congrArg (fun z : J45 ℝ (-1) ↦ z.val 3) hmul

/-- Over `ℝ`, `J45 ℝ 1` and `J45 ℝ (-1)` are not isomorphic. -/
theorem not_equiv_J45_real_one_neg_one : ¬ Nonempty (J45 ℝ 1 ≃ₙₐ[ℝ] J45 ℝ (-1)) := by
  rintro ⟨Φ⟩
  exact not_forall_sq_eq_zero_imp_mem_annihilator_J45_neg_one
    ((forall_sq_eq_zero_imp_mem_annihilator_congr Φ).mp
      forall_sq_eq_zero_imp_mem_annihilator_J45_one)

private theorem not_forall_sq_eq_zero_imp_mem_annihilator_J412 :
    ¬ ∀ x : J412 ℝ, x * x = 0 → x ∈ annihilator ℝ (J412 ℝ) := by
  intro h
  have hsq : j412Basis ℝ 1 * j412Basis ℝ 1 = 0 :=
    bilinAlg_ext_fin4 (by simp) (by simp) (by simp) (by simp)
  have hmul := (NonAssocAlgebra.mem_annihilator_iff.mp (h _ hsq) (j412Basis ℝ 0)).1
  simpa using congrArg (fun z : J412 ℝ ↦ z.val 3) hmul

private theorem forall_sq_eq_zero_imp_mem_annihilator_J413 {α : ℝ} (hα : α ≠ 0) :
    ∀ x : J413 ℝ α, x * x = 0 → x ∈ annihilator ℝ (J413 ℝ α) := by
  intro x hx
  have h2 := congrArg (fun z : J413 ℝ α ↦ z.val 2) hx
  have h3 := congrArg (fun z : J413 ℝ α ↦ z.val 3) hx
  simp only [BilinAlg.mul_val, j413Mul_apply_2, j413Mul_apply_3, BilinAlg.zero_val,
    Pi.zero_apply] at h2 h3
  have h01 : x.val 0 = 0 ∨ x.val 1 = 0 :=
    mul_eq_zero.mp (by linarith : x.val 0 * x.val 1 = 0)
  have h0 : x.val 0 = 0 := by
    rcases h01 with h0 | h1
    · exact h0
    · rw [h1, mul_zero, mul_zero, add_zero] at h2; exact mul_self_eq_zero.mp h2
  have h1 : x.val 1 = 0 := by
    rcases h01 with h0' | h1
    · rw [h0', mul_zero, zero_add] at h2
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hα)
    · exact h1
  rw [NonAssocAlgebra.mem_annihilator_iff]
  intro y
  have hxy : x * y = 0 :=
    bilinAlg_ext_fin4 (by simp) (by simp) (by simp [h0, h1]) (by simp [h0, h1])
  exact ⟨hxy, (mul_comm y x).trans hxy⟩

/-- Over `ℝ`, `J412 ℝ` is not isomorphic to `J413 ℝ α` for any `α ≠ 0`. -/
theorem not_equiv_J412_J413_real {α : ℝ} (hα : α ≠ 0) :
    ¬ Nonempty (J412 ℝ ≃ₙₐ[ℝ] J413 ℝ α) := by
  rintro ⟨Φ⟩
  exact not_forall_sq_eq_zero_imp_mem_annihilator_J412
    ((forall_sq_eq_zero_imp_mem_annihilator_congr Φ).mpr
      (forall_sq_eq_zero_imp_mem_annihilator_J413 hα))

/-- Over `ℝ`, `J413 ℝ 1` and `J413 ℝ (-1)` are not isomorphic. -/
theorem not_equiv_J413_real_one_neg_one : ¬ Nonempty (J413 ℝ 1 ≃ₙₐ[ℝ] J413 ℝ (-1)) := by
  rintro ⟨Φ⟩
  let e₀ := j413Basis ℝ 1 0
  let e₁ := j413Basis ℝ 1 1
  let u := Φ e₀
  let v := Φ e₁
  have he01 : e₀ * e₀ = e₁ * e₁ := bilinAlg_ext_fin4 (by simp [e₀, e₁]) (by simp [e₀, e₁])
    (by simp [e₀, e₁]) (by simp [e₀, e₁])
  have huv : u * u = v * v := by rw [← map_mul, he01, map_mul]
  have h2 := congrArg (fun z : J413 ℝ (-1) ↦ z.val 2) huv
  have h3 := congrArg (fun z : J413 ℝ (-1) ↦ z.val 3) huv
  simp only [BilinAlg.mul_val, j413Mul_apply_2, j413Mul_apply_3] at h2 h3
  have hdiff : u.val 0 ^ 2 - u.val 1 ^ 2 = v.val 0 ^ 2 - v.val 1 ^ 2 := by linarith
  have hprod : u.val 0 * u.val 1 = v.val 0 * v.val 1 := by linarith
  have hsq : (u.val 0 ^ 2 + u.val 1 ^ 2) ^ 2 = (v.val 0 ^ 2 + v.val 1 ^ 2) ^ 2 := by
    calc (u.val 0 ^ 2 + u.val 1 ^ 2) ^ 2
        = (u.val 0 ^ 2 - u.val 1 ^ 2) ^ 2 + (2 * (u.val 0 * u.val 1)) ^ 2 := by ring
      _ = (v.val 0 ^ 2 - v.val 1 ^ 2) ^ 2 + (2 * (v.val 0 * v.val 1)) ^ 2 := by
          rw [hdiff, hprod]
      _ = (v.val 0 ^ 2 + v.val 1 ^ 2) ^ 2 := by ring
  have hsum : u.val 0 ^ 2 + u.val 1 ^ 2 = v.val 0 ^ 2 + v.val 1 ^ 2 := by
    nlinarith [sq_nonneg (u.val 0), sq_nonneg (u.val 1), sq_nonneg (v.val 0), sq_nonneg (v.val 1)]
  have hu0 : u.val 0 ^ 2 = v.val 0 ^ 2 := by linarith
  have hu1 : u.val 1 ^ 2 = v.val 1 ^ 2 := by linarith
  have h0pm : u.val 0 = v.val 0 ∨ u.val 0 = -v.val 0 :=
    (mul_eq_zero.mp (by linear_combination hu0 :
      (u.val 0 - v.val 0) * (u.val 0 + v.val 0) = 0)).imp
        sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have h1pm : u.val 1 = v.val 1 ∨ u.val 1 = -v.val 1 :=
    (mul_eq_zero.mp (by linear_combination hu1 :
      (u.val 1 - v.val 1) * (u.val 1 + v.val 1) = 0)).imp
        sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have hpm : (u.val 0 = v.val 0 ∧ u.val 1 = v.val 1) ∨
      (u.val 0 = -v.val 0 ∧ u.val 1 = -v.val 1) := by
    rcases h0pm with h0 | h0 <;> rcases h1pm with h1 | h1
    · exact Or.inl ⟨h0, h1⟩
    · rw [h0, h1, mul_neg] at hprod
      rcases mul_eq_zero.mp (by linarith : v.val 0 * v.val 1 = 0) with hz | hz <;>
        [exact Or.inr ⟨by linarith, h1⟩; exact Or.inl ⟨h0, by linarith⟩]
    · rw [h0, h1, neg_mul] at hprod
      rcases mul_eq_zero.mp (by linarith : v.val 0 * v.val 1 = 0) with hz | hz <;>
        [exact Or.inl ⟨by linarith, h1⟩; exact Or.inr ⟨h0, by linarith⟩]
    · exact Or.inr ⟨h0, h1⟩
  rcases hpm with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hmul0 : (u - v) * u = 0 := bilinAlg_ext_fin4 (by simp) (by simp)
      (by simp [h0, h1]) (by simp [h0, h1])
    have hpre : (e₀ - e₁) * e₀ = 0 := Φ.injective (by
      rw [map_mul, map_sub, map_zero]; exact hmul0)
    simpa [e₀, e₁] using congrArg (fun z : J413 ℝ 1 ↦ z.val 2) hpre
  · have hmul0 : (u + v) * u = 0 := bilinAlg_ext_fin4 (by simp) (by simp)
      (by simp [h0, h1]; ring) (by simp [h0, h1]; ring)
    have hpre : (e₀ + e₁) * e₀ = 0 := Φ.injective (by
      rw [map_mul, map_add, map_zero]; exact hmul0)
    simpa [e₀, e₁] using congrArg (fun z : J413 ℝ 1 ↦ z.val 2) hpre

private theorem forall_sq_eq_zero_imp_mem_annihilator_J33_one :
    ∀ q : J33 ℝ 1, q * q = 0 → q ∈ annihilator ℝ (J33 ℝ 1) := by
  intro q hq
  have h2 := congrArg (fun z : J33 ℝ 1 ↦ z.val 2) hq
  simp only [BilinAlg.mul_val, j33Mul_apply_2, one_mul, BilinAlg.zero_val, Pi.zero_apply] at h2
  have hq0 : q.val 0 = 0 := by nlinarith [mul_self_nonneg (q.val 1)]
  have hq1 : q.val 1 = 0 := by nlinarith [mul_self_nonneg (q.val 0)]
  rw [NonAssocAlgebra.mem_annihilator_iff]
  intro y
  have hqy : q * y = 0 := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [hq0, hq1])
  exact ⟨hqy, (mul_comm y q).trans hqy⟩

private theorem not_forall_sq_eq_zero_imp_mem_annihilator_J33_neg_one :
    ¬ ∀ q : J33 ℝ (-1), q * q = 0 → q ∈ annihilator ℝ (J33 ℝ (-1)) := by
  intro h
  let w : J33 ℝ (-1) := ⟨![1, 1, 0]⟩
  have hw2 : w * w = 0 := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [w])
  have hmul := (NonAssocAlgebra.mem_annihilator_iff.mp (h w hw2) (j33Basis ℝ (-1) 0)).1
  simpa [w] using congrArg (fun z : J33 ℝ (-1) ↦ z.val 2) hmul

private theorem hasCentralComponent_quotient_J46 :
    HasCentralComponent ℝ (J46 ℝ ⧸ annihilatorIdeal ℝ (J46 ℝ)) :=
  (hasCentralComponent_congr (quotientAnnihilator_J46_equiv_J32 ℝ)).mpr (hasCentralComponent_J32 ℝ)

private theorem not_hasCentralComponent_quotient_J48 {α : ℝ} (hα : α ≠ 0) :
    ¬ HasCentralComponent ℝ (J48 ℝ α ⧸ annihilatorIdeal ℝ (J48 ℝ α)) :=
  (hasCentralComponent_congr (quotientAnnihilator_J48_equiv_J33 hα)).not.mpr
    (not_hasCentralComponent_J33 ℝ hα)

private theorem not_hasCentralComponent_quotient_J49 :
    ¬ HasCentralComponent ℝ (J49 ℝ ⧸ annihilatorIdeal ℝ (J49 ℝ)) :=
  (hasCentralComponent_congr (quotientAnnihilator_J49_equiv_J33 ℝ)).not.mpr
    (not_hasCentralComponent_J33 ℝ (by norm_num))

private theorem not_hasCentralComponent_quotient_J410 :
    ¬ HasCentralComponent ℝ (J410 ℝ ⧸ annihilatorIdeal ℝ (J410 ℝ)) :=
  (hasCentralComponent_congr (quotientAnnihilator_J410_equiv_J33 ℝ)).not.mpr
    (not_hasCentralComponent_J33 ℝ (by norm_num))

private theorem forall_quotient_sq_eq_zero_J48_one :
    ∀ q : J48 ℝ 1 ⧸ annihilatorIdeal ℝ (J48 ℝ 1),
      q * q = 0 → q ∈ annihilator ℝ (J48 ℝ 1 ⧸ annihilatorIdeal ℝ (J48 ℝ 1)) :=
  (forall_sq_eq_zero_imp_mem_annihilator_congr
    (quotientAnnihilator_J48_equiv_J33 (K := ℝ) one_ne_zero)).mpr
      forall_sq_eq_zero_imp_mem_annihilator_J33_one

private theorem not_forall_quotient_sq_eq_zero_J48_neg_one :
    ¬ ∀ q : J48 ℝ (-1) ⧸ annihilatorIdeal ℝ (J48 ℝ (-1)),
      q * q = 0 → q ∈ annihilator ℝ (J48 ℝ (-1) ⧸ annihilatorIdeal ℝ (J48 ℝ (-1))) :=
  (forall_sq_eq_zero_imp_mem_annihilator_congr
    (quotientAnnihilator_J48_equiv_J33 (K := ℝ) (by norm_num))).not.mpr
      not_forall_sq_eq_zero_imp_mem_annihilator_J33_neg_one

private theorem not_forall_quotient_sq_eq_zero_J49 :
    ¬ ∀ q : J49 ℝ ⧸ annihilatorIdeal ℝ (J49 ℝ),
      q * q = 0 → q ∈ annihilator ℝ (J49 ℝ ⧸ annihilatorIdeal ℝ (J49 ℝ)) :=
  (forall_sq_eq_zero_imp_mem_annihilator_congr (quotientAnnihilator_J49_equiv_J33 ℝ)).not.mpr
    not_forall_sq_eq_zero_imp_mem_annihilator_J33_neg_one

private theorem not_forall_quotient_sq_eq_zero_J410 :
    ¬ ∀ q : J410 ℝ ⧸ annihilatorIdeal ℝ (J410 ℝ),
      q * q = 0 → q ∈ annihilator ℝ (J410 ℝ ⧸ annihilatorIdeal ℝ (J410 ℝ)) :=
  (forall_sq_eq_zero_imp_mem_annihilator_congr (quotientAnnihilator_J410_equiv_J33 ℝ)).not.mpr
    not_forall_sq_eq_zero_imp_mem_annihilator_J33_neg_one

/-- Over `ℝ`, `J48 ℝ 1` and `J48 ℝ (-1)` are not isomorphic. -/
theorem not_equiv_J48_real_one_neg_one : ¬ Nonempty (J48 ℝ 1 ≃ₙₐ[ℝ] J48 ℝ (-1)) := by
  rintro ⟨Φ⟩
  exact not_forall_quotient_sq_eq_zero_J48_neg_one
    ((forall_quotient_sq_eq_zero_imp_mem_annihilator_congr Φ).mp
      forall_quotient_sq_eq_zero_J48_one)

/-- Over `ℝ`, `J48 ℝ (-1)` and `J49 ℝ` are not isomorphic. -/
theorem not_equiv_J48_neg_one_J49 : ¬ Nonempty (J48 ℝ (-1) ≃ₙₐ[ℝ] J49 ℝ) := by
  rintro ⟨Φ⟩
  obtain ⟨x, hxC, hxZ⟩ :=
    exists_centralizerOfSq_sq_notMem_annihilator_J48 (K := ℝ) (by norm_num : (-1 : ℝ) ≠ 0)
  obtain ⟨y, hyC, hyZ⟩ := (centralizerOfSq_invariants_congr Φ).1.mp ⟨x, hxC, hxZ⟩
  exact hyZ (forall_centralizerOfSq_sq_eq_zero_J49 ℝ y hyC ▸ Submodule.zero_mem _)

/-- Over `ℝ`, `J48 ℝ (-1)` and `J410 ℝ` are not isomorphic. -/
theorem not_equiv_J48_neg_one_J410 : ¬ Nonempty (J48 ℝ (-1) ≃ₙₐ[ℝ] J410 ℝ) := by
  rintro ⟨Φ⟩
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨x, hxC, hxZ⟩ :=
    exists_centralizerOfSq_sq_notMem_annihilator_J48 (K := ℝ) (by norm_num : (-1 : ℝ) ≠ 0)
  obtain ⟨y, hyC, hyZ⟩ := (centralizerOfSq_invariants_congr Φ).1.mp ⟨x, hxC, hxZ⟩
  exact hyZ ((centralizerOfSq_J410_profile ℝ).1 y hyC)

/-- Over `ℝ`, `J49 ℝ` and `J410 ℝ` are not isomorphic. -/
theorem not_equiv_J49_J410 : ¬ Nonempty (J49 ℝ ≃ₙₐ[ℝ] J410 ℝ) := by
  rintro ⟨Φ⟩
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hall := (centralizerOfSq_invariants_congr Φ).2.1.mp (forall_centralizerOfSq_sq_eq_zero_J49 ℝ)
  obtain ⟨y, hyC, hy0⟩ := (centralizerOfSq_J410_profile ℝ).2
  exact hy0 (hall y hyC)

end RepresentativesAndSeparations

/-! ### Section 7.4: 17 Nilpotent Jordan Algebras Over `ℝ` -/

section ClassificationRealDimFour

/-- Over `ℝ`, every 4-dimensional nilpotent commutative Jordan algebra with a nonzero central
component is isomorphic to one of `J41 ℝ, J42 ℝ, J43 ℝ 1, J43 ℝ (-1), J44 ℝ`. -/
theorem nonempty_equiv_split_dim_four_real_of_hasCentralComponent {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
    [IsCommJordan J] (hdim : Module.finrank ℝ J = 4) (hnil : NonAssocAlgebra.IsNilpotent ℝ J)
    (hcc : HasCentralComponent ℝ J) :
    Nonempty (J ≃ₙₐ[ℝ] J41 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J42 ℝ) ∨
      Nonempty (J ≃ₙₐ[ℝ] J43 ℝ 1) ∨ Nonempty (J ≃ₙₐ[ℝ] J43 ℝ (-1)) ∨
      Nonempty (J ≃ₙₐ[ℝ] J44 ℝ) := by
  have : FiniteDimensional ℝ J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨B, _, _, _, _, _, _, hnilB, hBdim, ⟨Φ⟩⟩ := (hasCentralComponent_nilpotent_iff hnil).mp hcc
  let idA := NonUnitalAlgEquiv.refl ℝ (Abelian ℝ)
  rcases classification_dim_three_real (by omega : Module.finrank ℝ B = 3) hnilB with
      ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Or.inl ⟨Φ.trans ((prodAlgCongr e idA).trans (j41EquivProdAlg ℝ).symm)⟩
  · exact Or.inr (Or.inl ⟨Φ.trans ((prodAlgCongr e idA).trans (j42EquivProdAlg ℝ).symm)⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨Φ.trans ((prodAlgCongr e idA).trans (j43EquivProdAlg ℝ 1).symm)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨Φ.trans ((prodAlgCongr e idA).trans (j43EquivProdAlg ℝ (-1)).symm)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨Φ.trans ((prodAlgCongr e idA).trans (j44EquivProdAlg ℝ).symm)⟩)))

/-- Every 4-dimensional nilpotent commutative Jordan `ℝ`-algebra is isomorphic to one of the
`17` representatives in `realDimFourRep` (Section 7.4 real classification theorem). -/
theorem classification_dim_four_real {J : Type v} [NonUnitalNonAssocCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
    (hdim : Module.finrank ℝ J = 4) (hnil : NonAssocAlgebra.IsNilpotent ℝ J) :
    ∃ i : Fin 17, Nonempty (J ≃ₙₐ[ℝ] (realDimFourRep i).1) := by
  by_cases hcc : HasCentralComponent ℝ J
  · rcases nonempty_equiv_split_dim_four_real_of_hasCentralComponent hdim hnil hcc with
        h | h | h | h | h <;>
      [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩; exact ⟨3, h⟩; exact ⟨4, h⟩]
  · rcases exists_dim4_not_hasCentralComponent_real hdim hnil hcc with
        h | h | h | h | h | h | h | h | h | h | h | h <;>
      [exact ⟨5, h⟩; exact ⟨6, h⟩; exact ⟨7, h⟩; exact ⟨8, h⟩; exact ⟨9, h⟩; exact ⟨10, h⟩;
        exact ⟨11, h⟩; exact ⟨12, h⟩; exact ⟨13, h⟩; exact ⟨14, h⟩; exact ⟨15, h⟩; exact ⟨16, h⟩]

private noncomputable def realFourIndex (A : FiniteNilpotentJordan ℝ 4) : Fin 17 :=
  let _ := Classical.propDecidable
  if HasCentralComponent ℝ A.1 then
    if Module.finrank ℝ (annihilator ℝ A.1) = 4 then 0
    else if Module.finrank ℝ (annihilator ℝ A.1) = 3 then 1
    else if Module.finrank ℝ (squareSubmodule ℝ A.1) = 2 then 4
    else if Nonempty (A.1 ≃ₙₐ[ℝ] J43 ℝ 1) then 2 else 3
  else if Module.finrank ℝ (annihilator ℝ A.1) = 1 then
    if Module.finrank ℝ (squareSubmodule ℝ A.1) = 1 then
      if ∀ x : A.1, x * x = 0 → x ∈ annihilator ℝ A.1 then 5 else 6
    else if Module.finrank ℝ (squareSubmodule ℝ A.1) = 2 then
      if ∀ x y z : A.1, (x * y) * z = x * (y * z) then 8
      else if HasCentralComponent ℝ (A.1 ⧸ annihilatorIdeal ℝ A.1) then 7
      else if ∀ q : A.1 ⧸ annihilatorIdeal ℝ A.1,
          q * q = 0 → q ∈ annihilator ℝ (A.1 ⧸ annihilatorIdeal ℝ A.1) then 9
      else if ∃ x ∈ centralizerOfSq ℝ A.1, x * x ∉ annihilator ℝ A.1 then 10
      else if ∀ x ∈ centralizerOfSq ℝ A.1, x * x = 0 then 11
      else 12
    else 13
  else if ∀ x : A.1, x * x = 0 → x ∈ annihilator ℝ A.1 then
    if Nonempty (A.1 ≃ₙₐ[ℝ] J413 ℝ 1) then 15 else 16
  else 14

private theorem realFourIndex_congr {A B : FiniteNilpotentJordan ℝ 4}
    (h : Nonempty (A.1 ≃ₙₐ[ℝ] B.1)) : realFourIndex A = realFourIndex B := by
  obtain ⟨e⟩ := h
  have h43 : Nonempty (A.1 ≃ₙₐ[ℝ] J43 ℝ 1) ↔ Nonempty (B.1 ≃ₙₐ[ℝ] J43 ℝ 1) :=
    ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩
  have h413 : Nonempty (A.1 ≃ₙₐ[ℝ] J413 ℝ 1) ↔ Nonempty (B.1 ≃ₙₐ[ℝ] J413 ℝ 1) :=
    ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩
  have hcent := centralizerOfSq_invariants_congr e
  dsimp [realFourIndex]
  rw [hasCentralComponent_congr e, finrank_annihilator_congr e, finrank_squareSubmodule_congr e,
    propext h43, propext (forall_sq_eq_zero_imp_mem_annihilator_congr e),
    propext (mul_assoc_iff_congr e), propext (hasCentralComponent_quotient_annihilator_congr e),
    propext (forall_quotient_sq_eq_zero_imp_mem_annihilator_congr e), propext hcent.1,
    propext hcent.2.1, propext h413]

private theorem not_mul_assoc_of_witness {J : Type*} [NonUnitalNonAssocCommRing J]
    (h : ∃ x y z : J, (x * y) * z ≠ x * (y * z)) :
    ¬ ∀ x y z : J, (x * y) * z = x * (y * z) := by
  push Not; exact h

private theorem realFourIndex_vals (i : Fin 17) : realFourIndex (realDimFourRep i) = i := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  fin_cases i <;> dsimp [realFourIndex, realDimFourRep, mkObj4]
  · rw [ite_eq_left (hasCentralComponent_J41 ℝ), ite_eq_left (finrank_annihilator_J41 ℝ)]
  · rw [ite_eq_left (hasCentralComponent_J42 ℝ),
      ite_eq_right (by rw [finrank_annihilator_J42]; omega),
      ite_eq_left (finrank_annihilator_J42 ℝ)]
  · rw [ite_eq_left (hasCentralComponent_J43 ℝ 1),
      ite_eq_right (by rw [finrank_annihilator_J43 ℝ one_ne_zero]; omega),
      ite_eq_right (by rw [finrank_annihilator_J43 ℝ one_ne_zero]; omega),
      ite_eq_right (by rw [finrank_squareSubmodule_J43]; omega), ite_eq_left ⟨.refl ℝ (J43 ℝ 1)⟩]
  · rw [ite_eq_left (hasCentralComponent_J43 ℝ (-1)),
      ite_eq_right (by rw [finrank_annihilator_J43 ℝ (by norm_num)]; omega),
      ite_eq_right (by rw [finrank_annihilator_J43 ℝ (by norm_num)]; omega),
      ite_eq_right (by rw [finrank_squareSubmodule_J43]; omega),
      ite_eq_right fun ⟨e⟩ ↦ not_equiv_J43_real_one_neg_one ⟨e.symm⟩]
  · rw [ite_eq_left (hasCentralComponent_J44 ℝ),
      ite_eq_right (by rw [finrank_annihilator_J44]; omega),
      ite_eq_right (by rw [finrank_annihilator_J44]; omega),
      ite_eq_left (finrank_squareSubmodule_J44 ℝ)]
  · rw [ite_eq_right (not_hasCentralComponent_J45 ℝ one_ne_zero),
      ite_eq_left (finrank_annihilator_J45 ℝ one_ne_zero),
      ite_eq_left (finrank_squareSubmodule_J45 ℝ 1),
      ite_eq_left forall_sq_eq_zero_imp_mem_annihilator_J45_one]
  · rw [ite_eq_right (not_hasCentralComponent_J45 ℝ (by norm_num)),
      ite_eq_left (finrank_annihilator_J45 ℝ (by norm_num)),
      ite_eq_left (finrank_squareSubmodule_J45 ℝ (-1)),
      ite_eq_right not_forall_sq_eq_zero_imp_mem_annihilator_J45_neg_one]
  · rw [ite_eq_right (not_hasCentralComponent_J46 ℝ), ite_eq_left (finrank_annihilator_J46 ℝ),
      ite_eq_right (by rw [finrank_squareSubmodule_J46]; omega),
      ite_eq_left (finrank_squareSubmodule_J46 ℝ),
      ite_eq_right (not_mul_assoc_of_witness (exists_not_mul_assoc_J46 ℝ)),
      ite_eq_left hasCentralComponent_quotient_J46]
  · rw [ite_eq_right (not_hasCentralComponent_J47 ℝ), ite_eq_left (finrank_annihilator_J47 ℝ),
      ite_eq_right (by rw [finrank_squareSubmodule_J47]; omega),
      ite_eq_left (finrank_squareSubmodule_J47 ℝ), ite_eq_left mul_assoc_J47]
  · rw [ite_eq_right (not_hasCentralComponent_J48 ℝ one_ne_zero),
      ite_eq_left (finrank_annihilator_J48 ℝ one_ne_zero),
      ite_eq_right (by rw [finrank_squareSubmodule_J48]; omega),
      ite_eq_left (finrank_squareSubmodule_J48 ℝ 1),
      ite_eq_right (not_mul_assoc_of_witness (exists_not_mul_assoc_J48 ℝ one_ne_zero)),
      ite_eq_right (not_hasCentralComponent_quotient_J48 one_ne_zero),
      ite_eq_left forall_quotient_sq_eq_zero_J48_one]
  · rw [ite_eq_right (not_hasCentralComponent_J48 ℝ (by norm_num)),
      ite_eq_left (finrank_annihilator_J48 ℝ (by norm_num)),
      ite_eq_right (by rw [finrank_squareSubmodule_J48]; omega),
      ite_eq_left (finrank_squareSubmodule_J48 ℝ (-1)),
      ite_eq_right (not_mul_assoc_of_witness
        (exists_not_mul_assoc_J48 ℝ (by norm_num : (-1 : ℝ) ≠ 0))),
      ite_eq_right (not_hasCentralComponent_quotient_J48 (by norm_num)),
      ite_eq_right not_forall_quotient_sq_eq_zero_J48_neg_one,
      ite_eq_left (exists_centralizerOfSq_sq_notMem_annihilator_J48 (K := ℝ) (by norm_num))]
  · have hnc1 : ¬ ∃ x ∈ centralizerOfSq ℝ (J49 ℝ), x * x ∉ annihilator ℝ (J49 ℝ) :=
      fun ⟨x, hxC, hxZ⟩ ↦ hxZ (forall_centralizerOfSq_sq_eq_zero_J49 ℝ x hxC ▸ Submodule.zero_mem _)
    rw [ite_eq_right (not_hasCentralComponent_J49 ℝ), ite_eq_left (finrank_annihilator_J49 ℝ),
      ite_eq_right (by rw [finrank_squareSubmodule_J49]; omega),
      ite_eq_left (finrank_squareSubmodule_J49 ℝ),
      ite_eq_right (not_mul_assoc_of_witness (exists_not_mul_assoc_J49 ℝ)),
      ite_eq_right not_hasCentralComponent_quotient_J49,
      ite_eq_right not_forall_quotient_sq_eq_zero_J49,
      ite_eq_right hnc1, ite_eq_left (forall_centralizerOfSq_sq_eq_zero_J49 ℝ)]
  · have hnc1 : ¬ ∃ x ∈ centralizerOfSq ℝ (J410 ℝ), x * x ∉ annihilator ℝ (J410 ℝ) :=
      fun ⟨x, hxC, hxZ⟩ ↦ hxZ ((centralizerOfSq_J410_profile ℝ).1 x hxC)
    have hnc2 : ¬ ∀ x ∈ centralizerOfSq ℝ (J410 ℝ), x * x = 0 := fun h ↦ by
      obtain ⟨x, hxC, hx0⟩ := (centralizerOfSq_J410_profile ℝ).2; exact hx0 (h x hxC)
    rw [ite_eq_right (not_hasCentralComponent_J410 ℝ), ite_eq_left (finrank_annihilator_J410 ℝ),
      ite_eq_right (by rw [finrank_squareSubmodule_J410]; omega),
      ite_eq_left (finrank_squareSubmodule_J410 ℝ),
      ite_eq_right (not_mul_assoc_of_witness (exists_not_mul_assoc_J410 ℝ)),
      ite_eq_right not_hasCentralComponent_quotient_J410,
      ite_eq_right not_forall_quotient_sq_eq_zero_J410, ite_eq_right hnc1, ite_eq_right hnc2]
  · rw [ite_eq_right (not_hasCentralComponent_J411 ℝ), ite_eq_left (finrank_annihilator_J411 ℝ),
      ite_eq_right (by rw [finrank_squareSubmodule_J411]; omega),
      ite_eq_right (by rw [finrank_squareSubmodule_J411]; omega)]
  · rw [ite_eq_right (not_hasCentralComponent_J412 ℝ),
      ite_eq_right (by rw [finrank_annihilator_J412]; omega),
      ite_eq_right not_forall_sq_eq_zero_imp_mem_annihilator_J412]
  · rw [ite_eq_right (not_hasCentralComponent_J413 ℝ 1),
      ite_eq_right (by rw [finrank_annihilator_J413]; omega),
      ite_eq_left (forall_sq_eq_zero_imp_mem_annihilator_J413 one_ne_zero),
      ite_eq_left ⟨.refl ℝ (J413 ℝ 1)⟩]
  · rw [ite_eq_right (not_hasCentralComponent_J413 ℝ (-1)),
      ite_eq_right (by rw [finrank_annihilator_J413]; omega),
      ite_eq_left (forall_sq_eq_zero_imp_mem_annihilator_J413 (by norm_num)),
      ite_eq_right fun ⟨e⟩ ↦ not_equiv_J413_real_one_neg_one ⟨e.symm⟩]

/-- The `17` representative 4-dimensional nilpotent commutative Jordan `ℝ`-algebras in
`realDimFourRep` are pairwise non-isomorphic. -/
theorem pairwise_non_equiv_dim_four_real :
    Pairwise fun i j : Fin 17 ↦
      ¬ Nonempty ((realDimFourRep i).1 ≃ₙₐ[ℝ] (realDimFourRep j).1) :=
  fun i j hij h ↦
    hij (by rw [← realFourIndex_vals i, ← realFourIndex_vals j, realFourIndex_congr h])

/-- Classification bijection `Quotient (finiteNilpotentJordanSetoid ℝ 4) ≃ Fin 17`
(Section 7.4, real classification). -/
noncomputable def quotientFiniteNilpotentJordanFourEquivReal :
    Quotient (finiteNilpotentJordanSetoid ℝ 4) ≃ Fin 17 where
  toFun := Quotient.lift realFourIndex fun _ _ h ↦
    realFourIndex_congr ((finiteNilpotentJordanSetoid_iff _ _).mp h)
  invFun i := ⟦realDimFourRep i⟧
  left_inv q := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep q
    obtain ⟨i, ⟨e⟩⟩ := classification_dim_four_real A.2.2.1 A.2.2.2
    change ⟦realDimFourRep (realFourIndex A)⟧ = ⟦A⟧
    rw [realFourIndex_congr ⟨e⟩, realFourIndex_vals i]
    exact Quotient.sound ((finiteNilpotentJordanSetoid_iff _ _).mpr ⟨e.symm⟩)
  right_inv i := realFourIndex_vals i

/-- Over `ℝ`, there are exactly `17` isomorphism classes of 4-dimensional nilpotent commutative
Jordan algebras (Section 7.4, real classification). -/
theorem card_quotient_finiteNilpotentJordan_four_real :
    Nat.card (Quotient (finiteNilpotentJordanSetoid ℝ 4)) = 17 := by
  rw [Nat.card_congr quotientFiniteNilpotentJordanFourEquivReal, Nat.card_fin]

end ClassificationRealDimFour

/-! ### Section 7.4: 12 Commutative Nilpotent Associative Algebras Over `ℝ` -/

section AssociativeDimFourReal

/-- A 4-dimensional nilpotent commutative Jordan `ℝ`-algebra is associative iff it is isomorphic
to one of the `12` models `J41 ℝ, J42 ℝ, J43 ℝ 1, J43 ℝ (-1), J44 ℝ, J45 ℝ 1, J45 ℝ (-1),
J47 ℝ, J411 ℝ, J412 ℝ, J413 ℝ 1, J413 ℝ (-1)` (Section 7.4). -/
theorem isAssociative_dim_four_real_iff {J : Type v} [NonUnitalNonAssocCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
    (hdim : Module.finrank ℝ J = 4) (hnil : NonAssocAlgebra.IsNilpotent ℝ J) :
    (∀ x y z : J, (x * y) * z = x * (y * z)) ↔
      Nonempty (J ≃ₙₐ[ℝ] J41 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J42 ℝ) ∨
        Nonempty (J ≃ₙₐ[ℝ] J43 ℝ 1) ∨ Nonempty (J ≃ₙₐ[ℝ] J43 ℝ (-1)) ∨
        Nonempty (J ≃ₙₐ[ℝ] J44 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J45 ℝ 1) ∨
        Nonempty (J ≃ₙₐ[ℝ] J45 ℝ (-1)) ∨ Nonempty (J ≃ₙₐ[ℝ] J47 ℝ) ∨
        Nonempty (J ≃ₙₐ[ℝ] J411 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J412 ℝ) ∨
        Nonempty (J ≃ₙₐ[ℝ] J413 ℝ 1) ∨ Nonempty (J ≃ₙₐ[ℝ] J413 ℝ (-1)) := by
  constructor
  · intro hassoc
    obtain ⟨i, ⟨e⟩⟩ := classification_dim_four_real hdim hnil
    have hna : ∀ {B : Type} [NonUnitalNonAssocCommRing B] [Module ℝ B],
        (J ≃ₙₐ[ℝ] B) → (∃ x y z : B, (x * y) * z ≠ x * (y * z)) → False :=
      fun Φ ⟨x, y, z, hne⟩ ↦ hne (mul_assoc_of_equiv Φ.symm hassoc x y z)
    fin_cases i <;> first
      | exact Or.inl ⟨e⟩ | exact Or.inr (Or.inl ⟨e⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨e⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨e⟩)))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨e⟩))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr ⟨e⟩))))))))))
      | exact False.elim (hna e (exists_not_mul_assoc_J46 ℝ))
      | exact False.elim (hna e (exists_not_mul_assoc_J48 ℝ one_ne_zero))
      | exact False.elim (hna e (exists_not_mul_assoc_J48 ℝ (by norm_num)))
      | exact False.elim (hna e (exists_not_mul_assoc_J49 ℝ))
      | exact False.elim (hna e (exists_not_mul_assoc_J410 ℝ))
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ |
        ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩) <;> first
      | exact mul_assoc_of_equiv e mul_assoc_J41 | exact mul_assoc_of_equiv e mul_assoc_J42
      | exact mul_assoc_of_equiv e (mul_assoc_J43 1)
      | exact mul_assoc_of_equiv e (mul_assoc_J43 (-1))
      | exact mul_assoc_of_equiv e mul_assoc_J44 | exact mul_assoc_of_equiv e (mul_assoc_J45 1)
      | exact mul_assoc_of_equiv e (mul_assoc_J45 (-1)) | exact mul_assoc_of_equiv e mul_assoc_J47
      | exact mul_assoc_of_equiv e mul_assoc_J411 | exact mul_assoc_of_equiv e mul_assoc_J412
      | exact mul_assoc_of_equiv e (mul_assoc_J413 1)
      | exact mul_assoc_of_equiv e (mul_assoc_J413 (-1))

/-- Every 4-dimensional commutative nilpotent associative `ℝ`-algebra is isomorphic to one of the
`12` models `J41 ℝ, J42 ℝ, J43 ℝ 1, J43 ℝ (-1), J44 ℝ, J45 ℝ 1, J45 ℝ (-1), J47 ℝ, J411 ℝ,
J412 ℝ, J413 ℝ 1, J413 ℝ (-1)` (Section 7.4, real associative classification). -/
theorem classification_dim_four_assoc_real {J : Type v} [NonUnitalCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J]
    (hdim : Module.finrank ℝ J = 4) (hnil : NonAssocAlgebra.IsNilpotent ℝ J) :
    Nonempty (J ≃ₙₐ[ℝ] J41 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J42 ℝ) ∨
      Nonempty (J ≃ₙₐ[ℝ] J43 ℝ 1) ∨ Nonempty (J ≃ₙₐ[ℝ] J43 ℝ (-1)) ∨
      Nonempty (J ≃ₙₐ[ℝ] J44 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J45 ℝ 1) ∨
      Nonempty (J ≃ₙₐ[ℝ] J45 ℝ (-1)) ∨ Nonempty (J ≃ₙₐ[ℝ] J47 ℝ) ∨
      Nonempty (J ≃ₙₐ[ℝ] J411 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J412 ℝ) ∨
      Nonempty (J ≃ₙₐ[ℝ] J413 ℝ 1) ∨ Nonempty (J ≃ₙₐ[ℝ] J413 ℝ (-1)) :=
  (isAssociative_dim_four_real_iff hdim hnil).mp mul_assoc

private def assocToFin17 : Fin 12 → Fin 17 := ![0, 1, 2, 3, 4, 5, 6, 8, 13, 14, 15, 16]

private def fin17ToAssoc : Fin 17 → Fin 12 :=
  ![0, 1, 2, 3, 4, 5, 6, 0, 7, 0, 0, 0, 0, 8, 9, 10, 11]

private theorem realDimFourRep_assoc (k : Fin 12) :
    ∀ x y z : (realDimFourRep (assocToFin17 k)).1, (x * y) * z = x * (y * z) := by
  fin_cases k <;> first
    | exact mul_assoc_J41 | exact mul_assoc_J42 | exact mul_assoc_J43 1
    | exact mul_assoc_J43 (-1) | exact mul_assoc_J44 | exact mul_assoc_J45 1
    | exact mul_assoc_J45 (-1) | exact mul_assoc_J47 | exact mul_assoc_J411
    | exact mul_assoc_J412 | exact mul_assoc_J413 1 | exact mul_assoc_J413 (-1)

/-- Classification bijection onto `Fin 12` for associative 4-dimensional nilpotent commutative
`ℝ`-algebras (Section 7.4, real associative classification). -/
noncomputable def quotientFiniteNilpotentAssocFourEquivReal :
    { c : Quotient (finiteNilpotentJordanSetoid ℝ 4) //
      ∀ x y z : c.out.1, (x * y) * z = x * (y * z) } ≃ Fin 12 where
  toFun c := fin17ToAssoc (quotientFiniteNilpotentJordanFourEquivReal c.1)
  invFun k := ⟨⟦realDimFourRep (assocToFin17 k)⟧, by
    obtain ⟨e⟩ := (finiteNilpotentJordanSetoid_iff _ _).mp
      (Quotient.exact (Quotient.out_eq ⟦realDimFourRep (assocToFin17 k)⟧))
    exact mul_assoc_of_equiv e (realDimFourRep_assoc k)⟩
  left_inv c := Subtype.ext <| by
    have hsym := quotientFiniteNilpotentJordanFourEquivReal.left_inv c.1
    change ⟦realDimFourRep (quotientFiniteNilpotentJordanFourEquivReal c.1)⟧ = c.1 at hsym
    have ⟨e⟩ := (finiteNilpotentJordanSetoid_iff _ _).mp
      (Quotient.exact (hsym.trans (Quotient.out_eq c.1).symm))
    have hmem := mul_assoc_of_equiv e c.2
    suffices hidx : assocToFin17 (fin17ToAssoc
        (quotientFiniteNilpotentJordanFourEquivReal c.1)) =
        quotientFiniteNilpotentJordanFourEquivReal c.1 by
      change ⟦realDimFourRep _⟧ = c.1; rwa [hidx]
    generalize quotientFiniteNilpotentJordanFourEquivReal c.1 = i at hmem ⊢
    fin_cases i <;> first
      | rfl
      | exact absurd hmem (not_mul_assoc_of_witness (exists_not_mul_assoc_J46 ℝ))
      | exact absurd hmem (not_mul_assoc_of_witness (exists_not_mul_assoc_J48 ℝ one_ne_zero))
      | exact absurd hmem (not_mul_assoc_of_witness
          (exists_not_mul_assoc_J48 ℝ (by norm_num : (-1 : ℝ) ≠ 0)))
      | exact absurd hmem (not_mul_assoc_of_witness (exists_not_mul_assoc_J49 ℝ))
      | exact absurd hmem (not_mul_assoc_of_witness (exists_not_mul_assoc_J410 ℝ))
  right_inv k := by
    have hr : quotientFiniteNilpotentJordanFourEquivReal ⟦realDimFourRep (assocToFin17 k)⟧ =
        assocToFin17 k := quotientFiniteNilpotentJordanFourEquivReal.right_inv (assocToFin17 k)
    change fin17ToAssoc (quotientFiniteNilpotentJordanFourEquivReal
      ⟦realDimFourRep (assocToFin17 k)⟧) = k
    rw [hr]; fin_cases k <;> rfl

/-- Over `ℝ`, there are exactly `12` isomorphism classes of 4-dimensional commutative nilpotent
associative algebras (Section 7.4, real associative classification). -/
theorem card_quotient_finiteNilpotentAssoc_four_real :
    Nat.card { c : Quotient (finiteNilpotentJordanSetoid ℝ 4) //
      ∀ x y z : c.out.1, (x * y) * z = x * (y * z) } = 12 := by
  rw [Nat.card_congr quotientFiniteNilpotentAssocFourEquivReal, Nat.card_fin]

end AssociativeDimFourReal

end Papers.arxiv_1301_6349
