module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v1,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1301_6349.DimFourOrbits

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of 4-Dimensional Nilpotent Jordan Algebras Over Algebraically Closed Fields

Formalization of the two main dimension-4 classification theorems over an algebraically closed
field `K` with `char(K) ≠ 2` (`Invertible (2 : K)`):

1. **13 Nilpotent Jordan Algebras (Section 7.4)**: every 4-dimensional nilpotent commutative
   Jordan `K`-algebra is isomorphic to one of the 13 pairwise non-isomorphic algebras
   `J41 K, J42 K, J43 K 1, J44 K, J45 K 1, J46 K, J47 K, J48 K 1, J49 K, J410 K, J411 K,
   J412 K, J413 K 1`, yielding `Quotient (finiteNilpotentJordanSetoid K 4) ≃ Fin 13` and
   `Nat.card (Quotient (finiteNilpotentJordanSetoid K 4)) = 13`.
2. **9 Commutative Nilpotent Associative Algebras (Section 7.4)**: a 4-dimensional nilpotent
   commutative Jordan `K`-algebra is associative iff it is isomorphic to one of the 9 models
   `J41 K, J42 K, J43 K 1, J44 K, J45 K 1, J47 K, J411 K, J412 K, J413 K 1` (equivalently,
   not isomorphic to `J46 K, J48 K 1, J49 K, J410 K`), yielding a bijection onto `Fin 9` and
   cardinality `9`.

## Main declarations

- `algClosedDimFourRep`, `algClosedDimFourRep_models`
- `pairwise_non_equiv_dim_four_algClosed`
- `nonempty_equiv_J41_to_J44_of_hasCentralComponent`, `classification_dim_four_algClosed_models`,
  `classification_dim_four_algClosed`
- `quotientFiniteNilpotentJordanFourEquivAlgClosed`,
  `card_quotient_finiteNilpotentJordan_four_algClosed`
- `not_equiv_nonAssoc_dim_four_algClosed_of_mul_assoc`, `isAssociative_dim_four_algClosed_iff`,
  `isAssociative_dim_four_algClosed_fin13_iff`, `classification_dim_four_assoc_algClosed`
- `quotientFiniteNilpotentAssocFourEquivAlgClosed`,
  `card_quotient_finiteNilpotentAssoc_four_algClosed`

## Source correspondence

- `main.tex` (`arXiv:1301.6349v1`, Section 7.4, algebraically closed
  dimension-4 classification theorems).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg)
open NonAssocAlgebra (annihilator squareSubmodule)

universe u v

section Helpers

private def mkObj4 {K : Type u} [Field K] (J : Type u)
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J]
    (hdim : Module.finrank K J = 4) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    FiniteNilpotentJordan K 4 :=
  ⟨⟨J, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, hdim, hnil⟩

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

private theorem isAssociative_congr {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [NonUnitalNonAssocCommRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) :
    (∀ x y z : A, (x * y) * z = x * (y * z)) ↔
      (∀ x y z : B, (x * y) * z = x * (y * z)) :=
  ⟨fun h ↦ mul_assoc_of_equiv e.symm h, fun h ↦ mul_assoc_of_equiv e h⟩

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

private theorem not_forall_sq_eq_zero_imp_mem_annihilator_J412 (K : Type u) [Field K] :
    ¬ (∀ x : J412 K, x * x = 0 → x ∈ annihilator K (J412 K)) := by
  intro h
  let b1 : J412 K := j412Basis K 1
  have hsq : b1 * b1 = 0 := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [b1])
  have hann : b1 ∈ annihilator K (J412 K) := h b1 hsq
  have h0 := congrArg (fun u : J412 K ↦ u.val 3)
    ((NonAssocAlgebra.mem_annihilator_iff.mp hann) (j412Basis K 0)).1
  simp [b1] at h0

private theorem forall_sq_eq_zero_imp_mem_annihilator_J413 (K : Type u) [Field K]
    [Invertible (2 : K)] :
    ∀ x : J413 K 1, x * x = 0 → x ∈ annihilator K (J413 K 1) := by
  intro x hx
  have h2 := congrArg (fun u : J413 K 1 ↦ u.val 2) hx
  have h3 := congrArg (fun u : J413 K 1 ↦ u.val 3) hx
  simp only [BilinAlg.mul_val, j413Mul_apply_2, j413Mul_apply_3, one_mul, BilinAlg.zero_val,
    Pi.zero_apply] at h2 h3
  have hmul : (2 : K) * (x.val 0 * x.val 1) = 0 := by linear_combination h3
  have hx01 : x.val 0 = 0 ∨ x.val 1 = 0 :=
    mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (Invertible.ne_zero (2 : K)))
  have hz : x.val 0 = 0 ∧ x.val 1 = 0 := by
    rcases hx01 with hx0 | hx1
    · have hx1sq : x.val 1 * x.val 1 = 0 := by simpa [hx0] using h2
      exact ⟨hx0, mul_self_eq_zero.mp hx1sq⟩
    · have hx0sq : x.val 0 * x.val 0 = 0 := by simpa [hx1] using h2
      exact ⟨mul_self_eq_zero.mp hx0sq, hx1⟩
  refine NonAssocAlgebra.mem_annihilator_iff.mpr fun y ↦ ⟨?_, ?_⟩ <;>
    exact BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [hz.1, hz.2])

private theorem hasCentralComponent_quotient_annihilator_J46 (K : Type u) [Field K] :
    HasCentralComponent K (J46 K ⧸ annihilatorIdeal K (J46 K)) :=
  (hasCentralComponent_congr (quotientAnnihilator_J46_equiv_J32 K)).mpr
    (hasCentralComponent_J32 K)

private theorem not_hasCentralComponent_quotient_annihilator_J48 (K : Type u) [Field K] :
    ¬ HasCentralComponent K (J48 K 1 ⧸ annihilatorIdeal K (J48 K 1)) := fun h ↦
  not_hasCentralComponent_J33 K one_ne_zero
    ((hasCentralComponent_congr (quotientAnnihilator_J48_equiv_J33 one_ne_zero)).mp h)

private theorem not_hasCentralComponent_quotient_annihilator_J49 (K : Type u) [Field K] :
    ¬ HasCentralComponent K (J49 K ⧸ annihilatorIdeal K (J49 K)) := fun h ↦
  not_hasCentralComponent_J33 K (neg_ne_zero.mpr one_ne_zero)
    ((hasCentralComponent_congr (quotientAnnihilator_J49_equiv_J33 K)).mp h)

private theorem not_hasCentralComponent_quotient_annihilator_J410 (K : Type u) [Field K] :
    ¬ HasCentralComponent K (J410 K ⧸ annihilatorIdeal K (J410 K)) := fun h ↦
  not_hasCentralComponent_J33 K (neg_ne_zero.mpr one_ne_zero)
    ((hasCentralComponent_congr (quotientAnnihilator_J410_equiv_J33 K)).mp h)

private theorem quotient_fin4_mk_eq {K : Type u} [Field K] {n : ℕ}
    (idx : FiniteNilpotentJordan K 4 → Fin n)
    (inv : Fin n → Quotient (finiteNilpotentJordanSetoid K 4))
    {A B : FiniteNilpotentJordan K 4} (e : A.1 ≃ₙₐ[K] B.1) {k : Fin n}
    (hcongr : ∀ {X Y : FiniteNilpotentJordan K 4}, Nonempty (X.1 ≃ₙₐ[K] Y.1) → idx X = idx Y)
    (hB : idx B = k) (hinv : inv k = ⟦B⟧) : inv (idx A) = ⟦A⟧ := by
  rw [(hcongr ⟨e⟩).trans hB, hinv]
  exact Quotient.sound ⟨e.symm⟩

end Helpers

/-! ### Bundled Representatives (`J41 K` through `J413 K 1`) -/

section Representatives

/-- The 13 representative 4-dimensional nilpotent commutative Jordan `K`-algebras over an
algebraically closed field with `char(K) ≠ 2`: `J41 K, J42 K, J43 K 1, J44 K` (with central
component) and `J45 K 1, J46 K, J47 K, J48 K 1, J49 K, J410 K, J411 K, J412 K, J413 K 1`
(without central component). -/
def algClosedDimFourRep (K : Type u) [Field K] : Fin 13 → FiniteNilpotentJordan K 4
  | 0 => mkObj4 (J41 K) (finrank_J41 K) (isNilpotent_J41 K)
  | 1 => mkObj4 (J42 K) (finrank_J42 K) (isNilpotent_J42 K)
  | 2 => mkObj4 (J43 K 1) (finrank_J43 K 1) (isNilpotent_J43 K 1)
  | 3 => mkObj4 (J44 K) (finrank_J44 K) (isNilpotent_J44 K)
  | 4 => mkObj4 (J45 K 1) (finrank_J45 K 1) (isNilpotent_J45 K 1)
  | 5 => mkObj4 (J46 K) (finrank_J46 K) (isNilpotent_J46 K)
  | 6 => mkObj4 (J47 K) (finrank_J47 K) (isNilpotent_J47 K)
  | 7 => mkObj4 (J48 K 1) (finrank_J48 K 1) (isNilpotent_J48 K 1)
  | 8 => mkObj4 (J49 K) (finrank_J49 K) (isNilpotent_J49 K)
  | 9 => mkObj4 (J410 K) (finrank_J410 K) (isNilpotent_J410 K)
  | 10 => mkObj4 (J411 K) (finrank_J411 K) (isNilpotent_J411 K)
  | 11 => mkObj4 (J412 K) (finrank_J412 K) (isNilpotent_J412 K)
  | 12 => mkObj4 (J413 K 1) (finrank_J413 K 1) (isNilpotent_J413 K 1)

/-- Explicit model identification of the 13 indices of `algClosedDimFourRep K`. -/
theorem algClosedDimFourRep_models (K : Type u) [Field K] :
    Nonempty ((algClosedDimFourRep K 0).1 ≃ₙₐ[K] J41 K) ∧
      Nonempty ((algClosedDimFourRep K 1).1 ≃ₙₐ[K] J42 K) ∧
      Nonempty ((algClosedDimFourRep K 2).1 ≃ₙₐ[K] J43 K 1) ∧
      Nonempty ((algClosedDimFourRep K 3).1 ≃ₙₐ[K] J44 K) ∧
      Nonempty ((algClosedDimFourRep K 4).1 ≃ₙₐ[K] J45 K 1) ∧
      Nonempty ((algClosedDimFourRep K 5).1 ≃ₙₐ[K] J46 K) ∧
      Nonempty ((algClosedDimFourRep K 6).1 ≃ₙₐ[K] J47 K) ∧
      Nonempty ((algClosedDimFourRep K 7).1 ≃ₙₐ[K] J48 K 1) ∧
      Nonempty ((algClosedDimFourRep K 8).1 ≃ₙₐ[K] J49 K) ∧
      Nonempty ((algClosedDimFourRep K 9).1 ≃ₙₐ[K] J410 K) ∧
      Nonempty ((algClosedDimFourRep K 10).1 ≃ₙₐ[K] J411 K) ∧
      Nonempty ((algClosedDimFourRep K 11).1 ≃ₙₐ[K] J412 K) ∧
      Nonempty ((algClosedDimFourRep K 12).1 ≃ₙₐ[K] J413 K 1) :=
  ⟨⟨NonUnitalAlgEquiv.refl K _⟩, ⟨NonUnitalAlgEquiv.refl K _⟩, ⟨NonUnitalAlgEquiv.refl K _⟩,
   ⟨NonUnitalAlgEquiv.refl K _⟩, ⟨NonUnitalAlgEquiv.refl K _⟩, ⟨NonUnitalAlgEquiv.refl K _⟩,
   ⟨NonUnitalAlgEquiv.refl K _⟩, ⟨NonUnitalAlgEquiv.refl K _⟩, ⟨NonUnitalAlgEquiv.refl K _⟩,
   ⟨NonUnitalAlgEquiv.refl K _⟩, ⟨NonUnitalAlgEquiv.refl K _⟩, ⟨NonUnitalAlgEquiv.refl K _⟩,
   ⟨NonUnitalAlgEquiv.refl K _⟩⟩

end Representatives

/-! ### Isomorphism Invariants and Pairwise Non-Isomorphisms -/

section Separations

private noncomputable def algClosedFourIndex {K : Type u} [Field K]
    (A : FiniteNilpotentJordan K 4) : Fin 13 :=
  let _ := Classical.propDecidable
  if HasCentralComponent K A.1 then
    if Module.finrank K (annihilator K A.1) = 4 then 0
    else if Module.finrank K (annihilator K A.1) = 3 then 1
    else if Module.finrank K (squareSubmodule K A.1) = 1 then 2
    else 3
  else if Module.finrank K (annihilator K A.1) = 2 then
    if ∀ x : A.1, x * x = 0 → x ∈ annihilator K A.1 then 12 else 11
  else if Module.finrank K (squareSubmodule K A.1) = 1 then 4
  else if Module.finrank K (squareSubmodule K A.1) = 3 then 10
  else if ∀ x y z : A.1, (x * y) * z = x * (y * z) then 6
  else if HasCentralComponent K (A.1 ⧸ annihilatorIdeal K A.1) then 5
  else if ∃ x ∈ centralizerOfSq K A.1, x * x ∉ annihilator K A.1 then 7
  else if ∀ x ∈ centralizerOfSq K A.1, x * x = 0 then 8
  else 9

private theorem algClosedFourIndex_congr {K : Type u} [Field K]
    {A B : FiniteNilpotentJordan K 4} (h : Nonempty (A.1 ≃ₙₐ[K] B.1)) :
    algClosedFourIndex A = algClosedFourIndex B := by
  obtain ⟨e⟩ := h
  dsimp only [algClosedFourIndex]
  rw [propext (hasCentralComponent_congr e), finrank_annihilator_congr e,
    finrank_squareSubmodule_congr e, propext (forall_sq_eq_zero_imp_mem_annihilator_congr e),
    propext (isAssociative_congr e), propext (hasCentralComponent_quotient_annihilator_congr e),
    propext (centralizerOfSq_invariants_congr e).1,
    propext (centralizerOfSq_invariants_congr e).2.1]

private theorem algClosedFourIndex_rep (K : Type u) [Field K] [Invertible (2 : K)]
    (i : Fin 13) : algClosedFourIndex (algClosedDimFourRep K i) = i := by
  fin_cases i <;> dsimp [algClosedFourIndex, algClosedDimFourRep, mkObj4]
  · simp only [hasCentralComponent_J41 K, finrank_annihilator_J41 K, ↓reduceIte]
  · simp only [hasCentralComponent_J42 K, finrank_annihilator_J42 K, ↓reduceIte]; rfl
  · simp only [hasCentralComponent_J43 K 1, finrank_annihilator_J43 K one_ne_zero,
      finrank_squareSubmodule_J43 K 1, ↓reduceIte]; rfl
  · simp only [hasCentralComponent_J44 K, finrank_annihilator_J44 K,
      finrank_squareSubmodule_J44 K, ↓reduceIte]; rfl
  · simp only [not_hasCentralComponent_J45 K one_ne_zero, finrank_annihilator_J45 K one_ne_zero,
      finrank_squareSubmodule_J45 K 1, ↓reduceIte]; rfl
  · have hna : ¬ ∀ x y z : J46 K, (x * y) * z = x * (y * z) := fun h ↦ by
      obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J46 K; exact hne (h x y z)
    simp only [not_hasCentralComponent_J46 K, finrank_annihilator_J46 K,
      finrank_squareSubmodule_J46 K, hna, hasCentralComponent_quotient_annihilator_J46 K,
      ↓reduceIte]; rfl
  · simp only [not_hasCentralComponent_J47 K, finrank_annihilator_J47 K,
      finrank_squareSubmodule_J47 K, eq_true (show ∀ x y z : J47 K, (x * y) * z = x * (y * z) from
        mul_assoc_J47), ↓reduceIte]; rfl
  · have hna : ¬ ∀ x y z : J48 K 1, (x * y) * z = x * (y * z) := fun h ↦ by
      obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J48 K one_ne_zero; exact hne (h x y z)
    simp only [not_hasCentralComponent_J48 K one_ne_zero, finrank_annihilator_J48 K one_ne_zero,
      finrank_squareSubmodule_J48 K 1, hna, not_hasCentralComponent_quotient_annihilator_J48 K,
      exists_centralizerOfSq_sq_notMem_annihilator_J48 (K := K) (α := 1) one_ne_zero,
      ↓reduceIte]; rfl
  · have hna : ¬ ∀ x y z : J49 K, (x * y) * z = x * (y * z) := fun h ↦ by
      obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J49 K; exact hne (h x y z)
    have hP1 : ¬ ∃ x ∈ centralizerOfSq K (J49 K), x * x ∉ annihilator K (J49 K) := by
      rintro ⟨x, hxC, hxZ⟩
      exact hxZ ((forall_centralizerOfSq_sq_eq_zero_J49 K x hxC).symm ▸
        (annihilator K (J49 K)).zero_mem)
    simp only [not_hasCentralComponent_J49 K, finrank_annihilator_J49 K,
      finrank_squareSubmodule_J49 K, hna, not_hasCentralComponent_quotient_annihilator_J49 K,
      hP1, eq_true (forall_centralizerOfSq_sq_eq_zero_J49 K), ↓reduceIte]; rfl
  · have hna : ¬ ∀ x y z : J410 K, (x * y) * z = x * (y * z) := fun h ↦ by
      obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J410 K; exact hne (h x y z)
    obtain ⟨hP3a, x0, hx0C, hx0ne⟩ := centralizerOfSq_J410_profile K
    have hP1 : ¬ ∃ x ∈ centralizerOfSq K (J410 K), x * x ∉ annihilator K (J410 K) := by
      rintro ⟨x, hxC, hxZ⟩; exact hxZ (hP3a x hxC)
    have hP2 : ¬ ∀ x ∈ centralizerOfSq K (J410 K), x * x = 0 := fun h ↦ hx0ne (h x0 hx0C)
    simp only [not_hasCentralComponent_J410 K, finrank_annihilator_J410 K,
      finrank_squareSubmodule_J410 K, hna, not_hasCentralComponent_quotient_annihilator_J410 K,
      hP1, hP2, ↓reduceIte]; rfl
  · simp only [not_hasCentralComponent_J411 K, finrank_annihilator_J411 K,
      finrank_squareSubmodule_J411 K, ↓reduceIte]; rfl
  · simp only [not_hasCentralComponent_J412 K, finrank_annihilator_J412 K,
      not_forall_sq_eq_zero_imp_mem_annihilator_J412 K, ↓reduceIte]
  · simp only [not_hasCentralComponent_J413 K 1, finrank_annihilator_J413 K 1,
      eq_true (forall_sq_eq_zero_imp_mem_annihilator_J413 K), ↓reduceIte]

/-- Over any field `K` with `Invertible (2 : K)`, the 13 representative algebras
`algClosedDimFourRep K 0`..`12` (`J41 K` through `J413 K 1`) are pairwise non-isomorphic. -/
theorem pairwise_non_equiv_dim_four_algClosed (K : Type u) [Field K] [Invertible (2 : K)] :
    Pairwise fun i j : Fin 13 ↦
      ¬ Nonempty ((algClosedDimFourRep K i).1 ≃ₙₐ[K] (algClosedDimFourRep K j).1) := by
  intro i j hij h
  exact hij ((algClosedFourIndex_rep K i).symm.trans
    ((algClosedFourIndex_congr h).trans (algClosedFourIndex_rep K j)))

end Separations

/-! ### Section 7.4: Classification Over Algebraically Closed Fields (`char ≠ 2`) -/

section Classification

/-- Over an algebraically closed field `K` with `char(K) ≠ 2`, every 4-dimensional nilpotent
commutative Jordan algebra with a nonzero central component is isomorphic to one of `J41 K`,
`J42 K`, `J43 K 1`, or `J44 K`. -/
theorem nonempty_equiv_J41_to_J44_of_hasCentralComponent {K : Type u} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hdim : Module.finrank K J = 4) (hnil : NonAssocAlgebra.IsNilpotent K J)
    (hcc : HasCentralComponent K J) :
    Nonempty (J ≃ₙₐ[K] J41 K) ∨ Nonempty (J ≃ₙₐ[K] J42 K) ∨
      Nonempty (J ≃ₙₐ[K] J43 K 1) ∨ Nonempty (J ≃ₙₐ[K] J44 K) := by
  have : FiniteDimensional K J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨B, _, _, _, _, _, _, hnilB, hBdim, ⟨Φ⟩⟩ := (hasCentralComponent_nilpotent_iff hnil).mp hcc
  rcases classification_dim_three_algClosed (by omega : Module.finrank K B = 3) hnilB with
      ⟨⟨eB⟩⟩ | ⟨⟨eB⟩⟩ | ⟨⟨eB⟩⟩ | ⟨⟨eB⟩⟩
  · exact Or.inl ⟨Φ.trans ((prodAlgCongr eB
      (NonUnitalAlgEquiv.refl K (Abelian K))).trans (j41EquivProdAlg K).symm)⟩
  · exact Or.inr (Or.inl ⟨Φ.trans ((prodAlgCongr eB
      (NonUnitalAlgEquiv.refl K (Abelian K))).trans (j42EquivProdAlg K).symm)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Φ.trans ((prodAlgCongr eB
      (NonUnitalAlgEquiv.refl K (Abelian K))).trans (j43EquivProdAlg K 1).symm)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Φ.trans ((prodAlgCongr eB
      (NonUnitalAlgEquiv.refl K (Abelian K))).trans (j44EquivProdAlg K).symm)⟩))

/-- Over an algebraically closed field `K` with `char(K) ≠ 2`, every 4-dimensional nilpotent
commutative Jordan algebra is isomorphic to one of the 13 models `J41 K`..`J413 K 1`. -/
theorem classification_dim_four_algClosed_models {K : Type u} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hdim : Module.finrank K J = 4) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J41 K) ∨ Nonempty (J ≃ₙₐ[K] J42 K) ∨
      Nonempty (J ≃ₙₐ[K] J43 K 1) ∨ Nonempty (J ≃ₙₐ[K] J44 K) ∨
      Nonempty (J ≃ₙₐ[K] J45 K 1) ∨ Nonempty (J ≃ₙₐ[K] J46 K) ∨
      Nonempty (J ≃ₙₐ[K] J47 K) ∨ Nonempty (J ≃ₙₐ[K] J48 K 1) ∨
      Nonempty (J ≃ₙₐ[K] J49 K) ∨ Nonempty (J ≃ₙₐ[K] J410 K) ∨
      Nonempty (J ≃ₙₐ[K] J411 K) ∨ Nonempty (J ≃ₙₐ[K] J412 K) ∨
      Nonempty (J ≃ₙₐ[K] J413 K 1) := by
  by_cases hcc : HasCentralComponent K J
  · rcases nonempty_equiv_J41_to_J44_of_hasCentralComponent hdim hnil hcc with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (exists_dim4_not_hasCentralComponent_algClosed hdim hnil hcc))))

/-- Over an algebraically closed field `K` with `char(K) ≠ 2`, every 4-dimensional nilpotent
commutative Jordan algebra `J : Type v` is isomorphic to `(algClosedDimFourRep K i).1` for some
`i : Fin 13`. -/
theorem classification_dim_four_algClosed {K : Type u} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hdim : Module.finrank K J = 4) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    ∃ i : Fin 13, Nonempty (J ≃ₙₐ[K] (algClosedDimFourRep K i).1) := by
  rcases classification_dim_four_algClosed_models hdim hnil with
      h | h | h | h | h | h | h | h | h | h | h | h | h <;> first
    | exact ⟨0, h⟩ | exact ⟨1, h⟩ | exact ⟨2, h⟩ | exact ⟨3, h⟩ | exact ⟨4, h⟩
    | exact ⟨5, h⟩ | exact ⟨6, h⟩ | exact ⟨7, h⟩ | exact ⟨8, h⟩ | exact ⟨9, h⟩
    | exact ⟨10, h⟩ | exact ⟨11, h⟩ | exact ⟨12, h⟩

/-- Classification bijection `Quotient (finiteNilpotentJordanSetoid K 4) ≃ Fin 13` for
algebraically closed fields `K` with `char(K) ≠ 2`. -/
noncomputable def quotientFiniteNilpotentJordanFourEquivAlgClosed (K : Type u) [Field K]
    [IsAlgClosed K] [Invertible (2 : K)] :
    Quotient (finiteNilpotentJordanSetoid K 4) ≃ Fin 13 :=
  let inv : Fin 13 → Quotient (finiteNilpotentJordanSetoid K 4) :=
    fun i ↦ ⟦algClosedDimFourRep K i⟧
  { toFun := Quotient.lift algClosedFourIndex fun _ _ h ↦ algClosedFourIndex_congr h
    invFun := inv
    left_inv := fun q ↦ by
      obtain ⟨A, rfl⟩ := Quotient.exists_rep q
      obtain ⟨i, ⟨e⟩⟩ := classification_dim_four_algClosed A.2.2.1 A.2.2.2
      exact quotient_fin4_mk_eq algClosedFourIndex inv e (@algClosedFourIndex_congr K _)
        (algClosedFourIndex_rep K i) rfl
    right_inv := fun i ↦ algClosedFourIndex_rep K i }

/-- Over an algebraically closed field `K` with `char(K) ≠ 2`, there are exactly `13`
isomorphism classes of 4-dimensional nilpotent commutative Jordan algebras. -/
theorem card_quotient_finiteNilpotentJordan_four_algClosed (K : Type u) [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] :
    Nat.card (Quotient (finiteNilpotentJordanSetoid K 4)) = 13 := by
  rw [Nat.card_congr (quotientFiniteNilpotentJordanFourEquivAlgClosed K), Nat.card_fin]

end Classification

/-! ### Section 7.4: Associative Classification Over Algebraically Closed Fields -/

section Associativity

private def assocNineToThirteen : Fin 9 → Fin 13 := ![0, 1, 2, 3, 4, 6, 10, 11, 12]

private def thirteenToAssocNine : Fin 13 → Fin 9 := ![0, 1, 2, 3, 4, 0, 5, 0, 0, 0, 6, 7, 8]

private theorem mul_assoc_out_iff {K : Type u} [Field K] (A : FiniteNilpotentJordan K 4) :
    (∀ x y z : (⟦A⟧ : Quotient (finiteNilpotentJordanSetoid K 4)).out.1,
      (x * y) * z = x * (y * z)) ↔
      (∀ x y z : A.1, (x * y) * z = x * (y * z)) := by
  obtain ⟨e⟩ := (finiteNilpotentJordanSetoid_iff _ _).mp (Quotient.exact (Quotient.out_eq ⟦A⟧))
  exact isAssociative_congr e

private theorem mul_assoc_assocNineToThirteen (K : Type u) [Field K] (j : Fin 9) :
    ∀ x y z : (algClosedDimFourRep K (assocNineToThirteen j)).1, (x * y) * z = x * (y * z) := by
  fin_cases j <;> first
    | exact mul_assoc_J41 | exact mul_assoc_J42 | exact mul_assoc_J43 (1 : K)
    | exact mul_assoc_J44 | exact mul_assoc_J45 (1 : K) | exact mul_assoc_J47
    | exact mul_assoc_J411 | exact mul_assoc_J412 | exact mul_assoc_J413 (1 : K)

/-- Any associative `K`-algebra over a field `K` is non-isomorphic to `J46 K`, `J48 K 1`,
`J49 K`, and `J410 K`. -/
theorem not_equiv_nonAssoc_dim_four_algClosed_of_mul_assoc {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J]
    (hassoc : ∀ x y z : J, (x * y) * z = x * (y * z)) :
    ¬ Nonempty (J ≃ₙₐ[K] J46 K) ∧ ¬ Nonempty (J ≃ₙₐ[K] J48 K 1) ∧
      ¬ Nonempty (J ≃ₙₐ[K] J49 K) ∧ ¬ Nonempty (J ≃ₙₐ[K] J410 K) :=
  ⟨fun ⟨e⟩ ↦ by
     obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J46 K
     exact hne ((isAssociative_congr e).mp hassoc x y z),
   fun ⟨e⟩ ↦ by
     obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J48 K one_ne_zero
     exact hne ((isAssociative_congr e).mp hassoc x y z),
   fun ⟨e⟩ ↦ by
     obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J49 K
     exact hne ((isAssociative_congr e).mp hassoc x y z),
   fun ⟨e⟩ ↦ by
     obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J410 K
     exact hne ((isAssociative_congr e).mp hassoc x y z)⟩

/-- Over an algebraically closed field `K` with `char(K) ≠ 2`, a 4-dimensional nilpotent
commutative Jordan algebra is associative if and only if it is isomorphic to one of the 9 models
`J41 K, J42 K, J43 K 1, J44 K, J45 K 1, J47 K, J411 K, J412 K, J413 K 1` (Section 7.4). -/
theorem isAssociative_dim_four_algClosed_iff {K : Type u} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hdim : Module.finrank K J = 4) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    (∀ x y z : J, (x * y) * z = x * (y * z)) ↔
      Nonempty (J ≃ₙₐ[K] J41 K) ∨ Nonempty (J ≃ₙₐ[K] J42 K) ∨
        Nonempty (J ≃ₙₐ[K] J43 K 1) ∨ Nonempty (J ≃ₙₐ[K] J44 K) ∨
        Nonempty (J ≃ₙₐ[K] J45 K 1) ∨ Nonempty (J ≃ₙₐ[K] J47 K) ∨
        Nonempty (J ≃ₙₐ[K] J411 K) ∨ Nonempty (J ≃ₙₐ[K] J412 K) ∨
        Nonempty (J ≃ₙₐ[K] J413 K 1) := by
  constructor
  · intro hassoc
    obtain ⟨h46, h48, h49, h410⟩ :=
      not_equiv_nonAssoc_dim_four_algClosed_of_mul_assoc (K := K) hassoc
    rcases classification_dim_four_algClosed_models hdim hnil with
      h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact False.elim (h46 h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact False.elim (h48 h)
    · exact False.elim (h49 h)
    · exact False.elim (h410 h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
  · rintro (h | h | h | h | h | h | h | h | h) <;> obtain ⟨e⟩ := h
    · exact mul_assoc_of_equiv e mul_assoc_J41
    · exact mul_assoc_of_equiv e mul_assoc_J42
    · exact mul_assoc_of_equiv e (mul_assoc_J43 (1 : K))
    · exact mul_assoc_of_equiv e mul_assoc_J44
    · exact mul_assoc_of_equiv e (mul_assoc_J45 (1 : K))
    · exact mul_assoc_of_equiv e mul_assoc_J47
    · exact mul_assoc_of_equiv e mul_assoc_J411
    · exact mul_assoc_of_equiv e mul_assoc_J412
    · exact mul_assoc_of_equiv e (mul_assoc_J413 (1 : K))

/-- Index-set form of `isAssociative_dim_four_algClosed_iff`: a 4-dimensional nilpotent commutative
Jordan `K`-algebra is associative iff it is isomorphic to `(algClosedDimFourRep K i).1` for some
`i ∈ ({0, 1, 2, 3, 4, 6, 10, 11, 12} : Finset (Fin 13))`. -/
theorem isAssociative_dim_four_algClosed_fin13_iff {K : Type u} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hdim : Module.finrank K J = 4) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    (∀ x y z : J, (x * y) * z = x * (y * z)) ↔
      ∃ i ∈ ({0, 1, 2, 3, 4, 6, 10, 11, 12} : Finset (Fin 13)),
        Nonempty (J ≃ₙₐ[K] (algClosedDimFourRep K i).1) := by
  rw [isAssociative_dim_four_algClosed_iff hdim hnil]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨10, by decide, h⟩
    · exact ⟨11, by decide, h⟩
    · exact ⟨12, by decide, h⟩
  · rintro ⟨i, hi, h⟩
    fin_cases i <;> dsimp [algClosedDimFourRep, mkObj4] at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact absurd hi (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- Every 4-dimensional commutative nilpotent associative algebra over an algebraically closed field
`K` with `char(K) ≠ 2` is isomorphic to one of the 9 models `J41 K, J42 K, J43 K 1, J44 K,
J45 K 1, J47 K, J411 K, J412 K, J413 K 1` (Section 7.4, associative classification). -/
theorem classification_dim_four_assoc_algClosed {K : Type u} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {J : Type v} [NonUnitalCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J]
    (hdim : Module.finrank K J = 4) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J41 K) ∨ Nonempty (J ≃ₙₐ[K] J42 K) ∨
      Nonempty (J ≃ₙₐ[K] J43 K 1) ∨ Nonempty (J ≃ₙₐ[K] J44 K) ∨
      Nonempty (J ≃ₙₐ[K] J45 K 1) ∨ Nonempty (J ≃ₙₐ[K] J47 K) ∨
      Nonempty (J ≃ₙₐ[K] J411 K) ∨ Nonempty (J ≃ₙₐ[K] J412 K) ∨
      Nonempty (J ≃ₙₐ[K] J413 K 1) :=
  (isAssociative_dim_four_algClosed_iff hdim hnil).mp mul_assoc

/-- Classification bijection from associative 4-dimensional nilpotent commutative Jordan
isomorphism classes to `Fin 9` over an algebraically closed field `K` with `char(K) ≠ 2`
(Section 7.4, associative classification). -/
noncomputable def quotientFiniteNilpotentAssocFourEquivAlgClosed (K : Type u) [Field K]
    [IsAlgClosed K] [Invertible (2 : K)] :
    { c : Quotient (finiteNilpotentJordanSetoid K 4) //
      ∀ x y z : c.out.1, (x * y) * z = x * (y * z) } ≃ Fin 9 where
  toFun c := thirteenToAssocNine (quotientFiniteNilpotentJordanFourEquivAlgClosed K c.1)
  invFun j := ⟨⟦algClosedDimFourRep K (assocNineToThirteen j)⟧,
    (mul_assoc_out_iff _).mpr (mul_assoc_assocNineToThirteen K j)⟩
  left_inv c := by
    rcases c with ⟨c, hc⟩
    apply Subtype.ext
    change ⟦algClosedDimFourRep K
      (assocNineToThirteen (thirteenToAssocNine
        (quotientFiniteNilpotentJordanFourEquivAlgClosed K c)))⟧ = c
    obtain ⟨i, hi⟩ : ∃ i : Fin 13,
        quotientFiniteNilpotentJordanFourEquivAlgClosed K c = i := ⟨_, rfl⟩
    have hc_eq : c = ⟦algClosedDimFourRep K i⟧ := by
      have hs := (quotientFiniteNilpotentJordanFourEquivAlgClosed K).symm_apply_apply c
      rw [hi] at hs; exact hs.symm
    have hassoc : ∀ x y z : (algClosedDimFourRep K i).1, (x * y) * z = x * (y * z) := by
      rw [hc_eq] at hc; exact (mul_assoc_out_iff _).mp hc
    rw [hi]
    fin_cases i <;> first
      | exact hc_eq.symm
      | exact False.elim (by
          obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J46 K; exact hne (hassoc x y z))
      | exact False.elim (by
          obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J48 K one_ne_zero; exact hne (hassoc x y z))
      | exact False.elim (by
          obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J49 K; exact hne (hassoc x y z))
      | exact False.elim (by
          obtain ⟨x, y, z, hne⟩ := exists_not_mul_assoc_J410 K; exact hne (hassoc x y z))
  right_inv j := by
    change thirteenToAssocNine (quotientFiniteNilpotentJordanFourEquivAlgClosed K
      ⟦algClosedDimFourRep K (assocNineToThirteen j)⟧) = j
    have he : quotientFiniteNilpotentJordanFourEquivAlgClosed K
        ⟦algClosedDimFourRep K (assocNineToThirteen j)⟧ = assocNineToThirteen j :=
      ((quotientFiniteNilpotentJordanFourEquivAlgClosed K).eq_symm_apply).mp rfl
    rw [he]
    fin_cases j <;> rfl

/-- Over an algebraically closed field `K` with `char(K) ≠ 2`, there are exactly `9` isomorphism
classes of 4-dimensional commutative nilpotent associative algebras (Section 7.4). -/
theorem card_quotient_finiteNilpotentAssoc_four_algClosed (K : Type u) [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] :
    Nat.card { c : Quotient (finiteNilpotentJordanSetoid K 4) //
      ∀ x y z : c.out.1, (x * y) * z = x * (y * z) } = 9 := by
  rw [Nat.card_congr (quotientFiniteNilpotentAssocFourEquivAlgClosed K), Nat.card_fin]

end Associativity

end Papers.arxiv_1301_6349
