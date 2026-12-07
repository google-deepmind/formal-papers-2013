module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v4,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_1301_6349.DimThreeClassification

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dimension-3 Nilpotent Jordan Algebras: Char 2, Finite Fields, Rationals, and Errata

Part 2 of Section 7.3 (`arXiv:1301.6349v4`): repaired characteristic-2 classification, Erratum
for `RatFunc (ZMod 2)`, Erratum for finite fields (`ZMod 5` and `ZMod 2`) and the sharp 5-class
theorem for arbitrary finite fields, and infinitely many isomorphism classes over `ℚ`.

## Main declarations

- `not_equiv_J33Alt_J33_char_two`, `classification_dim_three_char_two_of_forall_isSquare`,
  `quotientFiniteNilpotentJordanThreeEquivCharTwo`,
  `card_quotient_finiteNilpotentJordan_three_char_two_of_forall_isSquare`
- `not_isSquare_ratFunc_X_zmod_two`, `not_equiv_J33_one_of_not_isSquare_char_two`,
  `erratum_char_two_ratFunc_counterexample`, `erratum_char_two_six_classes_ratFunc`
- `equiv_J33_zmod5_one_neg_one`, `j33Mul_zmod2_one_eq_neg_one`, `equiv_J33_zmod2_one_neg_one`,
  `exists_nonsquare_unit_finite_of_invertible_two`, `not_equiv_J33_one_of_not_isSquare`,
  `classification_dim_three_finite_of_invertible_two`, `finiteOddNonSquare`,
  `quotientFiniteNilpotentJordanThreeEquivFiniteOdd`,
  `card_quotient_finiteNilpotentJordan_three_of_invertible_two`,
  `card_quotient_finiteNilpotentJordan_three_of_finite`
- `not_equiv_J33_rat_primes`, `injective_j33_prime_rat`,
  `infinite_quotient_finiteNilpotentJordan_three_rat`

## Source correspondence

`main.tex` (`arXiv:1301.6349v4`, Section 7.3, char-2, finite-field,
and rational classifications).

## Formalization Notes

1. Section 7.3 claims `5` isomorphism classes for every field `K` of characteristic `2`; this
   requires `∀ x : K, IsSquare x` and fails for `J33 (RatFunc (ZMod 2)) RatFunc.X`.
2. Section 7.3 claims `Kˣ / (Kˣ)^2 = {±1}` over finite fields; `J33 K 1 ≃ₙₐ[K] J33 K (-1)` over
   `ZMod 5` and `ZMod 2`, so odd finite fields require a non-square unit `ε : Kˣ` (`J33 K ε`) and
   characteristic `2` uses `J33Alt K`, preserving total cardinality `5`.
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg)
open NonAssocAlgebra (annihilator squareSubmodule)

universe u v

section Helpers
private theorem bilinAlg_ext_fin3 {K : Type u} [CommRing K]
    {μ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K)} {x y : BilinAlg μ}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) (h2 : x.val 2 = y.val 2) : x = y :=
  BilinAlg.ext (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2])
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
private noncomputable def fin5ClassificationEquiv {K : Type u} [Field K]
    (idx : FiniteNilpotentJordan K 3 → Fin 5)
    (hcongr : ∀ {X Y : FiniteNilpotentJordan K 3}, Nonempty (X.1 ≃ₙₐ[K] Y.1) → idx X = idx Y)
    (B : Fin 5 → FiniteNilpotentJordan K 3)
    (hvals : idx (B 0) = 0 ∧ idx (B 1) = 1 ∧ idx (B 2) = 2 ∧ idx (B 3) = 3 ∧ idx (B 4) = 4)
    (hclass : ∀ A : FiniteNilpotentJordan K 3, Nonempty (A.1 ≃ₙₐ[K] (B 0).1) ∨
      Nonempty (A.1 ≃ₙₐ[K] (B 1).1) ∨ Nonempty (A.1 ≃ₙₐ[K] (B 2).1) ∨
      Nonempty (A.1 ≃ₙₐ[K] (B 3).1) ∨ Nonempty (A.1 ≃ₙₐ[K] (B 4).1)) :
    Quotient (finiteNilpotentJordanSetoid K 3) ≃ Fin 5 where
  toFun := Quotient.lift idx fun _ _ h ↦ hcongr ((finiteNilpotentJordanSetoid_iff _ _).mp h)
  invFun i := ⟦B i⟧
  left_inv q := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep q
    change ⟦B (idx A)⟧ = ⟦A⟧
    rcases hclass A with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;> first
      | (rw [hcongr ⟨e⟩, hvals.1]
         exact Quotient.sound ((finiteNilpotentJordanSetoid_iff _ _).mpr ⟨e.symm⟩))
      | (rw [hcongr ⟨e⟩, hvals.2.1]
         exact Quotient.sound ((finiteNilpotentJordanSetoid_iff _ _).mpr ⟨e.symm⟩))
      | (rw [hcongr ⟨e⟩, hvals.2.2.1]
         exact Quotient.sound ((finiteNilpotentJordanSetoid_iff _ _).mpr ⟨e.symm⟩))
      | (rw [hcongr ⟨e⟩, hvals.2.2.2.1]
         exact Quotient.sound ((finiteNilpotentJordanSetoid_iff _ _).mpr ⟨e.symm⟩))
      | (rw [hcongr ⟨e⟩, hvals.2.2.2.2]
         exact Quotient.sound ((finiteNilpotentJordanSetoid_iff _ _).mpr ⟨e.symm⟩))
  right_inv i := by
    fin_cases i <;> [exact hvals.1; exact hvals.2.1; exact hvals.2.2.1;
      exact hvals.2.2.2.1; exact hvals.2.2.2.2]
private theorem mul_self_eq_zero_iff_congr {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [NonUnitalNonAssocCommRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) : (∀ x : A, x * x = 0) ↔ (∀ y : B, y * y = 0) :=
  ⟨fun h y ↦ by simpa using congrArg e (h (e.symm y)),
   fun h x ↦ by simpa using congrArg e.symm (h (e x))⟩
private theorem j33Alt_mul_self_eq_zero {K : Type u} [Field K] [CharP K 2] (x : J33Alt K) :
    x * x = 0 :=
  bilinAlg_ext_fin3 (by simp) (by simp) (by
    simp only [BilinAlg.mul_val, j33AltMul_apply_2, BilinAlg.zero_val, Pi.zero_apply]
    rw [show x.val 0 * x.val 1 + x.val 1 * x.val 0 = (2 : K) * (x.val 0 * x.val 1) by ring,
      CharTwo.two_eq_zero, zero_mul])
private theorem j33_e0_mul_e0_ne_zero {K : Type u} [Field K] (α : K) :
    j33Basis K α 0 * j33Basis K α 0 ≠ 0 := by
  intro h; simpa using congrArg (fun u : J33 K α ↦ u.val 2) h
private theorem j33_one_e0_add_e1_mul_self {K : Type u} [Field K] [CharP K 2] :
    (j33Basis K 1 0 + j33Basis K 1 1) * (j33Basis K 1 0 + j33Basis K 1 1) = 0 :=
  bilinAlg_ext_fin3 (by simp) (by simp) (by
    have hv0 : (j33Basis K 1 0 + j33Basis K 1 1).val 0 = 1 := by simp
    have hv1 : (j33Basis K 1 0 + j33Basis K 1 1).val 1 = 1 := by simp
    simp only [BilinAlg.mul_val, j33Mul_apply_2, hv0, hv1, BilinAlg.zero_val, Pi.zero_apply]
    rw [one_mul, mul_one, one_add_one_eq_two, CharTwo.two_eq_zero])
private theorem j31Obj_ann (K : Type u) [Field K] :
    Module.finrank K (annihilator K (j31Obj K).1) = 3 :=
  (finrank_annihilator_congr (j31ObjEquiv K)).trans (finrank_annihilator_J31 K)
private theorem j32Obj_ann (K : Type u) [Field K] :
    Module.finrank K (annihilator K (j32Obj K).1) = 2 :=
  (finrank_annihilator_congr (j32ObjEquiv K)).trans (finrank_annihilator_J32 K)
private theorem j33Obj_ann (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    Module.finrank K (annihilator K (j33Obj K α).1) = 1 :=
  (finrank_annihilator_congr (j33ObjEquiv K α)).trans (finrank_annihilator_J33 K hα)
private theorem j33Obj_sq (K : Type u) [Field K] (α : K) :
    Module.finrank K (squareSubmodule K (j33Obj K α).1) = 1 :=
  (finrank_squareSubmodule_congr (j33ObjEquiv K α)).trans (finrank_squareSubmodule_J33 K α)
private theorem j33AltObj_ann (K : Type u) [Field K] :
    Module.finrank K (annihilator K (j33AltObj K).1) = 1 :=
  (finrank_annihilator_congr (j33AltObjEquiv K)).trans (finrank_annihilator_J33Alt K)
private theorem j33AltObj_sq (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (j33AltObj K).1) = 1 :=
  (finrank_squareSubmodule_congr (j33AltObjEquiv K)).trans (finrank_squareSubmodule_J33Alt K)
private theorem j34Obj_ann (K : Type u) [Field K] :
    Module.finrank K (annihilator K (j34Obj K).1) = 1 :=
  (finrank_annihilator_congr (j34ObjEquiv K)).trans (finrank_annihilator_J34 K)
private theorem j34Obj_sq (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (j34Obj K).1) = 2 :=
  (finrank_squareSubmodule_congr (j34ObjEquiv K)).trans
    (finrank_squareSubmodule_J34 K)
end Helpers

/-! ### Characteristic 2 Repaired Classification -/

section CharTwoDimThree

/-- In characteristic `2`, `J33Alt K` and `J33 K α` are never isomorphic. -/
theorem not_equiv_J33Alt_J33_char_two (K : Type u) [Field K] [CharP K 2] (α : K) :
    ¬ Nonempty (J33Alt K ≃ₙₐ[K] J33 K α) :=
  not_equiv_J33Alt_J33_of_char_two (CharP.cast_eq_zero K 2) α

/-- Over any field `K` in which every element is a square (in particular, any perfect field of
characteristic `2`), every 3-dimensional nilpotent commutative Jordan `K`-algebra is isomorphic to
one of `J31 K`, `J32 K`, `J33Alt K`, `J33 K 1`, or `J34 K` (Section 7.3, char-2 theorem). -/
theorem classification_dim_three_char_two_of_forall_isSquare {K : Type u} [Field K]
    (hsq : ∀ x : K, IsSquare x) {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hdim : Module.finrank K J = 3) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J31 K) ∨ Nonempty (J ≃ₙₐ[K] J32 K) ∨
      Nonempty (J ≃ₙₐ[K] J33Alt K) ∨ Nonempty (J ≃ₙₐ[K] J33 K 1) ∨
      Nonempty (J ≃ₙₐ[K] J34 K) := by
  by_cases hcc : HasCentralComponent K J
  · exact (nonempty_equiv_J31_or_J32_of_hasCentralComponent hdim hnil hcc).imp id Or.inl
  · rcases equiv_J33_or_J33Alt_or_J34_of_not_hasCentralComponent hdim hnil hcc with
        ⟨α, hα, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | h4
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨e.trans (equiv_J33_one_of_isSquare hα (hsq α)).some⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨e⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

private noncomputable def charTwoThreeIndex {K : Type u} [Field K]
    (A : FiniteNilpotentJordan K 3) : Fin 5 :=
  let _ := Classical.propDecidable
  if Module.finrank K (annihilator K A.1) = 3 then 0
  else if Module.finrank K (annihilator K A.1) = 2 then 1
  else if Module.finrank K (squareSubmodule K A.1) = 2 then 4
  else if ∀ x : A.1, x * x = 0 then 2 else 3
private theorem charTwoThreeIndex_congr {K : Type u} [Field K] {A B : FiniteNilpotentJordan K 3}
    (h : Nonempty (A.1 ≃ₙₐ[K] B.1)) : charTwoThreeIndex A = charTwoThreeIndex B := by
  obtain ⟨e⟩ := h; dsimp [charTwoThreeIndex]
  rw [finrank_annihilator_congr e, finrank_squareSubmodule_congr e,
    propext (mul_self_eq_zero_iff_congr e)]
private theorem charTwoThreeIndex_vals (K : Type u) [Field K] [CharP K 2] :
    charTwoThreeIndex (j31Obj K) = 0 ∧ charTwoThreeIndex (j32Obj K) = 1 ∧
      charTwoThreeIndex (j33AltObj K) = 2 ∧ charTwoThreeIndex (j33Obj K 1) = 3 ∧
      charTwoThreeIndex (j34Obj K) = 4 := by
  have hm3 : ∀ x : (j33AltObj K).1, x * x = 0 :=
    (mul_self_eq_zero_iff_congr (j33AltObjEquiv K)).mpr j33Alt_mul_self_eq_zero
  have hm4 : ¬ ∀ x : (j33Obj K 1).1, x * x = 0 := fun h ↦
    j33_e0_mul_e0_ne_zero 1 ((mul_self_eq_zero_iff_congr (j33ObjEquiv K 1)).mp h _)
  dsimp [charTwoThreeIndex]
  simp [j31Obj_ann, j32Obj_ann, j33AltObj_ann, j33AltObj_sq, hm3,
    j33Obj_ann K one_ne_zero, j33Obj_sq, hm4, j34Obj_ann, j34Obj_sq]

/-- Classification bijection `Quotient (finiteNilpotentJordanSetoid K 3) ≃ Fin 5` for
characteristic-2 fields `K` in which every element is a square (Section 7.3, char-2 theorem). -/
noncomputable def quotientFiniteNilpotentJordanThreeEquivCharTwo (K : Type u) [Field K]
    [CharP K 2] (hsq : ∀ x : K, IsSquare x) :
    Quotient (finiteNilpotentJordanSetoid K 3) ≃ Fin 5 :=
  fin5ClassificationEquiv charTwoThreeIndex (@charTwoThreeIndex_congr K _)
    ![j31Obj K, j32Obj K, j33AltObj K, j33Obj K 1, j34Obj K] (charTwoThreeIndex_vals K)
    fun A ↦ classification_dim_three_char_two_of_forall_isSquare hsq A.2.2.1 A.2.2.2

/-- Over any field `K` of characteristic `2` in which every element is a square, there are
exactly `5` isomorphism classes of 3-dimensional nilpotent commutative Jordan algebras
(Section 7.3, char-2 theorem). -/
theorem card_quotient_finiteNilpotentJordan_three_char_two_of_forall_isSquare
    (K : Type u) [Field K] [CharP K 2] (hsq : ∀ x : K, IsSquare x) :
    Nat.card (Quotient (finiteNilpotentJordanSetoid K 3)) = 5 := by
  rw [Nat.card_congr (quotientFiniteNilpotentJordanThreeEquivCharTwo K hsq), Nat.card_fin]

end CharTwoDimThree

/-! ### Erratum #4 Counterexample: `RatFunc (ZMod 2)` -/

section ErratumCharTwoRatFunc

/-- The indeterminate `RatFunc.X` is not a square in `RatFunc (ZMod 2)`. -/
theorem not_isSquare_ratFunc_X_zmod_two : ¬ IsSquare (RatFunc.X : RatFunc (ZMod 2)) := by
  rintro ⟨f, hf⟩
  have hq0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have halg : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Polynomial.X * f.denom ^ 2) =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (f.num ^ 2) := by
    rw [map_mul, map_pow, RatFunc.algebraMap_X, hf, map_pow]
    calc (f * f) * (algebraMap _ _ f.denom) ^ 2
        = (f * algebraMap _ _ f.denom) ^ 2 := by ring
      _ = (algebraMap _ _ f.num) ^ 2 := by
          nth_rw 1 [← RatFunc.num_div_denom f]
          rw [div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero hq0)]
  have hdeg := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective (ZMod 2) halg)
  rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq0), Polynomial.natDegree_X,
    Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
  omega

private theorem j33_mul_self_eq_zero_mem_annihilator_of_not_isSquare_char_two
    {K : Type u} [Field K] [CharP K 2] {α : K} (hα : ¬ IsSquare α) (x : J33 K α)
    (hx : x * x = 0) : x ∈ annihilator K (J33 K α) := by
  have hα0 : α ≠ 0 := fun h0 ↦ hα (h0 ▸ ⟨0, (mul_zero 0).symm⟩)
  have hxsq : x.val 0 * x.val 0 + α * (x.val 1 * x.val 1) = 0 := by
    simpa using congrArg (fun u : J33 K α ↦ u.val 2) hx
  have hx1 : x.val 1 = 0 := by
    by_contra hx1ne; apply hα; refine ⟨x.val 0 / x.val 1, ?_⟩
    have heq : x.val 0 * x.val 0 = α * (x.val 1 * x.val 1) := CharTwo.add_eq_zero.mp hxsq
    calc α = (α * (x.val 1 * x.val 1)) / (x.val 1 * x.val 1) := by
          rw [mul_div_cancel_right₀ _ (mul_ne_zero hx1ne hx1ne)]
      _ = (x.val 0 * x.val 0) / (x.val 1 * x.val 1) := by rw [← heq]
      _ = (x.val 0 / x.val 1) * (x.val 0 / x.val 1) := by ring
  have hx0 : x.val 0 = 0 := mul_self_eq_zero.mp (by simpa [hx1] using hxsq)
  rw [annihilator_J33 K hα0, Submodule.mem_span_singleton]
  exact ⟨x.val 2, bilinAlg_ext_fin3 (by simp [hx0]) (by simp [hx1]) (by simp)⟩

/-- Over a characteristic-2 field `K`, if `α : K` is not a square then `J33 K α` is not
isomorphic to `J33 K 1`: every square-zero element of `J33 K α` is central, whereas
`e₀ + e₁ ∈ J33 K 1` is square-zero and non-central. -/
theorem not_equiv_J33_one_of_not_isSquare_char_two {K : Type u} [Field K] [CharP K 2]
    {α : K} (hα : ¬ IsSquare α) : ¬ Nonempty (J33 K α ≃ₙₐ[K] J33 K 1) := by
  rintro ⟨Φ⟩
  let w : J33 K 1 := j33Basis K 1 0 + j33Basis K 1 1
  have hx2 : Φ.symm w * Φ.symm w = 0 := by
    rw [← map_mul Φ.symm, j33_one_e0_add_e1_mul_self, map_zero]
  have hxann : Φ.symm w ∈ annihilator K (J33 K α) :=
    j33_mul_self_eq_zero_mem_annihilator_of_not_isSquare_char_two hα (Φ.symm w) hx2
  have hmul : Φ.symm w * Φ.symm (j33Basis K 1 0) = 0 :=
    (NonAssocAlgebra.mem_annihilator_iff.mp hxann _).1
  have hw0 : w * j33Basis K 1 0 = 0 := by
    calc w * j33Basis K 1 0 = Φ (Φ.symm w) * Φ (Φ.symm (j33Basis K 1 0)) := by simp
      _ = Φ (Φ.symm w * Φ.symm (j33Basis K 1 0)) := (map_mul Φ _ _).symm
      _ = 0 := by rw [hmul, map_zero]
  simpa [w] using congrArg (fun u : J33 K 1 ↦ u.val 2) hw0

/-- Erratum #4 counterexample (Section 7.3, characteristic 2): `RatFunc (ZMod 2)` has
characteristic `2`, and `J33 (RatFunc (ZMod 2)) RatFunc.X` is a 3-dimensional nilpotent commutative
Jordan algebra not isomorphic to any of `J31`, `J32`, `J33Alt`, `J33 _ 1`, or `J34`. -/
theorem erratum_char_two_ratFunc_counterexample :
    Module.finrank (RatFunc (ZMod 2)) (J33 (RatFunc (ZMod 2)) RatFunc.X) = 3 ∧
      NonAssocAlgebra.IsNilpotent (RatFunc (ZMod 2)) (J33 (RatFunc (ZMod 2)) RatFunc.X) ∧
      ¬ Nonempty
        (J33 (RatFunc (ZMod 2)) RatFunc.X ≃ₙₐ[RatFunc (ZMod 2)] J31 (RatFunc (ZMod 2))) ∧
      ¬ Nonempty
        (J33 (RatFunc (ZMod 2)) RatFunc.X ≃ₙₐ[RatFunc (ZMod 2)] J32 (RatFunc (ZMod 2))) ∧
      ¬ Nonempty
        (J33 (RatFunc (ZMod 2)) RatFunc.X ≃ₙₐ[RatFunc (ZMod 2)] J33Alt (RatFunc (ZMod 2))) ∧
      ¬ Nonempty
        (J33 (RatFunc (ZMod 2)) RatFunc.X ≃ₙₐ[RatFunc (ZMod 2)] J33 (RatFunc (ZMod 2)) 1) ∧
      ¬ Nonempty
        (J33 (RatFunc (ZMod 2)) RatFunc.X ≃ₙₐ[RatFunc (ZMod 2)] J34 (RatFunc (ZMod 2))) := by
  refine ⟨finrank_J33 _ _, isNilpotent_J33 _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨e⟩; exact not_equiv_J31_J33 (RatFunc (ZMod 2)) RatFunc.X_ne_zero ⟨e.symm⟩
  · rintro ⟨e⟩; exact not_equiv_J32_J33 (RatFunc (ZMod 2)) RatFunc.X_ne_zero ⟨e.symm⟩
  · rintro ⟨e⟩; exact not_equiv_J33Alt_J33_char_two (RatFunc (ZMod 2)) RatFunc.X ⟨e.symm⟩
  · exact not_equiv_J33_one_of_not_isSquare_char_two not_isSquare_ratFunc_X_zmod_two
  · exact not_equiv_J33_J34 (RatFunc (ZMod 2)) RatFunc.X

private noncomputable def erratumSixIndex
    (A : FiniteNilpotentJordan (RatFunc (ZMod 2)) 3) : Fin 6 :=
  let _ := Classical.propDecidable
  if Module.finrank (RatFunc (ZMod 2)) (annihilator (RatFunc (ZMod 2)) A.1) = 3 then 0
  else if Module.finrank (RatFunc (ZMod 2)) (annihilator (RatFunc (ZMod 2)) A.1) = 2 then 1
  else if Module.finrank (RatFunc (ZMod 2)) (squareSubmodule (RatFunc (ZMod 2)) A.1) = 2 then 4
  else if ∀ x : A.1, x * x = 0 then 2
  else if ∀ x : A.1, x * x = 0 → x ∈ annihilator (RatFunc (ZMod 2)) A.1 then 5
  else 3
private theorem erratumSixIndex_congr {A B : FiniteNilpotentJordan (RatFunc (ZMod 2)) 3}
    (h : Nonempty (A.1 ≃ₙₐ[RatFunc (ZMod 2)] B.1)) :
    erratumSixIndex A = erratumSixIndex B := by
  obtain ⟨e⟩ := h
  have hmap : ∀ y : B.1, y ∈ annihilator (RatFunc (ZMod 2)) B.1 ↔
      e.symm y ∈ annihilator (RatFunc (ZMod 2)) A.1 := fun y ↦ by
    rw [← NonAssocAlgebra.annihilator_map e]; simp
  have hann : (∀ x : A.1, x * x = 0 → x ∈ annihilator (RatFunc (ZMod 2)) A.1) ↔
      (∀ y : B.1, y * y = 0 → y ∈ annihilator (RatFunc (ZMod 2)) B.1) :=
    ⟨fun hA y hy ↦ (hmap y).mpr (hA _ (by simp [← map_mul e.symm, hy])),
      fun hB x hx ↦ by simpa using (hmap (e x)).mp (hB _ (by simp [← map_mul e, hx]))⟩
  dsimp [erratumSixIndex]
  rw [finrank_annihilator_congr e, finrank_squareSubmodule_congr e,
    propext (mul_self_eq_zero_iff_congr e), propext hann]
private theorem erratumSixIndex_vals :
    erratumSixIndex (j31Obj (RatFunc (ZMod 2))) = 0 ∧
      erratumSixIndex (j32Obj (RatFunc (ZMod 2))) = 1 ∧
      erratumSixIndex (j33AltObj (RatFunc (ZMod 2))) = 2 ∧
      erratumSixIndex (j33Obj (RatFunc (ZMod 2)) 1) = 3 ∧
      erratumSixIndex (j34Obj (RatFunc (ZMod 2))) = 4 ∧
      erratumSixIndex (j33Obj (RatFunc (ZMod 2)) RatFunc.X) = 5 := by
  let e4 := j33ObjEquiv (RatFunc (ZMod 2)) 1
  let e6 := j33ObjEquiv (RatFunc (ZMod 2)) RatFunc.X
  have hm3 : ∀ x : (j33AltObj (RatFunc (ZMod 2))).1, x * x = 0 :=
    (mul_self_eq_zero_iff_congr (j33AltObjEquiv _)).mpr j33Alt_mul_self_eq_zero
  have hm4 : ¬ ∀ x : (j33Obj (RatFunc (ZMod 2)) 1).1, x * x = 0 :=
    fun h ↦ j33_e0_mul_e0_ne_zero 1 ((mul_self_eq_zero_iff_congr e4).mp h _)
  have hm4a : ¬ ∀ x : (j33Obj (RatFunc (ZMod 2)) 1).1,
      x * x = 0 → x ∈ annihilator (RatFunc (ZMod 2)) (j33Obj (RatFunc (ZMod 2)) 1).1 := by
    intro h; let w : J33 (RatFunc (ZMod 2)) 1 := j33Basis _ 1 0 + j33Basis _ 1 1
    have hmem := h (e4.symm w) (by rw [← map_mul e4.symm, j33_one_e0_add_e1_mul_self, map_zero])
    have hwann : w ∈ annihilator (RatFunc (ZMod 2)) (J33 (RatFunc (ZMod 2)) 1) := by
      rw [← NonAssocAlgebra.annihilator_map e4]; exact ⟨e4.symm w, hmem, by simp⟩
    have hmul := (NonAssocAlgebra.mem_annihilator_iff.mp hwann (j33Basis _ 1 0)).1
    simpa [w] using congrArg (fun u : J33 (RatFunc (ZMod 2)) 1 ↦ u.val 2) hmul
  have hm6 : ¬ ∀ x : (j33Obj (RatFunc (ZMod 2)) RatFunc.X).1, x * x = 0 :=
    fun h ↦ j33_e0_mul_e0_ne_zero RatFunc.X ((mul_self_eq_zero_iff_congr e6).mp h _)
  have hm6a : ∀ x : (j33Obj (RatFunc (ZMod 2)) RatFunc.X).1, x * x = 0 →
      x ∈ annihilator (RatFunc (ZMod 2)) (j33Obj (RatFunc (ZMod 2)) RatFunc.X).1 := by
    intro x hx
    have hmem := j33_mul_self_eq_zero_mem_annihilator_of_not_isSquare_char_two
      not_isSquare_ratFunc_X_zmod_two (e6 x) (by simp [← map_mul e6, hx])
    rw [← NonAssocAlgebra.annihilator_map e6] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem; exact (e6.injective hyx) ▸ hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [erratumSixIndex]
  · rw [j31Obj_ann]; split_ifs <;> omega
  · rw [j32Obj_ann]; split_ifs <;> first | rfl | omega
  · rw [j33AltObj_ann, j33AltObj_sq]; split_ifs <;> first | rfl | omega
  · rw [j33Obj_ann _ one_ne_zero, j33Obj_sq]; split_ifs <;> first | rfl | omega
  · rw [j34Obj_ann, j34Obj_sq]; split_ifs <;> first | rfl | omega
  · rw [j33Obj_ann _ RatFunc.X_ne_zero, j33Obj_sq]; split_ifs <;> first | rfl | omega

/-- Over `RatFunc (ZMod 2)`, the six algebras `J31`, `J32`, `J33Alt`, `J33 _ 1`, `J34`, and
`J33 _ RatFunc.X` represent six distinct isomorphism classes in
`Quotient (finiteNilpotentJordanSetoid (RatFunc (ZMod 2)) 3)`. -/
theorem erratum_char_two_six_classes_ratFunc :
    Function.Injective
      (![⟦j31Obj (RatFunc (ZMod 2))⟧, ⟦j32Obj (RatFunc (ZMod 2))⟧,
          ⟦j33AltObj (RatFunc (ZMod 2))⟧, ⟦j33Obj (RatFunc (ZMod 2)) 1⟧,
          ⟦j34Obj (RatFunc (ZMod 2))⟧, ⟦j33Obj (RatFunc (ZMod 2)) RatFunc.X⟧] :
        Fin 6 → Quotient (finiteNilpotentJordanSetoid (RatFunc (ZMod 2)) 3)) := by
  let g : Quotient (finiteNilpotentJordanSetoid (RatFunc (ZMod 2)) 3) → Fin 6 :=
    Quotient.lift erratumSixIndex fun _ _ h ↦ erratumSixIndex_congr h
  refine Function.HasLeftInverse.injective ⟨g, fun k ↦ ?_⟩
  have hv := erratumSixIndex_vals
  fin_cases k <;> simp [g, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]

end ErratumCharTwoRatFunc

/-! ### Erratum #3 (`ZMod 5` and `ZMod 2`) and Finite-Field Classification (Section 7.3) -/

section FiniteFieldDimThree

/-- Over `ZMod 5`, `J33 (ZMod 5) 1` and `J33 (ZMod 5) (-1)` are isomorphic (`2^2 = -1`). -/
theorem equiv_J33_zmod5_one_neg_one :
    Nonempty (J33 (ZMod 5) 1 ≃ₙₐ[ZMod 5] J33 (ZMod 5) (-1)) :=
  nonempty_equiv_J33_of_eq_sq_mul (u := ⟨2, 3, by decide, by decide⟩) (by decide)

/-- Over `ZMod 2`, `j33Mul (ZMod 2) 1 = j33Mul (ZMod 2) (-1)` because `1 = -1`. -/
theorem j33Mul_zmod2_one_eq_neg_one : j33Mul (ZMod 2) 1 = j33Mul (ZMod 2) (-1) :=
  congrArg (j33Mul (ZMod 2)) (by decide : (1 : ZMod 2) = -1)

/-- Over `ZMod 2`, `J33 (ZMod 2) 1` and `J33 (ZMod 2) (-1)` are isomorphic. -/
theorem equiv_J33_zmod2_one_neg_one :
    Nonempty (J33 (ZMod 2) 1 ≃ₙₐ[ZMod 2] J33 (ZMod 2) (-1)) :=
  nonempty_equiv_J33_of_eq_sq_mul (u := (1 : (ZMod 2)ˣ)) (by decide)

private theorem char_ne_two_of_invertible_two (K : Type u) [Field K] [Invertible (2 : K)] :
    ringChar K ≠ 2 := fun h ↦ by
  have _ : CharP K 2 := ringChar.of_eq h
  exact zero_ne_one ((zero_mul _).symm.trans
    ((congrArg (· * ⅟(2 : K)) (CharP.cast_eq_zero K 2).symm).trans (mul_invOf_self 2)))

private theorem isSquare_or_isSquare_inv_mul_of_not_isSquare {K : Type u} [Field K] [Finite K]
    [Invertible (2 : K)] {ε : Kˣ} (hε : ¬ IsSquare ε) (α : Kˣ) :
    IsSquare α ∨ IsSquare (ε⁻¹ * α) := by
  let _ := Fintype.ofFinite K; have hc2 := char_ne_two_of_invertible_two K
  have hεp : (ε : K) ^ (Fintype.card K / 2) = -1 :=
    (FiniteField.pow_dichotomy hc2 (Units.ne_zero ε)).resolve_left fun h1 ↦
      hε ((FiniteField.unit_isSquare_iff hc2 ε).mpr (Units.ext (by simpa using h1)))
  rcases FiniteField.pow_dichotomy hc2 (Units.ne_zero α) with h1 | hm1
  · exact Or.inl ((FiniteField.unit_isSquare_iff hc2 α).mpr (Units.ext (by simpa using h1)))
  · right; rw [FiniteField.unit_isSquare_iff hc2]; apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_one, mul_pow, inv_pow, hεp, hm1]; ring

/-- Over any finite field `K` in which `2` is invertible, there exists a non-square unit `ε : Kˣ`,
and every unit `α : Kˣ` satisfies `IsSquare α` or `IsSquare (ε⁻¹ * α)`. -/
theorem exists_nonsquare_unit_finite_of_invertible_two (K : Type u) [Field K] [Finite K]
    [Invertible (2 : K)] :
    ∃ ε : Kˣ, ¬ IsSquare ε ∧ ∀ α : Kˣ, IsSquare α ∨ IsSquare (ε⁻¹ * α) := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (char_ne_two_of_invertible_two K)
  let ε : Kˣ := Units.mk0 a (fun h0 ↦ ha (h0 ▸ ⟨0, (mul_zero 0).symm⟩))
  have hε : ¬ IsSquare ε := fun ⟨u, hu⟩ ↦ ha ⟨u, by simpa [ε] using congrArg Units.val hu⟩
  exact ⟨ε, hε, isSquare_or_isSquare_inv_mul_of_not_isSquare hε⟩

/-- Over any field `K`, if `ε : Kˣ` is not a square then `J33 K 1` and `J33 K (ε : K)` are not
isomorphic. -/
theorem not_equiv_J33_one_of_not_isSquare {K : Type u} [Field K]
    {ε : Kˣ} (hε : ¬ IsSquare ε) : ¬ Nonempty (J33 K 1 ≃ₙₐ[K] J33 K (ε : K)) := by
  rw [equiv_J33_iff_exists_sq one_ne_zero ε.ne_zero]; rintro ⟨u, hu⟩
  exact hε ⟨u, Units.ext (by simpa [pow_two] using hu)⟩

private theorem equiv_J33_one_or_eps_of_not_isSquare {K : Type u} [Field K] [Finite K]
    [Invertible (2 : K)] {ε : Kˣ} (hε : ¬ IsSquare ε) {α : K} (hα : α ≠ 0) :
    Nonempty (J33 K α ≃ₙₐ[K] J33 K 1) ∨ Nonempty (J33 K α ≃ₙₐ[K] J33 K (ε : K)) := by
  rcases isSquare_or_isSquare_inv_mul_of_not_isSquare hε (Units.mk0 α hα) with
      ⟨r, hr⟩ | ⟨u, hu⟩
  · exact Or.inl (equiv_J33_one_of_isSquare hα ⟨(r : K), by simpa using congrArg Units.val hr⟩)
  · right; have heq : α = (u : K) ^ 2 * (ε : K) := by
      have hmul := congrArg (fun x : Kˣ ↦ ((ε * x : Kˣ) : K)) hu
      simp only [Units.val_mul, mul_inv_cancel_left, Units.val_mk0] at hmul; rw [hmul]; ring
    exact ⟨(nonempty_equiv_J33_of_eq_sq_mul heq).some.symm⟩

/-- Over any finite field `K` with `2` invertible and any non-square unit `ε : Kˣ`, every
3-dimensional nilpotent commutative Jordan `K`-algebra is isomorphic to one of `J31 K`, `J32 K`,
`J33 K 1`, `J33 K (ε : K)`, or `J34 K`. -/
theorem classification_dim_three_finite_of_invertible_two {K : Type u} [Field K] [Finite K]
    [Invertible (2 : K)] {ε : Kˣ} (hε : ¬ IsSquare ε) {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 3) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J31 K) ∨ Nonempty (J ≃ₙₐ[K] J32 K) ∨
      Nonempty (J ≃ₙₐ[K] J33 K 1) ∨ Nonempty (J ≃ₙₐ[K] J33 K (ε : K)) ∨
      Nonempty (J ≃ₙₐ[K] J34 K) := by
  by_cases hcc : HasCentralComponent K J
  · exact (nonempty_equiv_J31_or_J32_of_hasCentralComponent hdim hnil hcc).imp id Or.inl
  · rcases equiv_J33_or_J33Alt_or_J34_of_not_hasCentralComponent hdim hnil hcc with
        ⟨α, hα, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | h4
    · rcases equiv_J33_one_or_eps_of_not_isSquare hε hα with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · exact Or.inr (Or.inr (Or.inl ⟨e.trans φ⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans φ⟩)))
    · have e1 : J33Alt K ≃ₙₐ[K] J33 K (-1) := (equiv_J33Alt_J33_neg_one (K := K)).some
      rcases equiv_J33_one_or_eps_of_not_isSquare hε (by norm_num : (-1 : K) ≠ 0) with
          ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · exact Or.inr (Or.inr (Or.inl ⟨(e.trans e1).trans φ⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(e.trans e1).trans φ⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

/-- Chosen non-square unit in a finite field `K` of odd characteristic. -/
noncomputable def finiteOddNonSquare (K : Type u) [Field K] [Finite K] [Invertible (2 : K)] :
    Kˣ :=
  (exists_nonsquare_unit_finite_of_invertible_two K).choose

/-- `finiteOddNonSquare K` is not a square in `Kˣ`. -/
theorem not_isSquare_finiteOddNonSquare (K : Type u) [Field K] [Finite K] [Invertible (2 : K)] :
    ¬ IsSquare (finiteOddNonSquare K) :=
  (exists_nonsquare_unit_finite_of_invertible_two K).choose_spec.1

private noncomputable def finiteOddThreeIndex (K : Type u) [Field K]
    (A : FiniteNilpotentJordan K 3) : Fin 5 :=
  let _ := Classical.propDecidable
  if Module.finrank K (annihilator K A.1) = 3 then 0
  else if Module.finrank K (annihilator K A.1) = 2 then 1
  else if Module.finrank K (squareSubmodule K A.1) = 2 then 4
  else if Nonempty (A.1 ≃ₙₐ[K] J33 K 1) then 2 else 3
private theorem finiteOddThreeIndex_congr {K : Type u} [Field K]
    {A B : FiniteNilpotentJordan K 3} (h : Nonempty (A.1 ≃ₙₐ[K] B.1)) :
    finiteOddThreeIndex K A = finiteOddThreeIndex K B := by
  obtain ⟨e⟩ := h
  have h1 : Nonempty (A.1 ≃ₙₐ[K] J33 K 1) ↔ Nonempty (B.1 ≃ₙₐ[K] J33 K 1) :=
    ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩
  dsimp [finiteOddThreeIndex]
  rw [finrank_annihilator_congr e, finrank_squareSubmodule_congr e, propext h1]
private theorem finiteOddThreeIndex_vals (K : Type u) [Field K] [Finite K] [Invertible (2 : K)] :
    finiteOddThreeIndex K (j31Obj K) = 0 ∧ finiteOddThreeIndex K (j32Obj K) = 1 ∧
      finiteOddThreeIndex K (j33Obj K 1) = 2 ∧
      finiteOddThreeIndex K (j33Obj K (finiteOddNonSquare K : K)) = 3 ∧
      finiteOddThreeIndex K (j34Obj K) = 4 := by
  have heq3 : Nonempty ((j33Obj K 1).1 ≃ₙₐ[K] J33 K 1) := ⟨j33ObjEquiv K 1⟩
  have hne4 : ¬ Nonempty ((j33Obj K (finiteOddNonSquare K : K)).1 ≃ₙₐ[K] J33 K 1) := fun ⟨φ⟩ ↦
    not_equiv_J33_one_of_not_isSquare (not_isSquare_finiteOddNonSquare K)
      ⟨((j33ObjEquiv K (finiteOddNonSquare K : K)).symm.trans φ).symm⟩
  dsimp [finiteOddThreeIndex]
  simp [j31Obj_ann, j32Obj_ann, j33Obj_ann K one_ne_zero, j33Obj_sq, heq3,
    j33Obj_ann K (finiteOddNonSquare K).ne_zero, hne4, j34Obj_ann, j34Obj_sq]

/-- Classification bijection `Quotient (finiteNilpotentJordanSetoid K 3) ≃ Fin 5` for finite
fields `K` with `2` invertible (Section 7.3, finite-field theorem). -/
noncomputable def quotientFiniteNilpotentJordanThreeEquivFiniteOdd (K : Type u) [Field K]
    [Finite K] [Invertible (2 : K)] :
    Quotient (finiteNilpotentJordanSetoid K 3) ≃ Fin 5 :=
  fin5ClassificationEquiv (finiteOddThreeIndex K) (@finiteOddThreeIndex_congr K _)
    ![j31Obj K, j32Obj K, j33Obj K 1, j33Obj K (finiteOddNonSquare K : K), j34Obj K]
    (finiteOddThreeIndex_vals K) fun A ↦
      classification_dim_three_finite_of_invertible_two
        (not_isSquare_finiteOddNonSquare K) A.2.2.1 A.2.2.2

/-- Over any finite field `K` with `2` invertible, there are exactly `5` isomorphism classes of
3-dimensional nilpotent commutative Jordan algebras (Section 7.3, finite-field theorem). -/
theorem card_quotient_finiteNilpotentJordan_three_of_invertible_two (K : Type u) [Field K]
    [Finite K] [Invertible (2 : K)] :
    Nat.card (Quotient (finiteNilpotentJordanSetoid K 3)) = 5 := by
  rw [Nat.card_congr (quotientFiniteNilpotentJordanThreeEquivFiniteOdd K), Nat.card_fin]

/-- Over ANY finite field `K` (of any characteristic), there are exactly `5` isomorphism classes of
3-dimensional nilpotent commutative Jordan algebras (Section 7.3, finite-field theorem). -/
theorem card_quotient_finiteNilpotentJordan_three_of_finite (K : Type u) [Field K] [Finite K] :
    Nat.card (Quotient (finiteNilpotentJordanSetoid K 3)) = 5 := by
  by_cases h2 : (2 : K) = 0
  · have _ : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    exact card_quotient_finiteNilpotentJordan_three_char_two_of_forall_isSquare K
      (FiniteField.isSquare_of_char_two (ringChar.eq K 2))
  · have _ : Invertible (2 : K) := ⟨(2 : K)⁻¹, inv_mul_cancel₀ h2, mul_inv_cancel₀ h2⟩
    exact card_quotient_finiteNilpotentJordan_three_of_invertible_two K

end FiniteFieldDimThree

/-! ### Over `ℚ`: Infinitely Many Isomorphism Classes (Section 7.3) -/

section RatInfiniteFamily

/-- For distinct primes `p ≠ q`, `J33 ℚ (p : ℚ)` and `J33 ℚ (q : ℚ)` are not isomorphic over `ℚ`
(Section 7.3). -/
theorem not_equiv_J33_rat_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ Nonempty (J33 ℚ (p : ℚ) ≃ₙₐ[ℚ] J33 ℚ (q : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [equiv_J33_iff_exists_sq hp0 hq0]; rintro ⟨u, hu⟩
  have _ : Fact p.Prime := ⟨hp⟩; have _ : Fact q.Prime := ⟨hq⟩
  have hval := congrArg (padicValRat p) hu
  rw [padicValRat.of_nat, multiplicity_primes hpq,
    padicValRat.mul (pow_ne_zero 2 u.ne_zero) hp0, padicValRat.pow, padicValRat.self hp.one_lt]
    at hval
  omega

/-- The map `p ↦ ⟦j33Obj ℚ (p.1 : ℚ)⟧` from primes into 3-dimensional nilpotent commutative
Jordan `ℚ`-algebras modulo isomorphism is injective (Section 7.3). -/
theorem injective_j33_prime_rat :
    Function.Injective (fun p : { p : ℕ // p.Prime } ↦
      (⟦j33Obj ℚ (p.1 : ℚ)⟧ : Quotient (finiteNilpotentJordanSetoid ℚ 3))) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h; by_contra hpq
  obtain ⟨e⟩ := (finiteNilpotentJordanSetoid_iff _ _).mp (Quotient.exact h)
  exact not_equiv_J33_rat_primes hp hq (fun heq ↦ hpq (Subtype.ext heq))
    ⟨((j33ObjEquiv ℚ (p : ℚ)).symm.trans e).trans (j33ObjEquiv ℚ (q : ℚ))⟩

/-- Over `ℚ`, there are infinitely many isomorphism classes of 3-dimensional nilpotent commutative
Jordan algebras (Section 7.3). -/
theorem infinite_quotient_finiteNilpotentJordan_three_rat :
    Infinite (Quotient (finiteNilpotentJordanSetoid ℚ 3)) := by
  have _ : Infinite { p : ℕ // p.Prime } := Nat.infinite_setOfPred_prime.to_subtype
  exact Infinite.of_injective _ injective_j33_prime_rat

end RatInfiniteFamily

end Papers.arxiv_1301_6349
