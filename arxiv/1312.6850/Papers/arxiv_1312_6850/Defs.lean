module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Topology.UniformSpace.Dini

/-!
# Jordan Homomorphisms, Triple Cube Roots, and Local / 2-Local Homomorphisms on C*-Algebras

This file formalizes the core predicates and elementary results of Sections 1–3 of
Antonio M. Peralta, *"A note on 2-local representations of C*-algebras"* (`arXiv:1312.6850v3`):

1. **Jordan structure and Jordan (star) homomorphisms**: `jordanMul`, `quadraticOp`,
   `IsJordanHom`, `IsJordanStarHom`, `IsJordanHom.map_quadraticOp`,
   `IsJordanHom.of_isSelfAdjoint`, `IsJordanStarHom.map_nonneg`,
   `IsJordanStarHom.continuous`, and `IsJordanStarHom.toContinuousLinearMap`.
2. **Triple product, JB*-triple identities, odd triple powers, and triple cube root**:
   `tripleProd` with outer linearity, middle conjugate-linearity, `tripleProd_jordan_identity`,
   and `norm_tripleProd_self`; `oddTriplePow`, `oddTriplePow_eq_mul_pow`,
   `tripleProd_oddTriplePow`; and `tripleCubeRoot` via non-unital continuous functional calculus,
   proving `tripleCubeRoot_mul_star_mul`, `tripleProd_tripleCubeRoot`, and zero-product
   preservation (`tripleCubeRoot_mul_tripleCubeRoot_eq_zero`).
3. **Local / 2-local homomorphisms, orthogonality, zero products, and representations**:
   `IsLocalHom`, `IsLocalStarHom`, `IsTwoLocalHom`, `IsTwoLocalStarHom`, `AreOrthogonal`,
   `IsOrthogonalityPreservingOn`, `IsOrthogonalityPreserving`, `PreservesZeroProductsOn`,
   `PreservesZeroProducts`, `IsTwoLocalRep`, `IsTwoLocalStarRep`, and their elementary properties.

## Main declarations

In `namespace Papers.«arxiv-1312.6850»`:

* `jordanMul`, `quadraticOp`, `IsJordanHom`, `IsJordanStarHom`, `IsJordanStarHom.map_nonneg`,
  `IsJordanStarHom.continuous`, `IsJordanStarHom.toContinuousLinearMap`
* `tripleProd`, `tripleProd_jordan_identity`, `norm_tripleProd_self`, `oddTriplePow`,
  `tripleCubeRoot`
* `IsLocalHom`, `IsLocalStarHom`, `IsTwoLocalHom`, `IsTwoLocalStarHom`, `AreOrthogonal`,
  `IsOrthogonalityPreservingOn`, `IsOrthogonalityPreserving`, `PreservesZeroProductsOn`,
  `PreservesZeroProducts`, `preservesZeroProducts_of_nonUnitalAlgHom`,
  `isOrthogonalityPreserving_of_nonUnitalStarAlgHom`, `IsTwoLocalRep`, `IsTwoLocalStarRep`

## Source correspondence

* Section 2 (`main.tex` line 154) & Section 3 (`main.tex` line 200): `jordanMul`, `quadraticOp`,
  `quadraticOp_eq_jordanMul`, `IsJordanHom`, `IsJordanStarHom`, `IsJordanHom.map_quadraticOp`,
  `IsJordanHom.of_isSelfAdjoint`, `IsJordanStarHom.map_nonneg`, `IsJordanStarHom.continuous`,
  `IsJordanStarHom.toContinuousLinearMap`.
* Section 2 (`main.tex` lines 159–170, 174–177): `tripleProd`, `tripleProd_comm_outer`,
  `tripleProd_add_left`, `tripleProd_smul_left`, `tripleProd_add_right`, `tripleProd_smul_right`,
  `tripleProd_add_middle`, `tripleProd_smul_middle`, `tripleProd_jordan_identity`,
  `norm_tripleProd_self`, `oddTriplePow`, `oddTriplePow_eq_mul_pow`, `tripleProd_oddTriplePow`,
  `tripleCubeRoot`, `tripleCubeRoot_mul_star_mul`, `tripleProd_tripleCubeRoot`.
* Section 1 & Section 3 (`main.tex` lines 128, 139, 181, 185–186, 212–216, 230–238, 320):
  `IsLocalHom`, `IsLocalStarHom`, `IsTwoLocalHom`, `IsTwoLocalStarHom`,
  `AreOrthogonal`, `IsOrthogonalityPreservingOn`, `IsOrthogonalityPreserving`,
  `PreservesZeroProductsOn`, `PreservesZeroProducts`,
  `preservesZeroProducts_of_nonUnitalAlgHom`, `isOrthogonalityPreserving_of_nonUnitalStarAlgHom`,
  `IsTwoLocalRep`, `IsTwoLocalStarRep`, `IsLocalStarHom.norm_apply_le`,
  `IsLocalStarHom.continuous`, `IsLocalStarHom.toContinuousLinearMap`, `IsLocalHom.comp_hom`,
  `IsLocalStarHom.comp_starHom`, and `IsLocalStarHom.map_nonneg` (Lemma 3.1),
  `IsTwoLocalHom.isJordanHom` and `IsTwoLocalStarHom.isJordanStarHom` (Proposition 3.4), and
  `IsTwoLocalStarHom.isOrthogonalityPreserving` and `IsTwoLocalHom.preservesZeroProducts`
  (Lemma 3.6).

## Formalization Notes

No statement discrepancies in this module; see `Papers/arxiv-1312.6850/README.md`
(`## Formalization Notes`) for Example 3.13.
-/

public section

namespace Papers.arxiv_1312_6850

open ComplexStarModule
open scoped NNReal ContinuousMapZero

/-! ### 1. Jordan product, quadratic operator, and Jordan (star) homomorphisms -/

section Jordan

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

/-- The Jordan product `a ∘ b := (2⁻¹ : ℂ) • (a * b + b * a)` in a C*-algebra. -/
noncomputable def jordanMul (a b : A) : A := (2⁻¹ : ℂ) • (a * b + b * a)

/-- Definitional unfolding of `jordanMul`. -/
theorem jordanMul_def (a b : A) : jordanMul a b = (2⁻¹ : ℂ) • (a * b + b * a) := by rfl

/-- Commutativity of the Jordan product `jordanMul`. -/
@[grind =]
theorem jordanMul_comm (a b : A) : jordanMul a b = jordanMul b a := by
  simp only [jordanMul, add_comm]

@[simp]
theorem jordanMul_self (a : A) : jordanMul a a = a * a := by
  have h2 : (2⁻¹ : ℂ) * 2 = 1 := by norm_num
  simp only [jordanMul, ← two_smul ℂ (a * a), smul_smul, h2, one_smul]

@[simp]
theorem jordanMul_zero (a : A) : jordanMul a 0 = 0 := by simp [jordanMul]

@[simp]
theorem zero_jordanMul (a : A) : jordanMul 0 a = 0 := by simp [jordanMul]

/-- The quadratic Jordan operator `U_a(x) := a * x * a` as a `ℂ`-linear map. -/
def quadraticOp (a : A) : A →ₗ[ℂ] A where
  toFun x := a * x * a
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' c x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

/-- Definitional unfolding of `quadraticOp`. -/
theorem quadraticOp_def (a x : A) : quadraticOp a x = a * x * a := by rfl

@[simp, grind =]
theorem quadraticOp_apply (a x : A) : quadraticOp a x = a * x * a := by rfl

/-- Expression of the quadratic operator `U_a(x) = a * x * a` via the Jordan product:
`a * x * a = 2 • ((a ∘ x) ∘ a) - (a * a) ∘ x`. -/
theorem quadraticOp_eq_jordanMul (a x : A) :
    a * x * a = (2 : ℂ) • jordanMul (jordanMul a x) a - jordanMul (a * a) x := by
  have h1 : (2 : ℂ) * (2⁻¹ * 2⁻¹) = 2⁻¹ := by norm_num
  have h2 : (2⁻¹ : ℂ) * 2 = 1 := by norm_num
  simp only [jordanMul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, h1,
    mul_assoc]
  rw [show (2⁻¹ : ℂ) • (a * (x * a)) + (2⁻¹ : ℂ) • (x * (a * a)) +
      ((2⁻¹ : ℂ) • (a * (a * x)) + (2⁻¹ : ℂ) • (a * (x * a))) -
      ((2⁻¹ : ℂ) • (a * (a * x)) + (2⁻¹ : ℂ) • (x * (a * a))) =
      (2⁻¹ : ℂ) • (a * (x * a)) + (2⁻¹ : ℂ) • (a * (x * a)) by abel,
    ← smul_add, ← two_smul ℂ (a * (x * a)), smul_smul, h2, one_smul]

/-- A `ℂ`-linear map `T : A →ₗ[ℂ] B` between C*-algebras is a *Jordan homomorphism* if
`T (a * a) = T a * T a` for all `a : A`. -/
def IsJordanHom (T : A →ₗ[ℂ] B) : Prop := ∀ a : A, T (a * a) = T a * T a

/-- Definitional unfolding of `IsJordanHom`. -/
theorem isJordanHom_def (T : A →ₗ[ℂ] B) : IsJordanHom T = (∀ a, T (a * a) = T a * T a) := by rfl

@[simp, grind =]
theorem isJordanHom_iff (T : A →ₗ[ℂ] B) : IsJordanHom T ↔ ∀ a : A, T (a * a) = T a * T a := Iff.rfl

private lemma add_mid_cancel {G : Type*} [AddCommGroup G] {p q₁ q₂ r s₁ s₂ : G}
    (h : p + q₂ + (q₁ + r) = p + s₁ + (s₂ + r)) : q₁ + q₂ = s₂ + s₁ := by
  refine add_right_cancel (b := p + r) ?_
  calc
    q₁ + q₂ + (p + r) = p + q₂ + (q₁ + r) := by abel
    _ = p + s₁ + (s₂ + r) := h
    _ = s₂ + s₁ + (p + r) := by abel

/-- Characterization of Jordan homomorphisms by preservation of `a * b + b * a`. -/
theorem isJordanHom_iff_map_mul_add_mul (T : A →ₗ[ℂ] B) :
    IsJordanHom T ↔ ∀ a b : A, T (a * b + b * a) = T a * T b + T b * T a := by
  refine ⟨fun hT a b ↦ ?_, fun hT a ↦ ?_⟩
  · have hab := hT (a + b)
    simp only [mul_add, add_mul, map_add, hT a, hT b] at hab
    rw [map_add]
    exact add_mid_cancel hab
  · have h := hT a a
    rw [← two_smul ℂ (a * a), ← two_smul ℂ (T a * T a), map_smul] at h
    exact smul_right_injective B (by norm_num : (2 : ℂ) ≠ 0) h

/-- Characterization of Jordan homomorphisms by preservation of the Jordan product `jordanMul`. -/
theorem isJordanHom_iff_map_jordanMul (T : A →ₗ[ℂ] B) :
    IsJordanHom T ↔ ∀ a b : A, T (jordanMul a b) = jordanMul (T a) (T b) := by
  rw [isJordanHom_iff_map_mul_add_mul]
  refine ⟨fun h a b ↦ by simp only [jordanMul, map_smul, h a b], fun h a b ↦ ?_⟩
  have := h a b
  simp only [jordanMul, map_smul] at this
  exact smul_right_injective B (by norm_num : (2⁻¹ : ℂ) ≠ 0) this

/-- A Jordan homomorphism preserves the Jordan product `jordanMul`. -/
theorem IsJordanHom.map_jordanMul {T : A →ₗ[ℂ] B} (hT : IsJordanHom T) (a b : A) :
    T (jordanMul a b) = jordanMul (T a) (T b) :=
  (isJordanHom_iff_map_jordanMul T).mp hT a b

/-- A Jordan homomorphism preserves the quadratic operator: `T (a * x * a) = T a * T x * T a`. -/
theorem IsJordanHom.map_quadraticOp {T : A →ₗ[ℂ] B} (hT : IsJordanHom T) (a x : A) :
    T (a * x * a) = T a * T x * T a := by
  have ha : T (a * a) = T a * T a := hT a
  calc
    T (a * x * a) = T ((2 : ℂ) • jordanMul (jordanMul a x) a - jordanMul (a * a) x) := by
      rw [quadraticOp_eq_jordanMul]
    _ = (2 : ℂ) • jordanMul (jordanMul (T a) (T x)) (T a) - jordanMul (T a * T a) (T x) := by
      rw [map_sub, map_smul, hT.map_jordanMul, hT.map_jordanMul, hT.map_jordanMul, ha]
    _ = T a * T x * T a := (quadraticOp_eq_jordanMul (T a) (T x)).symm

/-- A Jordan homomorphism preserves triple symmetrized products `a * b * c + c * b * a`. -/
theorem IsJordanHom.map_mul_mul_add {T : A →ₗ[ℂ] B} (hT : IsJordanHom T) (a b c : A) :
    T (a * b * c + c * b * a) = T a * T b * T c + T c * T b * T a := by
  have h1 := hT.map_quadraticOp (a + c) b
  simp only [add_mul, mul_add, map_add, hT.map_quadraticOp a b, hT.map_quadraticOp c b] at h1
  rw [map_add]
  exact add_mid_cancel h1

private lemma sq_add_I_smul {M : Type*} [NonUnitalRing M] [Module ℂ M] [IsScalarTower ℂ M M]
    [SMulCommClass ℂ M M] (x y : M) :
    (x + Complex.I • y) * (x + Complex.I • y) =
      x * x - y * y + Complex.I • (x * y + y * x) := by
  calc
    (x + Complex.I • y) * (x + Complex.I • y)
      = x * x + Complex.I • (x * y) + Complex.I • (y * x) +
          (Complex.I * Complex.I) • (y * y) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
        rw [smul_add, smul_smul]; abel
    _ = x * x - y * y + Complex.I • (x * y + y * x) := by
        rw [Complex.I_mul_I, neg_one_smul, smul_add, ← sub_eq_add_neg]; abel

/-- A `ℂ`-linear map preserving squares on self-adjoint elements is a Jordan homomorphism. -/
theorem IsJordanHom.of_isSelfAdjoint {T : A →ₗ[ℂ] B}
    (hT : ∀ a : A, IsSelfAdjoint a → T (a * a) = T a * T a) : IsJordanHom T := by
  have hmul_add : ∀ x y : A, IsSelfAdjoint x → IsSelfAdjoint y →
      T (x * y + y * x) = T x * T y + T y * T x := fun x y hx hy ↦ by
    have hxy := hT (x + y) (hx.add hy)
    simp only [mul_add, add_mul, map_add, hT x hx, hT y hy] at hxy
    rw [map_add]
    exact add_mid_cancel hxy
  intro a
  have ha := (realPart_add_I_smul_imaginaryPart a).symm
  have hx : IsSelfAdjoint (ℜ a : A) := (ℜ a).property
  have hy : IsSelfAdjoint (ℑ a : A) := (ℑ a).property
  have hTa : T a = T (ℜ a : A) + Complex.I • T (ℑ a : A) := by
    conv_lhs => rw [ha]
    rw [map_add, map_smul]
  conv_lhs => rw [ha, sq_add_I_smul]
  rw [map_add, map_sub, map_smul, hT _ hx, hT _ hy, hmul_add _ _ hx hy, hTa, sq_add_I_smul]

/-- A `ℂ`-linear map `T : A →ₗ[ℂ] B` between C*-algebras is a *Jordan star homomorphism* if it
is a Jordan homomorphism sending self-adjoint elements to self-adjoint elements. -/
def IsJordanStarHom (T : A →ₗ[ℂ] B) : Prop :=
  IsJordanHom T ∧ ∀ a : A, IsSelfAdjoint a → IsSelfAdjoint (T a)

/-- Definitional unfolding of `IsJordanStarHom`. -/
theorem isJordanStarHom_def (T : A →ₗ[ℂ] B) :
    IsJordanStarHom T = (IsJordanHom T ∧ ∀ a : A, IsSelfAdjoint a → IsSelfAdjoint (T a)) := by rfl

@[simp, grind =]
theorem isJordanStarHom_iff (T : A →ₗ[ℂ] B) :
    IsJordanStarHom T ↔ IsJordanHom T ∧ ∀ a : A, IsSelfAdjoint a → IsSelfAdjoint (T a) :=
  Iff.rfl

/-- A `ℂ`-linear map is a Jordan star homomorphism iff it is a Jordan homomorphism preserving
`star`. -/
theorem isJordanStarHom_iff_map_star (T : A →ₗ[ℂ] B) :
    IsJordanStarHom T ↔ IsJordanHom T ∧ ∀ a : A, T (star a) = star (T a) := by
  refine ⟨fun ⟨hJ, hsa⟩ ↦ ⟨hJ, fun a ↦ ?_⟩, fun ⟨hJ, hstar⟩ ↦ ⟨hJ, fun a ha ↦ ?_⟩⟩
  · have ha := (realPart_add_I_smul_imaginaryPart a).symm
    have h1 : IsSelfAdjoint (T (ℜ a : A)) := hsa _ (ℜ a).property
    have h2 : IsSelfAdjoint (T (ℑ a : A)) := hsa _ (ℑ a).property
    have hstar_a : star a = (ℜ a : A) - Complex.I • (ℑ a : A) := by
      conv_lhs => rw [ha]
      rw [star_add, star_smul, Complex.star_def, Complex.conj_I,
        (ℜ a).property.star_eq, (ℑ a).property.star_eq, neg_smul, ← sub_eq_add_neg]
    have hTa : T a = T (ℜ a : A) + Complex.I • T (ℑ a : A) := by
      conv_lhs => rw [ha]
      rw [map_add, map_smul]
    rw [hstar_a, map_sub, map_smul, hTa, star_add, star_smul, Complex.star_def, Complex.conj_I,
      h1.star_eq, h2.star_eq, neg_smul, ← sub_eq_add_neg]
  · rw [IsSelfAdjoint, ← hstar a, ha.star_eq]

/-- Every Jordan star homomorphism between star-ordered C*-algebras is positive. -/
theorem IsJordanStarHom.map_nonneg [PartialOrder A] [StarOrderedRing A] [PartialOrder B]
    [StarOrderedRing B] {T : A →ₗ[ℂ] B} (hT : IsJordanStarHom T) {a : A} (ha : 0 ≤ a) :
    0 ≤ T a := by
  have hb : IsSelfAdjoint (CFC.sqrt a) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg a)
  have hTb : IsSelfAdjoint (T (CFC.sqrt a)) := hT.2 (CFC.sqrt a) hb
  calc
    0 ≤ star (T (CFC.sqrt a)) * T (CFC.sqrt a) := star_mul_self_nonneg _
    _ = T (CFC.sqrt a) * T (CFC.sqrt a) := by rw [hTb.star_eq]
    _ = T (CFC.sqrt a * CFC.sqrt a) := (hT.1 (CFC.sqrt a)).symm
    _ = T a := by rw [CFC.sqrt_mul_sqrt_self a ha]

/-- Automatic continuity of Jordan star homomorphisms between C*-algebras. -/
theorem IsJordanStarHom.continuous {T : A →ₗ[ℂ] B} (hT : IsJordanStarHom T) : Continuous T := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let _ := CStarAlgebra.spectralOrder B
  have _ := CStarAlgebra.spectralOrderedRing B
  exact map_continuous (PositiveLinearMap.mk₀ T fun _ hx ↦ hT.map_nonneg hx)

/-- A Jordan star homomorphism between C*-algebras bundled as a continuous linear map. -/
def IsJordanStarHom.toContinuousLinearMap {T : A →ₗ[ℂ] B} (hT : IsJordanStarHom T) : A →L[ℂ] B :=
  ⟨T, hT.continuous⟩

@[simp, grind =]
theorem IsJordanStarHom.toContinuousLinearMap_apply {T : A →ₗ[ℂ] B} (hT : IsJordanStarHom T)
    (a : A) : hT.toContinuousLinearMap a = T a := by rfl

end Jordan

/-! ### 2. Triple product, odd triple powers, and triple cube root -/

section TripleProduct

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The JB*-triple product `{x, y, z} := (2⁻¹ : ℂ) • (x * star y * z + z * star y * x)` on a
C*-algebra. -/
noncomputable def tripleProd (x y z : A) : A := (2⁻¹ : ℂ) • (x * star y * z + z * star y * x)

/-- Definitional unfolding of `tripleProd`. -/
theorem tripleProd_def (x y z : A) :
    tripleProd x y z = (2⁻¹ : ℂ) • (x * star y * z + z * star y * x) := by rfl

/-- Symmetry of `tripleProd` in the outer variables. -/
@[grind =]
theorem tripleProd_comm_outer (x y z : A) : tripleProd x y z = tripleProd z y x := by
  simp only [tripleProd, add_comm]

@[simp]
theorem tripleProd_self_outer (x y : A) : tripleProd x y x = x * star y * x := by
  have h2 : (2⁻¹ : ℂ) * 2 = 1 := by norm_num
  simp only [tripleProd, ← two_smul ℂ (x * star y * x), smul_smul, h2, one_smul]

/-- Additivity of `tripleProd` in the first variable. -/
theorem tripleProd_add_left (x₁ x₂ y z : A) :
    tripleProd (x₁ + x₂) y z = tripleProd x₁ y z + tripleProd x₂ y z := by
  simp only [tripleProd, add_mul, mul_add, smul_add]; abel

/-- Complex-linearity of `tripleProd` in the first variable. -/
theorem tripleProd_smul_left (c : ℂ) (x y z : A) :
    tripleProd (c • x) y z = c • tripleProd x y z := by
  simp only [tripleProd, smul_mul_assoc, mul_smul_comm, smul_add, smul_comm (2⁻¹ : ℂ) c]

/-- Additivity of `tripleProd` in the third variable. -/
theorem tripleProd_add_right (x y z₁ z₂ : A) :
    tripleProd x y (z₁ + z₂) = tripleProd x y z₁ + tripleProd x y z₂ := by
  rw [tripleProd_comm_outer, tripleProd_add_left, tripleProd_comm_outer x, tripleProd_comm_outer x]

/-- Complex-linearity of `tripleProd` in the third variable. -/
theorem tripleProd_smul_right (c : ℂ) (x y z : A) :
    tripleProd x y (c • z) = c • tripleProd x y z := by
  rw [tripleProd_comm_outer, tripleProd_smul_left, tripleProd_comm_outer]

/-- Additivity of `tripleProd` in the middle variable. -/
theorem tripleProd_add_middle (x y₁ y₂ z : A) :
    tripleProd x (y₁ + y₂) z = tripleProd x y₁ z + tripleProd x y₂ z := by
  simp only [tripleProd, star_add, mul_add, add_mul, smul_add]; abel

/-- Conjugate-linearity of `tripleProd` in the middle variable. -/
theorem tripleProd_smul_middle (c : ℂ) (x y z : A) :
    tripleProd x (c • y) z = star c • tripleProd x y z := by
  simp only [tripleProd, star_smul, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_comm (2⁻¹ : ℂ) (star c)]

/-- The Jordan triple identity `{a, b, {x, y, z}} = {{a, b, x}, y, z} - {x, {b, a, y}, z} +
{x, y, {a, b, z}}` in a C*-algebra. -/
theorem tripleProd_jordan_identity (a b x y z : A) :
    tripleProd a b (tripleProd x y z) =
      tripleProd (tripleProd a b x) y z - tripleProd x (tripleProd b a y) z +
        tripleProd x y (tripleProd a b z) := by
  have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
  simp only [tripleProd, star_smul, h2, star_add, star_mul, star_star, mul_smul_comm,
    smul_mul_assoc, smul_add, smul_smul, mul_add, add_mul, mul_assoc]
  abel

/-- The JB*-triple norm identity `‖{x, x, x}‖ = ‖x‖ ^ 3` in a C*-algebra. -/
theorem norm_tripleProd_self (x : A) : ‖tripleProd x x x‖ = ‖x‖ ^ 3 := by
  rw [tripleProd_self_outer]
  let p : A := star x * x
  have hp : star p = p := by simp [p]
  have hp_norm : ‖p‖ = ‖x‖ ^ 2 := by rw [sq, ← CStarRing.norm_star_mul_self]
  have hp2 : ‖p * p‖ = ‖p‖ ^ 2 := by rw [sq, ← CStarRing.norm_star_mul_self, hp]
  have hp3_le : ‖p * (p * p)‖ ≤ ‖p‖ ^ 3 :=
    (norm_mul_le _ _).trans_eq (by rw [hp2]; ring)
  have hp4_le : ‖p‖ ^ 4 ≤ ‖p‖ * ‖p * (p * p)‖ := by
    have hstar2 : star (p * p) = p * p := by simp [hp]
    calc
      ‖p‖ ^ 4 = (‖p‖ ^ 2) ^ 2 := by ring
      _ = ‖(p * p) * (p * p)‖ := by rw [← hp2, sq, ← CStarRing.norm_star_mul_self, hstar2]
      _ = ‖p * (p * (p * p))‖ := by simp only [mul_assoc]
      _ ≤ ‖p‖ * ‖p * (p * p)‖ := norm_mul_le _ _
  have hp3_eq : ‖p * (p * p)‖ = ‖p‖ ^ 3 := by
    rcases eq_or_lt_of_le (norm_nonneg p) with h0 | hpos
    · exact le_antisymm (by simpa [← h0] using hp3_le) (norm_nonneg _) |>.trans (by simp [← h0])
    · refine le_antisymm hp3_le (le_of_mul_le_mul_left ?_ hpos)
      simpa [show ‖p‖ * ‖p‖ ^ 3 = ‖p‖ ^ 4 by ring] using hp4_le
  have hsq : ‖x * star x * x‖ ^ 2 = (‖x‖ ^ 3) ^ 2 := by
    have hstar_prod : star (x * star x * x) * (x * star x * x) = p * (p * p) := by
      simp only [p, star_mul, star_star, mul_assoc]
    rw [sq, ← CStarRing.norm_star_mul_self, hstar_prod, hp3_eq, hp_norm]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Odd triple powers `a^{[2n + 1]}` defined recursively by `oddTriplePow a 0 = a` and
`oddTriplePow a (n + 1) = a * star (oddTriplePow a n) * a`, matching `a^{[2(n+1)-1]}` in `1`-based
indexing. -/
def oddTriplePow (a : A) : ℕ → A
  | 0 => a
  | n + 1 => a * star (oddTriplePow a n) * a

@[simp]
theorem oddTriplePow_zero (a : A) : oddTriplePow a 0 = a := by rfl

/-- Step recursion `oddTriplePow a (n + 1) = a * star (oddTriplePow a n) * a`. -/
theorem oddTriplePow_succ (a : A) (n : ℕ) :
    oddTriplePow a (n + 1) = a * star (oddTriplePow a n) * a := by rfl

private theorem oddTriplePow_mul_comm_aux (a : A) :
    ∀ n : ℕ, oddTriplePow a n * (star a * a) = (a * star a) * oddTriplePow a n ∧
      oddTriplePow a (n + 1) = oddTriplePow a n * (star a * a)
  | 0 => ⟨by simp [oddTriplePow, mul_assoc], by simp [oddTriplePow, mul_assoc]⟩
  | n + 1 => by
    have ih := oddTriplePow_mul_comm_aux a n
    have hcomm : (a * star a) * (oddTriplePow a n * (star a * a)) =
        oddTriplePow a n * (star a * a) * (star a * a) := by
      rw [← mul_assoc (a * star a), ih.1]
    refine ⟨ih.2 ▸ hcomm.symm, ?_⟩
    calc
      oddTriplePow a (n + 2) = a * star (oddTriplePow a n * (star a * a)) * a := by
        rw [oddTriplePow_succ, ih.2]
      _ = (a * star a) * oddTriplePow a (n + 1) := by
        simp only [oddTriplePow_succ, star_mul, star_star, mul_assoc]
      _ = oddTriplePow a (n + 1) * (star a * a) := by rw [ih.2, hcomm]

/-- Step recurrence `oddTriplePow a (n + 1) = oddTriplePow a n * (star a * a)`, avoiding `0`-th
powers in non-unital rings. -/
theorem oddTriplePow_eq_mul_pow (a : A) (n : ℕ) :
    oddTriplePow a (n + 1) = oddTriplePow a n * (star a * a) :=
  (oddTriplePow_mul_comm_aux a n).2

private theorem oddTriplePow_mul_star_oddTriplePow (a : A) (k l : ℕ) :
    oddTriplePow a k * star (oddTriplePow a l) = oddTriplePow a (k + l) * star a := by
  induction l generalizing k with
  | zero => simp [oddTriplePow]
  | succ l ih =>
    calc
      oddTriplePow a k * star (oddTriplePow a (l + 1))
        = (oddTriplePow a k * (star a * a)) * star (oddTriplePow a l) := by
          rw [oddTriplePow_eq_mul_pow]; simp only [star_mul, star_star, mul_assoc]
      _ = oddTriplePow a ((k + 1) + l) * star a := by
          rw [← oddTriplePow_eq_mul_pow, ih (k + 1)]
      _ = oddTriplePow a (k + (l + 1)) * star a := by rw [add_assoc, add_comm 1 l]

private theorem oddTriplePow_mul_star_mul_oddTriplePow (a : A) (k l m : ℕ) :
    oddTriplePow a k * star (oddTriplePow a l) * oddTriplePow a m =
      oddTriplePow a (k + l + m + 1) := by
  rw [oddTriplePow_mul_star_oddTriplePow]
  induction m with
  | zero => simp only [oddTriplePow_zero, add_zero, mul_assoc, ← oddTriplePow_eq_mul_pow]
  | succ m ih =>
    rw [oddTriplePow_eq_mul_pow, ← mul_assoc _ (oddTriplePow a m), ih,
      ← oddTriplePow_eq_mul_pow, show k + l + m + 1 + 1 = k + l + (m + 1) + 1 by omega]

/-- Power-associativity of odd triple powers in a C*-algebra (for `0`-based index `k` representing
`a^{[2k+1]}`): `{a^{[2k+1]}, a^{[2l+1]}, a^{[2m+1]}} = a^{[2(k+l+m+1)+1]}`. -/
theorem tripleProd_oddTriplePow (a : A) (k l m : ℕ) :
    tripleProd (oddTriplePow a k) (oddTriplePow a l) (oddTriplePow a m) =
      oddTriplePow a (k + l + m + 1) := by
  have h2 : (2⁻¹ : ℂ) * 2 = 1 := by norm_num
  rw [tripleProd, oddTriplePow_mul_star_mul_oddTriplePow, oddTriplePow_mul_star_mul_oddTriplePow,
    show m + l + k + 1 = k + l + m + 1 by omega,
    ← two_smul ℂ (oddTriplePow a (k + l + m + 1)), smul_smul, h2, one_smul]

end TripleProduct

section TripleCubeRoot

open Filter Topology

private noncomputable def cubeRootApproxFn (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  t / (t + ((n + 1 : ℝ≥0)⁻¹)) ^ (4 / 3 : ℝ)

private lemma cubeRootApproxFn_zero (n : ℕ) : cubeRootApproxFn n 0 = 0 := by
  simp [cubeRootApproxFn]

private lemma continuous_cubeRootApproxFn (n : ℕ) : Continuous (cubeRootApproxFn n) := by
  unfold cubeRootApproxFn
  exact Continuous.div continuous_id (by fun_prop) fun _ ↦
    ne_of_gt (NNReal.rpow_pos (by positivity))

private lemma cubeRootApproxFn_monotone (t : ℝ≥0) :
    Monotone (fun n : ℕ ↦ cubeRootApproxFn n t) := by
  intro m n hmn
  unfold cubeRootApproxFn
  by_cases ht : t = 0
  · subst ht; simp
  · refine div_le_div_of_nonneg_left t.2 (NNReal.rpow_pos (by positivity)) ?_
    exact NNReal.rpow_le_rpow (add_le_add_right (inv_anti₀ (by positivity) (by gcongr)) t)
      (by norm_num)

private lemma cubeRootApproxFn_uniform_cauchy (R : ℝ≥0) :
    ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : ℝ≥0, t ≤ R →
      t * (cubeRootApproxFn m t - cubeRootApproxFn n t) ^ 2 ≤ ε := by
  intro ε hε
  have hmono : ∀ t : ℝ≥0, Monotone (fun n : ℕ ↦ t ^ (1 / 2 : ℝ) * cubeRootApproxFn n t) :=
    fun t _ _ hmn ↦
      mul_le_mul_of_nonneg_left (cubeRootApproxFn_monotone t hmn) (NNReal.coe_nonneg _)
  have hcont : ∀ n : ℕ, Continuous (fun t : ℝ≥0 ↦ t ^ (1 / 2 : ℝ) * cubeRootApproxFn n t) :=
    fun n ↦ (NNReal.continuous_rpow_const (by norm_num)).mul (continuous_cubeRootApproxFn n)
  have htend : ∀ t : ℝ≥0,
      Tendsto (fun n : ℕ ↦ t ^ (1 / 2 : ℝ) * cubeRootApproxFn n t) atTop
        (𝓝 (t ^ (1 / 6 : ℝ))) := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp [cubeRootApproxFn]
    · have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) :=
        NNReal.tendsto_coe.mp (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hbase : Tendsto (fun n : ℕ ↦ t + (n + 1 : ℝ≥0)⁻¹) atTop (𝓝 t) := by
        simpa [add_zero] using tendsto_const_nhds.add hinv
      have hpow : Tendsto (fun n : ℕ ↦ (t + (n + 1 : ℝ≥0)⁻¹) ^ (4 / 3 : ℝ)) atTop
          (𝓝 (t ^ (4 / 3 : ℝ))) :=
        (NNReal.continuous_rpow_const (by norm_num)).continuousAt.tendsto.comp hbase
      have hdiv : Tendsto (fun n : ℕ ↦ cubeRootApproxFn n t) atTop (𝓝 (t / t ^ (4 / 3 : ℝ))) :=
        tendsto_const_nhds.div hpow (ne_of_gt (NNReal.rpow_pos (pos_iff_ne_zero.mpr ht)))
      have hmul : Tendsto (fun n : ℕ ↦ t ^ (1 / 2 : ℝ) * cubeRootApproxFn n t) atTop
          (𝓝 (t ^ (1 / 2 : ℝ) * (t / t ^ (4 / 3 : ℝ)))) :=
        tendsto_const_nhds.mul hdiv
      have hlim : t ^ (1 / 2 : ℝ) * (t / t ^ (4 / 3 : ℝ)) = t ^ (1 / 6 : ℝ) := by
        nth_rw 2 [← NNReal.rpow_one t]
        rw [← NNReal.rpow_sub ht, ← NNReal.rpow_add ht]; norm_num
      rwa [hlim] at hmul
  have hdini : TendstoUniformlyOn
      (fun n : ℕ ↦ fun t : ℝ≥0 ↦ ((t ^ (1 / 2 : ℝ) * cubeRootApproxFn n t : ℝ≥0) : ℝ))
      (fun t : ℝ≥0 ↦ ((t ^ (1 / 6 : ℝ) : ℝ≥0) : ℝ)) atTop (Set.Icc 0 R) :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
      (fun n ↦ (NNReal.continuous_coe.comp (hcont n)).continuousOn)
      (fun t _ _ _ hmn ↦ NNReal.coe_le_coe.mpr (hmono t hmn))
      (NNReal.continuous_coe.comp (NNReal.continuous_rpow_const (by norm_num))).continuousOn
      (fun t _ ↦ NNReal.tendsto_coe.mpr (htend t))
  rw [Metric.tendstoUniformlyOn_iff] at hdini
  obtain ⟨N, hN⟩ :=
    (hdini (Real.sqrt (ε : ℝ) / 2) (half_pos (Real.sqrt_pos.mpr hε))).exists_forall_of_atTop
  refine ⟨N, fun m hm n hn t ht ↦ NNReal.coe_le_coe.mp ?_⟩
  have hm_bd := hN m hm t ⟨t.2, ht⟩
  have hn_bd := hN n hn t ⟨t.2, ht⟩
  rw [Real.dist_eq, abs_sub_comm] at hm_bd
  rw [Real.dist_eq] at hn_bd
  have hdiff : |((t ^ (1 / 2 : ℝ) * cubeRootApproxFn m t : ℝ≥0) : ℝ) -
      ((t ^ (1 / 2 : ℝ) * cubeRootApproxFn n t : ℝ≥0) : ℝ)| < Real.sqrt (ε : ℝ) :=
    (abs_sub_le _ ((t ^ (1 / 6 : ℝ) : ℝ≥0) : ℝ) _).trans_lt
      ((add_lt_add hm_bd hn_bd).trans_eq (add_halves _))
  have htsqrt : (t : ℝ) = ((t ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ) ^ 2 := by
    norm_cast; rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]; norm_num
  have hsub_le : ((cubeRootApproxFn m t - cubeRootApproxFn n t : ℝ≥0) : ℝ) ^ 2 ≤
      ((cubeRootApproxFn m t : ℝ) - (cubeRootApproxFn n t : ℝ)) ^ 2 := by
    rcases le_total (cubeRootApproxFn m t) (cubeRootApproxFn n t) with hle | hle
    · simp [tsub_eq_zero_of_le hle, sq_nonneg]
    · rw [NNReal.coe_sub hle]
  have hfactor : ((t * (cubeRootApproxFn m t - cubeRootApproxFn n t) ^ 2 : ℝ≥0) : ℝ) ≤
      (((t ^ (1 / 2 : ℝ) * cubeRootApproxFn m t : ℝ≥0) : ℝ) -
        ((t ^ (1 / 2 : ℝ) * cubeRootApproxFn n t : ℝ≥0) : ℝ)) ^ 2 := by
    calc
      ((t * (cubeRootApproxFn m t - cubeRootApproxFn n t) ^ 2 : ℝ≥0) : ℝ)
        = ((t ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ) ^ 2 *
            ((cubeRootApproxFn m t - cubeRootApproxFn n t : ℝ≥0) : ℝ) ^ 2 := by
          rw [NNReal.coe_mul, NNReal.coe_pow, htsqrt]
      _ ≤ ((t ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ) ^ 2 *
            ((cubeRootApproxFn m t : ℝ) - (cubeRootApproxFn n t : ℝ)) ^ 2 := by gcongr
      _ = (((t ^ (1 / 2 : ℝ) * cubeRootApproxFn m t : ℝ≥0) : ℝ) -
            ((t ^ (1 / 2 : ℝ) * cubeRootApproxFn n t : ℝ≥0) : ℝ)) ^ 2 := by push_cast; ring
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hdiff.le 2
  rw [sq_abs, Real.sq_sqrt (NNReal.coe_nonneg ε)] at hpow
  exact hfactor.trans hpow

private noncomputable def tripleCubeRootApprox {A : Type*} [NonUnitalCStarAlgebra A]
    (a : A) (n : ℕ) : A :=
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  a * cfcₙ (cubeRootApproxFn n) (star a * a)

private lemma tripleCubeRootApprox_cauchySeq {A : Type*} [NonUnitalCStarAlgebra A] (a : A) :
    CauchySeq (tripleCubeRootApprox a) := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let p : A := star a * a
  have hp : 0 ≤ p := star_mul_self_nonneg a
  have hdiff_norm : ∀ m n : ℕ, ‖tripleCubeRootApprox a m - tripleCubeRootApprox a n‖ ^ 2 ≤
      ‖cfcₙ (fun t : ℝ ↦ t * ((cubeRootApproxFn m t.toNNReal : ℝ) -
        (cubeRootApproxFn n t.toNNReal : ℝ)) ^ 2) p‖ := by
    intro m n
    let f : ℝ≥0 → ℝ≥0 := cubeRootApproxFn m
    let g : ℝ≥0 → ℝ≥0 := cubeRootApproxFn n
    have hsf : IsSelfAdjoint (cfcₙ f p) := IsSelfAdjoint.of_nonneg cfcₙ_nonneg_of_predicate
    have hsg : IsSelfAdjoint (cfcₙ g p) := IsSelfAdjoint.of_nonneg cfcₙ_nonneg_of_predicate
    have hmul : star (tripleCubeRootApprox a m - tripleCubeRootApprox a n) *
        (tripleCubeRootApprox a m - tripleCubeRootApprox a n) =
        (cfcₙ f p - cfcₙ g p) * p * (cfcₙ f p - cfcₙ g p) := by
      change star (a * cfcₙ f p - a * cfcₙ g p) * (a * cfcₙ f p - a * cfcₙ g p) = _
      rw [← mul_sub, star_mul, (hsf.sub hsg).star_eq]
      simp only [mul_assoc, p]
    let d : ℝ → ℝ := fun t ↦ (f t.toNNReal : ℝ) - (g t.toNNReal : ℝ)
    have hfm_cont : Continuous (fun t : ℝ ↦ (f t.toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp ((continuous_cubeRootApproxFn m).comp continuous_real_toNNReal)
    have hgn_cont : Continuous (fun t : ℝ ↦ (g t.toNNReal : ℝ)) :=
      NNReal.continuous_coe.comp ((continuous_cubeRootApproxFn n).comp continuous_real_toNNReal)
    have hfm0 : (fun t : ℝ ↦ (f t.toNNReal : ℝ)) 0 = 0 := by simp [f, cubeRootApproxFn_zero]
    have hgn0 : (fun t : ℝ ↦ (g t.toNNReal : ℝ)) 0 = 0 := by simp [g, cubeRootApproxFn_zero]
    have hdiff_real : cfcₙ f p - cfcₙ g p = cfcₙ d p := by
      rw [cfcₙ_nnreal_eq_real f p hp, cfcₙ_nnreal_eq_real g p hp,
        ← cfcₙ_sub (fun t : ℝ ↦ (f t.toNNReal : ℝ)) (fun t : ℝ ↦ (g t.toNNReal : ℝ)) p
          hfm_cont.continuousOn hfm0 hgn_cont.continuousOn hgn0]
    have hprod_real : (cfcₙ f p - cfcₙ g p) * p * (cfcₙ f p - cfcₙ g p) =
        cfcₙ (fun t : ℝ ↦ t * (d t) ^ 2) p := by
      have hp_sa : IsSelfAdjoint p := hp.isSelfAdjoint
      have hd_cont : Continuous d := hfm_cont.sub hgn_cont
      have hd0 : d 0 = 0 := by simp [d, f, g, cubeRootApproxFn_zero]
      rw [hdiff_real]
      nth_rw 2 [← cfcₙ_id ℝ p]
      rw [← cfcₙ_mul d id p hd_cont.continuousOn hd0 continuous_id.continuousOn rfl,
        ← cfcₙ_mul (fun x : ℝ ↦ d x * id x) d p
          (hd_cont.mul continuous_id).continuousOn (by simp [hd0]) hd_cont.continuousOn hd0]
      exact cfcₙ_congr fun t _ ↦ by dsimp; ring
    rw [sq, ← CStarRing.norm_star_mul_self, hmul, hprod_real]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hε2 : (0 : ℝ≥0) < ⟨ε ^ 2 / 2, by positivity⟩ := by change 0 < ε ^ 2 / 2; positivity
  obtain ⟨N, hN⟩ := cubeRootApproxFn_uniform_cauchy ‖p‖₊ ⟨ε ^ 2 / 2, by positivity⟩ hε2
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hbound : ‖cfcₙ (fun t : ℝ ↦ t * ((cubeRootApproxFn m t.toNNReal : ℝ) -
      (cubeRootApproxFn n t.toNNReal : ℝ)) ^ 2) p‖ ≤ ε ^ 2 / 2 := by
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg p hp t ht
    have ht_le : t.toNNReal ≤ ‖p‖₊ :=
      CStarAlgebra.le_nnNorm_of_mem_quasispectrum
        ((QuasispectrumRestricts.nnreal_of_nonneg hp).apply_mem ht)
    rw [Real.norm_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
    rcases le_total (cubeRootApproxFn n t.toNNReal) (cubeRootApproxFn m t.toNNReal) with
      hle | hle
    · have hle' : ((t.toNNReal * (cubeRootApproxFn m t.toNNReal -
          cubeRootApproxFn n t.toNNReal) ^ 2 : ℝ≥0) : ℝ) ≤ ε ^ 2 / 2 :=
        NNReal.coe_le_coe.mpr (hN m hm n hn t.toNNReal ht_le)
      push_cast at hle'
      rwa [NNReal.coe_sub hle, Real.coe_toNNReal _ ht0] at hle'
    · have hle' : ((t.toNNReal * (cubeRootApproxFn n t.toNNReal -
          cubeRootApproxFn m t.toNNReal) ^ 2 : ℝ≥0) : ℝ) ≤ ε ^ 2 / 2 :=
        NNReal.coe_le_coe.mpr (hN n hn m hm t.toNNReal ht_le)
      push_cast at hle'
      rw [NNReal.coe_sub hle, Real.coe_toNNReal _ ht0] at hle'
      simpa [sub_sq_comm] using hle'
  have hsq : ‖tripleCubeRootApprox a m - tripleCubeRootApprox a n‖ ^ 2 < ε ^ 2 :=
    (hdiff_norm m n).trans_lt (hbound.trans_lt (by linarith [sq_pos_of_pos hε]))
  nlinarith [norm_nonneg (tripleCubeRootApprox a m - tripleCubeRootApprox a n)]

/-- The triple cube root `a^{[1/3]}` in a non-unital C*-algebra `A`, defined as the norm limit of
`a * g_n(star a * a)` where `g_n(t) = t / (t + (n + 1)⁻¹) ^ (4 / 3)`. -/
@[irreducible]
noncomputable def tripleCubeRoot {A : Type*} [NonUnitalCStarAlgebra A] (a : A) : A :=
  limUnder atTop (tripleCubeRootApprox a)

private lemma tendsto_tripleCubeRootApprox {A : Type*} [NonUnitalCStarAlgebra A] (a : A) :
    Tendsto (tripleCubeRootApprox a) atTop (𝓝 (tripleCubeRoot a)) := by
  unfold tripleCubeRoot
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (tripleCubeRootApprox_cauchySeq a))

private lemma cfcₙ_real_mul_eq_zero_of_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    {p b : A} (hp_sa : IsSelfAdjoint p) (hpb : p * b = 0)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : f 0 = 0) :
    cfcₙ f p * b = 0 := by
  rw [cfcₙ_real_eq_complex]
  have _ : CompactSpace (quasispectrum ℂ p) :=
    NonUnitalContinuousFunctionalCalculus.compactSpace_quasispectrum p
  let φ : C(quasispectrum ℂ p, ℂ)₀ →⋆ₙₐ[ℂ] A := cfcₙHom hp_sa.isStarNormal
  have hid : φ (.id (quasispectrum ℂ p)) * b = 0 := by
    rw [cfcₙHom_id hp_sa.isStarNormal, hpb]
  have hstar_id : φ (star (.id (quasispectrum ℂ p))) * b = 0 := by
    rw [map_star, cfcₙHom_id hp_sa.isStarNormal, hp_sa.star_eq, hpb]
  let g : C(quasispectrum ℂ p, ℂ)₀ :=
    ⟨⟨fun z : quasispectrum ℂ p ↦ (f (z : ℂ).re : ℂ),
      Complex.continuous_ofReal.comp (hf.comp (Complex.continuous_re.comp continuous_subtype_val))⟩,
      by simp [hf0]⟩
  have hcfc : cfcₙ (fun x : ℂ ↦ (f x.re : ℂ)) p = φ g := by
    rw [cfcₙ_apply (fun x : ℂ ↦ (f x.re : ℂ)) p
      (Complex.continuous_ofReal.comp (hf.comp Complex.continuous_re)).continuousOn
      (by simp [hf0]) hp_sa.isStarNormal]
    rfl
  rw [hcfc]
  exact ContinuousMapZero.nonUnitalStarAlgHom_apply_mul_eq_zero φ b hid hstar_id
    (cfcₙHom_continuous hp_sa.isStarNormal) g

/-- Left zero-product preservation for the triple cube root: `a * b = 0 → a^{[1/3]} * b = 0`. -/
theorem tripleCubeRoot_mul_eq_zero_of_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    {a b : A} (hab : a * b = 0) : tripleCubeRoot a * b = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have hp0 : 0 ≤ star a * a := star_mul_self_nonneg a
  have hpb : (star a * a) * b = 0 := by rw [mul_assoc, hab, mul_zero]
  have happrox : ∀ n : ℕ, tripleCubeRootApprox a n * b = 0 := fun n ↦ by
    dsimp [tripleCubeRootApprox]
    rw [cfcₙ_nnreal_eq_real (cubeRootApproxFn n) (star a * a) hp0, mul_assoc,
      cfcₙ_real_mul_eq_zero_of_mul_eq_zero (IsSelfAdjoint.star_mul_self a) hpb
        (fun x : ℝ ↦ (cubeRootApproxFn n x.toNNReal : ℝ))
        (NNReal.continuous_coe.comp
          ((continuous_cubeRootApproxFn n).comp continuous_real_toNNReal))
        (by simp [cubeRootApproxFn_zero]),
      mul_zero]
  exact tendsto_nhds_unique ((tendsto_tripleCubeRootApprox a).mul tendsto_const_nhds)
    (by simp [happrox])

/-- Right zero-product preservation for the triple cube root: `a * b = 0 → a * b^{[1/3]} = 0`. -/
theorem mul_tripleCubeRoot_eq_zero_of_mul_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    {a b : A} (hab : a * b = 0) : a * tripleCubeRoot b = 0 := by
  have happrox : ∀ n : ℕ, a * tripleCubeRootApprox b n = 0 := fun n ↦ by
    dsimp [tripleCubeRootApprox]; rw [← mul_assoc, hab, zero_mul]
  exact tendsto_nhds_unique (tendsto_const_nhds.mul (tendsto_tripleCubeRootApprox b))
    (by simp [happrox])

/-- Two-sided zero-product preservation for the triple cube root:
`a * b = 0 → a^{[1/3]} * b^{[1/3]} = 0`. -/
theorem tripleCubeRoot_mul_tripleCubeRoot_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    {a b : A} (hab : a * b = 0) : tripleCubeRoot a * tripleCubeRoot b = 0 :=
  tripleCubeRoot_mul_eq_zero_of_mul_eq_zero (mul_tripleCubeRoot_eq_zero_of_mul_eq_zero hab)

private lemma real_one_sub_pow_four_bound {t e : ℝ} (ht : 0 ≤ t) (he : 0 < e) :
    t * (1 - (t / (t + e)) ^ 4) ^ 2 ≤ 4 * e := by
  have hte : 0 < t + e := by linarith
  set s : ℝ := t / (t + e)
  have hs0 : 0 ≤ s := div_nonneg ht hte.le
  have hs1 : s ≤ 1 := (div_le_one hte).mpr (by linarith)
  have h1s : 1 - s = e / (t + e) := by dsimp [s]; field_simp; ring
  have hpow : 1 - s ^ 4 = (1 - s) * (1 + s + s ^ 2 + s ^ 3) := by ring
  have h0_le : 0 ≤ 1 - s ^ 4 := by rw [hpow]; exact mul_nonneg (by linarith) (by positivity)
  have hs3 : 0 ≤ s ^ 3 := by positivity
  have hsum4 : 1 + s + s ^ 2 + s ^ 3 ≤ 4 := by nlinarith [sq_nonneg s]
  have hsub_le : 1 - s ^ 4 ≤ 4 * (e / (t + e)) := by
    rw [hpow, h1s, mul_comm 4]
    exact mul_le_mul_of_nonneg_left hsum4 (div_nonneg he.le hte.le)
  have hsq : (1 - s ^ 4) ^ 2 ≤ (4 * (e / (t + e))) ^ 2 := pow_le_pow_left₀ h0_le hsub_le 2
  have hte_sq : 0 < (t + e) ^ 2 := sq_pos_of_pos hte
  have hamgm : 4 * t * e ≤ (t + e) ^ 2 := by nlinarith [sq_nonneg (t - e)]
  have hmain : t * (4 * (e / (t + e))) ^ 2 ≤ 4 * e := by
    have heq : t * (4 * (e / (t + e))) ^ 2 = (16 * t * e ^ 2) / (t + e) ^ 2 := by
      field_simp; ring
    rw [heq, div_le_iff₀ hte_sq]; nlinarith
  exact (mul_le_mul_of_nonneg_left hsq ht).trans hmain

/-- Fundamental triple cube root identity `a^{[1/3]} * (a^{[1/3]})^* * a^{[1/3]} = a`. -/
theorem tripleCubeRoot_mul_star_mul {A : Type*} [NonUnitalCStarAlgebra A] (a : A) :
    tripleCubeRoot a * star (tripleCubeRoot a) * tripleCubeRoot a = a := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  let p : A := star a * a
  have hp : 0 ≤ p := star_mul_self_nonneg a
  have hp_sa : IsSelfAdjoint p := hp.isSelfAdjoint
  let b : ℕ → A := tripleCubeRootApprox a
  have hb_lim : Tendsto b atTop (𝓝 (tripleCubeRoot a)) := tendsto_tripleCubeRootApprox a
  have hcube_lim : Tendsto (fun n ↦ b n * star (b n) * b n) atTop
      (𝓝 (tripleCubeRoot a * star (tripleCubeRoot a) * tripleCubeRoot a)) :=
    (hb_lim.mul hb_lim.star).mul hb_lim
  have hcube_to_a : Tendsto (fun n ↦ b n * star (b n) * b n) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n : ℕ, ‖b n * star (b n) * b n - a‖ ^ 2 ≤ 4 / ((n : ℝ) + 1) := by
      intro n
      let g : ℝ≥0 → ℝ≥0 := cubeRootApproxFn n
      have hg_sa : IsSelfAdjoint (cfcₙ g p) := IsSelfAdjoint.of_nonneg cfcₙ_nonneg_of_predicate
      have hg_cont : Continuous g := continuous_cubeRootApproxFn n
      have hg0 : g 0 = 0 := cubeRootApproxFn_zero n
      let w : ℝ≥0 → ℝ≥0 := fun t ↦ t * g t ^ 3
      have hw_cont : Continuous w := continuous_id.mul (hg_cont.pow 3)
      have hw0 : w 0 = 0 := by simp [w]
      have hcube_eq : b n * star (b n) * b n = a * cfcₙ w p := by
        have hgp : cfcₙ g p * cfcₙ g p * p * cfcₙ g p = cfcₙ w p := by
          have h1 : cfcₙ g p * cfcₙ g p = cfcₙ (fun t : ℝ≥0 ↦ g t * g t) p :=
            (cfcₙ_mul g g p hg_cont.continuousOn hg0 hg_cont.continuousOn hg0).symm
          have h2 : cfcₙ (fun t : ℝ≥0 ↦ g t * g t) p * p =
              cfcₙ (fun t : ℝ≥0 ↦ (g t * g t) * id t) p := by
            nth_rw 2 [← cfcₙ_id ℝ≥0 p]
            exact (cfcₙ_mul (fun t : ℝ≥0 ↦ g t * g t) id p
              (hg_cont.mul hg_cont).continuousOn (by simp [hg0])
              continuous_id.continuousOn rfl).symm
          have h3 : cfcₙ (fun t : ℝ≥0 ↦ (g t * g t) * id t) p * cfcₙ g p = cfcₙ w p := by
            rw [← cfcₙ_mul (fun t : ℝ≥0 ↦ (g t * g t) * id t) g p
              ((hg_cont.mul hg_cont).mul continuous_id).continuousOn (by simp [hg0])
              hg_cont.continuousOn hg0]
            exact cfcₙ_congr fun t _ ↦ by dsimp [w]; ring
          rw [h1, h2, h3]
        calc
          b n * star (b n) * b n
            = a * cfcₙ g p * (cfcₙ g p * star a) * (a * cfcₙ g p) := by
              simp only [b, tripleCubeRootApprox, g, p, star_mul, hg_sa.star_eq]
          _ = a * (cfcₙ g p * cfcₙ g p * (star a * a) * cfcₙ g p) := by simp only [mul_assoc]
          _ = a * cfcₙ w p := by rw [← hgp]
      let c : A := cfcₙ w p
      have hc_sa : IsSelfAdjoint c := IsSelfAdjoint.of_nonneg cfcₙ_nonneg_of_predicate
      let wR : ℝ → ℝ := fun t ↦ (w t.toNNReal : ℝ)
      have hwR_cont : Continuous wR :=
        NNReal.continuous_coe.comp (hw_cont.comp continuous_real_toNNReal)
      have hwR0 : wR 0 = 0 := by simp [wR, hw0]
      have hc_eq : c = cfcₙ wR p := cfcₙ_nnreal_eq_real w p hp
      have hstar_mul : star (b n * star (b n) * b n - a) * (b n * star (b n) * b n - a) =
          cfcₙ (fun t : ℝ ↦ t * (1 - wR t) ^ 2) p := by
        have hexpand : star (a * c - a) * (a * c - a) = c * p * c - c * p - p * c + p := by
          rw [star_sub, star_mul, hc_sa.star_eq]; simp only [sub_mul, mul_sub, mul_assoc, p]; abel
        have hcfc_eq : c * p * c - c * p - p * c + p =
            cfcₙ (fun t : ℝ ↦ t * (1 - wR t) ^ 2) p := by
          let f1 : ℝ → ℝ := fun t ↦ wR t * id t
          let f2 : ℝ → ℝ := fun t ↦ id t * wR t
          let f3 : ℝ → ℝ := fun t ↦ f1 t * wR t
          have hf1 : Continuous f1 := hwR_cont.mul continuous_id
          have hf2 : Continuous f2 := continuous_id.mul hwR_cont
          have hf3 : Continuous f3 := hf1.mul hwR_cont
          have hcp : c * p = cfcₙ f1 p := by
            rw [hc_eq]; nth_rw 2 [← cfcₙ_id ℝ p]
            exact (cfcₙ_mul wR id p hwR_cont.continuousOn hwR0 continuous_id.continuousOn rfl).symm
          have hpc : p * c = cfcₙ f2 p := by
            rw [hc_eq]; nth_rw 1 [← cfcₙ_id ℝ p]
            exact (cfcₙ_mul id wR p continuous_id.continuousOn rfl hwR_cont.continuousOn hwR0).symm
          have hcpc : c * p * c = cfcₙ f3 p := by
            rw [hcp, hc_eq]
            exact (cfcₙ_mul f1 wR p hf1.continuousOn (by simp [f1])
              hwR_cont.continuousOn hwR0).symm
          rw [hcpc, hcp, hpc]
          nth_rw 4 [← cfcₙ_id ℝ p]
          rw [← cfcₙ_sub f3 f1 p hf3.continuousOn (by simp [f1, f3, hwR0])
              hf1.continuousOn (by simp [f1]),
            ← cfcₙ_sub (fun x ↦ f3 x - f1 x) f2 p (hf3.sub hf1).continuousOn
              (by simp [f1, f3, hwR0]) hf2.continuousOn (by simp [f2]),
            ← cfcₙ_add (fun x ↦ (f3 x - f1 x) - f2 x) id p ((hf3.sub hf1).sub hf2).continuousOn
              (by simp [f1, f2, f3, hwR0]) continuous_id.continuousOn rfl]
          exact cfcₙ_congr fun t _ ↦ by dsimp [f1, f2, f3]; ring
        rw [hcube_eq]
        exact hexpand.trans hcfc_eq
      rw [sq, ← CStarRing.norm_star_mul_self, hstar_mul]
      refine norm_cfcₙ_le fun t ht ↦ ?_
      have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg p hp t ht
      rw [Real.norm_of_nonneg (mul_nonneg ht0 (sq_nonneg _))]
      have hwR_val : wR t = (t / (t + ((n : ℝ) + 1)⁻¹)) ^ 4 := by
        change ((t.toNNReal * (cubeRootApproxFn n t.toNNReal) ^ 3 : ℝ≥0) : ℝ) = _
        have hpos : 0 < t + ((n : ℝ) + 1)⁻¹ := by positivity
        unfold cubeRootApproxFn
        push_cast
        rw [Real.coe_toNNReal t ht0]
        have hrpow3 : ((t + ((n : ℝ) + 1)⁻¹) ^ (4 / 3 : ℝ)) ^ 3 =
            (t + ((n : ℝ) + 1)⁻¹) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
        rw [div_pow, hrpow3, div_pow, ← mul_div_assoc, ← pow_succ']
      rw [hwR_val]
      simpa [div_eq_mul_inv] using
        real_one_sub_pow_four_bound ht0 (show 0 < ((n : ℝ) + 1)⁻¹ by positivity)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ Real.le_sqrt_of_sq_le (hnorm_sq n)) ?_
    have h0 : Tendsto (fun n : ℕ ↦ 4 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [mul_zero, div_eq_mul_inv] using
        tendsto_const_nhds (x := (4 : ℝ)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at hsqrt
  exact tendsto_nhds_unique hcube_lim hcube_to_a

/-- Triple product cube identity `{a^{[1/3]}, a^{[1/3]}, a^{[1/3]}} = a`. -/
theorem tripleProd_tripleCubeRoot {A : Type*} [NonUnitalCStarAlgebra A] (a : A) :
    tripleProd (tripleCubeRoot a) (tripleCubeRoot a) (tripleCubeRoot a) = a := by
  rw [tripleProd_self_outer, tripleCubeRoot_mul_star_mul]

end TripleCubeRoot

/-! ### 3. Local / 2-local homomorphisms, orthogonality, zero products, and representations -/

section LocalDefs

variable {A B C : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

/-- A map `T : A → B` between C*-algebras is a *local homomorphism* if at every `a : A` it
agrees with some non-unital `ℂ`-algebra homomorphism `Φ : A →ₙₐ[ℂ] B`. -/
def IsLocalHom (T : A → B) : Prop := ∀ a : A, ∃ Φ : A →ₙₐ[ℂ] B, T a = Φ a

/-- Definitional unfolding of `IsLocalHom`. -/
theorem isLocalHom_def (T : A → B) : IsLocalHom T = (∀ a, ∃ Φ : A →ₙₐ[ℂ] B, T a = Φ a) := by rfl

@[simp, grind =]
theorem isLocalHom_iff (T : A → B) : IsLocalHom T ↔ ∀ a : A, ∃ Φ : A →ₙₐ[ℂ] B, T a = Φ a := Iff.rfl

/-- A map `T : A → B` between C*-algebras is a *local star homomorphism* if at every `a : A` it
agrees with some non-unital `ℂ`-star-algebra homomorphism `Φ : A →⋆ₙₐ[ℂ] B`. -/
def IsLocalStarHom (T : A → B) : Prop := ∀ a : A, ∃ Φ : A →⋆ₙₐ[ℂ] B, T a = Φ a

/-- Definitional unfolding of `IsLocalStarHom`. -/
theorem isLocalStarHom_def (T : A → B) :
    IsLocalStarHom T = (∀ a : A, ∃ Φ : A →⋆ₙₐ[ℂ] B, T a = Φ a) := by rfl

@[simp, grind =]
theorem isLocalStarHom_iff (T : A → B) :
    IsLocalStarHom T ↔ ∀ a : A, ∃ Φ : A →⋆ₙₐ[ℂ] B, T a = Φ a := Iff.rfl

/-- A map `T : A → B` between C*-algebras is a *2-local homomorphism* if at every pair `a, b : A`
it agrees with some non-unital `ℂ`-algebra homomorphism `Φ : A →ₙₐ[ℂ] B`. -/
def IsTwoLocalHom (T : A → B) : Prop := ∀ a b : A, ∃ Φ : A →ₙₐ[ℂ] B, T a = Φ a ∧ T b = Φ b

/-- Definitional unfolding of `IsTwoLocalHom`. -/
theorem isTwoLocalHom_def (T : A → B) :
    IsTwoLocalHom T = (∀ a b : A, ∃ Φ : A →ₙₐ[ℂ] B, T a = Φ a ∧ T b = Φ b) := by rfl

@[simp, grind =]
theorem isTwoLocalHom_iff (T : A → B) :
    IsTwoLocalHom T ↔ ∀ a b : A, ∃ Φ : A →ₙₐ[ℂ] B, T a = Φ a ∧ T b = Φ b := Iff.rfl

/-- A map `T : A → B` between C*-algebras is a *2-local star homomorphism* if at every pair
`a, b : A` it agrees with some non-unital `ℂ`-star-algebra homomorphism `Φ : A →⋆ₙₐ[ℂ] B`. -/
def IsTwoLocalStarHom (T : A → B) : Prop := ∀ a b : A, ∃ Φ : A →⋆ₙₐ[ℂ] B, T a = Φ a ∧ T b = Φ b

/-- Definitional unfolding of `IsTwoLocalStarHom`. -/
theorem isTwoLocalStarHom_def (T : A → B) :
    IsTwoLocalStarHom T = (∀ a b : A, ∃ Φ : A →⋆ₙₐ[ℂ] B, T a = Φ a ∧ T b = Φ b) := by rfl

@[simp, grind =]
theorem isTwoLocalStarHom_iff (T : A → B) :
    IsTwoLocalStarHom T ↔ ∀ a b : A, ∃ Φ : A →⋆ₙₐ[ℂ] B, T a = Φ a ∧ T b = Φ b := Iff.rfl

/-- Two elements `a, b` of a C*-algebra `A` are *orthogonal* (`a ⊥ b`) if
`a * star b = 0` and `star b * a = 0`. -/
def AreOrthogonal (a b : A) : Prop := a * star b = 0 ∧ star b * a = 0

/-- Definitional unfolding of `AreOrthogonal`. -/
theorem areOrthogonal_def (a b : A) :
    AreOrthogonal a b = (a * star b = 0 ∧ star b * a = 0) := by rfl

@[simp, grind =]
theorem areOrthogonal_iff (a b : A) :
    AreOrthogonal a b ↔ a * star b = 0 ∧ star b * a = 0 := Iff.rfl

/-- A map `f : A → B` is *orthogonality preserving on a subset `U : Set A`* if
`AreOrthogonal a b → AreOrthogonal (f a) (f b)` for all `a, b ∈ U`. -/
def IsOrthogonalityPreservingOn (f : A → B) (U : Set A) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, AreOrthogonal a b → AreOrthogonal (f a) (f b)

/-- Definitional unfolding of `IsOrthogonalityPreservingOn`. -/
theorem isOrthogonalityPreservingOn_def (f : A → B) (U : Set A) :
    IsOrthogonalityPreservingOn f U =
      (∀ a ∈ U, ∀ b ∈ U, AreOrthogonal a b → AreOrthogonal (f a) (f b)) := by rfl

@[simp, grind =]
theorem isOrthogonalityPreservingOn_iff (f : A → B) (U : Set A) :
    IsOrthogonalityPreservingOn f U ↔
      ∀ a ∈ U, ∀ b ∈ U, AreOrthogonal a b → AreOrthogonal (f a) (f b) := Iff.rfl

/-- A map `f : A → B` is *orthogonality preserving* if
`AreOrthogonal a b → AreOrthogonal (f a) (f b)` for all `a, b : A`. -/
def IsOrthogonalityPreserving (f : A → B) : Prop :=
  ∀ a b : A, AreOrthogonal a b → AreOrthogonal (f a) (f b)

/-- Definitional unfolding of `IsOrthogonalityPreserving`. -/
theorem isOrthogonalityPreserving_def (f : A → B) :
    IsOrthogonalityPreserving f = (∀ a b, AreOrthogonal a b → AreOrthogonal (f a) (f b)) := by rfl

@[simp, grind =]
theorem isOrthogonalityPreserving_iff (f : A → B) :
    IsOrthogonalityPreserving f ↔ ∀ a b : A, AreOrthogonal a b → AreOrthogonal (f a) (f b) :=
  Iff.rfl

/-- A map `f : A → B` *preserves zero products on a subset `U : Set A`* if
`a * b = 0 → f a * f b = 0` for all `a, b ∈ U`. -/
def PreservesZeroProductsOn (f : A → B) (U : Set A) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, a * b = 0 → f a * f b = 0

/-- Definitional unfolding of `PreservesZeroProductsOn`. -/
theorem preservesZeroProductsOn_def (f : A → B) (U : Set A) :
    PreservesZeroProductsOn f U = (∀ a ∈ U, ∀ b ∈ U, a * b = 0 → f a * f b = 0) := by rfl

@[simp, grind =]
theorem preservesZeroProductsOn_iff (f : A → B) (U : Set A) :
    PreservesZeroProductsOn f U ↔ ∀ a ∈ U, ∀ b ∈ U, a * b = 0 → f a * f b = 0 := Iff.rfl

/-- A map `f : A → B` *preserves zero products* if
`a * b = 0 → f a * f b = 0` for all `a, b : A`. -/
def PreservesZeroProducts (f : A → B) : Prop := ∀ a b : A, a * b = 0 → f a * f b = 0

/-- Definitional unfolding of `PreservesZeroProducts`. -/
theorem preservesZeroProducts_def (f : A → B) :
    PreservesZeroProducts f = (∀ a b : A, a * b = 0 → f a * f b = 0) := by rfl

@[simp, grind =]
theorem preservesZeroProducts_iff (f : A → B) :
    PreservesZeroProducts f ↔ ∀ a b : A, a * b = 0 → f a * f b = 0 := Iff.rfl

section Representations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded linear map `T : A →L[ℂ] (H →L[ℂ] H)` is a *2-local representation* of `A` on the
complex Hilbert space `H` if it is a 2-local homomorphism. -/
def IsTwoLocalRep (T : A →L[ℂ] (H →L[ℂ] H)) : Prop := IsTwoLocalHom T

/-- Definitional unfolding of `IsTwoLocalRep`. -/
theorem isTwoLocalRep_def (T : A →L[ℂ] (H →L[ℂ] H)) : IsTwoLocalRep T = IsTwoLocalHom T := by rfl

@[simp, grind =]
theorem isTwoLocalRep_iff (T : A →L[ℂ] (H →L[ℂ] H)) : IsTwoLocalRep T ↔ IsTwoLocalHom T := Iff.rfl

/-- A bounded linear map `T : A →L[ℂ] (H →L[ℂ] H)` is a *2-local star representation* of `A` on the
complex Hilbert space `H` if it is a 2-local star homomorphism. -/
def IsTwoLocalStarRep (T : A →L[ℂ] (H →L[ℂ] H)) : Prop := IsTwoLocalStarHom T

/-- Definitional unfolding of `IsTwoLocalStarRep`. -/
theorem isTwoLocalStarRep_def (T : A →L[ℂ] (H →L[ℂ] H)) :
    IsTwoLocalStarRep T = IsTwoLocalStarHom T := by rfl

@[simp, grind =]
theorem isTwoLocalStarRep_iff (T : A →L[ℂ] (H →L[ℂ] H)) :
    IsTwoLocalStarRep T ↔ IsTwoLocalStarHom T := Iff.rfl

end Representations

/-! ### 4. Elementary theorems of Sections 1–3 -/

/-- Every 2-local homomorphism is a local homomorphism. -/
theorem IsTwoLocalHom.isLocalHom {T : A → B} (hT : IsTwoLocalHom T) : IsLocalHom T :=
  fun a ↦ let ⟨Φ, hΦ, _⟩ := hT a a; ⟨Φ, hΦ⟩

/-- Every 2-local star homomorphism is a local star homomorphism. -/
theorem IsTwoLocalStarHom.isLocalStarHom {T : A → B} (hT : IsTwoLocalStarHom T) :
    IsLocalStarHom T := fun a ↦ let ⟨Φ, hΦ, _⟩ := hT a a; ⟨Φ, hΦ⟩

/-- Every 2-local star homomorphism is a 2-local homomorphism. -/
theorem IsTwoLocalStarHom.isTwoLocalHom {T : A → B} (hT : IsTwoLocalStarHom T) :
    IsTwoLocalHom T := fun a b ↦ let ⟨Φ, hΦa, hΦb⟩ := hT a b; ⟨Φ.toNonUnitalAlgHom, hΦa, hΦb⟩

/-- Every local star homomorphism is a local homomorphism. -/
theorem IsLocalStarHom.isLocalHom {T : A → B} (hT : IsLocalStarHom T) : IsLocalHom T :=
  fun a ↦ let ⟨Φ, hΦ⟩ := hT a; ⟨Φ.toNonUnitalAlgHom, hΦ⟩

/-- Automatic contractivity of local star homomorphisms between C*-algebras: `‖T a‖ ≤ ‖a‖`. -/
theorem IsLocalStarHom.norm_apply_le {T : A → B} (hT : IsLocalStarHom T) (a : A) : ‖T a‖ ≤ ‖a‖ :=
  let ⟨Φ, hΦ⟩ := hT a; hΦ ▸ NonUnitalStarAlgHom.norm_apply_le Φ a

/-- Automatic continuity of linear local star homomorphisms between C*-algebras. -/
theorem IsLocalStarHom.continuous {T : A →ₗ[ℂ] B} (hT : IsLocalStarHom T) : Continuous T :=
  AddMonoidHomClass.continuous_of_bound T 1 fun a ↦ by simpa only [one_mul] using hT.norm_apply_le a

/-- A linear local star homomorphism bundled as a contractive continuous linear map `A →L[ℂ] B`. -/
def IsLocalStarHom.toContinuousLinearMap {T : A →ₗ[ℂ] B} (hT : IsLocalStarHom T) : A →L[ℂ] B :=
  T.mkContinuous 1 fun a ↦ by simpa only [one_mul] using hT.norm_apply_le a

@[simp, grind =]
theorem IsLocalStarHom.toContinuousLinearMap_apply {T : A →ₗ[ℂ] B} (hT : IsLocalStarHom T)
    (a : A) : hT.toContinuousLinearMap a = T a := by rfl

/-- The operator norm of a linear local star homomorphism is at most `1`. -/
theorem IsLocalStarHom.opNorm_toContinuousLinearMap_le_one {T : A →ₗ[ℂ] B}
    (hT : IsLocalStarHom T) : ‖hT.toContinuousLinearMap‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le T zero_le_one fun a ↦ by
    simpa only [one_mul] using hT.norm_apply_le a

/-- Post-composition of a local homomorphism with a non-unital algebra homomorphism is a local
homomorphism. -/
theorem IsLocalHom.comp_hom {T : A → B} (hT : IsLocalHom T) (Φ : B →ₙₐ[ℂ] C) :
    IsLocalHom (Φ ∘ T) := fun a ↦ let ⟨Ψ, hΨ⟩ := hT a; ⟨Φ.comp Ψ, by simp [hΨ]⟩

/-- Post-composition of a local star homomorphism with a non-unital star algebra homomorphism is a
local star homomorphism. -/
theorem IsLocalStarHom.comp_starHom {T : A → B} (hT : IsLocalStarHom T) (Φ : B →⋆ₙₐ[ℂ] C) :
    IsLocalStarHom (Φ ∘ T) := fun a ↦ let ⟨Ψ, hΨ⟩ := hT a; ⟨Φ.comp Ψ, by simp [hΨ]⟩

/-- Every local star homomorphism between star-ordered C*-algebras is positive. -/
theorem IsLocalStarHom.map_nonneg [PartialOrder A] [StarOrderedRing A] [PartialOrder B]
    [StarOrderedRing B] {T : A → B} (hT : IsLocalStarHom T) {a : A} (ha : 0 ≤ a) :
    0 ≤ T a :=
  let ⟨Φ, hΦ⟩ := hT a; hΦ ▸ _root_.map_nonneg Φ ha

/-- Every linear 2-local homomorphism between C*-algebras is a Jordan homomorphism. -/
theorem IsTwoLocalHom.isJordanHom {T : A →ₗ[ℂ] B} (hT : IsTwoLocalHom T) : IsJordanHom T :=
  fun a ↦ let ⟨Φ, h1, h2⟩ := hT a (a * a); by rw [h2, map_mul, ← h1]

/-- Every linear 2-local star homomorphism between C*-algebras is a Jordan star homomorphism. -/
theorem IsTwoLocalStarHom.isJordanStarHom {T : A →ₗ[ℂ] B} (hT : IsTwoLocalStarHom T) :
    IsJordanStarHom T :=
  ⟨hT.isTwoLocalHom.isJordanHom, fun a ha ↦ let ⟨Φ, hΦ⟩ := hT.isLocalStarHom a; hΦ ▸ ha.map Φ⟩

/-- Every non-unital algebra homomorphism between C*-algebras preserves zero products. -/
theorem preservesZeroProducts_of_nonUnitalAlgHom (Φ : A →ₙₐ[ℂ] B) :
    PreservesZeroProducts Φ :=
  fun a b hab ↦ by rw [← map_mul, hab, map_zero]

/-- Every non-unital star algebra homomorphism between C*-algebras is orthogonality preserving. -/
theorem isOrthogonalityPreserving_of_nonUnitalStarAlgHom (Φ : A →⋆ₙₐ[ℂ] B) :
    IsOrthogonalityPreserving Φ :=
  fun a b ⟨h1, h2⟩ ↦
    ⟨by rw [← map_star, ← map_mul, h1, map_zero], by rw [← map_star, ← map_mul, h2, map_zero]⟩

/-- Every 2-local star homomorphism between C*-algebras is orthogonality preserving. -/
theorem IsTwoLocalStarHom.isOrthogonalityPreserving {T : A → B} (hT : IsTwoLocalStarHom T) :
    IsOrthogonalityPreserving T := fun a b hab ↦ by
  obtain ⟨Φ, hΦa, hΦb⟩ := hT a b
  simpa only [← hΦa, ← hΦb] using isOrthogonalityPreserving_of_nonUnitalStarAlgHom Φ a b hab

/-- Every 2-local homomorphism between C*-algebras preserves zero products. -/
theorem IsTwoLocalHom.preservesZeroProducts {T : A → B} (hT : IsTwoLocalHom T) :
    PreservesZeroProducts T := fun a b hab ↦ by
  obtain ⟨Φ, hΦa, hΦb⟩ := hT a b
  simpa only [← hΦa, ← hΦb] using preservesZeroProducts_of_nonUnitalAlgHom Φ a b hab

end LocalDefs

end Papers.arxiv_1312_6850
