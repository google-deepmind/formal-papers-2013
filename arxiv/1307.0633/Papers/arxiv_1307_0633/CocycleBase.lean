module
/- Source paper attribution (adapted work):
   Adapted from: Eszter Gselmann, "Notes on the characterization of derivations",
   arXiv:1307.0633 (v1), https://arxiv.org/abs/1307.0633 (to appear in Acta Sci. Math. (Szeged)).
   Copyright (c) 2013 Eszter Gselmann, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties (see
   Section 5 of CC BY 3.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Smooth.Field

/-!
# Cocycle Foundations: Uniquely Divisible Modules, Cauchy/Leibniz Differences, and Ebanks's Theorem

This module provides the core definitions and Ebanks's cocycle characterization over integral
domains for `Papers.arxiv_1307_0633`:

1. **Uniquely divisible modules (`Module.IsUniquelyDivisible`)**: unitary modules `X` over a
   semiring `A` on which scalar multiplication by every nonzero scalar `a : A` is bijective, with
   an automatic instance for modules over division rings.
2. **Cauchy differences, Leibniz differences, and Leibniz maps**: `Derivation.cauchyDiff`,
   `Derivation.leibnizDiff`, and `Derivation.IsLeibnizMap`, together with linearity properties and
   the Jessen–Karpf–Thorup / Ebanks cocycle equations $(\alpha)$–$(\zeta)$ and $(\eta)$.
3. **Ebanks's cocycle theorem on integral domains**: over an integral domain `A` and a uniquely
   `A`-divisible `A`-module `X`, a pair `(F, G) : (A × A → X) × (A × A → X)` is represented via
   `F (a, b) = f (a + b) - f a - f b` and `G (a, b) = f (a * b) - a • f b - b • f a` if and only
   if `(F, G)` satisfies equations $(\alpha)$–$(\zeta)$, proved via formal smoothness of field
   extensions over perfect prime fields applied to the localized square-zero twisted extension of
   `A` by `X`.

See `Papers.arxiv_1307_0633.Cocycle` for the positive-cone Grothendieck-ring extension, homogeneous
Cauchy cocycle characterizations, and positive-characteristic counterexamples.

## Main declarations

- `Module.IsUniquelyDivisible`, `Module.isUniquelyDivisible_iff`,
  `Module.instIsUniquelyDivisibleOfDivisionRing`
- `Derivation.cauchyDiff`, `Derivation.leibnizDiff`, `Derivation.IsLeibnizMap`
- `Derivation.IsSymmetricKernel`, `Derivation.IsAdditiveCocycle`,
  `Derivation.IsMultiplicativeCocycle`, `Derivation.IsDistributiveCocyclePair`,
  `Derivation.HasZeroCharCocycleSum`, `Derivation.IsRightHomogeneousKernel`
- `Derivation.cauchyDiff_leibnizDiff_cocycle_system`, `Derivation.ebanks_cocycle_iff`,
  `Derivation.ebanks_cocycle_predicates_iff`, `Derivation.ebanks_cocycle_charZero_iff`

## Source correspondence

From `arXiv:1307.0633v1` (`main.tex`, Section 1, lines 199–231):
- Uniquely `A`-divisible unitary modules, Cauchy differences `(A)`, Leibniz differences `(B)`,
  and cocycle equations $(\alpha)$–$(\zeta)$ (`\label{T1.1}`): `Module.IsUniquelyDivisible`,
  `Derivation.cauchyDiff`, `Derivation.leibnizDiff`, `Derivation.IsLeibnizMap`,
  `Derivation.cauchyDiff_leibnizDiff_cocycle_system`, `Derivation.ebanks_cocycle_iff`,
  `Derivation.ebanks_cocycle_predicates_iff`, and `Derivation.ebanks_cocycle_charZero_iff`.

-/

@[expose] public section

namespace Papers.arxiv_1307_0633

namespace Module

/-- A module `X` over a semiring `A` is *uniquely `A`-divisible* if scalar multiplication by every
nonzero scalar `a : A` is bijective on `X`. -/
class IsUniquelyDivisible (A X : Type*) [Semiring A] [AddCommMonoid X] [Module A X] : Prop where
  /-- Scalar multiplication by any nonzero element of `A` is bijective on `X`. -/
  bijective_smul_of_ne_zero : ∀ {a : A}, a ≠ 0 → Function.Bijective (a • · : X → X)

/-- Characterization of `Module.IsUniquelyDivisible` in terms of bijectivity of nonzero scalar
multiplications. -/
@[simp, grind =]
theorem isUniquelyDivisible_iff (A X : Type*) [Semiring A] [AddCommMonoid X] [Module A X] :
    IsUniquelyDivisible A X ↔ ∀ {a : A}, a ≠ 0 → Function.Bijective (a • · : X → X) :=
  ⟨fun h _ ha ↦ h.bijective_smul_of_ne_zero ha, fun h ↦ ⟨h⟩⟩

section UniquelyDivisibleLemmas
variable {A X : Type*} [Semiring A] [AddCommMonoid X] [Module A X] [IsUniquelyDivisible A X]

/-- Scalar multiplication by a nonzero element of `A` is injective on a uniquely `A`-divisible
module. -/
theorem IsUniquelyDivisible.injective_smul {a : A} (ha : a ≠ 0) :
    Function.Injective (a • · : X → X) :=
  (IsUniquelyDivisible.bijective_smul_of_ne_zero ha).injective

/-- Scalar multiplication by a nonzero element of `A` is surjective on a uniquely `A`-divisible
module. -/
theorem IsUniquelyDivisible.surjective_smul {a : A} (ha : a ≠ 0) :
    Function.Surjective (a • · : X → X) :=
  (IsUniquelyDivisible.bijective_smul_of_ne_zero ha).surjective

/-- On a uniquely `A`-divisible module, `a • x = 0` for `a ≠ 0` holds if and only if `x = 0`. -/
theorem IsUniquelyDivisible.smul_eq_zero_iff {a : A} (ha : a ≠ 0) {x : X} :
    a • x = 0 ↔ x = 0 :=
  ⟨fun h ↦ IsUniquelyDivisible.injective_smul ha (by simpa using h), fun h ↦ by simp [h]⟩

end UniquelyDivisibleLemmas

/-- Every module over a division ring is uniquely divisible by nonzero scalars. -/
instance instIsUniquelyDivisibleOfDivisionRing {K X : Type*} [DivisionRing K] [AddCommMonoid X]
    [Module K X] : IsUniquelyDivisible K X where
  bijective_smul_of_ne_zero {a} ha :=
    ⟨fun _ _ h ↦ by simpa [ha] using congr_arg (a⁻¹ • ·) h,
     fun x ↦ ⟨a⁻¹ • x, smul_inv_smul₀ ha x⟩⟩

end Module

namespace Derivation

/-! ### 1. Cauchy Differences, Leibniz Differences, and Leibniz Maps -/

section CauchyDiff
variable {A X : Type*} [Add A] [AddCommGroup X]

/-- The Cauchy difference `(a, b) ↦ f (a + b) - f a - f b` of a map `f : A → X`. -/
def cauchyDiff (f : A → X) (p : A × A) : X :=
  f (p.1 + p.2) - f p.1 - f p.2

/-- Definitional unfolding of `Derivation.cauchyDiff`. -/
theorem cauchyDiff_def (f : A → X) :
    cauchyDiff f = fun p ↦ f (p.1 + p.2) - f p.1 - f p.2 :=
  rfl

@[simp, grind =]
theorem cauchyDiff_apply (f : A → X) (a b : A) :
    cauchyDiff f (a, b) = f (a + b) - f a - f b :=
  rfl

@[simp]
theorem cauchyDiff_zero : cauchyDiff (0 : A → X) = 0 := by
  ext ⟨a, b⟩
  simp

/-- `Derivation.cauchyDiff` preserves pointwise addition of functions. -/
theorem cauchyDiff_add (f g : A → X) :
    cauchyDiff (f + g) = cauchyDiff f + cauchyDiff g := by
  ext ⟨a, b⟩
  simp only [cauchyDiff_apply, Pi.add_apply]
  abel

/-- `Derivation.cauchyDiff` preserves pointwise subtraction of functions. -/
theorem cauchyDiff_sub (f g : A → X) :
    cauchyDiff (f - g) = cauchyDiff f - cauchyDiff g := by
  ext ⟨a, b⟩
  simp only [cauchyDiff_apply, Pi.sub_apply]
  abel

/-- `Derivation.cauchyDiff` commutes with pointwise negation. -/
theorem cauchyDiff_neg (f : A → X) :
    cauchyDiff (-f) = -cauchyDiff f := by
  ext ⟨a, b⟩
  simp only [cauchyDiff_apply, Pi.neg_apply]
  abel

/-- `Derivation.cauchyDiff` commutes with distributive scalar multiplication. -/
theorem cauchyDiff_smul {R : Type*} [DistribSMul R X] (r : R) (f : A → X) :
    cauchyDiff (r • f) = r • cauchyDiff f := by
  ext ⟨a, b⟩
  simp [cauchyDiff_apply, smul_sub]

/-- The Cauchy difference of `f` vanishes identically if and only if `f` is additive. -/
theorem cauchyDiff_eq_zero_iff {f : A → X} :
    cauchyDiff f = 0 ↔ ∀ a b : A, f (a + b) = f a + f b := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ ?_⟩
  · have hab : f (a + b) - f a - f b = 0 := congrFun h (a, b)
    rwa [sub_sub, sub_eq_zero] at hab
  · ext ⟨a, b⟩
    simp [h a b]

/-- Every Cauchy difference over an additive commutative group is symmetric. -/
theorem cauchyDiff_symm {A : Type*} [AddCommMagma A] (f : A → X) (a b : A) :
    cauchyDiff f (a, b) = cauchyDiff f (b, a) := by
  simp only [cauchyDiff_apply, add_comm a b]
  abel

/-- Every Cauchy difference over an additive semigroup satisfies the additive 2-cocycle
identity. -/
theorem cauchyDiff_cocycle {A : Type*} [AddSemigroup A] (f : A → X) (a b c : A) :
    cauchyDiff f (a + b, c) + cauchyDiff f (a, b) =
      cauchyDiff f (a, b + c) + cauchyDiff f (b, c) := by
  simp only [cauchyDiff_apply, add_assoc]
  abel

end CauchyDiff

section LeibnizDiff
variable {A X : Type*} [Mul A] [AddCommGroup X] [SMul A X]

/-- The Leibniz difference `(a, b) ↦ f (a * b) - a • f b - b • f a` of a map `f : A → X`. -/
def leibnizDiff (f : A → X) (p : A × A) : X :=
  f (p.1 * p.2) - p.1 • f p.2 - p.2 • f p.1

/-- Definitional unfolding of `Derivation.leibnizDiff`. -/
theorem leibnizDiff_def (f : A → X) :
    leibnizDiff f = fun p ↦ f (p.1 * p.2) - p.1 • f p.2 - p.2 • f p.1 :=
  rfl

@[simp, grind =]
theorem leibnizDiff_apply (f : A → X) (a b : A) :
    leibnizDiff f (a, b) = f (a * b) - a • f b - b • f a :=
  rfl

/-- A map `f : A → X` is a *Leibniz map* if `f (a * b) = a • f b + b • f a` for all `a, b : A`
(without assuming additivity of `f`). -/
def IsLeibnizMap (f : A → X) : Prop :=
  ∀ a b : A, f (a * b) = a • f b + b • f a

/-- Definitional unfolding of `Derivation.IsLeibnizMap`. -/
theorem isLeibnizMap_def (f : A → X) :
    IsLeibnizMap f = ∀ a b : A, f (a * b) = a • f b + b • f a :=
  rfl

@[simp, grind =]
theorem isLeibnizMap_iff {f : A → X} :
    IsLeibnizMap f ↔ ∀ a b : A, f (a * b) = a • f b + b • f a :=
  Iff.rfl

/-- The Leibniz difference of `f` vanishes identically if and only if `f` satisfies
`Derivation.IsLeibnizMap`. -/
theorem leibnizDiff_eq_zero_iff_isLeibnizMap {f : A → X} :
    leibnizDiff f = 0 ↔ IsLeibnizMap f := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ ?_⟩
  · have hab : f (a * b) - a • f b - b • f a = 0 := congrFun h (a, b)
    rwa [sub_sub, sub_eq_zero] at hab
  · ext ⟨a, b⟩
    simp [h a b]

end LeibnizDiff

section LeibnizDiffLinearity
variable {A X : Type*} [Mul A] [AddCommGroup X] [DistribSMul A X]

@[simp]
theorem leibnizDiff_zero : leibnizDiff (0 : A → X) = 0 := by
  ext ⟨a, b⟩
  simp

/-- `Derivation.leibnizDiff` preserves pointwise addition of functions. -/
theorem leibnizDiff_add (f g : A → X) :
    leibnizDiff (f + g) = leibnizDiff f + leibnizDiff g := by
  ext ⟨a, b⟩
  simp only [leibnizDiff_apply, Pi.add_apply, smul_add]
  abel

/-- `Derivation.leibnizDiff` preserves pointwise subtraction of functions. -/
theorem leibnizDiff_sub (f g : A → X) :
    leibnizDiff (f - g) = leibnizDiff f - leibnizDiff g := by
  ext ⟨a, b⟩
  simp only [leibnizDiff_apply, Pi.sub_apply, smul_sub]
  abel

/-- `Derivation.leibnizDiff` commutes with pointwise negation. -/
theorem leibnizDiff_neg (f : A → X) :
    leibnizDiff (-f) = -leibnizDiff f := by
  ext ⟨a, b⟩
  simp only [leibnizDiff_apply, Pi.neg_apply, smul_neg]
  abel

/-- `Derivation.leibnizDiff` commutes with commuting distributive scalars. -/
theorem leibnizDiff_smul {R : Type*} [DistribSMul R X] [SMulCommClass R A X] (r : R)
    (f : A → X) :
    leibnizDiff (r • f) = r • leibnizDiff f := by
  ext ⟨a, b⟩
  simp [leibnizDiff_apply, smul_sub, smul_comm r]

/-- The zero function satisfies `Derivation.IsLeibnizMap`. -/
theorem isLeibnizMap_zero : IsLeibnizMap (0 : A → X) :=
  fun _ _ ↦ by simp

/-- Pointwise sums of Leibniz maps are Leibniz maps. -/
theorem IsLeibnizMap.add {f g : A → X} (hf : IsLeibnizMap f) (hg : IsLeibnizMap g) :
    IsLeibnizMap (f + g) := fun a b ↦ by
  simp only [Pi.add_apply, hf a b, hg a b, smul_add]
  abel

/-- Pointwise differences of Leibniz maps are Leibniz maps. -/
theorem IsLeibnizMap.sub {f g : A → X} (hf : IsLeibnizMap f) (hg : IsLeibnizMap g) :
    IsLeibnizMap (f - g) := fun a b ↦ by
  simp only [Pi.sub_apply, hf a b, hg a b, smul_sub]
  abel

/-- Pointwise negations of Leibniz maps are Leibniz maps. -/
theorem IsLeibnizMap.neg {f : A → X} (hf : IsLeibnizMap f) :
    IsLeibnizMap (-f) := fun a b ↦ by
  simp only [Pi.neg_apply, hf a b, smul_neg]
  abel

/-- Commuting scalar multiples of Leibniz maps are Leibniz maps. -/
theorem IsLeibnizMap.smul {R : Type*} [DistribSMul R X] [SMulCommClass R A X] (r : R)
    {f : A → X} (hf : IsLeibnizMap f) :
    IsLeibnizMap (r • f) := fun a b ↦ by
  simp [Pi.smul_apply, hf a b, smul_add, smul_comm r]

end LeibnizDiffLinearity

/-- Every Leibniz map into a unital module sends `1` to `0`. -/
theorem IsLeibnizMap.map_one_eq_zero {A X : Type*} [Monoid A] [AddCommGroup X] [MulAction A X]
    {f : A → X} (hf : IsLeibnizMap f) :
    f 1 = 0 := by
  have h1 := hf 1 1
  rw [mul_one, one_smul] at h1
  exact left_eq_add.mp h1

/-- Every Leibniz map into a module over a semiring sends `0` to `0`. -/
theorem IsLeibnizMap.map_zero_eq_zero {A X : Type*} [Semiring A] [AddCommGroup X] [Module A X]
    {f : A → X} (hf : IsLeibnizMap f) :
    f 0 = 0 := by
  simpa using hf 0 0

/-! ### 2. Jessen–Karpf–Thorup / Ebanks Cocycle Predicates and Forward Coboundary Laws -/

/-- A two-variable map `F : A × A → X` is *symmetric* if `F (a, b) = F (b, a)` for all
`a, b : A`. -/
def IsSymmetricKernel {A X : Type*} (F : A × A → X) : Prop :=
  ∀ a b : A, F (a, b) = F (b, a)

/-- Definitional unfolding of `Derivation.IsSymmetricKernel`. -/
theorem isSymmetricKernel_def {A X : Type*} (F : A × A → X) :
    IsSymmetricKernel F = ∀ a b : A, F (a, b) = F (b, a) :=
  rfl

@[simp, grind =]
theorem isSymmetricKernel_iff {A X : Type*} {F : A × A → X} :
    IsSymmetricKernel F ↔ ∀ a b : A, F (a, b) = F (b, a) :=
  Iff.rfl

/-- `F : A × A → X` satisfies the *additive 2-cocycle equation* if
`F (a + b, c) + F (a, b) = F (a, b + c) + F (b, c)` for all `a, b, c : A`. -/
def IsAdditiveCocycle {A X : Type*} [Add A] [Add X] (F : A × A → X) : Prop :=
  ∀ a b c : A, F (a + b, c) + F (a, b) = F (a, b + c) + F (b, c)

/-- Definitional unfolding of `Derivation.IsAdditiveCocycle`. -/
theorem isAdditiveCocycle_def {A X : Type*} [Add A] [Add X] (F : A × A → X) :
    IsAdditiveCocycle F = ∀ a b c : A, F (a + b, c) + F (a, b) = F (a, b + c) + F (b, c) :=
  rfl

@[simp, grind =]
theorem isAdditiveCocycle_iff {A X : Type*} [Add A] [Add X] {F : A × A → X} :
    IsAdditiveCocycle F ↔ ∀ a b c : A, F (a + b, c) + F (a, b) = F (a, b + c) + F (b, c) :=
  Iff.rfl

/-- `G : A × A → X` satisfies the *multiplicative derivation 2-cocycle equation* if
`c • G (a, b) + G (a * b, c) = a • G (b, c) + G (a, b * c)` for all `a, b, c : A`. -/
def IsMultiplicativeCocycle {A X : Type*} [Mul A] [Add X] [SMul A X] (G : A × A → X) : Prop :=
  ∀ a b c : A, c • G (a, b) + G (a * b, c) = a • G (b, c) + G (a, b * c)

/-- Definitional unfolding of `Derivation.IsMultiplicativeCocycle`. -/
theorem isMultiplicativeCocycle_def {A X : Type*} [Mul A] [Add X] [SMul A X] (G : A × A → X) :
    IsMultiplicativeCocycle G =
      ∀ a b c : A, c • G (a, b) + G (a * b, c) = a • G (b, c) + G (a, b * c) :=
  rfl

@[simp, grind =]
theorem isMultiplicativeCocycle_iff {A X : Type*} [Mul A] [Add X] [SMul A X] {G : A × A → X} :
    IsMultiplicativeCocycle G ↔
      ∀ a b c : A, c • G (a, b) + G (a * b, c) = a • G (b, c) + G (a, b * c) :=
  Iff.rfl

/-- A pair `(F, G)` of maps `A × A → X` satisfies the *distributive cocycle compatibility* law if
`F (a * c, b * c) - c • F (a, b) = G (a + b, c) - G (a, c) - G (b, c)` for all `a, b, c : A`. -/
def IsDistributiveCocyclePair {A X : Type*} [Add A] [Mul A] [Sub X] [SMul A X]
    (F G : A × A → X) : Prop :=
  ∀ a b c : A, F (a * c, b * c) - c • F (a, b) = G (a + b, c) - G (a, c) - G (b, c)

/-- Definitional unfolding of `Derivation.IsDistributiveCocyclePair`. -/
theorem isDistributiveCocyclePair_def {A X : Type*} [Add A] [Mul A] [Sub X] [SMul A X]
    (F G : A × A → X) :
    IsDistributiveCocyclePair F G =
      ∀ a b c : A, F (a * c, b * c) - c • F (a, b) = G (a + b, c) - G (a, c) - G (b, c) :=
  rfl

@[simp, grind =]
theorem isDistributiveCocyclePair_iff {A X : Type*} [Add A] [Mul A] [Sub X] [SMul A X]
    {F G : A × A → X} :
    IsDistributiveCocyclePair F G ↔
      ∀ a b c : A, F (a * c, b * c) - c • F (a, b) = G (a + b, c) - G (a, c) - G (b, c) :=
  Iff.rfl

/-- A kernel `F : A × A → X` has *zero characteristic cocycle sum* if
`∑ i ∈ Finset.Icc 1 (ringChar A), F (1, (i : A)) = 0`. -/
def HasZeroCharCocycleSum {A X : Type*} [Semiring A] [AddCommMonoid X] (F : A × A → X) : Prop :=
  ∑ i ∈ Finset.Icc 1 (ringChar A), F (1, (i : A)) = 0

/-- Definitional unfolding of `Derivation.HasZeroCharCocycleSum`. -/
theorem hasZeroCharCocycleSum_def {A X : Type*} [Semiring A] [AddCommMonoid X] (F : A × A → X) :
    HasZeroCharCocycleSum F = (∑ i ∈ Finset.Icc 1 (ringChar A), F (1, (i : A)) = 0) :=
  rfl

@[simp, grind =]
theorem hasZeroCharCocycleSum_iff {A X : Type*} [Semiring A] [AddCommMonoid X] {F : A × A → X} :
    HasZeroCharCocycleSum F ↔ ∑ i ∈ Finset.Icc 1 (ringChar A), F (1, (i : A)) = 0 :=
  Iff.rfl

/-- Over a characteristic-zero semiring, `Derivation.HasZeroCharCocycleSum` holds automatically
because `Finset.Icc 1 0` is empty. -/
theorem hasZeroCharCocycleSum_of_charZero {A X : Type*} [Semiring A] [CharZero A]
    [AddCommMonoid X] (F : A × A → X) :
    HasZeroCharCocycleSum F := by
  simp [HasZeroCharCocycleSum, ringChar.eq_zero]

/-- A two-variable map `F : A × A → X` is *right-homogeneous* if
`F (a * c, b * c) = c • F (a, b)` for all `a, b, c : A`. -/
def IsRightHomogeneousKernel {A X : Type*} [Mul A] [SMul A X] (F : A × A → X) : Prop :=
  ∀ a b c : A, F (a * c, b * c) = c • F (a, b)

/-- Definitional unfolding of `Derivation.IsRightHomogeneousKernel`. -/
theorem isRightHomogeneousKernel_def {A X : Type*} [Mul A] [SMul A X] (F : A × A → X) :
    IsRightHomogeneousKernel F = ∀ a b c : A, F (a * c, b * c) = c • F (a, b) :=
  rfl

@[simp, grind =]
theorem isRightHomogeneousKernel_iff {A X : Type*} [Mul A] [SMul A X] {F : A × A → X} :
    IsRightHomogeneousKernel F ↔ ∀ a b c : A, F (a * c, b * c) = c • F (a, b) :=
  Iff.rfl

section ForwardCoboundary
variable {A X : Type*} [CommRing A] [AddCommGroup X] [Module A X]

omit [Module A X] in
/-- `Derivation.cauchyDiff f` satisfies `Derivation.IsSymmetricKernel`. -/
theorem isSymmetricKernel_cauchyDiff (f : A → X) :
    IsSymmetricKernel (cauchyDiff f) :=
  cauchyDiff_symm f

omit [Module A X] in
/-- `Derivation.cauchyDiff f` satisfies `Derivation.IsAdditiveCocycle`. -/
theorem isAdditiveCocycle_cauchyDiff (f : A → X) :
    IsAdditiveCocycle (cauchyDiff f) :=
  cauchyDiff_cocycle f

/-- Every Leibniz difference over a commutative ring is symmetric. -/
theorem leibnizDiff_symm (f : A → X) (a b : A) :
    leibnizDiff f (a, b) = leibnizDiff f (b, a) := by
  simp only [leibnizDiff_apply, mul_comm a b]
  abel

/-- `Derivation.leibnizDiff f` satisfies `Derivation.IsSymmetricKernel`. -/
theorem isSymmetricKernel_leibnizDiff (f : A → X) :
    IsSymmetricKernel (leibnizDiff f) :=
  leibnizDiff_symm f

/-- Every Leibniz difference over a commutative ring satisfies the multiplicative 2-cocycle
identity. -/
theorem leibnizDiff_cocycle (f : A → X) (a b c : A) :
    c • leibnizDiff f (a, b) + leibnizDiff f (a * b, c) =
      a • leibnizDiff f (b, c) + leibnizDiff f (a, b * c) := by
  simp only [leibnizDiff_apply, smul_sub, smul_smul, mul_assoc]
  rw [mul_comm c a, mul_comm c b]
  abel

/-- `Derivation.leibnizDiff f` satisfies `Derivation.IsMultiplicativeCocycle`. -/
theorem isMultiplicativeCocycle_leibnizDiff (f : A → X) :
    IsMultiplicativeCocycle (leibnizDiff f) :=
  leibnizDiff_cocycle f

/-- The Cauchy and Leibniz differences of any map `f : A → X` satisfy the distributive cocycle
compatibility identity. -/
theorem cauchyDiff_leibnizDiff_distributive (f : A → X) (a b c : A) :
    cauchyDiff f (a * c, b * c) - c • cauchyDiff f (a, b) =
      leibnizDiff f (a + b, c) - leibnizDiff f (a, c) - leibnizDiff f (b, c) := by
  simp only [cauchyDiff_apply, leibnizDiff_apply, ← add_mul, smul_sub, add_smul]
  abel

/-- `(cauchyDiff f, leibnizDiff f)` satisfies `Derivation.IsDistributiveCocyclePair`. -/
theorem isDistributiveCocyclePair_cauchyDiff_leibnizDiff (f : A → X) :
    IsDistributiveCocyclePair (cauchyDiff f) (leibnizDiff f) :=
  cauchyDiff_leibnizDiff_distributive f

/-- For any unitary module `X` over a commutative ring `A` and any map `f : A → X`, the
characteristic sum `∑ i ∈ Finset.Icc 1 (ringChar A), cauchyDiff f (1, (i : A))` vanishes. -/
theorem sum_Icc_ringChar_cauchyDiff_one (f : A → X) :
    ∑ i ∈ Finset.Icc 1 (ringChar A), cauchyDiff f (1, (i : A)) = 0 := by
  set p := ringChar A
  rcases eq_or_ne p 0 with hp | hp
  · simp [hp]
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    have hcast_p : (p : A) = 0 := ringChar.Nat.cast_ringChar
    have hrewrite :
        ∀ i : ℕ, cauchyDiff f (1, (i : A)) =
          (f (((i + 1 : ℕ) : A)) - f (i : A)) - f 1 := fun i ↦ by
      simp only [cauchyDiff_apply, Nat.cast_add, Nat.cast_one, add_comm (1 : A)]
      abel
    simp_rw [hrewrite, Finset.sum_sub_distrib, ← Finset.Ico_add_one_right_eq_Icc]
    have hIco : ∑ x ∈ Finset.Ico 1 (p + 1), (f ((x + 1 : ℕ) : A) - f (x : A)) =
        f ((p + 1 : ℕ) : A) - f 1 := by
      have hp_le : 1 ≤ p + 1 := Nat.le_add_left 1 p
      simpa using Finset.sum_Ico_sub (fun k : ℕ ↦ f (k : A)) hp_le
    rw [← Finset.sum_sub_distrib]
    change (∑ x ∈ Finset.Ico 1 (p + 1), (f (((x + 1 : ℕ) : A)) - f (x : A))) -
      ∑ _ ∈ Finset.Ico 1 (p + 1), f 1 = 0
    rw [hIco]
    simp only [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      hcast_p, zero_add]
    rw [← Nat.cast_smul_eq_nsmul A p (f 1), hcast_p, zero_smul, sub_self, sub_zero]

/-- `Derivation.cauchyDiff f` satisfies `Derivation.HasZeroCharCocycleSum`. -/
theorem hasZeroCharCocycleSum_cauchyDiff (f : A → X) :
    HasZeroCharCocycleSum (cauchyDiff f) :=
  sum_Icc_ringChar_cauchyDiff_one f

/-- Over any commutative ring `A` and unitary `A`-module `X`, the Cauchy and Leibniz differences of
an arbitrary function `f : A → X` satisfy all six cocycle equations. -/
theorem cauchyDiff_leibnizDiff_cocycle_system (f : A → X) :
    (∀ a b : A, cauchyDiff f (a, b) = cauchyDiff f (b, a)) ∧
      (∀ a b c : A,
        cauchyDiff f (a + b, c) + cauchyDiff f (a, b) =
          cauchyDiff f (a, b + c) + cauchyDiff f (b, c)) ∧
      (∀ a b : A, leibnizDiff f (a, b) = leibnizDiff f (b, a)) ∧
      (∀ a b c : A,
        c • leibnizDiff f (a, b) + leibnizDiff f (a * b, c) =
          a • leibnizDiff f (b, c) + leibnizDiff f (a, b * c)) ∧
      (∀ a b c : A,
        cauchyDiff f (a * c, b * c) - c • cauchyDiff f (a, b) =
          leibnizDiff f (a + b, c) - leibnizDiff f (a, c) - leibnizDiff f (b, c)) ∧
      ∑ i ∈ Finset.Icc 1 (ringChar A), cauchyDiff f (1, (i : A)) = 0 :=
  ⟨cauchyDiff_symm f, cauchyDiff_cocycle f, leibnizDiff_symm f, leibnizDiff_cocycle f,
    cauchyDiff_leibnizDiff_distributive f, sum_Icc_ringChar_cauchyDiff_one f⟩

end ForwardCoboundary

/-! ### 3. Formal Smoothness over Perfect Fields and Ebanks's Theorem on Integral Domains -/

private lemma formallySmooth_of_perfectField (k K : Type*) [Field k] [PerfectField k]
    [Field K] [Algebra k K] : Algebra.FormallySmooth k K := by
  rw [Algebra.formallySmooth_iff]
  refine ⟨inferInstance, ?_⟩
  let P := Algebra.Generators.self k K
  change Subsingleton P.toExtension.H1Cotangent
  rw [P.toExtension.subsingleton_h1Cotangent, injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨⟨x, hx⟩, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
  have hx_aeval : MvPolynomial.aeval (R := k) (_root_.id : K → K) x = 0 := hx
  have hpderiv (i : K) :
      MvPolynomial.aeval (R := k) (_root_.id : K → K) (MvPolynomial.pderiv i x) = 0 := by
    have hrepr := congr_arg (fun w ↦ P.cotangentSpaceBasis.repr w i) hc
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, Algebra.Extension.cotangentComplex_mk,
      P.cotangentSpaceBasis_repr_one_tmul] at hrepr
    exact hrepr
  obtain ⟨s, q, rfl⟩ := MvPolynomial.exists_finset_rename x
  let L : IntermediateField k K := IntermediateField.adjoin k (s : Set K)
  have hL_fg : L.FG := IntermediateField.fg_adjoin_of_finite s.finite_toSet
  have _ : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.mpr hL_fg
  have hL_smooth : Algebra.FormallySmooth k L := Algebra.FormallySmooth.of_perfectField
  let ιs : s → L := fun i ↦ ⟨i.1, IntermediateField.subset_adjoin k (s : Set K) i.2⟩
  let x₀ : MvPolynomial L k := MvPolynomial.rename ιs q
  have hx₀_rename : MvPolynomial.rename (Subtype.val : L → K) x₀ =
      MvPolynomial.rename (Subtype.val : s → K) q := by
    dsimp [x₀]
    rw [MvPolynomial.rename_rename]
    rfl
  let P_L := Algebra.Generators.self k L
  have hcomp :
      (IsScalarTower.toAlgHom k L K).comp (MvPolynomial.aeval (R := k) (_root_.id : L → L)) =
        MvPolynomial.aeval (R := k) (Subtype.val : L → K) := by
    ext i
    simp
  have hx₀_ker : x₀ ∈ P_L.toExtension.ker := by
    change MvPolynomial.aeval (R := k) (_root_.id : L → L) x₀ = 0
    have h1 := AlgHom.congr_fun hcomp x₀
    change (algebraMap L K) (MvPolynomial.aeval (R := k) (_root_.id : L → L) x₀) =
      MvPolynomial.aeval (R := k) (Subtype.val : L → K) x₀ at h1
    apply Subtype.val_injective
    change (algebraMap L K) (MvPolynomial.aeval (R := k) (_root_.id : L → L) x₀) = 0
    rw [h1, show (Subtype.val : L → K) = (_root_.id : K → K) ∘ Subtype.val from rfl,
      ← MvPolynomial.aeval_rename, hx₀_rename]
    exact hx_aeval
  have hP_L_inj : Function.Injective P_L.toExtension.cotangentComplex :=
    P_L.toExtension.subsingleton_h1Cotangent.mp hL_smooth.subsingleton_h1Cotangent
  have hc₀_complex :
      P_L.toExtension.cotangentComplex (Algebra.Extension.Cotangent.mk ⟨x₀, hx₀_ker⟩) = 0 := by
    apply P_L.cotangentSpaceBasis.repr.injective
    ext j
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, Algebra.Extension.cotangentComplex_mk,
      P_L.cotangentSpaceBasis_repr_one_tmul]
    have h1 := AlgHom.congr_fun hcomp (MvPolynomial.pderiv j x₀)
    change (algebraMap L K) (MvPolynomial.aeval (R := k) (_root_.id : L → L)
        (MvPolynomial.pderiv j x₀)) =
      MvPolynomial.aeval (R := k) (Subtype.val : L → K) (MvPolynomial.pderiv j x₀) at h1
    have hval : (MvPolynomial.aeval P_L.val (MvPolynomial.pderiv j x₀) : L).1 = (0 : L).1 := by
      change (algebraMap L K) (MvPolynomial.aeval (R := k) (_root_.id : L → L)
        (MvPolynomial.pderiv j x₀)) = 0
      rw [h1, show (Subtype.val : L → K) = (_root_.id : K → K) ∘ Subtype.val from rfl,
        ← MvPolynomial.aeval_rename,
        ← MvPolynomial.pderiv_rename Subtype.val_injective j x₀, hx₀_rename]
      exact hpderiv j.1
    exact hval
  have hc₀_zero : Algebra.Extension.Cotangent.mk (P := P_L.toExtension) ⟨x₀, hx₀_ker⟩ = 0 :=
    hP_L_inj (hc₀_complex.trans (map_zero _).symm)
  have hx₀_sq : x₀ ∈ P_L.toExtension.ker ^ 2 :=
    (Algebra.Extension.Cotangent.mk_eq_zero_iff (P := P_L.toExtension) ⟨x₀, hx₀_ker⟩).mp hc₀_zero
  let φ : MvPolynomial L k →ₐ[k] MvPolynomial K k := MvPolynomial.rename Subtype.val
  have hker_le : P_L.toExtension.ker ≤ P.toExtension.ker.comap φ.toRingHom := by
    intro u hu
    have hu' : MvPolynomial.aeval (R := k) (_root_.id : L → L) u = 0 := hu
    have h1 := AlgHom.congr_fun hcomp u
    change (algebraMap L K) (MvPolynomial.aeval (R := k) (_root_.id : L → L) u) =
      MvPolynomial.aeval (R := k) (Subtype.val : L → K) u at h1
    change MvPolynomial.aeval (R := k) (_root_.id : K → K) (MvPolynomial.rename Subtype.val u) = 0
    have h2 : MvPolynomial.aeval (R := k) (_root_.id : K → K) (MvPolynomial.rename Subtype.val u) =
        MvPolynomial.aeval (R := k) (Subtype.val : L → K) u :=
      MvPolynomial.aeval_rename Subtype.val (_root_.id : K → K) u
    rw [h2, ← h1, hu', map_zero]
  have hsq_le : P_L.toExtension.ker ^ 2 ≤ (P.toExtension.ker ^ 2).comap φ.toRingHom :=
    (Ideal.pow_right_mono hker_le 2).trans (Ideal.le_comap_pow φ.toRingHom 2)
  have hx_sq : MvPolynomial.rename (Subtype.val : s → K) q ∈ P.toExtension.ker ^ 2 := by
    rw [← hx₀_rename]
    exact hsq_le hx₀_sq
  exact (Algebra.Extension.Cotangent.mk_eq_zero_iff _).mpr hx_sq

private lemma exists_ringHom_section_of_perfect_field
    {E K : Type*} (k₀ : Type*) [Field k₀] [PerfectField k₀] [CommRing E] [Field K]
    (π_K : E →+* K) (hπ_surj : Function.Surjective π_K) (hker_sq : RingHom.ker π_K ^ 2 = ⊥)
    (φ_E : k₀ →+* E) :
    ∃ σ : K →+* E, π_K.comp σ = RingHom.id K := by
  let _ : Algebra k₀ E := φ_E.toAlgebra
  let _ : Algebra k₀ K := (π_K.comp φ_E).toAlgebra
  have _ : Algebra.FormallySmooth k₀ K := formallySmooth_of_perfectField k₀ K
  let e : (E ⧸ RingHom.ker π_K) ≃ₐ[k₀] K :=
    AlgEquiv.ofRingEquiv (f := RingHom.quotientKerEquivOfSurjective hπ_surj) (fun _ ↦ rfl)
  obtain ⟨σ_alg, hσ⟩ :=
    Algebra.FormallySmooth.comp_surjective k₀ K (RingHom.ker π_K) hker_sq e.symm.toAlgHom
  refine ⟨σ_alg.toRingHom, ?_⟩
  ext z
  have hz := AlgHom.congr_fun hσ z
  have hz' := congr_arg e hz
  have hcomp_mk : ∀ u : E, e (Ideal.Quotient.mk (RingHom.ker π_K) u) = π_K u := fun _ ↦ rfl
  simpa [e, hcomp_mk] using hz'

section TwistedExtension

private structure TwistedExt {A X : Type*} (F G : A × A → X) where
  x : X
  a : A

@[ext]
private lemma TwistedExt.ext {A X : Type*} {F G : A × A → X}
    {p q : TwistedExt F G} (hx : p.x = q.x) (ha : p.a = q.a) : p = q := by
  cases p; cases q; cases hx; cases ha; rfl

@[instance_reducible]
private def twistedExtCommRing {A X : Type*} [CommRing A] [AddCommGroup X] [Module A X]
    {F G : A × A → X}
    (hα : ∀ a b : A, F (a, b) = F (b, a))
    (hβ : ∀ a b c : A, F (a + b, c) + F (a, b) = F (a, b + c) + F (b, c))
    (hγ : ∀ a b : A, G (a, b) = G (b, a))
    (hδ : ∀ a b c : A, c • G (a, b) + G (a * b, c) = a • G (b, c) + G (a, b * c))
    (hε : ∀ a b c : A, F (a * c, b * c) - c • F (a, b) = G (a + b, c) - G (a, c) - G (b, c))
    (hF0R : ∀ a : A, F (a, 0) = 0)
    (hG1R : ∀ a : A, G (a, 1) = 0) :
    CommRing (TwistedExt F G) := by
  have hF0L : ∀ a : A, F (0, a) = 0 := fun a ↦ (hα 0 a).trans (hF0R a)
  have hG1L : ∀ a : A, G (1, a) = 0 := fun a ↦ (hγ 1 a).trans (hG1R a)
  have hG0L : ∀ c : A, G (0, c) = 0 := fun c ↦ by
    have h := hε 0 0 c
    simp only [zero_mul, hF0R 0, smul_zero, sub_self, zero_add] at h
    have h2 : (0 : X) - G (0, c) = 0 := by
      simpa using h.symm
    exact sub_eq_zero.mp h2 |>.symm
  have hG0R : ∀ c : A, G (c, 0) = 0 := fun c ↦ (hγ c 0).trans (hG0L c)
  let zeroE : TwistedExt F G := ⟨0, 0⟩
  let oneE : TwistedExt F G := ⟨0, 1⟩
  let addE : TwistedExt F G → TwistedExt F G → TwistedExt F G :=
    fun p q ↦ ⟨p.x + q.x + F (p.a, q.a), p.a + q.a⟩
  let negE : TwistedExt F G → TwistedExt F G :=
    fun p ↦ ⟨-p.x - F (p.a, -p.a), -p.a⟩
  let mulE : TwistedExt F G → TwistedExt F G → TwistedExt F G :=
    fun p q ↦ ⟨q.a • p.x + p.a • q.x + G (p.a, q.a), p.a * q.a⟩
  have hmul_comm : ∀ p q : TwistedExt F G, mulE p q = mulE q p := fun p q ↦ by
    refine TwistedExt.ext ?_ (mul_comm p.a q.a)
    dsimp [mulE]
    rw [hγ p.a q.a]
    abel
  have hright_distrib : ∀ p q r : TwistedExt F G,
      mulE (addE p q) r = addE (mulE p r) (mulE q r) := fun p q r ↦ by
    refine TwistedExt.ext ?_ (add_mul p.a q.a r.a)
    dsimp [mulE, addE]
    simp only [smul_add, add_smul]
    have hε' := sub_eq_iff_eq_add.mp (hε p.a q.a r.a)
    rw [hε']
    abel
  let _ : Zero (TwistedExt F G) := ⟨zeroE⟩
  let _ : One (TwistedExt F G) := ⟨oneE⟩
  let _ : Add (TwistedExt F G) := ⟨addE⟩
  let _ : Neg (TwistedExt F G) := ⟨negE⟩
  let _ : Mul (TwistedExt F G) := ⟨mulE⟩
  let _ : Sub (TwistedExt F G) := ⟨fun p q ↦ addE p (negE q)⟩
  let _ : AddCommGroup (TwistedExt F G) :=
    { zero := zeroE
      add := addE
      neg := negE
      sub := fun p q ↦ addE p (negE q)
      nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := fun p q r ↦ by
        refine TwistedExt.ext ?_ (add_assoc p.a q.a r.a)
        change p.x + q.x + F (p.a, q.a) + r.x + F (p.a + q.a, r.a) =
          p.x + (q.x + r.x + F (q.a, r.a)) + F (p.a, q.a + r.a)
        have hβ' := hβ p.a q.a r.a
        calc p.x + q.x + F (p.a, q.a) + r.x + F (p.a + q.a, r.a)
            = p.x + q.x + r.x + (F (p.a + q.a, r.a) + F (p.a, q.a)) := by abel
          _ = p.x + q.x + r.x + (F (p.a, q.a + r.a) + F (q.a, r.a)) := by rw [hβ']
          _ = p.x + (q.x + r.x + F (q.a, r.a)) + F (p.a, q.a + r.a) := by abel
      zero_add := fun p ↦ by
        refine TwistedExt.ext ?_ (zero_add p.a)
        change 0 + p.x + F (0, p.a) = p.x
        rw [hF0L p.a, zero_add, add_zero]
      add_zero := fun p ↦ by
        refine TwistedExt.ext ?_ (add_zero p.a)
        change p.x + 0 + F (p.a, 0) = p.x
        rw [hF0R p.a, add_zero, add_zero]
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun _ _ ↦ rfl
      zsmul_zero' := fun _ ↦ rfl
      zsmul_succ' := fun _ _ ↦ rfl
      zsmul_neg' := fun _ _ ↦ rfl
      neg_add_cancel := fun p ↦ by
        refine TwistedExt.ext ?_ (neg_add_cancel p.a)
        change (-p.x - F (p.a, -p.a)) + p.x + F (-p.a, p.a) = 0
        rw [hα (-p.a) p.a]
        abel
      add_comm := fun p q ↦ by
        refine TwistedExt.ext ?_ (add_comm p.a q.a)
        change p.x + q.x + F (p.a, q.a) = q.x + p.x + F (q.a, p.a)
        rw [hα p.a q.a]
        abel
      sub_eq_add_neg := fun _ _ ↦ rfl }
  exact
    { mul := mulE
      npow := npowRec
      npow_zero := fun _ ↦ rfl
      npow_succ := fun _ _ ↦ rfl
      zero_mul := fun p ↦ by
        refine TwistedExt.ext ?_ (zero_mul p.a)
        change p.a • 0 + 0 • p.x + G (0, p.a) = 0
        rw [smul_zero, zero_smul, hG0L p.a, zero_add, add_zero]
      mul_zero := fun p ↦ by
        refine TwistedExt.ext ?_ (mul_zero p.a)
        change 0 • p.x + p.a • 0 + G (p.a, 0) = 0
        rw [zero_smul, smul_zero, hG0R p.a, add_zero, add_zero]
      mul_assoc := fun p q r ↦ by
        refine TwistedExt.ext ?_ (mul_assoc p.a q.a r.a)
        change r.a • (q.a • p.x + p.a • q.x + G (p.a, q.a)) + (p.a * q.a) • r.x +
            G (p.a * q.a, r.a) =
          (q.a * r.a) • p.x + p.a • (r.a • q.x + q.a • r.x + G (q.a, r.a)) +
            G (p.a, q.a * r.a)
        simp only [smul_add, smul_smul]
        have hδ' := hδ p.a q.a r.a
        rw [mul_comm r.a q.a, mul_comm r.a p.a]
        calc (q.a * r.a) • p.x + (p.a * r.a) • q.x + r.a • G (p.a, q.a) +
              (p.a * q.a) • r.x + G (p.a * q.a, r.a)
            = (q.a * r.a) • p.x + (p.a * r.a) • q.x + (p.a * q.a) • r.x +
                (r.a • G (p.a, q.a) + G (p.a * q.a, r.a)) := by abel
          _ = (q.a * r.a) • p.x + (p.a * r.a) • q.x + (p.a * q.a) • r.x +
                (p.a • G (q.a, r.a) + G (p.a, q.a * r.a)) := by rw [hδ']
          _ = (q.a * r.a) • p.x + ((p.a * r.a) • q.x + (p.a * q.a) • r.x + p.a • G (q.a, r.a)) +
                G (p.a, q.a * r.a) := by
              abel
      one_mul := fun p ↦ by
        refine TwistedExt.ext ?_ (one_mul p.a)
        change p.a • 0 + 1 • p.x + G (1, p.a) = p.x
        rw [smul_zero, one_smul, hG1L p.a, zero_add, add_zero]
      mul_one := fun p ↦ by
        refine TwistedExt.ext ?_ (mul_one p.a)
        change 1 • p.x + p.a • 0 + G (p.a, 1) = p.x
        rw [one_smul, smul_zero, hG1R p.a, add_zero, add_zero]
      mul_comm := hmul_comm
      right_distrib := hright_distrib
      left_distrib := fun p q r ↦ by
        change mulE p (addE q r) = addE (mulE p q) (mulE p r)
        rw [hmul_comm p (addE q r), hright_distrib q r p, hmul_comm q p, hmul_comm r p] }

/-- Over an integral domain `A` and a uniquely `A`-divisible unitary `A`-module `X`, a pair of
functions `F, G : A × A → X` satisfies the six cocycle equations if and only if there exists a map
`f : A → X` representing `F` as its Cauchy difference and `G` as its Leibniz difference. -/
theorem ebanks_cocycle_iff {A X : Type*} [CommRing A] [IsDomain A] [AddCommGroup X] [Module A X]
    [Module.IsUniquelyDivisible A X] {F G : A × A → X} :
    ((∀ a b : A, F (a, b) = F (b, a)) ∧
      (∀ a b c : A, F (a + b, c) + F (a, b) = F (a, b + c) + F (b, c)) ∧
      (∀ a b : A, G (a, b) = G (b, a)) ∧
      (∀ a b c : A, c • G (a, b) + G (a * b, c) = a • G (b, c) + G (a, b * c)) ∧
      (∀ a b c : A,
        F (a * c, b * c) - c • F (a, b) = G (a + b, c) - G (a, c) - G (b, c)) ∧
      ∑ i ∈ Finset.Icc 1 (ringChar A), F (1, (i : A)) = 0) ↔
      ∃ f : A → X,
        (∀ a b : A, F (a, b) = f (a + b) - f a - f b) ∧
        ∀ a b : A, G (a, b) = f (a * b) - a • f b - b • f a := by
  constructor
  · rintro ⟨hα, hβ, hγ, hδ, hε, hζ⟩
    let f₀ : A → X := fun a ↦ -F (0, 0) + a • (F (0, 0) - G (1, 1))
    let F' : A × A → X := F - cauchyDiff f₀
    let G' : A × A → X := G - leibnizDiff f₀
    have hα₀ := cauchyDiff_symm f₀
    have hβ₀ := cauchyDiff_cocycle f₀
    have hγ₀ := leibnizDiff_symm f₀
    have hδ₀ := leibnizDiff_cocycle f₀
    have hε₀ := cauchyDiff_leibnizDiff_distributive f₀
    have hζ₀ := sum_Icc_ringChar_cauchyDiff_one f₀
    have hα' : ∀ a b : A, F' (a, b) = F' (b, a) := fun a b ↦ by
      simp [F', hα a b, hα₀ a b]
    have hβ' : ∀ a b c : A, F' (a + b, c) + F' (a, b) = F' (a, b + c) + F' (b, c) :=
      fun a b c ↦ by
        simp only [F', Pi.sub_apply]
        have h1 := hβ a b c
        have h2 := hβ₀ a b c
        calc (F (a + b, c) - cauchyDiff f₀ (a + b, c)) + (F (a, b) - cauchyDiff f₀ (a, b))
            = (F (a + b, c) + F (a, b)) - (cauchyDiff f₀ (a + b, c) + cauchyDiff f₀ (a, b)) := by
              abel
          _ = (F (a, b + c) + F (b, c)) - (cauchyDiff f₀ (a, b + c) + cauchyDiff f₀ (b, c)) := by
              rw [h1, h2]
          _ = (F (a, b + c) - cauchyDiff f₀ (a, b + c)) + (F (b, c) - cauchyDiff f₀ (b, c)) := by
              abel
    have hγ' : ∀ a b : A, G' (a, b) = G' (b, a) := fun a b ↦ by
      simp [G', hγ a b, hγ₀ a b]
    have hδ' : ∀ a b c : A, c • G' (a, b) + G' (a * b, c) = a • G' (b, c) + G' (a, b * c) :=
      fun a b c ↦ by
        simp only [G', Pi.sub_apply, smul_sub]
        have h1 := hδ a b c
        have h2 := hδ₀ a b c
        calc c • G (a, b) - c • leibnizDiff f₀ (a, b) +
              (G (a * b, c) - leibnizDiff f₀ (a * b, c))
            = (c • G (a, b) + G (a * b, c)) -
                (c • leibnizDiff f₀ (a, b) + leibnizDiff f₀ (a * b, c)) := by abel
          _ = (a • G (b, c) + G (a, b * c)) -
                (a • leibnizDiff f₀ (b, c) + leibnizDiff f₀ (a, b * c)) := by rw [h1, h2]
          _ = a • G (b, c) - a • leibnizDiff f₀ (b, c) +
                (G (a, b * c) - leibnizDiff f₀ (a, b * c)) := by abel
    have hε' : ∀ a b c : A,
        F' (a * c, b * c) - c • F' (a, b) = G' (a + b, c) - G' (a, c) - G' (b, c) :=
      fun a b c ↦ by
        simp only [F', G', Pi.sub_apply, smul_sub]
        have h1 := hε a b c
        have h2 := hε₀ a b c
        calc F (a * c, b * c) - cauchyDiff f₀ (a * c, b * c) -
              (c • F (a, b) - c • cauchyDiff f₀ (a, b))
            = (F (a * c, b * c) - c • F (a, b)) -
                (cauchyDiff f₀ (a * c, b * c) - c • cauchyDiff f₀ (a, b)) := by abel
          _ = (G (a + b, c) - G (a, c) - G (b, c)) -
                (leibnizDiff f₀ (a + b, c) - leibnizDiff f₀ (a, c) - leibnizDiff f₀ (b, c)) := by
              rw [h1, h2]
          _ = G (a + b, c) - leibnizDiff f₀ (a + b, c) -
                (G (a, c) - leibnizDiff f₀ (a, c)) -
                (G (b, c) - leibnizDiff f₀ (b, c)) := by abel
    have hζ' : ∑ i ∈ Finset.Icc 1 (ringChar A), F' (1, (i : A)) = 0 := by
      simp only [F', Pi.sub_apply, Finset.sum_sub_distrib, hζ, hζ₀, sub_self]
    have hF'00 : F' (0, 0) = 0 := by
      simp [F', f₀, cauchyDiff_apply]
    have hF'0R : ∀ a : A, F' (a, 0) = 0 := fun a ↦ by
      have h := hβ' a 0 0
      simpa [hF'00] using h
    have hF'0L : ∀ a : A, F' (0, a) = 0 := fun a ↦ (hα' 0 a).trans (hF'0R a)
    have hG'11 : G' (1, 1) = 0 := by
      simp only [G', Pi.sub_apply, leibnizDiff_apply, f₀, mul_one, one_smul]
      abel
    have hG'1R : ∀ a : A, G' (a, 1) = 0 := fun a ↦ by
      have h := hδ' a 1 1
      simpa [hG'11] using h
    have hG'0L : ∀ c : A, G' (0, c) = 0 := fun c ↦ by
      have h := hε' 0 0 c
      simp only [zero_mul, hF'00, smul_zero, sub_self, zero_add] at h
      have h2 : (0 : X) - G' (0, c) = 0 := by simpa using h.symm
      exact (sub_eq_zero.mp h2).symm
    let _ : CommRing (TwistedExt F' G') :=
      twistedExtCommRing hα' hβ' hγ' hδ' hε' hF'0R hG'1R
    have hR_zero : (0 : TwistedExt F' G') = ⟨0, 0⟩ := rfl
    have hR_one : (1 : TwistedExt F' G') = ⟨0, 1⟩ := rfl
    have hR_add : ∀ p q : TwistedExt F' G',
        p + q = ⟨p.x + q.x + F' (p.a, q.a), p.a + q.a⟩ := fun _ _ ↦ rfl
    have hR_mul : ∀ p q : TwistedExt F' G',
        p * q = ⟨q.a • p.x + p.a • q.x + G' (p.a, q.a), p.a * q.a⟩ := fun _ _ ↦ rfl
    let π : TwistedExt F' G' →+* A :=
      { toFun := TwistedExt.a
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let M : Submonoid (TwistedExt F' G') := (nonZeroDivisors A).comap π
    let E := Localization M
    let K := FractionRing A
    let π_K : E →+* K :=
      IsLocalization.map (M := M) (T := nonZeroDivisors A) K π (le_refl M)
    have hM_mem : ∀ r : TwistedExt F' G', r ∈ M ↔ r.a ≠ 0 := fun r ↦ by
      change r.a ∈ nonZeroDivisors A ↔ r.a ≠ 0
      exact mem_nonZeroDivisors_iff_ne_zero
    have hM_le_nzd : M ≤ nonZeroDivisors (TwistedExt F' G') := by
      intro m hm
      rw [mem_nonZeroDivisors_iff]
      have hma : m.a ≠ 0 := (hM_mem m).mp hm
      refine ⟨fun r hrm ↦ ?_, fun r hmr ↦ ?_⟩
      · have hra : r.a = 0 := by
          have ha : m.a * r.a = 0 := congr_arg TwistedExt.a hrm
          exact (mul_eq_zero.mp ha).resolve_left hma
        have hrx : r.x = 0 := by
          have hx : r.a • m.x + m.a • r.x + G' (m.a, r.a) = 0 := congr_arg TwistedExt.x hrm
          rw [hra, zero_smul, zero_add, hγ' m.a 0, hG'0L m.a, add_zero] at hx
          exact (Module.IsUniquelyDivisible.smul_eq_zero_iff hma).mp hx
        exact TwistedExt.ext hrx hra
      · have hra : r.a = 0 := by
          have ha : r.a * m.a = 0 := congr_arg TwistedExt.a hmr
          exact (mul_eq_zero.mp ha).resolve_right hma
        have hrx : r.x = 0 := by
          have hx : m.a • r.x + r.a • m.x + G' (r.a, m.a) = 0 := congr_arg TwistedExt.x hmr
          rw [hra, zero_smul, add_zero, hG'0L m.a, add_zero] at hx
          exact (Module.IsUniquelyDivisible.smul_eq_zero_iff hma).mp hx
        exact TwistedExt.ext hrx hra
    have hinj_RE : Function.Injective (algebraMap (TwistedExt F' G') E) :=
      IsLocalization.injective E hM_le_nzd
    have hker_repr : ∀ z ∈ RingHom.ker π_K,
        ∃ x : X, z = algebraMap (TwistedExt F' G') E ⟨x, 0⟩ := by
      intro z hz
      obtain ⟨⟨r, m⟩, hzm⟩ := IsLocalization.surj M z
      have hπz : π_K z = 0 := hz
      have hra : r.a = 0 := by
        have h1 := congr_arg π_K hzm
        rw [map_mul, hπz, zero_mul] at h1
        have h2 : π_K (algebraMap (TwistedExt F' G') E r) = algebraMap A K (π r) :=
          IsLocalization.map_eq (M := M) (T := nonZeroDivisors A) (S := E) (g := π)
            (le_refl M) r
        have h3 : algebraMap A K r.a = algebraMap A K 0 := by
          rw [map_zero]
          exact h2.symm.trans h1.symm
        exact IsFractionRing.injective A K h3
      have hma : m.1.a ≠ 0 := (hM_mem m.1).mp m.2
      obtain ⟨x, hx⟩ := Module.IsUniquelyDivisible.surjective_smul hma r.x
      have hmul_eq : (⟨x, 0⟩ : TwistedExt F' G') * m.1 = r := by
        refine TwistedExt.ext ?_ (by change (0 : A) * m.1.a = r.a; rw [zero_mul, hra])
        rw [hR_mul]
        simp [hx, hG'0L m.1.a]
      refine ⟨x, ?_⟩
      apply (IsLocalization.map_units E m).mul_left_inj.mp
      rw [hzm, ← map_mul, hmul_eq]
    have hker_sq : RingHom.ker π_K ^ 2 = ⊥ := by
      rw [pow_two, Submodule.eq_bot_iff]
      intro w hw
      refine Submodule.mul_induction_on hw (fun z₁ hz₁ z₂ hz₂ ↦ ?_)
        (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      obtain ⟨x₁, rfl⟩ := hker_repr z₁ hz₁
      obtain ⟨x₂, rfl⟩ := hker_repr z₂ hz₂
      rw [← map_mul, hR_mul]
      simp [hG'0L 0, ← hR_zero]
    have hπ_surj : Function.Surjective π_K := by
      intro q
      obtain ⟨⟨a, s⟩, hq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) q
      let sM : M := ⟨⟨0, s.1⟩, s.2⟩
      refine ⟨IsLocalization.mk' E ⟨0, a⟩ sM, ?_⟩
      apply (IsLocalization.map_units K s).mul_left_inj.mp
      have hspec : IsLocalization.mk' K a s * algebraMap A K s.1 = algebraMap A K a := by
        rw [mul_comm]
        exact IsLocalization.mk'_spec' K a s
      have hq' : IsLocalization.mk' K a s = q := hq
      rw [← hq', hspec]
      have hmul : IsLocalization.mk' E ⟨0, a⟩ sM * algebraMap (TwistedExt F' G') E sM.1 =
          algebraMap (TwistedExt F' G') E ⟨0, a⟩ := by
        rw [mul_comm]
        exact IsLocalization.mk'_spec' E ⟨0, a⟩ sM
      have hmap_s : π_K (algebraMap (TwistedExt F' G') E sM.1) = algebraMap A K s.1 :=
        IsLocalization.map_eq (M := M) (T := nonZeroDivisors A) (S := E) (g := π)
          (le_refl M) sM.1
      have hmap_a : π_K (algebraMap (TwistedExt F' G') E ⟨0, a⟩) = algebraMap A K a :=
        IsLocalization.map_eq (M := M) (T := nonZeroDivisors A) (S := E) (g := π)
          (le_refl M) ⟨0, a⟩
      calc π_K (IsLocalization.mk' E ⟨0, a⟩ sM) * algebraMap A K s.1
          = π_K (IsLocalization.mk' E ⟨0, a⟩ sM) *
              π_K (algebraMap (TwistedExt F' G') E sM.1) := by rw [hmap_s]
        _ = π_K (IsLocalization.mk' E ⟨0, a⟩ sM *
              algebraMap (TwistedExt F' G') E sM.1) := (map_mul _ _ _).symm
        _ = π_K (algebraMap (TwistedExt F' G') E ⟨0, a⟩) := by rw [hmul]
        _ = algebraMap A K a := hmap_a
    have hexists_σ : ∃ σ : K →+* E, π_K.comp σ = RingHom.id K := by
      rcases CharP.char_is_prime_or_zero A (ringChar A) with hp | hp0
      · have _ : Fact (Nat.Prime (ringChar A)) := ⟨hp⟩
        have hnatCast_R : ∀ n : ℕ, 1 ≤ n →
            (n : TwistedExt F' G') =
              ⟨∑ i ∈ Finset.Ico 1 n, F' (1, (i : A)), (n : A)⟩ := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base =>
            simp [hR_one]
          | succ k hk ih =>
            rw [Nat.cast_add, Nat.cast_one, ih, hR_one, hR_add]
            refine TwistedExt.ext ?_ (by simp)
            rw [add_zero, hα' (k : A) 1, Finset.sum_Ico_succ_top hk]
        have hp_ge_one : 1 ≤ ringChar A := hp.one_lt.le
        have hsum_Ico : ∑ i ∈ Finset.Ico 1 (ringChar A), F' (1, (i : A)) = 0 := by
          have hsplit := Finset.sum_Ico_succ_top hp_ge_one (fun i ↦ F' (1, (i : A)))
          rw [Finset.Ico_add_one_right_eq_Icc] at hsplit
          rw [hζ', ringChar.Nat.cast_ringChar, hF'0R 1, add_zero] at hsplit
          exact hsplit.symm
        have hp_R : ((ringChar A : ℕ) : TwistedExt F' G') = 0 := by
          rw [hnatCast_R (ringChar A) hp_ge_one, hsum_Ico, ringChar.Nat.cast_ringChar, hR_zero]
        have hp_E : ((ringChar A : ℕ) : E) = 0 := by
          rw [← _root_.map_natCast (algebraMap (TwistedExt F' G') E), hp_R, map_zero]
        let _ : Fact (Nat.Prime (ringChar A)) := ⟨hp⟩
        let _ : Field (ZMod (ringChar A)) := inferInstance
        let φ_E : ZMod (ringChar A) →+* E :=
          { toFun := ZMod.cast
            map_one' := ZMod.cast_one (ringChar.dvd hp_E)
            map_mul' := ZMod.cast_mul (ringChar.dvd hp_E)
            map_zero' := ZMod.cast_zero
            map_add' := ZMod.cast_add (ringChar.dvd hp_E) }
        exact exists_ringHom_section_of_perfect_field (ZMod (ringChar A)) π_K hπ_surj hker_sq φ_E
      · have _ : CharP A 0 := by rw [← hp0]; infer_instance
        have _ : CharZero A := CharP.charP_to_charZero A
        have hint_unit : ∀ z : nonZeroDivisors ℤ, IsUnit (Int.castRingHom E z) := by
          intro z
          have hz0 : (z : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp z.2
          have hzM : ((z : ℤ) : TwistedExt F' G') ∈ M := by
            rw [hM_mem]
            change π ((z : ℤ) : TwistedExt F' G') ≠ 0
            rw [_root_.map_intCast]
            exact Int.cast_ne_zero.mpr hz0
          have heq : Int.castRingHom E z =
              algebraMap (TwistedExt F' G') E ((z : ℤ) : TwistedExt F' G') := by
            change ((z : ℤ) : E) = algebraMap (TwistedExt F' G') E ((z : ℤ) : TwistedExt F' G')
            exact (_root_.map_intCast (algebraMap (TwistedExt F' G') E) (z : ℤ)).symm
          rw [heq]
          exact IsLocalization.map_units E ⟨((z : ℤ) : TwistedExt F' G'), hzM⟩
        let φ_E : ℚ →+* E := IsLocalization.lift (M := nonZeroDivisors ℤ) hint_unit
        exact exists_ringHom_section_of_perfect_field ℚ π_K hπ_surj hker_sq φ_E
    obtain ⟨σ, hσ⟩ := hexists_σ
    have hσ_mem : ∀ a : A,
        ∃ f'a : X, σ (algebraMap A K a) = algebraMap (TwistedExt F' G') E ⟨f'a, a⟩ := by
      intro a
      have hker :
          σ (algebraMap A K a) - algebraMap (TwistedExt F' G') E ⟨0, a⟩ ∈ RingHom.ker π_K := by
        rw [RingHom.mem_ker, map_sub]
        have h1 : π_K (σ (algebraMap A K a)) = algebraMap A K a :=
          RingHom.congr_fun hσ (algebraMap A K a)
        have h2 : π_K (algebraMap (TwistedExt F' G') E ⟨0, a⟩) = algebraMap A K a :=
          IsLocalization.map_eq (M := M) (T := nonZeroDivisors A) (S := E) (g := π)
            (le_refl M) ⟨0, a⟩
        rw [h1, h2, sub_self]
      obtain ⟨f'a, hf'a⟩ := hker_repr _ hker
      refine ⟨f'a, ?_⟩
      rw [sub_eq_iff_eq_add] at hf'a
      rw [hf'a, ← map_add, hR_add]
      simp [hF'0L a]
    choose f' hf' using hσ_mem
    have hF'_eq : ∀ a b : A, F' (a, b) = f' (a + b) - f' a - f' b := fun a b ↦ by
      have hab : σ (algebraMap A K (a + b)) = σ (algebraMap A K a) + σ (algebraMap A K b) := by
        rw [map_add, map_add]
      rw [hf' (a + b), hf' a, hf' b, ← map_add, hR_add] at hab
      have hx : f' (a + b) = f' a + f' b + F' (a, b) := congr_arg TwistedExt.x (hinj_RE hab)
      rw [hx]
      abel
    have hG'_eq : ∀ a b : A, G' (a, b) = f' (a * b) - a • f' b - b • f' a := fun a b ↦ by
      have hab : σ (algebraMap A K (a * b)) = σ (algebraMap A K a) * σ (algebraMap A K b) := by
        rw [map_mul, map_mul]
      rw [hf' (a * b), hf' a, hf' b, ← map_mul, hR_mul] at hab
      have hx : f' (a * b) = b • f' a + a • f' b + G' (a, b) :=
        congr_arg TwistedExt.x (hinj_RE hab)
      rw [hx]
      abel
    refine ⟨f' + f₀, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · have h1 : F (a, b) - cauchyDiff f₀ (a, b) = f' (a + b) - f' a - f' b := hF'_eq a b
      rw [sub_eq_iff_eq_add] at h1
      rw [h1, cauchyDiff_apply]
      simp only [Pi.add_apply]
      abel
    · have h1 : G (a, b) - leibnizDiff f₀ (a, b) = f' (a * b) - a • f' b - b • f' a := hG'_eq a b
      rw [sub_eq_iff_eq_add] at h1
      rw [h1, leibnizDiff_apply]
      simp only [Pi.add_apply, smul_add]
      abel
  · rintro ⟨f, hF, hG⟩
    have hFc : F = cauchyDiff f := by ext ⟨a, b⟩; exact hF a b
    have hGl : G = leibnizDiff f := by ext ⟨a, b⟩; exact hG a b
    rw [hFc, hGl]
    exact cauchyDiff_leibnizDiff_cocycle_system f

/-- Predicate form of `Derivation.ebanks_cocycle_iff` in terms of `Derivation.IsSymmetricKernel`,
`Derivation.IsAdditiveCocycle`, `Derivation.IsMultiplicativeCocycle`,
`Derivation.IsDistributiveCocyclePair`, `Derivation.HasZeroCharCocycleSum`,
`Derivation.cauchyDiff`, and `Derivation.leibnizDiff`. -/
theorem ebanks_cocycle_predicates_iff {A X : Type*} [CommRing A] [IsDomain A] [AddCommGroup X]
    [Module A X] [Module.IsUniquelyDivisible A X] {F G : A × A → X} :
    (IsSymmetricKernel F ∧ IsAdditiveCocycle F ∧ IsSymmetricKernel G ∧
        IsMultiplicativeCocycle G ∧ IsDistributiveCocyclePair F G ∧
        HasZeroCharCocycleSum F) ↔
      ∃ f : A → X, F = cauchyDiff f ∧ G = leibnizDiff f := by
  simp only [isSymmetricKernel_iff, isAdditiveCocycle_iff, isMultiplicativeCocycle_iff,
    isDistributiveCocyclePair_iff, hasZeroCharCocycleSum_iff, ebanks_cocycle_iff]
  exact exists_congr fun f ↦ by
    simp [funext_iff, Prod.forall]

/-- Over a characteristic-zero integral domain `A` and a uniquely `A`-divisible unitary `A`-module
`X`, the first five cocycle equations alone characterize pairs `(cauchyDiff f, leibnizDiff f)`. -/
theorem ebanks_cocycle_charZero_iff {A X : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [AddCommGroup X] [Module A X] [Module.IsUniquelyDivisible A X] {F G : A × A → X} :
    ((∀ a b : A, F (a, b) = F (b, a)) ∧
      (∀ a b c : A, F (a + b, c) + F (a, b) = F (a, b + c) + F (b, c)) ∧
      (∀ a b : A, G (a, b) = G (b, a)) ∧
      (∀ a b c : A, c • G (a, b) + G (a * b, c) = a • G (b, c) + G (a, b * c)) ∧
      ∀ a b c : A,
        F (a * c, b * c) - c • F (a, b) = G (a + b, c) - G (a, c) - G (b, c)) ↔
      ∃ f : A → X,
        (∀ a b : A, F (a, b) = f (a + b) - f a - f b) ∧
        ∀ a b : A, G (a, b) = f (a * b) - a • f b - b • f a := by
  rw [← ebanks_cocycle_iff]
  have hζ : ∑ i ∈ Finset.Icc 1 (ringChar A), F (1, (i : A)) = 0 :=
    hasZeroCharCocycleSum_of_charZero F
  tauto

end TwistedExtension

end Derivation

end Papers.arxiv_1307_0633
