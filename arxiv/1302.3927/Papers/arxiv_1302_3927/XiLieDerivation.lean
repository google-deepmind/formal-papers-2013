module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofang Bai, Shuanping Du, and Yu Guo,
   "The automatic additivity of \xi-Lie derivations on von Neumann algebras", arXiv:1302.3927 (v1),
   https://arxiv.org/abs/1302.3927. Original paper copyright (c) 2013 the author(s), licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Tactic.NoncommRing

/-!
# $\xi$-Lie Derivations, Jordan Derivations, and Brešar's Theorem

This module formalizes the algebraic theory of commutativity up to a scalar factor, the $\xi$-Lie
product $[x, y]_\xi = x y - \xi (y x)$, nonlinear, additive, and linear derivations, Lie
derivations, Jordan derivations, and $\xi$-Lie derivations, together with inner-derivation
perturbations, central-range Lie derivation examples, Brešar's theorem (1988) that every additive
Jordan derivation on a $2$-torsion-free semiprime ring is an additive derivation, the
post-additivity reduction of $\xi$-Lie derivations ($\xi \neq 1$) on semiprime complex algebras,
and semiprimality of complex $C^*$-algebras.

## Main declarations

* `Ring.CommutesUpToFactor`, `Ring.xiLie`, `Ring.commutesUpToFactor_iff_xiLie_eq_zero`,
  `Ring.one_sub_smul_add_mul_swap_eq_xiLie_add_xiLie`.
* `Ring.IsNonlinearDerivation`, `Ring.IsAdditiveDerivation`, `Ring.IsLinearDerivation`,
  `Ring.IsNonlinearLieDerivation`, `Ring.IsAdditiveLieDerivation`, `Ring.IsLinearLieDerivation`,
  `Ring.IsNonlinearJordanDerivation`, `Ring.IsAdditiveJordanDerivation`,
  `Ring.IsLinearJordanDerivation`, `Ring.IsNonlinearXiLieDerivation`,
  `Ring.IsAdditiveXiLieDerivation`, `Ring.IsLinearXiLieDerivation`.
* `Ring.isNonlinearXiLieDerivation_zero_iff`, `Ring.isNonlinearXiLieDerivation_one_iff`,
  `Ring.isNonlinearXiLieDerivation_neg_one_iff`, `Ring.isAdditiveXiLieDerivation_zero_iff`,
  `Ring.isAdditiveXiLieDerivation_one_iff`, `Ring.isAdditiveXiLieDerivation_neg_one_iff`.
* `Ring.IsAdditiveDerivation.toAddMonoidHom`,
  `Ring.isAdditiveDerivation_iff_exists_derivationLieAlgebra_int`,
  `Ring.isLinearDerivation_iff_exists_derivationLieAlgebra`.
* `Ring.isLinearDerivation_inner`, `Ring.isAdditiveDerivation_inner`,
  `Ring.isAdditiveXiLieDerivation_inner`, `Ring.isNonlinearDerivation_sub_inner_iff`,
  `Ring.isAdditiveDerivation_sub_inner_iff`, `Ring.isNonlinearXiLieDerivation_sub_inner_iff`,
  `Ring.isNonlinearLieDerivation_add_of_range_subset_center`.
* `Ring.isAdditiveDerivation_of_isAdditiveJordanDerivation`,
  `Ring.isAdditiveDerivation_and_map_smul_of_isAdditive_isNonlinearXiLieDerivation`.
* `CStarAlgebra.instIsSemiprimeRing`.

## Source correspondence

* `main.tex` (`arXiv:1302.3927v1`):
  * Section 1, lines 39–95: definitions of additive, linear, and nonlinear derivations, Lie
    derivations, Jordan derivations, commutativity up to a factor $\xi$, the $\xi$-Lie product
    $[x, y]_\xi = x y - \xi y x$, $\xi$-Lie derivations, and unification at $\xi = 0, 1, -1$.
  * Section 1, lines 126–130: `Ring.isNonlinearLieDerivation_add_of_range_subset_center`
    (perturbation of an additive derivation by a center-valued map vanishing on commutators).
  * Section 3, lines 231, 242–248, 325, 369: vanishing at $0$ and inner-derivation perturbation
    invariance for nonlinear derivations and nonlinear $\xi$-Lie derivations.
  * Section 3, lines 371–385: `Ring.isAdditiveDerivation_of_isAdditiveJordanDerivation` (Brešar,
    *Proc. Amer. Math. Soc.* 104 (1988), 1003–1006, cited as `[Br3]`) and
    `Ring.isAdditiveDerivation_and_map_smul_of_isAdditive_isNonlinearXiLieDerivation` (deduction of
    $\xi$-homogeneity and additive derivation structure from additivity for $\xi \neq 1$), together
    with `CStarAlgebra.instIsSemiprimeRing`.
-/

@[expose] public section

namespace Papers.arxiv_1302_3927

namespace Ring

/-! ### 1. Commutativity up to a factor and the $\xi$-Lie product -/

section XiLieDefs

/-- An element `x` commutes with `y` up to a scalar factor `ξ` if `x * y = ξ • (y * x)`. -/
def CommutesUpToFactor {R A : Type*} [Mul A] [SMul R A] (ξ : R) (x y : A) : Prop :=
  x * y = ξ • (y * x)

/-- Definitional unfolding of `Ring.CommutesUpToFactor`. -/
theorem commutesUpToFactor_def {R A : Type*} [Mul A] [SMul R A] (ξ : R) (x y : A) :
    CommutesUpToFactor ξ x y = (x * y = ξ • (y * x)) := rfl

@[simp, grind =]
theorem commutesUpToFactor_iff {R A : Type*} [Mul A] [SMul R A] {ξ : R} {x y : A} :
    CommutesUpToFactor ξ x y ↔ x * y = ξ • (y * x) := Iff.rfl

/-- The $\xi$-Lie product `[x, y]_ξ = x * y - ξ • (y * x)` of `x` and `y`. -/
def xiLie {R A : Type*} [Sub A] [Mul A] [SMul R A] (ξ : R) (x y : A) : A :=
  x * y - ξ • (y * x)

/-- Definitional unfolding of `Ring.xiLie`. -/
theorem xiLie_def {R A : Type*} [Sub A] [Mul A] [SMul R A] (ξ : R) (x y : A) :
    xiLie ξ x y = x * y - ξ • (y * x) := rfl

/-- Two elements commute up to a factor `ξ` if and only if their `ξ`-Lie product vanishes. -/
@[grind =]
theorem commutesUpToFactor_iff_xiLie_eq_zero {R A : Type*} [NonUnitalNonAssocRing A] [SMul R A]
    {ξ : R} {x y : A} :
    CommutesUpToFactor ξ x y ↔ xiLie ξ x y = 0 := by
  rw [commutesUpToFactor_iff, xiLie_def, sub_eq_zero]

end XiLieDefs

section XiLieCalculus

@[simp, grind =]
theorem xiLie_zero {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A] [Module R A] (x y : A) :
    xiLie (0 : R) x y = x * y := by
  rw [xiLie_def, zero_smul, sub_zero]

@[simp, grind =]
theorem xiLie_one {R A : Type*} [Monoid R] [NonUnitalNonAssocRing A] [MulAction R A] (x y : A) :
    xiLie (1 : R) x y = x * y - y * x := by
  rw [xiLie_def, one_smul]

@[simp, grind =]
theorem xiLie_neg_one {R A : Type*} [Ring R] [NonUnitalNonAssocRing A] [Module R A] (x y : A) :
    xiLie (-1 : R) x y = x * y + y * x := by
  rw [xiLie_def, neg_one_smul, sub_neg_eq_add]

@[simp, grind =]
theorem xiLie_zero_left {R A : Type*} [NonUnitalNonAssocRing A] [DistribSMul R A] (ξ : R) (y : A) :
    xiLie ξ (0 : A) y = 0 := by
  rw [xiLie_def, zero_mul, mul_zero, smul_zero, sub_zero]

@[simp, grind =]
theorem xiLie_zero_right {R A : Type*} [NonUnitalNonAssocRing A] [DistribSMul R A] (ξ : R) (x : A) :
    xiLie ξ x (0 : A) = 0 := by
  rw [xiLie_def, mul_zero, zero_mul, smul_zero, sub_zero]

/-- Left additivity of `Ring.xiLie`. -/
@[grind =]
theorem xiLie_add_left {R A : Type*} [NonUnitalNonAssocRing A] [DistribSMul R A] (ξ : R)
    (x₁ x₂ y : A) :
    xiLie ξ (x₁ + x₂) y = xiLie ξ x₁ y + xiLie ξ x₂ y := by
  simp only [xiLie_def, add_mul, mul_add, smul_add]; abel

/-- Right additivity of `Ring.xiLie`. -/
@[grind =]
theorem xiLie_add_right {R A : Type*} [NonUnitalNonAssocRing A] [DistribSMul R A] (ξ : R)
    (x y₁ y₂ : A) :
    xiLie ξ x (y₁ + y₂) = xiLie ξ x y₁ + xiLie ξ x y₂ := by
  simp only [xiLie_def, mul_add, add_mul, smul_add]; abel

/-- Left subtraction distributivity of `Ring.xiLie`. -/
@[grind =]
theorem xiLie_sub_left {R A : Type*} [NonUnitalNonAssocRing A] [DistribSMul R A] (ξ : R)
    (x₁ x₂ y : A) :
    xiLie ξ (x₁ - x₂) y = xiLie ξ x₁ y - xiLie ξ x₂ y := by
  simp only [xiLie_def, sub_mul, mul_sub, smul_sub]; abel

/-- Right subtraction distributivity of `Ring.xiLie`. -/
@[grind =]
theorem xiLie_sub_right {R A : Type*} [NonUnitalNonAssocRing A] [DistribSMul R A] (ξ : R)
    (x y₁ y₂ : A) :
    xiLie ξ x (y₁ - y₂) = xiLie ξ x y₁ - xiLie ξ x y₂ := by
  simp only [xiLie_def, mul_sub, sub_mul, smul_sub]; abel

@[simp, grind =]
theorem xiLie_neg_left {R A : Type*} [NonUnitalNonAssocRing A] [DistribSMul R A] (ξ : R) (x y : A) :
    xiLie ξ (-x) y = -xiLie ξ x y := by
  simp only [xiLie_def, neg_mul, mul_neg, smul_neg]; abel

@[simp, grind =]
theorem xiLie_neg_right {R A : Type*} [NonUnitalNonAssocRing A] [DistribSMul R A] (ξ : R)
    (x y : A) :
    xiLie ξ x (-y) = -xiLie ξ x y := by
  simp only [xiLie_def, mul_neg, neg_mul, smul_neg]; abel

/-- Left scalar homogeneity of `Ring.xiLie`. -/
@[simp, grind =]
theorem xiLie_smul_left {S R A : Type*} [NonUnitalNonAssocRing A] [SMul R A] [DistribSMul S A]
    [IsScalarTower S A A] [SMulCommClass S A A] [SMulCommClass R S A]
    (ξ : R) (c : S) (x y : A) :
    xiLie ξ (c • x) y = c • xiLie ξ x y := by
  rw [xiLie_def, xiLie_def, smul_mul_assoc, mul_smul_comm, smul_comm ξ c, smul_sub]

/-- Right scalar homogeneity of `Ring.xiLie`. -/
@[simp, grind =]
theorem xiLie_smul_right {S R A : Type*} [NonUnitalNonAssocRing A] [SMul R A] [DistribSMul S A]
    [IsScalarTower S A A] [SMulCommClass S A A] [SMulCommClass R S A]
    (ξ : R) (c : S) (x y : A) :
    xiLie ξ x (c • y) = c • xiLie ξ x y := by
  rw [xiLie_def, xiLie_def, mul_smul_comm, smul_mul_assoc, smul_comm ξ c, smul_sub]

@[simp, grind =]
theorem xiLie_one_left {R A : Type*} [Ring R] [NonAssocRing A] [Module R A] (ξ : R) (x : A) :
    xiLie ξ (1 : A) x = (1 - ξ) • x := by
  rw [xiLie_def, one_mul, mul_one, sub_smul, one_smul]

@[simp, grind =]
theorem xiLie_self {R A : Type*} [Ring R] [NonUnitalNonAssocRing A] [Module R A] (ξ : R) (x : A) :
    xiLie ξ x x = (1 - ξ) • (x * x) := by
  rw [xiLie_def, sub_smul, one_smul]

/-- Symmetrization identity `(1 - ξ) • (s * t + t * s) = [s, t]_ξ + [t, s]_ξ`. -/
theorem one_sub_smul_add_mul_swap_eq_xiLie_add_xiLie {R A : Type*} [Ring R]
    [NonUnitalNonAssocRing A] [Module R A] (ξ : R) (s t : A) :
    (1 - ξ) • (s * t + t * s) = xiLie ξ s t + xiLie ξ t s := by
  rw [xiLie_def, xiLie_def, sub_smul, one_smul, smul_add]
  abel

end XiLieCalculus

/-! ### 2. Derivations, Lie derivations, Jordan derivations, and $\xi$-Lie derivations -/

section DerivationPredicates

/-- A map `Φ : A → A` is a *nonlinear derivation* if it satisfies the Leibniz product rule
`Φ (x * y) = Φ x * y + x * Φ y` for all `x, y : A`, without assuming additivity or linearity. -/
def IsNonlinearDerivation {A : Type*} [Add A] [Mul A] (Φ : A → A) : Prop :=
  ∀ x y : A, Φ (x * y) = Φ x * y + x * Φ y

/-- Definitional unfolding of `Ring.IsNonlinearDerivation`. -/
theorem isNonlinearDerivation_def {A : Type*} [Add A] [Mul A] (Φ : A → A) :
    IsNonlinearDerivation Φ = (∀ x y : A, Φ (x * y) = Φ x * y + x * Φ y) := rfl

@[grind =]
theorem isNonlinearDerivation_iff {A : Type*} [Add A] [Mul A] {Φ : A → A} :
    IsNonlinearDerivation Φ ↔ ∀ x y : A, Φ (x * y) = Φ x * y + x * Φ y := Iff.rfl

/-- A map `Φ : A → A` is an *additive derivation* if it is additive and satisfies
`IsNonlinearDerivation Φ`. -/
def IsAdditiveDerivation {A : Type*} [Add A] [Mul A] (Φ : A → A) : Prop :=
  (∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearDerivation Φ

/-- Definitional unfolding of `Ring.IsAdditiveDerivation`. -/
theorem isAdditiveDerivation_def {A : Type*} [Add A] [Mul A] (Φ : A → A) :
    IsAdditiveDerivation Φ =
      ((∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearDerivation Φ) := rfl

@[grind =]
theorem isAdditiveDerivation_iff {A : Type*} [Add A] [Mul A] {Φ : A → A} :
    IsAdditiveDerivation Φ ↔
      (∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearDerivation Φ := Iff.rfl

/-- A map `Φ : A → A` is an `R`-*linear derivation* if it is `R`-homogeneous and satisfies
`IsAdditiveDerivation Φ`. -/
def IsLinearDerivation (R : Type*) {A : Type*} [Semiring R] [AddCommMonoid A] [Mul A] [Module R A]
    (Φ : A → A) : Prop :=
  (∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveDerivation Φ

/-- Definitional unfolding of `Ring.IsLinearDerivation`. -/
theorem isLinearDerivation_def (R : Type*) {A : Type*} [Semiring R] [AddCommMonoid A] [Mul A]
    [Module R A] (Φ : A → A) :
    IsLinearDerivation R Φ =
      ((∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveDerivation Φ) := rfl

@[grind =]
theorem isLinearDerivation_iff (R : Type*) {A : Type*} [Semiring R] [AddCommMonoid A] [Mul A]
    [Module R A] {Φ : A → A} :
    IsLinearDerivation R Φ ↔
      (∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveDerivation Φ := Iff.rfl

/-- A map `Φ : A → A` is a *nonlinear Lie derivation* if it satisfies the Lie Leibniz rule on
commutators `x * y - y * x` for all `x, y : A`. -/
def IsNonlinearLieDerivation {A : Type*} [NonUnitalNonAssocRing A] (Φ : A → A) : Prop :=
  ∀ x y : A, Φ (x * y - y * x) = (Φ x * y - y * Φ x) + (x * Φ y - Φ y * x)

/-- Definitional unfolding of `Ring.IsNonlinearLieDerivation`. -/
theorem isNonlinearLieDerivation_def {A : Type*} [NonUnitalNonAssocRing A] (Φ : A → A) :
    IsNonlinearLieDerivation Φ =
      (∀ x y : A, Φ (x * y - y * x) = (Φ x * y - y * Φ x) + (x * Φ y - Φ y * x)) := rfl

@[grind =]
theorem isNonlinearLieDerivation_iff {A : Type*} [NonUnitalNonAssocRing A] {Φ : A → A} :
    IsNonlinearLieDerivation Φ ↔
      ∀ x y : A, Φ (x * y - y * x) = (Φ x * y - y * Φ x) + (x * Φ y - Φ y * x) := Iff.rfl

/-- A map `Φ : A → A` is an *additive Lie derivation* if it is additive and satisfies
`IsNonlinearLieDerivation Φ`. -/
def IsAdditiveLieDerivation {A : Type*} [NonUnitalNonAssocRing A] (Φ : A → A) : Prop :=
  (∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearLieDerivation Φ

/-- Definitional unfolding of `Ring.IsAdditiveLieDerivation`. -/
theorem isAdditiveLieDerivation_def {A : Type*} [NonUnitalNonAssocRing A] (Φ : A → A) :
    IsAdditiveLieDerivation Φ =
      ((∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearLieDerivation Φ) :=
  rfl

@[grind =]
theorem isAdditiveLieDerivation_iff {A : Type*} [NonUnitalNonAssocRing A] {Φ : A → A} :
    IsAdditiveLieDerivation Φ ↔
      (∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearLieDerivation Φ :=
  Iff.rfl

/-- A map `Φ : A → A` is an `R`-*linear Lie derivation* if it is `R`-homogeneous and satisfies
`IsAdditiveLieDerivation Φ`. -/
def IsLinearLieDerivation (R : Type*) {A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] (Φ : A → A) : Prop :=
  (∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveLieDerivation Φ

/-- Definitional unfolding of `Ring.IsLinearLieDerivation`. -/
theorem isLinearLieDerivation_def (R : Type*) {A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] (Φ : A → A) :
    IsLinearLieDerivation R Φ =
      ((∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveLieDerivation Φ) :=
  rfl

@[grind =]
theorem isLinearLieDerivation_iff (R : Type*) {A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] {Φ : A → A} :
    IsLinearLieDerivation R Φ ↔
      (∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveLieDerivation Φ :=
  Iff.rfl

/-- A map `Φ : A → A` is a *nonlinear Jordan derivation* if
`Φ (x * y + y * x) = Φ x * y + x * Φ y + Φ y * x + y * Φ x` for all `x, y : A`. -/
def IsNonlinearJordanDerivation {A : Type*} [Add A] [Mul A] (Φ : A → A) : Prop :=
  ∀ x y : A, Φ (x * y + y * x) = Φ x * y + x * Φ y + Φ y * x + y * Φ x

/-- Definitional unfolding of `Ring.IsNonlinearJordanDerivation`. -/
theorem isNonlinearJordanDerivation_def {A : Type*} [Add A] [Mul A] (Φ : A → A) :
    IsNonlinearJordanDerivation Φ =
      (∀ x y : A, Φ (x * y + y * x) = Φ x * y + x * Φ y + Φ y * x + y * Φ x) :=
  rfl

@[grind =]
theorem isNonlinearJordanDerivation_iff {A : Type*} [Add A] [Mul A] {Φ : A → A} :
    IsNonlinearJordanDerivation Φ ↔
      ∀ x y : A, Φ (x * y + y * x) = Φ x * y + x * Φ y + Φ y * x + y * Φ x :=
  Iff.rfl

/-- A map `Φ : A → A` is an *additive Jordan derivation* if it is additive and satisfies
`IsNonlinearJordanDerivation Φ`. -/
def IsAdditiveJordanDerivation {A : Type*} [Add A] [Mul A] (Φ : A → A) : Prop :=
  (∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearJordanDerivation Φ

/-- Definitional unfolding of `Ring.IsAdditiveJordanDerivation`. -/
theorem isAdditiveJordanDerivation_def {A : Type*} [Add A] [Mul A] (Φ : A → A) :
    IsAdditiveJordanDerivation Φ =
      ((∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearJordanDerivation Φ) :=
  rfl

@[grind =]
theorem isAdditiveJordanDerivation_iff {A : Type*} [Add A] [Mul A] {Φ : A → A} :
    IsAdditiveJordanDerivation Φ ↔
      (∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearJordanDerivation Φ :=
  Iff.rfl

/-- A map `Φ : A → A` is an `R`-*linear Jordan derivation* if it is `R`-homogeneous and satisfies
`IsAdditiveJordanDerivation Φ`. -/
def IsLinearJordanDerivation (R : Type*) {A : Type*} [Semiring R] [AddCommMonoid A] [Mul A]
    [Module R A] (Φ : A → A) : Prop :=
  (∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveJordanDerivation Φ

/-- Definitional unfolding of `Ring.IsLinearJordanDerivation`. -/
theorem isLinearJordanDerivation_def (R : Type*) {A : Type*} [Semiring R] [AddCommMonoid A] [Mul A]
    [Module R A] (Φ : A → A) :
    IsLinearJordanDerivation R Φ =
      ((∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveJordanDerivation Φ) :=
  rfl

@[grind =]
theorem isLinearJordanDerivation_iff (R : Type*) {A : Type*} [Semiring R] [AddCommMonoid A] [Mul A]
    [Module R A] {Φ : A → A} :
    IsLinearJordanDerivation R Φ ↔
      (∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveJordanDerivation Φ :=
  Iff.rfl

/-- A map `Φ : A → A` is a *nonlinear $\xi$-Lie derivation* if
`Φ (xiLie ξ x y) = xiLie ξ (Φ x) y + xiLie ξ x (Φ y)` for all `x, y : A`. -/
def IsNonlinearXiLieDerivation {R A : Type*} [Sub A] [Add A] [Mul A] [SMul R A] (ξ : R)
    (Φ : A → A) : Prop :=
  ∀ x y : A, Φ (xiLie ξ x y) = xiLie ξ (Φ x) y + xiLie ξ x (Φ y)

/-- Definitional unfolding of `Ring.IsNonlinearXiLieDerivation`. -/
theorem isNonlinearXiLieDerivation_def {R A : Type*} [Sub A] [Add A] [Mul A] [SMul R A] (ξ : R)
    (Φ : A → A) :
    IsNonlinearXiLieDerivation ξ Φ =
      (∀ x y : A, Φ (xiLie ξ x y) = xiLie ξ (Φ x) y + xiLie ξ x (Φ y)) :=
  rfl

@[grind =]
theorem isNonlinearXiLieDerivation_iff {R A : Type*} [Sub A] [Add A] [Mul A] [SMul R A] {ξ : R}
    {Φ : A → A} :
    IsNonlinearXiLieDerivation ξ Φ ↔
      ∀ x y : A, Φ (xiLie ξ x y) = xiLie ξ (Φ x) y + xiLie ξ x (Φ y) :=
  Iff.rfl

/-- A map `Φ : A → A` is an *additive $\xi$-Lie derivation* if it is additive and satisfies
`IsNonlinearXiLieDerivation ξ Φ`. -/
def IsAdditiveXiLieDerivation {R A : Type*} [Sub A] [Add A] [Mul A] [SMul R A] (ξ : R)
    (Φ : A → A) : Prop :=
  (∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearXiLieDerivation ξ Φ

/-- Definitional unfolding of `Ring.IsAdditiveXiLieDerivation`. -/
theorem isAdditiveXiLieDerivation_def {R A : Type*} [Sub A] [Add A] [Mul A] [SMul R A] (ξ : R)
    (Φ : A → A) :
    IsAdditiveXiLieDerivation ξ Φ =
      ((∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearXiLieDerivation ξ Φ) :=
  rfl

@[grind =]
theorem isAdditiveXiLieDerivation_iff {R A : Type*} [Sub A] [Add A] [Mul A] [SMul R A] {ξ : R}
    {Φ : A → A} :
    IsAdditiveXiLieDerivation ξ Φ ↔
      (∀ x y : A, Φ (x + y) = Φ x + Φ y) ∧ IsNonlinearXiLieDerivation ξ Φ :=
  Iff.rfl

/-- A map `Φ : A → A` is an `R`-*linear $\xi$-Lie derivation* if it is `R`-homogeneous and
satisfies `IsAdditiveXiLieDerivation ξ Φ`. -/
def IsLinearXiLieDerivation (R : Type*) {A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] (ξ : R) (Φ : A → A) : Prop :=
  (∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveXiLieDerivation ξ Φ

/-- Definitional unfolding of `Ring.IsLinearXiLieDerivation`. -/
theorem isLinearXiLieDerivation_def (R : Type*) {A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] (ξ : R) (Φ : A → A) :
    IsLinearXiLieDerivation R ξ Φ =
      ((∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveXiLieDerivation ξ Φ) :=
  rfl

@[grind =]
theorem isLinearXiLieDerivation_iff (R : Type*) {A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] {ξ : R} {Φ : A → A} :
    IsLinearXiLieDerivation R ξ Φ ↔
      (∀ r : R, ∀ x : A, Φ (r • x) = r • Φ x) ∧ IsAdditiveXiLieDerivation ξ Φ :=
  Iff.rfl

end DerivationPredicates

section Unification

/-- At `ξ = 0`, a nonlinear $\xi$-Lie derivation is a nonlinear derivation. -/
@[simp]
theorem isNonlinearXiLieDerivation_zero_iff {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] {Φ : A → A} :
    IsNonlinearXiLieDerivation (0 : R) Φ ↔ IsNonlinearDerivation Φ := by
  simp only [isNonlinearXiLieDerivation_iff, isNonlinearDerivation_iff, xiLie_zero]

/-- At `ξ = 1`, a nonlinear $\xi$-Lie derivation is a nonlinear Lie derivation. -/
theorem isNonlinearXiLieDerivation_one_iff {R A : Type*} [Monoid R] [NonUnitalNonAssocRing A]
    [MulAction R A] {Φ : A → A} :
    IsNonlinearXiLieDerivation (1 : R) Φ ↔ IsNonlinearLieDerivation Φ := by
  simp only [isNonlinearXiLieDerivation_iff, isNonlinearLieDerivation_iff, xiLie_one]

/-- At `ξ = -1`, a nonlinear $\xi$-Lie derivation is a nonlinear Jordan derivation. -/
theorem isNonlinearXiLieDerivation_neg_one_iff {R A : Type*} [Ring R] [NonUnitalNonAssocRing A]
    [Module R A] {Φ : A → A} :
    IsNonlinearXiLieDerivation (-1 : R) Φ ↔ IsNonlinearJordanDerivation Φ := by
  rw [isNonlinearXiLieDerivation_iff, isNonlinearJordanDerivation_iff]
  refine forall₂_congr fun x y ↦ ?_
  simp only [xiLie_neg_one]
  exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩

/-- At `ξ = 0`, an additive $\xi$-Lie derivation is an additive derivation. -/
@[simp]
theorem isAdditiveXiLieDerivation_zero_iff {R A : Type*} [Semiring R] [NonUnitalNonAssocRing A]
    [Module R A] {Φ : A → A} :
    IsAdditiveXiLieDerivation (0 : R) Φ ↔ IsAdditiveDerivation Φ := by
  rw [isAdditiveXiLieDerivation_iff, isAdditiveDerivation_iff, isNonlinearXiLieDerivation_zero_iff]

/-- At `ξ = 1`, an additive $\xi$-Lie derivation is an additive Lie derivation. -/
theorem isAdditiveXiLieDerivation_one_iff {R A : Type*} [Monoid R] [NonUnitalNonAssocRing A]
    [MulAction R A] {Φ : A → A} :
    IsAdditiveXiLieDerivation (1 : R) Φ ↔ IsAdditiveLieDerivation Φ := by
  rw [isAdditiveXiLieDerivation_iff, isAdditiveLieDerivation_iff,
    isNonlinearXiLieDerivation_one_iff]

/-- At `ξ = -1`, an additive $\xi$-Lie derivation is an additive Jordan derivation. -/
theorem isAdditiveXiLieDerivation_neg_one_iff {R A : Type*} [Ring R] [NonUnitalNonAssocRing A]
    [Module R A] {Φ : A → A} :
    IsAdditiveXiLieDerivation (-1 : R) Φ ↔ IsAdditiveJordanDerivation Φ := by
  rw [isAdditiveXiLieDerivation_iff, isAdditiveJordanDerivation_iff,
    isNonlinearXiLieDerivation_neg_one_iff]

end Unification

/-! ### 3. Bridges to `TauCeti.derivationLieAlgebra` -/

section TauCetiBridges

/-- Bundle the underlying additive map of an additive derivation as an `AddMonoidHom`. -/
def IsAdditiveDerivation.toAddMonoidHom {A : Type*} [AddCommGroup A] [Mul A] {Φ : A → A}
    (hΦ : IsAdditiveDerivation Φ) : A →+ A :=
  AddMonoidHom.mk' Φ hΦ.1

@[simp, grind =]
theorem IsAdditiveDerivation.toAddMonoidHom_apply {A : Type*} [AddCommGroup A] [Mul A]
    {Φ : A → A} (hΦ : IsAdditiveDerivation Φ) (x : A) :
    hΦ.toAddMonoidHom x = Φ x :=
  rfl

/-- Over a non-unital non-associative ring `A`, `IsAdditiveDerivation Φ` is equivalent to
membership of `Φ` in `TauCeti.derivationLieAlgebra ℤ A`. -/
theorem isAdditiveDerivation_iff_exists_derivationLieAlgebra_int {A : Type*}
    [NonUnitalNonAssocRing A] {Φ : A → A} :
    IsAdditiveDerivation Φ ↔
      ∃ D ∈ TauCeti.derivationLieAlgebra ℤ A, ⇑D = Φ := by
  refine ⟨fun hΦ ↦ ?_, fun ⟨D, hD, hcoe⟩ ↦ ?_⟩
  · refine ⟨hΦ.toAddMonoidHom.toIntLinearMap, ?_, rfl⟩
    rw [TauCeti.mem_derivationLieAlgebra]
    exact hΦ.2
  · subst hcoe
    exact ⟨D.map_add, TauCeti.mem_derivationLieAlgebra.mp hD⟩

/-- Over a non-unital non-associative `R`-algebra `A`, `IsLinearDerivation R Φ` is equivalent to
membership of `Φ` in `TauCeti.derivationLieAlgebra R A`. -/
theorem isLinearDerivation_iff_exists_derivationLieAlgebra {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    {Φ : A → A} :
    IsLinearDerivation R Φ ↔
      ∃ D ∈ TauCeti.derivationLieAlgebra R A, ⇑D = Φ := by
  refine ⟨fun ⟨hsmul, hadd⟩ ↦ ?_, fun ⟨D, hD, hcoe⟩ ↦ ?_⟩
  · let L : Module.End R A :=
      { toFun := Φ
        map_add' := hadd.1
        map_smul' := hsmul }
    exact ⟨L, TauCeti.mem_derivationLieAlgebra.mpr hadd.2, rfl⟩
  · subst hcoe
    exact ⟨D.map_smul, D.map_add, TauCeti.mem_derivationLieAlgebra.mp hD⟩

end TauCetiBridges

/-! ### 4. Basic properties, inner derivations, and perturbations -/

section BasicAndPerturbations

/-- Every nonlinear derivation maps `0` to `0`. -/
theorem IsNonlinearDerivation.map_zero {A : Type*} [NonUnitalNonAssocRing A] {Φ : A → A}
    (hΦ : IsNonlinearDerivation Φ) : Φ 0 = 0 := by
  have h := hΦ 0 0
  rwa [zero_mul, mul_zero, zero_mul, add_zero] at h

/-- Every nonlinear $\xi$-Lie derivation maps `0` to `0`. -/
theorem IsNonlinearXiLieDerivation.map_zero {R A : Type*} [NonUnitalNonAssocRing A]
    [DistribSMul R A] {ξ : R} {Φ : A → A} (hΦ : IsNonlinearXiLieDerivation ξ Φ) : Φ 0 = 0 := by
  have h := hΦ 0 0
  rwa [xiLie_zero_left, xiLie_zero_right, xiLie_zero_left, add_zero] at h

/-- The inner derivation `x ↦ x * t₀ - t₀ * x` is an `R`-linear derivation on any `R`-algebra. -/
theorem isLinearDerivation_inner (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (t₀ : A) :
    IsLinearDerivation R (fun x : A ↦ x * t₀ - t₀ * x) := by
  refine ⟨fun r x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · dsimp only
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  · simp only [add_mul, mul_add]
    abel
  · noncomm_ring

/-- The inner derivation `x ↦ x * t₀ - t₀ * x` is an additive derivation on any ring. -/
theorem isAdditiveDerivation_inner {A : Type*} [Ring A] (t₀ : A) :
    IsAdditiveDerivation (fun x : A ↦ x * t₀ - t₀ * x) :=
  (isLinearDerivation_inner ℤ t₀).2

/-- The inner derivation `δ x = x * t₀ - t₀ * x` is homogeneous with respect to any scalar `ξ`. -/
theorem inner_map_smul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (t₀ : A) (ξ : R)
    (x : A) :
    (ξ • x) * t₀ - t₀ * (ξ • x) = ξ • (x * t₀ - t₀ * x) :=
  (isLinearDerivation_inner R t₀).1 ξ x

/-- Every additive derivation `δ` commuting with `ξ • ·` is an additive $\xi$-Lie derivation. -/
theorem IsAdditiveDerivation.isAdditiveXiLieDerivation_of_map_smul {R A : Type*}
    [NonUnitalNonAssocRing A] [DistribSMul R A] {ξ : R} {δ : A → A}
    (hδ : IsAdditiveDerivation δ) (hsmul : ∀ x : A, δ (ξ • x) = ξ • δ x) :
    IsAdditiveXiLieDerivation ξ δ := by
  let d : A →+ A := hδ.toAddMonoidHom
  refine ⟨hδ.1, fun x y ↦ ?_⟩
  have hsub : ∀ u v : A, δ (u - v) = δ u - δ v := d.map_sub
  rw [xiLie_def, hsub, hδ.2 x y, hsmul (y * x), hδ.2 y x, smul_add, xiLie_def, xiLie_def]
  abel

/-- The inner derivation `x ↦ x * t₀ - t₀ * x` is an additive $\xi$-Lie derivation on any
`R`-algebra. -/
theorem isAdditiveXiLieDerivation_inner {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ξ : R) (t₀ : A) :
    IsAdditiveXiLieDerivation ξ (fun x : A ↦ x * t₀ - t₀ * x) :=
  (isAdditiveDerivation_inner t₀).isAdditiveXiLieDerivation_of_map_smul (inner_map_smul t₀ ξ)

/-- Subtracting an inner derivation `x ↦ x * t₀ - t₀ * x` preserves and reflects
`IsNonlinearDerivation`. -/
theorem isNonlinearDerivation_sub_inner_iff {A : Type*} [Ring A] {Φ : A → A} (t₀ : A) :
    IsNonlinearDerivation (fun x : A ↦ Φ x - (x * t₀ - t₀ * x)) ↔ IsNonlinearDerivation Φ := by
  have hinner := (isAdditiveDerivation_inner t₀).2
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h x y
    have hd : x * y * t₀ - t₀ * (x * y) =
        (x * t₀ - t₀ * x) * y + x * (y * t₀ - t₀ * y) := hinner x y
    dsimp only at hxy
    rw [hd] at hxy
    have hlin : Φ (x * y) - (Φ x * y + x * Φ y) =
        (Φ (x * y) - ((x * t₀ - t₀ * x) * y + x * (y * t₀ - t₀ * y))) -
          ((Φ x - (x * t₀ - t₀ * x)) * y + x * (Φ y - (y * t₀ - t₀ * y))) := by
      noncomm_ring
    exact sub_eq_zero.mp (by rw [hlin, hxy, sub_self])
  · have hd : x * y * t₀ - t₀ * (x * y) =
        (x * t₀ - t₀ * x) * y + x * (y * t₀ - t₀ * y) := hinner x y
    dsimp only
    rw [h x y, hd]
    noncomm_ring

/-- Subtracting an inner derivation `x ↦ x * t₀ - t₀ * x` preserves and reflects
`IsAdditiveDerivation`. -/
theorem isAdditiveDerivation_sub_inner_iff {A : Type*} [Ring A] {Φ : A → A} (t₀ : A) :
    IsAdditiveDerivation (fun x : A ↦ Φ x - (x * t₀ - t₀ * x)) ↔ IsAdditiveDerivation Φ := by
  rw [isAdditiveDerivation_iff, isAdditiveDerivation_iff, isNonlinearDerivation_sub_inner_iff]
  refine and_congr_left fun _ ↦ ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h x y
    have hd : (x + y) * t₀ - t₀ * (x + y) =
        (x * t₀ - t₀ * x) + (y * t₀ - t₀ * y) := (isAdditiveDerivation_inner t₀).1 x y
    rw [hd] at hxy
    have hlin : Φ (x + y) - (Φ x + Φ y) =
        (Φ (x + y) - ((x * t₀ - t₀ * x) + (y * t₀ - t₀ * y))) -
          ((Φ x - (x * t₀ - t₀ * x)) + (Φ y - (y * t₀ - t₀ * y))) := by abel
    exact sub_eq_zero.mp (by rw [hlin, hxy, sub_self])
  · have hd : (x + y) * t₀ - t₀ * (x + y) =
        (x * t₀ - t₀ * x) + (y * t₀ - t₀ * y) := (isAdditiveDerivation_inner t₀).1 x y
    rw [h x y, hd]
    abel

/-- Subtracting an inner derivation `x ↦ x * t₀ - t₀ * x` preserves and reflects
`IsNonlinearXiLieDerivation ξ`. -/
theorem isNonlinearXiLieDerivation_sub_inner_iff {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ξ : R) {Φ : A → A} (t₀ : A) :
    IsNonlinearXiLieDerivation ξ (fun x : A ↦ Φ x - (x * t₀ - t₀ * x)) ↔
      IsNonlinearXiLieDerivation ξ Φ := by
  have hinner := (isAdditiveXiLieDerivation_inner ξ t₀).2
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h x y
    have hd : xiLie ξ x y * t₀ - t₀ * xiLie ξ x y =
        xiLie ξ (x * t₀ - t₀ * x) y + xiLie ξ x (y * t₀ - t₀ * y) := hinner x y
    dsimp only at hxy
    rw [xiLie_sub_left, xiLie_sub_right, hd] at hxy
    have hlin : Φ (xiLie ξ x y) - (xiLie ξ (Φ x) y + xiLie ξ x (Φ y)) =
        (Φ (xiLie ξ x y) -
            (xiLie ξ (x * t₀ - t₀ * x) y + xiLie ξ x (y * t₀ - t₀ * y))) -
          ((xiLie ξ (Φ x) y - xiLie ξ (x * t₀ - t₀ * x) y) +
            (xiLie ξ x (Φ y) - xiLie ξ x (y * t₀ - t₀ * y))) := by abel
    exact sub_eq_zero.mp (by rw [hlin, hxy, sub_self])
  · have hd : xiLie ξ x y * t₀ - t₀ * xiLie ξ x y =
        xiLie ξ (x * t₀ - t₀ * x) y + xiLie ξ x (y * t₀ - t₀ * y) := hinner x y
    calc Φ (xiLie ξ x y) - (xiLie ξ x y * t₀ - t₀ * xiLie ξ x y)
        = (xiLie ξ (Φ x) y + xiLie ξ x (Φ y)) -
            (xiLie ξ (x * t₀ - t₀ * x) y + xiLie ξ x (y * t₀ - t₀ * y)) := by rw [h x y, hd]
      _ = (xiLie ξ (Φ x) y - xiLie ξ (x * t₀ - t₀ * x) y) +
            (xiLie ξ x (Φ y) - xiLie ξ x (y * t₀ - t₀ * y)) := by abel
      _ = xiLie ξ (Φ x - (x * t₀ - t₀ * x)) y + xiLie ξ x (Φ y - (y * t₀ - t₀ * y)) := by
            rw [← xiLie_sub_left, ← xiLie_sub_right]

/-- Perturbing an additive derivation `σ` by a center-valued map `τ` vanishing on all commutators
yields a nonlinear Lie derivation `x ↦ σ x + τ x` (which need not be additive unless `τ` is). -/
theorem isNonlinearLieDerivation_add_of_range_subset_center {A : Type*} [NonUnitalRing A]
    {σ τ : A → A} (hσ : IsAdditiveDerivation σ) (hτ_center : ∀ x : A, τ x ∈ Set.center A)
    (hτ_comm : ∀ x y : A, τ (x * y - y * x) = 0) :
    IsNonlinearLieDerivation (fun x : A ↦ σ x + τ x) := by
  let d : A →+ A := hσ.toAddMonoidHom
  have hd_sub : ∀ x y : A, σ (x - y) = σ x - σ y := d.map_sub
  intro x y
  have hcx : τ x * y = y * τ x := (Semigroup.mem_center_iff.mp (hτ_center x) y).symm
  have hcy : x * τ y = τ y * x := Semigroup.mem_center_iff.mp (hτ_center y) x
  dsimp only
  rw [hτ_comm x y, add_zero, hd_sub, hσ.2 x y, hσ.2 y x]
  simp only [add_mul, mul_add, hcx, hcy]
  abel

end BasicAndPerturbations

/-! ### 5. Brešar's theorem on additive Jordan derivations of semiprime rings -/

section BresarJordanDerivation

/-- In a `2`-torsion-free semiprime ring `A`, if `∀ r : A, u * r * v + v * r * u = 0`, then
`∀ x : A, u * x * v = 0`. -/
private lemma mul_mul_eq_zero_of_forall_mul_mul_add_eq_zero {A : Type*} [Ring A]
    [IsSemiprimeRing A] (h2 : ∀ x : A, (2 : ℕ) • x = 0 → x = 0) {u v : A}
    (h : ∀ r : A, u * r * v + v * r * u = 0) (x : A) :
    u * x * v = 0 := by
  have huv : ∀ r : A, u * r * v = -(v * r * u) := fun r ↦ eq_neg_of_add_eq_zero_left (h r)
  have hvu : ∀ r : A, v * r * u = -(u * r * v) := fun r ↦ eq_neg_of_add_eq_zero_right (h r)
  refine isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance (u * x * v) fun y ↦ ?_
  have heq : (u * x * v) * y * (u * x * v) = -((u * x * v) * y * (u * x * v)) := calc
    (u * x * v) * y * (u * x * v) = (-(v * x * u)) * y * (u * x * v) := by rw [huv x]
    _ = -((v * (x * u * y) * u) * (x * v)) := by simp only [neg_mul, mul_assoc]
    _ = -((-(u * (x * u * y) * v)) * (x * v)) := by rw [hvu (x * u * y)]
    _ = (u * x) * (u * y * v) * (x * v) := by simp only [neg_mul, neg_neg, mul_assoc]
    _ = (u * x) * (-(v * y * u)) * (x * v) := by rw [huv y]
    _ = -((u * x * v) * y * (u * x * v)) := by simp only [mul_neg, neg_mul, mul_assoc]
  exact h2 _ (by rw [two_nsmul, ← add_eq_zero_iff_eq_neg.mpr heq])

/-- In a semiprime ring `A`, if `w₁ + w₂ = 0` and `∀ y : A, w₁ * y * w₂ = 0`, then `w₁ = 0`. -/
private lemma eq_zero_of_add_eq_zero_of_forall_mul_mul_eq_zero {A : Type*} [Ring A]
    [IsSemiprimeRing A] {w₁ w₂ : A} (hadd : w₁ + w₂ = 0) (hmul : ∀ y : A, w₁ * y * w₂ = 0) :
    w₁ = 0 := by
  have hw₂ : w₂ = -w₁ := eq_neg_of_add_eq_zero_right hadd
  refine isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance w₁ fun y ↦ ?_
  have hy := hmul y
  rwa [hw₂, mul_neg, neg_eq_zero] at hy

/-- An additive Jordan derivation on a `2`-torsion-free ring satisfies the Leibniz rule on squares
`d (x * x) = d x * x + x * d x`. -/
private lemma jordan_map_mul_self {A : Type*} [Ring A]
    (h2 : ∀ x : A, (2 : ℕ) • x = 0 → x = 0) (d : A →+ A)
    (hJ : ∀ x y : A, d (x * y + y * x) = d x * y + x * d y + d y * x + y * d x) (x : A) :
    d (x * x) = d x * x + x * d x := by
  have h2eq : (2 : ℕ) • d (x * x) = (2 : ℕ) • (d x * x + x * d x) := calc
    (2 : ℕ) • d (x * x) = d (x * x + x * x) := by rw [two_nsmul, map_add]
    _ = d x * x + x * d x + d x * x + x * d x := hJ x x
    _ = (2 : ℕ) • (d x * x + x * d x) := by rw [two_nsmul]; abel
  exact sub_eq_zero.mp (h2 _ (by rwa [smul_sub, sub_eq_zero]))

/-- An additive Jordan derivation on a `2`-torsion-free ring satisfies the triple Leibniz rule
`d (x * y * x) = d x * y * x + x * d y * x + x * y * d x`. -/
private lemma jordan_map_aba {A : Type*} [Ring A]
    (h2 : ∀ x : A, (2 : ℕ) • x = 0 → x = 0) (d : A →+ A)
    (hJ : ∀ x y : A, d (x * y + y * x) = d x * y + x * d y + d y * x + y * d x) (x y : A) :
    d (x * y * x) = d x * y * x + x * d y * x + x * y * d x := by
  have hsq := jordan_map_mul_self h2 d hJ x
  have hid : (2 : ℕ) • (x * y * x) =
      (x * (x * y + y * x) + (x * y + y * x) * x) - (x * x * y + y * (x * x)) := by
    rw [two_nsmul]; noncomm_ring
  have h2eq : (2 : ℕ) • d (x * y * x) = (2 : ℕ) • (d x * y * x + x * d y * x + x * y * d x) := calc
    (2 : ℕ) • d (x * y * x) = d ((2 : ℕ) • (x * y * x)) := (map_nsmul d 2 (x * y * x)).symm
    _ = d (x * (x * y + y * x) + (x * y + y * x) * x) - d (x * x * y + y * (x * x)) := by
      rw [hid, map_sub]
    _ = (2 : ℕ) • (d x * y * x + x * d y * x + x * y * d x) := by
      rw [hJ x (x * y + y * x), hJ (x * x) y, hJ x y, hsq, two_nsmul]
      noncomm_ring
  exact sub_eq_zero.mp (h2 _ (by rwa [smul_sub, sub_eq_zero]))

/-- Polarized triple Leibniz rule `d (x * y * z + z * y * x)` for an additive Jordan derivation on
a `2`-torsion-free ring. -/
private lemma jordan_map_abc_add_cba {A : Type*} [Ring A]
    (h2 : ∀ x : A, (2 : ℕ) • x = 0 → x = 0) (d : A →+ A)
    (hJ : ∀ x y : A, d (x * y + y * x) = d x * y + x * d y + d y * x + y * d x) (x y z : A) :
    d (x * y * z + z * y * x) =
      d x * y * z + x * d y * z + x * y * d z + d z * y * x + z * d y * x + z * y * d x := by
  have hxyx := jordan_map_aba h2 d hJ
  have hlin : (x + z) * y * (x + z) = x * y * x + (x * y * z + z * y * x) + z * y * z := by
    noncomm_ring
  have h1 : (d x + d z) * y * (x + z) + (x + z) * d y * (x + z) + (x + z) * y * (d x + d z) =
      d (x * y * x) + d (x * y * z + z * y * x) + d (z * y * z) := by
    calc (d x + d z) * y * (x + z) + (x + z) * d y * (x + z) + (x + z) * y * (d x + d z)
        = d ((x + z) * y * (x + z)) := by rw [hxyx (x + z) y, map_add d x z]
      _ = d (x * y * x + (x * y * z + z * y * x) + z * y * z) := congrArg d hlin
      _ = d (x * y * x) + d (x * y * z + z * y * x) + d (z * y * z) := by rw [map_add, map_add]
  rw [hxyx x y, hxyx z y] at h1
  have h2eq :
      d x * y * z + x * d y * z + x * y * d z + d z * y * x + z * d y * x + z * y * d x =
        ((d x + d z) * y * (x + z) + (x + z) * d y * (x + z) + (x + z) * y * (d x + d z)) -
          (d x * y * x + x * d y * x + x * y * d x) -
          (d z * y * z + z * d y * z + z * y * d z) := by noncomm_ring
  rw [h2eq, h1]
  abel

/-- For an additive Jordan derivation `d` on a `2`-torsion-free semiprime ring `A`, its Leibniz
defect `δ a b = d (a * b) - d a * b - a * d b` satisfies
`δ a b * x * (c * e - e * c) = 0` and `(c * e - e * c) * x * δ a b = 0` for all `a, b, c, e, x`. -/
private lemma jordan_defect_kill_commutators {A : Type*} [Ring A] [IsSemiprimeRing A]
    (h2 : ∀ x : A, (2 : ℕ) • x = 0 → x = 0) (d : A →+ A)
    (hJ : ∀ x y : A, d (x * y + y * x) = d x * y + x * d y + d y * x + y * d x) :
    (∀ a b c e x : A, (d (a * b) - d a * b - a * d b) * x * (c * e - e * c) = 0) ∧
      (∀ a b c e x : A, (c * e - e * c) * x * (d (a * b) - d a * b - a * d b) = 0) := by
  let δ : A → A → A := fun a b ↦ d (a * b) - d a * b - a * d b
  have hxyx := jordan_map_aba h2 d hJ
  have hxyz := jordan_map_abc_add_cba h2 d hJ
  have hδ_skew : ∀ a b : A, δ b a = -δ a b := fun a b ↦ by
    have hsum : δ a b + δ b a = 0 := by
      dsimp only [δ]
      have hrew : (d (a * b) - d a * b - a * d b) + (d (b * a) - d b * a - b * d a) =
          d (a * b + b * a) - (d a * b + a * d b + d b * a + b * d a) := by
        rw [map_add]; abel
      rw [hrew, hJ a b, sub_self]
    exact eq_neg_of_add_eq_zero_right hsum
  have hδ_add_left : ∀ a₁ a₂ b : A, δ (a₁ + a₂) b = δ a₁ b + δ a₂ b := fun a₁ a₂ b ↦ by
    dsimp only [δ]; rw [add_mul, map_add, map_add, add_mul, add_mul]; abel
  have hδ_add_right : ∀ a b₁ b₂ : A, δ a (b₁ + b₂) = δ a b₁ + δ a b₂ := fun a b₁ b₂ ↦ by
    dsimp only [δ]; rw [mul_add, map_add, map_add, mul_add, mul_add]; abel
  have hstep_e : ∀ a b x : A,
      δ a b * x * (a * b - b * a) + (a * b - b * a) * x * δ a b = 0 := fun a b x ↦ by
    have hw1 := hxyz (a * b) x (b * a)
    have hw2 : d ((a * b) * x * (b * a) + (b * a) * x * (a * b)) =
        d (a * (b * x * b) * a) + d (b * (a * x * a) * b) := by
      rw [← map_add]; congr 1; noncomm_ring
    rw [hxyx a (b * x * b), hxyx b x, hxyx b (a * x * a), hxyx a x] at hw2
    have hdiff := sub_eq_zero.mpr (hw1.symm.trans hw2)
    have hid : δ a b * x * (a * b - b * a) + (a * b - b * a) * x * δ a b =
        (δ a b * x * (b * a) + (a * b) * x * (-δ a b) +
          (-δ a b) * x * (a * b) + (b * a) * x * δ a b) * (-1) := by noncomm_ring
    have hexp : δ a b * x * (b * a) + (a * b) * x * δ b a +
        δ b a * x * (a * b) + (b * a) * x * δ a b =
        (d (a * b) * x * (b * a) + (a * b) * d x * (b * a) + (a * b) * x * d (b * a) +
          d (b * a) * x * (a * b) + (b * a) * d x * (a * b) + (b * a) * x * d (a * b)) -
        ((d a * (b * x * b) * a + a * (d b * x * b + b * d x * b + b * x * d b) * a +
            a * (b * x * b) * d a) +
          (d b * (a * x * a) * b + b * (d a * x * a + a * d x * a + a * x * d a) * b +
            b * (a * x * a) * d b)) := by dsimp only [δ]; noncomm_ring
    rw [← hexp, hδ_skew a b] at hdiff
    rw [hid, hdiff, zero_mul]
  have hkill_ab_left : ∀ a b x : A, δ a b * x * (a * b - b * a) = 0 := fun a b x ↦
    mul_mul_eq_zero_of_forall_mul_mul_add_eq_zero h2 (hstep_e a b) x
  have hkill_ab_right : ∀ a b x : A, (a * b - b * a) * x * δ a b = 0 := fun a b x ↦
    mul_mul_eq_zero_of_forall_mul_mul_add_eq_zero h2
      (fun r ↦ by rw [add_comm]; exact hstep_e a b r) x
  have hkill_cb_left : ∀ a b c x : A, δ a b * x * (c * b - b * c) = 0 := fun a b c x ↦ by
    have hlin := hkill_ab_left (a + c) b x
    have hsplit : δ (a + c) b * x * ((a + c) * b - b * (a + c)) =
        δ a b * x * (a * b - b * a) + δ c b * x * (c * b - b * c) +
          (δ a b * x * (c * b - b * c) + δ c b * x * (a * b - b * a)) := by
      rw [hδ_add_left]; noncomm_ring
    rw [hsplit, hkill_ab_left a b x, hkill_ab_left c b x, add_zero, zero_add] at hlin
    refine eq_zero_of_add_eq_zero_of_forall_mul_mul_eq_zero hlin fun y ↦ ?_
    calc (δ a b * x * (c * b - b * c)) * y * (δ c b * x * (a * b - b * a))
        = δ a b * x * ((c * b - b * c) * y * δ c b) * x * (a * b - b * a) := by
          simp only [mul_assoc]
      _ = 0 := by rw [hkill_ab_right c b y, mul_zero, zero_mul, zero_mul]
  have hkill_cb_right : ∀ a b c x : A, (c * b - b * c) * x * δ a b = 0 := fun a b c x ↦ by
    have hlin := hkill_ab_right (a + c) b x
    have hsplit : ((a + c) * b - b * (a + c)) * x * δ (a + c) b =
        (a * b - b * a) * x * δ a b + (c * b - b * c) * x * δ c b +
          ((c * b - b * c) * x * δ a b + (a * b - b * a) * x * δ c b) := by
      rw [hδ_add_left]; noncomm_ring
    rw [hsplit, hkill_ab_right a b x, hkill_ab_right c b x, add_zero, zero_add] at hlin
    refine eq_zero_of_add_eq_zero_of_forall_mul_mul_eq_zero hlin fun y ↦ ?_
    calc ((c * b - b * c) * x * δ a b) * y * ((a * b - b * a) * x * δ c b)
        = (c * b - b * c) * x * (δ a b * y * (a * b - b * a)) * x * δ c b := by
          simp only [mul_assoc]
      _ = 0 := by rw [hkill_ab_left a b y, mul_zero, zero_mul, zero_mul]
  have hkill_comm_left : ∀ a b c e x : A, δ a b * x * (c * e - e * c) = 0 := fun a b c e x ↦ by
    have hlin := hkill_cb_left a (b + e) c x
    have hsplit : δ a (b + e) * x * (c * (b + e) - (b + e) * c) =
        δ a b * x * (c * b - b * c) + δ a e * x * (c * e - e * c) +
          (δ a b * x * (c * e - e * c) + δ a e * x * (c * b - b * c)) := by
      rw [hδ_add_right]; noncomm_ring
    rw [hsplit, hkill_cb_left a b c x, hkill_cb_left a e c x, add_zero, zero_add] at hlin
    refine eq_zero_of_add_eq_zero_of_forall_mul_mul_eq_zero hlin fun y ↦ ?_
    calc (δ a b * x * (c * e - e * c)) * y * (δ a e * x * (c * b - b * c))
        = δ a b * x * ((c * e - e * c) * y * δ a e) * x * (c * b - b * c) := by
          simp only [mul_assoc]
      _ = 0 := by rw [hkill_cb_right a e c y, mul_zero, zero_mul, zero_mul]
  refine ⟨hkill_comm_left, fun a b c e x ↦ ?_⟩
  have hlin := hkill_cb_right a (b + e) c x
  have hsplit : (c * (b + e) - (b + e) * c) * x * δ a (b + e) =
      (c * b - b * c) * x * δ a b + (c * e - e * c) * x * δ a e +
        ((c * e - e * c) * x * δ a b + (c * b - b * c) * x * δ a e) := by
    rw [hδ_add_right]; noncomm_ring
  rw [hsplit, hkill_cb_right a b c x, hkill_cb_right a e c x, add_zero, zero_add] at hlin
  refine eq_zero_of_add_eq_zero_of_forall_mul_mul_eq_zero hlin fun y ↦ ?_
  calc ((c * e - e * c) * x * δ a b) * y * ((c * b - b * c) * x * δ a e)
      = (c * e - e * c) * x * (δ a b * y * (c * b - b * c)) * x * δ a e := by simp only [mul_assoc]
    _ = 0 := by rw [hkill_cb_left a b c y, mul_zero, zero_mul, zero_mul]

/-- **Brešar's Theorem** (M. Brešar, *Proc. Amer. Math. Soc.* 104 (1988), 1003–1006): every
additive Jordan derivation on a `2`-torsion-free semiprime ring is an additive derivation. -/
theorem isAdditiveDerivation_of_isAdditiveJordanDerivation {A : Type*} [Ring A]
    [IsSemiprimeRing A] (h2 : ∀ x : A, (2 : ℕ) • x = 0 → x = 0) {Φ : A → A}
    (hΦ : IsAdditiveJordanDerivation Φ) : IsAdditiveDerivation Φ := by
  let d : A →+ A := AddMonoidHom.mk' Φ hΦ.1
  have hd_apply : ∀ x : A, d x = Φ x := fun _ ↦ rfl
  have hJ : ∀ x y : A, d (x * y + y * x) = d x * y + x * d y + d y * x + y * d x := hΦ.2
  have h2_cancel : ∀ {x y : A}, (2 : ℕ) • x = (2 : ℕ) • y → x = y := fun {x y} hxy ↦
    sub_eq_zero.mp (h2 (x - y) (by rwa [smul_sub, sub_eq_zero]))
  obtain ⟨hkill_comm_left, hkill_comm_right⟩ := jordan_defect_kill_commutators h2 d hJ
  refine ⟨hΦ.1, fun a b ↦ ?_⟩
  let u : A := d (a * b) - d a * b - a * d b
  suffices hu0 : u = 0 by
    have hsub : d (a * b) - (d a * b + a * d b) = u := by dsimp only [u]; abel
    simpa only [hd_apply] using sub_eq_zero.mp (hsub.trans hu0)
  have hu_comm : ∀ c : A, u * c = c * u := fun c ↦ by
    suffices hk : u * c - c * u = 0 from sub_eq_zero.mp hk
    refine isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance (u * c - c * u) fun y ↦ ?_
    have h1 : (u * c - c * u) * y * u = 0 := hkill_comm_right a b u c y
    have h2 : (u * c - c * u) * (y * c) * u = 0 := hkill_comm_right a b u c (y * c)
    calc (u * c - c * u) * y * (u * c - c * u)
        = ((u * c - c * u) * y * u) * c - (u * c - c * u) * (y * c) * u := by noncomm_ring
      _ = 0 := by rw [h1, h2, zero_mul, sub_zero]
  have hu_ann_comm : ∀ r s : A, u * (r * s - s * r) = 0 := fun r s ↦ by
    refine isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance (u * (r * s - s * r))
      fun y ↦ ?_
    have h1 : u * ((r * s - s * r) * y) * (r * s - s * r) = 0 :=
      hkill_comm_left a b r s ((r * s - s * r) * y)
    calc (u * (r * s - s * r)) * y * (u * (r * s - s * r))
        = (u * ((r * s - s * r) * y)) * u * (r * s - s * r) := by simp only [mul_assoc]
      _ = u * (u * ((r * s - s * r) * y) * (r * s - s * r)) := by
        rw [← hu_comm (u * ((r * s - s * r) * y)), mul_assoc]
      _ = 0 := by rw [h1, mul_zero]
  have hrsu : ∀ r s : A, r * s * u = s * r * u := fun r s ↦ by
    have h := hu_ann_comm r s
    rwa [hu_comm (r * s - s * r), sub_mul, sub_eq_zero] at h
  have hd_ru_u : ∀ r : A, d (r * u) * u = d r * u * u + r * d u * u := fun r ↦ h2_cancel <| by
    have hru : r * u + r * u = r * u + u * r := by rw [hu_comm r]
    have ht3 : d u * r * u = r * d u * u := hrsu (d u) r
    have ht4 : u * d r * u = d r * u * u := by rw [hu_comm (d r)]
    calc (2 : ℕ) • (d (r * u) * u)
        = (d (r * u) + d (r * u)) * u := by rw [two_nsmul]; noncomm_ring
      _ = d (r * u + r * u) * u := by rw [map_add]
      _ = d (r * u + u * r) * u := by rw [hru]
      _ = d r * u * u + r * d u * u + d u * r * u + u * d r * u := by rw [hJ r u]; noncomm_ring
      _ = (2 : ℕ) • (d r * u * u + r * d u * u) := by rw [ht3, ht4, two_nsmul]; noncomm_ring
  have hway1 : (2 : ℕ) • (d (a * b * u) * u) =
      (2 : ℕ) • (d (a * b) * u * u + a * b * d u * u) := by
    rw [hd_ru_u (a * b)]
  have hway2 : (2 : ℕ) • (d (a * b * u) * u) =
      (2 : ℕ) • ((d a * b + a * d b) * u * u + a * b * d u * u) := by
    have habu : (2 : ℕ) • (a * b * u) = a * (b * u) + (b * u) * a := by
      have hba : a * b * u = (b * u) * a := by
        rw [hrsu a b, mul_assoc b a u, ← hu_comm a, ← mul_assoc b u a]
      rw [two_nsmul]
      calc a * b * u + a * b * u = a * (b * u) + a * b * u := by rw [mul_assoc a b u]
        _ = a * (b * u) + (b * u) * a := by rw [hba]
    have ht1 : d a * (b * u) * u = d a * b * u * u := by simp only [mul_assoc]
    have ht2 : a * d (b * u) * u = a * d b * u * u + a * b * d u * u := by
      rw [mul_assoc a (d (b * u)) u, hd_ru_u b]; noncomm_ring
    have ht3 : d (b * u) * a * u = a * d b * u * u + a * b * d u * u := by
      rw [hrsu (d (b * u)) a, ht2]
    have ht4 : (b * u) * d a * u = d a * b * u * u := by
      rw [mul_assoc b u (d a), hu_comm (d a), ← mul_assoc b (d a) u, hrsu b (d a)]
    calc (2 : ℕ) • (d (a * b * u) * u)
        = (d (a * b * u) + d (a * b * u)) * u := by rw [two_nsmul]; noncomm_ring
      _ = d ((2 : ℕ) • (a * b * u)) * u := by rw [two_nsmul, map_add]
      _ = d (a * (b * u) + (b * u) * a) * u := congrArg (fun z ↦ d z * u) habu
      _ = d a * (b * u) * u + a * d (b * u) * u +
            d (b * u) * a * u + (b * u) * d a * u := by rw [hJ a (b * u)]; noncomm_ring
      _ = (2 : ℕ) • ((d a * b + a * d b) * u * u + a * b * d u * u) := by
        rw [ht1, ht2, ht3, ht4, two_nsmul]; noncomm_ring
  have h2uuu : (2 : ℕ) • (u * u * u) = 0 := by
    have hdiff := sub_eq_zero.mpr (hway1.symm.trans hway2)
    have hrew : (2 : ℕ) • (d (a * b) * u * u + a * b * d u * u) -
        (2 : ℕ) • ((d a * b + a * d b) * u * u + a * b * d u * u) = (2 : ℕ) • (u * u * u) := by
      have hu_sub : d (a * b) * u * u - (d a * b + a * d b) * u * u = u * u * u := by
        calc d (a * b) * u * u - (d a * b + a * d b) * u * u
            = (d (a * b) - d a * b - a * d b) * u * u := by noncomm_ring
          _ = u * u * u := rfl
      rw [two_nsmul, two_nsmul, two_nsmul, ← hu_sub]
      noncomm_ring
    rwa [hrew] at hdiff
  have huuu : u * u * u = 0 := h2 (u * u * u) h2uuu
  have huu : u * u = 0 :=
    isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance (u * u) fun y ↦ by
      calc (u * u) * y * (u * u) = (u * u) * (y * u) * u := by simp only [mul_assoc]
        _ = (u * u) * (u * y) * u := by rw [hu_comm y]
        _ = (u * u * u) * (y * u) := by simp only [mul_assoc]
        _ = 0 := by rw [huuu, zero_mul]
  exact isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance u fun y ↦ by
    rw [mul_assoc, ← hu_comm y, ← mul_assoc, huu, zero_mul]

/-- Post-additivity reduction for $\xi$-Lie derivations (`ξ ≠ 1`) on semiprime complex algebras:
if an additive map `Φ : A → A` satisfies `IsNonlinearXiLieDerivation ξ Φ` and `Φ 1 = 0`, then `Φ`
is an additive derivation and satisfies `Φ (ξ • T) = ξ • Φ T` for all `T : A`. -/
theorem isAdditiveDerivation_and_map_smul_of_isAdditive_isNonlinearXiLieDerivation
    {A : Type*} [Ring A] [Algebra ℂ A] [IsSemiprimeRing A] {ξ : ℂ} (hξ : ξ ≠ 1) {Φ : A → A}
    (hΦ : IsNonlinearXiLieDerivation ξ Φ) (h1 : Φ 1 = 0)
    (hadd : ∀ x y : A, Φ (x + y) = Φ x + Φ y) :
    IsAdditiveDerivation Φ ∧ ∀ T : A, Φ (ξ • T) = ξ • Φ T := by
  let d : A →+ A := AddMonoidHom.mk' Φ hadd
  have hd_apply : ∀ x : A, d x = Φ x := fun _ ↦ rfl
  have h1ξ_ne : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ.symm
  have hmap_one_sub : ∀ T : A, Φ ((1 - ξ) • T) = (1 - ξ) • Φ T := fun T ↦ by
    calc Φ ((1 - ξ) • T) = Φ (xiLie ξ 1 T) := by rw [xiLie_one_left]
      _ = xiLie ξ (Φ 1) T + xiLie ξ 1 (Φ T) := hΦ 1 T
      _ = (1 - ξ) • Φ T := by rw [h1, xiLie_zero_left, zero_add, xiLie_one_left]
  have hmap_ξ : ∀ T : A, Φ (ξ • T) = ξ • Φ T := fun T ↦ by
    have hsum : d ((1 - ξ) • T) + d (ξ • T) = d T := by
      rw [← map_add, ← add_smul, sub_add_cancel, one_smul]
    have hsum' : (1 - ξ) • Φ T + Φ (ξ • T) = Φ T := by
      simpa only [hd_apply, hmap_one_sub T] using hsum
    calc Φ (ξ • T) = Φ T - (1 - ξ) • Φ T := eq_sub_of_add_eq' hsum'
      _ = ξ • Φ T := by rw [sub_smul, one_smul, sub_sub_cancel]
  have hJordan : IsAdditiveJordanDerivation Φ := by
    refine ⟨hadd, fun s t ↦ ?_⟩
    have hsymm : Φ ((1 - ξ) • (s * t + t * s)) =
        (1 - ξ) • (Φ s * t + s * Φ t + Φ t * s + t * Φ s) := by
      rw [one_sub_smul_add_mul_swap_eq_xiLie_add_xiLie ξ s t, hadd, hΦ s t, hΦ t s]
      simp only [xiLie_def, sub_smul, one_smul, smul_add]
      abel
    rw [hmap_one_sub (s * t + t * s)] at hsymm
    have hcancel := congrArg ((1 - ξ)⁻¹ • ·) hsymm
    simpa only [smul_smul, inv_mul_cancel₀ h1ξ_ne, one_smul] using hcancel
  have h2 : ∀ x : A, (2 : ℕ) • x = 0 → x = 0 := fun x hx ↦ by
    have hx' : (2 : ℂ) • x = 0 := by simpa only [two_smul, two_nsmul] using hx
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    simpa only [smul_smul, inv_mul_cancel₀ h2ne, one_smul, smul_zero] using
      congrArg ((2 : ℂ)⁻¹ • ·) hx'
  exact ⟨isAdditiveDerivation_of_isAdditiveJordanDerivation h2 hJordan, hmap_ξ⟩

end BresarJordanDerivation

end Ring

namespace CStarAlgebra

/-- Every complex $C^*$-algebra is a semiprime ring. -/
instance instIsSemiprimeRing {A : Type*} [CStarAlgebra A] : IsSemiprimeRing A := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  have h1 : (star a * a) * (star a * a) = 0 := by
    calc (star a * a) * (star a * a) = star a * (a * star a * a) := by simp only [mul_assoc]
      _ = 0 := by rw [ha (star a), mul_zero]
  have h2 : star (star a * a) * (star a * a) = 0 := by
    simpa only [star_mul, star_star] using h1
  exact star_mul_self_eq_zero.mp (star_mul_self_eq_zero.mp h2)

end CStarAlgebra

end Papers.arxiv_1302_3927
