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

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Derivation.Basic

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Analysis.Real.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Derivation.Algebraic
import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# Preliminaries on Ring Derivations, Real Derivations, and Ger's Homomorphism Theorem

This module formalizes the introductory definitions, examples, real-derivation properties, and
ring-homomorphism background from Section 1 of Eszter Gselmann, *Notes on the characterization of
derivations* (`arXiv:1307.0633v1`).

## Main declarations

* `Derivation.IsRingDerivation`, `Derivation.isRingDerivation_def`,
  `Derivation.isRingDerivation_iff`, `Derivation.IsRingDerivation.toAddMonoidHom`,
  `Derivation.IsRingDerivation.toDerivation`, `Derivation.isRingDerivation`,
  `Derivation.isRingDerivation_iff_exists_derivation`,
  `Derivation.isRingDerivation_subring_iff`: unbundled additive Leibniz derivations `f : A → M`
  on a commutative ring `A` with values in an `A`-module `M`, their equivalence with
  `Derivation ℤ A M`, and the subring specialization `f : P → Q` for `P : Subring Q`.
* `Derivation.isRingDerivation_polynomial_derivative`,
  `Derivation.polynomial_derivative_ne_zero`: the formal polynomial derivative on `Polynomial R`
  is a ring derivation and is nonzero whenever `R` is nontrivial (in particular over any field).
* `Derivation.isRingDerivation_zero`, `Derivation.apply_eq_zero_of_isAlgebraic_rat`,
  `Derivation.apply_eq_zero_of_mem_algebraicClosure_rat`,
  `Derivation.IsRingDerivation.apply_eq_zero_of_isAlgebraic`,
  `Derivation.IsRingDerivation.apply_eq_zero_of_mem_algebraicClosure`: every real derivation
  `ℝ → ℝ` vanishes on all real algebraic numbers over `ℚ` (`algebraicClosure ℚ ℝ`).
* `Derivation.IsRingDerivation.eq_zero_of_aemeasurable`,
  `Derivation.IsRingDerivation.eq_zero_of_measurable`,
  `Derivation.IsRingDerivation.eq_zero_of_bddAbove_nullMeasurableSet`,
  `Derivation.IsRingDerivation.eq_zero_of_bddAbove_measurableSet`,
  `Derivation.IsRingDerivation.eq_zero_of_bddBelow_nullMeasurableSet`,
  `Derivation.IsRingDerivation.eq_zero_of_bddBelow_measurableSet`: automatic triviality of real
  derivations that are measurable or bounded above or below on a set of positive Lebesgue measure.
* `Derivation.exists_ne_zero_derivation_real`,
  `Derivation.exists_isRingDerivation_real_ne_zero`: existence of nontrivial derivations on `ℝ`
  under standard Lean axioms, constructed by extending a formal partial derivative from a
  transcendence basis of `ℝ / ℚ` along the formally étale tower `ℚ(s) ⊆ ℝ`.
* `NonUnitalRingHom.even_and_two_nsmul_eq_zero_or_exists_nonUnitalRingHom`,
  `NonUnitalRingHom.three_nsmul_even_or_exists_nonUnitalRingHom`,
  `RingHom.even_and_two_nsmul_eq_zero_or_exists_ringHom`,
  `RingHom.three_nsmul_even_or_exists_ringHom`,
  `NonUnitalRingHom.exists_zmod_two_int_not_nonUnitalRingHom`: Ger's dichotomy for the single
  functional equation `f (x + y) + f (x * y) = f x + f y + f x * f y` with `f 0 = 0` on
  possibly non-commutative, non-unital rings with local right units into `2`-torsion-free domains,
  its unital specialization, and a concrete non-homomorphism witness `ZMod 2 → ℤ`.

## Source correspondence

* Section 1, lines 85–98 of `main.tex` (`arXiv:1307.0633v1`):
  `Derivation.IsRingDerivation`, `Derivation.IsRingDerivation.toDerivation`,
  `Derivation.isRingDerivation_iff_exists_derivation`, `Derivation.isRingDerivation_subring_iff`.
* Section 1, lines 103–120 of `main.tex` (`arXiv:1307.0633v1`):
  `Derivation.isRingDerivation_polynomial_derivative`,
  `Derivation.polynomial_derivative_ne_zero`.
* Section 1, lines 121–132 of `main.tex` (`arXiv:1307.0633v1`):
  `Derivation.isRingDerivation_zero`,
  `Derivation.IsRingDerivation.apply_eq_zero_of_isAlgebraic`,
  `Derivation.IsRingDerivation.apply_eq_zero_of_mem_algebraicClosure`,
  `Derivation.IsRingDerivation.eq_zero_of_measurable`,
  `Derivation.IsRingDerivation.eq_zero_of_bddAbove_nullMeasurableSet`,
  `Derivation.IsRingDerivation.eq_zero_of_bddBelow_nullMeasurableSet`,
  `Derivation.exists_ne_zero_derivation_real`,
  `Derivation.exists_isRingDerivation_real_ne_zero`.
* Section 1, unnumbered theorem of Ger (lines 174–187 of
  `main.tex`, `arXiv:1307.0633v1`):
  `NonUnitalRingHom.even_and_two_nsmul_eq_zero_or_exists_nonUnitalRingHom`,
  `NonUnitalRingHom.three_nsmul_even_or_exists_nonUnitalRingHom`,
  `RingHom.even_and_two_nsmul_eq_zero_or_exists_ringHom`,
  `RingHom.three_nsmul_even_or_exists_ringHom`,
  `NonUnitalRingHom.exists_zmod_two_int_not_nonUnitalRingHom`.

-/

@[expose] public section

namespace Papers.arxiv_1307_0633

namespace Derivation

/-! ### Unbundled Ring Derivations and Equivalence with Bundled Derivations -/

section RingDerivation

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- An unbundled ring derivation `f : A → M` from a commutative ring `A` into an `A`-module `M` is
an additive map satisfying the Leibniz rule `f (x * y) = x • f y + y • f x` for all `x, y : A`. -/
def IsRingDerivation (f : A → M) : Prop :=
  (∀ x y : A, f (x + y) = f x + f y) ∧ ∀ x y : A, f (x * y) = x • f y + y • f x

theorem isRingDerivation_def (f : A → M) :
    IsRingDerivation f =
      ((∀ x y : A, f (x + y) = f x + f y) ∧ ∀ x y : A, f (x * y) = x • f y + y • f x) :=
  rfl

@[simp, grind =]
theorem isRingDerivation_iff {f : A → M} :
    IsRingDerivation f ↔
      (∀ x y : A, f (x + y) = f x + f y) ∧ ∀ x y : A, f (x * y) = x • f y + y • f x :=
  Iff.rfl

/-- Additivity of an unbundled ring derivation. -/
theorem IsRingDerivation.map_add {f : A → M} (hf : IsRingDerivation f) (x y : A) :
    f (x + y) = f x + f y :=
  hf.1 x y

/-- Leibniz product rule for an unbundled ring derivation. -/
theorem IsRingDerivation.map_mul {f : A → M} (hf : IsRingDerivation f) (x y : A) :
    f (x * y) = x • f y + y • f x :=
  hf.2 x y

/-- An unbundled ring derivation as an additive group homomorphism `A →+ M`. -/
def IsRingDerivation.toAddMonoidHom {f : A → M} (hf : IsRingDerivation f) : A →+ M :=
  AddMonoidHom.mk' f hf.map_add

@[simp, grind =]
theorem IsRingDerivation.toAddMonoidHom_apply {f : A → M} (hf : IsRingDerivation f) (x : A) :
    hf.toAddMonoidHom x = f x :=
  rfl

theorem IsRingDerivation.coe_toAddMonoidHom {f : A → M} (hf : IsRingDerivation f) :
    ⇑hf.toAddMonoidHom = f :=
  rfl

/-- Every unbundled ring derivation maps `0` to `0`. -/
theorem IsRingDerivation.map_zero {f : A → M} (hf : IsRingDerivation f) : f 0 = 0 :=
  hf.toAddMonoidHom.map_zero

/-- Every unbundled ring derivation commutes with negation. -/
theorem IsRingDerivation.map_neg {f : A → M} (hf : IsRingDerivation f) (x : A) :
    f (-x) = -f x :=
  hf.toAddMonoidHom.map_neg x

/-- Every unbundled ring derivation preserves subtraction. -/
theorem IsRingDerivation.map_sub {f : A → M} (hf : IsRingDerivation f) (x y : A) :
    f (x - y) = f x - f y :=
  hf.toAddMonoidHom.map_sub x y

/-- Every unbundled ring derivation maps `1` to `0`. -/
theorem IsRingDerivation.map_one_eq_zero {f : A → M} (hf : IsRingDerivation f) : f 1 = 0 := by
  have h := hf.map_mul 1 1
  simp only [one_mul, one_smul] at h
  exact add_eq_left.mp h.symm

/-- Bundle an unbundled ring derivation `f : A → M` as a `ℤ`-linear derivation
`Derivation ℤ A M`. -/
def IsRingDerivation.toDerivation {f : A → M} (hf : IsRingDerivation f) : _root_.Derivation ℤ A M :=
  _root_.Derivation.mk' hf.toAddMonoidHom.toIntLinearMap hf.map_mul

@[simp, grind =]
theorem IsRingDerivation.toDerivation_apply {f : A → M} (hf : IsRingDerivation f) (x : A) :
    hf.toDerivation x = f x :=
  rfl

theorem IsRingDerivation.coe_toDerivation {f : A → M} (hf : IsRingDerivation f) :
    ⇑hf.toDerivation = f :=
  rfl

/-- Every bundled `R`-derivation `D : Derivation R A M` satisfies `IsRingDerivation`. -/
theorem isRingDerivation {R : Type*} [CommSemiring R] [Algebra R A] [Module R M]
    (D : _root_.Derivation R A M) : IsRingDerivation (⇑D) :=
  ⟨D.map_add, D.leibniz⟩

/-- A map `f : A → M` is an unbundled ring derivation if and only if it is the underlying map of a
bundled `ℤ`-derivation `Derivation ℤ A M`. -/
theorem isRingDerivation_iff_exists_derivation {f : A → M} :
    IsRingDerivation f ↔ ∃ D : _root_.Derivation ℤ A M, ⇑D = f :=
  ⟨fun hf ↦ ⟨hf.toDerivation, rfl⟩, fun ⟨D, hD⟩ ↦ hD ▸ isRingDerivation D⟩

/-- The identically zero map `0 : A → M` is a ring derivation. -/
theorem isRingDerivation_zero : IsRingDerivation (0 : A → M) :=
  isRingDerivation (0 : _root_.Derivation ℤ A M)

end RingDerivation

section Subring

/-- Specialization of `Derivation.IsRingDerivation` to a map `f : P → Q` from a subring
`P : Subring Q` of a commutative ring `Q` into `Q`, matching the classical subring formulation
`f (x + y) = f x + f y` and `f (x * y) = x * f y + y * f x`. -/
theorem isRingDerivation_subring_iff {Q : Type*} [CommRing Q] (P : Subring Q) (f : P → Q) :
    IsRingDerivation f ↔
      (∀ x y : P, f (x + y) = f x + f y) ∧
        ∀ x y : P, f (x * y) = (x : Q) * f y + (y : Q) * f x := by
  simp only [isRingDerivation_iff, Subring.smul_def, smul_eq_mul]

end Subring

/-! ### Formal Polynomial Derivative Example -/

section Polynomial

/-- On any commutative ring `R`, the formal derivative `Polynomial.derivative` on `Polynomial R`
is a ring derivation. -/
theorem isRingDerivation_polynomial_derivative {R : Type*} [CommRing R] :
    IsRingDerivation (Polynomial.derivative : Polynomial R → Polynomial R) := by
  refine ⟨Polynomial.derivative.map_add, fun p q ↦ ?_⟩
  rw [Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- Over any nontrivial commutative ring `R` (in particular over any field), the formal polynomial
derivative on `Polynomial R` is nonzero. -/
theorem polynomial_derivative_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    (Polynomial.derivative : Polynomial R → Polynomial R) ≠ 0 := by
  intro h
  have hX := _root_.congr_fun h Polynomial.X
  simp only [Polynomial.derivative_X, Pi.zero_apply, one_ne_zero] at hX

end Polynomial

/-! ### Real Derivations: Algebraic Vanishing, Measurable Triviality, and Existence -/

section Real

/-- Every bundled derivation `D : Derivation ℤ ℝ ℝ` vanishes on every real number algebraic over
`ℚ`. -/
theorem apply_eq_zero_of_isAlgebraic_rat (D : _root_.Derivation ℤ ℝ ℝ) {x : ℝ}
    (hx : IsAlgebraic ℚ x) :
    D x = 0 := by
  let Dℚ : _root_.Derivation ℚ ℝ ℝ :=
    _root_.Derivation.mk' D.toLinearMap.toAddMonoidHom.toRatLinearMap D.leibniz
  have hbot : ∀ b ∈ (⊥ : Subalgebra ℚ ℝ), Dℚ b = 0 := by
    rintro b hb
    rw [Algebra.mem_bot] at hb
    obtain ⟨q, rfl⟩ := hb
    exact Dℚ.map_algebraMap q
  have hxbot : IsAlgebraic (⊥ : Subalgebra ℚ ℝ) x :=
    (Subalgebra.isAlgebraic_bot_iff (FaithfulSMul.algebraMap_injective ℚ ℝ)).mpr hx
  exact Dℚ.apply_eq_zero_of_isAlgebraic hbot hxbot

/-- Every bundled derivation `D : Derivation ℤ ℝ ℝ` vanishes on the relative algebraic closure
`algebraicClosure ℚ ℝ` of `ℚ` in `ℝ`. -/
theorem apply_eq_zero_of_mem_algebraicClosure_rat (D : _root_.Derivation ℤ ℝ ℝ) {x : ℝ}
    (hx : x ∈ algebraicClosure ℚ ℝ) : D x = 0 :=
  apply_eq_zero_of_isAlgebraic_rat D ((mem_algebraicClosure_iff (F := ℚ) (E := ℝ)).mp hx)

/-- Every real derivation `f : ℝ → ℝ` vanishes on every real number algebraic over `ℚ`. -/
theorem IsRingDerivation.apply_eq_zero_of_isAlgebraic {f : ℝ → ℝ} (hf : IsRingDerivation f)
    {x : ℝ} (hx : IsAlgebraic ℚ x) : f x = 0 :=
  apply_eq_zero_of_isAlgebraic_rat hf.toDerivation hx

/-- Every real derivation `f : ℝ → ℝ` vanishes on `algebraicClosure ℚ ℝ`. -/
theorem IsRingDerivation.apply_eq_zero_of_mem_algebraicClosure {f : ℝ → ℝ}
    (hf : IsRingDerivation f) {x : ℝ} (hx : x ∈ algebraicClosure ℚ ℝ) : f x = 0 :=
  apply_eq_zero_of_mem_algebraicClosure_rat hf.toDerivation hx

/-- Every Lebesgue almost-everywhere measurable real derivation `f : ℝ → ℝ` is identically zero. -/
theorem IsRingDerivation.eq_zero_of_aemeasurable {f : ℝ → ℝ} (hf : IsRingDerivation f)
    (hmeas : AEMeasurable f MeasureTheory.volume) : f = 0 := by
  funext x
  have hlin := Real.eq_mul_one_of_aemeasurable (f := hf.toAddMonoidHom) hmeas x
  simpa [hf.map_one_eq_zero] using hlin

/-- Every Borel-measurable real derivation `f : ℝ → ℝ` is identically zero. -/
theorem IsRingDerivation.eq_zero_of_measurable {f : ℝ → ℝ} (hf : IsRingDerivation f)
    (hmeas : Measurable f) : f = 0 :=
  hf.eq_zero_of_aemeasurable hmeas.aemeasurable

/-- Every real derivation `f : ℝ → ℝ` bounded above on a Lebesgue null-measurable set of positive
Lebesgue measure is identically zero. -/
theorem IsRingDerivation.eq_zero_of_bddAbove_nullMeasurableSet {f : ℝ → ℝ}
    (hf : IsRingDerivation f) {S : Set ℝ}
    (hS : MeasureTheory.NullMeasurableSet S MeasureTheory.volume)
    (hpos : 0 < MeasureTheory.volume S) (hbdd : BddAbove (f '' S)) : f = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  funext x
  have hlin := Real.eq_mul_one_of_bddAbove_nullMeasurableSet_volume_pos
    (f := hf.toAddMonoidHom) hS hpos (fun y hy ↦ hM ⟨y, hy, rfl⟩) x
  simpa [hf.map_one_eq_zero] using hlin

/-- Every real derivation `f : ℝ → ℝ` bounded above on a Borel-measurable set of positive Lebesgue
measure is identically zero. -/
theorem IsRingDerivation.eq_zero_of_bddAbove_measurableSet {f : ℝ → ℝ} (hf : IsRingDerivation f)
    {S : Set ℝ} (hS : MeasurableSet S) (hpos : 0 < MeasureTheory.volume S)
    (hbdd : BddAbove (f '' S)) : f = 0 :=
  hf.eq_zero_of_bddAbove_nullMeasurableSet hS.nullMeasurableSet hpos hbdd

/-- Every real derivation `f : ℝ → ℝ` bounded below on a Lebesgue null-measurable set of positive
Lebesgue measure is identically zero. -/
theorem IsRingDerivation.eq_zero_of_bddBelow_nullMeasurableSet {f : ℝ → ℝ}
    (hf : IsRingDerivation f) {S : Set ℝ}
    (hS : MeasureTheory.NullMeasurableSet S MeasureTheory.volume)
    (hpos : 0 < MeasureTheory.volume S) (hbdd : BddBelow (f '' S)) : f = 0 := by
  obtain ⟨m, hm⟩ := hbdd
  funext x
  have hlin := Real.eq_mul_one_of_bddBelow_nullMeasurableSet_volume_pos
    (f := hf.toAddMonoidHom) hS hpos (fun y hy ↦ hm ⟨y, hy, rfl⟩) x
  simpa [hf.map_one_eq_zero] using hlin

/-- Every real derivation `f : ℝ → ℝ` bounded below on a Borel-measurable set of positive Lebesgue
measure is identically zero. -/
theorem IsRingDerivation.eq_zero_of_bddBelow_measurableSet {f : ℝ → ℝ} (hf : IsRingDerivation f)
    {S : Set ℝ} (hS : MeasurableSet S) (hpos : 0 < MeasureTheory.volume S)
    (hbdd : BddBelow (f '' S)) : f = 0 :=
  hf.eq_zero_of_bddBelow_nullMeasurableSet hS.nullMeasurableSet hpos hbdd

/-- There exists a nonzero bundled derivation `Derivation ℤ ℝ ℝ` on the real numbers. -/
theorem exists_ne_zero_derivation_real : ∃ D : _root_.Derivation ℤ ℝ ℝ, D ≠ 0 := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  let S : Set ℝ := Set.range ((↑) : s → ℝ)
  have hs_ne : Nonempty s := by
    by_contra h_empty
    rw [not_nonempty_iff] at h_empty
    have hS : S = ∅ := Set.range_eq_empty _
    have hB_bot : Algebra.adjoin ℚ S = ⊥ := by simp [hS]
    have halg_bot : Algebra.IsAlgebraic (Algebra.adjoin ℚ S) ℝ := hs.isAlgebraic
    have halg_rat : Algebra.IsAlgebraic ℚ ℝ := by
      refine ⟨fun x ↦ ?_⟩
      have hx : IsAlgebraic (Algebra.adjoin ℚ S) x := Algebra.IsAlgebraic.isAlgebraic x
      rw [hB_bot] at hx
      exact Subalgebra.isAlgebraic_of_isAlgebraic_bot hx
    have hcard : Cardinal.mk ℝ ≤ max (Cardinal.mk ℚ) Cardinal.aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
    have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 := by
      simpa [Cardinal.mk_le_aleph0] using hcard
    have hcount : (Set.univ : Set ℝ).Countable := by
      rw [Set.countable_univ_iff]
      exact Cardinal.mk_le_aleph0_iff.mp hle
    exact Cardinal.not_countable_real hcount
  obtain ⟨t₀⟩ := hs_ne
  let B := Algebra.adjoin ℚ S
  let F := IntermediateField.adjoin ℚ S
  let e : MvPolynomial s ℚ ≃ₐ[ℚ] B := hs.1.aevalEquiv
  have her : Function.RightInverse e.symm e := e.apply_symm_apply
  let dB : _root_.Derivation ℚ B B :=
    (MvPolynomial.pderiv (R := ℚ) t₀).liftOfRightInverse her (fun p hp ↦ by
      rw [map_eq_zero_iff e e.injective] at hp
      simp [hp])
  let D₀ : _root_.Derivation ℚ B ℝ := (Algebra.linearMap B ℝ).compDer dB
  have : Algebra.FormallyEtale B F :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  have : Algebra.IsAlgebraic B ℝ := hs.isAlgebraic
  have : Algebra.IsAlgebraic F ℝ :=
    Algebra.IsAlgebraic.extendScalars (FaithfulSMul.algebraMap_injective B F)
  have : Algebra.FormallyEtale F ℝ := Algebra.FormallyEtale.of_isSeparable F ℝ
  have : Algebra.FormallyEtale B ℝ := Algebra.FormallyEtale.comp B F ℝ
  let Dℚ : _root_.Derivation ℚ ℝ ℝ := D₀.extendOfFormallyEtale ℝ
  refine ⟨Dℚ.restrictScalars ℤ, fun hzero ↦ ?_⟩
  let b₀ : B := e (MvPolynomial.X t₀)
  have hval : Dℚ (algebraMap B ℝ b₀) = 1 := by
    rw [_root_.Derivation.extendOfFormallyEtale_algebraMap]
    change algebraMap B ℝ (dB (e (MvPolynomial.X t₀))) = 1
    simp [dB]
  have hzero_val : (Dℚ.restrictScalars ℤ) (algebraMap B ℝ b₀) = 0 := by
    rw [hzero]
    rfl
  rw [_root_.Derivation.restrictScalars_apply, hval] at hzero_val
  exact one_ne_zero hzero_val

/-- There exists a nonzero unbundled ring derivation `f : ℝ → ℝ`. -/
theorem exists_isRingDerivation_real_ne_zero : ∃ f : ℝ → ℝ, IsRingDerivation f ∧ f ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_ne_zero_derivation_real
  exact ⟨⇑D, isRingDerivation D, fun hf ↦ hD (_root_.Derivation.coe_injective hf)⟩

end Real

end Derivation

/-! ### Ger's Theorem on the Single Ring Homomorphism Equation -/

namespace NonUnitalRingHom

section Ger

variable {X Y : Type*} [NonUnitalRing X] [NonUnitalRing Y]

private lemma exists_common_right_id (he : ∀ x : X, ∃ e : X, x * e = x) (a b : X) :
    ∃ e : X, a * e = a ∧ b * e = b := by
  obtain ⟨e₁, he₁⟩ := he a
  obtain ⟨e₂, he₂⟩ := he (b - b * e₁)
  refine ⟨e₁ + e₂ - e₁ * e₂, ?_, ?_⟩
  · rw [mul_sub, mul_add, ← mul_assoc, he₁]
    abel
  · have hb : b * e₂ - b * (e₁ * e₂) = b - b * e₁ := by
      rwa [sub_mul, mul_assoc] at he₂
    rw [mul_sub, mul_add, add_sub_assoc, hb]
    abel

private lemma mul_right_id_trans {x e u : X} (hxe : x * e = x) (heu : e * u = e) :
    x * u = x := by
  rw [← hxe, mul_assoc, heu]

private lemma map_add_of_mul_eq {f : X → Y}
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y)
    {z w : X} (hzw : z * w = z) : f (z + w) = f w + f z * f w := by
  have h := hfeq z w
  rw [hzw] at h
  exact eq_of_sub_eq_zero (by
    calc f (z + w) - (f w + f z * f w)
      _ = (f (z + w) + f z) - (f z + f w + f z * f w) := by abel
      _ = 0 := sub_eq_zero.mpr h)

private lemma map_two_nsmul_eq {f : X → Y}
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y)
    {x e u : X} (hxe : x * e = x) (heu : e * u = e) :
    f (2 • x) = f x + f x * f u := by
  have hxu : x * u = x := mul_right_id_trans hxe heu
  have h1 : f (x + e) = f e + f x * f e := map_add_of_mul_eq hfeq hxe
  have h2 : f (e + u) = f u + f e * f u := map_add_of_mul_eq hfeq heu
  have hxeu : (x + e) * u = x + e := by rw [add_mul, hxu, heu]
  have h3 : f (x + e + u) = f u + (f e + f x * f e) * f u := by
    rw [map_add_of_mul_eq hfeq hxeu, h1]
  have h3' : f (x + (e + u)) = f u + f e * f u + f x * (f e * f u) := by
    rw [← add_assoc, h3, add_mul, mul_assoc, ← add_assoc]
  have hx2 : x * (e + u) = 2 • x := by rw [mul_add, hxe, hxu, two_nsmul]
  have h4 := hfeq x (e + u)
  rw [hx2, h3', h2, mul_add] at h4
  exact eq_of_sub_eq_zero (by
    calc f (2 • x) - (f x + f x * f u)
      _ = (f u + f e * f u + f x * (f e * f u) + f (2 • x)) -
            (f x + (f u + f e * f u) + (f x * f u + f x * (f e * f u))) := by abel
      _ = 0 := sub_eq_zero.mpr h4)

private lemma map_eq_neg_map_neg_mul {f : X → Y} (hf0 : f 0 = 0)
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y)
    {x e u : X} (hxe : x * e = x) (heu : e * u = e) :
    f x = -(f (-x) * f u) := by
  have hxu : x * u = x := mul_right_id_trans hxe heu
  have hzero : x * (u - e) = 0 := by rw [mul_sub, hxu, hxe, sub_self]
  have h1 := hfeq x (u - e)
  rw [hzero, hf0, add_zero] at h1
  have h_ne_u : (-e) * u = -e := by rw [neg_mul, heu]
  have h_xse_u : (x - e) * u = x - e := by rw [sub_mul, hxu, heu]
  have h2 : f (u - e) = f u + f (-e) * f u := by
    have heq : u - e = -e + u := by abel
    rw [heq, map_add_of_mul_eq hfeq h_ne_u]
  have h3 : f (x + (u - e)) = f u + f (x - e) * f u := by
    have heq : x + (u - e) = (x - e) + u := by abel
    rw [heq, map_add_of_mul_eq hfeq h_xse_u]
  rw [h3, h2, mul_add] at h1
  have h4 := hfeq x (-e)
  have hxne : x * (-e) = -x := by rw [mul_neg, hxe]
  rw [← sub_eq_add_neg, hxne] at h4
  have h5 : f (x - e) = f x + f (-e) + f x * f (-e) - f (-x) :=
    eq_sub_of_add_eq h4
  have h6 : f (x - e) * f u =
      f x * f u + f (-e) * f u + f x * (f (-e) * f u) - f (-x) * f u := by
    rw [h5, sub_mul, add_mul, add_mul, mul_assoc]
  rw [h6] at h1
  exact eq_of_sub_eq_zero (by
    calc f x - -(f (-x) * f u)
      _ = (f x + (f u + f (-e) * f u) + (f x * f u + f x * (f (-e) * f u))) -
            (f u + (f x * f u + f (-e) * f u + f x * (f (-e) * f u) - f (-x) * f u)) := by abel
      _ = 0 := sub_eq_zero.mpr h1.symm)

private lemma map_neg_eq_neg_map_mul {f : X → Y} (hf0 : f 0 = 0)
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y)
    {x e u : X} (hxe : x * e = x) (heu : e * u = e) :
    f (-x) = -(f x * f u) := by
  have h_neg_xe : (-x) * e = -x := by rw [neg_mul, hxe]
  have h := map_eq_neg_map_neg_mul hf0 hfeq h_neg_xe heu
  simpa only [neg_neg] using h

private lemma sq_eq_self_or_neg_of_map_ne_zero [NoZeroDivisors Y] {f : X → Y} (hf0 : f 0 = 0)
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y)
    {x e u : X} (hxe : x * e = x) (heu : e * u = e) (hfx : f x ≠ 0) :
    f u * f u = f u ∨ f u * f u = -f u := by
  let c : Y := f u
  have h1 : f x = -(f (-x) * c) := map_eq_neg_map_neg_mul hf0 hfeq hxe heu
  have h2 : f (-x) = -(f x * c) := map_neg_eq_neg_map_mul hf0 hfeq hxe heu
  have hcc : f x * (c * c) = f x := by
    have h := h1
    rw [h2, neg_mul, neg_neg, mul_assoc] at h
    exact h.symm
  have hprod : (c * c - c) * (c * c + c) = (c * c) * (c * c) - c * c := by
    rw [mul_add, sub_mul, sub_mul, ← mul_assoc c c c]
    abel
  have hzero : f x * ((c * c - c) * (c * c + c)) = 0 := by
    rw [hprod, mul_sub, ← mul_assoc (f x) (c * c) (c * c), hcc, hcc, sub_self]
  rcases mul_eq_zero.mp hzero with hfx0 | hfactor
  · exact absurd hfx0 hfx
  · rcases mul_eq_zero.mp hfactor with hsub | hadd
    · exact Or.inl (sub_eq_zero.mp hsub)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)

private lemma exists_nonUnitalRingHom_of_map_two_nsmul
    (hY2 : ∀ y : Y, 2 • y = 0 → y = 0) {f : X → Y} (hf0 : f 0 = 0)
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y)
    (hf2 : ∀ z : X, f (2 • z) = 2 • f z) :
    ∃ φ : X →ₙ+* Y, ⇑φ = f := by
  have hdiff : ∀ x y : X, f (x + y) - (f x + f y) = 0 ∧ f x * f y - f (x * y) = 0 := by
    intro x y
    let d : Y := f (x + y) - (f x + f y)
    have hd_eq : f x * f y - f (x * y) = d := by
      have h := hfeq x y
      exact eq_of_sub_eq_zero (by
        calc (f x * f y - f (x * y)) - (f (x + y) - (f x + f y))
          _ = (f x + f y + f x * f y) - (f (x + y) + f (x * y)) := by abel
          _ = 0 := sub_eq_zero.mpr h.symm)
    have h2add : 2 • x + 2 • y = 2 • (x + y) := by
      simp only [two_nsmul]
      abel
    have h2mulX : (2 • x) * (2 • y) = 2 • (2 • (x * y)) := by
      simp only [two_nsmul, mul_add, add_mul]
    have h2mulY : (2 • f x) * (2 • f y) = 2 • (2 • (f x * f y)) := by
      simp only [two_nsmul, mul_add, add_mul]
    have h2eq := hfeq (2 • x) (2 • y)
    rw [h2add, h2mulX, hf2 (x + y), hf2 (2 • (x * y)), hf2 (x * y), hf2 x, hf2 y, h2mulY] at h2eq
    have hd2 : 2 • d = 0 := by
      have hrel : 2 • (2 • (f x * f y - f (x * y))) - 2 • d = 0 := by
        calc 2 • (2 • (f x * f y - f (x * y))) - 2 • (f (x + y) - (f x + f y))
          _ = (2 • f x + 2 • f y + 2 • (2 • (f x * f y))) -
                (2 • f (x + y) + 2 • (2 • f (x * y))) := by abel
          _ = 0 := sub_eq_zero.mpr h2eq.symm
      rw [hd_eq, two_nsmul (2 • d), add_sub_cancel_right] at hrel
      exact hrel
    have hd0 : d = 0 := hY2 d hd2
    exact ⟨hd0, hd_eq.trans hd0⟩
  refine ⟨{
    toFun := f
    map_mul' := fun x y ↦ (sub_eq_zero.mp (hdiff x y).2).symm
    map_zero' := hf0
    map_add' := fun x y ↦ sub_eq_zero.mp (hdiff x y).1
  }, rfl⟩

/-- **Ger's Theorem (strong form for non-unital rings).** Let `X` and `Y` be (not necessarily
commutative or unital) rings such that every `x : X` admits a local right unit `e : X` with
`x * e = x`, while `Y` has no nonzero `2`-torsion and no zero divisors. If `f : X → Y` satisfies
`f 0 = 0` and `f (x + y) + f (x * y) = f x + f y + f x * f y` for all `x, y : X`, then either `f`
is even with `f (2 • x) = 0` for all `x : X`, or `f` is a non-unital ring homomorphism
`X →ₙ+* Y`. -/
theorem even_and_two_nsmul_eq_zero_or_exists_nonUnitalRingHom [NoZeroDivisors Y]
    (he : ∀ x : X, ∃ e : X, x * e = x) (hY2 : ∀ y : Y, 2 • y = 0 → y = 0)
    {f : X → Y} (hf0 : f 0 = 0)
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y) :
    (∀ x : X, f (-x) = f x ∧ f (2 • x) = 0) ∨ ∃ φ : X →ₙ+* Y, ⇑φ = f := by
  by_cases hall : ∀ x : X, f x = 0
  · exact Or.inl fun x ↦ ⟨by rw [hall, hall], hall _⟩
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    by_cases hx₀2 : f (2 • x₀) = 0
    · refine Or.inl fun x ↦ ?_
      obtain ⟨e, hx₀e, hxe⟩ := exists_common_right_id he x₀ x
      obtain ⟨u, heu⟩ := he e
      rcases sq_eq_self_or_neg_of_map_ne_zero hf0 hfeq hx₀e heu hx₀ with hc | hc
      · exfalso
        have hx₀_cc : f x₀ = f x₀ * (f u * f u) := by
          have h1 := map_eq_neg_map_neg_mul hf0 hfeq hx₀e heu
          have h2 := map_neg_eq_neg_map_mul hf0 hfeq hx₀e heu
          rw [h2, neg_mul, neg_neg, mul_assoc] at h1
          exact h1
        rw [hc] at hx₀_cc
        have h2x₀ := map_two_nsmul_eq hfeq hx₀e heu
        rw [← hx₀_cc, ← two_nsmul, hx₀2] at h2x₀
        exact hx₀ (hY2 (f x₀) h2x₀.symm)
      · have hx_cc : f x = -(f x * f u) := by
          have h1 := map_eq_neg_map_neg_mul hf0 hfeq hxe heu
          have h2 := map_neg_eq_neg_map_mul hf0 hfeq hxe heu
          rw [h2, neg_mul, neg_neg, mul_assoc, hc, mul_neg] at h1
          exact h1
        have hxc : f x * f u = -f x := by
          have h := congr_arg Neg.neg hx_cc
          simpa only [neg_neg] using h.symm
        have hneg := map_neg_eq_neg_map_mul hf0 hfeq hxe heu
        rw [hxc, neg_neg] at hneg
        have h2x := map_two_nsmul_eq hfeq hxe heu
        rw [hxc, add_neg_cancel] at h2x
        exact ⟨hneg, h2x⟩
    · refine Or.inr (exists_nonUnitalRingHom_of_map_two_nsmul hY2 hf0 hfeq fun x ↦ ?_)
      obtain ⟨e, hx₀e, hxe⟩ := exists_common_right_id he x₀ x
      obtain ⟨u, heu⟩ := he e
      rcases sq_eq_self_or_neg_of_map_ne_zero hf0 hfeq hx₀e heu hx₀ with hc | hc
      · have hx_cc : f x = f x * f u := by
          have h1 := map_eq_neg_map_neg_mul hf0 hfeq hxe heu
          have h2 := map_neg_eq_neg_map_mul hf0 hfeq hxe heu
          rw [h2, neg_mul, neg_neg, mul_assoc, hc] at h1
          exact h1
        have h2x := map_two_nsmul_eq hfeq hxe heu
        rw [← hx_cc, ← two_nsmul] at h2x
        exact h2x
      · exfalso
        have hx₀_cc : f x₀ = -(f x₀ * f u) := by
          have h1 := map_eq_neg_map_neg_mul hf0 hfeq hx₀e heu
          have h2 := map_neg_eq_neg_map_mul hf0 hfeq hx₀e heu
          rw [h2, neg_mul, neg_neg, mul_assoc, hc, mul_neg] at h1
          exact h1
        have hx₀c : f x₀ * f u = -f x₀ := by
          have h := congr_arg Neg.neg hx₀_cc
          simpa only [neg_neg] using h.symm
        have h2x₀ := map_two_nsmul_eq hfeq hx₀e heu
        rw [hx₀c, add_neg_cancel] at h2x₀
        exact hx₀2 h2x₀

/-- **Ger's Theorem on the Ring Homomorphism Equation.** Let `X` and `Y` be rings such that every
`x : X` admits `e : X` with `x * e = x`, while `Y` has no nonzero `2`-torsion and no zero
divisors. If `f : X → Y` satisfies `f 0 = 0` and
`f (x + y) + f (x * y) = f x + f y + f x * f y` for all `x, y : X`, then either `3 • f` is even
and `3 • f (2 • x) = 0` for all `x : X`, or `f` is a non-unital ring homomorphism `X →ₙ+* Y`. -/
theorem three_nsmul_even_or_exists_nonUnitalRingHom [NoZeroDivisors Y]
    (he : ∀ x : X, ∃ e : X, x * e = x) (hY2 : ∀ y : Y, 2 • y = 0 → y = 0)
    {f : X → Y} (hf0 : f 0 = 0)
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y) :
    (∀ x : X, 3 • f (-x) = 3 • f x ∧ 3 • f (2 • x) = 0) ∨ ∃ φ : X →ₙ+* Y, ⇑φ = f := by
  rcases even_and_two_nsmul_eq_zero_or_exists_nonUnitalRingHom he hY2 hf0 hfeq with heven | hhom
  · exact Or.inl fun x ↦ by
      obtain ⟨h1, h2⟩ := heven x
      exact ⟨congr_arg (3 • ·) h1, by rw [h2, smul_zero]⟩
  · exact Or.inr hhom

/-- Concrete non-homomorphism solution on `X = ZMod 2`, `Y = ℤ`: the map sending `0 ↦ 0` and
`1 ↦ -1` satisfies `f 0 = 0` and `f (x + y) + f (x * y) = f x + f y + f x * f y` on `ZMod 2`
into the `2`-torsion-free domain `ℤ`, realizes the even `2`-torsion branch, and is not a
non-unital ring homomorphism `ZMod 2 →ₙ+* ℤ`. -/
theorem exists_zmod_two_int_not_nonUnitalRingHom :
    ∃ f : ZMod 2 → ℤ,
      f 0 = 0 ∧
      (∀ x y : ZMod 2, f (x + y) + f (x * y) = f x + f y + f x * f y) ∧
      (∀ x : ZMod 2, f (-x) = f x ∧ f (2 • x) = 0) ∧
      ¬ ∃ φ : ZMod 2 →ₙ+* ℤ, ⇑φ = f := by
  let f : ZMod 2 → ℤ := fun x ↦ if x = 0 then 0 else -1
  refine ⟨f, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · rintro ⟨φ, hφ⟩
    have h1 : φ 1 = -1 := by
      rw [hφ]
      decide
    have hmul : φ (1 * 1) = φ 1 * φ 1 := φ.map_mul 1 1
    rw [one_mul, h1] at hmul
    lia

end Ger

end NonUnitalRingHom

namespace RingHom

section Ger

variable {X Y : Type*} [Ring X] [Ring Y] [NoZeroDivisors Y]

/-- **Ger's Theorem for Unital Rings (strong form).** For unital rings `X` and `Y` where `Y` has
no nonzero `2`-torsion and no zero divisors, every map `f : X → Y` with `f 0 = 0` and
`f (x + y) + f (x * y) = f x + f y + f x * f y` is either even with `f (2 • x) = 0` for all
`x : X`, or a unital ring homomorphism `X →+* Y`. -/
theorem even_and_two_nsmul_eq_zero_or_exists_ringHom
    (hY2 : ∀ y : Y, 2 • y = 0 → y = 0) {f : X → Y} (hf0 : f 0 = 0)
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y) :
    (∀ x : X, f (-x) = f x ∧ f (2 • x) = 0) ∨ ∃ φ : X →+* Y, ⇑φ = f := by
  have he : ∀ x : X, ∃ e : X, x * e = x := fun x ↦ ⟨1, mul_one x⟩
  rcases NonUnitalRingHom.even_and_two_nsmul_eq_zero_or_exists_nonUnitalRingHom
      he hY2 hf0 hfeq with heven | ⟨ψ, rfl⟩
  · exact Or.inl heven
  · have hidem : ψ 1 * (ψ 1 - 1) = 0 := by
      rw [mul_sub, mul_one, ← map_mul ψ, one_mul, sub_self]
    rcases mul_eq_zero.mp hidem with hψ0 | hψ1
    · refine Or.inl fun x ↦ ?_
      have hx0 : ∀ z : X, ψ z = 0 := fun z ↦ by
        rw [← mul_one z, map_mul ψ, hψ0, mul_zero]
      exact ⟨by rw [hx0, hx0], hx0 _⟩
    · exact Or.inr ⟨{ ψ with map_one' := sub_eq_zero.mp hψ1 }, rfl⟩

/-- **Ger's Theorem for Unital Rings.** For unital rings `X` and `Y` where `Y` has no nonzero
`2`-torsion and no zero divisors, every map `f : X → Y` with `f 0 = 0` and
`f (x + y) + f (x * y) = f x + f y + f x * f y` either satisfies `3 • f (-x) = 3 • f x` and
`3 • f (2 • x) = 0` for all `x : X`, or yields a unital ring homomorphism `X →+* Y`. -/
theorem three_nsmul_even_or_exists_ringHom
    (hY2 : ∀ y : Y, 2 • y = 0 → y = 0) {f : X → Y} (hf0 : f 0 = 0)
    (hfeq : ∀ x y : X, f (x + y) + f (x * y) = f x + f y + f x * f y) :
    (∀ x : X, 3 • f (-x) = 3 • f x ∧ 3 • f (2 • x) = 0) ∨ ∃ φ : X →+* Y, ⇑φ = f := by
  rcases even_and_two_nsmul_eq_zero_or_exists_ringHom hY2 hf0 hfeq with heven | hhom
  · exact Or.inl fun x ↦ by
      obtain ⟨h1, h2⟩ := heven x
      exact ⟨congr_arg (3 • ·) h1, by rw [h2, smul_zero]⟩
  · exact Or.inr hhom

end Ger

end RingHom

end Papers.arxiv_1307_0633
