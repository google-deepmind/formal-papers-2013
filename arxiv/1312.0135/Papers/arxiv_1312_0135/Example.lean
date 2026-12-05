module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather, Suhail Gulzar, "On annulus
   containing all the zeros of a polynomial", arXiv:1312.0135v1, https://arxiv.org/abs/1312.0135.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1312_0135.AnnulusBounds

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Polynomial Annulus Example

This module formalizes Example 1.3 (`arXiv:1312.0135v1`), comparing the classical Fibonacci annulus
bound of Díaz-Barrero with improved outer and inner bounds obtained from the generalized
bi-periodic Fibonacci annulus theorem (Theorem 1.1). All results are proved under standard Lean
axioms.

## Main declarations

* `examplePoly`, `examplePoly_def`, `examplePoly_natDegree`: the cubic polynomial
  `z ^ 3 + (1 / 10) * z ^ 2 + (3 / 10) * z + 7 / 10` and its degree `3`.
* `example_1_3_diazBarreroLower`, `example_1_3_lower_gt`: exact evaluation of the Díaz-Barrero
  inner radius (`7 / 12 > 58 / 100`).
* `example_1_3_upper_improved`: improved generalized bi-periodic Fibonacci outer radius bound
  (`< 1185 / 1000`) at parameters `(1 / 2, 1, 3 / 8)`.
* `example_1_3_lower_improved`: improved generalized bi-periodic Fibonacci inner radius bound
  (`> 6 / 10 > 7 / 12`) at parameters `(1, 2, 3)`.
* `example_1_3_annulus`: combined root-modulus bounds `58 / 100 < ‖z‖ < 1185 / 1000 < 123 / 100`
  for every complex root `z` of `examplePoly`.

## Source correspondence

`main.tex` (`arXiv:1312.0135v1`):
* Example 1.3 (`main.tex:86-89`): `examplePoly`, `example_1_3_diazBarreroLower`,
  `example_1_3_lower_gt`, `example_1_3_upper_improved`, `example_1_3_lower_improved`,
  `example_1_3_annulus`.
-/

public section

namespace Papers.arxiv_1312_0135

open scoped Polynomial
open LinearRecurrence

/-- The cubic test polynomial `z ^ 3 + (1 / 10) * z ^ 2 + (3 / 10) * z + 7 / 10`. -/
noncomputable def examplePoly : ℂ[X] :=
  Polynomial.X ^ 3 + Polynomial.C (1 / 10 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (3 / 10 : ℂ) * Polynomial.X + Polynomial.C (7 / 10 : ℂ)

/-- Definitional formula for `examplePoly`. -/
theorem examplePoly_def :
    examplePoly =
      Polynomial.X ^ 3 + Polynomial.C (1 / 10 : ℂ) * Polynomial.X ^ 2 +
        Polynomial.C (3 / 10 : ℂ) * Polynomial.X + Polynomial.C (7 / 10 : ℂ) := by
  rfl

/-- The degree of `examplePoly` is `3`. -/
theorem examplePoly_natDegree : examplePoly.natDegree = 3 := by
  rw [examplePoly_def]
  compute_degree!

private lemma examplePoly_leadingCoeff : examplePoly.leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, examplePoly_natDegree, examplePoly_def]
  simp

private lemma examplePoly_coeff_zero : examplePoly.coeff 0 = (7 / 10 : ℂ) := by
  rw [examplePoly_def]
  simp

private lemma examplePoly_coeff_one : examplePoly.coeff 1 = (3 / 10 : ℂ) := by
  rw [examplePoly_def]
  simp

private lemma examplePoly_coeff_two : examplePoly.coeff 2 = (1 / 10 : ℂ) := by
  rw [examplePoly_def]
  simp

private lemma examplePoly_coeff_three : examplePoly.coeff 3 = 1 := by
  rw [examplePoly_def]
  simp

private lemma examplePoly_nonzeroCoeffIndices :
    nonzeroCoeffIndices examplePoly = Finset.Icc 1 3 := by
  rw [← examplePoly_natDegree]
  refine nonzeroCoeffIndices_eq_Icc fun k hk ↦ ?_
  rw [examplePoly_natDegree, Finset.mem_Icc] at hk
  have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk123 with rfl | rfl | rfl
  · rw [examplePoly_coeff_one]; norm_num
  · rw [examplePoly_coeff_two]; norm_num
  · rw [examplePoly_coeff_three]; exact one_ne_zero

private lemma examplePoly_diazBarreroLowerTerm_one :
    diazBarreroLowerTerm examplePoly 1 = 7 / 18 := by
  rw [diazBarreroLowerTerm_def, examplePoly_natDegree, examplePoly_coeff_zero,
    examplePoly_coeff_one]
  have hfib12 : (Nat.fib (4 * 3) : ℝ) = 144 := by norm_num [Nat.fib_add_two]
  have hfib1 : (Nat.fib 1 : ℝ) = 1 := by norm_num
  have hch : ((3 : ℕ).choose 1 : ℝ) = 3 := by norm_num
  have hc0 : ‖(7 / 10 : ℂ)‖ = 7 / 10 := by norm_num
  have hc1 : ‖(3 / 10 : ℂ)‖ = 3 / 10 := by norm_num
  rw [hfib12, hfib1, hch, hc0, hc1]
  norm_num

private lemma examplePoly_diazBarreroLowerTerm_two_gt :
    (7 / 18 : ℝ) < diazBarreroLowerTerm examplePoly 2 := by
  rw [diazBarreroLowerTerm_def, examplePoly_natDegree, examplePoly_coeff_zero,
    examplePoly_coeff_two]
  have hfib12 : (Nat.fib (4 * 3) : ℝ) = 144 := by norm_num [Nat.fib_add_two]
  have hfib2 : (Nat.fib 2 : ℝ) = 1 := by norm_num
  have hch : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
  have hc0 : ‖(7 / 10 : ℂ)‖ = 7 / 10 := by norm_num
  have hc2 : ‖(1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
  rw [hfib12, hfib2, hch, hc0, hc2]
  have hval : (2 ^ 3 * (1 : ℝ) * 3 / 144) * ((7 / 10) / (1 / 10)) = 7 / 6 := by norm_num
  rw [hval]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma examplePoly_diazBarreroLowerTerm_three_gt :
    (7 / 18 : ℝ) < diazBarreroLowerTerm examplePoly 3 := by
  rw [diazBarreroLowerTerm_def, examplePoly_natDegree, examplePoly_coeff_zero,
    examplePoly_coeff_three]
  have hfib12 : (Nat.fib (4 * 3) : ℝ) = 144 := by norm_num [Nat.fib_add_two]
  have hfib3 : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib_add_two]
  have hch : ((3 : ℕ).choose 3 : ℝ) = 1 := by norm_num
  have hc0 : ‖(7 / 10 : ℂ)‖ = 7 / 10 := by norm_num
  rw [hfib12, hfib3, hch, hc0, norm_one]
  have hval : (2 ^ 3 * (2 : ℝ) * 1 / 144) * ((7 / 10) / 1) = 7 / 90 := by norm_num
  rw [hval]
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Exact value `7 / 12` of the classical Fibonacci inner radius `diazBarreroLower` on
`examplePoly`. -/
theorem example_1_3_diazBarreroLower : diazBarreroLower examplePoly = 7 / 12 := by
  have hdeg1 : 1 ≤ examplePoly.natDegree := by rw [examplePoly_natDegree]; omega
  rw [diazBarreroLower_eq_of_one_le hdeg1]
  have h1mem : 1 ∈ nonzeroCoeffIndices examplePoly := by
    rw [examplePoly_nonzeroCoeffIndices]
    exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hinf : (nonzeroCoeffIndices examplePoly).inf' (nonzeroCoeffIndices_nonempty hdeg1)
      (diazBarreroLowerTerm examplePoly) = 7 / 18 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun k hk ↦ ?_)
    · exact (Finset.inf'_le (diazBarreroLowerTerm examplePoly) h1mem).trans
        examplePoly_diazBarreroLowerTerm_one.le
    · rw [examplePoly_nonzeroCoeffIndices, Finset.mem_Icc] at hk
      have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk123 with rfl | rfl | rfl
      · exact examplePoly_diazBarreroLowerTerm_one.ge
      · exact examplePoly_diazBarreroLowerTerm_two_gt.le
      · exact examplePoly_diazBarreroLowerTerm_three_gt.le
  rw [hinf]
  norm_num

/-- Strict lower bound `58 / 100 < diazBarreroLower examplePoly`. -/
theorem example_1_3_lower_gt : (58 / 100 : ℝ) < diazBarreroLower examplePoly := by
  rw [example_1_3_diazBarreroLower]
  norm_num

private lemma biPeriodicFib_upper_vals :
    biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 1 = 1 ∧
    biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 2 = 1 / 2 ∧
    biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 3 = 7 / 8 ∧
    biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 12 = 33215 / 32768 := by
  have h1 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 1 = 1 :=
    biPeriodicFib_one _ _ _
  have h2 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 2 = 1 / 2 :=
    biPeriodicFib_two _ _ _
  have h3 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 3 = 7 / 8 := by
    rw [biPeriodicFib_three]; norm_num
  have h4 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 4 = 5 / 8 := by
    rw [biPeriodicFib_four]; norm_num
  have h5 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 5 = 61 / 64 := by
    rw [biPeriodicFib_add_two_of_odd _ _ _ (by decide), h4, h3]; norm_num
  have h6 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 6 = 91 / 128 := by
    rw [biPeriodicFib_add_two_of_even _ _ _ (by decide), h5, h4]; norm_num
  have h7 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 7 = 547 / 512 := by
    rw [biPeriodicFib_add_two_of_odd _ _ _ (by decide), h6, h5]; norm_num
  have h8 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 8 = 205 / 256 := by
    rw [biPeriodicFib_add_two_of_even _ _ _ (by decide), h7, h6]; norm_num
  have h9 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 9 = 4921 / 4096 := by
    rw [biPeriodicFib_add_two_of_odd _ _ _ (by decide), h8, h7]; norm_num
  have h10 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 10 = 7381 / 8192 := by
    rw [biPeriodicFib_add_two_of_even _ _ _ (by decide), h9, h8]; norm_num
  have h11 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 11 = 44287 / 32768 := by
    rw [biPeriodicFib_add_two_of_odd _ _ _ (by decide), h10, h9]; norm_num
  have h12 : biPeriodicFib (1 / 2 : ℝ) 1 (3 / 8) 12 = 33215 / 32768 := by
    rw [biPeriodicFib_add_two_of_even _ _ _ (by decide), h11, h10]; norm_num
  exact ⟨h1, h2, h3, h12⟩

/-- Improved generalized bi-periodic Fibonacci outer radius bound `annulusUpper (1 / 2) 1 (3 / 8)
examplePoly < 1185 / 1000`. -/
theorem example_1_3_upper_improved :
    annulusUpper (1 / 2) 1 (3 / 8) examplePoly < 1185 / 1000 := by
  have hdeg : examplePoly.natDegree = 3 := examplePoly_natDegree
  have hdeg1 : 1 ≤ examplePoly.natDegree := by omega
  rw [annulusUpper_eq_of_one_le (1 / 2) 1 (3 / 8) hdeg1]
  have hpre : ((1 / 2 : ℝ) * 1 * (3 / 8) + (3 / 8) ^ 2) / ((1 / 2 : ℝ) * 1 + 2 * (3 / 8)) =
      21 / 80 := by norm_num
  rw [hpre]
  have hterm : ∀ k ∈ Finset.Icc 1 examplePoly.natDegree,
      (21 / 80 : ℝ) * annulusUpperTerm (1 / 2) 1 (3 / 8) examplePoly k < 1185 / 1000 := by
    intro k hk
    rw [hdeg, Finset.mem_Icc] at hk
    have hk1 : 1 ≤ k := hk.1
    have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    refine lt_of_pow_lt_pow_left₀ k (by norm_num) ?_
    rw [mul_pow, annulusUpperTerm_pow (by norm_num) (by norm_num) (by norm_num) examplePoly hk1,
      hdeg, examplePoly_leadingCoeff, norm_one]
    obtain ⟨hf1, hf2, hf3, hf12⟩ := biPeriodicFib_upper_vals
    rcases hk123 with rfl | rfl | rfl
    · have hch : ((3 : ℕ).choose 1 : ℝ) = 3 := by norm_num
      have hc2 : ‖examplePoly.coeff (3 - 1)‖ = 1 / 10 := by
        rw [show 3 - 1 = 2 by rfl, examplePoly_coeff_two]; norm_num
      rw [hf12, hf1, xi_one, hch, hc2]
      norm_num
    · have hch : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
      have hxi2 : xi 2 = 0 := by rw [xi_eq_mod]
      have hc1 : ‖examplePoly.coeff (3 - 2)‖ = 3 / 10 := by
        rw [show 3 - 2 = 1 by rfl, examplePoly_coeff_one]; norm_num
      rw [hf12, hf2, hxi2, hch, hc1]
      norm_num
    · have hch : ((3 : ℕ).choose 3 : ℝ) = 1 := by norm_num
      have hxi3 : xi 3 = 1 := by rw [xi_eq_mod]
      have hc0 : ‖examplePoly.coeff (3 - 3)‖ = 7 / 10 := by
        rw [Nat.sub_self, examplePoly_coeff_zero]; norm_num
      rw [hf12, hf3, hxi3, hch, hc0]
      norm_num
  calc
    (21 / 80 : ℝ) * (Finset.Icc 1 examplePoly.natDegree).sup'
        ⟨examplePoly.natDegree, Finset.mem_Icc.mpr ⟨hdeg1, le_rfl⟩⟩
        (annulusUpperTerm (1 / 2) 1 (3 / 8) examplePoly)
      < (21 / 80 : ℝ) * ((1185 / 1000) / (21 / 80)) := by
        refine mul_lt_mul_of_pos_left ((Finset.sup'_lt_iff _).mpr fun k hk ↦ ?_) (by norm_num)
        linarith [hterm k hk]
    _ = 1185 / 1000 := by norm_num

private lemma biPeriodicFib_lower_vals :
    biPeriodicFib (1 : ℝ) 2 3 1 = 1 ∧
    biPeriodicFib (1 : ℝ) 2 3 2 = 1 ∧
    biPeriodicFib (1 : ℝ) 2 3 3 = 5 ∧
    biPeriodicFib (1 : ℝ) 2 3 12 = 16280 := by
  have h1 : biPeriodicFib (1 : ℝ) 2 3 1 = 1 :=
    biPeriodicFib_one _ _ _
  have h2 : biPeriodicFib (1 : ℝ) 2 3 2 = 1 :=
    biPeriodicFib_two _ _ _
  have h3 : biPeriodicFib (1 : ℝ) 2 3 3 = 5 := by
    rw [biPeriodicFib_three]; norm_num
  have h4 : biPeriodicFib (1 : ℝ) 2 3 4 = 8 := by
    rw [biPeriodicFib_four]; norm_num
  have h5 : biPeriodicFib (1 : ℝ) 2 3 5 = 31 := by
    rw [biPeriodicFib_add_two_of_odd _ _ _ (by decide), h4, h3]; norm_num
  have h6 : biPeriodicFib (1 : ℝ) 2 3 6 = 55 := by
    rw [biPeriodicFib_add_two_of_even _ _ _ (by decide), h5, h4]; norm_num
  have h7 : biPeriodicFib (1 : ℝ) 2 3 7 = 203 := by
    rw [biPeriodicFib_add_two_of_odd _ _ _ (by decide), h6, h5]; norm_num
  have h8 : biPeriodicFib (1 : ℝ) 2 3 8 = 368 := by
    rw [biPeriodicFib_add_two_of_even _ _ _ (by decide), h7, h6]; norm_num
  have h9 : biPeriodicFib (1 : ℝ) 2 3 9 = 1345 := by
    rw [biPeriodicFib_add_two_of_odd _ _ _ (by decide), h8, h7]; norm_num
  have h10 : biPeriodicFib (1 : ℝ) 2 3 10 = 2449 := by
    rw [biPeriodicFib_add_two_of_even _ _ _ (by decide), h9, h8]; norm_num
  have h11 : biPeriodicFib (1 : ℝ) 2 3 11 = 8933 := by
    rw [biPeriodicFib_add_two_of_odd _ _ _ (by decide), h10, h9]; norm_num
  have h12 : biPeriodicFib (1 : ℝ) 2 3 12 = 16280 := by
    rw [biPeriodicFib_add_two_of_even _ _ _ (by decide), h11, h10]; norm_num
  exact ⟨h1, h2, h3, h12⟩

/-- Improved generalized bi-periodic Fibonacci inner radius bound at `(1, 2, 3)` strictly
exceeding both `diazBarreroLower examplePoly` and `6 / 10`. -/
theorem example_1_3_lower_improved :
    diazBarreroLower examplePoly < annulusLower 1 2 3 examplePoly ∧
      (6 / 10 : ℝ) < annulusLower 1 2 3 examplePoly := by
  have hdeg : examplePoly.natDegree = 3 := examplePoly_natDegree
  have hdeg1 : 1 ≤ examplePoly.natDegree := by omega
  have hlow60 : (6 / 10 : ℝ) < annulusLower 1 2 3 examplePoly := by
    rw [annulusLower_eq_of_one_le 1 2 3 hdeg1]
    have hpre : ((1 : ℝ) * 2 + 2 * 3) / ((1 : ℝ) * 2 * 3 + 3 ^ 2) = 8 / 15 := by norm_num
    rw [hpre]
    have hinf : (9 / 8 : ℝ) < (nonzeroCoeffIndices examplePoly).inf'
        (nonzeroCoeffIndices_nonempty hdeg1) (annulusLowerTerm 1 2 3 examplePoly) := by
      rw [Finset.lt_inf'_iff]
      intro k hk
      rw [examplePoly_nonzeroCoeffIndices, Finset.mem_Icc] at hk
      have hk1 : 1 ≤ k := hk.1
      have hk123 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      refine lt_of_pow_lt_pow_left₀ k
        (annulusLowerTerm_nonneg zero_le_one (by norm_num) (by norm_num) examplePoly k) ?_
      rw [annulusLowerTerm_pow zero_le_one (by norm_num) (by norm_num) examplePoly hk1,
        hdeg, examplePoly_coeff_zero]
      obtain ⟨hf1, hf2, hf3, hf12⟩ := biPeriodicFib_lower_vals
      have hc0 : ‖(7 / 10 : ℂ)‖ = 7 / 10 := by norm_num
      rcases hk123 with rfl | rfl | rfl
      · have hch : ((3 : ℕ).choose 1 : ℝ) = 3 := by norm_num
        have hc1 : ‖examplePoly.coeff 1‖ = 3 / 10 := by rw [examplePoly_coeff_one]; norm_num
        rw [hf12, hf1, xi_one, hch, hc0, hc1]
        norm_num
      · have hch : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
        have hxi2 : xi 2 = 0 := by rw [xi_eq_mod]
        have hc2 : ‖examplePoly.coeff 2‖ = 1 / 10 := by rw [examplePoly_coeff_two]; norm_num
        rw [hf12, hf2, hxi2, hch, hc0, hc2]
        norm_num
      · have hch : ((3 : ℕ).choose 3 : ℝ) = 1 := by norm_num
        have hxi3 : xi 3 = 1 := by rw [xi_eq_mod]
        have hc3 : ‖examplePoly.coeff 3‖ = 1 := by rw [examplePoly_coeff_three, norm_one]
        rw [hf12, hf3, hxi3, hch, hc0, hc3]
        norm_num
    linarith
  refine ⟨?_, hlow60⟩
  rw [example_1_3_diazBarreroLower]
  linarith

/-- Combined root-modulus bounds `58 / 100 < ‖z‖ < 1185 / 1000 < 123 / 100` for every complex zero
`z` of `examplePoly`. -/
theorem example_1_3_annulus {z : ℂ} (hz : examplePoly.IsRoot z) :
    (58 / 100 : ℝ) < ‖z‖ ∧ ‖z‖ < 1185 / 1000 ∧ ‖z‖ < 123 / 100 := by
  have hdeg1 : 1 ≤ examplePoly.natDegree := by rw [examplePoly_natDegree]; omega
  have hdb := diazBarrero_annulus hdeg1 hz
  have hup := theorem_1_1_upper (a := 1 / 2) (b := 1) (c := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num) hdeg1 hz
  have hlow_gt := example_1_3_lower_gt
  have hup_lt := example_1_3_upper_improved
  exact ⟨by linarith, by linarith, by linarith⟩

end Papers.arxiv_1312_0135
