module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather, Suhail Gulzar, "On annulus
   containing all the zeros of a polynomial", arXiv:1312.0135v1, https://arxiv.org/abs/1312.0135.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Polynomial.CauchyRootRadius
public import Papers.arxiv_1312_0135.Defs

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Counterexamples and Clarified Bounds

This module provides compiling Lean 4 counterexamples and clarified bounds for the formalization
notes documented in `Papers/arxiv-1312.0135/README.md` (`arXiv:1312.0135v1`), proved under standard
Lean axioms.

## Main declarations

* `erratum_cauchy_monomial_no_pos_root`, `cauchy_root_disk_sharp_pos`,
  `cauchy_root_disk_sharp_nonneg`: monomial counterexample and clarified positive/nonnegative
  root-radius formulations for Cauchy's comparison polynomial (Theorem A).
* `erratum_proof_lower_missing_inversion`, `erratum_proof_lower_repaired_witness`: explicit
  quadratic witness illustrating the uninverted proof-step expression in Section 3 alongside the
  verified inner-radius bound of Theorem 1.1.
* `erratum_example_t2_upper_gt`: explicit lower bound proving the Theorem B Fibonacci outer radius
  of the cubic polynomial in Example 1.3 strictly exceeds `1.23`.
-/

public section

namespace Papers.arxiv_1312_0135

open scoped Polynomial
open LinearRecurrence
open Polynomial (cauchyComparisonPoly cauchyRootRadius
  cauchyComparisonPoly_eq_C_mul_X_pow_of_coeff_zero cauchyComparisonPoly_eval_monic
  existsUnique_pos_isRoot_cauchyComparisonPoly cauchyComparisonPoly_eval_pos_of_lt
  existsUnique_isGreatest_nonneg_isRoot_cauchyComparisonPoly)

/-! ### Note 1: Monomial Counterexample and Clarified Root-Disk Formulations -/

/-- Counterexample showing that a monic nonconstant polynomial `P(z) = z` can fail to have a
strictly positive root for Cauchy's comparison polynomial `Q(x) = x`. -/
theorem erratum_cauchy_monomial_no_pos_root :
    let P : ℂ[X] := Polynomial.X
    P.Monic ∧ 1 ≤ P.natDegree ∧
      ¬ ∃ r : ℝ, 0 < r ∧ (cauchyComparisonPoly P).IsRoot r := by
  intro P
  have hzero : ∀ j < P.natDegree, P.coeff j = 0 := fun j hj ↦ by
    have hdeg : P.natDegree = 1 := Polynomial.natDegree_X
    have hj0 : j = 0 := by omega
    rw [hj0]
    simp [P]
  have hcomp : cauchyComparisonPoly P = Polynomial.X := by
    rw [cauchyComparisonPoly_eq_C_mul_X_pow_of_coeff_zero hzero]
    simp [P]
  refine ⟨Polynomial.monic_X, by simp [P], ?_⟩
  rintro ⟨r, hr0, hr⟩
  rw [Polynomial.IsRoot, hcomp, Polynomial.eval_X] at hr
  linarith

private lemma cauchyComparisonPoly_eval_norm_nonpos_of_monic {P : ℂ[X]} (hM : P.Monic)
    {z : ℂ} (hz : P.IsRoot z) :
    (cauchyComparisonPoly P).eval ‖z‖ ≤ 0 := by
  have heval : P.eval z = 0 := hz.eq_zero
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
    hM.leadingCoeff, one_mul] at heval
  have hlead : z ^ P.natDegree = -∑ j ∈ Finset.range P.natDegree, P.coeff j * z ^ j :=
    eq_neg_of_add_eq_zero_right heval
  have hnorm :
      ‖z‖ ^ P.natDegree ≤ ∑ j ∈ Finset.range P.natDegree, ‖P.coeff j‖ * ‖z‖ ^ j := by
    calc
      ‖z‖ ^ P.natDegree = ‖z ^ P.natDegree‖ := (norm_pow z P.natDegree).symm
      _ = ‖∑ j ∈ Finset.range P.natDegree, P.coeff j * z ^ j‖ := by rw [hlead, norm_neg]
      _ ≤ ∑ j ∈ Finset.range P.natDegree, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range P.natDegree, ‖P.coeff j‖ * ‖z‖ ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_pow]
  rw [cauchyComparisonPoly_eval_monic hM]
  linarith

/-- Sharp positive-root formulation of Cauchy's comparison root bound: adding the hypothesis that
some lower-degree coefficient of `P` is nonzero guarantees a unique strictly positive root of
`PaperLib.Polynomial.cauchyComparisonPoly P` and the bound
`‖z‖ ≤ PaperLib.Polynomial.cauchyRootRadius P`. -/
theorem cauchy_root_disk_sharp_pos {P : ℂ[X]} (hM : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hj : ∃ j < P.natDegree, P.coeff j ≠ 0) :
    (∃! r : ℝ, 0 < r ∧ (cauchyComparisonPoly P).IsRoot r) ∧
      ∀ z : ℂ, P.IsRoot z → ‖z‖ ≤ cauchyRootRadius P := by
  refine ⟨existsUnique_pos_isRoot_cauchyComparisonPoly hdeg hj, fun z hz ↦ ?_⟩
  by_contra! hlt
  linarith [cauchyComparisonPoly_eval_pos_of_lt hdeg hlt,
    cauchyComparisonPoly_eval_norm_nonpos_of_monic hM hz]

/-- Sharp greatest-nonnegative-root formulation of Cauchy's comparison root bound, valid for every
monic polynomial with `1 ≤ P.natDegree` without an extra nonzero lower-coefficient assumption. -/
theorem cauchy_root_disk_sharp_nonneg {P : ℂ[X]} (hM : P.Monic) (hdeg : 1 ≤ P.natDegree) :
    (∃! r : ℝ, 0 ≤ r ∧ (cauchyComparisonPoly P).IsRoot r ∧
        ∀ s : ℝ, 0 ≤ s → (cauchyComparisonPoly P).IsRoot s → s ≤ r) ∧
      ∀ z : ℂ, P.IsRoot z → ‖z‖ ≤ cauchyRootRadius P := by
  obtain ⟨r, ⟨⟨hr0, hr⟩, hmax⟩, huniq⟩ :=
    existsUnique_isGreatest_nonneg_isRoot_cauchyComparisonPoly hdeg
  refine ⟨⟨r, ⟨hr0, hr, fun s hs0 hs ↦ hmax ⟨hs0, hs⟩⟩, ?_⟩, fun z hz ↦ ?_⟩
  · intro r' ⟨hr'0, hr', hmax'⟩
    exact huniq r' ⟨⟨hr'0, hr'⟩, fun s ⟨hs0, hs⟩ ↦ hmax' s hs0 hs⟩
  · by_contra! hlt
    linarith [cauchyComparisonPoly_eval_pos_of_lt hdeg hlt,
      cauchyComparisonPoly_eval_norm_nonpos_of_monic hM hz]

/-! ### Note 2: Uninverted Proof-Step Expression vs. Verified Inner Radius -/

private noncomputable def erratumQuadPoly : ℂ[X] :=
  Polynomial.X ^ 2 + Polynomial.C (1 / 100 : ℂ) * Polynomial.X + 1

private noncomputable def erratumQuadRoot : ℂ :=
  ⟨-1 / 200, Real.sqrt (1 - 1 / 40000)⟩

private lemma erratumQuadPoly_natDegree : erratumQuadPoly.natDegree = 2 := by
  simp only [erratumQuadPoly]
  compute_degree!

private lemma erratumQuadPoly_coeff_zero : erratumQuadPoly.coeff 0 = 1 := by
  simp [erratumQuadPoly]

private lemma erratumQuadPoly_coeff_one : erratumQuadPoly.coeff 1 = (1 / 100 : ℂ) := by
  simp [erratumQuadPoly, Polynomial.coeff_one]

private lemma erratumQuadPoly_coeff_two : erratumQuadPoly.coeff 2 = 1 := by
  simp [erratumQuadPoly, Polynomial.coeff_one]

private lemma erratumQuadRoot_norm : ‖erratumQuadRoot‖ = 1 := by
  have hsq : Real.sqrt (1 - 1 / 40000) ^ 2 = 1 - 1 / 40000 :=
    Real.sq_sqrt (by norm_num)
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  change Real.sqrt ((-1 / 200 : ℝ) ^ 2 + Real.sqrt (1 - 1 / 40000) ^ 2) = 1
  rw [hsq]
  norm_num

private lemma erratumQuadPoly_isRoot : erratumQuadPoly.IsRoot erratumQuadRoot := by
  rw [Polynomial.IsRoot, erratumQuadPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one]
  have hsq : Real.sqrt (1 - 1 / 40000) ^ 2 = 1 - 1 / 40000 :=
    Real.sq_sqrt (by norm_num)
  rw [Complex.ext_iff]
  simp [erratumQuadRoot, sq]
  constructor
  · nlinarith [hsq]
  · ring

private lemma erratumQuadPoly_erratumProofLowerTerm_one :
    erratumProofLowerTerm 1 1 1 erratumQuadPoly 1 = 175 := by
  rw [erratumProofLowerTerm_def, erratumQuadPoly_natDegree, erratumQuadPoly_coeff_zero,
    erratumQuadPoly_coeff_one]
  simp only [biPeriodicFib_one_one_one_eq_fib, xi_one]
  have hfib8 : (Nat.fib (4 * 2) : ℝ) = 21 := by norm_num [Nat.fib_add_two]
  have hfib1 : (Nat.fib 1 : ℝ) = 1 := by norm_num
  have hch : ((2 : ℕ).choose 1 : ℝ) = 2 := by norm_num
  have hc1 : ‖(1 / 100 : ℂ)‖ = 1 / 100 := by norm_num
  rw [hfib8, hfib1, hch, hc1, norm_one]
  norm_num

private lemma erratumQuadPoly_erratumProofLowerTerm_two :
    erratumProofLowerTerm 1 1 1 erratumQuadPoly 2 = (7 / 3 : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [erratumProofLowerTerm_def, erratumQuadPoly_natDegree, erratumQuadPoly_coeff_zero,
    erratumQuadPoly_coeff_two]
  simp only [biPeriodicFib_one_one_one_eq_fib, xi_eq_mod]
  have hfib8 : (Nat.fib (4 * 2) : ℝ) = 21 := by norm_num [Nat.fib_add_two]
  have hfib2 : (Nat.fib 2 : ℝ) = 1 := by norm_num
  have hch : ((2 : ℕ).choose 2 : ℝ) = 1 := by norm_num
  rw [hfib8, hfib2, hch, norm_one]
  norm_num

/-- Counterexample showing that the uninverted proof-step expression `erratumProofLower 1 1 1 P`
can strictly exceed the modulus `‖z‖ = 1` of a root `z` of `P(z) = z^2 + (1 / 100) z + 1`. -/
theorem erratum_proof_lower_missing_inversion :
    let P : ℂ[X] := Polynomial.X ^ 2 + Polynomial.C (1 / 100 : ℂ) * Polynomial.X + 1
    let z : ℂ := ⟨-1 / 200, Real.sqrt (1 - 1 / 40000)⟩
    1 ≤ P.natDegree ∧ P.coeff 0 ≠ 0 ∧ P.IsRoot z ∧
      ‖z‖ = 1 ∧ 1 < erratumProofLower 1 1 1 P ∧ ¬ erratumProofLower 1 1 1 P ≤ ‖z‖ := by
  intro P z
  change 1 ≤ erratumQuadPoly.natDegree ∧ erratumQuadPoly.coeff 0 ≠ 0 ∧
    erratumQuadPoly.IsRoot erratumQuadRoot ∧ ‖erratumQuadRoot‖ = 1 ∧
    1 < erratumProofLower 1 1 1 erratumQuadPoly ∧
    ¬ erratumProofLower 1 1 1 erratumQuadPoly ≤ ‖erratumQuadRoot‖
  have hdeg : 1 ≤ erratumQuadPoly.natDegree := by
    rw [erratumQuadPoly_natDegree]; omega
  have h0 : erratumQuadPoly.coeff 0 ≠ 0 := by
    rw [erratumQuadPoly_coeff_zero]; exact one_ne_zero
  have hlow : 1 < erratumProofLower 1 1 1 erratumQuadPoly := by
    rw [erratumProofLower_eq_of_one_le 1 1 1 hdeg,
      Finset.lt_inf'_iff (nonzeroCoeffIndices_nonempty hdeg)]
    intro k hk
    have hk' := (mem_nonzeroCoeffIndices erratumQuadPoly k).mp hk
    rw [erratumQuadPoly_natDegree] at hk'
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · rw [erratumQuadPoly_erratumProofLowerTerm_one]; norm_num
    · rw [erratumQuadPoly_erratumProofLowerTerm_two]
      exact Real.one_lt_rpow (by norm_num) (by norm_num)
  refine ⟨hdeg, h0, erratumQuadPoly_isRoot, erratumQuadRoot_norm, hlow, ?_⟩
  linarith [erratumQuadRoot_norm]

/-- Witness showing that the repaired theorem-statement inner radius `annulusLower 1 1 1 P` on
`P(z) = z^2 + (1 / 100) z + 1` satisfies `annulusLower 1 1 1 P ≤ Real.sqrt (3 / 7) < 1 = ‖z‖`. -/
theorem erratum_proof_lower_repaired_witness :
    let P : ℂ[X] := Polynomial.X ^ 2 + Polynomial.C (1 / 100 : ℂ) * Polynomial.X + 1
    let z : ℂ := ⟨-1 / 200, Real.sqrt (1 - 1 / 40000)⟩
    P.IsRoot z ∧ annulusLower 1 1 1 P ≤ Real.sqrt (3 / 7) ∧ Real.sqrt (3 / 7) < 1 ∧
      annulusLower 1 1 1 P ≤ ‖z‖ := by
  intro P z
  change erratumQuadPoly.IsRoot erratumQuadRoot ∧
    annulusLower 1 1 1 erratumQuadPoly ≤ Real.sqrt (3 / 7) ∧ Real.sqrt (3 / 7) < 1 ∧
    annulusLower 1 1 1 erratumQuadPoly ≤ ‖erratumQuadRoot‖
  have h2mem : 2 ∈ nonzeroCoeffIndices erratumQuadPoly := by
    rw [mem_nonzeroCoeffIndices, erratumQuadPoly_natDegree, erratumQuadPoly_coeff_two]
    exact ⟨by omega, le_rfl, one_ne_zero⟩
  have hterm2 : annulusLowerTerm 1 1 1 erratumQuadPoly 2 = Real.sqrt (4 / 21) := by
    rw [annulusLowerTerm_def, erratumQuadPoly_natDegree, erratumQuadPoly_coeff_zero,
      erratumQuadPoly_coeff_two]
    simp only [biPeriodicFib_one_one_one_eq_fib, xi_eq_mod]
    have hfib8 : (Nat.fib (4 * 2) : ℝ) = 21 := by norm_num [Nat.fib_add_two]
    have hfib2 : (Nat.fib 2 : ℝ) = 1 := by norm_num
    have hch : ((2 : ℕ).choose 2 : ℝ) = 1 := by norm_num
    rw [hfib8, hfib2, hch, norm_one, Real.sqrt_eq_rpow]
    norm_num
  have hmul : ((1 : ℝ) * 1 + 2 * 1) / ((1 : ℝ) * 1 * 1 + 1 ^ 2) * Real.sqrt (4 / 21) =
      Real.sqrt (3 / 7) := by
    have h32 : ((1 : ℝ) * 1 + 2 * 1) / ((1 : ℝ) * 1 * 1 + 1 ^ 2) = Real.sqrt (9 / 4) := by
      rw [show ((1 : ℝ) * 1 + 2 * 1) / ((1 : ℝ) * 1 * 1 + 1 ^ 2) = 3 / 2 by norm_num,
        show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h32, ← Real.sqrt_mul (by norm_num)]
    norm_num
  have hle : annulusLower 1 1 1 erratumQuadPoly ≤ Real.sqrt (3 / 7) := by
    calc
      annulusLower 1 1 1 erratumQuadPoly
          ≤ ((1 : ℝ) * 1 + 2 * 1) / ((1 : ℝ) * 1 * 1 + 1 ^ 2) *
              annulusLowerTerm 1 1 1 erratumQuadPoly 2 :=
            annulusLower_le_mul_annulusLowerTerm zero_le_one zero_le_one zero_le_one h2mem
      _ = Real.sqrt (3 / 7) := by rw [hterm2, hmul]
  have hlt : Real.sqrt (3 / 7) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
  refine ⟨erratumQuadPoly_isRoot, hle, hlt, ?_⟩
  linarith [erratumQuadRoot_norm]

/-! ### Note 3: Cubic Example Outer Fibonacci Bound Exceeds `1.23` -/

private noncomputable def erratumCubicPoly : ℂ[X] :=
  Polynomial.X ^ 3 + Polynomial.C (1 / 10 : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C (3 / 10 : ℂ) * Polynomial.X + Polynomial.C (7 / 10 : ℂ)

private lemma erratumCubicPoly_natDegree : erratumCubicPoly.natDegree = 3 := by
  simp only [erratumCubicPoly]
  compute_degree!

private lemma erratumCubicPoly_leadingCoeff : erratumCubicPoly.leadingCoeff = 1 := by
  rw [Polynomial.leadingCoeff, erratumCubicPoly_natDegree]
  simp [erratumCubicPoly]

private lemma erratumCubicPoly_coeff_zero : erratumCubicPoly.coeff 0 = (7 / 10 : ℂ) := by
  simp [erratumCubicPoly]

/-- Counterexample showing that for `P(z) = z^3 + (1/10) z^2 + (3/10) z + 7/10`, the specialized
Fibonacci outer radius `diazBarreroUpper P` strictly exceeds `123 / 100`. -/
theorem erratum_example_t2_upper_gt :
    let P : ℂ[X] := Polynomial.X ^ 3 + Polynomial.C (1 / 10 : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C (3 / 10 : ℂ) * Polynomial.X + Polynomial.C (7 / 10 : ℂ)
    P.natDegree = 3 ∧ (123 / 100 : ℝ) < diazBarreroUpper P := by
  intro P
  change erratumCubicPoly.natDegree = 3 ∧ (123 / 100 : ℝ) < diazBarreroUpper erratumCubicPoly
  have hdeg : erratumCubicPoly.natDegree = 3 := erratumCubicPoly_natDegree
  have hdeg1 : 1 ≤ erratumCubicPoly.natDegree := by omega
  have h3mem : 3 ∈ Finset.Icc 1 erratumCubicPoly.natDegree :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm3 : diazBarreroUpperTerm erratumCubicPoly 3 = (63 / 10 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [diazBarreroUpperTerm_def, hdeg, erratumCubicPoly_leadingCoeff, Nat.sub_self,
      erratumCubicPoly_coeff_zero, norm_one]
    have hfib12 : (Nat.fib (4 * 3) : ℝ) = 144 := by norm_num [Nat.fib_add_two]
    have hfib3 : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib_add_two]
    have hch : ((3 : ℕ).choose 3 : ℝ) = 1 := by norm_num
    have hc0 : ‖(7 / 10 : ℂ)‖ = 7 / 10 := by norm_num
    rw [hfib12, hfib3, hch, hc0]
    norm_num
  have hle : (2 / 3 : ℝ) * (63 / 10 : ℝ) ^ ((1 : ℝ) / 3) ≤
      diazBarreroUpper erratumCubicPoly := by
    rw [diazBarreroUpper_eq_of_one_le hdeg1, ← hterm3]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (diazBarreroUpperTerm erratumCubicPoly) h3mem)
      (by norm_num)
  have hrhs_cube : ((2 / 3 : ℝ) * (63 / 10 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 28 / 15 := by
    have hpow : ((63 / 10 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 63 / 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [mul_pow, hpow]
    norm_num
  have hlt_cube : (123 / 100 : ℝ) ^ 3 <
      ((2 / 3 : ℝ) * (63 / 10 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [hrhs_cube]
    norm_num
  have hlt : (123 / 100 : ℝ) < (2 / 3 : ℝ) * (63 / 10 : ℝ) ^ ((1 : ℝ) / 3) :=
    lt_of_pow_lt_pow_left₀ 3 (by positivity) hlt_cube
  exact ⟨hdeg, lt_of_lt_of_le hlt hle⟩

end Papers.arxiv_1312_0135
