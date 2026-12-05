module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, and
   Mark C. Wilson, "Congruence successions in compositions", arXiv:1307.7390 (v1),
   https://arxiv.org/abs/1307.7390. Original paper copyright (c) 2013 the authors, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1307_7390.Successions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Denominator Polynomials, Dominant Positive Root, and Rational Series (`arXiv:1307.7390v1`)

Analytic and algebraic properties of the denominator polynomials `Q_m(X)` and functions `H_m(x)`
governing compositions without `m`-congruence successions (`noMCongrCount m`), establishing the
first half of Section 4 of Mansour, Shattuck, and Wilson (`arXiv:1307.7390v1`).

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-1307.7390»`:

- **Denominator factors, polynomials, and rational functions**: `denomFactor`, `denomFactorReal`,
  `numPoly`, `numPolyReal`, `denomPoly`, `denomPolyReal`, `denomPolyRat`, `HComplex`, `HReal`,
  together with degree bounds `denomPoly_natDegree_le`, `denomPolyReal_natDegree_le`, and
  `denomPolyRat_natDegree_le`.
- **Monotonicity, dominant positive root `rho m`, and algebraicity**: `HReal_strictAntiOn`,
  `HReal_succ_lt`, `existsUnique_root_HReal`, `rho`, `rho_def`, `rho_spec`, `rho_one`,
  `rho_succ_lt`, `rho_le_rho_two`, `rho_isAlgebraic`, `minpoly_rho_natDegree_le`,
  `rho_two_tight_bounds`, `rho_two_bounds`, and `rho_two_lt`.
- **Exact univariate rational generating series**: `noMCongrSeries`,
  `noMCongrSeries_mul_denomPolyReal`, and `noMCongrSeries_map_mul_denomPoly`.

## Source correspondence

Formalizes lines 308–338 of Section 4 in `arXiv:1307.7390v1`
(`main.tex`):
- Lines 314–338: `HComplex`, `HReal`, `HReal_strictAntiOn`, `HReal_succ_lt`, `rho`,
  `denomPoly_natDegree_le`, `rho_isAlgebraic`, `minpoly_rho_natDegree_le`, `rho_succ_lt`,
  `rho_le_rho_two`, `rho_two_lt`.
-/

public section

open scoped Finset Nat PowerSeries

namespace Papers.arxiv_1307_7390

open Composition

/-! ### Polynomials `P_m`, `Q_m` and denominator functions `H_m` -/

/-- The `a`-th polynomial factor `1 + X^a - X^m` over `ℂ`. -/
@[expose] noncomputable def denomFactor (m a : ℕ) : Polynomial ℂ :=
  1 + Polynomial.X ^ a - Polynomial.X ^ m

/-- Unfolding lemma for `denomFactor`. -/
theorem denomFactor_def (m a : ℕ) :
    denomFactor m a = 1 + Polynomial.X ^ a - Polynomial.X ^ m := rfl

/-- Evaluation of `denomFactor`. -/
@[simp]
theorem denomFactor_eval (m a : ℕ) (z : ℂ) :
    (denomFactor m a).eval z = 1 + z ^ a - z ^ m := by simp [denomFactor_def]

/-- The `a`-th polynomial factor `1 + X^a - X^m` over `ℝ`. -/
@[expose] noncomputable def denomFactorReal (m a : ℕ) : Polynomial ℝ :=
  1 + Polynomial.X ^ a - Polynomial.X ^ m

/-- Unfolding lemma for `denomFactorReal`. -/
theorem denomFactorReal_def (m a : ℕ) :
    denomFactorReal m a = 1 + Polynomial.X ^ a - Polynomial.X ^ m := rfl

/-- Evaluation of `denomFactorReal`. -/
@[simp]
theorem denomFactorReal_eval (m a : ℕ) (x : ℝ) :
    (denomFactorReal m a).eval x = 1 + x ^ a - x ^ m := by simp [denomFactorReal_def]

/-- Numerator polynomial `P_m(X) = ∏_{a=1}^m (1 + X^a - X^m)` over `ℂ`. -/
@[expose] noncomputable def numPoly (m : ℕ) : Polynomial ℂ :=
  ∏ a ∈ Finset.Icc 1 m, denomFactor m a

/-- Unfolding lemma for `numPoly`. -/
theorem numPoly_def (m : ℕ) : numPoly m = ∏ a ∈ Finset.Icc 1 m, denomFactor m a := rfl

/-- Numerator polynomial `P_m(X) = ∏_{a=1}^m (1 + X^a - X^m)` over `ℝ`. -/
@[expose] noncomputable def numPolyReal (m : ℕ) : Polynomial ℝ :=
  ∏ a ∈ Finset.Icc 1 m, denomFactorReal m a

/-- Unfolding lemma for `numPolyReal`. -/
theorem numPolyReal_def (m : ℕ) :
    numPolyReal m = ∏ a ∈ Finset.Icc 1 m, denomFactorReal m a := rfl

/-- Denominator polynomial `Q_m(X)` over `ℂ`. -/
@[expose] noncomputable def denomPoly (m : ℕ) : Polynomial ℂ :=
  numPoly m - ∑ a ∈ Finset.Icc 1 m,
    Polynomial.X ^ a * ∏ b ∈ (Finset.Icc 1 m).erase a, denomFactor m b

/-- Unfolding lemma for `denomPoly`. -/
theorem denomPoly_def (m : ℕ) :
    denomPoly m = numPoly m - ∑ a ∈ Finset.Icc 1 m,
      Polynomial.X ^ a * ∏ b ∈ (Finset.Icc 1 m).erase a, denomFactor m b := rfl

/-- Denominator polynomial `Q_m(X)` over `ℝ`. -/
@[expose] noncomputable def denomPolyReal (m : ℕ) : Polynomial ℝ :=
  numPolyReal m - ∑ a ∈ Finset.Icc 1 m,
    Polynomial.X ^ a * ∏ b ∈ (Finset.Icc 1 m).erase a, denomFactorReal m b

/-- Unfolding lemma for `denomPolyReal`. -/
theorem denomPolyReal_def (m : ℕ) :
    denomPolyReal m = numPolyReal m - ∑ a ∈ Finset.Icc 1 m,
      Polynomial.X ^ a * ∏ b ∈ (Finset.Icc 1 m).erase a, denomFactorReal m b := rfl

/-- Denominator polynomial `Q_m(X)` over `ℚ`. -/
@[expose] noncomputable def denomPolyRat (m : ℕ) : Polynomial ℚ :=
  (∏ a ∈ Finset.Icc 1 m, (1 + Polynomial.X ^ a - Polynomial.X ^ m)) -
    ∑ a ∈ Finset.Icc 1 m, Polynomial.X ^ a *
      ∏ b ∈ (Finset.Icc 1 m).erase a, (1 + Polynomial.X ^ b - Polynomial.X ^ m)

/-- Unfolding lemma for `denomPolyRat`. -/
theorem denomPolyRat_def (m : ℕ) :
    denomPolyRat m =
      (∏ a ∈ Finset.Icc 1 m, (1 + Polynomial.X ^ a - Polynomial.X ^ m)) -
        ∑ a ∈ Finset.Icc 1 m, Polynomial.X ^ a *
          ∏ b ∈ (Finset.Icc 1 m).erase a, (1 + Polynomial.X ^ b - Polynomial.X ^ m) := rfl

/-- The complex denominator function `H_m(z) = 1 - ∑_{a=1}^m z^a / (1 + z^a - z^m)`. -/
@[expose] noncomputable def HComplex (m : ℕ) (z : ℂ) : ℂ :=
  1 - ∑ a ∈ Finset.Icc 1 m, z ^ a / (1 + z ^ a - z ^ m)

/-- Unfolding lemma for `HComplex`. -/
theorem HComplex_def (m : ℕ) (z : ℂ) :
    HComplex m z = 1 - ∑ a ∈ Finset.Icc 1 m, z ^ a / (1 + z ^ a - z ^ m) := rfl

/-- The real denominator function `H_m(x) = 1 - ∑_{a=1}^m x^a / (1 + x^a - x^m)`. -/
@[expose] noncomputable def HReal (m : ℕ) (x : ℝ) : ℝ :=
  1 - ∑ a ∈ Finset.Icc 1 m, x ^ a / (1 + x ^ a - x ^ m)

/-- Unfolding lemma for `HReal`. -/
theorem HReal_def (m : ℕ) (x : ℝ) :
    HReal m x = 1 - ∑ a ∈ Finset.Icc 1 m, x ^ a / (1 + x ^ a - x ^ m) := rfl

/-- Mapping `denomFactorReal m a` from `ℝ[X]` to `ℂ[X]` yields `denomFactor m a`. -/
@[simp] theorem map_denomFactorReal (m a : ℕ) :
    (denomFactorReal m a).map (algebraMap ℝ ℂ) = denomFactor m a := by
  simp [denomFactorReal_def, denomFactor_def]

/-- Mapping `numPolyReal m` from `ℝ[X]` to `ℂ[X]` yields `numPoly m`. -/
@[simp] theorem map_numPolyReal (m : ℕ) : (numPolyReal m).map (algebraMap ℝ ℂ) = numPoly m := by
  simp [numPolyReal_def, numPoly_def, Polynomial.map_prod]

/-- Mapping `denomPolyReal m` from `ℝ[X]` to `ℂ[X]` yields `denomPoly m`. -/
@[simp] theorem map_denomPolyReal (m : ℕ) :
    (denomPolyReal m).map (algebraMap ℝ ℂ) = denomPoly m := by
  simp [denomPolyReal_def, denomPoly_def, Polynomial.map_sum, Polynomial.map_prod]

/-- Mapping `denomPolyRat m` from `ℚ[X]` to `ℝ[X]` yields `denomPolyReal m`. -/
@[simp] theorem map_denomPolyRat (m : ℕ) :
    (denomPolyRat m).map (algebraMap ℚ ℝ) = denomPolyReal m := by
  simp [denomPolyRat_def, denomPolyReal_def, numPolyReal_def, denomFactorReal_def,
    Polynomial.map_sum, Polynomial.map_prod]

/-- Evaluating a real polynomial mapped to `ℂ` at `(x : ℂ)` gives `((p.eval x : ℝ) : ℂ)`. -/
theorem eval_map_ofReal (p : Polynomial ℝ) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
    Complex.ofReal_sum]
  simp

private lemma eval_sum_polynomial {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

/-- Evaluation of `numPoly m`. -/
theorem numPoly_eval (m : ℕ) (z : ℂ) :
    (numPoly m).eval z = ∏ a ∈ Finset.Icc 1 m, (1 + z ^ a - z ^ m) := by
  simp [numPoly_def, Polynomial.eval_prod]

/-- Evaluation of `numPolyReal m`. -/
theorem numPolyReal_eval (m : ℕ) (x : ℝ) :
    (numPolyReal m).eval x = ∏ a ∈ Finset.Icc 1 m, (1 + x ^ a - x ^ m) := by
  simp [numPolyReal_def, Polynomial.eval_prod]

/-- Evaluation of `numPoly m` at `0` equals `1`. -/
@[simp] theorem numPoly_eval_zero (m : ℕ) : (numPoly m).eval 0 = 1 := by
  rw [numPoly_eval]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Finset.prod_eq_one fun a ha ↦ by
      have ha1 := (Finset.mem_Icc.mp ha).1
      simp [zero_pow (by omega : a ≠ 0), zero_pow (by omega : m ≠ 0)]

/-- Evaluation of `numPolyReal m` at `0` equals `1`. -/
@[simp] theorem numPolyReal_eval_zero (m : ℕ) : (numPolyReal m).eval 0 = 1 := by
  rw [numPolyReal_eval]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Finset.prod_eq_one fun a ha ↦ by
      have ha1 := (Finset.mem_Icc.mp ha).1
      simp [zero_pow (by omega : a ≠ 0), zero_pow (by omega : m ≠ 0)]

/-- Evaluation of `denomPoly m` at `0` equals `1`. -/
@[simp] theorem denomPoly_eval_zero (m : ℕ) : (denomPoly m).eval 0 = 1 := by
  rw [denomPoly_def, Polynomial.eval_sub, numPoly_eval_zero, eval_sum_polynomial,
    Finset.sum_eq_zero fun a ha ↦ by
      have ha1 := (Finset.mem_Icc.mp ha).1; simp [zero_pow (by omega : a ≠ 0)],
    sub_zero]

/-- Evaluation of `denomPolyReal m` at `0` equals `1`. -/
@[simp] theorem denomPolyReal_eval_zero (m : ℕ) : (denomPolyReal m).eval 0 = 1 := by
  rw [denomPolyReal_def, Polynomial.eval_sub, numPolyReal_eval_zero, eval_sum_polynomial,
    Finset.sum_eq_zero fun a ha ↦ by
      have ha1 := (Finset.mem_Icc.mp ha).1; simp [zero_pow (by omega : a ≠ 0)],
    sub_zero]

/-- `denomPolyReal m` is nonzero for every `m : ℕ`. -/
theorem denomPolyReal_ne_zero (m : ℕ) : denomPolyReal m ≠ 0 := fun h ↦ by
  have := congrArg (Polynomial.eval 0) h; simp at this

/-- `denomPoly m` is nonzero for every `m : ℕ`. -/
theorem denomPoly_ne_zero (m : ℕ) : denomPoly m ≠ 0 := fun h ↦ by
  have := congrArg (Polynomial.eval 0) h; simp at this

/-- `denomPolyRat m` is nonzero for every `m : ℕ`. -/
theorem denomPolyRat_ne_zero (m : ℕ) : denomPolyRat m ≠ 0 := fun h ↦ by
  have := congrArg (Polynomial.map (algebraMap ℚ ℝ)) h
  rw [map_denomPolyRat, Polynomial.map_zero] at this
  exact denomPolyReal_ne_zero m this

/-- Explicit formula for `numPolyReal 2 = 1 + X - X^2`. -/
theorem numPolyReal_two : numPolyReal 2 = 1 + Polynomial.X - Polynomial.X ^ 2 := by
  rw [numPolyReal_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide)]
  simp [denomFactorReal_def]

/-- Explicit formula for `denomPolyReal 1 = 1 - X`. -/
theorem denomPolyReal_one : denomPolyReal 1 = 1 - Polynomial.X := by
  rw [denomPolyReal_def, numPolyReal_def, show Finset.Icc 1 1 = {1} by decide]
  simp [denomFactorReal_def]

/-- Explicit formula for `denomPolyReal 2 = 1 - 2 * X^2 - X^3 + X^4`. -/
theorem denomPolyReal_two :
    denomPolyReal 2 = 1 - 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [denomPolyReal_def, numPolyReal_two, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), show (({1, 2} : Finset ℕ).erase 1) = {2} by decide,
    show (({1, 2} : Finset ℕ).erase 2) = {1} by decide,
    Finset.prod_singleton, Finset.prod_singleton]
  simp only [denomFactorReal_def, pow_one, add_sub_cancel_right, mul_one]; ring

/-- Explicit formula for `denomPoly 2 = 1 - 2 * X^2 - X^3 + X^4`. -/
theorem denomPoly_two :
    denomPoly 2 = 1 - 2 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
  rw [← map_denomPolyReal, denomPolyReal_two]; simp

/-- Relating `denomPoly m` to `numPoly m * HComplex m` when all `1 + z^a - z^m ≠ 0`. -/
theorem denomPoly_eval_eq_numPoly_mul_HComplex (m : ℕ) {z : ℂ}
    (hz : ∀ a ∈ Finset.Icc 1 m, 1 + z ^ a - z ^ m ≠ 0) :
    (denomPoly m).eval z = (numPoly m).eval z * HComplex m z := by
  rw [denomPoly_def, Polynomial.eval_sub, eval_sum_polynomial, HComplex_def, mul_sub, mul_one,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
    numPoly_eval, ← Finset.mul_prod_erase (Finset.Icc 1 m) (fun b ↦ 1 + z ^ b - z ^ m) ha]
  simp only [denomFactor_eval]; field_simp [hz a ha]

/-- Relating `denomPolyReal m` to `numPolyReal m * HReal m` when all `1 + x^a - x^m ≠ 0`. -/
theorem denomPolyReal_eval_eq_numPolyReal_mul_HReal (m : ℕ) {x : ℝ}
    (hx : ∀ a ∈ Finset.Icc 1 m, 1 + x ^ a - x ^ m ≠ 0) :
    (denomPolyReal m).eval x = (numPolyReal m).eval x * HReal m x := by
  rw [denomPolyReal_def, Polynomial.eval_sub, eval_sum_polynomial, HReal_def, mul_sub, mul_one,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod,
    numPolyReal_eval, ← Finset.mul_prod_erase (Finset.Icc 1 m) (fun b ↦ 1 + x ^ b - x ^ m) ha]
  simp only [denomFactorReal_eval]; field_simp [hx a ha]

private lemma natDegree_prod_denomFactor_le (m : ℕ) (s : Finset ℕ) (hs : s ⊆ Finset.Icc 1 m) :
    (∏ b ∈ s, denomFactor m b).natDegree ≤ ∑ b ∈ s, if b = m then 0 else m := by
  refine (Polynomial.natDegree_prod_le s _).trans (Finset.sum_le_sum fun b hb ↦ ?_)
  have hbm := (Finset.mem_Icc.mp (hs hb)).2
  by_cases h : b = m
  · subst h; simp [denomFactor_def]
  · rw [ite_eq_right (fun hc ↦ absurd hc h), denomFactor_def]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_X_pow_le b).trans hbm)))
      (Polynomial.natDegree_X_pow_le m))

/-- Degree bound `(denomPoly m).natDegree ≤ m ^ 2`. -/
theorem denomPoly_natDegree_le (m : ℕ) : (denomPoly m).natDegree ≤ m ^ 2 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simp [denomPoly_def, numPoly_def]
    · rw [← map_denomPolyReal, denomPolyReal_one]
      have : ((1 - Polynomial.X : Polynomial ℝ).map (algebraMap ℝ ℂ)).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_sub_le (1 : Polynomial ℂ) Polynomial.X
      simpa using this
  · rw [denomPoly_def, numPoly_def]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_prod_denomFactor_le m (Finset.Icc 1 m) Finset.Subset.rfl).trans ?_
      refine (Finset.sum_le_sum (g := fun _ ↦ m) fun _ _ ↦ by split_ifs <;> omega).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, sq]; simp
    · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun a ha ↦ ?_)
      have ha_le : a ≤ m := (Finset.mem_Icc.mp ha).2
      refine Polynomial.natDegree_mul_le.trans ?_
      have hprod := natDegree_prod_denomFactor_le m ((Finset.Icc 1 m).erase a)
        (Finset.erase_subset _ _)
      by_cases ham : a = m
      · subst ham
        have hs : ∑ b ∈ (Finset.Icc 1 a).erase a, (if b = a then 0 else a) ≤ (a - 1) * a := by
          refine (Finset.sum_le_sum (g := fun _ ↦ a) fun _ _ ↦ by split_ifs <;> omega).trans_eq ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem ha, Nat.card_Icc, smul_eq_mul]; simp
        have ha2 : a + (a - 1) * a = a ^ 2 := by
          rcases a with _ | k
          · simp at ha
          · simp [sq]; ring
        exact (add_le_add (Polynomial.natDegree_X_pow_le a) (hprod.trans hs)).trans_eq ha2
      · have hm_mem : m ∈ (Finset.Icc 1 m).erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm ham, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
        have hs : ∑ b ∈ (Finset.Icc 1 m).erase a, (if b = m then 0 else m) ≤ (m - 2) * m := by
          rw [← Finset.add_sum_erase ((Finset.Icc 1 m).erase a) (fun b ↦ if b = m then 0 else m)
            hm_mem, ite_eq_left rfl, zero_add]
          refine (Finset.sum_le_sum (g := fun _ ↦ m) fun _ _ ↦ by split_ifs <;> omega).trans_eq ?_
          rw [Finset.sum_const, Finset.card_erase_of_mem hm_mem, Finset.card_erase_of_mem ha,
            Nat.card_Icc, smul_eq_mul, show m + 1 - 1 - 1 - 1 = m - 2 by omega]
        have hm2 : m + (m - 2) * m ≤ m ^ 2 := by
          nlinarith [Nat.sub_add_cancel (by omega : 2 ≤ m)]
        exact (add_le_add ((Polynomial.natDegree_X_pow_le a).trans ha_le) (hprod.trans hs)).trans
          hm2

/-- Degree bound `(denomPolyReal m).natDegree ≤ m ^ 2`. -/
theorem denomPolyReal_natDegree_le (m : ℕ) : (denomPolyReal m).natDegree ≤ m ^ 2 := by
  have h := denomPoly_natDegree_le m
  rwa [← map_denomPolyReal, Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    at h

/-- Degree bound `(denomPolyRat m).natDegree ≤ m ^ 2`. -/
theorem denomPolyRat_natDegree_le (m : ℕ) : (denomPolyRat m).natDegree ≤ m ^ 2 := by
  have h := denomPolyReal_natDegree_le m
  rwa [← map_denomPolyRat, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective]
    at h

/-! ### Properties of `HReal`, dominant positive root `rho m`, and algebraicity -/

/-- On `[0, 1]`, each denominator `1 + x^a - x^m` (`1 ≤ a ≤ m`) is at least `1`. -/
theorem one_le_denomFactorReal_eval {m a : ℕ} (ha : a ∈ Finset.Icc 1 m)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 1 ≤ 1 + x ^ a - x ^ m := by
  have hpow : x ^ m ≤ x ^ a := pow_le_pow_of_le_one hx0 hx1 (Finset.mem_Icc.mp ha).2
  linarith

/-- On `(0, 1)`, for `a < m`, `1 < 1 + x^a - x^m`. -/
theorem one_lt_denomFactorReal_eval {m a : ℕ} (ham : a < m)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 1 < 1 + x ^ a - x ^ m := by
  have hpow : x ^ m < x ^ a := pow_lt_pow_right_of_lt_one₀ hx0 hx1 ham
  linarith

/-- Value of `HReal m` at `0`. -/
@[simp] theorem HReal_zero (m : ℕ) : HReal m 0 = 1 := by
  rw [HReal_def, Finset.sum_eq_zero fun a ha ↦ by
    have ha1 := (Finset.mem_Icc.mp ha).1; simp [zero_pow (by omega : a ≠ 0)], sub_zero]

/-- Value of `HReal m` at `1` equals `1 - m`. -/
@[simp] theorem HReal_eval_one (m : ℕ) : HReal m 1 = 1 - (m : ℝ) := by simp [HReal_def]

/-- Explicit formula for `HReal 1 x = 1 - x`. -/
@[simp] theorem HReal_one_eval (x : ℝ) : HReal 1 x = 1 - x := by
  rw [HReal_def, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]; simp

private lemma sum_Icc_pow_eq (x : ℝ) (m : ℕ) :
    (1 - x) * ∑ a ∈ Finset.Icc 1 m, x ^ a = x - x ^ (m + 1) := by
  have hsucc : Finset.Icc 1 m = (Finset.range (m + 1)).erase 0 := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
  rw [hsucc]
  have hr : ∑ a ∈ Finset.range (m + 1), x ^ a =
      1 + ∑ a ∈ (Finset.range (m + 1)).erase 0, x ^ a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ m)), pow_zero]
  have hg := mul_geom_sum x (m + 1)
  rw [hr] at hg; linarith

/-- At `x = 1/2`, `HReal m (1/2) ≥ (1/2)^m > 0` for every `m : ℕ`. -/
theorem HReal_half_pos {m : ℕ} : 0 < HReal m (1 / 2) := by
  rw [HReal_def]
  have hsum_le : ∑ a ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ a /
      (1 + (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ m) ≤ ∑ a ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ a :=
    Finset.sum_le_sum fun a ha ↦
      div_le_self (by positivity) (one_le_denomFactorReal_eval ha (by norm_num) (by norm_num))
  have hgeom : ∑ a ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ a = 1 - (1 / 2 : ℝ) ^ m := by
    have := sum_Icc_pow_eq (1 / 2) m
    rw [show (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m by rw [pow_succ]; ring] at this
    linarith
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  linarith

/-- Continuity of `HReal m` on `[0, 1]`. -/
theorem continuousOn_HReal (m : ℕ) : ContinuousOn (HReal m) (Set.Icc 0 1) := by
  refine continuousOn_const.sub (continuousOn_finsetSum _ fun a ha ↦
    (continuous_pow a).continuousOn.div
      ((continuous_const.add (continuous_pow a)).sub (continuous_pow m)).continuousOn
      fun x hx ↦ (zero_lt_one.trans_le (one_le_denomFactorReal_eval ha hx.1 hx.2)).ne')

/-- Explicit derivative of `HReal m` where all denominators `1 + x^a - x^m` are nonzero. -/
theorem hasDerivAt_HReal {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : ∀ a ∈ Finset.Icc 1 m, 1 + x ^ a - x ^ m ≠ 0) :
    HasDerivAt (HReal m)
      (- ∑ a ∈ Finset.Icc 1 m,
        x ^ (a - 1) * ((a : ℝ) + ((m - a : ℕ) : ℝ) * x ^ m) / (1 + x ^ a - x ^ m) ^ 2) x := by
  have hsum : HasDerivAt (fun y : ℝ ↦ ∑ a ∈ Finset.Icc 1 m, y ^ a / (1 + y ^ a - y ^ m))
      (∑ a ∈ Finset.Icc 1 m,
        x ^ (a - 1) * ((a : ℝ) + ((m - a : ℕ) : ℝ) * x ^ m) / (1 + x ^ a - x ^ m) ^ 2) x := by
    refine HasDerivAt.fun_sum fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ham : a ≤ m := (Finset.mem_Icc.mp ha).2
    have hu : HasDerivAt (fun y : ℝ ↦ y ^ a) ((a : ℝ) * x ^ (a - 1)) x := by
      simpa using hasDerivAt_pow a x
    have hv : HasDerivAt (fun y : ℝ ↦ 1 + y ^ a - y ^ m)
        ((a : ℝ) * x ^ (a - 1) - (m : ℝ) * x ^ (m - 1)) x := by
      simpa using ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_pow a x)).fun_sub
        (hasDerivAt_pow m x)
    convert hu.div hv (hx a ha) using 2
    have hpow_a : x ^ a = x ^ (a - 1) * x := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    have hpow_m : x ^ m = x ^ (m - 1) * x := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [Nat.cast_sub ham, hpow_a, hpow_m]; ring
  have hfun : HReal m = fun y ↦ 1 - ∑ a ∈ Finset.Icc 1 m, y ^ a / (1 + y ^ a - y ^ m) := rfl
  rw [hfun]; simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).fun_sub hsum

/-- Derivative formula for `HReal m` on `[0, 1]`. -/
theorem deriv_HReal_eq {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    deriv (HReal m) x =
      - ∑ a ∈ Finset.Icc 1 m,
        x ^ (a - 1) * ((a : ℝ) + ((m - a : ℕ) : ℝ) * x ^ m) / (1 + x ^ a - x ^ m) ^ 2 :=
  (hasDerivAt_HReal hm fun _ ha ↦
    (zero_lt_one.trans_le (one_le_denomFactorReal_eval ha hx0 hx1)).ne').deriv

/-- `deriv (HReal m) x < 0` on `(0, 1]`. -/
theorem deriv_HReal_neg {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    deriv (HReal m) x < 0 := by
  rw [deriv_HReal_eq hm hx0.le hx1, neg_lt_zero]
  refine Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, ?_⟩
  have hden : 0 < (1 + x ^ 1 - x ^ m) ^ 2 := by
    have := one_le_denomFactorReal_eval (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) hx0.le hx1; positivity
  have hnum : 0 < x ^ (1 - 1) * (((1 : ℕ) : ℝ) + ((m - 1 : ℕ) : ℝ) * x ^ m) := by
    simp only [Nat.cast_one]; positivity
  exact div_pos hnum hden

/-- `HReal m` is strictly decreasing on `[0, 1]` for every `1 ≤ m`. -/
theorem HReal_strictAntiOn {m : ℕ} (hm : 1 ≤ m) : StrictAntiOn (HReal m) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (continuousOn_HReal m) fun x hx ↦ ?_
  rw [interior_Icc] at hx; exact deriv_HReal_neg hm hx.1 hx.2.le

/-- `HReal m` is strictly decreasing on `(0, 1)` for every `1 ≤ m`. -/
theorem HReal_strictAntiOn_Ioo {m : ℕ} (hm : 1 ≤ m) : StrictAntiOn (HReal m) (Set.Ioo 0 1) :=
  (HReal_strictAntiOn hm).mono Set.Ioo_subset_Icc_self

/-- Monotonicity of `HReal` in `m`: `HReal (m + 1) x < HReal m x` for `1 ≤ m` and `x ∈ (0, 1)`.
-/
theorem HReal_succ_lt {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HReal (m + 1) x < HReal m x := by
  rw [← sub_pos]
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hdiff : HReal m x - HReal (m + 1) x =
      x ^ m * (x - (1 - x) * ∑ a ∈ Finset.Icc 1 m,
        x ^ a / ((1 + x ^ a - x ^ (m + 1)) * (1 + x ^ a - x ^ m))) := by
    rw [HReal_def, HReal_def, hIcc, Finset.sum_insert (by simp)]
    have hlast : x ^ (m + 1) / (1 + x ^ (m + 1) - x ^ (m + 1)) = x ^ (m + 1) := by simp
    have hsub : ∑ a ∈ Finset.Icc 1 m, x ^ a / (1 + x ^ a - x ^ (m + 1)) -
        ∑ a ∈ Finset.Icc 1 m, x ^ a / (1 + x ^ a - x ^ m) =
        - (x ^ m * (1 - x) * ∑ a ∈ Finset.Icc 1 m,
          x ^ a / ((1 + x ^ a - x ^ (m + 1)) * (1 + x ^ a - x ^ m))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have h1 : 1 + x ^ a - x ^ m ≠ 0 :=
        (zero_lt_one.trans_le (one_le_denomFactorReal_eval ha hx0.le hx1.le)).ne'
      have ha' : a ∈ Finset.Icc 1 (m + 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩
      have h2 : 1 + x ^ a - x ^ (m + 1) ≠ 0 :=
        (zero_lt_one.trans_le (one_le_denomFactorReal_eval ha' hx0.le hx1.le)).ne'
      field_simp; rw [pow_succ x m]; ring
    rw [hlast]; have hpow : x ^ (m + 1) = x ^ m * x := pow_succ x m; linarith
  rw [hdiff]
  have hsum_lt : ∑ a ∈ Finset.Icc 1 m,
      x ^ a / ((1 + x ^ a - x ^ (m + 1)) * (1 + x ^ a - x ^ m)) <
      ∑ a ∈ Finset.Icc 1 m, x ^ a := by
    refine Finset.sum_lt_sum (fun a ha ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, ?_⟩
    · have ha' : a ∈ Finset.Icc 1 (m + 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ha).1, by have := (Finset.mem_Icc.mp ha).2; omega⟩
      exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le
        (one_le_denomFactorReal_eval ha' hx0.le hx1.le)
        (one_le_denomFactorReal_eval ha hx0.le hx1.le))
    · have h1 := one_le_denomFactorReal_eval (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) hx0.le hx1.le
      have h2 := one_lt_denomFactorReal_eval (m := m + 1) (a := 1) (by omega) hx0 hx1
      exact div_lt_self (by positivity)
        (lt_of_lt_of_le h2 (le_mul_of_one_le_right (by positivity) h1))
  have hterm : (1 - x) * ∑ a ∈ Finset.Icc 1 m,
      x ^ a / ((1 + x ^ a - x ^ (m + 1)) * (1 + x ^ a - x ^ m)) < x - x ^ (m + 1) := by
    rw [← sum_Icc_pow_eq x m]; exact mul_lt_mul_of_pos_left hsum_lt (sub_pos.mpr hx1)
  have hxmp : 0 < x ^ (m + 1) := by positivity
  exact mul_pos (by positivity) (by linarith)

/-- Existence and uniqueness of the root of `HReal m` in `(0, 1]` for every `1 ≤ m`. -/
theorem existsUnique_root_HReal {m : ℕ} (hm : 1 ≤ m) :
    ∃! r : ℝ, r ∈ Set.Ioc 0 1 ∧ HReal m r = 0 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨1, ⟨⟨zero_lt_one, le_rfl⟩, by simp⟩, fun r ⟨_, hr⟩ ↦ ?_⟩
    simp only [HReal_one_eval, sub_eq_zero] at hr; exact hr.symm
  · have hhalf : 0 < HReal m (1 / 2) := HReal_half_pos
    have hone : HReal m 1 < 0 := by
      rw [HReal_eval_one]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
      ((continuousOn_HReal m).mono (Set.Icc_subset_Icc (by norm_num) le_rfl)) ⟨hone.le, hhalf.le⟩
    refine ⟨r, ⟨⟨lt_of_lt_of_le (by norm_num) hr_mem.1, hr_mem.2⟩, hr_eq⟩, fun s ⟨hs, h0⟩ ↦ ?_⟩
    exact (HReal_strictAntiOn hm).injOn ⟨hs.1.le, hs.2⟩
      ⟨(lt_of_lt_of_le (by norm_num) hr_mem.1).le, hr_mem.2⟩ (h0.trans hr_eq.symm)

/-- The dominant positive real singularity `ρ_m` of `F_m(x, 1, 0)` for `1 ≤ m`. -/
@[expose] noncomputable def rho (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then (existsUnique_root_HReal hm).exists.choose else 0

/-- Unfolding lemma for `rho`. -/
theorem rho_def (m : ℕ) :
    rho m = if hm : 1 ≤ m then (existsUnique_root_HReal hm).exists.choose else 0 := rfl

/-- Defining specification of `rho`. -/
theorem rho_spec {m : ℕ} (hm : 1 ≤ m) : rho m ∈ Set.Ioc 0 1 ∧ HReal m (rho m) = 0 := by
  rw [rho_def, dite_eq_left hm]; exact (existsUnique_root_HReal hm).exists.choose_spec

/-- `HReal m (rho m) = 0` for `1 ≤ m`. -/
@[simp] theorem HReal_rho {m : ℕ} (hm : 1 ≤ m) : HReal m (rho m) = 0 := (rho_spec hm).2

/-- `0 < rho m` for `1 ≤ m`. -/
theorem rho_pos {m : ℕ} (hm : 1 ≤ m) : 0 < rho m := (rho_spec hm).1.1

/-- `rho m ≤ 1` for `1 ≤ m`. -/
theorem rho_le_one {m : ℕ} (hm : 1 ≤ m) : rho m ≤ 1 := (rho_spec hm).1.2

/-- Any root of `HReal m` in `[0, 1]` equals `rho m`. -/
theorem rho_eq {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h0 : HReal m r = 0) :
    r = rho m :=
  (HReal_strictAntiOn hm).injOn ⟨hr0, hr1⟩ ⟨(rho_pos hm).le, rho_le_one hm⟩
    (h0.trans (HReal_rho hm).symm)

/-- `rho 1 = 1`. -/
@[simp] theorem rho_one : rho 1 = 1 := (rho_eq le_rfl zero_le_one le_rfl (by simp)).symm

/-- For `2 ≤ m`, `1 / 2 < rho m`. -/
theorem half_lt_rho {m : ℕ} (hm : 2 ≤ m) : 1 / 2 < rho m := by
  have hm1 : 1 ≤ m := by omega
  by_contra hle; push Not at hle
  have hanti := (HReal_strictAntiOn hm1).antitoneOn ⟨(rho_pos hm1).le, rho_le_one hm1⟩
    ⟨by norm_num, by norm_num⟩ hle
  rw [HReal_rho hm1] at hanti; exact HReal_half_pos.not_ge hanti

/-- For `2 ≤ m`, `rho m < 1`. -/
theorem rho_lt_one {m : ℕ} (hm : 2 ≤ m) : rho m < 1 := by
  have hm1 : 1 ≤ m := by omega
  refine lt_of_le_of_ne (rho_le_one hm1) fun h ↦ ?_
  have h0 := HReal_rho hm1; rw [h, HReal_eval_one] at h0
  have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-- Strict monotonicity of `rho`: `rho (m + 1) < rho m` for `1 ≤ m`. -/
theorem rho_succ_lt {m : ℕ} (hm : 1 ≤ m) : rho (m + 1) < rho m := by
  have hm1 : 1 ≤ m + 1 := by omega
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [rho_one]; exact rho_lt_one (by decide)
  · have hlt : HReal (m + 1) (rho m) < HReal m (rho m) :=
      HReal_succ_lt hm (rho_pos hm) (rho_lt_one hm2)
    rw [HReal_rho hm, ← HReal_rho hm1] at hlt
    exact ((HReal_strictAntiOn hm1).lt_iff_gt ⟨(rho_pos hm).le, rho_le_one hm⟩
      ⟨(rho_pos hm1).le, rho_le_one hm1⟩).mp hlt

/-- For `2 ≤ m`, `rho m ≤ rho 2`. -/
theorem rho_le_rho_two {m : ℕ} (hm : 2 ≤ m) : rho m ≤ rho 2 := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (rho_succ_lt (by omega : 1 ≤ k)).le.trans ih

/-- `deriv (HReal m) (rho m) < 0` for `1 ≤ m`. -/
theorem deriv_HReal_rho_neg {m : ℕ} (hm : 1 ≤ m) : deriv (HReal m) (rho m) < 0 :=
  deriv_HReal_neg hm (rho_pos hm) (rho_le_one hm)

/-- `(denomPolyReal m).eval (rho m) = 0` for `1 ≤ m`. -/
theorem denomPolyReal_eval_rho {m : ℕ} (hm : 1 ≤ m) : (denomPolyReal m).eval (rho m) = 0 := by
  rw [denomPolyReal_eval_eq_numPolyReal_mul_HReal m fun _ ha ↦
    (zero_lt_one.trans_le (one_le_denomFactorReal_eval ha (rho_pos hm).le
      (rho_le_one hm))).ne', HReal_rho hm, mul_zero]

/-- `(denomPoly m).eval (rho m : ℂ) = 0` for `1 ≤ m`. -/
theorem denomPoly_eval_rho {m : ℕ} (hm : 1 ≤ m) : (denomPoly m).eval (rho m : ℂ) = 0 := by
  rw [← map_denomPolyReal, eval_map_ofReal, denomPolyReal_eval_rho hm, Complex.ofReal_zero]

/-- `denomPolyRat m` annihilates `rho m` over `ℚ` for every `1 ≤ m`. -/
theorem denomPolyRat_aeval_rho {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.aeval (rho m) (denomPolyRat m) = 0 := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, map_denomPolyRat, denomPolyReal_eval_rho hm]

/-- `rho m` is algebraic over `ℚ` for every `1 ≤ m`. -/
theorem rho_isAlgebraic {m : ℕ} (hm : 1 ≤ m) : IsAlgebraic ℚ (rho m) :=
  ⟨denomPolyRat m, denomPolyRat_ne_zero m, denomPolyRat_aeval_rho hm⟩

/-- The minimal polynomial of `rho m` over `ℚ` is nonzero and has degree at most `m ^ 2` for every
`1 ≤ m`. -/
theorem minpoly_rho_natDegree_le {m : ℕ} (hm : 1 ≤ m) :
    minpoly ℚ (rho m) ≠ 0 ∧ (minpoly ℚ (rho m)).natDegree ≤ m ^ 2 := by
  refine ⟨minpoly.ne_zero (IsAlgebraic.isIntegral (rho_isAlgebraic hm)), ?_⟩
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ (rho m) (denomPolyRat_aeval_rho hm))
    (denomPolyRat_ne_zero m)).trans (denomPolyRat_natDegree_le m)

private lemma HReal_two_eval_sign {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (denomPolyReal 2).eval x = (1 + x - x ^ 2) * HReal 2 x ∧ 0 < 1 + x - x ^ 2 := by
  have hmul := denomPolyReal_eval_eq_numPolyReal_mul_HReal 2 fun _ ha ↦
    (zero_lt_one.trans_le (one_le_denomFactorReal_eval ha hx0 hx1)).ne'
  have hp : (numPolyReal 2).eval x = 1 + x - x ^ 2 := by rw [numPolyReal_two]; simp
  have hp_pos : 0 < (numPolyReal 2).eval x := by
    rw [numPolyReal_eval]
    exact Finset.prod_pos fun _ ha ↦
      zero_lt_one.trans_le (one_le_denomFactorReal_eval ha hx0 hx1)
  exact ⟨by simpa [hp] using hmul, hp ▸ hp_pos⟩

/-- Verified tight bounds `0.6710435 < rho 2 < 0.6710437` for `m = 2`. -/
theorem rho_two_tight_bounds : (0.6710435 : ℝ) < rho 2 ∧ rho 2 < 0.6710437 := by
  have hm : 1 ≤ 2 := by decide
  have hanti := HReal_strictAntiOn hm
  obtain ⟨hm1, hp1⟩ := HReal_two_eval_sign (x := 0.6710435) (by norm_num) (by norm_num)
  obtain ⟨hm2, hp2⟩ := HReal_two_eval_sign (x := 0.6710437) (by norm_num) (by norm_num)
  have hq1 : 0 < (denomPolyReal 2).eval 0.6710435 := by rw [denomPolyReal_two]; norm_num
  have hq2 : (denomPolyReal 2).eval 0.6710437 < 0 := by rw [denomPolyReal_two]; norm_num
  have h1 : 0 < HReal 2 0.6710435 := by nlinarith
  have h2 : HReal 2 0.6710437 < 0 := by nlinarith
  exact ⟨(hanti.lt_iff_gt ⟨(rho_pos hm).le, rho_le_one hm⟩ ⟨by norm_num, by norm_num⟩).mp
      (by simpa [HReal_rho hm] using h1),
    (hanti.lt_iff_gt ⟨by norm_num, by norm_num⟩ ⟨(rho_pos hm).le, rho_le_one hm⟩).mp
      (by simpa [HReal_rho hm] using h2)⟩

/-- Verified tight bounds `0.671043 < rho 2 < 0.671044` for `m = 2`. -/
theorem rho_two_bounds : (0.671043 : ℝ) < rho 2 ∧ rho 2 < 0.671044 :=
  ⟨(by norm_num : (0.671043 : ℝ) < 0.6710435).trans rho_two_tight_bounds.1,
    rho_two_tight_bounds.2.trans (by norm_num)⟩

/-- `rho 2 < 0.68`, hence `rho m < 0.68` for all `2 ≤ m`. -/
theorem rho_two_lt : rho 2 < 0.68 := rho_two_bounds.2.trans (by norm_num)

/-! ### Exact rational generating series for `noMCongrCount m` -/

/-- The ordinary generating series `∑_{n ≥ 0} noMCongrCount m n · X^n` over `ℝ`. -/
@[expose] noncomputable def noMCongrSeries (m : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (noMCongrCount m n : ℝ)

/-- Unfolding lemma for `noMCongrSeries`. -/
theorem noMCongrSeries_def (m : ℕ) :
    noMCongrSeries m = PowerSeries.mk fun n ↦ (noMCongrCount m n : ℝ) := rfl

/-- Coefficient extraction for `noMCongrSeries`. -/
@[simp] theorem coeff_noMCongrSeries (m n : ℕ) :
    PowerSeries.coeff n (noMCongrSeries m) = (noMCongrCount m n : ℝ) := by
  rw [noMCongrSeries_def, PowerSeries.coeff_mk]

/-- Base value `noMCongrCount m 0 = 1`. -/
@[simp] theorem noMCongrCount_zero (m : ℕ) : noMCongrCount m 0 = 1 := by
  rw [← sum_countMCongr_eq_noMCongrCount m 0, Finset.sum_range_one, countMCongr_def,
    countCongr_zero_left]
  simp

private def noMCongrFirstCount (m fp n : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n + 1), countCongrFirst m 0 fp n d 0

private lemma noMCongrFirstCount_eq_sum_range_of_ge {m fp n k : ℕ} (hk : n + 1 ≤ k) :
    noMCongrFirstCount m fp n = ∑ d ∈ Finset.range k, countCongrFirst m 0 fp n d 0 := by
  refine Finset.sum_subset (Finset.range_mono hk) fun d _ hd ↦ ?_
  rw [Finset.mem_range, not_lt] at hd; exact countCongrFirst_eq_zero_of_length_gt hd

private lemma noMCongrFirstCount_eq_zero_of_lt {m fp n : ℕ} (h : n < fp) :
    noMCongrFirstCount m fp n = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ countCongrFirst_eq_zero_of_lt h

private lemma noMCongrFirstCount_add_mod {m : ℕ} (hm : 1 ≤ m) {fp : ℕ} (hfp : 1 ≤ fp) (n : ℕ) :
    noMCongrFirstCount m (m + fp) (n + m) = noMCongrFirstCount m fp n := by
  rw [noMCongrFirstCount, noMCongrFirstCount_eq_sum_range_of_ge (by omega : n + 1 ≤ n + m + 1)]
  exact Finset.sum_congr rfl fun d _ ↦ countCongrFirst_add_mod 0 n d 0 hm hfp

private lemma sum_noMCongrFirstCount (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ fp ∈ Finset.Icc 1 n, noMCongrFirstCount m fp n = noMCongrCount m n := by
  simp only [noMCongrFirstCount]
  rw [Finset.sum_comm, ← sum_countMCongr_eq_noMCongrCount m n]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [countCongrFirst_eq_zero_of_length_zero, countMCongr_def, countCongr_zero_length,
      show n ≠ 0 by omega]
  · rw [countMCongr_def, sum_countCongrFirst_eq_countCongr m 0 0 hn hd]

private lemma noMCongrFirstCount_rec (m : ℕ) {fp n : ℕ} (hfp : 1 ≤ fp) (hfpn : fp ≤ n) :
    noMCongrFirstCount m fp n +
      ∑ t ∈ (Finset.Icc 1 (n - fp)).filter (fun t ↦ t ≡ fp [MOD m]),
        noMCongrFirstCount m t (n - fp) =
      noMCongrCount m (n - fp) := by
  have hn1 : 1 ≤ n := hfp.trans hfpn
  have hsplit : noMCongrFirstCount m fp n =
      (if n = fp then 1 else 0) +
        ∑ t ∈ (Finset.Icc 1 (n - fp)).filter (fun t ↦ ¬ t ≡ fp [MOD m]),
          noMCongrFirstCount m t (n - fp) := by
    have hsucc : ∑ d ∈ Finset.range (n + 1), countCongrFirst m 0 fp n d 0 =
        countCongrFirst m 0 fp n 1 0 +
          ∑ d ∈ Finset.range (n - 1), countCongrFirst m 0 fp n (d + 2) 0 := by
      rw [Finset.sum_range_succ', countCongrFirst_eq_zero_of_length_zero, add_zero,
        show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ', add_comm]
    rw [noMCongrFirstCount, hsucc, countCongrFirst_one_length]
    simp only [hfp, true_and, and_true]
    congr 1
    have hstep : ∀ d ∈ Finset.range (n - 1), countCongrFirst m 0 fp n (d + 2) 0 =
        ∑ t ∈ (Finset.Icc 1 (n - fp)).filter (fun t ↦ ¬ t ≡ fp [MOD m]),
          countCongrFirst m 0 t (n - fp) (d + 1) 0 := fun d _ ↦ by
      simpa using countCongrFirst_succ_length m 0 0 hfp hfpn (by omega : 1 ≤ d + 1)
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [noMCongrFirstCount_eq_sum_range_of_ge (by omega : n - fp + 1 ≤ n),
      show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega,
      Finset.sum_range_succ', countCongrFirst_eq_zero_of_length_zero, add_zero]
  rw [hsplit, add_assoc, Finset.sum_filter_not_add_sum_filter]
  rcases eq_or_lt_of_le hfpn with rfl | hlt
  · simp [noMCongrCount_zero]
  · rw [ite_eq_right (fun hc ↦ absurd hc hlt.ne'), zero_add, sum_noMCongrFirstCount m (by omega)]

private noncomputable def resSeries (m a : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ i ∈ Finset.range (n + 1), (noMCongrFirstCount m (i * m + a) n : ℝ)

private lemma coeff_resSeries (m a n : ℕ) :
    PowerSeries.coeff n (resSeries m a) =
      ∑ i ∈ Finset.range (n + 1), (noMCongrFirstCount m (i * m + a) n : ℝ) := by
  rw [resSeries, PowerSeries.coeff_mk]

private lemma coeff_resSeries_eq_sum_filter {m a : ℕ} (hm : 1 ≤ m) (ha1 : 1 ≤ a) (ham : a ≤ m)
    (k : ℕ) :
    PowerSeries.coeff k (resSeries m a) =
      ∑ t ∈ (Finset.Icc 1 k).filter (fun t ↦ t ≡ a [MOD m]),
        (noMCongrFirstCount m t k : ℝ) := by
  rw [coeff_resSeries]
  have hfilt : ∑ i ∈ Finset.range (k + 1), (noMCongrFirstCount m (i * m + a) k : ℝ) =
      ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ i * m + a ≤ k),
        (noMCongrFirstCount m (i * m + a) k : ℝ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by
      split_ifs with h
      · rfl
      · simp [noMCongrFirstCount_eq_zero_of_lt (by omega : k < i * m + a)]
  rw [hfilt]
  refine Finset.sum_bij (fun i _ ↦ i * m + a) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro i hi; rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, hi.2⟩, by simp [Nat.ModEq]⟩
  · intro i₁ _ i₂ _ heq; exact mul_right_cancel₀ (by omega) (by omega : i₁ * m = i₂ * m)
  · intro t ht; rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hmod : t % m = a % m := ht.2
    have hat : a ≤ t := by
      by_contra hlt; push Not at hlt
      have ht_mod : t % m = t := Nat.mod_eq_of_lt (lt_of_lt_of_le hlt ham)
      rcases eq_or_lt_of_le ham with rfl | ham'
      · rw [ht_mod, Nat.mod_self] at hmod; omega
      · rw [ht_mod, Nat.mod_eq_of_lt ham'] at hmod; omega
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hat).mp ht.2.symm
    have him : i ≤ m * i := Nat.le_mul_of_pos_left i hm
    have hi_mul : i * m = t - a := by linarith
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩

private lemma one_sub_X_pow_mul_resSeries_coeff {m a : ℕ} (hm : 1 ≤ m) (ha : 1 ≤ a) (n : ℕ) :
    PowerSeries.coeff n ((1 - (PowerSeries.X : ℝ⟦X⟧) ^ m) * resSeries m a) =
      (noMCongrFirstCount m a n : ℝ) := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  split_ifs with hmn
  · rw [coeff_resSeries, coeff_resSeries, show n = (n - m) + m by omega, Finset.sum_range_succ']
    have h0 : (0 : ℕ) * m + a = a := by ring
    have hshift : ∑ i ∈ Finset.range (n - m + m),
        (noMCongrFirstCount m ((i + 1) * m + a) (n - m + m) : ℝ) =
        ∑ i ∈ Finset.range (n - m + 1), (noMCongrFirstCount m (i * m + a) (n - m) : ℝ) := by
      have heq_f : ∀ i, noMCongrFirstCount m ((i + 1) * m + a) (n - m + m) =
          noMCongrFirstCount m (i * m + a) (n - m) := fun i ↦ by
        rw [show (i + 1) * m + a = m + (i * m + a) by ring]
        exact noMCongrFirstCount_add_mod hm (by omega : 1 ≤ i * m + a) (n - m)
      simp_rw [heq_f]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n - m + 1 ≤ n - m + m))]
      intro i _ hi; rw [Finset.mem_range, not_lt] at hi
      have him : i ≤ i * m := Nat.le_mul_of_pos_right i hm
      simp [noMCongrFirstCount_eq_zero_of_lt (by omega : n - m < i * m + a)]
    rw [h0, hshift, Nat.add_sub_cancel]; ring
  · rw [sub_zero, coeff_resSeries, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      have him : m ≤ i * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hi0)
      simp [noMCongrFirstCount_eq_zero_of_lt (by omega : n < i * m + a)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0

private lemma denomFactorReal_mul_resSeries {m a : ℕ} (hm : 1 ≤ m) (ha : a ∈ Finset.Icc 1 m) :
    (denomFactorReal m a : ℝ⟦X⟧) * resSeries m a =
      (PowerSeries.X : ℝ⟦X⟧) ^ a * noMCongrSeries m := by
  have ha1 := (Finset.mem_Icc.mp ha).1; have ham := (Finset.mem_Icc.mp ha).2
  ext n
  have hfac : (denomFactorReal m a : ℝ⟦X⟧) =
      (1 - (PowerSeries.X : ℝ⟦X⟧) ^ m) + (PowerSeries.X : ℝ⟦X⟧) ^ a := by
    simp [denomFactorReal_def]; ring
  rw [hfac, add_mul, map_add, one_sub_X_pow_mul_resSeries_coeff hm ha1 n,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs with han
  · rw [coeff_resSeries_eq_sum_filter hm ha1 ham (n - a), coeff_noMCongrSeries]
    norm_cast; exact noMCongrFirstCount_rec m ha1 han
  · rw [noMCongrFirstCount_eq_zero_of_lt (by omega : n < a)]; norm_num

private lemma one_add_sum_resSeries {m : ℕ} (hm : 1 ≤ m) :
    1 + ∑ a ∈ Finset.Icc 1 m, resSeries m a = noMCongrSeries m := by
  ext n
  rw [map_add, map_sum, PowerSeries.coeff_one, coeff_noMCongrSeries]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte, coeff_resSeries, zero_add, Finset.range_one, Finset.sum_singleton,
      zero_mul, noMCongrCount_zero, Nat.cast_one]
    rw [Finset.sum_eq_zero fun a ha ↦ by
      have := (Finset.mem_Icc.mp ha).1; simp [noMCongrFirstCount_eq_zero_of_lt (by omega : 0 < a)],
      add_zero]
  · simp only [hn.ne', ↓reduceIte, zero_add]
    simp_rw [coeff_resSeries]
    rw [← sum_noMCongrFirstCount m hn]
    have hsplit : ∀ a ∈ Finset.Icc 1 m,
        ∑ i ∈ Finset.range (n + 1), (noMCongrFirstCount m (i * m + a) n : ℝ) =
        ∑ i ∈ Finset.range (n + 1),
          if i * m + a ≤ n then (noMCongrFirstCount m (i * m + a) n : ℝ) else 0 := fun a _ ↦
      Finset.sum_congr rfl fun i _ ↦ by
        split_ifs with h
        · rfl
        · simp [noMCongrFirstCount_eq_zero_of_lt (by omega : n < i * m + a)]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_product']
    norm_cast
    let S : Finset (ℕ × ℕ) := (Finset.Icc 1 m ×ˢ Finset.range (n + 1)).filter
      fun p ↦ p.2 * m + p.1 ≤ n
    have hprod : ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.range (n + 1),
        (if p.2 * m + p.1 ≤ n then noMCongrFirstCount m (p.2 * m + p.1) n else 0) =
        ∑ p ∈ S, noMCongrFirstCount m (p.2 * m + p.1) n := by rw [Finset.sum_filter]
    rw [hprod]
    refine Finset.sum_bij (fun p _ ↦ p.2 * m + p.1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      exact Finset.mem_Icc.mpr ⟨by omega, hp.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp₁ hp₂
      have hm1 : p₁.2 * m = m * p₁.2 := mul_comm _ _
      have hm2 : p₂.2 * m = m * p₂.2 := mul_comm _ _
      have h1 : m * p₁.2 + (p₁.1 - 1) = m * p₂.2 + (p₂.1 - 1) := by omega
      have ha1 : p₁.1 - 1 < m := by omega
      have ha2 : p₂.1 - 1 < m := by omega
      have hdiv := congrArg (· / m) h1; have hmod := congrArg (· % m) h1
      rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt ha1, Nat.div_eq_of_lt ha2,
        add_zero, add_zero] at hdiv
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] at hmod
      ext <;> omega
    · intro fp hfp; rw [Finset.mem_Icc] at hfp
      have hlt := Nat.mod_lt (fp - 1) hm; have hdm := Nat.div_add_mod (fp - 1) m
      have hmul : (fp - 1) / m * m = m * ((fp - 1) / m) := mul_comm _ _
      have hle_n : (fp - 1) / m ≤ fp - 1 := Nat.div_le_self _ _
      refine ⟨((fp - 1) % m + 1, (fp - 1) / m), ?_, by dsimp; omega⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by dsimp; omega⟩

/-- Fundamental rational generating-series identity for `noMCongrSeries m` (`1 ≤ m`):
`noMCongrSeries m * denomPolyReal m = numPolyReal m` in `ℝ⟦X⟧`. -/
theorem noMCongrSeries_mul_denomPolyReal {m : ℕ} (hm : 1 ≤ m) :
    noMCongrSeries m * (denomPolyReal m : ℝ⟦X⟧) = (numPolyReal m : ℝ⟦X⟧) := by
  have hmul : noMCongrSeries m * (numPolyReal m : ℝ⟦X⟧) =
      (numPolyReal m : ℝ⟦X⟧) + noMCongrSeries m * ∑ a ∈ Finset.Icc 1 m,
        (PowerSeries.X : ℝ⟦X⟧) ^ a *
          ∏ b ∈ (Finset.Icc 1 m).erase a, (denomFactorReal m b : ℝ⟦X⟧) := by
    calc noMCongrSeries m * (numPolyReal m : ℝ⟦X⟧)
        = (1 + ∑ a ∈ Finset.Icc 1 m, resSeries m a) * (numPolyReal m : ℝ⟦X⟧) := by
          rw [one_add_sum_resSeries hm]
      _ = (numPolyReal m : ℝ⟦X⟧) +
            ∑ a ∈ Finset.Icc 1 m, resSeries m a * (numPolyReal m : ℝ⟦X⟧) := by
          rw [add_mul, one_mul, Finset.sum_mul]
      _ = (numPolyReal m : ℝ⟦X⟧) +
            ∑ a ∈ Finset.Icc 1 m, noMCongrSeries m * ((PowerSeries.X : ℝ⟦X⟧) ^ a *
              ∏ b ∈ (Finset.Icc 1 m).erase a, (denomFactorReal m b : ℝ⟦X⟧)) := by
          congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hnp : (numPolyReal m : ℝ⟦X⟧) =
              ∏ b ∈ Finset.Icc 1 m, (denomFactorReal m b : ℝ⟦X⟧) := by
            rw [numPolyReal_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]; rfl
          rw [hnp, ← Finset.mul_prod_erase (Finset.Icc 1 m) (fun b ↦ (denomFactorReal m b : ℝ⟦X⟧))
            ha, ← mul_assoc, mul_comm (resSeries m a), denomFactorReal_mul_resSeries hm ha]
          ring
      _ = _ := by rw [Finset.mul_sum]
  have hden : (denomPolyReal m : ℝ⟦X⟧) = (numPolyReal m : ℝ⟦X⟧) - ∑ a ∈ Finset.Icc 1 m,
      (PowerSeries.X : ℝ⟦X⟧) ^ a *
        ∏ b ∈ (Finset.Icc 1 m).erase a, (denomFactorReal m b : ℝ⟦X⟧) := by
    rw [denomPolyReal_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_mul, map_pow, map_prod, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rfl
  rw [hden, mul_sub]; exact sub_eq_of_eq_add hmul

/-- Complexified generating-series identity for `noMCongrSeries m` (`1 ≤ m`). -/
theorem noMCongrSeries_map_mul_denomPoly {m : ℕ} (hm : 1 ≤ m) :
    (noMCongrSeries m).map (algebraMap ℝ ℂ) * (denomPoly m : ℂ⟦X⟧) = (numPoly m : ℂ⟦X⟧) := by
  have h := congrArg (PowerSeries.map (algebraMap ℝ ℂ)) (noMCongrSeries_mul_denomPolyReal hm)
  have hmap : ∀ p : Polynomial ℝ, PowerSeries.map (algebraMap ℝ ℂ) (p : ℝ⟦X⟧) =
      ((p.map (algebraMap ℝ ℂ) : Polynomial ℂ) : ℂ⟦X⟧) := fun p ↦ by ext n; simp
  simpa [map_mul, hmap, map_denomPolyReal, map_numPolyReal] using h

end Papers.arxiv_1307_7390
