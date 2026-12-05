module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather, Suhail Gulzar, "On annulus
   containing all the zeros of a polynomial", arXiv:1312.0135v1, https://arxiv.org/abs/1312.0135.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.BiPeriodicFibonacci
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Annulus Radii for Polynomial Zero Bounds

This module defines the parity remainder `xi`, the active nonzero coefficient index set
`nonzeroCoeffIndices`, and the lower and upper annulus radii used in the Rather--Gulzar polynomial
zero-location theorem together with its Díaz-Barrero and Bidkham et al. specializations and the
uninverted proof-step radius expression. All definitions and API lemmas are proved under standard
Lean axioms.

## Main declarations

* `xi`: parity remainder `k - 2 * (k / 2)`.
* `nonzeroCoeffIndices`: finset of indices `k ∈ [1, P.natDegree]` with `P.coeff k ≠ 0`.
* `annulusUpperTerm`, `annulusUpper`, `annulusLowerTerm`, `annulusLower`: generalized bi-periodic
  Fibonacci annulus radii and individual radial terms.
* `diazBarreroLowerTerm`, `diazBarreroLower`, `diazBarreroUpperTerm`, `diazBarreroUpper`:
  classical Fibonacci annulus radii of Díaz-Barrero.
* `bidkhamLambda`, `bidkhamLower`, `bidkhamUpper`: `t`-Fibonacci annulus radii of Bidkham et al.
* `erratumProofLowerTerm`, `erratumProofLower`: the uninverted lower-radius expression appearing in
  the source paper's proof.
-/

public section

namespace Papers.arxiv_1312_0135

open scoped Polynomial
open LinearRecurrence

/-! ### Parity remainder and active coefficient indices -/

/-- Parity remainder `k - 2 * (k / 2)` for a natural number `k`. -/
def xi (k : ℕ) : ℕ := k - 2 * (k / 2)

/-- Definitional formula for `xi`. -/
theorem xi_def (k : ℕ) : xi k = k - 2 * (k / 2) := by rfl

/-- `xi k` equals `k % 2`. -/
@[simp]
theorem xi_eq_mod (k : ℕ) : xi k = k % 2 := by rw [xi_def]; omega

/-- Evaluation of `xi` at `0`. -/
theorem xi_zero : xi 0 = 0 := by rfl

/-- Evaluation of `xi` at `1`. -/
theorem xi_one : xi 1 = 1 := by rfl

/-- `xi k` is at most `1`. -/
theorem xi_le_one (k : ℕ) : xi k ≤ 1 := by rw [xi_eq_mod]; omega

/-- Complement parity relation `(1 - k % 2) + xi k = 1`. -/
theorem one_sub_mod_add_xi_eq_one (k : ℕ) : (1 - k % 2) + xi k = 1 := by rw [xi_eq_mod]; omega

/-- Decomposition `xi k + 2 * (k / 2) = k`. -/
theorem xi_add_two_mul_div_two (k : ℕ) : xi k + 2 * (k / 2) = k := by rw [xi_def]; omega

/-- Finset of indices `k ∈ Finset.Icc 1 P.natDegree` where `P.coeff k ≠ 0`. -/
noncomputable def nonzeroCoeffIndices (P : ℂ[X]) : Finset ℕ := by
  classical exact (Finset.Icc 1 P.natDegree).filter (fun k ↦ P.coeff k ≠ 0)

/-- Membership characterization for `nonzeroCoeffIndices P`. -/
@[simp]
theorem mem_nonzeroCoeffIndices (P : ℂ[X]) (k : ℕ) :
    k ∈ nonzeroCoeffIndices P ↔ 1 ≤ k ∧ k ≤ P.natDegree ∧ P.coeff k ≠ 0 := by
  classical simp [nonzeroCoeffIndices, Finset.mem_Icc, and_assoc]

/-- For a non-constant complex polynomial, `P.natDegree` belongs to `nonzeroCoeffIndices P`. -/
theorem natDegree_mem_nonzeroCoeffIndices {P : ℂ[X]} (hP : 1 ≤ P.natDegree) :
    P.natDegree ∈ nonzeroCoeffIndices P := by
  rw [mem_nonzeroCoeffIndices]
  exact ⟨hP, le_rfl, Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hP)⟩

/-- For a non-constant complex polynomial, `nonzeroCoeffIndices P` is nonempty. -/
theorem nonzeroCoeffIndices_nonempty {P : ℂ[X]} (hP : 1 ≤ P.natDegree) :
    (nonzeroCoeffIndices P).Nonempty :=
  ⟨P.natDegree, natDegree_mem_nonzeroCoeffIndices hP⟩

/-- When every coefficient of index `k ∈ [1, P.natDegree]` is nonzero, `nonzeroCoeffIndices P`
equals `Finset.Icc 1 P.natDegree`. -/
theorem nonzeroCoeffIndices_eq_Icc {P : ℂ[X]}
    (h : ∀ k ∈ Finset.Icc 1 P.natDegree, P.coeff k ≠ 0) :
    nonzeroCoeffIndices P = Finset.Icc 1 P.natDegree := by
  ext k; simp only [mem_nonzeroCoeffIndices, Finset.mem_Icc]
  exact ⟨fun hk ↦ ⟨hk.1, hk.2.1⟩, fun hk ↦ ⟨hk.1, hk.2, h k (Finset.mem_Icc.mpr hk)⟩⟩

/-! ### Generalized bi-periodic Fibonacci annulus radii -/

/-- The `k`-th upper-radius term in the generalized bi-periodic Fibonacci annulus bound. -/
noncomputable def annulusUpperTerm (a b c : ℝ) (P : ℂ[X]) (k : ℕ) : ℝ :=
  (biPeriodicFib a b c (4 * P.natDegree) /
    ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
      biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) *
    (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖)) ^ ((1 : ℝ) / k)

/-- Definitional formula for `annulusUpperTerm`. -/
theorem annulusUpperTerm_def (a b c : ℝ) (P : ℂ[X]) (k : ℕ) :
    annulusUpperTerm a b c P k =
      (biPeriodicFib a b c (4 * P.natDegree) /
        ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
          biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) *
        (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖)) ^ ((1 : ℝ) / k) := by rfl

/-- The outer radius `r₂` in the generalized bi-periodic Fibonacci annulus bound (`0` when
`P.natDegree = 0`). -/
noncomputable def annulusUpper (a b c : ℝ) (P : ℂ[X]) : ℝ :=
  if h : 1 ≤ P.natDegree then
    ((a * b * c + c ^ 2) / (a * b + 2 * c)) *
      (Finset.Icc 1 P.natDegree).sup' ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
        (annulusUpperTerm a b c P)
  else 0

/-- Definitional formula for `annulusUpper`. -/
theorem annulusUpper_def (a b c : ℝ) (P : ℂ[X]) :
    annulusUpper a b c P = if h : 1 ≤ P.natDegree then ((a * b * c + c ^ 2) / (a * b + 2 * c)) *
      (Finset.Icc 1 P.natDegree).sup' ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
        (annulusUpperTerm a b c P) else 0 := by rfl

/-- Unfolding formula for `annulusUpper` when `1 ≤ P.natDegree`. -/
theorem annulusUpper_eq_of_one_le (a b c : ℝ) {P : ℂ[X]} (h : 1 ≤ P.natDegree) :
    annulusUpper a b c P = ((a * b * c + c ^ 2) / (a * b + 2 * c)) *
      (Finset.Icc 1 P.natDegree).sup' ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
        (annulusUpperTerm a b c P) := by
  rw [annulusUpper_def]; split_ifs; rfl

/-- The `k`-th lower-radius term in the generalized bi-periodic Fibonacci annulus bound. -/
noncomputable def annulusLowerTerm (u v w : ℝ) (P : ℂ[X]) (k : ℕ) : ℝ :=
  (((u * v * w + w ^ 2) ^ P.natDegree * u ^ xi k * (u * v) ^ (k / 2) *
      biPeriodicFib u v w k * (P.natDegree.choose k : ℝ) /
    biPeriodicFib u v w (4 * P.natDegree)) *
    (‖P.coeff 0‖ / ‖P.coeff k‖)) ^ ((1 : ℝ) / k)

/-- Definitional formula for `annulusLowerTerm`. -/
theorem annulusLowerTerm_def (u v w : ℝ) (P : ℂ[X]) (k : ℕ) :
    annulusLowerTerm u v w P k =
      (((u * v * w + w ^ 2) ^ P.natDegree * u ^ xi k * (u * v) ^ (k / 2) *
          biPeriodicFib u v w k * (P.natDegree.choose k : ℝ) /
        biPeriodicFib u v w (4 * P.natDegree)) *
        (‖P.coeff 0‖ / ‖P.coeff k‖)) ^ ((1 : ℝ) / k) := by rfl

/-- The inner radius `r₁` in the generalized bi-periodic Fibonacci annulus bound (`0` when
`P.natDegree = 0`). -/
noncomputable def annulusLower (u v w : ℝ) (P : ℂ[X]) : ℝ :=
  if h : 1 ≤ P.natDegree then
    ((u * v + 2 * w) / (u * v * w + w ^ 2)) *
      (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
        (annulusLowerTerm u v w P)
  else 0

/-- Definitional formula for `annulusLower`. -/
theorem annulusLower_def (u v w : ℝ) (P : ℂ[X]) :
    annulusLower u v w P = if h : 1 ≤ P.natDegree then ((u * v + 2 * w) / (u * v * w + w ^ 2)) *
      (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
        (annulusLowerTerm u v w P) else 0 := by rfl

/-- Unfolding formula for `annulusLower` when `1 ≤ P.natDegree`. -/
theorem annulusLower_eq_of_one_le (u v w : ℝ) {P : ℂ[X]} (h : 1 ≤ P.natDegree) :
    annulusLower u v w P = ((u * v + 2 * w) / (u * v * w + w ^ 2)) *
      (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
        (annulusLowerTerm u v w P) := by
  rw [annulusLower_def]; split_ifs; rfl

/-! ### Classical Fibonacci, t-Fibonacci, and uninverted proof-step radii -/

/-- The `k`-th lower-radius term in the Díaz-Barrero Fibonacci annulus bound. -/
noncomputable def diazBarreroLowerTerm (P : ℂ[X]) (k : ℕ) : ℝ :=
  ((2 ^ P.natDegree * (Nat.fib k : ℝ) * (P.natDegree.choose k : ℝ) /
    (Nat.fib (4 * P.natDegree) : ℝ)) * (‖P.coeff 0‖ / ‖P.coeff k‖)) ^ ((1 : ℝ) / k)

/-- Definitional formula for `diazBarreroLowerTerm`. -/
theorem diazBarreroLowerTerm_def (P : ℂ[X]) (k : ℕ) :
    diazBarreroLowerTerm P k = ((2 ^ P.natDegree * (Nat.fib k : ℝ) * (P.natDegree.choose k : ℝ) /
      (Nat.fib (4 * P.natDegree) : ℝ)) * (‖P.coeff 0‖ / ‖P.coeff k‖)) ^ ((1 : ℝ) / k) := by rfl

/-- The inner radius in the Díaz-Barrero Fibonacci annulus bound. -/
noncomputable def diazBarreroLower (P : ℂ[X]) : ℝ :=
  if h : 1 ≤ P.natDegree then
    (3 / 2 : ℝ) *
      (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h) (diazBarreroLowerTerm P)
  else 0

/-- Definitional formula for `diazBarreroLower`. -/
theorem diazBarreroLower_def (P : ℂ[X]) :
    diazBarreroLower P = if h : 1 ≤ P.natDegree then (3 / 2 : ℝ) *
      (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h) (diazBarreroLowerTerm P)
    else 0 := by rfl

/-- Unfolding formula for `diazBarreroLower` when `1 ≤ P.natDegree`. -/
theorem diazBarreroLower_eq_of_one_le {P : ℂ[X]} (h : 1 ≤ P.natDegree) :
    diazBarreroLower P = (3 / 2 : ℝ) *
      (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
        (diazBarreroLowerTerm P) := by
  rw [diazBarreroLower_def]; split_ifs; rfl

/-- The `k`-th upper-radius term in the Díaz-Barrero Fibonacci annulus bound. -/
noncomputable def diazBarreroUpperTerm (P : ℂ[X]) (k : ℕ) : ℝ :=
  (((Nat.fib (4 * P.natDegree) : ℝ) /
    (2 ^ P.natDegree * (Nat.fib k : ℝ) * (P.natDegree.choose k : ℝ))) *
    (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖)) ^ ((1 : ℝ) / k)

/-- Definitional formula for `diazBarreroUpperTerm`. -/
theorem diazBarreroUpperTerm_def (P : ℂ[X]) (k : ℕ) :
    diazBarreroUpperTerm P k = (((Nat.fib (4 * P.natDegree) : ℝ) /
      (2 ^ P.natDegree * (Nat.fib k : ℝ) * (P.natDegree.choose k : ℝ))) *
      (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖)) ^ ((1 : ℝ) / k) := by rfl

/-- The outer radius in the Díaz-Barrero Fibonacci annulus bound. -/
noncomputable def diazBarreroUpper (P : ℂ[X]) : ℝ :=
  if h : 1 ≤ P.natDegree then
    (2 / 3 : ℝ) *
      (Finset.Icc 1 P.natDegree).sup' ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
        (diazBarreroUpperTerm P)
  else 0

/-- Definitional formula for `diazBarreroUpper`. -/
theorem diazBarreroUpper_def (P : ℂ[X]) :
    diazBarreroUpper P = if h : 1 ≤ P.natDegree then (2 / 3 : ℝ) *
      (Finset.Icc 1 P.natDegree).sup' ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
        (diazBarreroUpperTerm P) else 0 := by rfl

/-- Unfolding formula for `diazBarreroUpper` when `1 ≤ P.natDegree`. -/
theorem diazBarreroUpper_eq_of_one_le {P : ℂ[X]} (h : 1 ≤ P.natDegree) :
    diazBarreroUpper P = (2 / 3 : ℝ) *
      (Finset.Icc 1 P.natDegree).sup' ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
        (diazBarreroUpperTerm P) := by
  rw [diazBarreroUpper_def]; split_ifs; rfl

/-- The weight coefficient `λ_k` in the Bidkham et al. `t`-Fibonacci annulus bound. -/
noncomputable def bidkhamLambda (t : ℝ) (n k : ℕ) : ℝ :=
  ((t ^ 3 + 2 * t) ^ k * (t ^ 2 + 1) ^ n * LinearRecurrence.horadam 0 1 t 1 k *
    (n.choose k : ℝ)) / ((t ^ 2 + 1) ^ k * LinearRecurrence.horadam 0 1 t 1 (4 * n))

/-- Definitional formula for `bidkhamLambda`. -/
theorem bidkhamLambda_def (t : ℝ) (n k : ℕ) :
    bidkhamLambda t n k =
      ((t ^ 3 + 2 * t) ^ k * (t ^ 2 + 1) ^ n * LinearRecurrence.horadam 0 1 t 1 k *
        (n.choose k : ℝ)) / ((t ^ 2 + 1) ^ k * LinearRecurrence.horadam 0 1 t 1 (4 * n)) := by rfl

/-- The inner radius in the Bidkham et al. `t`-Fibonacci annulus bound. -/
noncomputable def bidkhamLower (t : ℝ) (P : ℂ[X]) : ℝ :=
  if h : 1 ≤ P.natDegree then
    (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
      (fun k ↦ (bidkhamLambda t P.natDegree k * (‖P.coeff 0‖ / ‖P.coeff k‖)) ^ ((1 : ℝ) / k))
  else 0

/-- Definitional formula for `bidkhamLower`. -/
theorem bidkhamLower_def (t : ℝ) (P : ℂ[X]) :
    bidkhamLower t P = if h : 1 ≤ P.natDegree then
      (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
        (fun k ↦ (bidkhamLambda t P.natDegree k * (‖P.coeff 0‖ / ‖P.coeff k‖)) ^ ((1 : ℝ) / k))
    else 0 := by rfl

/-- Unfolding formula for `bidkhamLower` when `1 ≤ P.natDegree`. -/
theorem bidkhamLower_eq_of_one_le (t : ℝ) {P : ℂ[X]} (h : 1 ≤ P.natDegree) :
    bidkhamLower t P = (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
      (fun k ↦ (bidkhamLambda t P.natDegree k * (‖P.coeff 0‖ / ‖P.coeff k‖)) ^ ((1 : ℝ) / k)) := by
  rw [bidkhamLower_def]; split_ifs; rfl

/-- The outer radius in the Bidkham et al. `t`-Fibonacci annulus bound. -/
noncomputable def bidkhamUpper (t : ℝ) (P : ℂ[X]) : ℝ :=
  if h : 1 ≤ P.natDegree then
    (Finset.Icc 1 P.natDegree).sup' ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
      (fun k ↦ ((1 / bidkhamLambda t P.natDegree k) *
        (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖)) ^ ((1 : ℝ) / k))
  else 0

/-- Definitional formula for `bidkhamUpper`. -/
theorem bidkhamUpper_def (t : ℝ) (P : ℂ[X]) :
    bidkhamUpper t P = if h : 1 ≤ P.natDegree then
      (Finset.Icc 1 P.natDegree).sup' ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩
        (fun k ↦ ((1 / bidkhamLambda t P.natDegree k) *
          (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖)) ^ ((1 : ℝ) / k)) else 0 := by rfl

/-- Unfolding formula for `bidkhamUpper` when `1 ≤ P.natDegree`. -/
theorem bidkhamUpper_eq_of_one_le (t : ℝ) {P : ℂ[X]} (h : 1 ≤ P.natDegree) :
    bidkhamUpper t P = (Finset.Icc 1 P.natDegree).sup'
      ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩ (fun k ↦ ((1 / bidkhamLambda t P.natDegree k) *
        (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖)) ^ ((1 : ℝ) / k)) := by
  rw [bidkhamUpper_def]; split_ifs; rfl

/-- The `k`-th term of the uninverted lower-bound expression appearing in the source proof. -/
noncomputable def erratumProofLowerTerm (u v w : ℝ) (P : ℂ[X]) (k : ℕ) : ℝ :=
  (((u * v + w) ^ k * w ^ k * biPeriodicFib u v w (4 * P.natDegree) /
    ((u * v + w) ^ P.natDegree * (u * v + 2 * w) ^ k * u ^ xi k * (u * v) ^ (k / 2) *
      w ^ P.natDegree * biPeriodicFib u v w k *
      (P.natDegree.choose k : ℝ))) * (‖P.coeff 0‖ / ‖P.coeff k‖)) ^ ((1 : ℝ) / k)

/-- Definitional formula for `erratumProofLowerTerm`. -/
theorem erratumProofLowerTerm_def (u v w : ℝ) (P : ℂ[X]) (k : ℕ) :
    erratumProofLowerTerm u v w P k =
      (((u * v + w) ^ k * w ^ k * biPeriodicFib u v w (4 * P.natDegree) /
        ((u * v + w) ^ P.natDegree * (u * v + 2 * w) ^ k * u ^ xi k * (u * v) ^ (k / 2) *
          w ^ P.natDegree * biPeriodicFib u v w k *
          (P.natDegree.choose k : ℝ))) * (‖P.coeff 0‖ / ‖P.coeff k‖)) ^ ((1 : ℝ) / k) := by rfl

/-- The uninverted lower-bound radius expression appearing in the source proof. -/
noncomputable def erratumProofLower (u v w : ℝ) (P : ℂ[X]) : ℝ :=
  if h : 1 ≤ P.natDegree then
    (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
      (erratumProofLowerTerm u v w P)
  else 0

/-- Definitional formula for `erratumProofLower`. -/
theorem erratumProofLower_def (u v w : ℝ) (P : ℂ[X]) :
    erratumProofLower u v w P = if h : 1 ≤ P.natDegree then
      (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
        (erratumProofLowerTerm u v w P) else 0 := by rfl

/-- Unfolding formula for `erratumProofLower` when `1 ≤ P.natDegree`. -/
theorem erratumProofLower_eq_of_one_le (u v w : ℝ) {P : ℂ[X]} (h : 1 ≤ P.natDegree) :
    erratumProofLower u v w P = (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
      (erratumProofLowerTerm u v w P) := by
  rw [erratumProofLower_def]; split_ifs; rfl

/-! ### Nonnegativity, positivity, vanishing, and bound lemmas -/

/-- Nonnegativity of `annulusUpperTerm` for nonnegative parameters. -/
theorem annulusUpperTerm_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (P : ℂ[X]) (k : ℕ) : 0 ≤ annulusUpperTerm a b c P k := by
  rw [annulusUpperTerm_def]
  have h1 := biPeriodicFib_nonneg ha hb hc (4 * P.natDegree)
  have h2 := biPeriodicFib_nonneg ha hb hc k
  exact Real.rpow_nonneg (by positivity) _

/-- Strict positivity of `annulusUpperTerm` when parameters are positive, `1 ≤ k ≤ P.natDegree`,
and `P.coeff (P.natDegree - k) ≠ 0`. -/
theorem annulusUpperTerm_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {P : ℂ[X]} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ P.natDegree)
    (hcoeff : P.coeff (P.natDegree - k) ≠ 0) : 0 < annulusUpperTerm a b c P k := by
  rw [annulusUpperTerm_def]
  have hP1 : 1 ≤ P.natDegree := hk1.trans hkn
  have hlead : 0 < ‖P.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr (fun h ↦ by simp [h] at hP1))
  have hck : 0 < ‖P.coeff (P.natDegree - k)‖ := norm_pos_iff.mpr hcoeff
  have hfib4 := biPeriodicFib_pos ha hb hc.le (n := 4 * P.natDegree) (by omega)
  have hfibk := biPeriodicFib_pos ha hb hc.le hk1
  have hch : (0 : ℝ) < (P.natDegree.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  exact Real.rpow_pos_of_pos (by positivity) _

/-- `annulusUpperTerm` vanishes when `1 ≤ k` and `P.coeff (P.natDegree - k) = 0`. -/
theorem annulusUpperTerm_eq_zero_of_coeff_eq_zero (a b c : ℝ) {P : ℂ[X]} {k : ℕ} (hk : 1 ≤ k)
    (hcoeff : P.coeff (P.natDegree - k) = 0) : annulusUpperTerm a b c P k = 0 := by
  rw [annulusUpperTerm_def, hcoeff, norm_zero, zero_div, mul_zero]
  exact Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))

/-- Raising `annulusUpperTerm a b c P k` to the `k`-th power cancels the `1 / k` exponent. -/
theorem annulusUpperTerm_pow {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (P : ℂ[X]) {k : ℕ} (hk : 1 ≤ k) :
    annulusUpperTerm a b c P k ^ k =
      biPeriodicFib a b c (4 * P.natDegree) /
        ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
          biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) *
        (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖) := by
  rw [annulusUpperTerm_def]
  have h1 := biPeriodicFib_nonneg ha hb hc (4 * P.natDegree)
  have h2 := biPeriodicFib_nonneg ha hb hc k
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk0, Real.rpow_one]

/-- Nonnegativity of `annulusUpper` for nonnegative parameters. -/
theorem annulusUpper_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (P : ℂ[X]) :
    0 ≤ annulusUpper a b c P := by
  rw [annulusUpper_def]
  split_ifs with h
  · have hsup : 0 ≤ (Finset.Icc 1 P.natDegree).sup'
        ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩ (annulusUpperTerm a b c P) :=
      (annulusUpperTerm_nonneg ha hb hc P P.natDegree).trans
        (Finset.le_sup' (annulusUpperTerm a b c P) (Finset.mem_Icc.mpr ⟨h, le_rfl⟩))
    exact mul_nonneg (by positivity) hsup
  · exact le_rfl

/-- Strict positivity of `annulusUpper` when `1 ≤ P.natDegree`, parameters are positive, and
some lower-degree coefficient of `P` is nonzero. -/
theorem annulusUpper_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {P : ℂ[X]} (hP : 1 ≤ P.natDegree) (hj : ∃ j < P.natDegree, P.coeff j ≠ 0) :
    0 < annulusUpper a b c P := by
  rcases hj with ⟨j, hjlt, hjne⟩
  rw [annulusUpper_eq_of_one_le a b c hP]
  have hcoeff : P.coeff (P.natDegree - (P.natDegree - j)) ≠ 0 := by
    rwa [Nat.sub_sub_self hjlt.le]
  have hterm := annulusUpperTerm_pos ha hb hc (k := P.natDegree - j) (by omega)
    (Nat.sub_le _ _) hcoeff
  have hsup : 0 < (Finset.Icc 1 P.natDegree).sup'
      ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hP, le_rfl⟩⟩ (annulusUpperTerm a b c P) :=
    lt_of_lt_of_le hterm (Finset.le_sup' (annulusUpperTerm a b c P)
      (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩))
  exact mul_pos (by positivity) hsup

/-- `annulusUpper` vanishes when all coefficients of degree strictly below `P.natDegree` are `0`. -/
theorem annulusUpper_eq_zero_of_forall_coeff_zero (a b c : ℝ) {P : ℂ[X]}
    (h : ∀ j < P.natDegree, P.coeff j = 0) : annulusUpper a b c P = 0 := by
  rw [annulusUpper_def]
  split_ifs with hP
  · have hzero : ∀ k ∈ Finset.Icc 1 P.natDegree, annulusUpperTerm a b c P k = 0 := fun k hk ↦
      annulusUpperTerm_eq_zero_of_coeff_eq_zero a b c (Finset.mem_Icc.mp hk).1 (h _ (by
        have := (Finset.mem_Icc.mp hk).1; omega))
    have hsup : (Finset.Icc 1 P.natDegree).sup'
        ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hP, le_rfl⟩⟩ (annulusUpperTerm a b c P) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ (hzero k hk).le) ?_
      have hm : P.natDegree ∈ Finset.Icc 1 P.natDegree := Finset.mem_Icc.mpr ⟨hP, le_rfl⟩
      exact (hzero P.natDegree hm).symm.le.trans (Finset.le_sup' (annulusUpperTerm a b c P) hm)
    rw [hsup, mul_zero]
  · rfl

/-- Termwise upper bound for `((a * b * c + c ^ 2) / (a * b + 2 * c)) * annulusUpperTerm a b c P k`
by `annulusUpper a b c P` when `1 ≤ k ≤ P.natDegree` and `0 ≤ a, b, c`. -/
theorem mul_annulusUpperTerm_le_annulusUpper {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {P : ℂ[X]} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ P.natDegree) :
    ((a * b * c + c ^ 2) / (a * b + 2 * c)) * annulusUpperTerm a b c P k ≤
      annulusUpper a b c P := by
  rw [annulusUpper_eq_of_one_le a b c (hk1.trans hkn)]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (annulusUpperTerm a b c P) (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)) (by positivity)

/-- Upper bound for `annulusUpperTerm a b c P k` in terms of `annulusUpper a b c P`. -/
theorem annulusUpperTerm_le_mul_annulusUpper {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {P : ℂ[X]} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ P.natDegree) :
    annulusUpperTerm a b c P k ≤
      ((a * b + 2 * c) / (a * b * c + c ^ 2)) * annulusUpper a b c P := by
  have hmul := mul_annulusUpperTerm_le_annulusUpper ha.le hb.le hc.le hk1 hkn
  have hc1 : 0 < a * b * c + c ^ 2 := by positivity
  have hc2 : 0 < a * b + 2 * c := by positivity
  calc
    annulusUpperTerm a b c P k
      = ((a * b + 2 * c) / (a * b * c + c ^ 2)) *
          (((a * b * c + c ^ 2) / (a * b + 2 * c)) * annulusUpperTerm a b c P k) := by
          field_simp
    _ ≤ ((a * b + 2 * c) / (a * b * c + c ^ 2)) * annulusUpper a b c P :=
          mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Nonnegativity of `annulusLowerTerm` for nonnegative parameters. -/
theorem annulusLowerTerm_nonneg {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (P : ℂ[X]) (k : ℕ) : 0 ≤ annulusLowerTerm u v w P k := by
  rw [annulusLowerTerm_def]
  have h1 := biPeriodicFib_nonneg hu hv hw k
  have h2 := biPeriodicFib_nonneg hu hv hw (4 * P.natDegree)
  exact Real.rpow_nonneg (by positivity) _

/-- Strict positivity of `annulusLowerTerm` when parameters are positive, `P.coeff 0 ≠ 0`, and
`k ∈ nonzeroCoeffIndices P`. -/
theorem annulusLowerTerm_pos {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) {k : ℕ} (hk : k ∈ nonzeroCoeffIndices P) :
    0 < annulusLowerTerm u v w P k := by
  rw [mem_nonzeroCoeffIndices] at hk
  rw [annulusLowerTerm_def]
  have hc0 : 0 < ‖P.coeff 0‖ := norm_pos_iff.mpr h0
  have hck : 0 < ‖P.coeff k‖ := norm_pos_iff.mpr hk.2.2
  have hfibk := biPeriodicFib_pos hu hv hw.le hk.1
  have hfib4 := biPeriodicFib_pos hu hv hw.le (n := 4 * P.natDegree) (by
    have := hk.1; have := hk.2.1; omega)
  have hch : (0 : ℝ) < (P.natDegree.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk.2.1)
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Raising `annulusLowerTerm u v w P k` to the `k`-th power cancels the `1 / k` exponent. -/
theorem annulusLowerTerm_pow {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (P : ℂ[X]) {k : ℕ} (hk : 1 ≤ k) :
    annulusLowerTerm u v w P k ^ k =
      ((u * v * w + w ^ 2) ^ P.natDegree * u ^ xi k * (u * v) ^ (k / 2) *
          biPeriodicFib u v w k * (P.natDegree.choose k : ℝ) /
        biPeriodicFib u v w (4 * P.natDegree)) *
        (‖P.coeff 0‖ / ‖P.coeff k‖) := by
  rw [annulusLowerTerm_def]
  have h1 := biPeriodicFib_nonneg hu hv hw k
  have h2 := biPeriodicFib_nonneg hu hv hw (4 * P.natDegree)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hk0, Real.rpow_one]

/-- Nonnegativity of `annulusLower` for nonnegative parameters. -/
theorem annulusLower_nonneg {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (P : ℂ[X]) :
    0 ≤ annulusLower u v w P := by
  rw [annulusLower_def]
  split_ifs with h
  · have hinf : 0 ≤ (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
        (annulusLowerTerm u v w P) :=
      Finset.le_inf' _ _ fun k _ ↦ annulusLowerTerm_nonneg hu hv hw P k
    exact mul_nonneg (by positivity) hinf
  · exact le_rfl

/-- `annulusLower` vanishes when `P.coeff 0 = 0`. -/
theorem annulusLower_coeff_zero (u v w : ℝ) {P : ℂ[X]} (h0 : P.coeff 0 = 0) :
    annulusLower u v w P = 0 := by
  rw [annulusLower_def]
  split_ifs with h
  · have hzero : ∀ k ∈ nonzeroCoeffIndices P, annulusLowerTerm u v w P k = 0 := by
      intro k hk
      rw [mem_nonzeroCoeffIndices] at hk
      rw [annulusLowerTerm_def, h0, norm_zero, zero_div, mul_zero]
      exact Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    have hinf : (nonzeroCoeffIndices P).inf' (nonzeroCoeffIndices_nonempty h)
        (annulusLowerTerm u v w P) = 0 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun k hk ↦ (hzero k hk).ge)
      have hm := natDegree_mem_nonzeroCoeffIndices h
      exact (Finset.inf'_le (annulusLowerTerm u v w P) hm).trans (hzero P.natDegree hm).le
    rw [hinf, mul_zero]
  · rfl

/-- Strict positivity of `annulusLower` when `1 ≤ P.natDegree`, `P.coeff 0 ≠ 0`, and `0 < u, v, w`.
-/
theorem annulusLower_pos {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    {P : ℂ[X]} (hP : 1 ≤ P.natDegree) (h0 : P.coeff 0 ≠ 0) :
    0 < annulusLower u v w P := by
  rw [annulusLower_eq_of_one_le u v w hP]
  have hinf := (Finset.lt_inf'_iff (nonzeroCoeffIndices_nonempty hP)).mpr
    fun k hk ↦ annulusLowerTerm_pos hu hv hw h0 hk
  exact mul_pos (by positivity) hinf

/-- Upper bound for `annulusLower u v w P` in terms of `annulusLowerTerm u v w P k` when
`k ∈ nonzeroCoeffIndices P` and `0 ≤ u, v, w`. -/
theorem annulusLower_le_mul_annulusLowerTerm {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {P : ℂ[X]} {k : ℕ} (hk : k ∈ nonzeroCoeffIndices P) :
    annulusLower u v w P ≤
      ((u * v + 2 * w) / (u * v * w + w ^ 2)) * annulusLowerTerm u v w P k := by
  have hk' := (mem_nonzeroCoeffIndices P k).mp hk
  rw [annulusLower_eq_of_one_le u v w (hk'.1.trans hk'.2.1)]
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hk) (by positivity)

/-- Upper bound for `erratumProofLower u v w P` in terms of `erratumProofLowerTerm u v w P k`
when `k ∈ nonzeroCoeffIndices P`. -/
theorem erratumProofLower_le_erratumProofLowerTerm (u v w : ℝ) {P : ℂ[X]} {k : ℕ}
    (hk : k ∈ nonzeroCoeffIndices P) :
    erratumProofLower u v w P ≤ erratumProofLowerTerm u v w P k := by
  have hk' := (mem_nonzeroCoeffIndices P k).mp hk
  rw [erratumProofLower_eq_of_one_le u v w (hk'.1.trans hk'.2.1)]
  exact Finset.inf'_le _ hk

/-! ### Specializations to Díaz-Barrero and Bidkham et al. -/

private lemma mul_rpow_one_div {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    c * x ^ ((1 : ℝ) / k) = (c ^ k * x) ^ ((1 : ℝ) / k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc1 : c = (c ^ k) ^ ((1 : ℝ) / k) := by
    rw [← Real.rpow_natCast c k, ← Real.rpow_mul hc, mul_one_div_cancel hk0, Real.rpow_one]
  conv_lhs => rw [hc1]
  rw [← Real.mul_rpow (pow_nonneg hc k) hx]

private lemma mul_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (f : ι → ℝ) : c * s.inf' hs f = s.inf' hs (fun k ↦ c * f k) := by
  refine le_antisymm (Finset.le_inf' _ _ fun k hk ↦
    mul_le_mul_of_nonneg_left (Finset.inf'_le f hk) hc) ?_
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · obtain ⟨k, hk⟩ := hs
    simpa using Finset.inf'_le (fun k ↦ (0 : ℝ) * f k) hk
  · rw [← div_le_iff₀' hcpos]
    exact Finset.le_inf' _ _ fun k hk ↦
      (div_le_iff₀' hcpos).mpr (Finset.inf'_le (fun j ↦ c * f j) hk)

private lemma mul_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c)
    (f : ι → ℝ) : c * s.sup' hs f = s.sup' hs (fun k ↦ c * f k) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun k hk ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' f hk) hc)
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · obtain ⟨k, hk⟩ := hs
    simpa using Finset.le_sup' (fun k ↦ (0 : ℝ) * f k) hk
  · rw [← le_div_iff₀' hcpos]
    exact Finset.sup'_le _ _ fun k hk ↦
      (le_div_iff₀' hcpos).mpr (Finset.le_sup' (fun j ↦ c * f j) hk)

/-- Specialization of `annulusLower` at `(1, 1, 1)` to `diazBarreroLower`. -/
theorem annulusLower_one_one_one (P : ℂ[X]) :
    annulusLower 1 1 1 P = diazBarreroLower P := by
  rw [annulusLower_def, diazBarreroLower_def]
  split_ifs with h
  · have hpre : ((1 : ℝ) * 1 + 2 * 1) / ((1 : ℝ) * 1 * 1 + 1 ^ 2) = 3 / 2 := by norm_num
    rw [hpre]
    congr 1
    refine Finset.inf'_congr _ rfl fun k _ ↦ ?_
    rw [annulusLowerTerm_def, diazBarreroLowerTerm_def]
    simp [biPeriodicFib_one_one_one_eq_fib]
    norm_num
  · rfl

/-- Specialization of `annulusUpper` at `(1, 1, 1)` to `diazBarreroUpper`. -/
theorem annulusUpper_one_one_one (P : ℂ[X]) :
    annulusUpper 1 1 1 P = diazBarreroUpper P := by
  rw [annulusUpper_def, diazBarreroUpper_def]
  split_ifs with h
  · have hpre : ((1 : ℝ) * 1 * 1 + 1 ^ 2) / ((1 : ℝ) * 1 + 2 * 1) = 2 / 3 := by norm_num
    rw [hpre]
    congr 1
    refine Finset.sup'_congr _ rfl fun k _ ↦ ?_
    rw [annulusUpperTerm_def, diazBarreroUpperTerm_def]
    simp [biPeriodicFib_one_one_one_eq_fib]
    norm_num
  · rfl

private lemma bidkham_base_eq (t : ℝ) (n k : ℕ) :
    ((t ^ 2 + 2) / (t ^ 2 + 1)) ^ k *
      (((t * t * 1 + 1 ^ 2) ^ n * t ^ xi k * (t * t) ^ (k / 2) *
          biPeriodicFib t t 1 k * (n.choose k : ℝ)) /
        biPeriodicFib t t 1 (4 * n)) =
      bidkhamLambda t n k := by
  rw [bidkhamLambda_def, biPeriodicFib_eq_horadam_self,
    biPeriodicFib_eq_horadam_self]
  have hpow : t ^ xi k * (t * t) ^ (k / 2) = t ^ k := by
    calc
      t ^ xi k * (t * t) ^ (k / 2) = t ^ xi k * t ^ (2 * (k / 2)) := by rw [← sq, ← pow_mul]
      _ = t ^ (xi k + 2 * (k / 2)) := by rw [← pow_add]
      _ = t ^ k := by rw [xi_add_two_mul_div_two]
  have hmul : (t ^ 2 + 2) ^ k * t ^ k = (t ^ 3 + 2 * t) ^ k := by rw [← mul_pow]; ring_nf
  rw [mul_assoc _ (t ^ xi k), hpow, div_pow]
  calc
    (t ^ 2 + 2) ^ k / (t ^ 2 + 1) ^ k *
        ((t * t * 1 + 1 ^ 2) ^ n * t ^ k * LinearRecurrence.horadam 0 1 t 1 k *
          (n.choose k : ℝ) / LinearRecurrence.horadam 0 1 t 1 (4 * n))
      = ((t ^ 2 + 2) ^ k * t ^ k * (t ^ 2 + 1) ^ n * LinearRecurrence.horadam 0 1 t 1 k *
          (n.choose k : ℝ)) /
          ((t ^ 2 + 1) ^ k * LinearRecurrence.horadam 0 1 t 1 (4 * n)) := by ring
    _ = ((t ^ 3 + 2 * t) ^ k * (t ^ 2 + 1) ^ n * LinearRecurrence.horadam 0 1 t 1 k *
          (n.choose k : ℝ)) /
          ((t ^ 2 + 1) ^ k * LinearRecurrence.horadam 0 1 t 1 (4 * n)) := by rw [hmul]

/-- Specialization of `annulusLower` at `(t, t, 1)` to `bidkhamLower t` for `0 < t`. -/
theorem annulusLower_self_one {t : ℝ} (ht : 0 < t) (P : ℂ[X]) :
    annulusLower t t 1 P = bidkhamLower t P := by
  rw [annulusLower_def, bidkhamLower_def]
  split_ifs with h
  · have hpre : (t * t + 2 * 1) / (t * t * 1 + 1 ^ 2) = (t ^ 2 + 2) / (t ^ 2 + 1) := by ring
    rw [hpre, mul_inf' _ (nonzeroCoeffIndices_nonempty h) (by positivity)]
    refine Finset.inf'_congr _ rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_nonzeroCoeffIndices P k).mp hk |>.1
    have hfib1 := biPeriodicFib_nonneg ht.le ht.le zero_le_one k
    have hfib4 := biPeriodicFib_nonneg ht.le ht.le zero_le_one (4 * P.natDegree)
    rw [annulusLowerTerm_def, mul_rpow_one_div (by positivity) (by positivity) hk1, ← mul_assoc,
      bidkham_base_eq]
  · rfl

/-- Specialization of `annulusUpper` at `(t, t, 1)` to `bidkhamUpper t` for `0 < t`. -/
theorem annulusUpper_self_one {t : ℝ} (ht : 0 < t) (P : ℂ[X]) :
    annulusUpper t t 1 P = bidkhamUpper t P := by
  rw [annulusUpper_def, bidkhamUpper_def]
  split_ifs with h
  · have hpre : (t * t * 1 + 1 ^ 2) / (t * t + 2 * 1) = (t ^ 2 + 1) / (t ^ 2 + 2) := by ring
    rw [hpre, mul_sup' _ ⟨P.natDegree, Finset.mem_Icc.mpr ⟨h, le_rfl⟩⟩ (by positivity)]
    refine Finset.sup'_congr _ rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ P.natDegree := (Finset.mem_Icc.mp hk).2
    have hfib1 := biPeriodicFib_pos ht ht zero_le_one hk1
    have hfib4 := biPeriodicFib_pos ht ht zero_le_one (n := 4 * P.natDegree)
      (by omega)
    have hch : (0 : ℝ) < (P.natDegree.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hinv : ((t ^ 2 + 1) / (t ^ 2 + 2)) ^ k *
        (biPeriodicFib t t 1 (4 * P.natDegree) /
          ((t * t * 1 + 1 ^ 2) ^ P.natDegree * t ^ xi k * (t * t) ^ (k / 2) *
            biPeriodicFib t t 1 k * (P.natDegree.choose k : ℝ))) =
        1 / bidkhamLambda t P.natDegree k := by
      rw [← bidkham_base_eq t P.natDegree k]
      field_simp
      rw [← mul_pow, show ((t ^ 2 + 1) / (t ^ 2 + 2)) * ((t ^ 2 + 2) / (t ^ 2 + 1)) = 1 by
        field_simp, one_pow]
    rw [annulusUpperTerm_def, mul_rpow_one_div (by positivity) (by positivity) hk1, ← mul_assoc,
      hinv]
  · rfl

/-! ### Reciprocal relation with the reversed polynomial -/

private lemma reverse_natDegree_eq_of_coeff_zero_ne {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) :
    P.reverse.natDegree = P.natDegree := by
  rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0), tsub_zero]

private lemma reverse_leadingCoeff_eq_coeff_zero {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) :
    P.reverse.leadingCoeff = P.coeff 0 := by
  rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff_eq_coeff_zero h0]

private lemma reverse_coeff_sub_eq {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) {k : ℕ}
    (hk : k ≤ P.natDegree) : P.reverse.coeff (P.reverse.natDegree - k) = P.coeff k := by
  rw [reverse_natDegree_eq_of_coeff_zero_ne h0, Polynomial.coeff_reverse,
    Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hk]

/-- When `1 ≤ P.natDegree`, `P.coeff 0 ≠ 0`, and `0 < u, v, w`, the upper radius of the reversed
polynomial `P.reverse` is strictly positive. -/
theorem annulusUpper_reverse_pos {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    {P : ℂ[X]} (hP : 1 ≤ P.natDegree) (h0 : P.coeff 0 ≠ 0) :
    0 < annulusUpper u v w P.reverse := by
  have hdeg : 1 ≤ P.reverse.natDegree := by rwa [reverse_natDegree_eq_of_coeff_zero_ne h0]
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP
  have hcoeff0 : P.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  exact annulusUpper_pos hu hv hw hdeg ⟨0, hdeg, hcoeff0⟩

private lemma annulusLowerTerm_eq_inv_annulusUpperTerm_reverse {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    {k : ℕ} (hk : k ∈ nonzeroCoeffIndices P) :
    annulusLowerTerm u v w P k = (annulusUpperTerm u v w P.reverse k)⁻¹ := by
  have hk' := (mem_nonzeroCoeffIndices P k).mp hk
  have hdeg : P.reverse.natDegree = P.natDegree := reverse_natDegree_eq_of_coeff_zero_ne h0
  have hlead : P.reverse.leadingCoeff = P.coeff 0 := reverse_leadingCoeff_eq_coeff_zero h0
  have hcoeff : P.reverse.coeff (P.reverse.natDegree - k) = P.coeff k :=
    reverse_coeff_sub_eq h0 hk'.2.1
  have hfibk := biPeriodicFib_pos hu hv hw.le hk'.1
  have hfib4 := biPeriodicFib_pos hu hv hw.le (n := 4 * P.natDegree) (by
    have := hk'.1; have := hk'.2.1; omega)
  have hch : (0 : ℝ) < (P.natDegree.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk'.2.1)
  have hc0 : 0 < ‖P.coeff 0‖ := norm_pos_iff.mpr h0
  have hck : 0 < ‖P.coeff k‖ := norm_pos_iff.mpr hk'.2.2
  rw [annulusLowerTerm_def, annulusUpperTerm_def, hcoeff, hdeg, hlead, ← Real.inv_rpow (by
    positivity)]
  congr 1; field_simp

/-- Reciprocal identity relating the inner radius of `P` to the outer radius of `P.reverse`:
when `1 ≤ P.natDegree`, `P.coeff 0 ≠ 0`, and `0 < u, v, w`, we have
`annulusLower u v w P = (annulusUpper u v w P.reverse)⁻¹`. -/
theorem annulusLower_eq_inv_annulusUpper_reverse {u v w : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hw : 0 < w) {P : ℂ[X]} (hP : 1 ≤ P.natDegree) (h0 : P.coeff 0 ≠ 0) :
    annulusLower u v w P = (annulusUpper u v w P.reverse)⁻¹ := by
  have hdeg : P.reverse.natDegree = P.natDegree := reverse_natDegree_eq_of_coeff_zero_ne h0
  have hP' : 1 ≤ P.reverse.natDegree := by rwa [hdeg]
  have hneS : (Finset.Icc 1 P.natDegree).Nonempty := ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hP, le_rfl⟩⟩
  have hneT : (nonzeroCoeffIndices P).Nonempty := nonzeroCoeffIndices_nonempty hP
  have hTsub : nonzeroCoeffIndices P ⊆ Finset.Icc 1 P.natDegree := fun k hk ↦
    Finset.mem_Icc.mpr ⟨((mem_nonzeroCoeffIndices P k).mp hk).1,
      ((mem_nonzeroCoeffIndices P k).mp hk).2.1⟩
  let f : ℕ → ℝ := annulusUpperTerm u v w P.reverse
  have hfpos : ∀ k ∈ nonzeroCoeffIndices P, 0 < f k := by
    intro k hk
    have hk' := (mem_nonzeroCoeffIndices P k).mp hk
    have hcoeff : P.reverse.coeff (P.reverse.natDegree - k) ≠ 0 := by
      rw [reverse_coeff_sub_eq h0 hk'.2.1]; exact hk'.2.2
    exact annulusUpperTerm_pos hu hv hw hk'.1 (hdeg.symm ▸ hk'.2.1) hcoeff
  have hfzero : ∀ k ∈ Finset.Icc 1 P.natDegree, k ∉ nonzeroCoeffIndices P → f k = 0 := by
    intro k hk hkn
    have hk' := Finset.mem_Icc.mp hk
    have hck0 : P.coeff k = 0 := by
      by_contra hne; exact hkn ((mem_nonzeroCoeffIndices P k).mpr ⟨hk'.1, hk'.2, hne⟩)
    exact annulusUpperTerm_eq_zero_of_coeff_eq_zero u v w hk'.1
      (by rw [reverse_coeff_sub_eq h0 hk'.2, hck0])
  have hsup_eq : (Finset.Icc 1 P.natDegree).sup' hneS f = (nonzeroCoeffIndices P).sup' hneT f := by
    refine le_antisymm ?_ (Finset.sup'_mono f hTsub hneT)
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    by_cases hkT : k ∈ nonzeroCoeffIndices P
    · exact Finset.le_sup' f hkT
    · rw [hfzero k hk hkT]
      obtain ⟨j, hj⟩ := hneT
      exact (hfpos j hj).le.trans (Finset.le_sup' f hj)
  have hsup_pos : 0 < (nonzeroCoeffIndices P).sup' hneT f := by
    obtain ⟨j, hj⟩ := hneT
    exact lt_of_lt_of_le (hfpos j hj) (Finset.le_sup' f hj)
  have hinf_pos : 0 < (nonzeroCoeffIndices P).inf' hneT (fun k ↦ (f k)⁻¹) :=
    (Finset.lt_inf'_iff _).mpr fun k hk ↦ inv_pos.mpr (hfpos k hk)
  have hdual : (nonzeroCoeffIndices P).inf' hneT (fun k ↦ (f k)⁻¹) =
      ((nonzeroCoeffIndices P).sup' hneT f)⁻¹ := by
    refine le_antisymm ?_ ?_
    · rw [le_inv_comm₀ hinf_pos hsup_pos]
      exact Finset.sup'_le _ _ fun k hk ↦
        (le_inv_comm₀ hinf_pos (hfpos k hk)).mp (Finset.inf'_le (fun k ↦ (f k)⁻¹) hk)
    · exact Finset.le_inf' _ _ fun k hk ↦
        (inv_le_inv₀ hsup_pos (hfpos k hk)).mpr (Finset.le_sup' f hk)
  have hinf_eq : (nonzeroCoeffIndices P).inf' hneT (annulusLowerTerm u v w P) =
      (nonzeroCoeffIndices P).inf' hneT (fun k ↦ (f k)⁻¹) :=
    Finset.inf'_congr _ rfl fun k hk ↦
      annulusLowerTerm_eq_inv_annulusUpperTerm_reverse hu hv hw h0 hk
  rw [annulusLower_eq_of_one_le u v w hP, annulusUpper_eq_of_one_le u v w hP']
  have hsup_eq' : (Finset.Icc 1 P.reverse.natDegree).sup'
      ⟨P.reverse.natDegree, Finset.mem_Icc.mpr ⟨hP', le_rfl⟩⟩ (annulusUpperTerm u v w P.reverse) =
      (nonzeroCoeffIndices P).sup' hneT f := by
    simp only [hdeg]; exact hsup_eq
  rw [hinf_eq, hdual, hsup_eq', mul_inv, inv_div]

end Papers.arxiv_1312_0135
