module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Murat Gubes, Durmus Bozkurt, "Positive integer powers of symmetric (0,1)-Heptadiagonal matrix",
arXiv:1312.5238, https://arxiv.org/abs/1312.5238. Original paper copyright (c) 2013-2014 the
authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1312_5238.MatrixSpec

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Diagonalization and Positive Integer Powers of `H_{3M}`

Formalizes Section 2 of Murat Gubes and Durmus Bozkurt, *Positive integer powers of symmetric
`(0,1)`-Heptadiagonal matrix* (`arXiv:1312.5238`), including the Chebyshev-II eigenvectors, the
Jordan diagonal form `J`, the transforming matrix `P`, the eigenvalue weights `h_k` (in both the
unified form and the piecewise odd-`M` form), the corrected inverse `P⁻¹`, the power formula
`H^m = P J^m P⁻¹`, and the explicit entrywise power formulas.

## Main declarations

* `Papers.arxiv_1312_5238.heptaEigenvector`, `Papers.arxiv_1312_5238.heptaEigenvector_def`,
  `Papers.arxiv_1312_5238.heptaEigenvector_apply`,
  `Papers.arxiv_1312_5238.heptaEigenvector_mod_one`,
  `Papers.arxiv_1312_5238.heptaEigenvector_mod_two`,
  `Papers.arxiv_1312_5238.heptaEigenvector_mod_zero`,
  `Papers.arxiv_1312_5238.heptaDiag_mulVec_eigenvector`: the eigenvectors solving
  `(λ_k I - H) x = 0` across all three residue classes modulo `3`.
* `Papers.arxiv_1312_5238.heptaJ`, `Papers.arxiv_1312_5238.heptaJ_def`,
  `Papers.arxiv_1312_5238.heptaJ_apply`,
  `Papers.arxiv_1312_5238.heptaJ_eq_reindex_kronecker`: the diagonal Jordan matrix `J` with
  triple eigenvalues.
* `Papers.arxiv_1312_5238.heptaP`, `Papers.arxiv_1312_5238.heptaP_def`,
  `Papers.arxiv_1312_5238.heptaP_apply`, `Papers.arxiv_1312_5238.heptaP_col_even_block`,
  `Papers.arxiv_1312_5238.heptaP_col_odd_block`,
  `Papers.arxiv_1312_5238.heptaP_eq_reindex_kronecker`,
  `Papers.arxiv_1312_5238.heptaDiag_mulVec_heptaP_col`: the transforming matrix `P` and its
  column structure.
* `Papers.arxiv_1312_5238.heptaWeight`, `Papers.arxiv_1312_5238.heptaWeight_def`,
  `Papers.arxiv_1312_5238.heptaWeight_three_mul_succ`,
  `Papers.arxiv_1312_5238.heptaWeightOdd`, `Papers.arxiv_1312_5238.heptaWeightOdd_def`,
  `Papers.arxiv_1312_5238.heptaWeightOdd_eq_heptaWeight`: weights `h_k` and proof that the
  odd-order piecewise definition coincides with the unified one.
* `Papers.arxiv_1312_5238.heptaPInv`, `Papers.arxiv_1312_5238.heptaPInv_def`,
  `Papers.arxiv_1312_5238.heptaPInv_apply`, `Papers.arxiv_1312_5238.heptaPInv_col_mod_one`,
  `Papers.arxiv_1312_5238.heptaPInv_col_mod_two`,
  `Papers.arxiv_1312_5238.heptaPInv_col_mod_zero`,
  `Papers.arxiv_1312_5238.heptaPInv_eq_reindex_kronecker`,
  `Papers.arxiv_1312_5238.heptaDiag_mul_heptaP`, `Papers.arxiv_1312_5238.heptaPInv_mul_heptaP`,
  `Papers.arxiv_1312_5238.heptaP_mul_heptaPInv`, `Papers.arxiv_1312_5238.heptaP_inv_eq`,
  `Papers.arxiv_1312_5238.heptaDiag_eq_heptaP_mul_heptaJ_mul_heptaPInv`,
  `Papers.arxiv_1312_5238.heptaDiag_pow_eq`, `Papers.arxiv_1312_5238.heptaDiag_pow_apply`:
  repaired inverse `P⁻¹`, similarity `H P = P J`, and `H^m`.
* `Papers.arxiv_1312_5238.heptaDelta`, `Papers.arxiv_1312_5238.heptaDelta_def`,
  `Papers.arxiv_1312_5238.heptaSigma`, `Papers.arxiv_1312_5238.heptaSigma_def`,
  `Papers.arxiv_1312_5238.heptaPowSumOdd`, `Papers.arxiv_1312_5238.heptaPowSumOdd_def`,
  `Papers.arxiv_1312_5238.heptaPowSumEven`, `Papers.arxiv_1312_5238.heptaPowSumEven_def`,
  `Papers.arxiv_1312_5238.heptaDiag_pow_apply_odd`,
  `Papers.arxiv_1312_5238.heptaDiag_pow_apply_even`: index shifts `δ_{ij}, σ_{ij}` and sharp
  repaired entrywise power formulas.

## Source correspondence

* Equations (2.1)–(2.2): `heptaDiag_mulVec_eigenvector`.
* Equation (2.3): `heptaEigenvector_mod_one`.
* Equation (2.4): `heptaEigenvector_mod_two`.
* Equation (2.5): `heptaEigenvector_mod_zero`.
* Unnumbered display `J = diag(...)` (Section 2): `heptaJ`, `heptaJ_eq_reindex_kronecker`.
* Equations (2.6)–(2.9): `heptaP`, `heptaP_col_even_block`, `heptaP_col_odd_block`,
  `heptaDiag_mulVec_heptaP_col`.
* Equations (2.10)–(2.12) (Equation (2.12) repaired): `heptaPInv`, `heptaPInv_col_mod_one`,
  `heptaPInv_col_mod_two`, `heptaPInv_col_mod_zero`, `heptaPInv_mul_heptaP`,
  `heptaP_mul_heptaPInv`, `heptaP_inv_eq`.
* Equation (2.13): `heptaWeight`, `heptaWeight_three_mul_succ`.
* Equation (2.14): `heptaWeightOdd`, `heptaWeightOdd_eq_heptaWeight`.
* Equation (1.2): `heptaDiag_pow_eq`.
* Equation (2.15) (repaired): `heptaPowSumOdd`, `heptaDiag_pow_apply_odd`.
* Equation (2.16) (repaired): `heptaPowSumEven`, `heptaDiag_pow_apply_even`.
* Unnumbered displays `δ_{ij}, σ_{ij}` (Section 2): `heptaDelta`, `heptaSigma`.

## Formalization notes

Two statements in Section 2 require local repairs (with counterexamples in `Errata.lean` and full
notes in `Papers/arxiv_1312_5238/README.md`):
1. Equation (2.12) prints `h_1` instead of `h_2` in 1-indexed rows 5–6 of the rightmost block of
   `P⁻¹`; `heptaPInv` uses the consistent `h_{i/3 + 1}` from Equations (2.10)–(2.11).
2. Equations (2.15) and (2.16) omit the residue condition `i ≡ j (mod 3)` (with `0` off-block);
   `heptaDiag_pow_apply_odd` and `heptaDiag_pow_apply_even` restore this guard.
-/

public section

namespace Papers.arxiv_1312_5238

open Matrix
open scoped BigOperators Kronecker Matrix

/-! ### 1. Eigenvectors and Diagonal Jordan Matrix `J` -/

/-- Canonical eigenvector `j`-th column (`0`-indexed `j : Fin (3 * M)`), matching Equations
(2.3), (2.4), and (2.5) across the three residue classes modulo `3`. -/
@[expose] noncomputable def heptaEigenvector (M : ℕ) (j : Fin (3 * M)) : Fin (3 * M) → ℝ :=
  fun i ↦
    if (i : ℕ) % 3 = (j : ℕ) % 3 then
      (Polynomial.Chebyshev.U ℝ (((i : ℕ) / 3 : ℕ) : ℤ)).eval
        (heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) / 2)
    else 0

/-- Definitional expansion of `heptaEigenvector`. -/
theorem heptaEigenvector_def (M : ℕ) (j : Fin (3 * M)) :
    heptaEigenvector M j = fun i : Fin (3 * M) ↦
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        (Polynomial.Chebyshev.U ℝ (((i : ℕ) / 3 : ℕ) : ℤ)).eval
          (heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) / 2)
      else 0 :=
  rfl

/-- Entrywise evaluation of `heptaEigenvector`. -/
@[simp, grind =]
theorem heptaEigenvector_apply (M : ℕ) (j i : Fin (3 * M)) :
    heptaEigenvector M j i =
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        (Polynomial.Chebyshev.U ℝ (((i : ℕ) / 3 : ℕ) : ℤ)).eval
          (heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) / 2)
      else 0 :=
  rfl

/-- Explicit entry formula for residue `1` (`1`-indexed `j₁ ≡ 1 mod 3`, Equation (2.3)). -/
theorem heptaEigenvector_mod_one {M c : ℕ} (hc : c < M) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    heptaEigenvector M ⟨3 * c, by omega⟩ ⟨3 * (k - 1), by omega⟩ =
      (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval
        (heptaEigenvalue (3 * M) (((3 * c + 1) + 2) / 3) / 2) := by
  rw [heptaEigenvector_apply]
  have hm1 : (3 * (k - 1)) % 3 = 0 := by omega
  have hm2 : (3 * c) % 3 = 0 := by omega
  have hd1 : (3 * (k - 1)) / 3 = k - 1 := by omega
  simp [hm1, hm2, hd1]
  congr 3
  omega

/-- Explicit entry formula for residue `2` (`1`-indexed `j₁ ≡ 2 mod 3`, Equation (2.4)). -/
theorem heptaEigenvector_mod_two {M c : ℕ} (hc : c < M) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    heptaEigenvector M ⟨3 * c + 1, by omega⟩ ⟨3 * (k - 1) + 1, by omega⟩ =
      (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval
        (heptaEigenvalue (3 * M) (((3 * c + 2) + 1) / 3) / 2) := by
  rw [heptaEigenvector_apply]
  have hm1 : (3 * (k - 1) + 1) % 3 = 1 := by omega
  have hm2 : (3 * c + 1) % 3 = 1 := by omega
  have hd1 : (3 * (k - 1) + 1) / 3 = k - 1 := by omega
  simp [hm1, hm2, hd1]
  congr 3
  omega

/-- Explicit entry formula for residue `0` (`1`-indexed `j₁ ≡ 0 mod 3`, Equation (2.5)). -/
theorem heptaEigenvector_mod_zero {M c : ℕ} (hc : c < M) (k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    heptaEigenvector M ⟨3 * c + 2, by omega⟩ ⟨3 * (k - 1) + 2, by omega⟩ =
      (Polynomial.Chebyshev.U ℝ ((k - 1 : ℕ) : ℤ)).eval
        (heptaEigenvalue (3 * M) ((3 * c + 3) / 3) / 2) := by
  rw [heptaEigenvector_apply]
  have hm1 : (3 * (k - 1) + 2) % 3 = 2 := by omega
  have hm2 : (3 * c + 2) % 3 = 2 := by omega
  have hd1 : (3 * (k - 1) + 2) / 3 = k - 1 := by omega
  simp [hm1, hm2, hd1]
  congr 3
  omega

/-- Homogeneous eigenvector system `(λ_k I - H) x = 0` and `H x = λ_k x` (Equations (2.1) and
(2.2)). -/
theorem heptaDiag_mulVec_eigenvector (M : ℕ) (j : Fin (3 * M)) :
    heptaDiag ℝ (3 * M) *ᵥ heptaEigenvector M j =
        heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) • heptaEigenvector M j ∧
      (heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) • (1 : Matrix (Fin (3 * M)) (Fin (3 * M)) ℝ) -
        heptaDiag ℝ (3 * M)) *ᵥ heptaEigenvector M j = 0 := by
  let c : Fin M := ⟨(j : ℕ) / 3, Nat.div_lt_of_lt_mul j.isLt⟩
  have hlam : heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) = tridiagEigenvalue M (c : ℕ) :=
    heptaEigenvalue_three_mul_succ M (j.val / 3)
  have hmul : heptaDiag ℝ (3 * M) *ᵥ heptaEigenvector M j =
      heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) • heptaEigenvector M j := by
    ext i
    rw [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, heptaDiag_eq_reindex_kronecker]
    have hsum : (∑ k : Fin (3 * M),
        (Matrix.reindex (heptaBlockEquiv M) (heptaBlockEquiv M)
          (tridiagUnit ℝ M ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ))) i k *
          heptaEigenvector M j k) =
        ∑ p : Fin M × Fin 3,
          ((tridiagUnit ℝ M ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ))
            ((heptaBlockEquiv M).symm i) p *
            heptaEigenvector M j (heptaBlockEquiv M p)) := by
      refine Fintype.sum_equiv (heptaBlockEquiv M).symm _ _ fun k ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [hsum, Fintype.sum_prod_type]
    let r : Fin 3 := ((heptaBlockEquiv M).symm i).2
    let q : Fin M := ((heptaBlockEquiv M).symm i).1
    have hr_val : (r : ℕ) = (i : ℕ) % 3 := by simp [r, heptaBlockEquiv_symm_apply]
    have hq_val : (q : ℕ) = (i : ℕ) / 3 := by simp [q, heptaBlockEquiv_symm_apply]
    have hinner : ∀ x : Fin M,
        (∑ y : Fin 3,
          (tridiagUnit ℝ M ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) ((heptaBlockEquiv M).symm i) (x, y) *
            heptaEigenvector M j (heptaBlockEquiv M (x, y))) =
          tridiagUnit ℝ M q x * heptaEigenvector M j (heptaBlockEquiv M (x, r)) := by
      intro x
      rw [Finset.sum_eq_single r (fun y _ hy ↦ by
        have hne : ((heptaBlockEquiv M).symm i).2 ≠ y := hy.symm
        rw [Matrix.kronecker_apply, Matrix.one_apply_ne hne, mul_zero, zero_mul]) (by simp)]
      simp [q, r]
    simp_rw [hinner]
    by_cases hmod : (i : ℕ) % 3 = (j : ℕ) % 3
    · have hvec : ∀ x : Fin M, heptaEigenvector M j (heptaBlockEquiv M (x, r)) =
          (Polynomial.Chebyshev.U ℝ (x : ℕ)).eval (tridiagEigenvalue M c / 2) := by
        intro x
        have hmx : (heptaBlockEquiv M (x, r) : ℕ) % 3 = (j : ℕ) % 3 := by
          rw [heptaBlockEquiv_apply, hr_val]; omega
        have hdx : (heptaBlockEquiv M (x, r) : ℕ) / 3 = (x : ℕ) := by
          rw [heptaBlockEquiv_apply]; omega
        rw [heptaEigenvector_apply, hdx, hlam]
        simp only [hmx, ↓reduceIte]
      simp_rw [hvec]
      have hU := congr_fun (tridiagUnit_mulVec_chebyshevU M c) q
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hU
      rw [hU, heptaEigenvector_apply, hq_val, hlam]
      simp only [hmod, ↓reduceIte]
    · have hvec : ∀ x : Fin M, heptaEigenvector M j (heptaBlockEquiv M (x, r)) = 0 := by
        intro x
        have hmx : (heptaBlockEquiv M (x, r) : ℕ) % 3 ≠ (j : ℕ) % 3 := by
          rw [heptaBlockEquiv_apply, hr_val]; omega
        rw [heptaEigenvector_apply]
        simp only [hmx, ↓reduceIte]
      simp_rw [hvec]
      simp [heptaEigenvector_apply, hmod]
  refine ⟨hmul, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, hmul, sub_self]

/-- Jordan diagonal matrix `J = diag(λ₁, λ₁, λ₁, …, λ_M, λ_M, λ_M)` (Section 2). -/
@[expose] noncomputable def heptaJ (M : ℕ) : Matrix (Fin (3 * M)) (Fin (3 * M)) ℝ :=
  Matrix.diagonal fun j : Fin (3 * M) ↦ heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1)

/-- Definitional expansion of `heptaJ`. -/
theorem heptaJ_def (M : ℕ) :
    heptaJ M =
      Matrix.diagonal fun j : Fin (3 * M) ↦ heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) :=
  rfl

/-- Entrywise evaluation of `heptaJ`. -/
@[simp, grind =]
theorem heptaJ_apply (M : ℕ) (i j : Fin (3 * M)) :
    heptaJ M i j =
      if i = j then heptaEigenvalue (3 * M) ((i : ℕ) / 3 + 1) else 0 := by
  by_cases h : i = j
  · subst h; simp [heptaJ_def]
  · simp [heptaJ_def, h]

/-- Kronecker decoupling `J = diag(μ_0, …, μ_{M-1}) ⊗ I_3`. -/
theorem heptaJ_eq_reindex_kronecker (M : ℕ) :
    heptaJ M =
      Matrix.reindex (heptaBlockEquiv M) (heptaBlockEquiv M)
        (Matrix.diagonal (fun c : Fin M ↦ tridiagEigenvalue M c) ⊗ₖ
          (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  ext i j
  rw [heptaJ_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    heptaBlockEquiv_symm_apply, heptaBlockEquiv_symm_apply]
  dsimp only
  by_cases hij : i = j
  · subst hij
    simp [heptaEigenvalue_three_mul_succ]
  · simp only [hij, ↓reduceIte]
    by_cases h1 : (i : ℕ) / 3 = (j : ℕ) / 3
    · have h2 : (i : ℕ) % 3 ≠ (j : ℕ) % 3 := fun hm ↦ hij (Fin.ext (by omega))
      have hne3 : (⟨(i : ℕ) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) ≠
          ⟨(j : ℕ) % 3, Nat.mod_lt _ (by omega)⟩ := fun h ↦ h2 (Fin.ext_iff.mp h)
      rw [Matrix.one_apply_ne hne3, mul_zero]
    · have hneM : (⟨(i : ℕ) / 3, Nat.div_lt_of_lt_mul i.isLt⟩ : Fin M) ≠
          ⟨(j : ℕ) / 3, Nat.div_lt_of_lt_mul j.isLt⟩ := fun h ↦ h1 (Fin.ext_iff.mp h)
      rw [Matrix.diagonal_apply_ne _ hneM, zero_mul]

/-! ### 2. Transforming Matrix `P`, Eigenvalue Weights `h_k`, and Repaired Inverse `P⁻¹` -/

/-- Transforming matrix `P` (Equations (2.6)–(2.9)) with ascending Chebyshev-II columns on even
block indices and descending columns on odd block indices. -/
@[expose] noncomputable def heptaP (M : ℕ) : Matrix (Fin (3 * M)) (Fin (3 * M)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) % 3 = (j : ℕ) % 3 then
      let deg : ℕ := if ((j : ℕ) / 3) % 2 = 0 then (i : ℕ) / 3 else M - 1 - (i : ℕ) / 3
      (Polynomial.Chebyshev.U ℝ (deg : ℤ)).eval
        (heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) / 2)
    else 0

/-- Definitional expansion of `heptaP`. -/
theorem heptaP_def (M : ℕ) :
    heptaP M = Matrix.of fun (i j : Fin (3 * M)) ↦
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        let deg : ℕ := if ((j : ℕ) / 3) % 2 = 0 then (i : ℕ) / 3 else M - 1 - (i : ℕ) / 3
        (Polynomial.Chebyshev.U ℝ (deg : ℤ)).eval
          (heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) / 2)
      else 0 :=
  rfl

/-- Entrywise evaluation of `heptaP`. -/
@[simp, grind =]
theorem heptaP_apply (M : ℕ) (i j : Fin (3 * M)) :
    heptaP M i j =
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        let deg : ℕ := if ((j : ℕ) / 3) % 2 = 0 then (i : ℕ) / 3 else M - 1 - (i : ℕ) / 3
        (Polynomial.Chebyshev.U ℝ (deg : ℤ)).eval
          (heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) / 2)
      else 0 :=
  rfl

/-- Even block column structure of `P` (`j = 1, 7, …, n - 5` etc., Equations (2.6), (2.8),
(2.9)). -/
theorem heptaP_col_even_block {M c q : ℕ} (hc : c < M) (hq : q < M) (hc_even : c % 2 = 0)
    (r : Fin 3) :
    heptaP M ⟨3 * q + (r : ℕ), by omega⟩ ⟨3 * c + (r : ℕ), by omega⟩ =
      (Polynomial.Chebyshev.U ℝ (q : ℤ)).eval (heptaEigenvalue (3 * M) (c + 1) / 2) := by
  rw [heptaP_apply]
  have hm1 : (3 * q + (r : ℕ)) % 3 = (r : ℕ) := by omega
  have hm2 : (3 * c + (r : ℕ)) % 3 = (r : ℕ) := by omega
  have hd1 : (3 * q + (r : ℕ)) / 3 = q := by omega
  have hd2 : (3 * c + (r : ℕ)) / 3 = c := by omega
  simp [hm1, hm2, hd1, hd2, hc_even]

/-- Odd block column structure of `P` (`j = 4, 10, …, n - 2` etc., Equations (2.7), (2.8),
(2.9)). -/
theorem heptaP_col_odd_block {M c q : ℕ} (hc : c < M) (hq : q < M) (hc_odd : c % 2 = 1)
    (r : Fin 3) :
    heptaP M ⟨3 * q + (r : ℕ), by omega⟩ ⟨3 * c + (r : ℕ), by omega⟩ =
      (Polynomial.Chebyshev.U ℝ ((M - 1 - q : ℕ) : ℤ)).eval
        (heptaEigenvalue (3 * M) (c + 1) / 2) := by
  rw [heptaP_apply]
  have hm1 : (3 * q + (r : ℕ)) % 3 = (r : ℕ) := by omega
  have hm2 : (3 * c + (r : ℕ)) % 3 = (r : ℕ) := by omega
  have hd1 : (3 * q + (r : ℕ)) / 3 = q := by omega
  have hd2 : (3 * c + (r : ℕ)) / 3 = c := by omega
  simp [hm1, hm2, hd1, hd2, hc_odd]

/-- Every column of `P` is a signed multiple of `heptaEigenvector M j`, hence an eigenvector of
`H_{3M}` (Equations (2.6) and (2.7)). -/
theorem heptaDiag_mulVec_heptaP_col (M : ℕ) (j : Fin (3 * M)) :
    heptaDiag ℝ (3 * M) *ᵥ (fun i ↦ heptaP M i j) =
      heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) • (fun i ↦ heptaP M i j) := by
  have hcol : (fun i : Fin (3 * M) ↦ heptaP M i j) =
      ((-1 : ℝ) ^ ((j : ℕ) / 3)) • heptaEigenvector M j := by
    ext i
    rw [heptaP_apply, Pi.smul_apply, smul_eq_mul, heptaEigenvector_apply]
    by_cases hmod : (i : ℕ) % 3 = (j : ℕ) % 3
    · simp only [hmod, ↓reduceIte]
      by_cases hev : ((j : ℕ) / 3) % 2 = 0
      · have hsign : (-1 : ℝ) ^ ((j : ℕ) / 3) = 1 := by
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev
          rw [hk, pow_mul]; norm_num
        simp [hev, hsign]
      · have hodd : ((j : ℕ) / 3) % 2 = 1 := by omega
        let qi : Fin M := ⟨(i : ℕ) / 3, Nat.div_lt_of_lt_mul i.isLt⟩
        let cj : Fin M := ⟨(j : ℕ) / 3, Nat.div_lt_of_lt_mul j.isLt⟩
        have hrev := chebyshevU_rev_eval_tridiagEigenvalue M qi cj
        have hlam : heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) = tridiagEigenvalue M cj :=
          heptaEigenvalue_three_mul_succ M (j.val / 3)
        simp only [hev, ↓reduceIte, hlam]
        exact hrev
    · simp [hmod]
  rw [hcol, mulVec_smul, (heptaDiag_mulVec_eigenvector M j).1, smul_comm]

private lemma reindex_kronecker_one_apply {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (i j : Fin (3 * M)) :
    Matrix.reindex (heptaBlockEquiv M) (heptaBlockEquiv M)
        (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j =
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        A ⟨(i : ℕ) / 3, Nat.div_lt_of_lt_mul i.isLt⟩
          ⟨(j : ℕ) / 3, Nat.div_lt_of_lt_mul j.isLt⟩
      else 0 := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    heptaBlockEquiv_symm_apply, heptaBlockEquiv_symm_apply]
  dsimp only
  have hrm : (i : ℕ) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hsm : (j : ℕ) % 3 < 3 := Nat.mod_lt _ (by omega)
  by_cases hmod : (⟨(i : ℕ) % 3, hrm⟩ : Fin 3) = ⟨(j : ℕ) % 3, hsm⟩
  · have hmod_val : (i : ℕ) % 3 = (j : ℕ) % 3 := Fin.ext_iff.mp hmod
    rw [hmod, Matrix.one_apply_eq, mul_one]
    simp only [hmod_val, ↓reduceIte]
  · have hmod_val : (i : ℕ) % 3 ≠ (j : ℕ) % 3 := fun h ↦ hmod (Fin.ext h)
    rw [Matrix.one_apply_ne hmod, mul_zero]
    simp only [hmod_val, ↓reduceIte]

/-- Kronecker decoupling `P = (P_T * diag((-1)^0, …, (-1)^{M-1})) ⊗ I_3`. -/
theorem heptaP_eq_reindex_kronecker (M : ℕ) :
    heptaP M =
      Matrix.reindex (heptaBlockEquiv M) (heptaBlockEquiv M)
        ((tridiagEigenMatrix M * Matrix.diagonal (fun c : Fin M ↦ (-1 : ℝ) ^ (c : ℕ))) ⊗ₖ
          (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  ext i j
  rw [heptaP_apply, reindex_kronecker_one_apply, Matrix.mul_diagonal, tridiagEigenMatrix_apply]
  by_cases hmod : (i : ℕ) % 3 = (j : ℕ) % 3
  · simp only [hmod, ↓reduceIte]
    let qi : Fin M := ⟨(i : ℕ) / 3, Nat.div_lt_of_lt_mul i.isLt⟩
    let cj : Fin M := ⟨(j : ℕ) / 3, Nat.div_lt_of_lt_mul j.isLt⟩
    have hcj : (cj : ℕ) = (j : ℕ) / 3 := rfl
    have hlam : heptaEigenvalue (3 * M) ((j : ℕ) / 3 + 1) = tridiagEigenvalue M cj :=
      heptaEigenvalue_three_mul_succ M (j.val / 3)
    by_cases hev : ((j : ℕ) / 3) % 2 = 0
    · have hsign : (-1 : ℝ) ^ ((j : ℕ) / 3) = 1 := by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hev
        rw [hk, pow_mul]; norm_num
      simp [hev, hsign, hlam, hcj]
    · simp only [hev, ↓reduceIte, hlam]
      have hrev := chebyshevU_rev_eval_tridiagEigenvalue M qi cj
      simpa [qi, cj, mul_comm] using hrev
  · simp only [hmod, ↓reduceIte]

/-- Unified eigenvalue normalization weight `h_k = 3 (-1)^k (λ_k^2 - 4) / (2n + 6)`
(Equation (2.13)). -/
@[expose] noncomputable def heptaWeight (n k : ℕ) : ℝ :=
  3 * (-1 : ℝ) ^ k * (heptaEigenvalue n k ^ 2 - 4) / (2 * (n : ℝ) + 6)

/-- Definitional expansion of `heptaWeight`. -/
theorem heptaWeight_def (n k : ℕ) :
    heptaWeight n k = 3 * (-1 : ℝ) ^ k * (heptaEigenvalue n k ^ 2 - 4) / (2 * (n : ℝ) + 6) :=
  rfl

/-- Agreement with `PaperLib.Matrix.tridiagEigenWeight`: `h_{c+1} = (-1)^c w_c`. -/
theorem heptaWeight_three_mul_succ (M c : ℕ) :
    heptaWeight (3 * M) (c + 1) = (-1 : ℝ) ^ c * tridiagEigenWeight M c := by
  rw [heptaWeight_def, tridiagEigenWeight_def, heptaEigenvalue_three_mul_succ]
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp [hM]
  ring

/-- Odd-order piecewise weight formula (Equation (2.14), for `n = 3 * M` with `Odd M`). -/
@[expose] noncomputable def heptaWeightOdd (M k : ℕ) : ℝ :=
  let n := 3 * M
  if k ≤ (n - 3) / 6 then
    3 * (-1 : ℝ) ^ (k + 1) * heptaEigenvalue n ((n + 6 * k + 3) / 6) ^ 2 / (2 * (n : ℝ) + 6)
  else if k = (n + 3) / 6 then
    6 * (-1 : ℝ) ^ (k + 1) / ((n : ℝ) + 3)
  else
    3 * (-1 : ℝ) ^ (k + 1) * heptaEigenvalue n ((n - 2 * k + 3) / 2) ^ 2 / (2 * (n : ℝ) + 6)

/-- Definitional expansion of `heptaWeightOdd`. -/
theorem heptaWeightOdd_def (M k : ℕ) :
    heptaWeightOdd M k =
      let n := 3 * M
      if k ≤ (n - 3) / 6 then
        3 * (-1 : ℝ) ^ (k + 1) * heptaEigenvalue n ((n + 6 * k + 3) / 6) ^ 2 / (2 * (n : ℝ) + 6)
      else if k = (n + 3) / 6 then
        6 * (-1 : ℝ) ^ (k + 1) / ((n : ℝ) + 3)
      else
        3 * (-1 : ℝ) ^ (k + 1) * heptaEigenvalue n ((n - 2 * k + 3) / 2) ^ 2 /
          (2 * (n : ℝ) + 6) :=
  rfl

/-- Exact equivalence of the odd-order piecewise weights (Equation (2.14)) and the unified weight
formula (Equation (2.13)) for all `Odd M` and `1 ≤ k ≤ M`. -/
theorem heptaWeightOdd_eq_heptaWeight {M k : ℕ} (hM : Odd M) (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    heptaWeightOdd M k = heptaWeight (3 * M) k := by
  obtain ⟨s, rfl⟩ := hM
  set n : ℕ := 3 * (2 * s + 1)
  have hn_pos : (2 * (n : ℝ) + 6) ≠ 0 := by positivity
  have hs_pos : (2 * (s : ℝ) + 2) ≠ 0 := by positivity
  have hth1 : (n - 3) / 6 = s := by omega
  have hth2 : (n + 3) / 6 = s + 1 := by omega
  set θ : ℝ := (k : ℝ) * Real.pi / (2 * (s : ℝ) + 2)
  have hlamk : heptaEigenvalue n k = 2 * Real.cos θ := by
    rw [heptaEigenvalue_def]
    congr 2
    simp only [n, θ]
    push_cast
    field_simp [hs_pos]
    ring
  rw [heptaWeightOdd_def, heptaWeight_def]
  change (if k ≤ (n - 3) / 6 then _ else if k = (n + 3) / 6 then _ else _) =
    3 * (-1 : ℝ) ^ k * (heptaEigenvalue n k ^ 2 - 4) / (2 * (n : ℝ) + 6)
  rw [hth1, hth2]
  by_cases h1 : k ≤ s
  · have hdiv : (n + 6 * k + 3) / 6 = s + k + 1 := by omega
    have hlam_shift : heptaEigenvalue n (s + k + 1) = -2 * Real.sin θ := by
      rw [heptaEigenvalue_def]
      have hang : 3 * ((s + k + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 3) = θ + Real.pi / 2 := by
        simp only [n, θ]
        push_cast
        field_simp [hs_pos]
        ring
      rw [hang, Real.cos_add_pi_div_two]
      ring
    simp only [h1, ↓reduceIte]
    rw [hdiv, hlam_shift, hlamk]
    have hsq : (-2 * Real.sin θ) ^ 2 = -((2 * Real.cos θ) ^ 2 - 4) := by
      have hid := Real.sin_sq_add_cos_sq θ
      linarith
    rw [hsq, pow_succ]
    ring
  · by_cases h2 : k = s + 1
    · subst h2
      have hcos_half : Real.cos θ = 0 := by
        have hang : θ = Real.pi / 2 := by
          simp only [θ]
          push_cast
          field_simp [hs_pos]
        rw [hang, Real.cos_pi_div_two]
      simp only [h1, ↓reduceIte]
      rw [hlamk, hcos_half, pow_succ]
      have hn3 : ((n : ℝ) + 3) ≠ 0 := by positivity
      field_simp [hn3, hn_pos]
      ring
    · have hdiv : (n - 2 * k + 3) / 2 = 3 * s + 3 - k := by omega
      have hk_le : k ≤ 3 * s + 3 := by omega
      have hlam_shift : heptaEigenvalue n (3 * s + 3 - k) = -2 * Real.sin θ := by
        rw [heptaEigenvalue_def]
        have hcast : ((3 * s + 3 - k : ℕ) : ℝ) = 3 * (s : ℝ) + 3 - (k : ℝ) := by
          rw [Nat.cast_sub hk_le]
          push_cast
          ring
        have hang : 3 * ((3 * s + 3 - k : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 3) =
            (Real.pi / 2 - θ) + Real.pi := by
          rw [hcast]
          simp only [n, θ]
          push_cast
          field_simp [hs_pos]
          ring
        rw [hang, Real.cos_add_pi, Real.cos_pi_div_two_sub]
        ring
      simp only [h1, h2, ↓reduceIte]
      rw [hdiv, hlam_shift, hlamk]
      have hsq : (-2 * Real.sin θ) ^ 2 = -((2 * Real.cos θ) ^ 2 - 4) := by
        have hid := Real.sin_sq_add_cos_sq θ
        linarith
      rw [hsq, pow_succ]
      ring

/-- Repaired inverse matrix `P⁻¹` (Equations (2.10), (2.11), and repaired Equation (2.12)),
with `(i, j)` entry `h_{i/3 + 1} U_{j/3}(λ_{i/3 + 1} / 2)` when `i ≡ j (mod 3)` and `0`
otherwise. -/
@[expose] noncomputable def heptaPInv (M : ℕ) : Matrix (Fin (3 * M)) (Fin (3 * M)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) % 3 = (j : ℕ) % 3 then
      heptaWeight (3 * M) ((i : ℕ) / 3 + 1) *
        (Polynomial.Chebyshev.U ℝ (((j : ℕ) / 3 : ℕ) : ℤ)).eval
          (heptaEigenvalue (3 * M) ((i : ℕ) / 3 + 1) / 2)
    else 0

/-- Definitional expansion of `heptaPInv`. -/
theorem heptaPInv_def (M : ℕ) :
    heptaPInv M = Matrix.of fun (i j : Fin (3 * M)) ↦
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        heptaWeight (3 * M) ((i : ℕ) / 3 + 1) *
          (Polynomial.Chebyshev.U ℝ (((j : ℕ) / 3 : ℕ) : ℤ)).eval
            (heptaEigenvalue (3 * M) ((i : ℕ) / 3 + 1) / 2)
      else 0 :=
  rfl

/-- Entrywise evaluation of `heptaPInv`. -/
@[simp, grind =]
theorem heptaPInv_apply (M : ℕ) (i j : Fin (3 * M)) :
    heptaPInv M i j =
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        heptaWeight (3 * M) ((i : ℕ) / 3 + 1) *
          (Polynomial.Chebyshev.U ℝ (((j : ℕ) / 3 : ℕ) : ℤ)).eval
            (heptaEigenvalue (3 * M) ((i : ℕ) / 3 + 1) / 2)
      else 0 :=
  rfl

/-- Column structure of `P⁻¹` for `1`-indexed `j₁ = 1, 4, …, n - 2` (Equation (2.10)). -/
theorem heptaPInv_col_mod_one {M q c : ℕ} (hq : q < M) (hc : c < M) :
    heptaPInv M ⟨3 * c, by omega⟩ ⟨3 * q, by omega⟩ =
      heptaWeight (3 * M) (c + 1) *
        (Polynomial.Chebyshev.U ℝ (q : ℤ)).eval (heptaEigenvalue (3 * M) (c + 1) / 2) := by
  rw [heptaPInv_apply]
  have hm1 : (3 * c) % 3 = 0 := by omega
  have hm2 : (3 * q) % 3 = 0 := by omega
  have hd1 : (3 * c) / 3 = c := by omega
  have hd2 : (3 * q) / 3 = q := by omega
  simp [hm1, hm2, hd1, hd2]

/-- Column structure of `P⁻¹` for `1`-indexed `j₁ = 2, 5, …, n - 1` (Equation (2.10)). -/
theorem heptaPInv_col_mod_two {M q c : ℕ} (hq : q < M) (hc : c < M) :
    heptaPInv M ⟨3 * c + 1, by omega⟩ ⟨3 * q + 1, by omega⟩ =
      heptaWeight (3 * M) (c + 1) *
        (Polynomial.Chebyshev.U ℝ (q : ℤ)).eval (heptaEigenvalue (3 * M) (c + 1) / 2) := by
  rw [heptaPInv_apply]
  have hm1 : (3 * c + 1) % 3 = 1 := by omega
  have hm2 : (3 * q + 1) % 3 = 1 := by omega
  have hd1 : (3 * c + 1) / 3 = c := by omega
  have hd2 : (3 * q + 1) / 3 = q := by omega
  simp [hm1, hm2, hd1, hd2]

/-- Column structure of `P⁻¹` for `1`-indexed `j₁ = 3, 6, …, n` (Equation (2.11)). -/
theorem heptaPInv_col_mod_zero {M q c : ℕ} (hq : q < M) (hc : c < M) :
    heptaPInv M ⟨3 * c + 2, by omega⟩ ⟨3 * q + 2, by omega⟩ =
      heptaWeight (3 * M) (c + 1) *
        (Polynomial.Chebyshev.U ℝ (q : ℤ)).eval (heptaEigenvalue (3 * M) (c + 1) / 2) := by
  rw [heptaPInv_apply]
  have hm1 : (3 * c + 2) % 3 = 2 := by omega
  have hm2 : (3 * q + 2) % 3 = 2 := by omega
  have hd1 : (3 * c + 2) / 3 = c := by omega
  have hd2 : (3 * q + 2) / 3 = q := by omega
  simp [hm1, hm2, hd1, hd2]

/-- Kronecker decoupling `P⁻¹ = (diag((-1)^0, …, (-1)^{M-1}) * Q_T) ⊗ I_3`. -/
theorem heptaPInv_eq_reindex_kronecker (M : ℕ) :
    heptaPInv M =
      Matrix.reindex (heptaBlockEquiv M) (heptaBlockEquiv M)
        ((Matrix.diagonal (fun c : Fin M ↦ (-1 : ℝ) ^ (c : ℕ)) * tridiagEigenMatrixInv M) ⊗ₖ
          (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  ext i j
  rw [heptaPInv_apply, reindex_kronecker_one_apply, Matrix.diagonal_mul,
    tridiagEigenMatrixInv_apply]
  by_cases hmod : (i : ℕ) % 3 = (j : ℕ) % 3
  · simp only [hmod, ↓reduceIte]
    rw [heptaWeight_three_mul_succ, heptaEigenvalue_three_mul_succ, mul_assoc]
  · simp only [hmod, ↓reduceIte]

private lemma reindex_kronecker_mul {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℝ) :
    Matrix.reindex (heptaBlockEquiv M) (heptaBlockEquiv M)
        (A ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
      Matrix.reindex (heptaBlockEquiv M) (heptaBlockEquiv M)
        (B ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      Matrix.reindex (heptaBlockEquiv M) (heptaBlockEquiv M)
        ((A * B) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Matrix intertwining identity `H_{3M} * P = P * J`. -/
theorem heptaDiag_mul_heptaP (M : ℕ) :
    heptaDiag ℝ (3 * M) * heptaP M = heptaP M * heptaJ M := by
  rw [heptaDiag_eq_reindex_kronecker, heptaP_eq_reindex_kronecker, heptaJ_eq_reindex_kronecker,
    reindex_kronecker_mul, reindex_kronecker_mul]
  congr 2
  have hcomm : Matrix.diagonal (fun c : Fin M ↦ (-1 : ℝ) ^ (c : ℕ)) *
      Matrix.diagonal (fun c : Fin M ↦ tridiagEigenvalue M c) =
      Matrix.diagonal (fun c : Fin M ↦ tridiagEigenvalue M c) *
      Matrix.diagonal (fun c : Fin M ↦ (-1 : ℝ) ^ (c : ℕ)) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext c; ring
  rw [← Matrix.mul_assoc, tridiagUnit_mul_tridiagEigenMatrix, Matrix.mul_assoc, ← hcomm,
    ← Matrix.mul_assoc]

/-- Left inverse identity `P⁻¹ * P = 1` for the repaired `heptaPInv`. -/
theorem heptaPInv_mul_heptaP (M : ℕ) : heptaPInv M * heptaP M = 1 := by
  rw [heptaPInv_eq_reindex_kronecker, heptaP_eq_reindex_kronecker, reindex_kronecker_mul]
  have hD : Matrix.diagonal (fun c : Fin M ↦ (-1 : ℝ) ^ (c : ℕ)) *
      Matrix.diagonal (fun c : Fin M ↦ (-1 : ℝ) ^ (c : ℕ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b
    · subst h; simp [← mul_pow]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hmid : (Matrix.diagonal (fun c : Fin M ↦ (-1 : ℝ) ^ (c : ℕ)) * tridiagEigenMatrixInv M) *
      (tridiagEigenMatrix M * Matrix.diagonal (fun c : Fin M ↦ (-1 : ℝ) ^ (c : ℕ))) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (tridiagEigenMatrixInv M),
      tridiagEigenMatrixInv_mul_tridiagEigenMatrix, Matrix.one_mul, hD]
  rw [hmid, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

/-- Right inverse identity `P * P⁻¹ = 1` for the repaired `heptaPInv`. -/
theorem heptaP_mul_heptaPInv (M : ℕ) : heptaP M * heptaPInv M = 1 :=
  mul_eq_one_comm.mp (heptaPInv_mul_heptaP M)

/-- Identification of the Matrix inverse `(heptaP M)⁻¹` with `heptaPInv M`. -/
theorem heptaP_inv_eq (M : ℕ) : (heptaP M)⁻¹ = heptaPInv M :=
  Matrix.inv_eq_left_inv (heptaPInv_mul_heptaP M)

/-- Spectral factorization `H_{3M} = P J P⁻¹`. -/
theorem heptaDiag_eq_heptaP_mul_heptaJ_mul_heptaPInv (M : ℕ) :
    heptaDiag ℝ (3 * M) = heptaP M * heptaJ M * heptaPInv M := by
  calc
    heptaDiag ℝ (3 * M) = heptaDiag ℝ (3 * M) * (heptaP M * heptaPInv M) := by
      rw [heptaP_mul_heptaPInv, Matrix.mul_one]
    _ = (heptaDiag ℝ (3 * M) * heptaP M) * heptaPInv M := by rw [Matrix.mul_assoc]
    _ = heptaP M * heptaJ M * heptaPInv M := by rw [heptaDiag_mul_heptaP]

/-- Matrix power formula `H_{3M}^m = P J^m P⁻¹` (Equation (1.2)). -/
theorem heptaDiag_pow_eq (M m : ℕ) :
    (heptaDiag ℝ (3 * M)) ^ m = heptaP M * (heptaJ M) ^ m * (heptaP M)⁻¹ := by
  rw [heptaP_inv_eq]
  induction m with
  | zero =>
    simp [heptaP_mul_heptaPInv]
  | succ m ih =>
    calc
      (heptaDiag ℝ (3 * M)) ^ (m + 1)
          = heptaDiag ℝ (3 * M) * (heptaDiag ℝ (3 * M)) ^ m := pow_succ' _ m
      _ = heptaDiag ℝ (3 * M) * (heptaP M * heptaJ M ^ m * heptaPInv M) := by rw [ih]
      _ = (heptaDiag ℝ (3 * M) * heptaP M) * heptaJ M ^ m * heptaPInv M := by
          simp only [Matrix.mul_assoc]
      _ = heptaP M * (heptaJ M * heptaJ M ^ m) * heptaPInv M := by
          rw [heptaDiag_mul_heptaP]; simp only [Matrix.mul_assoc]
      _ = heptaP M * heptaJ M ^ (m + 1) * heptaPInv M := by rw [pow_succ']

/-- Entrywise Kronecker reduction of `(H_{3M}^m)_{i, j}` to `(T_M^m)_{i/3, j/3}` on congruence
classes modulo `3` and `0` elsewhere. -/
theorem heptaDiag_pow_apply (M m : ℕ) (i j : Fin (3 * M)) :
    ((heptaDiag ℝ (3 * M)) ^ m) i j =
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        ((tridiagUnit ℝ M) ^ m)
          ⟨(i : ℕ) / 3, Nat.div_lt_of_lt_mul i.isLt⟩
          ⟨(j : ℕ) / 3, Nat.div_lt_of_lt_mul j.isLt⟩
      else 0 := by
  have hpow : (heptaDiag ℝ (3 * M)) ^ m =
      Matrix.reindex (heptaBlockEquiv M) (heptaBlockEquiv M)
        (((tridiagUnit ℝ M) ^ m) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.one_kronecker_one, Matrix.reindex_apply,
        Matrix.submatrix_one_equiv]
    | succ m ih =>
      rw [pow_succ', ih, heptaDiag_eq_reindex_kronecker, reindex_kronecker_mul, ← pow_succ']
  rw [hpow, reindex_kronecker_one_apply]

/-! ### 3. Index Shifts `δ_{ij}`, `σ_{ij}` and Repaired Entrywise Power Formulas -/

/-- Index shift `δ_{ij}` (`1`-indexed `i, j : ℕ`) from Section 2 (`1` if `i + j ≡ 2`, `2` if
`i + j ≡ 1`, `3` if `i + j ≡ 0 (mod 3)`). -/
@[expose] def heptaDelta (i j : ℕ) : ℕ :=
  if (i + j) % 3 = 2 then 1 else if (i + j) % 3 = 1 then 2 else 3

/-- Definitional expansion of `heptaDelta`. -/
theorem heptaDelta_def (i j : ℕ) :
    heptaDelta i j = if (i + j) % 3 = 2 then 1 else if (i + j) % 3 = 1 then 2 else 3 :=
  rfl

/-- Index shift `σ_{ij}` (`1`-indexed `i, j : ℕ`) from Section 2 (`i + 2` if `i + j ≡ 2`,
`i + 1` if `i + j ≡ 1`, `i` if `i + j ≡ 0 (mod 3)`). -/
@[expose] def heptaSigma (i j : ℕ) : ℕ :=
  if (i + j) % 3 = 2 then i + 2 else if (i + j) % 3 = 1 then i + 1 else i

/-- Definitional expansion of `heptaSigma`. -/
theorem heptaSigma_def (i j : ℕ) :
    heptaSigma i j = if (i + j) % 3 = 2 then i + 2 else if (i + j) % 3 = 1 then i + 1 else i :=
  rfl

/-- When `i.val % 3 = j.val % 3`, `(i₁ - δ_{i₁, j₁}) / 3` equals `i.val / 3` exactly. -/
theorem heptaDelta_sub_div_three {M : ℕ} (i j : Fin (3 * M))
    (hmod : (i : ℕ) % 3 = (j : ℕ) % 3) :
    ((i : ℕ) + 1 - heptaDelta ((i : ℕ) + 1) ((j : ℕ) + 1)) / 3 = (i : ℕ) / 3 ∧
      3 ∣ ((i : ℕ) + 1 - heptaDelta ((i : ℕ) + 1) ((j : ℕ) + 1)) := by
  rw [heptaDelta_def]
  split_ifs <;> omega

/-- When `i.val % 3 = j.val % 3`, `(3M - σ_{i₁, j₁}) / 3` equals `M - 1 - i.val / 3` exactly. -/
theorem heptaSigma_sub_div_three {M : ℕ} (i j : Fin (3 * M))
    (hmod : (i : ℕ) % 3 = (j : ℕ) % 3) :
    (3 * M - heptaSigma ((i : ℕ) + 1) ((j : ℕ) + 1)) / 3 = M - 1 - (i : ℕ) / 3 ∧
      3 ∣ (3 * M - heptaSigma ((i : ℕ) + 1) ((j : ℕ) + 1)) := by
  have hi : (i : ℕ) < 3 * M := i.isLt
  rw [heptaSigma_def]
  split_ifs <;> omega

/-- Right-hand side sum of Equation (2.15) (for odd `M = n / 3`). -/
@[expose] noncomputable def heptaPowSumOdd (M m : ℕ) (i j : Fin (3 * M)) : ℝ :=
  let n := 3 * M
  let i₁ := (i : ℕ) + 1
  let j₁ := (j : ℕ) + 1
  let rᵢ : ℤ := ((i₁ - heptaDelta i₁ j₁) / 3 : ℕ)
  let rⱼ : ℤ := ((j₁ - heptaDelta i₁ j₁) / 3 : ℕ)
  let rσ : ℤ := ((n - heptaSigma i₁ j₁) / 3 : ℕ)
  (∑ k ∈ Finset.Icc 1 ((n - 3) / 6),
    (heptaEigenvalue n (2 * k - 1) ^ m * heptaWeightOdd M (2 * k - 1) *
        (Polynomial.Chebyshev.U ℝ rᵢ).eval (heptaEigenvalue n (2 * k - 1) / 2) *
        (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (2 * k - 1) / 2) +
      heptaEigenvalue n (2 * k) ^ m * heptaWeightOdd M (2 * k) *
        (Polynomial.Chebyshev.U ℝ rσ).eval (heptaEigenvalue n (2 * k) / 2) *
        (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (2 * k) / 2))) +
    heptaEigenvalue n (n / 3) ^ m * heptaWeightOdd M (n / 3) *
      (Polynomial.Chebyshev.U ℝ rᵢ).eval (heptaEigenvalue n (n / 3) / 2) *
      (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (n / 3) / 2)

/-- Definitional expansion of `heptaPowSumOdd`. -/
theorem heptaPowSumOdd_def (M m : ℕ) (i j : Fin (3 * M)) :
    heptaPowSumOdd M m i j =
      let n := 3 * M
      let i₁ := (i : ℕ) + 1
      let j₁ := (j : ℕ) + 1
      let rᵢ : ℤ := ((i₁ - heptaDelta i₁ j₁) / 3 : ℕ)
      let rⱼ : ℤ := ((j₁ - heptaDelta i₁ j₁) / 3 : ℕ)
      let rσ : ℤ := ((n - heptaSigma i₁ j₁) / 3 : ℕ)
      (∑ k ∈ Finset.Icc 1 ((n - 3) / 6),
        (heptaEigenvalue n (2 * k - 1) ^ m * heptaWeightOdd M (2 * k - 1) *
            (Polynomial.Chebyshev.U ℝ rᵢ).eval (heptaEigenvalue n (2 * k - 1) / 2) *
            (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (2 * k - 1) / 2) +
          heptaEigenvalue n (2 * k) ^ m * heptaWeightOdd M (2 * k) *
            (Polynomial.Chebyshev.U ℝ rσ).eval (heptaEigenvalue n (2 * k) / 2) *
            (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (2 * k) / 2))) +
        heptaEigenvalue n (n / 3) ^ m * heptaWeightOdd M (n / 3) *
          (Polynomial.Chebyshev.U ℝ rᵢ).eval (heptaEigenvalue n (n / 3) / 2) *
          (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (n / 3) / 2) :=
  rfl

/-- Right-hand side sum of Equation (2.16) (for even `M = n / 3`). -/
@[expose] noncomputable def heptaPowSumEven (M m : ℕ) (i j : Fin (3 * M)) : ℝ :=
  let n := 3 * M
  let i₁ := (i : ℕ) + 1
  let j₁ := (j : ℕ) + 1
  let rᵢ : ℤ := ((i₁ - heptaDelta i₁ j₁) / 3 : ℕ)
  let rⱼ : ℤ := ((j₁ - heptaDelta i₁ j₁) / 3 : ℕ)
  let rσ : ℤ := ((n - heptaSigma i₁ j₁) / 3 : ℕ)
  ∑ k ∈ Finset.Icc 1 (n / 6),
    (heptaEigenvalue n (2 * k - 1) ^ m * heptaWeight n (2 * k - 1) *
        (Polynomial.Chebyshev.U ℝ rᵢ).eval (heptaEigenvalue n (2 * k - 1) / 2) *
        (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (2 * k - 1) / 2) +
      heptaEigenvalue n (2 * k) ^ m * heptaWeight n (2 * k) *
        (Polynomial.Chebyshev.U ℝ rσ).eval (heptaEigenvalue n (2 * k) / 2) *
        (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (2 * k) / 2))

/-- Definitional expansion of `heptaPowSumEven`. -/
theorem heptaPowSumEven_def (M m : ℕ) (i j : Fin (3 * M)) :
    heptaPowSumEven M m i j =
      let n := 3 * M
      let i₁ := (i : ℕ) + 1
      let j₁ := (j : ℕ) + 1
      let rᵢ : ℤ := ((i₁ - heptaDelta i₁ j₁) / 3 : ℕ)
      let rⱼ : ℤ := ((j₁ - heptaDelta i₁ j₁) / 3 : ℕ)
      let rσ : ℤ := ((n - heptaSigma i₁ j₁) / 3 : ℕ)
      ∑ k ∈ Finset.Icc 1 (n / 6),
        (heptaEigenvalue n (2 * k - 1) ^ m * heptaWeight n (2 * k - 1) *
            (Polynomial.Chebyshev.U ℝ rᵢ).eval (heptaEigenvalue n (2 * k - 1) / 2) *
            (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (2 * k - 1) / 2) +
          heptaEigenvalue n (2 * k) ^ m * heptaWeight n (2 * k) *
            (Polynomial.Chebyshev.U ℝ rσ).eval (heptaEigenvalue n (2 * k) / 2) *
            (Polynomial.Chebyshev.U ℝ rⱼ).eval (heptaEigenvalue n (2 * k) / 2)) :=
  rfl

private lemma sum_Icc_pair_eq_sum_range (f : ℕ → ℝ) (s : ℕ) :
    ∑ k ∈ Finset.Icc 1 s, (f (2 * k - 2) + f (2 * k - 1)) =
      ∑ c ∈ Finset.range (2 * s), f c := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hIcc : Finset.Icc 1 (s + 1) = insert (s + 1) (Finset.Icc 1 s) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : s + 1 ∉ Finset.Icc 1 s := by simp
    have h1 : 2 * (s + 1) - 2 = 2 * s := by omega
    have h2 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
    rw [hIcc, Finset.sum_insert hnot, ih, h1, h2, show 2 * (s + 1) = 2 * s + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma pair_summand_eq (M m : ℕ) (qi qj : Fin M) (k : ℕ) (hk1 : 1 ≤ k)
    (hkM : 2 * k ≤ M) :
    let f : ℕ → ℝ := fun c ↦
      if c < M then
        tridiagEigenvalue M c ^ m * tridiagEigenWeight M c *
          (Polynomial.Chebyshev.U ℝ (qi : ℕ)).eval (tridiagEigenvalue M c / 2) *
          (Polynomial.Chebyshev.U ℝ (qj : ℕ)).eval (tridiagEigenvalue M c / 2)
      else 0
    heptaEigenvalue (3 * M) (2 * k - 1) ^ m * heptaWeight (3 * M) (2 * k - 1) *
        (Polynomial.Chebyshev.U ℝ (qi : ℕ)).eval (heptaEigenvalue (3 * M) (2 * k - 1) / 2) *
        (Polynomial.Chebyshev.U ℝ (qj : ℕ)).eval (heptaEigenvalue (3 * M) (2 * k - 1) / 2) +
      heptaEigenvalue (3 * M) (2 * k) ^ m * heptaWeight (3 * M) (2 * k) *
        (Polynomial.Chebyshev.U ℝ ((M - 1 - (qi : ℕ) : ℕ) : ℤ)).eval
          (heptaEigenvalue (3 * M) (2 * k) / 2) *
        (Polynomial.Chebyshev.U ℝ (qj : ℕ)).eval (heptaEigenvalue (3 * M) (2 * k) / 2) =
      f (2 * k - 2) + f (2 * k - 1) := by
  intro f
  have hc1_lt : 2 * k - 2 < M := by omega
  have hc2_lt : 2 * k - 1 < M := by omega
  have hev : (-1 : ℝ) ^ (2 * k - 2) = 1 := by
    have hpar : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [hpar, pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * k - 1) = -1 := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ, hev]; norm_num
  have hL1 : heptaEigenvalue (3 * M) (2 * k - 1) = tridiagEigenvalue M (2 * k - 2) := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, heptaEigenvalue_three_mul_succ]
  have hL2 : heptaEigenvalue (3 * M) (2 * k) = tridiagEigenvalue M (2 * k - 1) := by
    nth_rw 1 [show 2 * k = (2 * k - 1) + 1 by omega]
    exact heptaEigenvalue_three_mul_succ M (2 * k - 1)
  have hW1 : heptaWeight (3 * M) (2 * k - 1) = tridiagEigenWeight M (2 * k - 2) := by
    rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, heptaWeight_three_mul_succ, hev, one_mul]
  have hW2 : heptaWeight (3 * M) (2 * k) = -tridiagEigenWeight M (2 * k - 1) := by
    nth_rw 1 [show 2 * k = (2 * k - 1) + 1 by omega]
    rw [heptaWeight_three_mul_succ, hodd, neg_one_mul]
  have hrev := chebyshevU_rev_eval_tridiagEigenvalue M qi ⟨2 * k - 1, hc2_lt⟩
  have hrev' : (Polynomial.Chebyshev.U ℝ ((M - 1 - (qi : ℕ) : ℕ) : ℤ)).eval
      (tridiagEigenvalue M (2 * k - 1) / 2) =
      -((Polynomial.Chebyshev.U ℝ (qi : ℕ)).eval (tridiagEigenvalue M (2 * k - 1) / 2)) := by
    simpa [hodd] using hrev
  dsimp only [f]
  simp only [hc1_lt, hc2_lt, ↓reduceIte]
  rw [hL1, hL2, hW1, hW2, hrev']
  ring

private lemma sum_fin_tridiagTerm_eq_sum_range (M m : ℕ) (qi qj : Fin M) :
    (∑ c : Fin M, tridiagEigenvalue M c ^ m * tridiagEigenWeight M c *
        (Polynomial.Chebyshev.U ℝ (qi : ℕ)).eval (tridiagEigenvalue M c / 2) *
        (Polynomial.Chebyshev.U ℝ (qj : ℕ)).eval (tridiagEigenvalue M c / 2)) =
      ∑ c ∈ Finset.range M,
        (if c < M then
          tridiagEigenvalue M c ^ m * tridiagEigenWeight M c *
            (Polynomial.Chebyshev.U ℝ (qi : ℕ)).eval (tridiagEigenvalue M c / 2) *
            (Polynomial.Chebyshev.U ℝ (qj : ℕ)).eval (tridiagEigenvalue M c / 2)
        else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun c : ℕ ↦
    tridiagEigenvalue M c ^ m * tridiagEigenWeight M c *
      (Polynomial.Chebyshev.U ℝ (qi : ℕ)).eval (tridiagEigenvalue M c / 2) *
      (Polynomial.Chebyshev.U ℝ (qj : ℕ)).eval (tridiagEigenvalue M c / 2))]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  simp [hc]

/-- Sharp repaired entrywise power formula for odd `M = n / 3` (Equation (2.15)), including the
required `i ≡ j (mod 3)` condition and `0` off-block value. -/
theorem heptaDiag_pow_apply_odd {M : ℕ} (hM : Odd M) (m : ℕ) (i j : Fin (3 * M)) :
    ((heptaDiag ℝ (3 * M)) ^ m) i j =
      if (i : ℕ) % 3 = (j : ℕ) % 3 then heptaPowSumOdd M m i j else 0 := by
  rw [heptaDiag_pow_apply]
  by_cases hmod : (i : ℕ) % 3 = (j : ℕ) % 3
  · simp only [hmod, ↓reduceIte]
    obtain ⟨s, rfl⟩ := hM
    let qi : Fin (2 * s + 1) := ⟨(i : ℕ) / 3, Nat.div_lt_of_lt_mul i.isLt⟩
    let qj : Fin (2 * s + 1) := ⟨(j : ℕ) / 3, Nat.div_lt_of_lt_mul j.isLt⟩
    rw [tridiagUnit_pow_apply, heptaPowSumOdd_def]
    dsimp only
    have hi_eq := (heptaDelta_sub_div_three i j hmod).1
    have hj_eq := (heptaDelta_sub_div_three j i hmod.symm).1
    have hj_delta : heptaDelta ((j : ℕ) + 1) ((i : ℕ) + 1) =
        heptaDelta ((i : ℕ) + 1) ((j : ℕ) + 1) := by
      simp only [heptaDelta_def, add_comm ((j : ℕ) + 1)]
    rw [hj_delta] at hj_eq
    have hsig_eq := (heptaSigma_sub_div_three i j hmod).1
    have hlim : (3 * (2 * s + 1) - 3) / 6 = s := by omega
    have htail : 3 * (2 * s + 1) / 3 = 2 * s + 1 := by omega
    rw [hi_eq, hj_eq, hsig_eq, hlim, htail]
    let f : ℕ → ℝ := fun c ↦
      if c < 2 * s + 1 then
        tridiagEigenvalue (2 * s + 1) c ^ m * tridiagEigenWeight (2 * s + 1) c *
          (Polynomial.Chebyshev.U ℝ (qi : ℕ)).eval (tridiagEigenvalue (2 * s + 1) c / 2) *
          (Polynomial.Chebyshev.U ℝ (qj : ℕ)).eval (tridiagEigenvalue (2 * s + 1) c / 2)
      else 0
    have hsum_range : ∑ c : Fin (2 * s + 1),
        tridiagEigenvalue (2 * s + 1) c ^ m * tridiagEigenWeight (2 * s + 1) c *
          (Polynomial.Chebyshev.U ℝ (qi : ℕ)).eval (tridiagEigenvalue (2 * s + 1) c / 2) *
          (Polynomial.Chebyshev.U ℝ (qj : ℕ)).eval (tridiagEigenvalue (2 * s + 1) c / 2) =
        ∑ c ∈ Finset.range (2 * s), f c + f (2 * s) := by
      rw [sum_fin_tridiagTerm_eq_sum_range, Finset.sum_range_succ]
    rw [hsum_range, ← sum_Icc_pair_eq_sum_range f s]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hks⟩
      have hodd_M : Odd (2 * s + 1) := ⟨s, rfl⟩
      have hw1 : heptaWeightOdd (2 * s + 1) (2 * k - 1) =
          heptaWeight (3 * (2 * s + 1)) (2 * k - 1) :=
        heptaWeightOdd_eq_heptaWeight hodd_M (by omega) (by omega)
      have hw2 : heptaWeightOdd (2 * s + 1) (2 * k) =
          heptaWeight (3 * (2 * s + 1)) (2 * k) :=
        heptaWeightOdd_eq_heptaWeight hodd_M (by omega) (by omega)
      rw [hw1, hw2]
      exact (pair_summand_eq (2 * s + 1) m qi qj k hk1 (by omega)).symm
    · have hev : (-1 : ℝ) ^ (2 * s) = 1 := by rw [pow_mul]; norm_num
      have hodd_M : Odd (2 * s + 1) := ⟨s, rfl⟩
      have hw_tail : heptaWeightOdd (2 * s + 1) (2 * s + 1) =
          heptaWeight (3 * (2 * s + 1)) (2 * s + 1) :=
        heptaWeightOdd_eq_heptaWeight hodd_M (by omega) (by omega)
      have hlam_t : heptaEigenvalue (3 * (2 * s + 1)) (2 * s + 1) =
          tridiagEigenvalue (2 * s + 1) (2 * s) :=
        heptaEigenvalue_three_mul_succ (2 * s + 1) (2 * s)
      have hw_t : heptaWeight (3 * (2 * s + 1)) (2 * s + 1) =
          tridiagEigenWeight (2 * s + 1) (2 * s) := by
        rw [heptaWeight_three_mul_succ, hev, one_mul]
      rw [hw_tail, hlam_t, hw_t]
      simp [f, qi, qj]
  · simp [hmod]

/-- Sharp repaired entrywise power formula for even `M = n / 3` (Equation (2.16)), including the
required `i ≡ j (mod 3)` condition and `0` off-block value. -/
theorem heptaDiag_pow_apply_even {M : ℕ} (hM : Even M) (m : ℕ) (i j : Fin (3 * M)) :
    ((heptaDiag ℝ (3 * M)) ^ m) i j =
      if (i : ℕ) % 3 = (j : ℕ) % 3 then heptaPowSumEven M m i j else 0 := by
  rw [heptaDiag_pow_apply]
  by_cases hmod : (i : ℕ) % 3 = (j : ℕ) % 3
  · simp only [hmod, ↓reduceIte]
    obtain ⟨s, hs⟩ := hM
    have hMs : M = 2 * s := by omega
    subst hMs
    let qi : Fin (2 * s) := ⟨(i : ℕ) / 3, Nat.div_lt_of_lt_mul i.isLt⟩
    let qj : Fin (2 * s) := ⟨(j : ℕ) / 3, Nat.div_lt_of_lt_mul j.isLt⟩
    rw [tridiagUnit_pow_apply, heptaPowSumEven_def]
    dsimp only
    have hi_eq := (heptaDelta_sub_div_three i j hmod).1
    have hj_eq := (heptaDelta_sub_div_three j i hmod.symm).1
    have hj_delta : heptaDelta ((j : ℕ) + 1) ((i : ℕ) + 1) =
        heptaDelta ((i : ℕ) + 1) ((j : ℕ) + 1) := by
      simp only [heptaDelta_def, add_comm ((j : ℕ) + 1)]
    rw [hj_delta] at hj_eq
    have hsig_eq := (heptaSigma_sub_div_three i j hmod).1
    have hlim : 3 * (2 * s) / 6 = s := by omega
    rw [hi_eq, hj_eq, hsig_eq, hlim]
    let f : ℕ → ℝ := fun c ↦
      if c < 2 * s then
        tridiagEigenvalue (2 * s) c ^ m * tridiagEigenWeight (2 * s) c *
          (Polynomial.Chebyshev.U ℝ (qi : ℕ)).eval (tridiagEigenvalue (2 * s) c / 2) *
          (Polynomial.Chebyshev.U ℝ (qj : ℕ)).eval (tridiagEigenvalue (2 * s) c / 2)
      else 0
    rw [sum_fin_tridiagTerm_eq_sum_range (2 * s) m qi qj, ← sum_Icc_pair_eq_sum_range f s]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hks⟩
    exact (pair_summand_eq (2 * s) m qi qj k hk1 (by omega)).symm
  · simp [hmod]

end Papers.arxiv_1312_5238
