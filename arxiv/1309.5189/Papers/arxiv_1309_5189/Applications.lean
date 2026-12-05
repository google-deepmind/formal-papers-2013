module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan and Lihua You,
   "On the similarity of Tensors", arXiv:1309.5189 (v1), https://arxiv.org/abs/1309.5189v1.
   Original paper copyright (c) 2013 Pingzhi Yuan and Lihua You, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.JordanForm.Basic
public import PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_1309_5189.Similarity

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Zero-Nonzero Patterns, Triangular Tensors, and Failure of Tensor Jordan Form

Formalization of Section 3 of Pingzhi Yuan and Lihua You,
*"On the similarity of Tensors"* (`arXiv:1309.5189v1`).

Building on the monomial-matrix characterization of tensor similarity for order `m ≥ 3` from
`Papers.arxiv_1309_5189.Similarity`, we study zero-nonzero patterns `Z(A)`, nonzero entry counts
`N(A)`, upper/lower/diagonal hypermatrices, matrix-case (`m = 2`) counterexamples, the matrix
Jordan Canonical Form Theorem (`PaperLib.LinearAlgebra.Matrix.JordanForm.{Basic,Canonical}`),
and the impossibility of extending the Jordan canonical form to tensors of order `m ≥ 3` and
dimension `n ≥ 2`. We also include a non-degenerate complex `m = 3, n = 3` joint sanity witness
exercising the full similarity-pattern pipeline simultaneously.

## Main declarations

All declarations introduced in this module live in `namespace Papers.arxiv_1309_5189`:

* `Papers.arxiv_1309_5189.zeroOneIndicator`, `Papers.arxiv_1309_5189.zeroPattern`,
  `Papers.arxiv_1309_5189.toMatrix_zeroPattern_ofMatrix`:
  scalar zero-nonzero indicator `Z(a)` and hypermatrix zero-nonzero pattern `Z(A)`.
* `Papers.arxiv_1309_5189.IsDiagSimilar.zeroPattern_eq`,
  `Papers.arxiv_1309_5189.zeroPattern_eq_of_isDiagSimilar_complex`:
  invariance `Z(A) = Z(B)` under diagonal similarity.
* `Papers.arxiv_1309_5189.zeroPattern_matrixConj_permMatrix`,
  `Papers.arxiv_1309_5189.IsPermSimilar.zeroPattern`,
  `Papers.arxiv_1309_5189.IsSimilar.isPermSimilar_zeroPattern`,
  `Papers.arxiv_1309_5189.isPermSimilar_zeroPattern_of_isSimilar_complex`:
  permutational similarity of `Z(A)` and `Z(B)` for similar hypermatrices of order `m ≥ 3`.
* `Papers.arxiv_1309_5189.nnz`, `Papers.arxiv_1309_5189.IsPermSimilar.nnz_eq`,
  `Papers.arxiv_1309_5189.IsSimilar.nnz_eq`,
  `Papers.arxiv_1309_5189.nnz_eq_of_isSimilar_complex`:
  nonzero entry count `N(A)` and its invariance `N(A) = N(B)` under similarity for `m ≥ 3`.
* `Papers.arxiv_1309_5189.remark34PrintedP`, `Papers.arxiv_1309_5189.remark34PrintedQ`,
  `Papers.arxiv_1309_5189.remark34MatrixA`, `Papers.arxiv_1309_5189.remark34MatrixB`,
  `Papers.arxiv_1309_5189.remark34_printed_mul_ne_one`,
  `Papers.arxiv_1309_5189.remark34_printed_not_unitTensor_conj`,
  `Papers.arxiv_1309_5189.remark34_printed_conj_ne_matrixB`,
  `Papers.arxiv_1309_5189.remark34RepairedP`,
  `Papers.arxiv_1309_5189.remark34RepairedQ`,
  `Papers.arxiv_1309_5189.remark34_repaired_mul_eq_one`,
  `Papers.arxiv_1309_5189.remark34_repaired_conj_eq_matrixB`,
  `Papers.arxiv_1309_5189.remark34_isSimilar_and_nnz_ne`:
  literal discrepancy check and repaired `2 × 2` matrix example showing `N(A) ≠ N(B)` for `m = 2`.
* `Papers.arxiv_1309_5189.IsUpperTriangular`, `Papers.arxiv_1309_5189.IsLowerTriangular`,
  `Papers.arxiv_1309_5189.IsTriangular`, `Papers.arxiv_1309_5189.IsDiagonal`,
  `Papers.arxiv_1309_5189.isUpperTriangular_iff_inf'_lt`,
  `Papers.arxiv_1309_5189.isLowerTriangular_iff_lt_sup'`,
  `Papers.arxiv_1309_5189.upperNotLowerTensor`,
  `Papers.arxiv_1309_5189.upperNotLowerTensor_isTriangular_not_both`,
  `Papers.arxiv_1309_5189.exists_isTriangular_not_upper_and_lower`,
  `Papers.arxiv_1309_5189.isDiagonal_iff_isUpperTriangular_and_isLowerTriangular`:
  upper, lower, triangular, and diagonal hypermatrices, literal refutation of the post-definition
  conjunction remark for all `m ≥ 3, n ≥ 2`, and sharp characterization of diagonal hypermatrices
  as those that are both upper and lower triangular.
* `Papers.arxiv_1309_5189.IsSimilar.isDiagonal`,
  `Papers.arxiv_1309_5189.isDiagonal_of_isSimilar_complex`:
  stability of diagonal hypermatrices under similarity for `m ≥ 3`.
* `Papers.arxiv_1309_5189.isSymm_exists_isDiag_conj_real`,
  `Papers.arxiv_1309_5189.exists_diagonal_conj_of_distinct_eigenvalues`,
  `Papers.arxiv_1309_5189.exists_isDiagonal_isSimilar_of_isSymm_real`,
  `Papers.arxiv_1309_5189.remark37SymmMatrix`,
  `Papers.arxiv_1309_5189.remark37_symm_similar_diagonal_not_isDiagonal`,
  `Papers.arxiv_1309_5189.remark37DistinctEigMatrix`,
  `Papers.arxiv_1309_5189.remark37_distinct_eigs_similar_diagonal_not_isDiagonal`:
  diagonalizability of real symmetric matrices and real `n × n` matrices with `n` distinct
  eigenvalues, together with concrete `2 × 2` witnesses showing diagonal non-invariance at `m = 2`.
* `Papers.arxiv_1309_5189.ofMatrix_isUpperTriangular_iff`,
  `Papers.arxiv_1309_5189.isUpperTriangular_ofMatrix_elemJordanBlock`,
  `Papers.arxiv_1309_5189.isUpperTriangular_ofMatrix_jordanBlockMatrix`,
  `Papers.arxiv_1309_5189.jordan_canonical_form_complex_tensor`,
  `Papers.arxiv_1309_5189.jordan_canonical_form_real_tensor_of_real_eigenvalues`:
  connection of Jordan blocks and the Jordan Canonical Form Theorem over `ℂ` and `ℝ` to order-`2`
  hypermatrix similarity and upper triangularity.
* `Papers.arxiv_1309_5189.nnz_lt_pow_of_isUpperTriangular`,
  `Papers.arxiv_1309_5189.not_exists_isUpperTriangular_isSimilar_allOnesTensor`,
  `Papers.arxiv_1309_5189.not_forall_exists_isUpperTriangular_isSimilar`:
  impossibility of extending upper-triangular / Jordan canonical form to tensors for `m ≥ 3` and
  `n ≥ 2`.
* `Papers.arxiv_1309_5189.intendedWitnessA`, `Papers.arxiv_1309_5189.intendedWitnessB`,
  `Papers.arxiv_1309_5189.intendedWitness_joint_nonvacuity`:
  non-degenerate complex `m = 3, n = 3` joint sanity witness.

## Source correspondence

* Section 3 (`main.tex`, `arXiv:1309.5189v1`, lines 226–393):
  - Zero-nonzero pattern `Z(A)` and scalar indicator `Z(a)` (lines 226–227) ->
    `Papers.arxiv_1309_5189.zeroOneIndicator`, `Papers.arxiv_1309_5189.zeroPattern`,
    `Papers.arxiv_1309_5189.toMatrix_zeroPattern_ofMatrix`.
  - Lemma 3.1 (lines 229–246) ->
    `Papers.arxiv_1309_5189.IsDiagSimilar.zeroPattern_eq`,
    `Papers.arxiv_1309_5189.zeroPattern_eq_of_isDiagSimilar_complex`.
  - Theorem 3.2 (lines 248–270) ->
    `Papers.arxiv_1309_5189.zeroPattern_matrixConj_permMatrix`,
    `Papers.arxiv_1309_5189.IsPermSimilar.zeroPattern`,
    `Papers.arxiv_1309_5189.IsSimilar.isPermSimilar_zeroPattern`,
    `Papers.arxiv_1309_5189.isPermSimilar_zeroPattern_of_isSimilar_complex`.
  - Corollary 3.3 (lines 273–291) ->
    `Papers.arxiv_1309_5189.nnz`, `Papers.arxiv_1309_5189.IsPermSimilar.nnz_eq`,
    `Papers.arxiv_1309_5189.IsSimilar.nnz_eq`,
    `Papers.arxiv_1309_5189.nnz_eq_of_isSimilar_complex`.
  - Remark 3.4 (lines 294–318) ->
    `Papers.arxiv_1309_5189.remark34PrintedP`,
    `Papers.arxiv_1309_5189.remark34PrintedQ`,
    `Papers.arxiv_1309_5189.remark34MatrixA`,
    `Papers.arxiv_1309_5189.remark34MatrixB`,
    `Papers.arxiv_1309_5189.remark34_printed_mul_ne_one`,
    `Papers.arxiv_1309_5189.remark34_printed_not_unitTensor_conj`,
    `Papers.arxiv_1309_5189.remark34_printed_conj_ne_matrixB`,
    `Papers.arxiv_1309_5189.remark34RepairedP`,
    `Papers.arxiv_1309_5189.remark34RepairedQ`,
    `Papers.arxiv_1309_5189.remark34_repaired_mul_eq_one`,
    `Papers.arxiv_1309_5189.remark34_repaired_conj_eq_matrixB`,
    `Papers.arxiv_1309_5189.remark34_isSimilar_and_nnz_ne`.
  - Definition 3.5 & line 332 remark (lines 323–332) ->
    `Papers.arxiv_1309_5189.IsUpperTriangular`,
    `Papers.arxiv_1309_5189.IsLowerTriangular`,
    `Papers.arxiv_1309_5189.IsTriangular`,
    `Papers.arxiv_1309_5189.IsDiagonal`,
    `Papers.arxiv_1309_5189.isUpperTriangular_iff_inf'_lt`,
    `Papers.arxiv_1309_5189.isLowerTriangular_iff_lt_sup'`,
    `Papers.arxiv_1309_5189.upperNotLowerTensor`,
    `Papers.arxiv_1309_5189.upperNotLowerTensor_isTriangular_not_both`,
    `Papers.arxiv_1309_5189.exists_isTriangular_not_upper_and_lower`,
    `Papers.arxiv_1309_5189.isDiagonal_iff_isUpperTriangular_and_isLowerTriangular`.
  - Corollary 3.6 (lines 334–351) ->
    `Papers.arxiv_1309_5189.IsSimilar.isDiagonal`,
    `Papers.arxiv_1309_5189.isDiagonal_of_isSimilar_complex`.
  - Remark 3.7 (lines 354–359) ->
    `Papers.arxiv_1309_5189.isSymm_exists_isDiag_conj_real`,
    `Papers.arxiv_1309_5189.exists_diagonal_conj_of_distinct_eigenvalues`,
    `Papers.arxiv_1309_5189.exists_isDiagonal_isSimilar_of_isSymm_real`,
    `Papers.arxiv_1309_5189.remark37SymmMatrix`,
    `Papers.arxiv_1309_5189.remark37_symm_similar_diagonal_not_isDiagonal`,
    `Papers.arxiv_1309_5189.remark37DistinctEigMatrix`,
    `Papers.arxiv_1309_5189.remark37_distinct_eigs_similar_diagonal_not_isDiagonal`.
  - Definition 3.8 & Theorem 3.9 (Jordan blocks and Jordan canonical form, lines 361–389) ->
    `Matrix.elemJordanBlock`, `Matrix.jordanBlockMatrix`,
    `Matrix.jordanBlockMatrix_canonical_form_complex`,
    `Papers.arxiv_1309_5189.ofMatrix_isUpperTriangular_iff`,
    `Papers.arxiv_1309_5189.isUpperTriangular_ofMatrix_elemJordanBlock`,
    `Papers.arxiv_1309_5189.isUpperTriangular_ofMatrix_jordanBlockMatrix`,
    `Papers.arxiv_1309_5189.jordan_canonical_form_complex_tensor`,
    `Papers.arxiv_1309_5189.jordan_canonical_form_real_tensor_of_real_eigenvalues`.
  - Remark 3.10 (lines 391–393) ->
    `Papers.arxiv_1309_5189.nnz_lt_pow_of_isUpperTriangular`,
    `Papers.arxiv_1309_5189.not_exists_isUpperTriangular_isSimilar_allOnesTensor`,
    `Papers.arxiv_1309_5189.not_forall_exists_isUpperTriangular_isSimilar`.

## Formalization notes

* In Remark 3.4 (`arXiv:1309.5189v1`, lines 296–317), the second rows of the displayed `2 × 2`
  matrices `P = [[1, 1], [1, 0]]` and `Q = [[1, -1], [1, 0]]` contain a clerical swap of `[0, 1]`
  to `[1, 0]`: as printed, `P * Q ≠ 1` and `P * A * Q ≠ B`
  (`Papers.arxiv_1309_5189.remark34_printed_mul_ne_one`,
  `Papers.arxiv_1309_5189.remark34_printed_not_unitTensor_conj`,
  `Papers.arxiv_1309_5189.remark34_printed_conj_ne_matrixB`). Restoring the intended
  unitriangular second rows `P = [[1, 1], [0, 1]]` and `Q = [[1, -1], [0, 1]]` satisfies
  `P * Q = Q * P = 1`, `P * A * Q = B`, and `N(A) = 1 ≠ 4 = N(B)`
  (`Papers.arxiv_1309_5189.remark34_repaired_mul_eq_one`,
  `Papers.arxiv_1309_5189.remark34_repaired_conj_eq_matrixB`,
  `Papers.arxiv_1309_5189.remark34_isSimilar_and_nnz_ne`).
* Following Definition 3.5 (`arXiv:1309.5189v1`, lines 327 and 332), where a triangular tensor is
  defined as one that is *either* upper or lower triangular, line 332 writes *"Clearly, a
  triangular tensor is both an upper and a low triangular tensor"*. Taken literally, this conflates
  the disjunction defining triangular tensors with the conjunction characterizing diagonal tensors
  (`Papers.arxiv_1309_5189.upperNotLowerTensor_isTriangular_not_both`,
  `Papers.arxiv_1309_5189.exists_isTriangular_not_upper_and_lower`); the sharp equivalence is
  `Papers.arxiv_1309_5189.isDiagonal_iff_isUpperTriangular_and_isLowerTriangular`.
-/

public section

namespace Papers.arxiv_1309_5189

open Hypermatrix
open scoped Matrix

/-! ### Zero-nonzero indicator `Z(a)` and zero-nonzero pattern `Z(A)` (`main.tex`, line 227) -/

section ZeroPattern

/-- Scalar zero-nonzero indicator `Z(a)`: equals `0` if `a = 0` and `1` if `a ≠ 0`. -/
noncomputable def zeroOneIndicator {R : Type*} [Zero R] [One R] (a : R) : R :=
  by classical exact if a = 0 then 0 else 1

theorem zeroOneIndicator_def {R : Type*} [Zero R] [One R] (a : R) :
    zeroOneIndicator a = (by classical exact if a = 0 then 0 else 1) := by rfl

@[simp, grind =] theorem zeroOneIndicator_zero {R : Type*} [Zero R] [One R] :
    zeroOneIndicator (0 : R) = 0 := by
  classical simp [zeroOneIndicator_def]

/-- For any nonzero scalar `a ≠ 0`, `zeroOneIndicator a = 1`. -/
theorem zeroOneIndicator_of_ne_zero {R : Type*} [Zero R] [One R] {a : R} (ha : a ≠ 0) :
    zeroOneIndicator a = 1 := by
  classical simp [zeroOneIndicator_def, ha]

@[simp] theorem zeroOneIndicator_idem {R : Type*} [Zero R] [One R] (a : R) :
    zeroOneIndicator (zeroOneIndicator a) = zeroOneIndicator a := by
  classical
  rw [zeroOneIndicator_def, zeroOneIndicator_def]
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, ↓reduceIte]
    split_ifs with h10
    · exact h10.symm
    · rfl

/-- When `1 ≠ 0` in `R`, `zeroOneIndicator a = 0` if and only if `a = 0`. -/
theorem zeroOneIndicator_eq_zero_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {a : R} :
    zeroOneIndicator a = 0 ↔ a = 0 := by
  classical
  rw [zeroOneIndicator_def]
  split_ifs with ha
  · exact ⟨fun _ ↦ ha, fun _ ↦ rfl⟩
  · exact ⟨fun h10 ↦ absurd h10 (NeZero.ne (1 : R)), fun h0 ↦ absurd h0 ha⟩

/-- When `1 ≠ 0` in `R`, `zeroOneIndicator a = 1` if and only if `a ≠ 0`. -/
theorem zeroOneIndicator_eq_one_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)] {a : R} :
    zeroOneIndicator a = 1 ↔ a ≠ 0 := by
  classical
  rw [zeroOneIndicator_def]
  split_ifs with ha
  · exact ⟨fun h01 ↦ absurd h01.symm (NeZero.ne (1 : R)), fun hne ↦ absurd ha hne⟩
  · exact ⟨fun _ ↦ ha, fun _ ↦ rfl⟩

/-- The zero-nonzero pattern `Z(A)` of an order-`m` hypermatrix `A`, obtained by replacing every
nonzero entry of `A` by `1` and leaving zero entries as `0`. -/
noncomputable def zeroPattern {m : ℕ} {V R : Type*} [Zero R] [One R]
    (A : Hypermatrix m V R) : Hypermatrix m V R :=
  fun idx ↦ zeroOneIndicator (A idx)

theorem zeroPattern_def {m : ℕ} {V R : Type*} [Zero R] [One R] (A : Hypermatrix m V R) :
    zeroPattern A = fun idx ↦ zeroOneIndicator (A idx) := by rfl

@[simp, grind =] theorem zeroPattern_apply {m : ℕ} {V R : Type*} [Zero R] [One R]
    (A : Hypermatrix m V R) (idx : Fin m → V) :
    zeroPattern A idx = zeroOneIndicator (A idx) := by rfl

@[simp] theorem zeroPattern_zero {m : ℕ} {V R : Type*} [Zero R] [One R] :
    zeroPattern (0 : Hypermatrix m V R) = 0 := by
  funext idx; simp

@[simp] theorem zeroPattern_idem {m : ℕ} {V R : Type*} [Zero R] [One R]
    (A : Hypermatrix m V R) : zeroPattern (zeroPattern A) = zeroPattern A := by
  funext idx; simp

/-- When `1 ≠ 0` in `R`, `zeroPattern A idx = 0` if and only if `A idx = 0`. -/
theorem zeroPattern_apply_eq_zero_iff {m : ℕ} {V R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (A : Hypermatrix m V R) (idx : Fin m → V) :
    zeroPattern A idx = 0 ↔ A idx = 0 :=
  zeroOneIndicator_eq_zero_iff

/-- When `1 ≠ 0` in `R`, two hypermatrices have the same zero-nonzero pattern if and only if they
have the exact same zero entries. -/
theorem zeroPattern_eq_iff {m : ℕ} {V R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {A B : Hypermatrix m V R} :
    zeroPattern A = zeroPattern B ↔ ∀ idx : Fin m → V, A idx = 0 ↔ B idx = 0 := by
  constructor
  · intro h idx
    have hidx := congrFun h idx
    rw [← zeroPattern_apply_eq_zero_iff A idx, ← zeroPattern_apply_eq_zero_iff B idx, hidx]
  · intro h
    funext idx
    classical
    simp only [zeroPattern_apply, zeroOneIndicator_def, h idx]

/-- Compatibility between `zeroPattern` on order-`2` hypermatrices and `matZeroPattern`. -/
@[simp] theorem toMatrix_zeroPattern_ofMatrix {V R : Type*} [Zero R] [One R] (M : Matrix V V R) :
    toMatrix (zeroPattern (ofMatrix M)) = matZeroPattern M := by
  ext i j; simp [zeroOneIndicator_def]

end ZeroPattern

/-! ### Diagonal and permutational similarity on `Z(A)` (Lemma 3.1, Theorem 3.2) -/

section PatternSimilarity

/-- **Zero-pattern invariance under diagonal similarity**: for `1 ≤ m` over a commutative domain,
diagonally similar order-`m` hypermatrices have identical zero-nonzero patterns. -/
theorem IsDiagSimilar.zeroPattern_eq {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [NoZeroDivisors R] (hm : 1 ≤ m) {A B : Hypermatrix m V R}
    (hAB : IsDiagSimilar A B) :
    zeroPattern A = zeroPattern B := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact Subsingleton.elim _ _
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨d, hd, rfl⟩ := (isDiagSimilar_iff_exists_diagonal A B).mp hAB
    rw [zeroPattern_eq_iff]
    intro idx
    rw [Nat.add_sub_cancel, matrixConj_diagonal_apply hd A idx]
    have hinv_ne : Ring.inverse (d (idx 0)) ≠ 0 := by
      intro h0
      have h1 := Ring.mul_inverse_cancel (d (idx 0)) (hd (idx 0))
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    have hpow_ne : Ring.inverse (d (idx 0)) ^ r ≠ 0 := pow_ne_zero r hinv_ne
    have hprod_ne : (∏ k : Fin r, d (idx k.succ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hd (idx k.succ)).ne_zero
    have hscale_ne : Ring.inverse (d (idx 0)) ^ r * (∏ k : Fin r, d (idx k.succ)) ≠ 0 :=
      mul_ne_zero hpow_ne hprod_ne
    rw [mul_assoc, mul_eq_zero, or_iff_left hscale_ne]

/-- Complex `Fin n` specialization: diagonally similar complex tensors of order `m ≥ 3` have
equal zero-nonzero patterns `Z(A) = Z(B)`. -/
theorem zeroPattern_eq_of_isDiagSimilar_complex {m n : ℕ} (hm : 3 ≤ m)
    {A B : Hypermatrix m (Fin n) ℂ} (hAB : IsDiagSimilar A B) :
    zeroPattern A = zeroPattern B :=
  hAB.zeroPattern_eq (by omega)

/-- Permutation conjugation commutes with taking the zero-nonzero pattern (`1 ≤ m`). -/
theorem zeroPattern_matrixConj_permMatrix {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (hm : 1 ≤ m) (σ : Equiv.Perm V) (C : Hypermatrix m V R) :
    zeroPattern (matrixConj (σ.permMatrix R) C (σ.permMatrix R)ᵀ) =
      matrixConj (σ.permMatrix R) (zeroPattern C) (σ.permMatrix R)ᵀ := by
  funext idx
  rw [zeroPattern_apply, matrixConj_permMatrix_apply hm, matrixConj_permMatrix_apply hm,
    zeroPattern_apply]

/-- Permutational similarity (`1 ≤ m`) is preserved under taking zero-nonzero patterns. -/
theorem IsPermSimilar.zeroPattern {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (hm : 1 ≤ m) {A B : Hypermatrix m V R} (hAB : IsPermSimilar A B) :
    IsPermSimilar (zeroPattern A) (zeroPattern B) := by
  rw [isPermSimilar_iff] at hAB ⊢
  rcases hAB with ⟨σ, rfl⟩
  exact ⟨σ, zeroPattern_matrixConj_permMatrix hm σ A⟩

/-- **Zero-nonzero patterns of similar hypermatrices are permutationally similar** (`3 ≤ m`):
over any commutative domain, if `A` and `B` are similar order-`m` hypermatrices with `3 ≤ m`, then
`zeroPattern A` and `zeroPattern B` are permutationally similar. -/
theorem IsSimilar.isPermSimilar_zeroPattern {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [NoZeroDivisors R] (hm : 3 ≤ m) {A B : Hypermatrix m V R}
    (hAB : IsSimilar A B) :
    IsPermSimilar (zeroPattern A) (zeroPattern B) := by
  obtain ⟨C, hAC, hBC⟩ := hAB.exists_isDiagSimilar_and_isPermSimilar hm
  rw [hAC.zeroPattern_eq (by omega)]
  exact (isPermSimilar_equivalence (by omega)).symm (hBC.zeroPattern (by omega))

/-- Complex `Fin n` specialization: if two order-`m` (`3 ≤ m`), dimension-`n` complex tensors `A`
and `B` are similar, then `Z(A)` and `Z(B)` are permutationally similar. -/
theorem isPermSimilar_zeroPattern_of_isSimilar_complex {m n : ℕ} (hm : 3 ≤ m)
    {A B : Hypermatrix m (Fin n) ℂ} (hAB : IsSimilar A B) :
    IsPermSimilar (zeroPattern A) (zeroPattern B) :=
  hAB.isPermSimilar_zeroPattern hm

end PatternSimilarity

/-! ### Nonzero entry count `N(A)` and invariance under similarity (Corollary 3.3) -/

section NonzeroCount

/-- The number `N(A)` of nonzero entries of a finite-dimensional order-`m` hypermatrix `A`. -/
noncomputable def nnz {m : ℕ} {V R : Type*} [Fintype V] [Zero R] (A : Hypermatrix m V R) : ℕ :=
  by classical exact (Finset.univ.filter fun idx : Fin m → V ↦ A idx ≠ 0).card

theorem nnz_def {m : ℕ} {V R : Type*} [Fintype V] [Zero R] (A : Hypermatrix m V R) :
    nnz A = (by classical exact (Finset.univ.filter fun idx : Fin m → V ↦ A idx ≠ 0).card) := by
  rfl

@[simp, grind =] theorem nnz_zero {m : ℕ} {V R : Type*} [Fintype V] [Zero R] :
    nnz (0 : Hypermatrix m V R) = 0 := by
  classical simp [nnz_def]

/-- Every order-`m` hypermatrix on `V` has at most `Fintype.card V ^ m` nonzero entries. -/
theorem nnz_le_card_pow {m : ℕ} {V R : Type*} [Fintype V] [Zero R] (A : Hypermatrix m V R) :
    nnz A ≤ Fintype.card V ^ m := by
  classical
  rw [nnz_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- When `1 ≠ 0` in `R`, `allOnesTensor m V` has `Fintype.card V ^ m` nonzero entries. -/
theorem nnz_allOnesTensor {m : ℕ} {V R : Type*} [Fintype V] [Zero R] [One R] [NeZero (1 : R)] :
    nnz (allOnesTensor m V : Hypermatrix m V R) = Fintype.card V ^ m := by
  classical
  rw [nnz_def]
  simp [NeZero.ne (1 : R)]

/-- When `1 ≠ 0` in `R`, `zeroPattern A` has the exact same number of nonzero entries as `A`. -/
theorem nnz_zeroPattern {m : ℕ} {V R : Type*} [Fintype V] [Zero R] [One R] [NeZero (1 : R)]
    (A : Hypermatrix m V R) :
    nnz (zeroPattern A) = nnz A := by
  classical
  simp only [nnz_def, zeroPattern_apply, ne_eq, zeroOneIndicator_eq_zero_iff]

/-- Permutationally similar hypermatrices (`1 ≤ m`) have the same number of nonzero entries. -/
theorem IsPermSimilar.nnz_eq {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (hm : 1 ≤ m) {A B : Hypermatrix m V R} (hAB : IsPermSimilar A B) :
    nnz A = nnz B := by
  rw [isPermSimilar_iff] at hAB
  rcases hAB with ⟨σ, rfl⟩
  classical
  rw [nnz_def, nnz_def]
  let e : (Fin m → V) ≃ (Fin m → V) := Equiv.arrowCongr (Equiv.refl (Fin m)) σ
  symm
  refine Finset.card_bij (fun idx _ ↦ e idx) ?_ ?_ ?_
  · intro idx hidx
    rw [Finset.mem_filter] at hidx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq : matrixConj (σ.permMatrix R) A (σ.permMatrix R)ᵀ idx = A (e idx) :=
      matrixConj_permMatrix_apply hm σ A idx
    rw [← heq]
    exact hidx.2
  · intro idx₁ _ idx₂ _ h
    exact e.injective h
  · intro idx hidx
    rw [Finset.mem_filter] at hidx
    refine ⟨e.symm idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply idx⟩
    rw [matrixConj_permMatrix_apply hm σ A (e.symm idx)]
    change A (e (e.symm idx)) ≠ 0
    rw [e.apply_symm_apply]
    exact hidx.2

/-- **Invariance of the nonzero entry count under tensor similarity** (`3 ≤ m`): over any
commutative domain, similar hypermatrices of order `m ≥ 3` satisfy `nnz A = nnz B`. -/
theorem IsSimilar.nnz_eq {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [NoZeroDivisors R] (hm : 3 ≤ m) {A B : Hypermatrix m V R} (hAB : IsSimilar A B) :
    nnz A = nnz B := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · rw [Subsingleton.elim A B]
  · rw [← nnz_zeroPattern A, ← nnz_zeroPattern B]
    exact (hAB.isPermSimilar_zeroPattern hm).nnz_eq (by omega)

/-- Complex `Fin n` specialization: similar complex tensors of order `m ≥ 3` have the same number
of nonzero entries `N(A) = N(B)`. -/
theorem nnz_eq_of_isSimilar_complex {m n : ℕ} (hm : 3 ≤ m) {A B : Hypermatrix m (Fin n) ℂ}
    (hAB : IsSimilar A B) :
    nnz A = nnz B :=
  hAB.nnz_eq hm

end NonzeroCount

/-! ### Order-`2` counterexample for `N(A) = N(B)`: printed discrepancy and repair (Remark 3.4) -/

section Remark34OrderTwo

/-- The literally printed matrix `P = [[1, 1], [1, 0]]` in the `m = 2` nonzero-count example. -/
def remark34PrintedP : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 0]]
theorem remark34PrintedP_def : remark34PrintedP = Matrix.of ![![1, 1], ![1, 0]] := by rfl

/-- The literally printed matrix `Q = [[1, -1], [1, 0]]` in the `m = 2` nonzero-count example. -/
def remark34PrintedQ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![1, 0]]
theorem remark34PrintedQ_def : remark34PrintedQ = Matrix.of ![![1, -1], ![1, 0]] := by rfl

/-- The `2 × 2` nilpotent matrix `A = [[0, 0], [1, 0]]` with a single nonzero entry. -/
def remark34MatrixA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
theorem remark34MatrixA_def : remark34MatrixA = Matrix.of ![![0, 0], ![1, 0]] := by rfl

/-- The `2 × 2` matrix `B = [[1, -1], [1, -1]]` with four nonzero entries. -/
def remark34MatrixB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![1, -1]]
theorem remark34MatrixB_def : remark34MatrixB = Matrix.of ![![1, -1], ![1, -1]] := by rfl

/-- As literally printed, `remark34PrintedP * remark34PrintedQ` has `(0, 0)`-entry `2 ≠ 1`, so it
is not the identity matrix. -/
theorem remark34_printed_mul_ne_one : remark34PrintedP * remark34PrintedQ ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [remark34PrintedP_def, remark34PrintedQ_def, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Consequently, the literally printed pair `(remark34PrintedP, remark34PrintedQ)` does not fix
`unitTensor 2 (Fin 2)` under `matrixConj`. -/
theorem remark34_printed_not_unitTensor_conj :
    matrixConj remark34PrintedP (unitTensor 2 (Fin 2)) remark34PrintedQ ≠
      unitTensor 2 (Fin 2) := by
  rw [ne_eq, matrixConj_unitTensor_two_eq_iff]
  rintro ⟨h, -⟩
  exact remark34_printed_mul_ne_one h

/-- Likewise, `remark34PrintedP * remark34MatrixA * remark34PrintedQ` has `(1, 0)`-entry `0 ≠ 1`,
so it does not equal `remark34MatrixB`. -/
theorem remark34_printed_conj_ne_matrixB :
    remark34PrintedP * remark34MatrixA * remark34PrintedQ ≠ remark34MatrixB := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  norm_num [remark34PrintedP_def, remark34PrintedQ_def, remark34MatrixA_def, remark34MatrixB_def,
    Matrix.mul_apply, Fin.sum_univ_two] at h10

/-- Repaired upper-unitriangular matrix `P = [[1, 1], [0, 1]]` restoring `[0, 1]` in row `2`. -/
def remark34RepairedP : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
theorem remark34RepairedP_def : remark34RepairedP = Matrix.of ![![1, 1], ![0, 1]] := by rfl

/-- Repaired inverse matrix `Q = [[1, -1], [0, 1]]` restoring `[0, 1]` in row `2`. -/
def remark34RepairedQ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![0, 1]]
theorem remark34RepairedQ_def : remark34RepairedQ = Matrix.of ![![1, -1], ![0, 1]] := by rfl

/-- The repaired matrices `remark34RepairedP` and `remark34RepairedQ` are two-sided inverses. -/
theorem remark34_repaired_mul_eq_one :
    remark34RepairedP * remark34RepairedQ = 1 ∧ remark34RepairedQ * remark34RepairedP = 1 := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [remark34RepairedP_def, remark34RepairedQ_def, Matrix.mul_apply, Fin.sum_univ_two])

/-- Conjugating `remark34MatrixA` by `(remark34RepairedP, remark34RepairedQ)` yields
`remark34MatrixB`. -/
theorem remark34_repaired_conj_eq_matrixB :
    remark34RepairedP * remark34MatrixA * remark34RepairedQ = remark34MatrixB := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [remark34RepairedP_def, remark34RepairedQ_def, remark34MatrixA_def,
      remark34MatrixB_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- At order `m = 2`, `ofMatrix remark34MatrixA` and `ofMatrix remark34MatrixB` are similar
hypermatrices, yet `nnz (ofMatrix remark34MatrixA) = 1` and `nnz (ofMatrix remark34MatrixB) = 4`,
demonstrating that invariance of `nnz` fails at `m = 2`. -/
theorem remark34_isSimilar_and_nnz_ne :
    IsSimilar (ofMatrix remark34MatrixA) (ofMatrix remark34MatrixB) ∧
      nnz (ofMatrix remark34MatrixA) = 1 ∧
      nnz (ofMatrix remark34MatrixB) = 4 ∧
      nnz (ofMatrix remark34MatrixA) ≠ nnz (ofMatrix remark34MatrixB) := by
  have hSim : IsSimilar (ofMatrix remark34MatrixA) (ofMatrix remark34MatrixB) := by
    rw [isSimilar_iff]
    refine ⟨remark34RepairedP, remark34RepairedQ, ?_, ?_⟩
    · exact (matrixConj_unitTensor_two_eq_iff _ _).mpr remark34_repaired_mul_eq_one
    · rw [← ofMatrix_toMatrix (matrixConj remark34RepairedP (ofMatrix remark34MatrixA)
        remark34RepairedQ), toMatrix_matrixConj_ofMatrix, remark34_repaired_conj_eq_matrixB]
  have hnnzA : nnz (ofMatrix remark34MatrixA) = 1 := by
    classical
    rw [nnz_def]
    have hset : (Finset.univ.filter fun idx : Fin 2 → Fin 2 ↦
        ofMatrix remark34MatrixA idx ≠ 0) = {![1, 0]} := by
      rw [Finset.ext_iff]
      intro idx
      obtain ⟨i, j, rfl⟩ : ∃ i j : Fin 2, ![i, j] = idx :=
        ⟨idx 0, idx 1, funext fun k ↦ by fin_cases k <;> rfl⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, ofMatrix_apply, remark34MatrixA_def]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hset, Finset.card_singleton]
  have hnnzB : nnz (ofMatrix remark34MatrixB) = 4 := by
    classical
    rw [nnz_def]
    have hset : (Finset.univ.filter fun idx : Fin 2 → Fin 2 ↦
        ofMatrix remark34MatrixB idx ≠ 0) = Finset.univ := by
      rw [Finset.eq_univ_iff_forall]
      intro idx
      obtain ⟨i, j, rfl⟩ : ∃ i j : Fin 2, ![i, j] = idx :=
        ⟨idx 0, idx 1, funext fun k ↦ by fin_cases k <;> rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [ofMatrix_apply, remark34MatrixB_def]
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hset, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num
  exact ⟨hSim, hnnzA, hnnzB, by omega⟩

end Remark34OrderTwo

/-! ### Upper, lower, triangular, and diagonal hypermatrices (Definition 3.5 & line 332) -/

section TriangularAndDiagonal

/-- An order-`m` hypermatrix `A` is **upper triangular** if `A idx = 0` whenever some positive-mode
coordinate `idx k` (`0 < k`) is strictly smaller than the leading coordinate `idx 0`
(i.e. `min {i_2, ..., i_m} < i_1`). -/
def IsUpperTriangular {m : ℕ} {V R : Type*} [LT V] [Zero R] (A : Hypermatrix m V R) : Prop :=
  ∀ idx : Fin m → V, (∃ (h0 : 0 < m) (k : Fin m), 0 < (k : ℕ) ∧ idx k < idx ⟨0, h0⟩) → A idx = 0

theorem isUpperTriangular_def {m : ℕ} {V R : Type*} [LT V] [Zero R] (A : Hypermatrix m V R) :
    IsUpperTriangular A =
      ∀ idx : Fin m → V,
        (∃ (h0 : 0 < m) (k : Fin m), 0 < (k : ℕ) ∧ idx k < idx ⟨0, h0⟩) → A idx = 0 := by rfl

@[simp, grind =] theorem isUpperTriangular_iff {m : ℕ} {V R : Type*} [LT V] [Zero R]
    (A : Hypermatrix m V R) :
    IsUpperTriangular A ↔
      ∀ idx : Fin m → V,
        (∃ (h0 : 0 < m) (k : Fin m), 0 < (k : ℕ) ∧ idx k < idx ⟨0, h0⟩) → A idx = 0 := by rfl

/-- Over a linear order for `2 ≤ m`, `IsUpperTriangular A` is equivalent to the literal tail-minimum
condition `min {idx k | 0 < k} < idx 0 → A idx = 0`. -/
theorem isUpperTriangular_iff_inf'_lt {m : ℕ} {V R : Type*} [LinearOrder V] [Zero R]
    (hm : 2 ≤ m) (A : Hypermatrix m V R) :
    IsUpperTriangular A ↔
      ∀ idx : Fin m → V,
        (Finset.univ.filter fun k : Fin m ↦ 0 < (k : ℕ)).inf'
          (Finset.filter_nonempty_iff.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, Nat.zero_lt_one⟩)
          idx < idx ⟨0, by omega⟩ → A idx = 0 := by
  rw [isUpperTriangular_iff]
  constructor
  · intro hA idx hlt
    rw [Finset.inf'_lt_iff] at hlt
    rcases hlt with ⟨k, hk_mem, hk_lt⟩
    exact hA idx ⟨by omega, k, (Finset.mem_filter.mp hk_mem).2, hk_lt⟩
  · intro hA idx ⟨h0, k, hk_pos, hk_lt⟩
    apply hA idx
    rw [Finset.inf'_lt_iff]
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos⟩, hk_lt⟩

/-- An order-`m` hypermatrix `A` is **lower triangular** if `A idx = 0` whenever some positive-mode
coordinate `idx k` (`0 < k`) is strictly greater than the leading coordinate `idx 0`
(i.e. `max {i_2, ..., i_m} > i_1`). -/
def IsLowerTriangular {m : ℕ} {V R : Type*} [LT V] [Zero R] (A : Hypermatrix m V R) : Prop :=
  ∀ idx : Fin m → V, (∃ (h0 : 0 < m) (k : Fin m), 0 < (k : ℕ) ∧ idx ⟨0, h0⟩ < idx k) → A idx = 0

theorem isLowerTriangular_def {m : ℕ} {V R : Type*} [LT V] [Zero R] (A : Hypermatrix m V R) :
    IsLowerTriangular A =
      ∀ idx : Fin m → V,
        (∃ (h0 : 0 < m) (k : Fin m), 0 < (k : ℕ) ∧ idx ⟨0, h0⟩ < idx k) → A idx = 0 := by rfl

@[simp, grind =] theorem isLowerTriangular_iff {m : ℕ} {V R : Type*} [LT V] [Zero R]
    (A : Hypermatrix m V R) :
    IsLowerTriangular A ↔
      ∀ idx : Fin m → V,
        (∃ (h0 : 0 < m) (k : Fin m), 0 < (k : ℕ) ∧ idx ⟨0, h0⟩ < idx k) → A idx = 0 := by rfl

/-- Over a linear order for `2 ≤ m`, `IsLowerTriangular A` is equivalent to the literal tail-maximum
condition `idx 0 < max {idx k | 0 < k} → A idx = 0`. -/
theorem isLowerTriangular_iff_lt_sup' {m : ℕ} {V R : Type*} [LinearOrder V] [Zero R]
    (hm : 2 ≤ m) (A : Hypermatrix m V R) :
    IsLowerTriangular A ↔
      ∀ idx : Fin m → V,
        idx ⟨0, by omega⟩ <
          (Finset.univ.filter fun k : Fin m ↦ 0 < (k : ℕ)).sup'
            (Finset.filter_nonempty_iff.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, Nat.zero_lt_one⟩)
            idx → A idx = 0 := by
  rw [isLowerTriangular_iff]
  constructor
  · intro hA idx hlt
    rw [Finset.lt_sup'_iff] at hlt
    rcases hlt with ⟨k, hk_mem, hk_lt⟩
    exact hA idx ⟨by omega, k, (Finset.mem_filter.mp hk_mem).2, hk_lt⟩
  · intro hA idx ⟨h0, k, hk_pos, hk_lt⟩
    apply hA idx
    rw [Finset.lt_sup'_iff]
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos⟩, hk_lt⟩

/-- An order-`m` hypermatrix `A` is **triangular** if it is either upper triangular or lower
triangular. -/
def IsTriangular {m : ℕ} {V R : Type*} [LT V] [Zero R] (A : Hypermatrix m V R) : Prop :=
  IsUpperTriangular A ∨ IsLowerTriangular A

theorem isTriangular_def {m : ℕ} {V R : Type*} [LT V] [Zero R] (A : Hypermatrix m V R) :
    IsTriangular A = (IsUpperTriangular A ∨ IsLowerTriangular A) := by rfl

@[simp, grind =] theorem isTriangular_iff {m : ℕ} {V R : Type*} [LT V] [Zero R]
    (A : Hypermatrix m V R) :
    IsTriangular A ↔ IsUpperTriangular A ∨ IsLowerTriangular A := by rfl

/-- An order-`m` hypermatrix `A` is **diagonal** if every off-diagonal entry (`idx k ≠ idx 0`)
vanishes. -/
def IsDiagonal {m : ℕ} {V R : Type*} [Zero R] (A : Hypermatrix m V R) : Prop :=
  ∀ idx : Fin m → V, (∃ (h0 : 0 < m) (k : Fin m), idx k ≠ idx ⟨0, h0⟩) → A idx = 0

theorem isDiagonal_def {m : ℕ} {V R : Type*} [Zero R] (A : Hypermatrix m V R) :
    IsDiagonal A =
      ∀ idx : Fin m → V, (∃ (h0 : 0 < m) (k : Fin m), idx k ≠ idx ⟨0, h0⟩) → A idx = 0 := by rfl

@[simp, grind =] theorem isDiagonal_iff {m : ℕ} {V R : Type*} [Zero R] (A : Hypermatrix m V R) :
    IsDiagonal A ↔
      ∀ idx : Fin m → V, (∃ (h0 : 0 < m) (k : Fin m), idx k ≠ idx ⟨0, h0⟩) → A idx = 0 := by rfl

/-- Every `diagonalTensor m d` satisfies `IsDiagonal`. -/
theorem isDiagonal_diagonalTensor {m : ℕ} {V R : Type*} [DecidableEq V] [Zero R] (d : V → R) :
    IsDiagonal (diagonalTensor m d) := by
  intro idx ⟨h0, k, hk⟩
  exact diagonalTensor_apply_of_ne d hk

/-- Every `unitTensor m V` satisfies `IsDiagonal`. -/
theorem isDiagonal_unitTensor {m : ℕ} {V R : Type*} [DecidableEq V] [Zero R] [One R] :
    IsDiagonal (unitTensor m V : Hypermatrix m V R) := by
  rw [unitTensor_def]
  exact isDiagonal_diagonalTensor _

/-- An order-`2` hypermatrix `ofMatrix M` is diagonal if and only if `M.IsDiag`. -/
theorem isDiagonal_ofMatrix_iff {V R : Type*} [Zero R] (M : Matrix V V R) :
    IsDiagonal (ofMatrix M) ↔ M.IsDiag := by
  rw [isDiagonal_iff]
  constructor
  · intro hM i j hij
    exact hM ![i, j] ⟨Nat.zero_lt_two, 1, hij.symm⟩
  · intro hM idx ⟨h0, k, hk⟩
    have h0_eq : (⟨0, h0⟩ : Fin 2) = 0 := rfl
    rw [h0_eq] at hk
    fin_cases k
    · exact absurd rfl hk
    · exact hM hk.symm

/-- An order-`2` hypermatrix `ofMatrix M` is upper triangular if and only if `M.IsUpperTriangular`.
-/
theorem ofMatrix_isUpperTriangular_iff {V R : Type*} [LT V] [Zero R] (M : Matrix V V R) :
    IsUpperTriangular (ofMatrix M) ↔ M.IsUpperTriangular := by
  rw [isUpperTriangular_iff]
  constructor
  · intro hM i j hji
    exact hM ![i, j] ⟨Nat.zero_lt_two, 1, Nat.zero_lt_one, hji⟩
  · intro hM idx ⟨h0, k, hk_pos, hk_lt⟩
    have h0_eq : (⟨0, h0⟩ : Fin 2) = 0 := rfl
    rw [h0_eq] at hk_lt
    fin_cases k
    · exact absurd hk_pos (lt_irrefl 0)
    · exact hM hk_lt

/-- Concrete `m = 3, n = 2` complex hypermatrix with sole nonzero entry `1` at `![0, 1, 1]`, which
is upper triangular (hence triangular) without being lower triangular. -/
def upperNotLowerTensor : Hypermatrix 3 (Fin 2) ℂ :=
  fun idx ↦ if idx = ![0, 1, 1] then 1 else 0

theorem upperNotLowerTensor_def :
    upperNotLowerTensor = fun idx ↦ if idx = ![0, 1, 1] then (1 : ℂ) else 0 := by rfl

/-- `upperNotLowerTensor` is triangular (`IsUpperTriangular`) yet not both upper and lower
triangular (`¬ IsLowerTriangular`). -/
theorem upperNotLowerTensor_isTriangular_not_both :
    IsTriangular upperNotLowerTensor ∧
      ¬ (IsUpperTriangular upperNotLowerTensor ∧ IsLowerTriangular upperNotLowerTensor) := by
  have hUpper : IsUpperTriangular upperNotLowerTensor := by
    intro idx ⟨h0, k, _, hk_lt⟩
    rw [upperNotLowerTensor_def]
    dsimp only
    split_ifs with hidx
    · subst hidx
      have h0_eq : (⟨0, h0⟩ : Fin 3) = 0 := rfl
      rw [h0_eq] at hk_lt
      exact absurd hk_lt (Fin.not_lt_zero _)
    · rfl
  have hNotLower : ¬ IsLowerTriangular upperNotLowerTensor := by
    intro hLower
    have hzero := hLower ![0, 1, 1] ⟨Nat.zero_lt_succ 2, 1, Nat.zero_lt_one, by decide⟩
    rw [upperNotLowerTensor_def] at hzero
    norm_num at hzero
  exact ⟨Or.inl hUpper, fun ⟨_, hLower⟩ ↦ hNotLower hLower⟩

/-- For every order `m ≥ 3` and dimension `n ≥ 2`, there exists a complex triangular hypermatrix
that is not simultaneously upper and lower triangular. -/
theorem exists_isTriangular_not_upper_and_lower {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ∃ A : Hypermatrix m (Fin n) ℂ,
      IsTriangular A ∧ ¬ (IsUpperTriangular A ∧ IsLowerTriangular A) := by
  let idx₀ : Fin m → Fin n := fun k ↦ if (k : ℕ) = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let A : Hypermatrix m (Fin n) ℂ := fun idx ↦ if idx = idx₀ then 1 else 0
  have hUpper : IsUpperTriangular A := by
    intro idx ⟨h0, k, _, hk_lt⟩
    dsimp only [A]
    split_ifs with hidx
    · subst hidx
      have h0_val : (idx₀ ⟨0, h0⟩ : ℕ) = 0 := by simp [idx₀]
      rw [Fin.lt_def, h0_val] at hk_lt
      omega
    · rfl
  have hNotLower : ¬ IsLowerTriangular A := by
    intro hLower
    have hk_lt : idx₀ ⟨0, by omega⟩ < idx₀ ⟨1, by omega⟩ := by
      simp [Fin.lt_def, idx₀]
    have hzero := hLower idx₀ ⟨by omega, ⟨1, by omega⟩, Nat.zero_lt_one, hk_lt⟩
    simp [A] at hzero
  exact ⟨A, Or.inl hUpper, fun ⟨_, hLower⟩ ↦ hNotLower hLower⟩

/-- Refutation of the universal claim that every triangular complex tensor (`m ≥ 3`, `n ≥ 2`) is
both upper and lower triangular. -/
theorem not_forall_isTriangular_imp_upper_and_lower {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ¬ ∀ A : Hypermatrix m (Fin n) ℂ,
      IsTriangular A → IsUpperTriangular A ∧ IsLowerTriangular A := by
  intro hall
  obtain ⟨A, hTri, hNotBoth⟩ := exists_isTriangular_not_upper_and_lower hm hn
  exact hNotBoth (hall A hTri)

/-- **Sharp characterization of diagonal hypermatrices**: over any linearly ordered index type `V`,
an order-`m` hypermatrix is diagonal if and only if it is both upper triangular and lower
triangular. -/
theorem isDiagonal_iff_isUpperTriangular_and_isLowerTriangular {m : ℕ} {V R : Type*}
    [LinearOrder V] [Zero R] {A : Hypermatrix m V R} :
    IsDiagonal A ↔ IsUpperTriangular A ∧ IsLowerTriangular A := by
  rw [isDiagonal_iff, isUpperTriangular_iff, isLowerTriangular_iff]
  constructor
  · intro hDiag
    refine ⟨fun idx ⟨h0, k, _, hlt⟩ ↦ hDiag idx ⟨h0, k, ne_of_lt hlt⟩,
      fun idx ⟨h0, k, _, hlt⟩ ↦ hDiag idx ⟨h0, k, ne_of_gt hlt⟩⟩
  · rintro ⟨hU, hL⟩ idx ⟨h0, k, hne⟩
    have hk_pos : 0 < (k : ℕ) :=
      Nat.pos_of_ne_zero fun hk0 ↦ hne (congrArg idx (Fin.ext hk0))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hU idx ⟨h0, k, hk_pos, hlt⟩
    · exact hL idx ⟨h0, k, hk_pos, hgt⟩

end TriangularAndDiagonal

/-! ### Stability of diagonal hypermatrices under similarity (Corollary 3.6) -/

section DiagonalStability

/-- When `1 ≠ 0` in `R`, `zeroPattern A` is diagonal if and only if `A` is diagonal. -/
theorem zeroPattern_isDiagonal_iff {m : ℕ} {V R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {A : Hypermatrix m V R} :
    IsDiagonal (zeroPattern A) ↔ IsDiagonal A := by
  simp only [isDiagonal_iff, zeroPattern_apply_eq_zero_iff]

/-- Permutational similarity preserves diagonal hypermatrices. -/
theorem IsPermSimilar.isDiagonal {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    {A B : Hypermatrix m V R} (hAB : IsPermSimilar A B) (hA : IsDiagonal A) :
    IsDiagonal B := by
  cases m with
  | zero =>
    intro _ ⟨h0, _⟩
    exact absurd h0 (lt_irrefl 0)
  | succ r =>
    rw [isPermSimilar_iff] at hAB
    rcases hAB with ⟨σ, rfl⟩
    intro idx ⟨h0, k, hk⟩
    rw [matrixConj_permMatrix_apply (Nat.succ_pos r)]
    exact hA (σ ∘ idx) ⟨h0, k, σ.injective.ne hk⟩

/-- **Stability of diagonal hypermatrices under similarity** (`3 ≤ m`): over any commutative domain,
if `A` and `B` are similar order-`m` hypermatrices (`3 ≤ m`) and `A` is diagonal, then `B` is
diagonal. -/
theorem IsSimilar.isDiagonal {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [NoZeroDivisors R] (hm : 3 ≤ m) {A B : Hypermatrix m V R} (hAB : IsSimilar A B)
    (hA : IsDiagonal A) :
    IsDiagonal B := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · intro _ _; exact Subsingleton.elim _ _
  · rw [← zeroPattern_isDiagonal_iff] at hA ⊢
    exact (hAB.isPermSimilar_zeroPattern hm).isDiagonal hA

/-- Complex `Fin n` specialization: any complex tensor of order `m ≥ 3` similar to a diagonal
tensor is itself diagonal. -/
theorem isDiagonal_of_isSimilar_complex {m n : ℕ} (hm : 3 ≤ m) {A B : Hypermatrix m (Fin n) ℂ}
    (hAB : IsSimilar A B) (hA : IsDiagonal A) :
    IsDiagonal B :=
  hAB.isDiagonal hm hA

end DiagonalStability

/-! ### Order-`2` diagonalizability vs. non-diagonality (Remark 3.7) -/

section OrderTwoDiagonalizability

/-- **Real spectral diagonalization**: every real symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ`
is conjugate via an invertible real matrix `P` to a real diagonal matrix `D`. -/
theorem isSymm_exists_isDiag_conj_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    ∃ P D : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ D.IsDiag ∧ A = P * D * P⁻¹ := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U := hHerm.eigenvectorUnitary
  let P : Matrix (Fin n) (Fin n) ℝ := U
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hHerm.eigenvalues
  have hPPstar : P * star P = 1 := Unitary.coe_mul_star_self U
  have hUnit : IsUnit P := IsUnit.of_mul_eq_one (star P) hPPstar
  have hPinv : P⁻¹ = star P := Matrix.inv_eq_right_inv hPPstar
  have hSpec := hHerm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hSpec
  refine ⟨P, D, hUnit, Matrix.isDiag_diagonal _, ?_⟩
  rw [hPinv]
  simpa [P, D] using hSpec

/-- **Diagonalizability under `n` distinct eigenvalues**: if `A : Matrix (Fin n) (Fin n) ℝ` has `n`
distinct real eigenvalues `μ : Fin n → ℝ`, then `A = P * Matrix.diagonal μ * P⁻¹` for an invertible
real matrix `P`. -/
theorem exists_diagonal_conj_of_distinct_eigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {μ : Fin n → ℝ} (hμ_inj : Function.Injective μ)
    (hμ_eig : ∀ i : Fin n, Module.End.HasEigenvalue (Matrix.toLin' A) (μ i)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ A = P * Matrix.diagonal μ * P⁻¹ := by
  have hex (i : Fin n) : ∃ v : Fin n → ℝ, Module.End.HasEigenvector (Matrix.toLin' A) (μ i) v :=
    (hμ_eig i).exists_hasEigenvector
  let v : Fin n → Fin n → ℝ := fun i ↦ Classical.choose (hex i)
  have hv (i : Fin n) : Module.End.HasEigenvector (Matrix.toLin' A) (μ i) (v i) :=
    Classical.choose_spec (hex i)
  have hv_lin : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) μ hμ_inj v hv
  let b : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_lin (by simp)
  have hb_coe : (b : Fin n → Fin n → ℝ) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hv_lin (by simp)
  let bStd : Module.Basis (Fin n) ℝ (Fin n → ℝ) := Pi.basisFun ℝ (Fin n)
  let P : Matrix (Fin n) (Fin n) ℝ := bStd.toMatrix b
  have hP_mul_flip : P * b.toMatrix bStd = 1 := Module.Basis.toMatrix_mul_toMatrix_flip bStd b
  have hP_unit : IsUnit P := IsUnit.of_mul_eq_one _ hP_mul_flip
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  have hP_entry (i j : Fin n) : P i j = v j i := by
    change bStd.repr (b j) i = v j i
    rw [hb_coe]
    rfl
  have hAP : A * P = P * Matrix.diagonal μ := by
    ext i j
    have hv_eq : A *ᵥ v j = μ j • v j := by
      simpa [Matrix.toLin'_apply] using (hv j).apply_eq_smul
    have hij := congrFun hv_eq i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hij
    rw [Matrix.mul_apply, Matrix.mul_diagonal, hP_entry]
    calc
      (∑ k : Fin n, A i k * P k j) = ∑ k : Fin n, A i k * v j k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hP_entry]
      _ = μ j * v j i := hij
      _ = v j i * μ j := mul_comm _ _
  refine ⟨P, hP_unit, ?_⟩
  calc
    A = A * (P * P⁻¹) := by rw [P.mul_nonsing_inv hdet, Matrix.mul_one]
    _ = (A * P) * P⁻¹ := (Matrix.mul_assoc A P P⁻¹).symm
    _ = P * Matrix.diagonal μ * P⁻¹ := by rw [hAP]

end OrderTwoDiagonalizability

section OrderTwoDiagonalSimilarityAndJordan

/-- Conjugation `A = P * B * P⁻¹` by a unit matrix `P` over a commutative ring induces order-`2`
hypermatrix similarity `IsSimilar (ofMatrix A) (ofMatrix B)`. -/
theorem isSimilar_ofMatrix_of_conj {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {A B P : Matrix V V R} (hP : IsUnit P) (hAB : A = P * B * P⁻¹) :
    IsSimilar (ofMatrix A) (ofMatrix B) := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinvP : P⁻¹ * P = 1 := P.nonsing_inv_mul hdet
  have hPPinv : P * P⁻¹ = 1 := P.mul_nonsing_inv hdet
  rw [isSimilar_iff]
  refine ⟨P⁻¹, P, (matrixConj_unitTensor_two_eq_iff P⁻¹ P).mpr ⟨hPinvP, hPPinv⟩, ?_⟩
  rw [← ofMatrix_toMatrix (matrixConj P⁻¹ (ofMatrix A) P), toMatrix_matrixConj_ofMatrix, hAB]
  have hsimp : P⁻¹ * (P * B * P⁻¹) * P = B := by
    calc
      P⁻¹ * (P * B * P⁻¹) * P = (P⁻¹ * P) * B * (P⁻¹ * P) := by simp [Matrix.mul_assoc]
      _ = B := by rw [hPinvP, Matrix.one_mul, Matrix.mul_one]
  rw [hsimp]

private lemma isSimilar_ofMatrix_map_ofReal_of_conj {n : ℕ} {A B P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P) (hAB : A = P * B * P⁻¹) :
    IsSimilar (ofMatrix (A.map Complex.ofReal)) (ofMatrix (B.map Complex.ofReal)) := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let φ : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    Complex.ofRealHom.mapMatrix
  have hcoe (M : Matrix (Fin n) (Fin n) ℝ) : M.map Complex.ofReal = φ M := rfl
  have hPC : IsUnit (φ P) := hP.map φ
  have hdetC : IsUnit (φ P).det := (Matrix.isUnit_iff_isUnit_det (φ P)).mp hPC
  have hPinvC : φ (P⁻¹) = (φ P)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← map_mul, P.mul_nonsing_inv hdet, map_one]
  have hABC : φ A = φ P * φ B * (φ P)⁻¹ := by
    rw [← hPinvC, ← map_mul, ← map_mul, ← hAB]
  rw [hcoe A, hcoe B]
  exact isSimilar_ofMatrix_of_conj hPC hABC

/-- Every real symmetric `n × n` matrix is order-`2` tensor-similar (both over `ℝ` and after
complexification over `ℂ`) to a diagonal hypermatrix. -/
theorem exists_isDiagonal_isSimilar_of_isSymm_real {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    ∃ D : Matrix (Fin n) (Fin n) ℝ,
      IsDiagonal (ofMatrix D) ∧ IsSimilar (ofMatrix A) (ofMatrix D) ∧
        IsDiagonal (ofMatrix (D.map Complex.ofReal)) ∧
        IsSimilar (ofMatrix (A.map Complex.ofReal)) (ofMatrix (D.map Complex.ofReal)) := by
  obtain ⟨P, D, hP, hD, hAD⟩ := isSymm_exists_isDiag_conj_real hA
  have hDC : (D.map Complex.ofReal).IsDiag := by
    intro i j hij
    simp [hD hij]
  exact ⟨D, (isDiagonal_ofMatrix_iff D).mpr hD, isSimilar_ofMatrix_of_conj hP hAD,
    (isDiagonal_ofMatrix_iff _).mpr hDC, isSimilar_ofMatrix_map_ofReal_of_conj hP hAD⟩

/-- Concrete `2 × 2` real symmetric matrix `[[0, 1], [1, 0]]` that is not diagonal. -/
def remark37SymmMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
theorem remark37SymmMatrix_def :
    remark37SymmMatrix = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by rfl

/-- `remark37SymmMatrix` is symmetric and order-`2` similar to a diagonal hypermatrix (both over `ℝ`
and over `ℂ`), yet is not itself diagonal — showing that diagonal stability fails at `m = 2`. -/
theorem remark37_symm_similar_diagonal_not_isDiagonal :
    remark37SymmMatrix.IsSymm ∧
      ¬ IsDiagonal (ofMatrix remark37SymmMatrix) ∧
      ¬ IsDiagonal (ofMatrix (remark37SymmMatrix.map Complex.ofReal)) ∧
      ∃ D : Matrix (Fin 2) (Fin 2) ℝ,
        IsDiagonal (ofMatrix D) ∧ IsSimilar (ofMatrix remark37SymmMatrix) (ofMatrix D) ∧
          IsDiagonal (ofMatrix (D.map Complex.ofReal)) ∧
          IsSimilar (ofMatrix (remark37SymmMatrix.map Complex.ofReal))
            (ofMatrix (D.map Complex.ofReal)) := by
  have hSymm : remark37SymmMatrix.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [remark37SymmMatrix_def]
  have hNotDiagR : ¬ IsDiagonal (ofMatrix remark37SymmMatrix) := by
    rw [isDiagonal_ofMatrix_iff]
    intro hD
    have h01 := hD (by decide : (0 : Fin 2) ≠ 1)
    norm_num [remark37SymmMatrix_def] at h01
  have hNotDiagC : ¬ IsDiagonal (ofMatrix (remark37SymmMatrix.map Complex.ofReal)) := by
    rw [isDiagonal_ofMatrix_iff]
    intro hD
    have h01 := hD (by decide : (0 : Fin 2) ≠ 1)
    norm_num [remark37SymmMatrix_def] at h01
  exact ⟨hSymm, hNotDiagR, hNotDiagC, exists_isDiagonal_isSimilar_of_isSymm_real hSymm⟩

/-- Concrete `2 × 2` non-symmetric real matrix `[[1, 1], [0, 2]]` with distinct eigenvalues `1, 2`.
-/
def remark37DistinctEigMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 2]]
theorem remark37DistinctEigMatrix_def :
    remark37DistinctEigMatrix = Matrix.of ![![(1 : ℝ), 1], ![0, 2]] := by rfl

/-- `remark37DistinctEigMatrix` has `2` distinct real eigenvalues `1` and `2` and is order-`2`
similar to `Matrix.diagonal ![1, 2]` (over `ℝ` and over `ℂ`), yet is not diagonal. -/
theorem remark37_distinct_eigs_similar_diagonal_not_isDiagonal :
    Function.Injective (![(1 : ℝ), 2]) ∧
      (∀ i : Fin 2,
        Module.End.HasEigenvalue (Matrix.toLin' remark37DistinctEigMatrix) (![(1 : ℝ), 2] i)) ∧
      ¬ IsDiagonal (ofMatrix remark37DistinctEigMatrix) ∧
      ¬ IsDiagonal (ofMatrix (remark37DistinctEigMatrix.map Complex.ofReal)) ∧
      IsSimilar (ofMatrix remark37DistinctEigMatrix) (ofMatrix (Matrix.diagonal ![(1 : ℝ), 2])) ∧
      IsSimilar (ofMatrix (remark37DistinctEigMatrix.map Complex.ofReal))
        (ofMatrix ((Matrix.diagonal ![(1 : ℝ), 2]).map Complex.ofReal)) := by
  have hinj : Function.Injective (![(1 : ℝ), 2]) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · norm_num at hij
    · norm_num at hij
    · rfl
  have heig : ∀ i : Fin 2,
      Module.End.HasEigenvalue (Matrix.toLin' remark37DistinctEigMatrix) (![(1 : ℝ), 2] i) := by
    intro i
    fin_cases i
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![(1 : ℝ), 0])
        (Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩)
      · rw [Module.End.mem_eigenspace_iff]
        ext k; fin_cases k <;>
          norm_num [remark37DistinctEigMatrix_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      · intro h0
        have h00 := congrFun h0 0
        norm_num at h00
    · refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![(1 : ℝ), 1])
        (Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩)
      · rw [Module.End.mem_eigenspace_iff]
        ext k; fin_cases k <;>
          norm_num [remark37DistinctEigMatrix_def, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      · intro h0
        have h00 := congrFun h0 0
        norm_num at h00
  obtain ⟨P, hP, hConj⟩ := exists_diagonal_conj_of_distinct_eigenvalues hinj heig
  have hNotDiagR : ¬ IsDiagonal (ofMatrix remark37DistinctEigMatrix) := by
    rw [isDiagonal_ofMatrix_iff]
    intro hD
    have h01 := hD (by decide : (0 : Fin 2) ≠ 1)
    norm_num [remark37DistinctEigMatrix_def] at h01
  have hNotDiagC : ¬ IsDiagonal (ofMatrix (remark37DistinctEigMatrix.map Complex.ofReal)) := by
    rw [isDiagonal_ofMatrix_iff]
    intro hD
    have h01 := hD (by decide : (0 : Fin 2) ≠ 1)
    norm_num [remark37DistinctEigMatrix_def] at h01
  exact ⟨hinj, heig, hNotDiagR, hNotDiagC, isSimilar_ofMatrix_of_conj hP hConj,
    isSimilar_ofMatrix_map_ofReal_of_conj hP hConj⟩

/-! ### Jordan blocks and the Jordan Canonical Form Theorem (`main.tex`, lines 361–389) -/

/-- Every elementary Jordan block `Matrix.elemJordanBlock k μ`, viewed as an order-`2` hypermatrix,
is upper triangular. -/
theorem isUpperTriangular_ofMatrix_elemJordanBlock {R : Type*} [AddZeroClass R] [One R]
    (k : ℕ) (μ : R) :
    IsUpperTriangular (ofMatrix (Matrix.elemJordanBlock k μ)) :=
  (ofMatrix_isUpperTriangular_iff _).mpr (Matrix.isUpperTriangular_elemJordanBlock k μ)

/-- Every block-diagonal Jordan matrix `Matrix.jordanBlockMatrix sizes eigs hsum`, viewed as an
order-`2` hypermatrix, is upper triangular. -/
theorem isUpperTriangular_ofMatrix_jordanBlockMatrix {R : Type*} [AddZeroClass R] [One R]
    {k n : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → R) (hsum : ∑ b, sizes b = n) :
    IsUpperTriangular (ofMatrix (Matrix.jordanBlockMatrix sizes eigs hsum)) :=
  (ofMatrix_isUpperTriangular_iff _).mpr
    (Matrix.isUpperTriangular_jordanBlockMatrix sizes eigs hsum)

/-- **Complex Jordan Canonical Form in order-`2` tensor form**: every complex matrix
`A : Matrix (Fin n) (Fin n) ℂ` is conjugate via a nonsingular matrix `S` to an upper-triangular
Jordan matrix `J = Matrix.jordanBlockMatrix sizes eigs hsum` with positive block sizes (unique up
to block permutation), and hence `ofMatrix A` is similar to the upper-triangular hypermatrix
`ofMatrix J`. -/
theorem jordan_canonical_form_complex_tensor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) (eigs : Fin k → ℂ)
      (S : Matrix (Fin n) (Fin n) ℂ),
      (∀ b, 0 < sizes b) ∧
      IsUnit S ∧
      A = S * Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹ ∧
      IsUpperTriangular (ofMatrix (Matrix.jordanBlockMatrix sizes eigs hsum)) ∧
      IsSimilar (ofMatrix A) (ofMatrix (Matrix.jordanBlockMatrix sizes eigs hsum)) ∧
      ∀ (k' : ℕ) (sizes' : Fin k' → ℕ) (hsum' : ∑ b, sizes' b = n) (eigs' : Fin k' → ℂ)
        (S' : Matrix (Fin n) (Fin n) ℂ),
        (∀ b, 0 < sizes' b) → IsUnit S' →
        A = S' * Matrix.jordanBlockMatrix sizes' eigs' hsum' * S'⁻¹ →
        ∃ π : Fin k ≃ Fin k', sizes = sizes' ∘ π ∧ eigs = eigs' ∘ π := by
  obtain ⟨k, sizes, hsum, eigs, S, hpos, _, hS, hA, huniq⟩ :=
    Matrix.jordanBlockMatrix_canonical_form_complex A
  exact ⟨k, sizes, hsum, eigs, S, hpos, hS, hA,
    isUpperTriangular_ofMatrix_jordanBlockMatrix sizes eigs hsum,
    isSimilar_ofMatrix_of_conj hS hA, huniq⟩

/-- **Real Jordan Canonical Form under real eigenvalues in order-`2` tensor form**: if every complex
eigenvalue of `A : Matrix (Fin n) (Fin n) ℝ` has zero imaginary part, then `A` is conjugate via a
real nonsingular matrix `S` to a real Jordan matrix `J`, so `ofMatrix A` is similar over `ℝ` to the
upper-triangular hypermatrix `ofMatrix J`. -/
theorem jordan_canonical_form_real_tensor_of_real_eigenvalues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hreal : ∀ z : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) z → z.im = 0) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) (eigs : Fin k → ℝ)
      (S : Matrix (Fin n) (Fin n) ℝ),
      (∀ b, 0 < sizes b) ∧
      IsUnit S ∧
      A = S * Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹ ∧
      IsUpperTriangular (ofMatrix (Matrix.jordanBlockMatrix sizes eigs hsum)) ∧
      IsSimilar (ofMatrix A) (ofMatrix (Matrix.jordanBlockMatrix sizes eigs hsum)) := by
  obtain ⟨k, sizes, hsum, eigs, S, hpos, hS, hA⟩ :=
    Matrix.exists_jordanBlockMatrix_real_of_real_eigenvalues A hreal
  exact ⟨k, sizes, hsum, eigs, S, hpos, hS, hA,
    isUpperTriangular_ofMatrix_jordanBlockMatrix sizes eigs hsum,
    isSimilar_ofMatrix_of_conj hS hA⟩

end OrderTwoDiagonalSimilarityAndJordan

/-! ### Non-extension of the Jordan canonical form to tensors `m ≥ 3` (Remark 3.10) -/

section NonExtensionJordanForm

/-- Every upper-triangular hypermatrix of order `m ≥ 2` and dimension `n ≥ 2` has strictly fewer
than `n ^ m` nonzero entries, because at least the entry `(1, 0, ..., 0)` must vanish. -/
theorem nnz_lt_pow_of_isUpperTriangular {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {U : Hypermatrix m (Fin n) ℂ} (hU : IsUpperTriangular U) :
    nnz U < n ^ m := by
  classical
  rw [nnz_def]
  let idx₀ : Fin m → Fin n := fun k ↦ if (k : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hU0 : U idx₀ = 0 := by
    refine hU idx₀ ⟨by omega, ⟨1, by omega⟩, Nat.zero_lt_one, ?_⟩
    simp [Fin.lt_def, idx₀]
  have hssub :
      (Finset.univ.filter fun idx : Fin m → Fin n ↦ U idx ≠ 0) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
    have hmem : idx₀ ∈ Finset.univ.filter (fun idx : Fin m → Fin n ↦ U idx ≠ 0) := by
      rw [heq]; exact Finset.mem_univ idx₀
    exact (Finset.mem_filter.mp hmem).2 hU0
  calc
    (Finset.univ.filter fun idx : Fin m → Fin n ↦ U idx ≠ 0).card <
        (Finset.univ : Finset (Fin m → Fin n)).card := Finset.card_lt_card hssub
    _ = n ^ m := by simp

/-- **Concrete obstruction to upper-triangularizability (`3 ≤ m`, `2 ≤ n`)**: the complex all-ones
tensor `allOnesTensor m (Fin n)` is not similar to any upper-triangular hypermatrix, since
similarity for `m ≥ 3` preserves `nnz = n ^ m` while every upper-triangular hypermatrix has
`nnz < n ^ m`. -/
theorem not_exists_isUpperTriangular_isSimilar_allOnesTensor {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ¬ ∃ U : Hypermatrix m (Fin n) ℂ,
      IsUpperTriangular U ∧ IsSimilar (allOnesTensor m (Fin n) : Hypermatrix m (Fin n) ℂ) U := by
  rintro ⟨U, hU, hSim⟩
  have hnnz_eq : nnz (allOnesTensor m (Fin n) : Hypermatrix m (Fin n) ℂ) = nnz U :=
    hSim.nnz_eq hm
  have hnnz_ones : nnz (allOnesTensor m (Fin n) : Hypermatrix m (Fin n) ℂ) = n ^ m := by
    simpa using (nnz_allOnesTensor (m := m) (V := Fin n) (R := ℂ))
  have hlt : nnz U < n ^ m := nnz_lt_pow_of_isUpperTriangular (by omega) hn hU
  omega

/-- **Failure of tensor Jordan / Schur triangularization for `m ≥ 3` and `n ≥ 2`**: not every
complex order-`m`, dimension-`n` tensor is similar to an upper-triangular tensor. -/
theorem not_forall_exists_isUpperTriangular_isSimilar {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) :
    ¬ ∀ A : Hypermatrix m (Fin n) ℂ,
      ∃ U : Hypermatrix m (Fin n) ℂ, IsUpperTriangular U ∧ IsSimilar A U :=
  fun hall ↦ not_exists_isUpperTriangular_isSimilar_allOnesTensor hm hn
    (hall (allOnesTensor m (Fin n)))

end NonExtensionJordanForm

/-! ### Non-degenerate complex `m = 3, n = 3` joint non-vacuity witness -/

section IntendedDomainWitness

/-- Non-diagonal, non-symmetric order-`3`, dimension-`3` complex hypermatrix with nonzero entries
`3` at `![0, 1, 2]` and `-2` at `![1, 1, 1]`. -/
def intendedWitnessA : Hypermatrix 3 (Fin 3) ℂ :=
  fun idx ↦ if idx = ![0, 1, 2] then 3 else if idx = ![1, 1, 1] then -2 else 0

theorem intendedWitnessA_def :
    intendedWitnessA =
      fun idx ↦ if idx = ![0, 1, 2] then (3 : ℂ) else if idx = ![1, 1, 1] then -2 else 0 := by
  rfl

/-- The `3`-cycle `0 ↦ 1 ↦ 2 ↦ 0` in `Equiv.Perm (Fin 3)`. -/
def intendedPerm : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
theorem intendedPerm_def : intendedPerm = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by rfl

/-- Invertible complex diagonal `3 × 3` matrix `diag(2, i, 1 + i)` with genuinely complex entries.
-/
noncomputable def intendedDiag : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![2, Complex.I, 1 + Complex.I]

theorem intendedDiag_def :
    intendedDiag = Matrix.diagonal ![(2 : ℂ), Complex.I, 1 + Complex.I] := by rfl

/-- Right monomial similarity matrix `Q = D * P_σ` on `Fin 3` over `ℂ`. -/
noncomputable def intendedQ : Matrix (Fin 3) (Fin 3) ℂ :=
  intendedDiag * intendedPerm.permMatrix ℂ

theorem intendedQ_def : intendedQ = intendedDiag * intendedPerm.permMatrix ℂ := by rfl

/-- Companion left monomial similarity matrix `P = P_σ^T * (D⁻¹)^2` fixing `unitTensor 3 (Fin 3)`.
-/
noncomputable def intendedP : Matrix (Fin 3) (Fin 3) ℂ :=
  (intendedPerm.permMatrix ℂ)ᵀ * (intendedDiag⁻¹) ^ 2

theorem intendedP_def : intendedP = (intendedPerm.permMatrix ℂ)ᵀ * (intendedDiag⁻¹) ^ 2 := by rfl

/-- Complex order-`3`, dimension-`3` hypermatrix `B = P A Q` similar to `intendedWitnessA`. -/
noncomputable def intendedWitnessB : Hypermatrix 3 (Fin 3) ℂ :=
  matrixConj intendedP intendedWitnessA intendedQ

theorem intendedWitnessB_def :
    intendedWitnessB = matrixConj intendedP intendedWitnessA intendedQ := by rfl

/-- **Joint intended-domain sanity check (`m = 3, n = 3` over `ℂ`)**: simultaneously verifies
unit-tensor stabilization `P I Q = I`, similarity `IsSimilar A B`, non-diagonality and
non-symmetry of `A`, genuine nontriviality `Z(A) ≠ Z(B)`, permutational similarity of `Z(A)` and
`Z(B)`, and nonzero-entry preservation `N(A) = N(B) = 2`. -/
theorem intendedWitness_joint_nonvacuity :
    matrixConj intendedP (unitTensor 3 (Fin 3)) intendedQ = unitTensor 3 (Fin 3) ∧
      IsSimilar intendedWitnessA intendedWitnessB ∧
      ¬ IsDiagonal intendedWitnessA ∧
      ¬ intendedWitnessA.IsSymmetric ∧
      zeroPattern intendedWitnessA ≠ zeroPattern intendedWitnessB ∧
      IsPermSimilar (zeroPattern intendedWitnessA) (zeroPattern intendedWitnessB) ∧
      nnz intendedWitnessA = nnz intendedWitnessB ∧
      nnz intendedWitnessA = 2 := by
  have hDiag : intendedDiag.IsDiag := by
    rw [intendedDiag_def]
    exact Matrix.isDiag_diagonal _
  have hUnit : IsUnit intendedDiag := by
    rw [intendedDiag_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    fin_cases i
    · exact isUnit_iff_ne_zero.mpr (by norm_num)
    · exact isUnit_iff_ne_zero.mpr Complex.I_ne_zero
    · refine isUnit_iff_ne_zero.mpr (fun h0 ↦ ?_)
      have hre := congrArg Complex.re h0
      norm_num at hre
  have hI : matrixConj intendedP (unitTensor 3 (Fin 3)) intendedQ = unitTensor 3 (Fin 3) :=
    matrixConj_unitTensor_of_perm_and_diag (m := 3) hDiag hUnit intendedQ_def intendedP_def
  have hSim : IsSimilar intendedWitnessA intendedWitnessB :=
    (isSimilar_iff _ _).mpr ⟨intendedP, intendedQ, hI, intendedWitnessB_def⟩
  have hNotDiag : ¬ IsDiagonal intendedWitnessA := by
    intro hD
    have hzero := hD ![0, 1, 2] ⟨Nat.zero_lt_succ 2, 1, by decide⟩
    rw [intendedWitnessA_def] at hzero
    norm_num at hzero
  have hNotSymm : ¬ intendedWitnessA.IsSymmetric := by
    rw [isSymmetric_iff]
    intro hS
    have heq := hS (Equiv.swap 0 1) ![1, 0, 2]
    have hswap : (![1, 0, 2] ∘ Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3) = ![0, 1, 2] := by
      funext k; fin_cases k <;> decide
    have hneq : (![1, 0, 2] : Fin 3 → Fin 3) ≠ ![0, 1, 2] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have hneq2 : (![1, 0, 2] : Fin 3 → Fin 3) ≠ ![1, 1, 1] := by
      intro h; exact absurd (congrFun h 1) (by decide)
    rw [hswap, intendedWitnessA_def] at heq
    simp only [↓reduceIte, hneq, hneq2] at heq
    norm_num at heq
  have hZne : zeroPattern intendedWitnessA ≠ zeroPattern intendedWitnessB := by
    intro hZeq
    let C : Hypermatrix 3 (Fin 3) ℂ := matrixConj ((intendedDiag⁻¹) ^ 2) intendedWitnessA
      intendedDiag
    have hAC_diag : IsDiagSimilar intendedWitnessA C :=
      (isDiagSimilar_iff _ _).mpr ⟨intendedDiag, hDiag, hUnit, rfl⟩
    have hZAC : zeroPattern intendedWitnessA = zeroPattern C :=
      hAC_diag.zeroPattern_eq (by decide)
    have hB_eq : intendedWitnessB =
        matrixConj ((intendedPerm⁻¹).permMatrix ℂ) C ((intendedPerm⁻¹).permMatrix ℂ)ᵀ := by
      rw [intendedWitnessB_def, intendedP_def, intendedQ_def, matrixConj_mul,
        Matrix.transpose_permMatrix]
      have htr : ((intendedPerm⁻¹).permMatrix ℂ)ᵀ = intendedPerm.permMatrix ℂ := by
        rw [Matrix.transpose_permMatrix, inv_inv]
      rw [htr]
    have hval := congrFun hZeq ![2, 2, 2]
    rw [hB_eq, zeroPattern_matrixConj_permMatrix (by decide),
      matrixConj_permMatrix_apply (by decide), ← hZAC] at hval
    have hcomp : ((intendedPerm⁻¹ : Equiv.Perm (Fin 3)) ∘ ![2, 2, 2] : Fin 3 → Fin 3) =
        ![1, 1, 1] := by
      funext k; fin_cases k <;> decide
    rw [hcomp] at hval
    have h222_ne1 : (![2, 2, 2] : Fin 3 → Fin 3) ≠ ![0, 1, 2] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have h222_ne2 : (![2, 2, 2] : Fin 3 → Fin 3) ≠ ![1, 1, 1] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have h111_ne1 : (![1, 1, 1] : Fin 3 → Fin 3) ≠ ![0, 1, 2] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have hA222 : intendedWitnessA ![2, 2, 2] = 0 := by
      rw [intendedWitnessA_def]; simp [h222_ne1, h222_ne2]
    have hA111 : intendedWitnessA ![1, 1, 1] ≠ 0 := by
      rw [intendedWitnessA_def]; simp [h111_ne1]
    rw [zeroPattern_apply, zeroPattern_apply, hA222, zeroOneIndicator_zero,
      zeroOneIndicator_of_ne_zero hA111] at hval
    exact zero_ne_one hval
  have hZperm : IsPermSimilar (zeroPattern intendedWitnessA) (zeroPattern intendedWitnessB) :=
    hSim.isPermSimilar_zeroPattern (by decide)
  have hnnz_eq : nnz intendedWitnessA = nnz intendedWitnessB :=
    hSim.nnz_eq (by decide)
  have hnnzA : nnz intendedWitnessA = 2 := by
    classical
    rw [nnz_def]
    have hpair_ne : (![0, 1, 2] : Fin 3 → Fin 3) ≠ ![1, 1, 1] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    have hset : (Finset.univ.filter fun idx : Fin 3 → Fin 3 ↦ intendedWitnessA idx ≠ 0) =
        {![0, 1, 2], ![1, 1, 1]} := by
      rw [Finset.ext_iff]
      intro idx
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, intendedWitnessA_def]
      by_cases h1 : idx = ![0, 1, 2]
      · subst h1; norm_num
      · by_cases h2 : idx = ![1, 1, 1]
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [hset, Finset.card_pair hpair_ne]
  exact ⟨hI, hSim, hNotDiag, hNotSymm, hZne, hZperm, hnnz_eq, hnnzA⟩

end IntendedDomainWitness

end Papers.arxiv_1309_5189
