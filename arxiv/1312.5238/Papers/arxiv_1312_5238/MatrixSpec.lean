module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Murat Gubes, Durmus Bozkurt, "Positive integer powers of symmetric (0,1)-Heptadiagonal matrix",
arXiv:1312.5238, https://arxiv.org/abs/1312.5238. Original paper copyright (c) 2013-2014 the
authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.TridiagonalToeplitz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric `(0,1)`-Heptadiagonal Matrix Specification, Determinants, and Spectrum

Formalizes Section 1 of Murat Gubes and Durmus Bozkurt, *Positive integer powers of symmetric
`(0,1)`-Heptadiagonal matrix* (`arXiv:1312.5238`), establishing the Kronecker decomposition
`H_{3M} ≅ T_M ⊗ I_3`, the determinant recurrence, the Chebyshev-II characteristic polynomial
formulas, and the complete real eigenvalue classification.

## Main declarations

* `Papers.arxiv_1312_5238.heptaDiag`, `Papers.arxiv_1312_5238.heptaDiag_def`,
  `Papers.arxiv_1312_5238.heptaDiag_apply`, `Papers.arxiv_1312_5238.heptaDiag_transpose`,
  `Papers.arxiv_1312_5238.isSymm_heptaDiag`: the `n × n` symmetric `(0,1)`-heptadiagonal
  matrix `H` with `H_{i,j} = 1` iff `|i - j| = 3`.
* `Papers.arxiv_1312_5238.heptaBlockEquiv`, `Papers.arxiv_1312_5238.heptaBlockEquiv_def`,
  `Papers.arxiv_1312_5238.heptaBlockEquiv_apply`,
  `Papers.arxiv_1312_5238.heptaBlockEquiv_symm_apply`,
  `Papers.arxiv_1312_5238.heptaDiag_eq_reindex_kronecker`,
  `Papers.arxiv_1312_5238.smul_one_add_heptaDiag_eq_reindex_kronecker`,
  `Papers.arxiv_1312_5238.smul_one_sub_heptaDiag_eq_reindex_kronecker`: canonical block index
  equivalence `Fin M × Fin 3 ≃ Fin (3 * M)` and Kronecker decoupling `H_{3M} ≅ T_M ⊗ I_3`.
* `Papers.arxiv_1312_5238.heptaDet`, `Papers.arxiv_1312_5238.tridiagDet`,
  `Papers.arxiv_1312_5238.det_smul_one_sub_heptaDiag_eq_heptaDet`,
  `Papers.arxiv_1312_5238.heptaDet_three_mul`, `Papers.arxiv_1312_5238.tridiagDet_zero`,
  `Papers.arxiv_1312_5238.tridiagDet_one`, `Papers.arxiv_1312_5238.tridiagDet_two`,
  `Papers.arxiv_1312_5238.tridiagDet_succ_succ`,
  `Papers.arxiv_1312_5238.tridiagDet_eq_chebyshevU`,
  `Papers.arxiv_1312_5238.tridiagDet_eq_chebyshevU_div`,
  `Papers.arxiv_1312_5238.heptaDet_eq_chebyshevU`,
  `Papers.arxiv_1312_5238.heptaDet_eq_chebyshevU_div`: determinants `H_n(α)` and `Δ_n(α)`,
  similarity `|λI - H| = H_n(λ)`, factorization `H_{3M}(α) = Δ_M(α)^3`, three-term recurrence, and
  Chebyshev-II representations.
* `Papers.arxiv_1312_5238.chebyshevU_eval_eq_sin_div_sin_arccos`,
  `Papers.arxiv_1312_5238.chebyshevURoot`, `Papers.arxiv_1312_5238.chebyshevURoot_mem_Icc`,
  `Papers.arxiv_1312_5238.chebyshevU_eval_chebyshevURoot`,
  `Papers.arxiv_1312_5238.chebyshevU_eval_eq_zero_iff`,
  `Papers.arxiv_1312_5238.heptaEigenvalue`, `Papers.arxiv_1312_5238.heptaEigenvalue_def`,
  `Papers.arxiv_1312_5238.heptaEigenvalue_three_mul_succ`,
  `Papers.arxiv_1312_5238.heptaEigenvalue_mem_Ioo`,
  `Papers.arxiv_1312_5238.det_heptaEigenvalue_sub_heptaDiag`,
  `Papers.arxiv_1312_5238.det_smul_one_sub_heptaDiag_eq_zero_iff`: trigonometric Chebyshev-II
  representation on `(-1, 1)`, root characterization, and eigenvalues
  `λ_k = 2 cos (3kπ / (n + 3))` (`1 ≤ k ≤ M`).

## Source correspondence

* Equation (1.1): `heptaDiag`, `heptaDiag_apply`, `isSymm_heptaDiag`.
* Equation (1.3): `heptaDet`, `heptaDet_def`.
* Equation (1.4): `tridiagDet`, `tridiagDet_def`.
* Equation (1.5): `det_smul_one_sub_heptaDiag_eq_heptaDet`.
* Equation (1.6): `heptaDet_three_mul`.
* Equation (1.7): `tridiagDet_zero`, `tridiagDet_one`, `tridiagDet_two`, `tridiagDet_succ_succ`.
* Equation (1.8): `tridiagDet_eq_chebyshevU`, `tridiagDet_eq_chebyshevU_div`.
* Equation (1.9): `heptaDet_eq_chebyshevU`, `heptaDet_eq_chebyshevU_div`.
* Equation (1.10): `chebyshevU_eval_eq_sin_div_sin_arccos`.
* Equation (1.11): `chebyshevURoot`, `chebyshevURoot_mem_Icc`, `chebyshevU_eval_chebyshevURoot`,
  `chebyshevU_eval_eq_zero_iff`.
* Equation (1.12): `heptaEigenvalue`, `heptaEigenvalue_three_mul_succ`,
  `heptaEigenvalue_mem_Ioo`, `det_heptaEigenvalue_sub_heptaDiag`,
  `det_smul_one_sub_heptaDiag_eq_zero_iff`.

## Formalization notes

Equation (1.10) is formalized on the open interval `(-1, 1)` where `sin (arccos x) ≠ 0`, avoiding
division by zero at the endpoints `x = ±1` (where Mathlib's `Polynomial.Chebyshev.U_eval_one` and
`Polynomial.Chebyshev.U_eval_neg_one` give `n + 1` and `(-1)^n (n + 1)`). See
`Papers/arxiv_1312_5238/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1312_5238

open Matrix
open scoped Kronecker Matrix

/-! ### 1. Definition and Kronecker Decoupling of `H_n` -/

section Definition

variable (R : Type*) [Zero R] [One R]

/-- The `n × n` symmetric `(0,1)`-heptadiagonal matrix with `1` at `|i - j| = 3` and `0`
elsewhere (Equation (1.1)). -/
@[expose] def heptaDiag (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i : ℕ) + 3 = j ∨ (j : ℕ) + 3 = i then 1 else 0

/-- Definitional expansion of `heptaDiag`. -/
theorem heptaDiag_def (n : ℕ) :
    heptaDiag R n =
      Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 3 = j ∨ (j : ℕ) + 3 = i then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `heptaDiag`. -/
@[simp, grind =]
theorem heptaDiag_apply (n : ℕ) (i j : Fin n) :
    heptaDiag R n i j = if (i : ℕ) + 3 = j ∨ (j : ℕ) + 3 = i then 1 else 0 :=
  rfl

/-- `heptaDiag` equals its own transpose. -/
@[simp]
theorem heptaDiag_transpose (n : ℕ) : (heptaDiag R n)ᵀ = heptaDiag R n := by
  ext i j
  simp only [transpose_apply, heptaDiag_apply, or_comm]

/-- `heptaDiag` is symmetric. -/
theorem isSymm_heptaDiag (n : ℕ) : (heptaDiag R n).IsSymm :=
  heptaDiag_transpose R n

end Definition

/-- Canonical block equivalence `(q, r) ↦ 3 * q + r` identifying `Fin m × Fin 3` with
`Fin (3 * m)`. -/
@[expose] def heptaBlockEquiv (m : ℕ) : Fin m × Fin 3 ≃ Fin (3 * m) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm m 3))

/-- Definitional expansion of `heptaBlockEquiv`. -/
theorem heptaBlockEquiv_def (m : ℕ) :
    heptaBlockEquiv m = finProdFinEquiv.trans (finCongr (Nat.mul_comm m 3)) :=
  rfl

/-- Underlying natural number value of `heptaBlockEquiv m (q, r)`. -/
@[simp, grind =]
theorem heptaBlockEquiv_apply (m : ℕ) (q : Fin m) (r : Fin 3) :
    (heptaBlockEquiv m (q, r) : ℕ) = (r : ℕ) + 3 * (q : ℕ) :=
  rfl

/-- Inverse evaluation of `heptaBlockEquiv`. -/
@[simp, grind =]
theorem heptaBlockEquiv_symm_apply (m : ℕ) (i : Fin (3 * m)) :
    (heptaBlockEquiv m).symm i =
      (⟨(i : ℕ) / 3, Nat.div_lt_of_lt_mul i.isLt⟩, ⟨(i : ℕ) % 3, Nat.mod_lt _ (by omega)⟩) := by
  ext <;> rfl

section KroneckerForm

variable (R : Type*) [Semiring R]

/-- Block decoupling `H_{3m} ≅ T_m ⊗ I_3` under `heptaBlockEquiv m`. -/
theorem heptaDiag_eq_reindex_kronecker (m : ℕ) :
    heptaDiag R (3 * m) =
      Matrix.reindex (heptaBlockEquiv m) (heptaBlockEquiv m)
        (tridiagUnit R m ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) R)) := by
  ext i j
  rw [heptaDiag_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    heptaBlockEquiv_symm_apply, heptaBlockEquiv_symm_apply, tridiagUnit_apply]
  dsimp only
  have hi : 3 * ((i : ℕ) / 3) + (i : ℕ) % 3 = (i : ℕ) := Nat.div_add_mod i 3
  have hj : 3 * ((j : ℕ) / 3) + (j : ℕ) % 3 = (j : ℕ) := Nat.div_add_mod j 3
  have hrm : (i : ℕ) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hsm : (j : ℕ) % 3 < 3 := Nat.mod_lt _ (by omega)
  have hiff : ((i : ℕ) + 3 = (j : ℕ) ∨ (j : ℕ) + 3 = (i : ℕ)) ↔
      (((i : ℕ) / 3 + 1 = (j : ℕ) / 3 ∨ (j : ℕ) / 3 + 1 = (i : ℕ) / 3) ∧
        (i : ℕ) % 3 = (j : ℕ) % 3) := by
    omega
  by_cases hmod : (⟨(i : ℕ) % 3, hrm⟩ : Fin 3) = ⟨(j : ℕ) % 3, hsm⟩
  · have hmod_val : (i : ℕ) % 3 = (j : ℕ) % 3 := Fin.ext_iff.mp hmod
    rw [hmod, Matrix.one_apply_eq, mul_one]
    by_cases hadj : (i : ℕ) / 3 + 1 = (j : ℕ) / 3 ∨ (j : ℕ) / 3 + 1 = (i : ℕ) / 3
    · have hadj' : (i : ℕ) + 3 = (j : ℕ) ∨ (j : ℕ) + 3 = (i : ℕ) := hiff.mpr ⟨hadj, hmod_val⟩
      simp [hadj, hadj']
    · have hadj' : ¬ ((i : ℕ) + 3 = (j : ℕ) ∨ (j : ℕ) + 3 = (i : ℕ)) := fun h ↦
        hadj (hiff.mp h).1
      simp [hadj, hadj']
  · have hmod_val : (i : ℕ) % 3 ≠ (j : ℕ) % 3 := fun h ↦ hmod (Fin.ext h)
    have hnot : ¬ ((i : ℕ) + 3 = (j : ℕ) ∨ (j : ℕ) + 3 = (i : ℕ)) := fun h ↦
      hmod_val (hiff.mp h).2
    rw [Matrix.one_apply_ne hmod, mul_zero]
    simp [hnot]

/-- Shifted sum `αI_{3m} + H_{3m}` reindexes to `(αI_m + T_m) ⊗ I_3`. -/
theorem smul_one_add_heptaDiag_eq_reindex_kronecker (m : ℕ) (α : R) :
    α • (1 : Matrix (Fin (3 * m)) (Fin (3 * m)) R) + heptaDiag R (3 * m) =
      Matrix.reindex (heptaBlockEquiv m) (heptaBlockEquiv m)
        ((α • (1 : Matrix (Fin m) (Fin m) R) + tridiagUnit R m) ⊗ₖ
          (1 : Matrix (Fin 3) (Fin 3) R)) := by
  rw [heptaDiag_eq_reindex_kronecker]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hneq : (i : ℕ) % 3 = (j : ℕ) % 3 → (i : ℕ) / 3 ≠ (j : ℕ) / 3 := fun hm hd ↦
      hij (Fin.ext (by omega))
    by_cases hm : (i : ℕ) % 3 = (j : ℕ) % 3 <;> simp [Matrix.one_apply, hij, hm, hneq]

end KroneckerForm

/-- Shifted difference `αI_{3m} - H_{3m}` reindexes to `(αI_m - T_m) ⊗ I_3`. -/
theorem smul_one_sub_heptaDiag_eq_reindex_kronecker {R : Type*} [Ring R] (m : ℕ) (α : R) :
    α • (1 : Matrix (Fin (3 * m)) (Fin (3 * m)) R) - heptaDiag R (3 * m) =
      Matrix.reindex (heptaBlockEquiv m) (heptaBlockEquiv m)
        ((α • (1 : Matrix (Fin m) (Fin m) R) - tridiagUnit R m) ⊗ₖ
          (1 : Matrix (Fin 3) (Fin 3) R)) := by
  rw [heptaDiag_eq_reindex_kronecker]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hneq : (i : ℕ) % 3 = (j : ℕ) % 3 → (i : ℕ) / 3 ≠ (j : ℕ) / 3 := fun hm hd ↦
      hij (Fin.ext (by omega))
    by_cases hm : (i : ℕ) % 3 = (j : ℕ) % 3 <;> simp [Matrix.one_apply, hij, hm, hneq]

/-! ### 2. Determinants, Recurrence, and Chebyshev-II Characterization -/

section Determinants

variable {R : Type*} [CommRing R]

/-- Determinant `H_n(α) = det (α I_n + H_n)` (Equation (1.3)). -/
@[expose] def heptaDet (n : ℕ) (α : R) : R :=
  (α • (1 : Matrix (Fin n) (Fin n) R) + heptaDiag R n).det

/-- Definitional expansion of `heptaDet`. -/
theorem heptaDet_def (n : ℕ) (α : R) :
    heptaDet n α = (α • (1 : Matrix (Fin n) (Fin n) R) + heptaDiag R n).det :=
  rfl

/-- Tridiagonal determinant `Δ_n(α) = det (α I_n + T_n)` (Equation (1.4)). -/
@[expose] def tridiagDet (n : ℕ) (α : R) : R :=
  (α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n).det

/-- Definitional expansion of `tridiagDet`. -/
theorem tridiagDet_def (n : ℕ) (α : R) :
    tridiagDet n α = (α • (1 : Matrix (Fin n) (Fin n) R) + tridiagUnit R n).det :=
  rfl

/-- Sign-similarity identity `det (λ I_n - H_n) = H_n(λ)` for all `n : ℕ` (Equation (1.5)). -/
theorem det_smul_one_sub_heptaDiag_eq_heptaDet (n : ℕ) (α : R) :
    (α • (1 : Matrix (Fin n) (Fin n) R) - heptaDiag R n).det = heptaDet n α := by
  let D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i : Fin n ↦ (-1 : R) ^ ((i : ℕ) / 3)
  have hDD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [← mul_pow]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hconj : D * (α • (1 : Matrix (Fin n) (Fin n) R) - heptaDiag R n) * D =
      α • (1 : Matrix (Fin n) (Fin n) R) + heptaDiag R n := by
    ext i j
    simp only [D, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, heptaDiag_apply]
    by_cases hij : i = j
    · subst hij
      have hsq : (-1 : R) ^ ((i : ℕ) / 3) * (-1 : R) ^ ((i : ℕ) / 3) = 1 := by
        rw [← mul_pow]; simp
      have hne : ¬ ((i : ℕ) + 3 = i ∨ (i : ℕ) + 3 = i) := by omega
      simp only [Matrix.one_apply_eq, mul_one, hne, ↓reduceIte, sub_zero, add_zero]
      calc
        (-1 : R) ^ ((i : ℕ) / 3) * α * (-1 : R) ^ ((i : ℕ) / 3)
            = α * ((-1 : R) ^ ((i : ℕ) / 3) * (-1 : R) ^ ((i : ℕ) / 3)) := by ring
        _ = α := by rw [hsq, mul_one]
    · simp only [Matrix.one_apply_ne hij, mul_zero, zero_sub, zero_add]
      by_cases hadj : (i : ℕ) + 3 = j ∨ (j : ℕ) + 3 = i
      · simp only [hadj, ↓reduceIte]
        rcases hadj with h1 | h2
        · have hj : (j : ℕ) / 3 = (i : ℕ) / 3 + 1 := by omega
          rw [hj, pow_succ]
          have hsq : (-1 : R) ^ ((i : ℕ) / 3) * (-1 : R) ^ ((i : ℕ) / 3) = 1 := by
            rw [← mul_pow]; simp
          calc
            (-1 : R) ^ ((i : ℕ) / 3) * (-1 : R) * ((-1 : R) ^ ((i : ℕ) / 3) * (-1 : R))
                = (-1 : R) ^ ((i : ℕ) / 3) * (-1 : R) ^ ((i : ℕ) / 3) := by ring
            _ = 1 := hsq
        · have hi : (i : ℕ) / 3 = (j : ℕ) / 3 + 1 := by omega
          rw [hi, pow_succ]
          have hsq : (-1 : R) ^ ((j : ℕ) / 3) * (-1 : R) ^ ((j : ℕ) / 3) = 1 := by
            rw [← mul_pow]; simp
          calc
            (-1 : R) ^ ((j : ℕ) / 3) * (-1 : R) * (-1 : R) * (-1 : R) ^ ((j : ℕ) / 3)
                = (-1 : R) ^ ((j : ℕ) / 3) * (-1 : R) ^ ((j : ℕ) / 3) := by ring
            _ = 1 := hsq
      · simp [hadj]
  have hdet_sq : D.det * D.det = 1 := by
    rw [← Matrix.det_mul, hDD, Matrix.det_one]
  rw [heptaDet_def]
  calc
    (α • (1 : Matrix (Fin n) (Fin n) R) - heptaDiag R n).det
        = (D.det * D.det) * (α • (1 : Matrix (Fin n) (Fin n) R) - heptaDiag R n).det := by
            rw [hdet_sq, one_mul]
    _ = (D * (α • (1 : Matrix (Fin n) (Fin n) R) - heptaDiag R n) * D).det := by
            rw [Matrix.det_mul, Matrix.det_mul]; ring
    _ = (α • (1 : Matrix (Fin n) (Fin n) R) + heptaDiag R n).det := by rw [hconj]

/-- Factorization `H_{3m}(α) = (Δ_m(α))^3` (Equation (1.6)). -/
theorem heptaDet_three_mul (m : ℕ) (α : R) :
    heptaDet (3 * m) α = tridiagDet m α ^ 3 := by
  rw [heptaDet_def, smul_one_add_heptaDiag_eq_reindex_kronecker, Matrix.det_reindex_self,
    Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin, tridiagDet_def]

/-- Base case `Δ_0(α) = 1` (Equation (1.7)). -/
theorem tridiagDet_zero (α : R) : tridiagDet 0 α = 1 :=
  det_smul_one_add_tridiagUnit_zero α

/-- Base case `Δ_1(α) = α` (Equation (1.7)). -/
theorem tridiagDet_one (α : R) : tridiagDet 1 α = α :=
  det_smul_one_add_tridiagUnit_one α

/-- Base case `Δ_2(α) = α^2 - 1` (Equation (1.7)). -/
theorem tridiagDet_two (α : R) : tridiagDet 2 α = α ^ 2 - 1 :=
  det_smul_one_add_tridiagUnit_two α

/-- Three-term recurrence `Δ_{n+2}(α) = α Δ_{n+1}(α) - Δ_n(α)` (Equation (1.7)). -/
theorem tridiagDet_succ_succ (n : ℕ) (α : R) :
    tridiagDet (n + 2) α = α * tridiagDet (n + 1) α - tridiagDet n α :=
  det_smul_one_add_tridiagUnit_succ_succ n α

/-- Evaluation `Δ_m(α) = U_m(⅟2 * α)` whenever `2` is invertible (Equation (1.8)). -/
theorem tridiagDet_eq_chebyshevU [Invertible (2 : R)] (m : ℕ) (α : R) :
    tridiagDet m α = (Polynomial.Chebyshev.U R m).eval (⅟2 * α) :=
  det_smul_one_add_tridiagUnit_eq_chebyshevU m α

/-- Over any field `K` with `2 ≠ 0`, `Δ_m(α) = U_m(α / 2)` (Equation (1.8)). -/
theorem tridiagDet_eq_chebyshevU_div {K : Type*} [Field K] [NeZero (2 : K)]
    (m : ℕ) (α : K) :
    tridiagDet m α = (Polynomial.Chebyshev.U K m).eval (α / 2) :=
  det_smul_one_add_tridiagUnit_eq_chebyshevU_div m α

/-- Evaluation `H_{3m}(α) = (U_m(⅟2 * α))^3` whenever `2` is invertible (Equation (1.9)). -/
theorem heptaDet_eq_chebyshevU [Invertible (2 : R)] (m : ℕ) (α : R) :
    heptaDet (3 * m) α = ((Polynomial.Chebyshev.U R m).eval (⅟2 * α)) ^ 3 := by
  rw [heptaDet_three_mul, tridiagDet_eq_chebyshevU]

/-- Over any field `K` with `2 ≠ 0`, `H_{3m}(α) = (U_m(α / 2))^3` (Equation (1.9)). -/
theorem heptaDet_eq_chebyshevU_div {K : Type*} [Field K] [NeZero (2 : K)]
    (m : ℕ) (α : K) :
    heptaDet (3 * m) α = ((Polynomial.Chebyshev.U K m).eval (α / 2)) ^ 3 := by
  rw [heptaDet_three_mul, tridiagDet_eq_chebyshevU_div]

end Determinants

/-! ### 3. Trigonometric Chebyshev-II Formula, Roots, and Spectrum of `H_{3M}` -/

section Spectrum

/-- Trigonometric formula `U_n(x) = sin ((n + 1) arccos x) / sin (arccos x)` on the open
interval `(-1, 1)` (Equation (1.10)). -/
theorem chebyshevU_eval_eq_sin_div_sin_arccos (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (Polynomial.Chebyshev.U ℝ n).eval x =
      Real.sin (((n : ℝ) + 1) * Real.arccos x) / Real.sin (Real.arccos x) := by
  have hpos : 0 < Real.arccos x := Real.arccos_pos.mpr hx.2
  have hpi : Real.arccos x < Real.pi := Real.arccos_lt_pi.mpr hx.1
  have hsin_ne : Real.sin (Real.arccos x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hpos hpi).ne'
  have hU := Polynomial.Chebyshev.U_real_cos (Real.arccos x) n
  rw [Real.cos_arccos hx.1.le hx.2.le] at hU
  rw [eq_div_iff hsin_ne]
  exact_mod_cast hU

/-- The `k`-th root of `U_m(x)` (`1`-indexed `k`), defined by `cos (k π / (m + 1))`
(Equation (1.11)). -/
@[expose] noncomputable def chebyshevURoot (m k : ℕ) : ℝ :=
  Real.cos ((k : ℝ) * Real.pi / ((m : ℝ) + 1))

/-- Definitional expansion of `chebyshevURoot`. -/
theorem chebyshevURoot_def (m k : ℕ) :
    chebyshevURoot m k = Real.cos ((k : ℝ) * Real.pi / ((m : ℝ) + 1)) :=
  rfl

/-- Every root `chebyshevURoot m k` lies in `[-1, 1]` (Equation (1.11)). -/
theorem chebyshevURoot_mem_Icc (m k : ℕ) : chebyshevURoot m k ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- For `1 ≤ k ≤ m`, `chebyshevURoot m k` is a root of `Polynomial.Chebyshev.U ℝ m`
(Equation (1.11)). -/
theorem chebyshevU_eval_chebyshevURoot {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (Polynomial.Chebyshev.U ℝ m).eval (chebyshevURoot m k) = 0 := by
  have hdiv : tridiagEigenvalue m (k - 1) / 2 = chebyshevURoot m k := by
    rw [tridiagEigenvalue_def, chebyshevURoot_def, Nat.cast_sub hk1, Nat.cast_one]
    ring_nf
  rw [← hdiv]
  exact chebyshevU_eval_tridiagEigenvalue_div_two (by omega)

/-- Complete real root characterization of `U_m(x)`: `U_m(x) = 0` iff `x = chebyshevURoot m k`
for some `1 ≤ k ≤ m` (Equation (1.11)). -/
theorem chebyshevU_eval_eq_zero_iff (m : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ m).eval x = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ x = chebyshevURoot m k := by
  constructor
  · intro hx
    have hdet : ((2 * x) • (1 : Matrix (Fin m) (Fin m) ℝ) - tridiagUnit ℝ m).det = 0 := by
      rw [det_smul_one_sub_tridiagUnit_eq_add, det_smul_one_add_tridiagUnit_eq_chebyshevU_div]
      simpa [mul_div_cancel_left₀ x (two_ne_zero (α := ℝ))] using hx
    obtain ⟨c, hc⟩ := (det_smul_one_sub_tridiagUnit_eq_zero_iff m (2 * x)).mp hdet
    refine ⟨(c : ℕ) + 1, Nat.succ_le_succ (Nat.zero_le _), c.isLt, ?_⟩
    have h1 : x = tridiagEigenvalue m (c : ℕ) / 2 := by linarith
    rw [h1, tridiagEigenvalue_def, chebyshevURoot_def]
    push_cast
    ring
  · rintro ⟨k, hk1, hkm, rfl⟩
    exact chebyshevU_eval_chebyshevURoot hk1 hkm

/-- The `k`-th eigenvalue (`1`-indexed `1 ≤ k ≤ n / 3`) of the `n × n` symmetric
`(0,1)`-heptadiagonal matrix: `λ_k = 2 cos (3 k π / (n + 3))` (Equation (1.12)). -/
@[expose] noncomputable def heptaEigenvalue (n k : ℕ) : ℝ :=
  2 * Real.cos (3 * (k : ℝ) * Real.pi / ((n : ℝ) + 3))

/-- Definitional expansion of `heptaEigenvalue`. -/
theorem heptaEigenvalue_def (n k : ℕ) :
    heptaEigenvalue n k = 2 * Real.cos (3 * (k : ℝ) * Real.pi / ((n : ℝ) + 3)) :=
  rfl

/-- Agreement between `1`-indexed `heptaEigenvalue (3 * M) (c + 1)` and `0`-indexed
`PaperLib.Matrix.tridiagEigenvalue M c`. -/
theorem heptaEigenvalue_three_mul_succ (M c : ℕ) :
    heptaEigenvalue (3 * M) (c + 1) = tridiagEigenvalue M c := by
  rw [heptaEigenvalue_def, tridiagEigenvalue_def]
  have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
  congr 2
  push_cast
  field_simp [hM]

/-- Every eigenvalue `heptaEigenvalue (3 * M) k` (`1 ≤ k ≤ M`) lies strictly in `(-2, 2)`. -/
theorem heptaEigenvalue_mem_Ioo {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    heptaEigenvalue (3 * M) k ∈ Set.Ioo (-2 : ℝ) 2 := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [hk_eq, heptaEigenvalue_three_mul_succ]
  exact tridiagEigenvalue_mem_Ioo (by omega)

/-- For `1 ≤ k ≤ M`, `heptaEigenvalue (3 * M) k` annihilates the characteristic determinant
`det (λ I_{3M} - H_{3M})` (Equation (1.12)). -/
theorem det_heptaEigenvalue_sub_heptaDiag {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    (heptaEigenvalue (3 * M) k • (1 : Matrix (Fin (3 * M)) (Fin (3 * M)) ℝ) -
        heptaDiag ℝ (3 * M)).det = 0 := by
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [det_smul_one_sub_heptaDiag_eq_heptaDet, heptaDet_three_mul, tridiagDet_def,
    ← det_smul_one_sub_tridiagUnit_eq_add, hk_eq, heptaEigenvalue_three_mul_succ,
    det_tridiagEigenvalue_sub_tridiagUnit (by omega), zero_pow (by decide)]

/-- Complete real spectrum of `H_{3M}`: `det (α I_{3M} - H_{3M}) = 0` iff `α` equals
`heptaEigenvalue (3 * M) k` for some `1 ≤ k ≤ M` (Equation (1.12)). -/
theorem det_smul_one_sub_heptaDiag_eq_zero_iff (M : ℕ) (α : ℝ) :
    (α • (1 : Matrix (Fin (3 * M)) (Fin (3 * M)) ℝ) - heptaDiag ℝ (3 * M)).det = 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ α = heptaEigenvalue (3 * M) k := by
  constructor
  · intro hdet
    rw [det_smul_one_sub_heptaDiag_eq_heptaDet, heptaDet_three_mul, tridiagDet_def,
      ← det_smul_one_sub_tridiagUnit_eq_add] at hdet
    have hpow : (α • (1 : Matrix (Fin M) (Fin M) ℝ) - tridiagUnit ℝ M).det = 0 :=
      eq_zero_of_pow_eq_zero hdet
    obtain ⟨c, rfl⟩ := (det_smul_one_sub_tridiagUnit_eq_zero_iff M α).mp hpow
    exact ⟨(c : ℕ) + 1, Nat.succ_le_succ (Nat.zero_le _), c.isLt,
      (heptaEigenvalue_three_mul_succ M (c : ℕ)).symm⟩
  · rintro ⟨k, hk1, hkM, rfl⟩
    exact det_heptaEigenvalue_sub_heptaDiag hk1 hkM

end Spectrum

end Papers.arxiv_1312_5238
