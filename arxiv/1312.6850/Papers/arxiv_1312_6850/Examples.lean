module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Concrete Matrix Examples of Local Homomorphisms

This file formalizes the concrete matrix examples of local homomorphisms and local
`⋆`-homomorphisms from Antonio M. Peralta, *"A note on 2-local representations of C*-algebras"*
(`arXiv:1312.6850v3`):

1. **Unitary equivalence of every `2 × 2` complex matrix to its transpose**
   (`exists_unitary_conj_eq_transpose`): every `A : Matrix (Fin 2) (Fin 2) ℂ` satisfies
   `star U * A * U = Aᵀ` for some `U ∈ Matrix.unitaryGroup (Fin 2) ℂ`. Consequently, the transpose
   map `matrixTwoTransposeMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` is a
   linear local `⋆`-automorphism (hence local `⋆`-homomorphism) and a `⋆`-anti-homomorphism that
   fails to be multiplicative.
2. **Pop's map `M₂(ℂ) → M₄(ℂ)` revisited** (`popMap`): we verify all true properties of Pop's map
   (unital, `⋆`-preserving, Jordan `⋆`-homomorphism, non-multiplicative, and failing to preserve
   zero products on Peralta's matrices `[[1, -1], [1, -1]]` and `[[1, 2], [1, 2]]`). We also
   disprove the claim in Example 3.13 that `popMap` fails to be a local
   `⋆`-homomorphism: for every `X : Matrix (Fin 2) (Fin 2) ℂ`, we construct a unital
   `⋆`-homomorphism `Φ : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ` via
   `popUnitaryStarAlgHom` with `popMap X = Φ X`, and exhibit an explicit orthogonal witness at
   Peralta's test matrix `[[1, 1], [2, 0]]`.

(The real-scalar `C([0, 1], ℝ)` integral local homomorphism counterexample from Section 3 is
provided in `PaperLib.Analysis.BanachAlgebra.NonUnitalGKZ` via `realUnitIntervalIntegral`.)

## Main declarations

In `namespace Papers.«arxiv-1312.6850»`:

* `exists_unitary_conj_eq_transpose`: every `2 × 2` complex matrix is unitarily equivalent to its
  transpose.
* `matrixTwoTransposeMap`: the transpose linear endomorphism on `M₂(ℂ)`, together with
  `matrixTwoTransposeMap_isLocalStarAut`, `matrixTwoTransposeMap_isLocalStarHom`,
  `matrixTwoTransposeMap_isStarAntiHom`, and `matrixTwoTransposeMap_not_mul`.
* `popMap` and `popUnitaryStarAlgHom`: Pop's map `M₂(ℂ) → M₄(ℂ)` and its family of unital
  `⋆`-homomorphisms parametrized by `Matrix.unitaryGroup (Fin 2) ℂ`, together with `popMap_one`,
  `popMap_star`, `popMap_sq`, `popMap_not_mul`, `popMap_not_preservesZeroProducts`,
  `popMap_isLocalStarHom`, and `popMap_witness_starAlgHom`.

## Source correspondence

* Example 3.14 (`main.tex` lines 556–560):
  `exists_unitary_conj_eq_transpose`, `matrixTwoTransposeMap`,
  `matrixTwoTransposeMap_isLocalStarAut`, `matrixTwoTransposeMap_isLocalStarHom`,
  `matrixTwoTransposeMap_isStarAntiHom`, `matrixTwoTransposeMap_not_mul`.
* Example 3.13 (`main.tex` lines 336–553):
  `popMap`, `popMap_one`, `popMap_star`, `popMap_sq`, `popMap_not_mul`,
  `popMap_not_preservesZeroProducts`, `popUnitaryStarAlgHom`, `popMap_isLocalStarHom`,
  `popMap_witness_starAlgHom`.

## Formalization Notes

In Example 3.13 (`main.tex` lines 350–540), the claim that Pop's map
`T : M₂(ℂ) → M₄(ℂ)` is not a local `⋆`-homomorphism (specifically, that no `⋆`-homomorphism agrees
with `T` at `X₀ = [[1, 1], [2, 0]]`) is false: `popMap_isLocalStarHom` proves that every
`X : Matrix (Fin 2) (Fin 2) ℂ` admits a unital `⋆`-homomorphism agreeing with `popMap` at `X`, and
`popMap_witness_starAlgHom` exhibits an explicit unital `⋆`-homomorphism agreeing with `popMap` at
`X₀` and respecting the product `[[1, 1], [0, 1]] * [[1, 1], [0, 0]]`.
-/

public section

namespace Papers.arxiv_1312_6850

open Matrix

/-! ### Helper lemmas for `2 × 2` complex matrices -/

/-- Entrywise constructor for `2 × 2` matrices without nested `!![...]` notation. -/
private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

@[simp]
private lemma mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl

@[simp]
private lemma mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl

@[simp]
private lemma mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl

@[simp]
private lemma mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [RCLike.star_def, Complex.normSq_eq_norm_sq] using Complex.mul_conj z

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]
  exact complex_mul_star_self z

private lemma exists_eigenvalue_mat2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ l : ℂ, (A 0 0 - l) * (A 1 1 - l) - A 0 1 * A 1 0 = 0 := by
  have hroot : ∃ w : ℂ, w ^ 2 = (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 := by
    let p : Polynomial ℂ :=
      Polynomial.X ^ 2 - Polynomial.C ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0)
    have hp : 0 < p.degree := by
      have hdeg : p.degree = (2 : ℕ) := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · simp
        · calc
            (Polynomial.C ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0)).degree ≤ 0 :=
              Polynomial.degree_C_le
            _ < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by simp
      rw [hdeg]
      decide
    obtain ⟨w, hw⟩ := Complex.exists_root hp
    refine ⟨w, ?_⟩
    have hval : w ^ 2 - ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0) = 0 := by
      simpa [p, Polynomial.IsRoot.def] using hw
    exact sub_eq_zero.mp hval
  obtain ⟨w, hw⟩ := hroot
  refine ⟨(A 0 0 + A 1 1 + w) / 2, ?_⟩
  linear_combination hw / 4

private lemma exists_unit_eigenvector_mat2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (l u0 u1 : ℂ),
      ‖u0‖ ^ 2 + ‖u1‖ ^ 2 = 1 ∧
      A 0 0 * u0 + A 0 1 * u1 = l * u0 ∧
      A 1 0 * u0 + A 1 1 * u1 = l * u1 := by
  obtain ⟨l, hl⟩ := exists_eigenvalue_mat2 A
  by_cases h01 : A 0 1 ≠ 0
  · let v0 : ℂ := A 0 1
    let v1 : ℂ := l - A 0 0
    have hr_pos : 0 < ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := by
      have hv0 : 0 < ‖v0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h01)
      positivity
    let r : ℝ := Real.sqrt (‖v0‖ ^ 2 + ‖v1‖ ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hr_pos
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    refine ⟨l, v0 / r, v1 / r, ?_, ?_, ?_⟩
    · simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow]
      rw [← add_div, Real.sq_sqrt hr_pos.le, div_self hr_pos.ne']
    · field_simp [hr_ne]
      dsimp only [v0, v1]
      ring
    · field_simp [hr_ne]
      dsimp only [v0, v1]
      linear_combination -hl
  · push Not at h01
    refine ⟨A 1 1, 0, 1, ?_, ?_, ?_⟩
    · simp
    · simp [h01]
    · simp

private lemma exists_unitary_schur_mat2 (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin 2) ℂ, (star Q * A * Q) 1 0 = 0 := by
  obtain ⟨l, u0, u1, hnorm, heig0, heig1⟩ := exists_unit_eigenvector_mat2 A
  let Q : Matrix (Fin 2) (Fin 2) ℂ := mat2 u0 (-star u1) u1 (star u0)
  have hnormC : star u0 * u0 + star u1 * u1 = 1 := by
    rw [complex_star_mul_self, complex_star_mul_self]
    exact_mod_cast hnorm
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Q, mat2_00, mat2_01, mat2_10, mat2_11,
        star_neg, star_star, mul_neg, neg_mul, neg_neg, ↓reduceIte, zero_ne_one, one_ne_zero]
    · linear_combination hnormC
    · ring
    · ring
    · linear_combination hnormC
  refine ⟨Q, hQ_unit, ?_⟩
  simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Fin.isValue,
    Q, mat2_00, mat2_01, mat2_10, mat2_11, star_neg, star_star]
  have h0 : A 0 0 * u0 + A 0 1 * u1 = l * u0 := heig0
  have h1 : A 1 0 * u0 + A 1 1 * u1 = l * u1 := heig1
  linear_combination (-u1) * h0 + u0 * h1

private lemma exists_unitary_conj_eq_transpose_of_upper
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T 1 0 = 0) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 2) ℂ, star V * T * V = Tᵀ := by
  by_cases hc : T 0 1 = 0
  · refine ⟨1, OneMemClass.one_mem _, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hT, hc]
  · let a : ℂ := T 0 0
    let b : ℂ := T 1 1
    let c : ℂ := T 0 1
    let d : ℂ := a - b
    have hr_pos : 0 < ‖d‖ ^ 2 + ‖c‖ ^ 2 := by
      have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
      positivity
    let r : ℝ := Real.sqrt (‖d‖ ^ 2 + ‖c‖ ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hr_pos
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hstar_c_ne : star c ≠ 0 := by simpa using hc
    let w : ℂ := -(star d * c) / star c
    have hnorm_w : star w * w = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
      calc
        star w * w = (-(d * star c) / c) * (-(star d * c) / star c) := by
          simp [w, star_div₀, star_neg, star_mul, mul_comm]
        _ = (d * star d) * (star c * c) / (c * star c) := by ring
        _ = d * star d := by
          rw [mul_comm (star c) c, mul_div_cancel_right₀ _ (mul_ne_zero hc hstar_c_ne)]
        _ = ((‖d‖ ^ 2 : ℝ) : ℂ) := complex_mul_star_self d
    have hnorm_w' : w * star w = ((‖d‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]
      exact hnorm_w
    have hr_sq : (r : ℂ) * (r : ℂ) = ((‖d‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) := by
      norm_cast
      rw [← sq, Real.sq_sqrt hr_pos.le]
    let V : Matrix (Fin 2) (Fin 2) ℂ :=
      mat2 (star d / r) (star c / r) (star c / r) (star w / r)
    have hsw : star w = -(d * star c) / c := by
      simp [w, star_div₀, star_neg, star_mul, mul_comm]
    have hstar_div_r : ∀ z : ℂ, star (star z / (r : ℂ)) = z / (r : ℂ) := by
      intro z
      rw [star_div₀, star_star]
      simp only [RCLike.star_def, Complex.conj_ofReal]
    have hV_unit : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fin.sum_univ_two,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, V, mat2_00, mat2_01, mat2_10, mat2_11,
          ↓reduceIte, zero_ne_one, one_ne_zero]
      · rw [hstar_div_r d, hstar_div_r c]
        have h1 : (star d / (r : ℂ)) * (d / r) + (star c / r) * (c / r) =
            (star d * d + star c * c) / ((r : ℂ) * r) := by ring
        rw [h1, complex_star_mul_self, complex_star_mul_self, hr_sq]
        norm_cast
        exact div_self hr_pos.ne'
      · rw [hstar_div_r c, hstar_div_r w]
        have h1 : (star d / (r : ℂ)) * (c / r) + (star c / r) * (w / r) =
            (star d * c + star c * w) / ((r : ℂ) * r) := by ring
        rw [h1]
        have hnum : star d * c + star c * w = 0 := by
          dsimp only [w]
          field_simp [hstar_c_ne]
          ring
        rw [hnum, zero_div]
      · rw [hstar_div_r d, hstar_div_r c]
        have h1 : (star c / (r : ℂ)) * (d / r) + (star w / r) * (c / r) =
            (star c * d + star w * c) / ((r : ℂ) * r) := by ring
        rw [h1, hsw]
        have hnum : star c * d + -(d * star c) / c * c = 0 := by
          rw [neg_div, neg_mul, div_mul_cancel₀ _ hc]
          ring
        rw [hnum, zero_div]
      · rw [hstar_div_r c, hstar_div_r w]
        have h1 : (star c / (r : ℂ)) * (c / r) + (star w / r) * (w / r) =
            (star c * c + star w * w) / ((r : ℂ) * r) := by ring
        rw [h1, complex_star_mul_self, hnorm_w, hr_sq, add_comm]
        norm_cast
        exact div_self hr_pos.ne'
    refine ⟨V, hV_unit, ?_⟩
    have hV_star_mul : star V * V = 1 := Unitary.star_mul_self_of_mem hV_unit
    have hTV : T * V = V * Tᵀ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, V, mat2_00, mat2_01, mat2_10, mat2_11, hT,
          mul_zero, zero_mul, zero_add]
      · dsimp only [a, b, c, d]
        field_simp [hr_ne]
      · rw [hsw]
        dsimp only [a, b, c, d]
        field_simp [hr_ne, hc]
        ring
      · dsimp only [a, b, c, d]
        rw [hsw]
        have h10 : T 1 1 * (star c / (r : ℂ)) =
            star c / r * T 0 0 + (-(d * star c) / c) / r * T 0 1 := by
          dsimp only [a, b, c, d]
          field_simp [hr_ne, hc]
          ring
        exact h10
      · ring
    calc
      star V * T * V = star V * (T * V) := by rw [Matrix.mul_assoc]
      _ = star V * (V * Tᵀ) := by rw [hTV]
      _ = (star V * V) * Tᵀ := by rw [← Matrix.mul_assoc]
      _ = Tᵀ := by rw [hV_star_mul, one_mul]

/-! ### Unitary equivalence of `2 × 2` complex matrices to their transposes -/

/-- Every `2 × 2` complex matrix is unitarily equivalent to its transpose. -/
theorem exists_unitary_conj_eq_transpose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, star U * A * U = Aᵀ := by
  obtain ⟨Q, hQ, hT⟩ := exists_unitary_schur_mat2 A
  let T : Matrix (Fin 2) (Fin 2) ℂ := star Q * A * Q
  obtain ⟨V, hV, hVT⟩ := exists_unitary_conj_eq_transpose_of_upper T hT
  have hQ_star_mul : star Q * Q = 1 := Unitary.star_mul_self_of_mem hQ
  have hQ_mul_star : Q * star Q = 1 := Unitary.mul_star_self_of_mem hQ
  have hQt : Qᵀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hmul : Qᵀ * star Qᵀ = (star Q * Q)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
    rw [hmul, hQ_star_mul, Matrix.transpose_one]
  let U : Matrix (Fin 2) (Fin 2) ℂ := Q * V * Qᵀ
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hQ hV) hQt
  refine ⟨U, hU, ?_⟩
  have hstar_Qt : star Qᵀ = (star Q)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_transpose, Matrix.transpose_conjTranspose]
  have hstarU : star U = (star Q)ᵀ * star V * star Q := by
    simp only [U, star_mul, hstar_Qt, Matrix.mul_assoc]
  calc
    star U * A * U
      = (star Q)ᵀ * (star V * (star Q * A * Q) * V) * Qᵀ := by
        rw [hstarU]
        simp only [U, Matrix.mul_assoc]
    _ = (star Q)ᵀ * Tᵀ * Qᵀ := by rw [hVT]
    _ = (Q * T * star Q)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Aᵀ := by
        have hQTQ : Q * T * star Q = A := by
          calc
            Q * T * star Q = (Q * star Q) * A * (Q * star Q) := by
              simp only [T, Matrix.mul_assoc]
            _ = A := by rw [hQ_mul_star, one_mul, mul_one]
        rw [hQTQ]

/-- The transpose `ℂ`-linear endomorphism on `2 × 2` complex matrices. -/
def matrixTwoTransposeMap :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := Aᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

/-- Definitional unfolding of `matrixTwoTransposeMap` as `Matrix.transpose`. -/
theorem matrixTwoTransposeMap_def :
    (matrixTwoTransposeMap : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.transpose := by rfl

@[simp, grind =]
theorem matrixTwoTransposeMap_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    matrixTwoTransposeMap A = Aᵀ := by rfl

/-- The transpose map on `M₂(ℂ)` agrees at every matrix with a `⋆`-automorphism of `M₂(ℂ)`. -/
theorem matrixTwoTransposeMap_isLocalStarAut (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      matrixTwoTransposeMap A = Φ A := by
  obtain ⟨U, hU, hUA⟩ := exists_unitary_conj_eq_transpose A
  refine ⟨(Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ) ⟨U, hU⟩).symm, ?_⟩
  simpa [Unitary.conjStarAlgAut_symm_apply] using hUA.symm

/-- The transpose map on `M₂(ℂ)` is a local non-unital `⋆`-homomorphism. -/
theorem matrixTwoTransposeMap_isLocalStarHom (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →⋆ₙₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      matrixTwoTransposeMap A = Φ A := by
  obtain ⟨Φ, hΦ⟩ := matrixTwoTransposeMap_isLocalStarAut A
  exact ⟨Φ.toNonUnitalStarAlgHom, hΦ⟩

/-- The transpose map on `M₂(ℂ)` is a `⋆`-anti-homomorphism. -/
theorem matrixTwoTransposeMap_isStarAntiHom :
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      matrixTwoTransposeMap (star A) = star (matrixTwoTransposeMap A)) ∧
    (∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      matrixTwoTransposeMap (A * B) =
        matrixTwoTransposeMap B * matrixTwoTransposeMap A) := by
  constructor
  · intro A
    simp only [matrixTwoTransposeMap_apply, Matrix.star_eq_conjTranspose,
      Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose]
  · intro A B
    simp only [matrixTwoTransposeMap_apply, Matrix.transpose_mul]

/-- The transpose map on `M₂(ℂ)` is not multiplicative. -/
theorem matrixTwoTransposeMap_not_mul :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      matrixTwoTransposeMap (A * B) ≠
        matrixTwoTransposeMap A * matrixTwoTransposeMap B := by
  refine ⟨mat2 0 1 0 0, mat2 0 0 0 1, ?_⟩
  intro h
  have h10 := congr_fun (congr_fun h 1) 0
  simp [matrixTwoTransposeMap_apply, Matrix.mul_apply, Fin.sum_univ_two, mat2] at h10

/-! ### Pop's map `M₂(ℂ) → M₄(ℂ)` revisited -/

/-- Interleaved embedding of a pair of `2 × 2` matrices into `M₄(ℂ)`: `X` occupies rows/columns
`{0, 2}` and `Y` occupies rows/columns `{1, 3}`. -/
private def interleave2 (X Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => X 0 0
    | 0, 2 => X 0 1
    | 2, 0 => X 1 0
    | 2, 2 => X 1 1
    | 1, 1 => Y 0 0
    | 1, 3 => Y 0 1
    | 3, 1 => Y 1 0
    | 3, 3 => Y 1 1
    | _, _ => 0

private lemma interleave2_add (X₁ X₂ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    interleave2 (X₁ + X₂) (Y₁ + Y₂) = interleave2 X₁ Y₁ + interleave2 X₂ Y₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [interleave2]

private lemma interleave2_smul (c : ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    interleave2 (c • X) (c • Y) = c • interleave2 X Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [interleave2]

private lemma interleave2_one :
    interleave2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [interleave2]

private lemma interleave2_mul (X₁ X₂ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    interleave2 (X₁ * X₂) (Y₁ * Y₂) = interleave2 X₁ Y₁ * interleave2 X₂ Y₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interleave2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private lemma interleave2_star (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    interleave2 (star X) (star Y) = star (interleave2 X Y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [interleave2]

/-- Pop's linear map `M₂(ℂ) → M₄(ℂ)` interleaving `X` on indices `{0, 2}` and `Xᵀ` on indices
`{1, 3}`. -/
def popMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun X :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => X 0 0
      | 0, 2 => X 0 1
      | 1, 1 => X 0 0
      | 1, 3 => X 1 0
      | 2, 0 => X 1 0
      | 2, 2 => X 1 1
      | 3, 1 => X 0 1
      | 3, 3 => X 1 1
      | _, _ => 0
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' c X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Definitional unfolding of `popMap`. -/
theorem popMap_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    popMap X =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => X 0 0
        | 0, 2 => X 0 1
        | 1, 1 => X 0 0
        | 1, 3 => X 1 0
        | 2, 0 => X 1 0
        | 2, 2 => X 1 1
        | 3, 1 => X 0 1
        | 3, 3 => X 1 1
        | _, _ => 0 := by rfl

@[simp, grind =]
theorem popMap_apply (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    popMap X i j =
      match i, j with
      | 0, 0 => X 0 0
      | 0, 2 => X 0 1
      | 1, 1 => X 0 0
      | 1, 3 => X 1 0
      | 2, 0 => X 1 0
      | 2, 2 => X 1 1
      | 3, 1 => X 0 1
      | 3, 3 => X 1 1
      | _, _ => 0 := by rfl

private lemma popMap_eq_interleave2 (X : Matrix (Fin 2) (Fin 2) ℂ) :
    popMap X = interleave2 X Xᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [popMap_apply, interleave2]

/-- Pop's map is unital. -/
@[simp]
theorem popMap_one : popMap 1 = 1 := by
  rw [popMap_eq_interleave2, Matrix.transpose_one, interleave2_one]

/-- Pop's map preserves the star operation. -/
@[simp]
theorem popMap_star (X : Matrix (Fin 2) (Fin 2) ℂ) :
    popMap (star X) = star (popMap X) := by
  rw [popMap_eq_interleave2, popMap_eq_interleave2, ← interleave2_star,
    Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose]

/-- Pop's map preserves squares (so it is a unital Jordan `⋆`-homomorphism). -/
theorem popMap_sq (X : Matrix (Fin 2) (Fin 2) ℂ) :
    popMap (X * X) = popMap X * popMap X := by
  rw [popMap_eq_interleave2, popMap_eq_interleave2, ← interleave2_mul, Matrix.transpose_mul]

/-- Pop's map is not multiplicative. -/
theorem popMap_not_mul :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, popMap (X * Y) ≠ popMap X * popMap Y := by
  refine ⟨mat2 0 1 0 0, mat2 0 0 0 1, ?_⟩
  intro h
  have h31 := congr_fun (congr_fun h 3) 1
  simp [popMap_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, mat2] at h31

/-- Pop's map fails to preserve zero products on Peralta's matrices
`[[1, -1], [1, -1]]` and `[[1, 2], [1, 2]]`. -/
theorem popMap_not_preservesZeroProducts :
    let a : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => -1
    let b : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 2
    a * b = 0 ∧ popMap a * popMap b ≠ 0 := by
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h11 := congr_fun (congr_fun h 1) 1
    simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_four, Fin.isValue,
      popMap_apply, Matrix.of_apply, mul_zero, zero_add, add_zero] at h11
    norm_num at h11

private lemma interleave2_zero :
    interleave2 (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [interleave2]

private lemma popUnitary_of_eq_interleave2 (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.of fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => Y 0 0
      | 0, 2 => Y 0 1
      | 1, 1 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 0 0
      | 1, 3 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 0 1
      | 2, 0 => Y 1 0
      | 2, 2 => Y 1 1
      | 3, 1 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 1 0
      | 3, 3 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 1 1
      | _, _ => 0) =
      interleave2 Y (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The unital `⋆`-homomorphism `M₂(ℂ) →⋆ₐ[ℂ] M₄(ℂ)` associated to a unitary `2 × 2` matrix `U`,
interleaving `Y` on indices `{0, 2}` and `star U * Y * U` on indices `{1, 3}`. -/
def popUnitaryStarAlgHom (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ where
  toFun Y :=
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Y 0 0
      | 0, 2 => Y 0 1
      | 1, 1 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 0 0
      | 1, 3 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 0 1
      | 2, 0 => Y 1 0
      | 2, 2 => Y 1 1
      | 3, 1 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 1 0
      | 3, 3 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 1 1
      | _, _ => 0
  map_one' := by
    rw [popUnitary_of_eq_interleave2]
    have hU : star (U : Matrix (Fin 2) (Fin 2) ℂ) * U = 1 := Unitary.star_mul_self_of_mem U.2
    rw [mul_one, hU, interleave2_one]
  map_mul' X Y := by
    rw [popUnitary_of_eq_interleave2, popUnitary_of_eq_interleave2,
      popUnitary_of_eq_interleave2]
    have hU : (U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Unitary.mul_star_self_of_mem U.2
    have hconj :
        star (U : Matrix (Fin 2) (Fin 2) ℂ) * (X * Y) * U =
          (star (U : Matrix (Fin 2) (Fin 2) ℂ) * X * U) *
            (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) := by
      calc
        star (U : Matrix (Fin 2) (Fin 2) ℂ) * (X * Y) * U
          = star (U : Matrix (Fin 2) (Fin 2) ℂ) * (X * 1 * Y) * U := by rw [mul_one]
        _ = star (U : Matrix (Fin 2) (Fin 2) ℂ) *
              (X * ((U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ)) * Y) *
              U := by rw [hU]
        _ = (star (U : Matrix (Fin 2) (Fin 2) ℂ) * X * U) *
              (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) := by
            simp only [Matrix.mul_assoc]
    rw [hconj, interleave2_mul]
  map_zero' := by
    rw [popUnitary_of_eq_interleave2]
    rw [mul_zero, zero_mul, interleave2_zero]
  map_add' X Y := by
    rw [popUnitary_of_eq_interleave2, popUnitary_of_eq_interleave2,
      popUnitary_of_eq_interleave2]
    rw [mul_add, add_mul, interleave2_add]
  commutes' c := by
    rw [popUnitary_of_eq_interleave2]
    have hU : star (U : Matrix (Fin 2) (Fin 2) ℂ) * U = 1 := Unitary.star_mul_self_of_mem U.2
    have halg :
        star (U : Matrix (Fin 2) (Fin 2) ℂ) * algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c * U =
          algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]
    rw [halg, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      interleave2_smul, interleave2_one]
  map_star' Y := by
    rw [popUnitary_of_eq_interleave2, popUnitary_of_eq_interleave2]
    have hstar :
        star (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) =
          star (U : Matrix (Fin 2) (Fin 2) ℂ) * star Y * U := by
      simp [Matrix.mul_assoc]
    rw [← interleave2_star, hstar]

/-- Definitional unfolding of `popUnitaryStarAlgHom`. -/
theorem popUnitaryStarAlgHom_def (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    popUnitaryStarAlgHom U Y =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => Y 0 0
        | 0, 2 => Y 0 1
        | 1, 1 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 0 0
        | 1, 3 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 0 1
        | 2, 0 => Y 1 0
        | 2, 2 => Y 1 1
        | 3, 1 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 1 0
        | 3, 3 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 1 1
        | _, _ => 0 := by rfl

@[simp, grind =]
theorem popUnitaryStarAlgHom_apply (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    popUnitaryStarAlgHom U Y i j =
      match i, j with
      | 0, 0 => Y 0 0
      | 0, 2 => Y 0 1
      | 1, 1 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 0 0
      | 1, 3 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 0 1
      | 2, 0 => Y 1 0
      | 2, 2 => Y 1 1
      | 3, 1 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 1 0
      | 3, 3 => (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) 1 1
      | _, _ => 0 := by rfl

private lemma popUnitaryStarAlgHom_eq_interleave2 (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    popUnitaryStarAlgHom U Y =
      interleave2 Y (star (U : Matrix (Fin 2) (Fin 2) ℂ) * Y * U) :=
  popUnitary_of_eq_interleave2 U Y

/-- Pop's map is in fact a local unital `⋆`-homomorphism `M₂(ℂ) → M₄(ℂ)`, refuting the claim in
Example 3.13 that `popMap` fails to be a local `⋆`-homomorphism. -/
theorem popMap_isLocalStarHom (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ Φ : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      popMap X = Φ X := by
  obtain ⟨U, hU, hUX⟩ := exists_unitary_conj_eq_transpose X
  refine ⟨popUnitaryStarAlgHom ⟨U, hU⟩, ?_⟩
  rw [popMap_eq_interleave2, popUnitaryStarAlgHom_eq_interleave2]
  change interleave2 X Xᵀ = interleave2 X (star U * X * U)
  rw [hUX]

/-- Explicit unital `⋆`-homomorphism witness for Peralta's test matrix `X₀ = [[1, 1], [2, 0]]`,
constructed from the orthogonal unitary matrix `U₀ = (1 / √10) • [[-1, -3], [-3, 1]]`, showing
that `Φ₀ X₀ = popMap X₀` and that `Φ₀` respects the product
`[[1, 1], [0, 1]] * [[1, 1], [0, 0]]`. -/
theorem popMap_witness_starAlgHom :
    let X₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 0
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 0
    ∃ Φ₀ : Matrix (Fin 2) (Fin 2) ℂ →⋆ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      Φ₀ X₀ = popMap X₀ ∧ Φ₀ (A₁ * A₂) = Φ₀ A₁ * Φ₀ A₂ := by
  dsimp only
  let s : ℝ := Real.sqrt 10
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq : (s : ℂ) * (s : ℂ) = 10 := by
    norm_cast
    rw [← sq, Real.sq_sqrt (by norm_num)]
  let U₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    mat2 ((-1 : ℂ) / s) ((-3 : ℂ) / s) ((-3 : ℂ) / s) ((1 : ℂ) / s)
  have hstar_U₀ :
      star U₀ = mat2 ((-1 : ℂ) / s) ((-3 : ℂ) / s) ((-3 : ℂ) / s) ((1 : ℂ) / s) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.star_apply, RCLike.star_def, Complex.conj_ofReal]
  have hU₀ : U₀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hstar_U₀]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, U₀, mat2_00, mat2_01, mat2_10, mat2_11, ↓reduceIte, zero_ne_one, one_ne_zero]
    · field_simp [hs_ne]
      linear_combination -hs_sq
    · field_simp [hs_ne]
      ring
    · field_simp [hs_ne]
      ring
    · field_simp [hs_ne]
      linear_combination -hs_sq
  refine ⟨popUnitaryStarAlgHom ⟨U₀, hU₀⟩, ?_, map_mul _ _ _⟩
  let X₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 0
  have hconj : star U₀ * X₀ * U₀ = X₀ᵀ := by
    rw [hstar_U₀]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, U₀, X₀, Matrix.of_apply, mat2_00, mat2_01, mat2_10, mat2_11]
    · field_simp [hs_ne]
      linear_combination -hs_sq
    · field_simp [hs_ne]
      linear_combination -2 * hs_sq
    · field_simp [hs_ne]
      linear_combination -hs_sq
    · field_simp [hs_ne]
      ring
  rw [popUnitaryStarAlgHom_eq_interleave2, popMap_eq_interleave2]
  change interleave2 X₀ (star U₀ * X₀ * U₀) = interleave2 X₀ X₀ᵀ
  rw [hconj]

end Papers.arxiv_1312_6850
