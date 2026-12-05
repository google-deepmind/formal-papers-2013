module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofang Bai, Shuanping Du, and Yu Guo,
   "The automatic additivity of \xi-Lie derivations on von Neumann algebras", arXiv:1302.3927 (v1),
   https://arxiv.org/abs/1302.3927. Original paper copyright (c) 2013 the author(s), licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_1302_3927.XiLieDerivation
public import TauCeti.Analysis.VonNeumannAlgebra.Basic

/-!
# $\xi$-Lie Peirce Bracket Calculus and Peirce Block Preservation

This module develops the $\xi$-Lie bracket calculus on Peirce decompositions relative to orthogonal
and complementary $*$-projections in a concrete von Neumann algebra `M : VonNeumannAlgebra H`, and
establishes that every normalized nonlinear $\xi$-Lie derivation preserves both off-diagonal Peirce
blocks ($\xi \neq 0$) and diagonal Peirce blocks ($\xi \neq 0, 1$) under standard Lean axioms.

## Main declarations

* `VonNeumannAlgebra.xiLie_proj_left_peirce_offDiag`,
  `VonNeumannAlgebra.xiLie_peirce_offDiag_proj_right`,
  `VonNeumannAlgebra.xiLie_peirce_diag_proj_right`,
  `VonNeumannAlgebra.xiLie_proj_left_peirce_diag`,
  `VonNeumannAlgebra.xiLie_peirce_diag_proj_self`,
  `VonNeumannAlgebra.xiLie_proj_self_peirce_diag`,
  `VonNeumannAlgebra.xiLie_peirce_offDiag_same`,
  `VonNeumannAlgebra.xiLie_proj_xiLie_proj_right`,
  `VonNeumannAlgebra.xiLie_xiLie_proj_left_proj_right`,
  `VonNeumannAlgebra.xiLie_proj_add_offDiag`,
  `VonNeumannAlgebra.xiLie_xi_proj_central_proj_right`,
  `VonNeumannAlgebra.xiLie_xi_proj_central_proj_left`,
  `VonNeumannAlgebra.xiLie_proj_left_xi_proj_central`: $\xi$-Lie bracket identities for orthogonal
  $*$-projections, diagonal and off-diagonal Peirce elements, iterated projection brackets, and
  central combinations $(\xi P_i + P_j) Z$.
* `VonNeumannAlgebra.map_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation`,
  `VonNeumannAlgebra.map_one_eq_zero_of_isNonlinearXiLieDerivation`,
  `VonNeumannAlgebra.map_inv_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation`,
  `VonNeumannAlgebra.peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation`,
  `VonNeumannAlgebra.peirce_diag_map_eq_of_isNonlinearXiLieDerivation`: vanishing of a normalized
  nonlinear $\xi$-Lie derivation at $(1 - \xi) P_1$, $1$, and $(1 - \xi)^{-1} P_1$, and
  preservation of the diagonal Peirce blocks $P_i M P_i$ when $\xi \neq 0, 1$.
* `VonNeumannAlgebra.peirce_diag_map_offDiag_eq_zero_of_isNonlinearXiLieDerivation`,
  `VonNeumannAlgebra.map_offDiag_mul_peirce_comm_eq_zero_of_isNonlinearXiLieDerivation_neg_one`,
  `VonNeumannAlgebra.peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation`,
  `VonNeumannAlgebra.peirce_offDiag_map_eq_of_isNonlinearXiLieDerivation`,
  `VonNeumannAlgebra.peirce_map_eq_of_isNonlinearXiLieDerivation`: diagonal corner vanishing on
  off-diagonal Peirce elements, commutator annihilation on the $(1, 1)$-corner at $\xi = -1$,
  preservation of the off-diagonal Peirce blocks $P_i M P_j$ ($i \neq j$) for every $\xi \neq 0$,
  and unified preservation of all four Peirce blocks when $\xi \neq 0, 1$.

## Source correspondence

* Zhaofang Bai, Shuanping Du, and Yu Guo, *The automatic additivity of $\xi$-Lie derivations on
  von Neumann algebras*, `arXiv:1302.3927v1`, Section 3 (`Proof of Theorem 1.2`):
  * Peirce $\xi$-Lie bracket identities used across Claims 1–9 (lines 329–360, 398–403, 431–433,
    447–458, 466–472, 499–504, 524–528): `xiLie_proj_left_peirce_offDiag` through
    `xiLie_proj_left_xi_proj_central`.
  * Proof of Theorem 1.2, Claim 2 and equation (5) (lines 394–420):
    `peirce_diag_map_offDiag_eq_zero_of_isNonlinearXiLieDerivation`,
    `map_offDiag_mul_peirce_comm_eq_zero_of_isNonlinearXiLieDerivation_neg_one`,
    `peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation`,
    `peirce_offDiag_map_eq_of_isNonlinearXiLieDerivation`.
  * Proof of Theorem 1.2, Claim 3 (lines 422–434):
    `map_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation`,
    `map_one_eq_zero_of_isNonlinearXiLieDerivation`,
    `map_inv_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation`,
    `peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation`,
    `peirce_diag_map_eq_of_isNonlinearXiLieDerivation`,
    `peirce_map_eq_of_isNonlinearXiLieDerivation`.
-/

@[expose] public section

open VonNeumannAlgebra

namespace Papers.arxiv_1302_3927

namespace VonNeumannAlgebra

/-! ### Section 1: Internal Peirce Algebra Helpers -/

section PeirceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma proj_mul_symm {P Q : M} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = 0) : Q * P = 0 := by
  have h := congrArg star hPQ
  rwa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq, star_zero] at h

private lemma left_mul_of_peirce {P Q A : M} (hP : IsStarProjection P) (hA : P * A * Q = A) :
    P * A = A := by
  calc P * A = P * (P * A * Q) := by rw [hA]
    _ = (P * P) * A * Q := by simp only [mul_assoc]
    _ = P * A * Q := by rw [hP.isIdempotentElem.eq]
    _ = A := hA

private lemma mul_right_of_peirce {P Q A : M} (hQ : IsStarProjection Q) (hA : P * A * Q = A) :
    A * Q = A := by
  calc A * Q = (P * A * Q) * Q := by rw [hA]
    _ = P * A * (Q * Q) := by simp only [mul_assoc]
    _ = P * A * Q := by rw [hQ.isIdempotentElem.eq]
    _ = A := hA

private lemma peirce_mul_eq_zero {P₁ Q₁ P₂ Q₂ A B : M}
    (hA : P₁ * A * Q₁ = A) (hB : P₂ * B * Q₂ = B) (hQP : Q₁ * P₂ = 0) :
    A * B = 0 := by
  calc A * B = (P₁ * A * Q₁) * (P₂ * B * Q₂) := by rw [hA, hB]
    _ = P₁ * A * (Q₁ * P₂) * B * Q₂ := by simp only [mul_assoc]
    _ = 0 := by rw [hQP, mul_zero, zero_mul, zero_mul]

private lemma peirce_mul_peirce {P Q₁ Q₂ R A B : M}
    (hP : IsStarProjection P) (hR : IsStarProjection R)
    (hA : P * A * Q₁ = A) (hB : Q₂ * B * R = B) :
    P * (A * B) * R = A * B := by
  calc P * (A * B) * R = (P * A) * (B * R) := by simp only [mul_assoc]
    _ = A * B := by rw [left_mul_of_peirce hP hA, mul_right_of_peirce hR hB]

private lemma peirce_corner_eq {P Q : M} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (m : M) :
    P * (P * m * Q) * Q = P * m * Q := by
  calc P * (P * m * Q) * Q = (P * P) * m * (Q * Q) := by simp only [mul_assoc]
    _ = P * m * Q := by rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq]

private lemma peirce_four_sum {P₁ P₂ : M} (hsum : P₁ + P₂ = 1) (X : M) :
    P₁ * X * P₁ + P₁ * X * P₂ + P₂ * X * P₁ + P₂ * X * P₂ = X := by
  calc P₁ * X * P₁ + P₁ * X * P₂ + P₂ * X * P₁ + P₂ * X * P₂
      = (P₁ + P₂) * X * (P₁ + P₂) := by noncomm_ring
    _ = X := by rw [hsum, one_mul, mul_one]

private lemma smul_eq_zero_cancel {c : ℂ} (hc : c ≠ 0) {X : M} (h : c • X = 0) : X = 0 :=
  (smul_eq_zero.mp h).resolve_left hc

end PeirceHelpers

/-! ### Section 2: $\xi$-Lie Peirce Bracket Calculus -/

section XiLiePeirceCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- For orthogonal `$*$-projections` `Pi, Pj : M` and an off-diagonal Peirce element `Mij` with
`Pi * Mij * Pj = Mij`, the left `ξ`-Lie bracket with `Pi` satisfies
`Ring.xiLie ξ Pi Mij = Mij`. -/
theorem xiLie_proj_left_peirce_offDiag
    {Pi Pj Mij : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hMij : Pi * Mij * Pj = Mij) :
    Ring.xiLie ξ Pi Mij = Mij := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  have h2 : Mij * Pi = 0 := by
    calc Mij * Pi = (Pi * Mij * Pj) * Pi := by rw [hMij]
      _ = Pi * Mij * (Pj * Pi) := by simp only [mul_assoc]
      _ = 0 := by rw [hPjPi, mul_zero]
  rw [Ring.xiLie_def, left_mul_of_peirce hPi hMij, h2, smul_zero, sub_zero]

/-- For orthogonal `$*$-projections` `Pi, Pj : M` and an off-diagonal Peirce element `Mij` with
`Pi * Mij * Pj = Mij`, the right `ξ`-Lie bracket with `Pj` satisfies
`Ring.xiLie ξ Mij Pj = Mij`. -/
theorem xiLie_peirce_offDiag_proj_right
    {Pi Pj Mij : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hMij : Pi * Mij * Pj = Mij) :
    Ring.xiLie ξ Mij Pj = Mij := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  have h2 : Pj * Mij = 0 := by
    calc Pj * Mij = Pj * (Pi * Mij * Pj) := by rw [hMij]
      _ = (Pj * Pi) * Mij * Pj := by simp only [mul_assoc]
      _ = 0 := by rw [hPjPi, zero_mul, zero_mul]
  rw [Ring.xiLie_def, mul_right_of_peirce hPj hMij, h2, smul_zero, sub_zero]

/-- For orthogonal `$*$-projections` `Pi, Pj : M` and a diagonal Peirce element `Tii` with
`Pi * Tii * Pi = Tii`, the right `ξ`-Lie bracket with `Pj` vanishes:
`Ring.xiLie ξ Tii Pj = 0`. -/
theorem xiLie_peirce_diag_proj_right
    {Pi Pj Tii : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hTii : Pi * Tii * Pi = Tii) :
    Ring.xiLie ξ Tii Pj = 0 := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  have h1 : Tii * Pj = 0 := by
    calc Tii * Pj = (Pi * Tii * Pi) * Pj := by rw [hTii]
      _ = Pi * Tii * (Pi * Pj) := by simp only [mul_assoc]
      _ = 0 := by rw [hPiPj, mul_zero]
  have h2 : Pj * Tii = 0 := by
    calc Pj * Tii = Pj * (Pi * Tii * Pi) := by rw [hTii]
      _ = (Pj * Pi) * Tii * Pi := by simp only [mul_assoc]
      _ = 0 := by rw [hPjPi, zero_mul, zero_mul]
  rw [Ring.xiLie_def, h1, h2, smul_zero, sub_zero]

/-- For orthogonal `$*$-projections` `Pi, Pj : M` and a diagonal Peirce element `Tii` with
`Pi * Tii * Pi = Tii`, the left `ξ`-Lie bracket with `Pj` vanishes:
`Ring.xiLie ξ Pj Tii = 0`. -/
theorem xiLie_proj_left_peirce_diag
    {Pi Pj Tii : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hTii : Pi * Tii * Pi = Tii) :
    Ring.xiLie ξ Pj Tii = 0 := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  have h1 : Pj * Tii = 0 := by
    calc Pj * Tii = Pj * (Pi * Tii * Pi) := by rw [hTii]
      _ = (Pj * Pi) * Tii * Pi := by simp only [mul_assoc]
      _ = 0 := by rw [hPjPi, zero_mul, zero_mul]
  have h2 : Tii * Pj = 0 := by
    calc Tii * Pj = (Pi * Tii * Pi) * Pj := by rw [hTii]
      _ = Pi * Tii * (Pi * Pj) := by simp only [mul_assoc]
      _ = 0 := by rw [hPiPj, mul_zero]
  rw [Ring.xiLie_def, h1, h2, smul_zero, sub_zero]

/-- For a `$*$-projection` `Pi : M` and a diagonal Peirce element `Tii` with `Pi * Tii * Pi = Tii`,
`Ring.xiLie ξ Tii Pi = (1 - ξ) • Tii`. -/
theorem xiLie_peirce_diag_proj_self
    {Pi Tii : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hTii : Pi * Tii * Pi = Tii) :
    Ring.xiLie ξ Tii Pi = (1 - ξ) • Tii := by
  rw [Ring.xiLie_def, mul_right_of_peirce hPi hTii, left_mul_of_peirce hPi hTii,
    sub_smul, one_smul]

/-- For a `$*$-projection` `Pi : M` and a diagonal Peirce element `Tii` with `Pi * Tii * Pi = Tii`,
`Ring.xiLie ξ Pi Tii = (1 - ξ) • Tii`. -/
theorem xiLie_proj_self_peirce_diag
    {Pi Tii : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hTii : Pi * Tii * Pi = Tii) :
    Ring.xiLie ξ Pi Tii = (1 - ξ) • Tii := by
  rw [Ring.xiLie_def, left_mul_of_peirce hPi hTii, mul_right_of_peirce hPi hTii,
    sub_smul, one_smul]

/-- Any two elements `A, B : M` in the same off-diagonal Peirce block (`Pi * A * Pj = A` and
`Pi * B * Pj = B` for orthogonal `$*$-projections` `Pi, Pj : M`) have vanishing `ξ`-Lie bracket:
`Ring.xiLie ξ A B = 0`. -/
theorem xiLie_peirce_offDiag_same
    {Pi Pj A B : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hA : Pi * A * Pj = A) (hB : Pi * B * Pj = B) :
    Ring.xiLie ξ A B = 0 := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  rw [Ring.xiLie_def, peirce_mul_eq_zero hA hB hPjPi, peirce_mul_eq_zero hB hA hPjPi,
    smul_zero, sub_zero]

/-- For orthogonal `$*$-projections` `Pi, Pj : M` and any `X : M`, the iterated `ξ`-Lie bracket
`Ring.xiLie ξ Pi (Ring.xiLie ξ X Pj)` equals `Pi * X * Pj + (ξ * ξ) • (Pj * X * Pi)`. -/
theorem xiLie_proj_xiLie_proj_right
    {Pi Pj : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (X : M) :
    Ring.xiLie ξ Pi (Ring.xiLie ξ X Pj) = Pi * X * Pj + (ξ * ξ) • (Pj * X * Pi) := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  rw [Ring.xiLie_def, Ring.xiLie_def, mul_sub, sub_mul, ← mul_assoc Pi X Pj,
    mul_smul_comm, ← mul_assoc Pi Pj X, hPiPj, zero_mul, smul_zero, sub_zero,
    mul_assoc X Pj Pi, hPjPi, mul_zero, smul_mul_assoc, zero_sub, smul_neg, smul_smul,
    sub_neg_eq_add]

/-- For orthogonal `$*$-projections` `Pi, Pj : M` and any `X : M`, the iterated `ξ`-Lie bracket
`Ring.xiLie ξ (Ring.xiLie ξ Pj X) Pi` equals `Pj * X * Pi + (ξ * ξ) • (Pi * X * Pj)`. -/
theorem xiLie_xiLie_proj_left_proj_right
    {Pi Pj : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (X : M) :
    Ring.xiLie ξ (Ring.xiLie ξ Pj X) Pi = Pj * X * Pi + (ξ * ξ) • (Pi * X * Pj) := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  rw [Ring.xiLie_def, Ring.xiLie_def, sub_mul, mul_sub, smul_mul_assoc, mul_assoc X Pj Pi,
    hPjPi, mul_zero, smul_zero, sub_zero, ← mul_assoc Pi Pj X, hPiPj, zero_mul,
    mul_smul_comm, ← mul_assoc Pi X Pj, zero_sub, smul_neg, smul_smul, sub_neg_eq_add]

/-- Factorization of sums in an off-diagonal Peirce block via `ξ`-Lie brackets: for orthogonal
`$*$-projections` `Pi, Pj : M` and `T, S : M` satisfying `Pi * T * Pj = T` and `Pi * S * Pj = S`,
`Ring.xiLie ξ (Pi + T) (Pj + S) = T + S`. -/
theorem xiLie_proj_add_offDiag
    {Pi Pj T S : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hT : Pi * T * Pj = T) (hS : Pi * S * Pj = S) :
    Ring.xiLie ξ (Pi + T) (Pj + S) = T + S := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  have hPiPj_lie : Ring.xiLie ξ Pi Pj = 0 := by
    rw [Ring.xiLie_def, hPiPj, hPjPi, smul_zero, sub_zero]
  rw [Ring.xiLie_add_left, Ring.xiLie_add_right, Ring.xiLie_add_right, hPiPj_lie, zero_add,
    xiLie_proj_left_peirce_offDiag hPi hPj hPiPj hS,
    xiLie_peirce_offDiag_proj_right hPi hPj hPiPj hT,
    xiLie_peirce_offDiag_same hPi hPj hPiPj hT hS, add_zero, add_comm S T]

/-- For orthogonal `$*$-projections` `Pi, Pj : M` and `Z ∈ Subalgebra.center ℂ M`,
`Ring.xiLie ξ ((ξ • Pi + Pj) * Z) Pj = (1 - ξ) • (Z * Pj)`. -/
theorem xiLie_xi_proj_central_proj_right
    {Pi Pj Z : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hZ : Z ∈ Subalgebra.center ℂ M) :
    Ring.xiLie ξ ((ξ • Pi + Pj) * Z) Pj = (1 - ξ) • (Z * Pj) := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  have hZc := Subalgebra.mem_center_iff.mp hZ
  have h1 : (ξ • Pi + Pj) * Z * Pj = Z * Pj := by
    calc (ξ • Pi + Pj) * Z * Pj
        = (ξ • Pi + Pj) * (Z * Pj) := mul_assoc _ Z Pj
      _ = (ξ • Pi + Pj) * (Pj * Z) := by rw [hZc Pj]
      _ = (ξ • (Pi * Pj) + Pj * Pj) * Z := by
          rw [← mul_assoc (ξ • Pi + Pj) Pj Z, add_mul, smul_mul_assoc]
      _ = Z * Pj := by
          rw [hPiPj, smul_zero, zero_add, hPj.isIdempotentElem.eq, hZc Pj]
  have h2 : Pj * ((ξ • Pi + Pj) * Z) = Z * Pj := by
    calc Pj * ((ξ • Pi + Pj) * Z)
        = (ξ • (Pj * Pi) + Pj * Pj) * Z := by
          rw [← mul_assoc Pj (ξ • Pi + Pj) Z, mul_add, mul_smul_comm]
      _ = Z * Pj := by
          rw [hPjPi, smul_zero, zero_add, hPj.isIdempotentElem.eq, hZc Pj]
  rw [Ring.xiLie_def, h1, h2, sub_smul, one_smul]

/-- For orthogonal `$*$-projections` `Pi, Pj : M` and `Z ∈ Subalgebra.center ℂ M`,
`Ring.xiLie ξ ((ξ • Pi + Pj) * Z) Pi = (ξ * (1 - ξ)) • (Z * Pi)`. -/
theorem xiLie_xi_proj_central_proj_left
    {Pi Pj Z : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hZ : Z ∈ Subalgebra.center ℂ M) :
    Ring.xiLie ξ ((ξ • Pi + Pj) * Z) Pi = (ξ * (1 - ξ)) • (Z * Pi) := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  have hZc := Subalgebra.mem_center_iff.mp hZ
  have h1 : (ξ • Pi + Pj) * Z * Pi = ξ • (Z * Pi) := by
    calc (ξ • Pi + Pj) * Z * Pi
        = (ξ • Pi + Pj) * (Z * Pi) := mul_assoc _ Z Pi
      _ = (ξ • Pi + Pj) * (Pi * Z) := by rw [hZc Pi]
      _ = (ξ • (Pi * Pi) + Pj * Pi) * Z := by
          rw [← mul_assoc (ξ • Pi + Pj) Pi Z, add_mul, smul_mul_assoc]
      _ = ξ • (Z * Pi) := by
          rw [hPi.isIdempotentElem.eq, hPjPi, add_zero, smul_mul_assoc, hZc Pi]
  have h2 : Pi * ((ξ • Pi + Pj) * Z) = ξ • (Z * Pi) := by
    calc Pi * ((ξ • Pi + Pj) * Z)
        = (ξ • (Pi * Pi) + Pi * Pj) * Z := by
          rw [← mul_assoc Pi (ξ • Pi + Pj) Z, mul_add, mul_smul_comm]
      _ = ξ • (Z * Pi) := by
          rw [hPi.isIdempotentElem.eq, hPiPj, add_zero, smul_mul_assoc, hZc Pi]
  rw [Ring.xiLie_def, h1, h2, smul_smul, ← sub_smul, mul_sub, mul_one]

/-- For orthogonal `$*$-projections` `Pi, Pj : M` and `Z ∈ Subalgebra.center ℂ M`,
`Ring.xiLie ξ Pj ((ξ • Pj + Pi) * Z) = (ξ * (1 - ξ)) • (Z * Pj)`. -/
theorem xiLie_proj_left_xi_proj_central
    {Pi Pj Z : M} {ξ : ℂ} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hZ : Z ∈ Subalgebra.center ℂ M) :
    Ring.xiLie ξ Pj ((ξ • Pj + Pi) * Z) = (ξ * (1 - ξ)) • (Z * Pj) := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  have hZc := Subalgebra.mem_center_iff.mp hZ
  have h1 : Pj * ((ξ • Pj + Pi) * Z) = ξ • (Z * Pj) := by
    calc Pj * ((ξ • Pj + Pi) * Z)
        = (ξ • (Pj * Pj) + Pj * Pi) * Z := by
          rw [← mul_assoc Pj (ξ • Pj + Pi) Z, mul_add, mul_smul_comm]
      _ = ξ • (Z * Pj) := by
          rw [hPj.isIdempotentElem.eq, hPjPi, add_zero, smul_mul_assoc, hZc Pj]
  have h2 : (ξ • Pj + Pi) * Z * Pj = ξ • (Z * Pj) := by
    calc (ξ • Pj + Pi) * Z * Pj
        = (ξ • Pj + Pi) * (Z * Pj) := mul_assoc _ Z Pj
      _ = (ξ • Pj + Pi) * (Pj * Z) := by rw [hZc Pj]
      _ = (ξ • (Pj * Pj) + Pi * Pj) * Z := by
          rw [← mul_assoc (ξ • Pj + Pi) Pj Z, add_mul, smul_mul_assoc]
      _ = ξ • (Z * Pj) := by
          rw [hPj.isIdempotentElem.eq, hPiPj, add_zero, smul_mul_assoc, hZc Pj]
  rw [Ring.xiLie_def, h1, h2, smul_smul, ← sub_smul, mul_sub, mul_one]

end XiLiePeirceCalculus

/-! ### Section 3: Diagonal Peirce Block Preservation -/

section DiagonalPeircePreservation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- If `P₁ : M` is a `$*$-projection` and `Φ : M → M` is a nonlinear `ξ`-Lie derivation vanishing
at `P₁`, then `Φ ((1 - ξ) • P₁) = 0`. -/
theorem map_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation
    {P₁ : M} (hP₁ : IsStarProjection P₁) {ξ : ℂ} {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) :
    Φ ((1 - ξ) • P₁) = 0 := by
  have h := Ring.isNonlinearXiLieDerivation_iff.mp hΦ P₁ P₁
  rwa [Ring.xiLie_self, hP₁.isIdempotentElem.eq, hΦ₁, Ring.xiLie_zero_left,
    Ring.xiLie_zero_right, add_zero] at h

/-- If `P₁, P₂ : M` are `$*$-projections` with `P₁ + P₂ = 1`, `ξ ≠ 1`, and `Φ : M → M` is a
nonlinear `ξ`-Lie derivation satisfying `Φ P₁ = 0` and `Φ P₂ = 0`, then `Φ 1 = 0`. -/
theorem map_one_eq_zero_of_isNonlinearXiLieDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hsum : P₁ + P₂ = 1) {ξ : ℂ} (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0) :
    Φ 1 = 0 := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have h1 : Ring.xiLie ξ (Φ 1) P₁ = 0 := by
    have h0 := map_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation hP₁ hΦ hΦ₁
    rwa [← Ring.xiLie_one_left, hleib 1 P₁, hΦ₁, Ring.xiLie_zero_right, add_zero] at h0
  have h2 : Ring.xiLie ξ (Φ 1) P₂ = 0 := by
    have h0 := map_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation hP₂ hΦ hΦ₂
    rwa [← Ring.xiLie_one_left, hleib 1 P₂, hΦ₂, Ring.xiLie_zero_right, add_zero] at h0
  have hsum_lie : Ring.xiLie ξ (Φ 1) (P₁ + P₂) = 0 := by
    rw [Ring.xiLie_add_right, h1, h2, add_zero]
  rw [hsum, Ring.xiLie_def, mul_one, one_mul] at hsum_lie
  have h1ξ : (1 - ξ) • Φ 1 = 0 := by
    rw [sub_smul, one_smul]
    exact hsum_lie
  exact smul_eq_zero_cancel (sub_ne_zero.mpr hξ1.symm) h1ξ

/-- If `P₁ : M` is a `$*$-projection`, `ξ ≠ 1`, and `Φ : M → M` is a nonlinear `ξ`-Lie derivation
vanishing at `P₁`, then `Φ ((1 - ξ)⁻¹ • P₁) = 0`. -/
theorem map_inv_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation
    {P₁ : M} (hP₁ : IsStarProjection P₁) {ξ : ℂ} (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) :
    Φ ((1 - ξ)⁻¹ • P₁) = 0 := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  have hΦ1P₁ : Ring.xiLie ξ (Φ 1) P₁ = 0 := by
    have h0 := map_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation hP₁ hΦ hΦ₁
    rwa [← Ring.xiLie_one_left, hleib 1 P₁, hΦ₁, Ring.xiLie_zero_right, add_zero] at h0
  have hP₁_eq : Ring.xiLie ξ 1 ((1 - ξ)⁻¹ • P₁) = P₁ := by
    rw [Ring.xiLie_one_left, smul_smul, mul_inv_cancel₀ h1ξ, one_smul]
  have h0 : (1 - ξ) • Φ ((1 - ξ)⁻¹ • P₁) = 0 := by
    have heq := hleib 1 ((1 - ξ)⁻¹ • P₁)
    rw [hP₁_eq, hΦ₁, Ring.xiLie_smul_right, hΦ1P₁, smul_zero, zero_add,
      Ring.xiLie_one_left] at heq
    exact heq.symm
  exact smul_eq_zero_cancel h1ξ h0

/-- **Diagonal Peirce block preservation**: if `P₁ : M` is a `$*$-projection`, `ξ ≠ 0`, `ξ ≠ 1`,
and `Φ : M → M` is a nonlinear `ξ`-Lie derivation satisfying `Φ P₁ = 0`, then every element
`M₁₁ : M` with `P₁ * M₁₁ * P₁ = M₁₁` satisfies `P₁ * Φ M₁₁ * P₁ = Φ M₁₁`. -/
theorem peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation
    {P₁ M₁₁ : M} (hP₁ : IsStarProjection P₁) {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0)
    (hM₁₁ : P₁ * M₁₁ * P₁ = M₁₁) :
    P₁ * Φ M₁₁ * P₁ = Φ M₁₁ := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  have hbr : Ring.xiLie ξ ((1 - ξ)⁻¹ • P₁) M₁₁ = M₁₁ := by
    rw [Ring.xiLie_smul_left, xiLie_proj_self_peirce_diag hP₁ hM₁₁, smul_smul,
      inv_mul_cancel₀ h1ξ, one_smul]
  have hexp : Φ M₁₁ = (1 - ξ)⁻¹ • (P₁ * Φ M₁₁ - ξ • (Φ M₁₁ * P₁)) := by
    have heq := hleib ((1 - ξ)⁻¹ • P₁) M₁₁
    rw [hbr, map_inv_one_sub_smul_proj_eq_zero_of_isNonlinearXiLieDerivation hP₁ hξ1 hΦ hΦ₁,
      Ring.xiLie_zero_left, zero_add, Ring.xiLie_smul_left, Ring.xiLie_def] at heq
    exact heq
  have hrel : (1 - ξ) • Φ M₁₁ = P₁ * Φ M₁₁ - ξ • (Φ M₁₁ * P₁) := by
    calc (1 - ξ) • Φ M₁₁
        = (1 - ξ) • ((1 - ξ)⁻¹ • (P₁ * Φ M₁₁ - ξ • (Φ M₁₁ * P₁))) :=
            congrArg ((1 - ξ) • ·) hexp
      _ = P₁ * Φ M₁₁ - ξ • (Φ M₁₁ * P₁) := by rw [smul_smul, mul_inv_cancel₀ h1ξ, one_smul]
  have hleft : P₁ * Φ M₁₁ = P₁ * Φ M₁₁ * P₁ := by
    have h := congrArg (P₁ * ·) hrel
    rw [mul_smul_comm, mul_sub, ← mul_assoc P₁ P₁ (Φ M₁₁), hP₁.isIdempotentElem.eq,
      mul_smul_comm, ← mul_assoc P₁ (Φ M₁₁) P₁] at h
    have hdiff : ξ • (P₁ * Φ M₁₁ - P₁ * Φ M₁₁ * P₁) = 0 := by
      calc ξ • (P₁ * Φ M₁₁ - P₁ * Φ M₁₁ * P₁)
          = (P₁ * Φ M₁₁ - ξ • (P₁ * Φ M₁₁ * P₁)) - (1 - ξ) • (P₁ * Φ M₁₁) := by
              rw [smul_sub, sub_smul, one_smul]; abel
        _ = 0 := by rw [← h, sub_self]
    exact sub_eq_zero.mp (smul_eq_zero_cancel hξ0 hdiff)
  have hright : Φ M₁₁ * P₁ = P₁ * Φ M₁₁ * P₁ := by
    have h := congrArg (· * P₁) hrel
    rw [smul_mul_assoc, sub_mul, smul_mul_assoc, mul_assoc (Φ M₁₁) P₁ P₁,
      hP₁.isIdempotentElem.eq] at h
    calc Φ M₁₁ * P₁ = (1 - ξ) • (Φ M₁₁ * P₁) + ξ • (Φ M₁₁ * P₁) := by
          rw [← add_smul, sub_add_cancel, one_smul]
      _ = (P₁ * Φ M₁₁ * P₁ - ξ • (Φ M₁₁ * P₁)) + ξ • (Φ M₁₁ * P₁) := by rw [h]
      _ = P₁ * Φ M₁₁ * P₁ := sub_add_cancel _ _
  rw [hleft, hright] at hrel
  have hsub0 : (1 - ξ) • (P₁ * Φ M₁₁ * P₁ - Φ M₁₁) = 0 := by
    rw [smul_sub, sub_smul, one_smul, ← hrel, sub_self]
  exact sub_eq_zero.mp (smul_eq_zero_cancel h1ξ hsub0)

/-- Symmetric diagonal Peirce block preservation: if `P₁, P₂ : M` are `$*$-projections`, `ξ ≠ 0`,
`ξ ≠ 1`, and `Φ : M → M` is a nonlinear `ξ`-Lie derivation vanishing at `P₁` and `P₂`, then `Φ`
preserves both diagonal Peirce blocks `P₁ * M * P₁` and `P₂ * M * P₂`. -/
theorem peirce_diag_map_eq_of_isNonlinearXiLieDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {Pi Mii : M} (hPi : Pi = P₁ ∨ Pi = P₂) (hMii : Pi * Mii * Pi = Mii) :
    Pi * Φ Mii * Pi = Φ Mii := by
  rcases hPi with rfl | rfl
  · exact peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₁ hξ0 hξ1 hΦ hΦ₁ hMii
  · exact peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₂ hξ0 hξ1 hΦ hΦ₂ hMii

end DiagonalPeircePreservation

/-! ### Section 4: Off-Diagonal Peirce Block Preservation -/

section OffDiagonalHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- For orthogonal `$*$-projections` `P₁, P₂ : M`, `ξ ≠ 0`, and any nonlinear `ξ`-Lie derivation
`Φ : M → M` with `Φ P₁ = 0`, both diagonal Peirce corners of `Φ M₁₂` vanish for every `M₁₂ : M`
satisfying `P₁ * M₁₂ * P₂ = M₁₂`: `P₁ * Φ M₁₂ * P₁ = 0` and `P₂ * Φ M₁₂ * P₂ = 0`. -/
theorem peirce_diag_map_offDiag_eq_zero_of_isNonlinearXiLieDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) {ξ : ℂ} (hξ0 : ξ ≠ 0) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0)
    {M₁₂ : M} (hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂) :
    P₁ * Φ M₁₂ * P₁ = 0 ∧ P₂ * Φ M₁₂ * P₂ = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hexp : Φ M₁₂ = P₁ * Φ M₁₂ - ξ • (Φ M₁₂ * P₁) := by
    have heq := Ring.isNonlinearXiLieDerivation_iff.mp hΦ P₁ M₁₂
    rwa [xiLie_proj_left_peirce_offDiag hP₁ hP₂ hP₁P₂ hM₁₂, hΦ₁, Ring.xiLie_zero_left,
      zero_add, Ring.xiLie_def] at heq
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun x ↦ P₁ * x * P₁) hexp
    rw [mul_sub, sub_mul, ← mul_assoc P₁ P₁ (Φ M₁₂), hP₁.isIdempotentElem.eq,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc P₁ (Φ M₁₂) P₁, mul_assoc (P₁ * Φ M₁₂) P₁ P₁,
      hP₁.isIdempotentElem.eq] at h1
    have h0 : ξ • (P₁ * Φ M₁₂ * P₁) = 0 := by
      calc ξ • (P₁ * Φ M₁₂ * P₁)
          = P₁ * Φ M₁₂ * P₁ - (P₁ * Φ M₁₂ * P₁ - ξ • (P₁ * Φ M₁₂ * P₁)) :=
              (sub_sub_cancel _ _).symm
        _ = 0 := by rw [← h1, sub_self]
    exact smul_eq_zero_cancel hξ0 h0
  · calc P₂ * Φ M₁₂ * P₂
        = P₂ * (P₁ * Φ M₁₂ - ξ • (Φ M₁₂ * P₁)) * P₂ := by rw [← hexp]
      _ = (P₂ * P₁) * Φ M₁₂ * P₂ - ξ • (P₂ * Φ M₁₂ * (P₁ * P₂)) := by
          rw [mul_sub, sub_mul, ← mul_assoc P₂ P₁ (Φ M₁₂), mul_smul_comm, smul_mul_assoc,
            ← mul_assoc P₂ (Φ M₁₂) P₁, mul_assoc (P₂ * Φ M₁₂) P₁ P₂]
      _ = 0 := by rw [hP₂P₁, hP₁P₂, zero_mul, zero_mul, mul_zero, smul_zero, sub_zero]

/-- Commutator annihilation on the `(P₁, P₁)`-corner at `ξ = -1`: for complementary
`$*$-projections` `P₁, P₂ : M` (`P₁ * P₂ = 0`, `P₁ + P₂ = 1`) and a nonlinear `(-1)`-Lie
derivation `Φ : M → M` with `Φ P₁ = 0`, every `M₁₂` in the `(P₁, P₂)`-Peirce block and every
`R₁₁, N₁₁, M₁₁` in the `(P₁, P₁)`-Peirce block satisfy
`Φ M₁₂ * R₁₁ * (N₁₁ * M₁₁ - M₁₁ * N₁₁) = 0`. -/
theorem map_offDiag_mul_peirce_comm_eq_zero_of_isNonlinearXiLieDerivation_neg_one
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation (-1 : ℂ) Φ) (hΦ₁ : Φ P₁ = 0)
    {M₁₂ R₁₁ N₁₁ M₁₁ : M} (hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂)
    (hR₁₁ : P₁ * R₁₁ * P₁ = R₁₁) (hN₁₁ : P₁ * N₁₁ * P₁ = N₁₁)
    (hM₁₁ : P₁ * M₁₁ * P₁ = M₁₁) :
    Φ M₁₂ * R₁₁ * (N₁₁ * M₁₁ - M₁₁ * N₁₁) = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hneg1_ne : (-1 : ℂ) ≠ 0 := by norm_num
  have hJ := Ring.isNonlinearXiLieDerivation_neg_one_iff.mp hΦ
  have hleft_absorb : ∀ {X₁₂ A₁₁ : M}, P₁ * X₁₂ * P₂ = X₁₂ → P₁ * A₁₁ * P₁ = A₁₁ →
      P₂ * Φ X₁₂ * A₁₁ = Φ X₁₂ * A₁₁ := fun {X₁₂ A₁₁} hX₁₂ hA₁₁ ↦ by
    have h11 := (peirce_diag_map_offDiag_eq_zero_of_isNonlinearXiLieDerivation
      hP₁ hP₂ hP₁P₂ hneg1_ne hΦ hΦ₁ hX₁₂).1
    calc P₂ * Φ X₁₂ * A₁₁
        = (P₁ * Φ X₁₂ * P₁) * A₁₁ + P₂ * Φ X₁₂ * (P₁ * A₁₁) := by
            rw [h11, zero_mul, zero_add, left_mul_of_peirce hP₁ hA₁₁]
      _ = (P₁ + P₂) * Φ X₁₂ * (P₁ * A₁₁) := by noncomm_ring
      _ = Φ X₁₂ * A₁₁ := by rw [hsum, one_mul, left_mul_of_peirce hP₁ hA₁₁]
  have hstep : ∀ {X₁₂ A₁₁ : M}, P₁ * X₁₂ * P₂ = X₁₂ → P₁ * A₁₁ * P₁ = A₁₁ →
      P₂ * Φ (A₁₁ * X₁₂) * P₁ = Φ X₁₂ * A₁₁ := fun {X₁₂ A₁₁} hX₁₂ hA₁₁ ↦ by
    have hXA0 : X₁₂ * A₁₁ = 0 := peirce_mul_eq_zero hX₁₂ hA₁₁ hP₂P₁
    have hexp : Φ (A₁₁ * X₁₂) =
        Φ A₁₁ * X₁₂ + A₁₁ * Φ X₁₂ + Φ X₁₂ * A₁₁ + X₁₂ * Φ A₁₁ := by
      simpa only [hXA0, add_zero] using hJ A₁₁ X₁₂
    have ht1 : P₂ * (Φ A₁₁ * X₁₂) * P₁ = 0 := by
      calc P₂ * (Φ A₁₁ * X₁₂) * P₁ = P₂ * Φ A₁₁ * (P₁ * X₁₂ * (P₂ * P₁)) := by
            conv_lhs => rw [← hX₁₂]
            simp only [mul_assoc]
        _ = 0 := by rw [hP₂P₁, mul_zero, mul_zero]
    have ht2 : P₂ * (A₁₁ * Φ X₁₂) * P₁ = 0 := by
      calc P₂ * (A₁₁ * Φ X₁₂) * P₁ = (P₂ * P₁) * A₁₁ * P₁ * Φ X₁₂ * P₁ := by
            conv_lhs => rw [← hA₁₁]
            simp only [mul_assoc]
        _ = 0 := by rw [hP₂P₁, zero_mul, zero_mul, zero_mul, zero_mul]
    have ht4 : P₂ * (X₁₂ * Φ A₁₁) * P₁ = 0 := by
      calc P₂ * (X₁₂ * Φ A₁₁) * P₁ = (P₂ * P₁) * X₁₂ * P₂ * Φ A₁₁ * P₁ := by
            conv_lhs => rw [← hX₁₂]
            simp only [mul_assoc]
        _ = 0 := by rw [hP₂P₁, zero_mul, zero_mul, zero_mul, zero_mul]
    have ht3 : P₂ * (Φ X₁₂ * A₁₁) * P₁ = Φ X₁₂ * A₁₁ := by
      calc P₂ * (Φ X₁₂ * A₁₁) * P₁
          = P₂ * Φ X₁₂ * (A₁₁ * P₁) := by simp only [mul_assoc]
        _ = P₂ * Φ X₁₂ * A₁₁ := by rw [mul_right_of_peirce hP₁ hA₁₁]
        _ = Φ X₁₂ * A₁₁ := hleft_absorb hX₁₂ hA₁₁
    calc P₂ * Φ (A₁₁ * X₁₂) * P₁
        = P₂ * (Φ A₁₁ * X₁₂) * P₁ + P₂ * (A₁₁ * Φ X₁₂) * P₁ +
            P₂ * (Φ X₁₂ * A₁₁) * P₁ + P₂ * (X₁₂ * Φ A₁₁) * P₁ := by
            rw [hexp]; noncomm_ring
      _ = Φ X₁₂ * A₁₁ := by rw [ht1, ht2, ht3, ht4, zero_add, zero_add, add_zero]
  let RM₁₂ : M := R₁₁ * M₁₂
  have hRM₁₂ : P₁ * RM₁₂ * P₂ = RM₁₂ := peirce_mul_peirce hP₁ hP₂ hR₁₁ hM₁₂
  have hNM₁₁ : P₁ * (N₁₁ * M₁₁) * P₁ = N₁₁ * M₁₁ := peirce_mul_peirce hP₁ hP₁ hN₁₁ hM₁₁
  have hMRM₁₂ : P₁ * (M₁₁ * RM₁₂) * P₂ = M₁₁ * RM₁₂ := peirce_mul_peirce hP₁ hP₂ hM₁₁ hRM₁₂
  have hway1 : P₂ * Φ (N₁₁ * M₁₁ * RM₁₂) * P₁ = Φ RM₁₂ * (N₁₁ * M₁₁) := hstep hRM₁₂ hNM₁₁
  have hway2 : P₂ * Φ (N₁₁ * M₁₁ * RM₁₂) * P₁ = Φ RM₁₂ * (M₁₁ * N₁₁) := by
    calc P₂ * Φ (N₁₁ * M₁₁ * RM₁₂) * P₁
        = P₂ * Φ (N₁₁ * (M₁₁ * RM₁₂)) * P₁ := by rw [mul_assoc N₁₁ M₁₁ RM₁₂]
      _ = Φ (M₁₁ * RM₁₂) * N₁₁ := hstep hMRM₁₂ hN₁₁
      _ = P₂ * Φ (M₁₁ * RM₁₂) * N₁₁ := (hleft_absorb hMRM₁₂ hN₁₁).symm
      _ = (P₂ * Φ (M₁₁ * RM₁₂) * P₁) * N₁₁ := by
            rw [mul_assoc (P₂ * Φ (M₁₁ * RM₁₂)) P₁ N₁₁, left_mul_of_peirce hP₁ hN₁₁]
      _ = (Φ RM₁₂ * M₁₁) * N₁₁ := by rw [hstep hRM₁₂ hM₁₁]
      _ = Φ RM₁₂ * (M₁₁ * N₁₁) := mul_assoc (Φ RM₁₂) M₁₁ N₁₁
  have hcomm0 : Φ RM₁₂ * (N₁₁ * M₁₁ - M₁₁ * N₁₁) = 0 := by
    rw [mul_sub, ← hway1, ← hway2, sub_self]
  have hcomm_peirce : P₁ * (N₁₁ * M₁₁ - M₁₁ * N₁₁) * P₁ = N₁₁ * M₁₁ - M₁₁ * N₁₁ := by
    rw [mul_sub, sub_mul, hNM₁₁, peirce_mul_peirce hP₁ hP₁ hM₁₁ hN₁₁]
  calc Φ M₁₂ * R₁₁ * (N₁₁ * M₁₁ - M₁₁ * N₁₁)
      = (P₂ * Φ RM₁₂ * P₁) * (N₁₁ * M₁₁ - M₁₁ * N₁₁) := by rw [hstep hM₁₂ hR₁₁]
    _ = P₂ * Φ RM₁₂ * (N₁₁ * M₁₁ - M₁₁ * N₁₁) := by
          rw [mul_assoc (P₂ * Φ RM₁₂) P₁ _, left_mul_of_peirce hP₁ hcomm_peirce]
    _ = Φ RM₁₂ * (N₁₁ * M₁₁ - M₁₁ * N₁₁) := hleft_absorb hRM₁₂ hcomm_peirce
    _ = 0 := hcomm0

end OffDiagonalHelpers

section OffDiagonalPeircePreservation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- **Off-diagonal Peirce block preservation**: for complementary `$*$-projections` `P₁, P₂ : M`
(`P₁ * P₂ = 0`, `P₁ + P₂ = 1`), any `ξ ≠ 0`, and any nonlinear `ξ`-Lie derivation `Φ : M → M`
satisfying `Φ P₁ = 0`, every element `M₁₂ : M` with `P₁ * M₁₂ * P₂ = M₁₂` satisfies
`P₁ * Φ M₁₂ * P₂ = Φ M₁₂`. -/
theorem peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1) {ξ : ℂ} (hξ0 : ξ ≠ 0) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0)
    {M₁₂ : M} (hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂) :
    P₁ * Φ M₁₂ * P₂ = Φ M₁₂ := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  obtain ⟨h11, h22⟩ :=
    peirce_diag_map_offDiag_eq_zero_of_isNonlinearXiLieDerivation hP₁ hP₂ hP₁P₂ hξ0 hΦ hΦ₁ hM₁₂
  suffices h21 : P₂ * Φ M₁₂ * P₁ = 0 by
    have h4 := peirce_four_sum hsum (Φ M₁₂)
    rwa [h11, h21, h22, zero_add, add_zero, add_zero] at h4
  by_cases hξn1 : ξ = -1
  · subst hξn1
    have hJ := Ring.isNonlinearXiLieDerivation_neg_one_iff.mp hΦ
    let B : M → M := fun X ↦ P₂ * Φ X * P₁
    have hJ_zero : ∀ {X Y : M}, P₁ * X * P₂ = X → P₁ * Y * P₂ = Y →
        Φ X * Y + X * Φ Y + Φ Y * X + Y * Φ X = 0 := fun {X Y} hX hY ↦ by
      have h0 := hJ X Y
      rw [peirce_mul_eq_zero hX hY hP₂P₁, peirce_mul_eq_zero hY hX hP₂P₁,
        add_zero, hΦ.map_zero] at h0
      exact h0.symm
    have hP₂_rel : ∀ {X Y : M}, P₁ * X * P₂ = X → P₁ * Y * P₂ = Y →
        B X * Y + B Y * X = 0 := fun {X Y} hX hY ↦ by
      have h0 := congrArg (fun z ↦ P₂ * z * P₂) (hJ_zero hX hY)
      have ht1 : P₂ * (Φ X * Y) * P₂ = B X * Y := by
        calc P₂ * (Φ X * Y) * P₂
            = P₂ * Φ X * (Y * P₂) := by simp only [mul_assoc]
          _ = P₂ * Φ X * (P₁ * Y) := by rw [mul_right_of_peirce hP₂ hY, left_mul_of_peirce hP₁ hY]
          _ = B X * Y := by dsimp only [B]; simp only [mul_assoc]
      have ht2 : P₂ * (X * Φ Y) * P₂ = 0 := by
        calc P₂ * (X * Φ Y) * P₂ = (P₂ * P₁) * X * P₂ * Φ Y * P₂ := by
              conv_lhs => rw [← hX]
              simp only [mul_assoc]
          _ = 0 := by rw [hP₂P₁, zero_mul, zero_mul, zero_mul, zero_mul]
      have ht3 : P₂ * (Φ Y * X) * P₂ = B Y * X := by
        calc P₂ * (Φ Y * X) * P₂
            = P₂ * Φ Y * (X * P₂) := by simp only [mul_assoc]
          _ = P₂ * Φ Y * (P₁ * X) := by rw [mul_right_of_peirce hP₂ hX, left_mul_of_peirce hP₁ hX]
          _ = B Y * X := by dsimp only [B]; simp only [mul_assoc]
      have ht4 : P₂ * (Y * Φ X) * P₂ = 0 := by
        calc P₂ * (Y * Φ X) * P₂ = (P₂ * P₁) * Y * P₂ * Φ X * P₂ := by
              conv_lhs => rw [← hY]
              simp only [mul_assoc]
          _ = 0 := by rw [hP₂P₁, zero_mul, zero_mul, zero_mul, zero_mul]
      have hsum4 : P₂ * (Φ X * Y + X * Φ Y + Φ Y * X + Y * Φ X) * P₂ =
          P₂ * (Φ X * Y) * P₂ + P₂ * (X * Φ Y) * P₂ +
            P₂ * (Φ Y * X) * P₂ + P₂ * (Y * Φ X) * P₂ := by noncomm_ring
      rw [hsum4, ht1, ht2, ht3, ht4, add_zero, add_zero, mul_zero, zero_mul] at h0
      exact h0
    have hP₁_rel : ∀ {X Y : M}, P₁ * X * P₂ = X → P₁ * Y * P₂ = Y →
        X * B Y + Y * B X = 0 := fun {X Y} hX hY ↦ by
      have h0 := congrArg (fun z ↦ P₁ * z * P₁) (hJ_zero hX hY)
      have ht1 : P₁ * (Φ X * Y) * P₁ = 0 := by
        calc P₁ * (Φ X * Y) * P₁ = P₁ * Φ X * (P₁ * Y * (P₂ * P₁)) := by
              conv_lhs => rw [← hY]
              simp only [mul_assoc]
          _ = 0 := by rw [hP₂P₁, mul_zero, mul_zero]
      have ht2 : P₁ * (X * Φ Y) * P₁ = X * B Y := by
        dsimp only [B]
        calc P₁ * (X * Φ Y) * P₁ = (P₁ * X) * (P₂ * Φ Y * P₁) := by
              conv_lhs => rw [← mul_right_of_peirce hP₂ hX]
              simp only [mul_assoc]
          _ = X * (P₂ * Φ Y * P₁) := by rw [left_mul_of_peirce hP₁ hX]
      have ht3 : P₁ * (Φ Y * X) * P₁ = 0 := by
        calc P₁ * (Φ Y * X) * P₁ = P₁ * Φ Y * (P₁ * X * (P₂ * P₁)) := by
              conv_lhs => rw [← hX]
              simp only [mul_assoc]
          _ = 0 := by rw [hP₂P₁, mul_zero, mul_zero]
      have ht4 : P₁ * (Y * Φ X) * P₁ = Y * B X := by
        dsimp only [B]
        calc P₁ * (Y * Φ X) * P₁ = (P₁ * Y) * (P₂ * Φ X * P₁) := by
              conv_lhs => rw [← mul_right_of_peirce hP₂ hY]
              simp only [mul_assoc]
          _ = Y * (P₂ * Φ X * P₁) := by rw [left_mul_of_peirce hP₁ hY]
      have hsum4 : P₁ * (Φ X * Y + X * Φ Y + Φ Y * X + Y * Φ X) * P₁ =
          P₁ * (Φ X * Y) * P₁ + P₁ * (X * Φ Y) * P₁ +
            P₁ * (Φ Y * X) * P₁ + P₁ * (Y * Φ X) * P₁ := by noncomm_ring
      rw [hsum4, ht1, ht2, ht3, ht4, zero_add, add_zero, mul_zero, zero_mul] at h0
      exact h0
    have hMB0 : M₁₂ * B M₁₂ = 0 := by
      have h2eq : (2 : ℂ) • (M₁₂ * B M₁₂) = 0 := by
        rw [two_smul]
        exact hP₁_rel hM₁₂ hM₁₂
      exact smul_eq_zero_cancel (by norm_num) h2eq
    have hBM_peirce : P₂ * B M₁₂ * P₁ = B M₁₂ := peirce_corner_eq hP₂ hP₁ (Φ M₁₂)
    refine isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance (B M₁₂) fun m ↦ ?_
    let Y : M := P₁ * m * P₂
    have hY : P₁ * Y * P₂ = Y := peirce_corner_eq hP₁ hP₂ m
    have hmul0 := congrArg (· * B M₁₂) (hP₂_rel hM₁₂ hY)
    rw [zero_mul, add_mul, mul_assoc (B Y) M₁₂ (B M₁₂), hMB0, mul_zero, add_zero] at hmul0
    calc B M₁₂ * m * B M₁₂
        = (B M₁₂ * P₁) * m * (P₂ * B M₁₂) := by
            rw [mul_right_of_peirce hP₁ hBM_peirce, left_mul_of_peirce hP₂ hBM_peirce]
      _ = B M₁₂ * Y * B M₁₂ := by dsimp only [Y]; simp only [mul_assoc]
      _ = 0 := hmul0
  · have h1ξ : 1 + ξ ≠ 0 := fun h0 ↦ hξn1 (eq_neg_of_add_eq_zero_right h0)
    have hexp : Φ M₁₂ = P₁ * Φ M₁₂ - ξ • (Φ M₁₂ * P₁) := by
      have heq := Ring.isNonlinearXiLieDerivation_iff.mp hΦ P₁ M₁₂
      rwa [xiLie_proj_left_peirce_offDiag hP₁ hP₂ hP₁P₂ hM₁₂, hΦ₁, Ring.xiLie_zero_left,
        zero_add, Ring.xiLie_def] at heq
    have h21_eq := congrArg (fun x ↦ P₂ * x * P₁) hexp
    rw [mul_sub, sub_mul, ← mul_assoc P₂ P₁ (Φ M₁₂), hP₂P₁, zero_mul, zero_mul,
      mul_smul_comm, smul_mul_assoc, ← mul_assoc P₂ (Φ M₁₂) P₁, mul_assoc (P₂ * Φ M₁₂) P₁ P₁,
      hP₁.isIdempotentElem.eq, zero_sub] at h21_eq
    have hsum0 : (1 + ξ) • (P₂ * Φ M₁₂ * P₁) = 0 := by
      calc (1 + ξ) • (P₂ * Φ M₁₂ * P₁)
          = P₂ * Φ M₁₂ * P₁ + ξ • (P₂ * Φ M₁₂ * P₁) := by rw [add_smul, one_smul]
        _ = -(ξ • (P₂ * Φ M₁₂ * P₁)) + ξ • (P₂ * Φ M₁₂ * P₁) :=
            congrArg (· + ξ • (P₂ * Φ M₁₂ * P₁)) h21_eq
        _ = 0 := neg_add_cancel _
    exact smul_eq_zero_cancel h1ξ hsum0

/-- Symmetric off-diagonal Peirce block preservation: for complementary `$*$-projections`
`P₁, P₂ : M` (`P₁ * P₂ = 0`, `P₁ + P₂ = 1`), any `ξ ≠ 0`, and any nonlinear `ξ`-Lie derivation
`Φ : M → M` vanishing at `P₁` and `P₂`, `Φ` preserves both off-diagonal Peirce blocks
`P₁ * M * P₂` and `P₂ * M * P₁`. -/
theorem peirce_offDiag_map_eq_of_isNonlinearXiLieDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1) {ξ : ℂ} (hξ0 : ξ ≠ 0) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {Pi Pj Mij : M} (hPiPj : (Pi = P₁ ∧ Pj = P₂) ∨ (Pi = P₂ ∧ Pj = P₁))
    (hMij : Pi * Mij * Pj = Mij) :
    Pi * Φ Mij * Pj = Φ Mij := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  rcases hPiPj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation
      hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hMij
  · exact peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation
      hP₂ hP₁ hP₂P₁ hsum' hξ0 hΦ hΦ₂ hMij

/-- **Unified four-block Peirce preservation**: for complementary `$*$-projections` `P₁, P₂ : M`
(`P₁ * P₂ = 0`, `P₁ + P₂ = 1`), `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation `Φ : M → M`
vanishing at `P₁` and `P₂`, `Φ` preserves each of the four Peirce blocks `Pi * M * Pj`
(`Pi, Pj ∈ {P₁, P₂}`). -/
theorem peirce_map_eq_of_isNonlinearXiLieDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1) {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {Pi Pj T : M} (hPi : Pi = P₁ ∨ Pi = P₂) (hPj : Pj = P₁ ∨ Pj = P₂)
    (hT : Pi * T * Pj = T) :
    Pi * Φ T * Pj = Φ T := by
  rcases hPi with rfl | rfl <;> rcases hPj with rfl | rfl
  · exact peirce_diag_map_eq_of_isNonlinearXiLieDerivation
      hP₁ hP₂ hξ0 hξ1 hΦ hΦ₁ hΦ₂ (Or.inl rfl) hT
  · exact peirce_offDiag_map_eq_of_isNonlinearXiLieDerivation
      hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hΦ₂ (Or.inl ⟨rfl, rfl⟩) hT
  · exact peirce_offDiag_map_eq_of_isNonlinearXiLieDerivation
      hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hΦ₂ (Or.inr ⟨rfl, rfl⟩) hT
  · exact peirce_diag_map_eq_of_isNonlinearXiLieDerivation
      hP₁ hP₂ hξ0 hξ1 hΦ hΦ₁ hΦ₂ (Or.inr rfl) hT

end OffDiagonalPeircePreservation

end VonNeumannAlgebra

end Papers.arxiv_1302_3927
