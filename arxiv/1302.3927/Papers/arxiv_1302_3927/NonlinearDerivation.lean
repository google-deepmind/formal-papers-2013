module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofang Bai, Shuanping Du, and Yu Guo,
   "The automatic additivity of \xi-Lie derivations on von Neumann algebras", arXiv:1302.3927 (v1),
   https://arxiv.org/abs/1302.3927. Original paper copyright (c) 2013 the author(s), licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_1302_3927.CentralCore
public import Papers.arxiv_1302_3927.XiLieDerivation

import Mathlib.Tactic.NoncommRing

/-!
# Automatic Additivity of Nonlinear Derivations on Von Neumann Algebras

This module formalizes the automatic additivity of nonlinear derivations on von Neumann algebras
without central summands of type $\mathrm{I}_1$ under standard Lean axioms. Given a concrete von
Neumann algebra `M : VonNeumannAlgebra H` satisfying `M.HasNoTypeI1Summand` and a map `Φ : M → M`
satisfying the Leibniz rule `Φ (x * y) = Φ x * y + x * Φ y` without any a priori additivity or
linearity assumption, we establish that `Φ` is an additive derivation (and hence defines an element
of `TauCeti.derivationLieAlgebra ℤ M`).

## Main declarations

* `VonNeumannAlgebra.peirce_two_map_proj_one_eq_zero_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.peirce_one_map_proj_two_eq_zero_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.peirce_one_map_proj_one_eq_zero_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.peirce_two_map_proj_two_eq_zero_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.map_proj_add_map_proj_eq_zero_of_isNonlinearDerivation`: diagonal Peirce
  vanishing and anti-symmetry `Φ P₁ + Φ P₂ = 0` on complementary `$*$-projections` with central
  carrier `1`.
* `VonNeumannAlgebra.exists_inner_eq_on_peirce_proj_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.peirce_map_eq_of_isNonlinearDerivation`: inner-derivation normalization on
  complementary Peirce projections and preservation of Peirce blocks `P_i * M * P_j` when
  `Φ P₁ = 0` and `Φ P₂ = 0`.
* `VonNeumannAlgebra.map_add_peirce_row_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.map_add_peirce_col_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.map_add_peirce_offDiag_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.map_add_peirce_diag_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.map_add_peirce_of_isNonlinearDerivation`: additivity of normalized nonlinear
  derivations across mixed rows/columns and within each Peirce block `P_i * M * P_j`.
* `VonNeumannAlgebra.map_peirce_sum_of_isNonlinearDerivation`: four-block Peirce additivity
  `Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂`.
* `VonNeumannAlgebra.isAdditiveDerivation_of_isNonlinearDerivation_of_centralSupport_eq_one`,
  `VonNeumannAlgebra.isAdditiveDerivation_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.exists_derivationLieAlgebra_int_of_isNonlinearDerivation`,
  `VonNeumannAlgebra.isAdditiveDerivation_of_isNonlinearDerivation_top_lp_two`: automatic
  additivity of nonlinear derivations on von Neumann algebras with no central summands of type
  $\mathrm{I}_1$, its bridge to `TauCeti.derivationLieAlgebra ℤ M`, and specialization to
  $\mathcal{B}(\ell^2(\mathbb{N}))$.

## Source correspondence

* Zhaofang Bai, Shuanping Du, and Yu Guo, *The automatic additivity of $\xi$-Lie derivations on
  von Neumann algebras*, `arXiv:1302.3927v1`:
  * Section 1, Theorem 1.1 (lines 98–101): `isAdditiveDerivation_of_isNonlinearDerivation`,
    `exists_derivationLieAlgebra_int_of_isNonlinearDerivation`.
  * Section 3, Proof of Theorem 1.1, projection corner vanishing and inner-derivation
    normalization (lines 231–252):
    `peirce_two_map_proj_one_eq_zero_of_isNonlinearDerivation`,
    `peirce_one_map_proj_two_eq_zero_of_isNonlinearDerivation`,
    `peirce_one_map_proj_one_eq_zero_of_isNonlinearDerivation`,
    `peirce_two_map_proj_two_eq_zero_of_isNonlinearDerivation`,
    `map_proj_add_map_proj_eq_zero_of_isNonlinearDerivation`,
    `exists_inner_eq_on_peirce_proj_of_isNonlinearDerivation`,
    `peirce_map_eq_of_isNonlinearDerivation`.
  * Section 3, Proof of Theorem 1.1, Claim 1 (lines 259–295):
    `map_add_peirce_row_of_isNonlinearDerivation`,
    `map_add_peirce_col_of_isNonlinearDerivation`,
    `map_add_peirce_offDiag_of_isNonlinearDerivation`,
    `map_add_peirce_diag_of_isNonlinearDerivation`,
    `map_add_peirce_of_isNonlinearDerivation`.
  * Section 3, Proof of Theorem 1.1, Claim 2 and synthesis (lines 253–257, 297–316):
    `map_peirce_sum_of_isNonlinearDerivation`,
    `isAdditiveDerivation_of_isNonlinearDerivation_of_centralSupport_eq_one`.
-/

@[expose] public section

open VonNeumannAlgebra

namespace Papers.arxiv_1302_3927

namespace VonNeumannAlgebra

/-! ### Section 1: Peirce Algebra Helpers -/

section PeirceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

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

private lemma eq_zero_of_mul_proj_eq_zero {P₁ P₂ X : M} (hsum : P₁ + P₂ = 1)
    (h₁ : X * P₁ = 0) (h₂ : X * P₂ = 0) : X = 0 := by
  calc X = X * 1 := (mul_one X).symm
    _ = X * (P₁ + P₂) := by rw [hsum]
    _ = X * P₁ + X * P₂ := mul_add X P₁ P₂
    _ = 0 := by rw [h₁, h₂, add_zero]

private lemma eq_zero_of_proj_mul_eq_zero {P₁ P₂ X : M} (hsum : P₁ + P₂ = 1)
    (h₁ : P₁ * X = 0) (h₂ : P₂ * X = 0) : X = 0 := by
  calc X = 1 * X := (one_mul X).symm
    _ = (P₁ + P₂) * X := by rw [hsum]
    _ = P₁ * X + P₂ * X := add_mul P₁ P₂ X
    _ = 0 := by rw [h₁, h₂, add_zero]

private lemma peirce_four_sum {P₁ P₂ : M} (hsum : P₁ + P₂ = 1) (X : M) :
    P₁ * X * P₁ + P₁ * X * P₂ + P₂ * X * P₁ + P₂ * X * P₂ = X := by
  calc P₁ * X * P₁ + P₁ * X * P₂ + P₂ * X * P₁ + P₂ * X * P₂
      = (P₁ + P₂) * X * (P₁ + P₂) := by noncomm_ring
    _ = X := by rw [hsum, one_mul, mul_one]

private lemma map_proj_mul_add_mul_map_proj_eq_zero {P₁ P₂ : M} (hP₁P₂ : P₁ * P₂ = 0)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    Φ P₁ * P₂ + P₁ * Φ P₂ = 0 := by
  have hleib := Ring.isNonlinearDerivation_iff.mp hΦ P₁ P₂
  rw [hP₁P₂, hΦ.map_zero] at hleib
  exact hleib.symm

end PeirceHelpers

/-! ### Section 2: Inner-Derivation Normalization and Peirce Preservation -/

section NormalizationAndPeirce

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- For orthogonal `$*$-projections` `P₁, P₂ : M` and any nonlinear derivation `Φ : M → M`, the
`(2, 2)`-Peirce corner of `Φ P₁` vanishes: `P₂ * Φ P₁ * P₂ = 0`. -/
theorem peirce_two_map_proj_one_eq_zero_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    P₂ * Φ P₁ * P₂ = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have h0 := congrArg (fun x ↦ P₂ * x * P₂) (map_proj_mul_add_mul_map_proj_eq_zero hP₁P₂ hΦ)
  calc P₂ * Φ P₁ * P₂
      = P₂ * Φ P₁ * (P₂ * P₂) + (P₂ * P₁) * Φ P₂ * P₂ := by
          rw [hP₂.isIdempotentElem.eq, hP₂P₁, zero_mul, zero_mul, add_zero]
    _ = P₂ * (Φ P₁ * P₂ + P₁ * Φ P₂) * P₂ := by noncomm_ring
    _ = 0 := by rw [h0, mul_zero, zero_mul]

/-- For orthogonal `$*$-projections` `P₁, P₂ : M` and any nonlinear derivation `Φ : M → M`, the
`(1, 1)`-Peirce corner of `Φ P₂` vanishes: `P₁ * Φ P₂ * P₁ = 0`. -/
theorem peirce_one_map_proj_two_eq_zero_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    P₁ * Φ P₂ * P₁ = 0 :=
  peirce_two_map_proj_one_eq_zero_of_isNonlinearDerivation hP₂ hP₁
    (StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂) hΦ

/-- If `P₁ : M` is a `$*$-projection`, `M.centralSupport P₂ = 1`, and `Φ : M → M` is a nonlinear
derivation, then `P₁ * Φ P₁ * P₁ = 0`. -/
theorem peirce_one_map_proj_one_eq_zero_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    P₁ * Φ P₁ * P₁ = 0 := by
  have hleib := Ring.isNonlinearDerivation_iff.mp hΦ
  refine mul_proj_eq_zero_of_forall_peirce_mul_eq_zero hc₂ fun m ↦ ?_
  let M₁₂ : M := P₁ * m * P₂
  have hPM : P₁ * M₁₂ = M₁₂ := by
    dsimp only [M₁₂]
    rw [← mul_assoc, ← mul_assoc, hP₁.isIdempotentElem.eq]
  have h1 : Φ M₁₂ = Φ P₁ * M₁₂ + P₁ * Φ M₁₂ := by
    simpa only [hPM] using hleib P₁ M₁₂
  have h2 := congrArg (P₁ * ·) h1
  rw [mul_add, ← mul_assoc P₁ (Φ P₁) M₁₂, ← mul_assoc P₁ P₁ (Φ M₁₂),
    hP₁.isIdempotentElem.eq] at h2
  exact add_eq_right.mp h2.symm

/-- If `P₁, P₂ : M` are `$*$-projections`, `M.centralSupport P₁ = 1`, and `Φ : M → M` is a
nonlinear derivation, then `P₂ * Φ P₂ * P₂ = 0`. -/
theorem peirce_two_map_proj_two_eq_zero_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hc₁ : M.centralSupport P₁ = 1) {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    P₂ * Φ P₂ * P₂ = 0 := by
  have hleib := Ring.isNonlinearDerivation_iff.mp hΦ
  have h0 : P₂ * (Φ P₂ * P₂) = 0 :=
    proj_mul_eq_zero_of_forall_mul_peirce_eq_zero hc₁ hP₁.isSelfAdjoint hP₂.isSelfAdjoint
      fun m ↦ ?_
  · simpa only [mul_assoc] using h0
  · let M₁₂ : M := P₁ * m * P₂
    have hMP : M₁₂ * P₂ = M₁₂ := mul_right_of_peirce hP₂ (peirce_corner_eq hP₁ hP₂ m)
    have h1 : Φ M₁₂ = Φ M₁₂ * P₂ + M₁₂ * Φ P₂ := by
      simpa only [hMP] using hleib M₁₂ P₂
    have h2 := congrArg (· * P₂) h1
    rw [add_mul, mul_assoc (Φ M₁₂) P₂ P₂, hP₂.isIdempotentElem.eq, mul_assoc M₁₂ (Φ P₂) P₂] at h2
    exact add_eq_left.mp h2.symm

/-- For complementary `$*$-projections` `P₁, P₂ : M` (`P₁ * P₂ = 0`, `P₁ + P₂ = 1`) with
`M.centralSupport P₁ = 1` and `M.centralSupport P₂ = 1`, every nonlinear derivation `Φ : M → M`
satisfies `Φ P₁ + Φ P₂ = 0`. -/
theorem map_proj_add_map_proj_eq_zero_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    Φ P₁ + Φ P₂ = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have h11 : P₁ * (Φ P₁ + Φ P₂) * P₁ = 0 := by
    rw [mul_add, add_mul, peirce_one_map_proj_one_eq_zero_of_isNonlinearDerivation hP₁ hc₂ hΦ,
      peirce_one_map_proj_two_eq_zero_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hΦ, add_zero]
  have h22 : P₂ * (Φ P₁ + Φ P₂) * P₂ = 0 := by
    rw [mul_add, add_mul, peirce_two_map_proj_one_eq_zero_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hΦ,
      peirce_two_map_proj_two_eq_zero_of_isNonlinearDerivation hP₁ hP₂ hc₁ hΦ, add_zero]
  have h12 : P₁ * (Φ P₁ + Φ P₂) * P₂ = 0 := by
    have h0 := map_proj_mul_add_mul_map_proj_eq_zero hP₁P₂ hΦ
    calc P₁ * (Φ P₁ + Φ P₂) * P₂
        = P₁ * Φ P₁ * (P₂ * P₂) + (P₁ * P₁) * Φ P₂ * P₂ := by
            rw [hP₁.isIdempotentElem.eq, hP₂.isIdempotentElem.eq]; noncomm_ring
      _ = P₁ * (Φ P₁ * P₂ + P₁ * Φ P₂) * P₂ := by noncomm_ring
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have h21 : P₂ * (Φ P₁ + Φ P₂) * P₁ = 0 := by
    have h0 := map_proj_mul_add_mul_map_proj_eq_zero hP₂P₁ hΦ
    calc P₂ * (Φ P₁ + Φ P₂) * P₁
        = P₂ * Φ P₂ * (P₁ * P₁) + (P₂ * P₂) * Φ P₁ * P₁ := by
            rw [hP₁.isIdempotentElem.eq, hP₂.isIdempotentElem.eq]; noncomm_ring
      _ = P₂ * (Φ P₂ * P₁ + P₂ * Φ P₁) * P₁ := by noncomm_ring
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  rw [← peirce_four_sum hsum (Φ P₁ + Φ P₂), h11, h12, h21, h22, add_zero, add_zero, add_zero]

/-- **Inner-derivation normalization on complementary Peirce projections**: for complementary
`$*$-projections` `P₁, P₂ : M` with `M.centralSupport P₁ = 1` and `M.centralSupport P₂ = 1` and any
nonlinear derivation `Φ : M → M`, there exists `T₀ : M` (explicitly
`P₁ * Φ P₁ * P₂ - P₂ * Φ P₁ * P₁`) such that `Φ P₁ = P₁ * T₀ - T₀ * P₁`,
`Φ P₂ = P₂ * T₀ - T₀ * P₂`, and the perturbed map `Ψ T := Φ T - (T * T₀ - T₀ * T)` is a nonlinear
derivation vanishing at `P₁` and `P₂`. -/
theorem exists_inner_eq_on_peirce_proj_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    ∃ T₀ : M, Φ P₁ = P₁ * T₀ - T₀ * P₁ ∧ Φ P₂ = P₂ * T₀ - T₀ * P₂ ∧
      Ring.IsNonlinearDerivation (fun T : M ↦ Φ T - (T * T₀ - T₀ * T)) ∧
      (fun T : M ↦ Φ T - (T * T₀ - T₀ * T)) P₁ = 0 ∧
      (fun T : M ↦ Φ T - (T * T₀ - T₀ * T)) P₂ = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  let T₀ : M := P₁ * Φ P₁ * P₂ - P₂ * Φ P₁ * P₁
  have hP₁T₀ : P₁ * T₀ = P₁ * Φ P₁ * P₂ := by
    dsimp only [T₀]
    rw [mul_sub, ← mul_assoc P₁ (P₁ * Φ P₁) P₂, ← mul_assoc P₁ P₁ (Φ P₁),
      hP₁.isIdempotentElem.eq, ← mul_assoc P₁ (P₂ * Φ P₁) P₁, ← mul_assoc P₁ P₂ (Φ P₁),
      hP₁P₂, zero_mul, zero_mul, sub_zero]
  have hT₀P₁ : T₀ * P₁ = -(P₂ * Φ P₁ * P₁) := by
    dsimp only [T₀]
    rw [sub_mul, mul_assoc (P₁ * Φ P₁) P₂ P₁, hP₂P₁, mul_zero,
      mul_assoc (P₂ * Φ P₁) P₁ P₁, hP₁.isIdempotentElem.eq, zero_sub]
  have hΦP₁ : Φ P₁ = P₁ * T₀ - T₀ * P₁ := by
    rw [← peirce_four_sum hsum (Φ P₁),
      peirce_one_map_proj_one_eq_zero_of_isNonlinearDerivation hP₁ hc₂ hΦ,
      peirce_two_map_proj_one_eq_zero_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hΦ,
      zero_add, add_zero, hP₁T₀, hT₀P₁, sub_neg_eq_add]
  have hΦP₂ : Φ P₂ = P₂ * T₀ - T₀ * P₂ := by
    have hanti := map_proj_add_map_proj_eq_zero_of_isNonlinearDerivation
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΦ
    have hcomm_sum : (P₁ * T₀ - T₀ * P₁) + (P₂ * T₀ - T₀ * P₂) = 0 := by
      calc (P₁ * T₀ - T₀ * P₁) + (P₂ * T₀ - T₀ * P₂)
          = (P₁ + P₂) * T₀ - T₀ * (P₁ + P₂) := by noncomm_ring
        _ = 0 := by rw [hsum, one_mul, mul_one, sub_self]
    rw [eq_neg_of_add_eq_zero_right hanti, hΦP₁, eq_neg_of_add_eq_zero_right hcomm_sum]
  refine ⟨T₀, hΦP₁, hΦP₂, (Ring.isNonlinearDerivation_sub_inner_iff T₀).mpr hΦ, ?_, ?_⟩
  · dsimp only; rw [hΦP₁, sub_self]
  · dsimp only; rw [hΦP₂, sub_self]

/-- **Peirce block preservation**: if a nonlinear derivation `Φ : M → M` vanishes at `P` and `Q`,
then `Φ` preserves every element `T : M` satisfying `P * T * Q = T`. -/
theorem peirce_map_eq_of_isNonlinearDerivation
    {P Q T : M} {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ)
    (hP : Φ P = 0) (hQ : Φ Q = 0) (hT : P * T * Q = T) :
    P * Φ T * Q = Φ T := by
  have hleib := Ring.isNonlinearDerivation_iff.mp hΦ
  calc P * Φ T * Q
      = (Φ P * T + P * Φ T) * Q + P * T * Φ Q := by
          rw [hP, hQ, zero_mul, zero_add, mul_zero, add_zero]
    _ = Φ (P * T) * Q + P * T * Φ Q := by rw [hleib P T]
    _ = Φ (P * T * Q) := (hleib (P * T) Q).symm
    _ = Φ T := by rw [hT]

end NormalizationAndPeirce

/-! ### Section 3: Additivity on Peirce Blocks and Four-Block Sums -/

section PeirceAdditivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Mixed-row additivity for a normalized nonlinear derivation: if `Φ P₁ = 0` and `Φ P₂ = 0`, then
`Φ (T₁₁ + T₁₂) = Φ T₁₁ + Φ T₁₂` for `T₁₁` in the `(P₁, P₁)`-block and `T₁₂` in the
`(P₁, P₂)`-block. -/
theorem map_add_peirce_row_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₁₂ : M} (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂) :
    Φ (T₁₁ + T₁₂) = Φ T₁₁ + Φ T₁₂ := by
  have hleib := Ring.isNonlinearDerivation_iff.mp hΦ
  have hP₂P₁ : P₂ * P₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have hΦT₁₁ : P₁ * Φ T₁₁ * P₁ = Φ T₁₁ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₁ hT₁₁
  have hΦT₁₂ : P₁ * Φ T₁₂ * P₂ = Φ T₁₂ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₂ hT₁₂
  let D : M := Φ (T₁₁ + T₁₂) - (Φ T₁₁ + Φ T₁₂)
  have hDP₁ : D * P₁ = 0 := by
    refine mul_proj_eq_zero_of_forall_peirce_mul_eq_zero hc₂ fun m ↦ ?_
    let M₁₂ : M := P₁ * m * P₂
    have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
    have hΦM₁₂ : P₁ * Φ M₁₂ * P₂ = Φ M₁₂ :=
      peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₂ hM₁₂
    have hmul : (T₁₁ + T₁₂) * M₁₂ = T₁₁ * M₁₂ := by
      rw [add_mul, peirce_mul_eq_zero hT₁₂ hM₁₂ hP₂P₁, add_zero]
    have hmulΦ : (T₁₁ + T₁₂) * Φ M₁₂ = T₁₁ * Φ M₁₂ := by
      rw [add_mul, peirce_mul_eq_zero hT₁₂ hΦM₁₂ hP₂P₁, add_zero]
    have heq := congrArg Φ hmul
    rw [hleib (T₁₁ + T₁₂) M₁₂, hleib T₁₁ M₁₂, hmulΦ] at heq
    have h1 : Φ (T₁₁ + T₁₂) * M₁₂ = Φ T₁₁ * M₁₂ := add_right_cancel heq
    dsimp only [D]
    rw [sub_mul, add_mul, h1, peirce_mul_eq_zero hΦT₁₂ hM₁₂ hP₂P₁, add_zero, sub_self]
  have hDP₂ : D * P₂ = 0 := by
    refine mul_proj_eq_zero_of_forall_peirce_mul_eq_zero hc₁ fun m ↦ ?_
    let M₂₁ : M := P₂ * m * P₁
    have hM₂₁ : P₂ * M₂₁ * P₁ = M₂₁ := peirce_corner_eq hP₂ hP₁ m
    have hΦM₂₁ : P₂ * Φ M₂₁ * P₁ = Φ M₂₁ :=
      peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₂ hΦ₁ hM₂₁
    have hmul : (T₁₁ + T₁₂) * M₂₁ = T₁₂ * M₂₁ := by
      rw [add_mul, peirce_mul_eq_zero hT₁₁ hM₂₁ hP₁P₂, zero_add]
    have hmulΦ : (T₁₁ + T₁₂) * Φ M₂₁ = T₁₂ * Φ M₂₁ := by
      rw [add_mul, peirce_mul_eq_zero hT₁₁ hΦM₂₁ hP₁P₂, zero_add]
    have heq := congrArg Φ hmul
    rw [hleib (T₁₁ + T₁₂) M₂₁, hleib T₁₂ M₂₁, hmulΦ] at heq
    have h1 : Φ (T₁₁ + T₁₂) * M₂₁ = Φ T₁₂ * M₂₁ := add_right_cancel heq
    dsimp only [D]
    rw [sub_mul, add_mul, h1, peirce_mul_eq_zero hΦT₁₁ hM₂₁ hP₁P₂, zero_add, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_mul_proj_eq_zero hsum hDP₁ hDP₂)

/-- Mixed-column additivity for a normalized nonlinear derivation: if `Φ P₁ = 0` and `Φ P₂ = 0`,
then `Φ (T₁₂ + T₂₂) = Φ T₁₂ + Φ T₂₂` for `T₁₂` in the `(P₁, P₂)`-block and `T₂₂` in the
`(P₂, P₂)`-block. -/
theorem map_add_peirce_col_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₂ T₂₂ : M} (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) :
    Φ (T₁₂ + T₂₂) = Φ T₁₂ + Φ T₂₂ := by
  have hleib := Ring.isNonlinearDerivation_iff.mp hΦ
  have hP₂P₁ : P₂ * P₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have hΦT₁₂ : P₁ * Φ T₁₂ * P₂ = Φ T₁₂ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₂ hT₁₂
  have hΦT₂₂ : P₂ * Φ T₂₂ * P₂ = Φ T₂₂ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₂ hΦ₂ hT₂₂
  let D : M := Φ (T₁₂ + T₂₂) - (Φ T₁₂ + Φ T₂₂)
  have hP₂D : P₂ * D = 0 := by
    refine proj_mul_eq_zero_of_forall_mul_peirce_eq_zero hc₁ hP₁.isSelfAdjoint hP₂.isSelfAdjoint
      fun m ↦ ?_
    let M₁₂ : M := P₁ * m * P₂
    have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
    have hΦM₁₂ : P₁ * Φ M₁₂ * P₂ = Φ M₁₂ :=
      peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₂ hM₁₂
    have hmul : M₁₂ * (T₁₂ + T₂₂) = M₁₂ * T₂₂ := by
      rw [mul_add, peirce_mul_eq_zero hM₁₂ hT₁₂ hP₂P₁, zero_add]
    have hmulΦ : Φ M₁₂ * (T₁₂ + T₂₂) = Φ M₁₂ * T₂₂ := by
      rw [mul_add, peirce_mul_eq_zero hΦM₁₂ hT₁₂ hP₂P₁, zero_add]
    have heq := congrArg Φ hmul
    rw [hleib M₁₂ (T₁₂ + T₂₂), hleib M₁₂ T₂₂, hmulΦ] at heq
    have h1 : M₁₂ * Φ (T₁₂ + T₂₂) = M₁₂ * Φ T₂₂ := add_left_cancel heq
    dsimp only [D]
    rw [mul_sub, mul_add, h1, peirce_mul_eq_zero hM₁₂ hΦT₁₂ hP₂P₁, zero_add, sub_self]
  have hP₁D : P₁ * D = 0 := by
    refine proj_mul_eq_zero_of_forall_mul_peirce_eq_zero hc₂ hP₂.isSelfAdjoint hP₁.isSelfAdjoint
      fun m ↦ ?_
    let M₂₁ : M := P₂ * m * P₁
    have hM₂₁ : P₂ * M₂₁ * P₁ = M₂₁ := peirce_corner_eq hP₂ hP₁ m
    have hΦM₂₁ : P₂ * Φ M₂₁ * P₁ = Φ M₂₁ :=
      peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₂ hΦ₁ hM₂₁
    have hmul : M₂₁ * (T₁₂ + T₂₂) = M₂₁ * T₁₂ := by
      rw [mul_add, peirce_mul_eq_zero hM₂₁ hT₂₂ hP₁P₂, add_zero]
    have hmulΦ : Φ M₂₁ * (T₁₂ + T₂₂) = Φ M₂₁ * T₁₂ := by
      rw [mul_add, peirce_mul_eq_zero hΦM₂₁ hT₂₂ hP₁P₂, add_zero]
    have heq := congrArg Φ hmul
    rw [hleib M₂₁ (T₁₂ + T₂₂), hleib M₂₁ T₁₂, hmulΦ] at heq
    have h1 : M₂₁ * Φ (T₁₂ + T₂₂) = M₂₁ * Φ T₁₂ := add_left_cancel heq
    dsimp only [D]
    rw [mul_sub, mul_add, h1, peirce_mul_eq_zero hM₂₁ hΦT₂₂ hP₁P₂, add_zero, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_proj_mul_eq_zero hsum hP₁D hP₂D)

/-- Off-diagonal Peirce additivity for a normalized nonlinear derivation: if `Φ P₁ = 0` and
`Φ P₂ = 0`, then `Φ (T₁₂ + S₁₂) = Φ T₁₂ + Φ S₁₂` on the `(P₁, P₂)`-block. -/
theorem map_add_peirce_offDiag_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₂ S₁₂ : M} (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂) (hS₁₂ : P₁ * S₁₂ * P₂ = S₁₂) :
    Φ (T₁₂ + S₁₂) = Φ T₁₂ + Φ S₁₂ := by
  have hleib := Ring.isNonlinearDerivation_iff.mp hΦ
  have hP₂P₁ : P₂ * P₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have hP₁_idem : P₁ * P₁ * P₁ = P₁ := by
    rw [hP₁.isIdempotentElem.eq, hP₁.isIdempotentElem.eq]
  have hP₂_idem : P₂ * P₂ * P₂ = P₂ := by
    rw [hP₂.isIdempotentElem.eq, hP₂.isIdempotentElem.eq]
  have hΦT₁₂ : P₁ * Φ T₁₂ * P₂ = Φ T₁₂ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₂ hT₁₂
  have hΦS₁₂ : P₁ * Φ S₁₂ * P₂ = Φ S₁₂ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₂ hS₁₂
  have hfact : T₁₂ + S₁₂ = (P₁ + T₁₂) * (S₁₂ + P₂) := by
    calc T₁₂ + S₁₂
        = P₁ * S₁₂ + P₁ * P₂ + T₁₂ * S₁₂ + T₁₂ * P₂ := by
            rw [left_mul_of_peirce hP₁ hS₁₂, hP₁P₂, add_zero,
              peirce_mul_eq_zero hT₁₂ hS₁₂ hP₂P₁, add_zero,
              mul_right_of_peirce hP₂ hT₁₂, add_comm S₁₂ T₁₂]
      _ = (P₁ + T₁₂) * (S₁₂ + P₂) := by noncomm_ring
  have hmap_left : Φ (P₁ + T₁₂) = Φ T₁₂ := by
    rw [map_add_peirce_row_of_isNonlinearDerivation
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΦ hΦ₁ hΦ₂ hP₁_idem hT₁₂, hΦ₁, zero_add]
  have hmap_right : Φ (S₁₂ + P₂) = Φ S₁₂ := by
    rw [map_add_peirce_col_of_isNonlinearDerivation
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΦ hΦ₁ hΦ₂ hS₁₂ hP₂_idem, hΦ₂, add_zero]
  rw [hfact, hleib, hmap_left, hmap_right, mul_add, add_mul,
    peirce_mul_eq_zero hΦT₁₂ hS₁₂ hP₂P₁, mul_right_of_peirce hP₂ hΦT₁₂, zero_add,
    left_mul_of_peirce hP₁ hΦS₁₂, peirce_mul_eq_zero hT₁₂ hΦS₁₂ hP₂P₁, add_zero]

/-- Diagonal Peirce additivity for a normalized nonlinear derivation: if `Φ P₁ = 0` and
`Φ P₂ = 0`, then `Φ (T₁₁ + S₁₁) = Φ T₁₁ + Φ S₁₁` on the `(P₁, P₁)`-block. -/
theorem map_add_peirce_diag_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ S₁₁ : M} (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hS₁₁ : P₁ * S₁₁ * P₁ = S₁₁) :
    Φ (T₁₁ + S₁₁) = Φ T₁₁ + Φ S₁₁ := by
  have hleib := Ring.isNonlinearDerivation_iff.mp hΦ
  have hTS : P₁ * (T₁₁ + S₁₁) * P₁ = T₁₁ + S₁₁ := by
    rw [mul_add, add_mul, hT₁₁, hS₁₁]
  have hΦTS : P₁ * Φ (T₁₁ + S₁₁) * P₁ = Φ (T₁₁ + S₁₁) :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₁ hTS
  have hΦT₁₁ : P₁ * Φ T₁₁ * P₁ = Φ T₁₁ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₁ hT₁₁
  have hΦS₁₁ : P₁ * Φ S₁₁ * P₁ = Φ S₁₁ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₁ hS₁₁
  let D : M := Φ (T₁₁ + S₁₁) - (Φ T₁₁ + Φ S₁₁)
  have hDP : D * P₁ = D := by
    dsimp only [D]
    rw [sub_mul, add_mul, mul_right_of_peirce hP₁ hΦTS,
      mul_right_of_peirce hP₁ hΦT₁₁, mul_right_of_peirce hP₁ hΦS₁₁]
  have hDP₀ : D * P₁ = 0 := by
    refine mul_proj_eq_zero_of_forall_peirce_mul_eq_zero hc₂ fun m ↦ ?_
    let M₁₂ : M := P₁ * m * P₂
    have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
    have hTM₁₂ : P₁ * (T₁₁ * M₁₂) * P₂ = T₁₁ * M₁₂ :=
      peirce_mul_peirce hP₁ hP₂ hT₁₁ hM₁₂
    have hSM₁₂ : P₁ * (S₁₁ * M₁₂) * P₂ = S₁₁ * M₁₂ :=
      peirce_mul_peirce hP₁ hP₂ hS₁₁ hM₁₂
    have heq : Φ ((T₁₁ + S₁₁) * M₁₂) = Φ (T₁₁ * M₁₂) + Φ (S₁₁ * M₁₂) := by
      rw [add_mul, map_add_peirce_offDiag_of_isNonlinearDerivation
        hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΦ hΦ₁ hΦ₂ hTM₁₂ hSM₁₂]
    rw [hleib (T₁₁ + S₁₁) M₁₂, hleib T₁₁ M₁₂, hleib S₁₁ M₁₂] at heq
    have hsub : D * M₁₂ =
        (Φ (T₁₁ + S₁₁) * M₁₂ + (T₁₁ + S₁₁) * Φ M₁₂) -
          ((Φ T₁₁ * M₁₂ + T₁₁ * Φ M₁₂) + (Φ S₁₁ * M₁₂ + S₁₁ * Φ M₁₂)) := by
      dsimp only [D]; noncomm_ring
    rw [hsub, heq, sub_self]
  exact sub_eq_zero.mp (hDP.symm.trans hDP₀)

/-- **Peirce block additivity**: for complementary `$*$-projections` `P₁, P₂ : M` with central
carrier `1` and any nonlinear derivation `Φ : M → M` satisfying `Φ P₁ = 0` and `Φ P₂ = 0`, `Φ` is
additive on each of the four Peirce blocks `Pi * M * Pj` (`Pi, Pj ∈ {P₁, P₂}`). -/
theorem map_add_peirce_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {Pi Pj T S : M} (hPi : Pi = P₁ ∨ Pi = P₂) (hPj : Pj = P₁ ∨ Pj = P₂)
    (hT : Pi * T * Pj = T) (hS : Pi * S * Pj = S) :
    Φ (T + S) = Φ T + Φ S := by
  have hP₂P₁ : P₂ * P₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  rcases hPi with rfl | rfl <;> rcases hPj with rfl | rfl
  · exact map_add_peirce_diag_of_isNonlinearDerivation
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΦ hΦ₁ hΦ₂ hT hS
  · exact map_add_peirce_offDiag_of_isNonlinearDerivation
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΦ hΦ₁ hΦ₂ hT hS
  · exact map_add_peirce_offDiag_of_isNonlinearDerivation
      hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hΦ hΦ₂ hΦ₁ hT hS
  · exact map_add_peirce_diag_of_isNonlinearDerivation
      hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hΦ hΦ₂ hΦ₁ hT hS

private lemma sub_map_peirce_sum_mul_proj_eq_zero
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₁₂ T₂₁ T₂₂ : M}
    (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂)
    (hT₂₁ : P₂ * T₂₁ * P₁ = T₂₁) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) :
    (Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) - (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂)) * P₁ = 0 := by
  have hleib := Ring.isNonlinearDerivation_iff.mp hΦ
  have hP₂P₁ : P₂ * P₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have hΦT₁₂ : P₁ * Φ T₁₂ * P₂ = Φ T₁₂ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₂ hT₁₂
  have hΦT₂₂ : P₂ * Φ T₂₂ * P₂ = Φ T₂₂ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₂ hΦ₂ hT₂₂
  refine mul_proj_eq_zero_of_forall_peirce_mul_eq_zero hc₂ fun m ↦ ?_
  let M₁₂ : M := P₁ * m * P₂
  have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
  have hΦM₁₂ : P₁ * Φ M₁₂ * P₂ = Φ M₁₂ :=
    peirce_map_eq_of_isNonlinearDerivation hΦ hΦ₁ hΦ₂ hM₁₂
  have hmul : (T₁₁ + T₁₂ + T₂₁ + T₂₂) * M₁₂ = T₁₁ * M₁₂ + T₂₁ * M₁₂ := by
    rw [add_mul, add_mul, add_mul,
      peirce_mul_eq_zero hT₁₂ hM₁₂ hP₂P₁, peirce_mul_eq_zero hT₂₂ hM₁₂ hP₂P₁, add_zero, add_zero]
  have hmulΦ : (T₁₁ + T₁₂ + T₂₁ + T₂₂) * Φ M₁₂ = T₁₁ * Φ M₁₂ + T₂₁ * Φ M₁₂ := by
    rw [add_mul, add_mul, add_mul,
      peirce_mul_eq_zero hT₁₂ hΦM₁₂ hP₂P₁, peirce_mul_eq_zero hT₂₂ hΦM₁₂ hP₂P₁,
      add_zero, add_zero]
  have hcol : Φ (T₁₁ * M₁₂ + T₂₁ * M₁₂) = Φ (T₁₁ * M₁₂) + Φ (T₂₁ * M₁₂) :=
    map_add_peirce_col_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΦ hΦ₁ hΦ₂
      (peirce_mul_peirce hP₁ hP₂ hT₁₁ hM₁₂) (peirce_mul_peirce hP₂ hP₂ hT₂₁ hM₁₂)
  have heq : Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) * M₁₂ + (T₁₁ * Φ M₁₂ + T₂₁ * Φ M₁₂) =
      (Φ T₁₁ * M₁₂ + T₁₁ * Φ M₁₂) + (Φ T₂₁ * M₁₂ + T₂₁ * Φ M₁₂) := by
    calc Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) * M₁₂ + (T₁₁ * Φ M₁₂ + T₂₁ * Φ M₁₂)
        = Φ ((T₁₁ + T₁₂ + T₂₁ + T₂₂) * M₁₂) := by
            rw [hleib (T₁₁ + T₁₂ + T₂₁ + T₂₂) M₁₂, hmulΦ]
      _ = Φ (T₁₁ * M₁₂ + T₂₁ * M₁₂) := by rw [hmul]
      _ = (Φ T₁₁ * M₁₂ + T₁₁ * Φ M₁₂) + (Φ T₂₁ * M₁₂ + T₂₁ * Φ M₁₂) := by
            rw [hcol, hleib T₁₁ M₁₂, hleib T₂₁ M₁₂]
  have hsub :
      (Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) - (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂)) * M₁₂ =
        (Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) * M₁₂ + (T₁₁ * Φ M₁₂ + T₂₁ * Φ M₁₂)) -
          ((Φ T₁₁ * M₁₂ + T₁₁ * Φ M₁₂) + (Φ T₂₁ * M₁₂ + T₂₁ * Φ M₁₂)) -
          Φ T₁₂ * M₁₂ - Φ T₂₂ * M₁₂ := by
    noncomm_ring
  rw [hsub, heq, sub_self, peirce_mul_eq_zero hΦT₁₂ hM₁₂ hP₂P₁,
    peirce_mul_eq_zero hΦT₂₂ hM₁₂ hP₂P₁, sub_zero, sub_zero]

/-- **Four-block Peirce sum additivity**: for complementary `$*$-projections` `P₁, P₂ : M` with
central carrier `1` and any nonlinear derivation `Φ : M → M` satisfying `Φ P₁ = 0` and `Φ P₂ = 0`,
`Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂` whenever each `T_ij` lies in the
`(P_i, P_j)`-Peirce block. -/
theorem map_peirce_sum_of_isNonlinearDerivation
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₁₂ T₂₁ T₂₂ : M}
    (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂)
    (hT₂₁ : P₂ * T₂₁ * P₁ = T₂₁) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) :
    Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂ := by
  have hP₂P₁ : P₂ * P₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  have h1 := sub_map_peirce_sum_mul_proj_eq_zero
    hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΦ hΦ₁ hΦ₂ hT₁₁ hT₁₂ hT₂₁ hT₂₂
  have h2' := sub_map_peirce_sum_mul_proj_eq_zero
    hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hΦ hΦ₂ hΦ₁ hT₂₂ hT₂₁ hT₁₂ hT₁₁
  have hcomm_in : T₂₂ + T₂₁ + T₁₂ + T₁₁ = T₁₁ + T₁₂ + T₂₁ + T₂₂ := by abel
  have hcomm_out : Φ T₂₂ + Φ T₂₁ + Φ T₁₂ + Φ T₁₁ = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂ := by abel
  rw [hcomm_in, hcomm_out] at h2'
  exact sub_eq_zero.mp (eq_zero_of_mul_proj_eq_zero hsum h1 h2')

end PeirceAdditivity

/-! ### Section 4: Automatic Additivity of Nonlinear Derivations -/

section MainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `M : VonNeumannAlgebra H` admits complementary `$*$-projections` `P₁, P₂ : M` with central
carrier `1`, then every nonlinear derivation `Φ : M → M` is an additive derivation. -/
theorem isAdditiveDerivation_of_isNonlinearDerivation_of_centralSupport_eq_one
    {M : VonNeumannAlgebra H} {P₁ P₂ : M}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    Ring.IsAdditiveDerivation Φ := by
  obtain ⟨T₀, -, -, hΨ, hΨ₁, hΨ₂⟩ :=
    exists_inner_eq_on_peirce_proj_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΦ
  refine (Ring.isAdditiveDerivation_sub_inner_iff T₀).mp
    (Ring.isAdditiveDerivation_iff.mpr ⟨fun T S ↦ ?_, hΨ⟩)
  let Ψ : M → M := fun X ↦ Φ X - (X * T₀ - T₀ * X)
  have hdecomp : ∀ X : M,
      Ψ X = Ψ (P₁ * X * P₁) + Ψ (P₁ * X * P₂) + Ψ (P₂ * X * P₁) + Ψ (P₂ * X * P₂) := fun X ↦ by
    conv_lhs => rw [← peirce_four_sum hsum X]
    exact map_peirce_sum_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΨ hΨ₁ hΨ₂
      (peirce_corner_eq hP₁ hP₁ X) (peirce_corner_eq hP₁ hP₂ X)
      (peirce_corner_eq hP₂ hP₁ X) (peirce_corner_eq hP₂ hP₂ X)
  have hb11 : Ψ (P₁ * (T + S) * P₁) = Ψ (P₁ * T * P₁) + Ψ (P₁ * S * P₁) := by
    rw [mul_add, add_mul]
    exact map_add_peirce_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΨ hΨ₁ hΨ₂
      (Or.inl rfl) (Or.inl rfl) (peirce_corner_eq hP₁ hP₁ T) (peirce_corner_eq hP₁ hP₁ S)
  have hb12 : Ψ (P₁ * (T + S) * P₂) = Ψ (P₁ * T * P₂) + Ψ (P₁ * S * P₂) := by
    rw [mul_add, add_mul]
    exact map_add_peirce_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΨ hΨ₁ hΨ₂
      (Or.inl rfl) (Or.inr rfl) (peirce_corner_eq hP₁ hP₂ T) (peirce_corner_eq hP₁ hP₂ S)
  have hb21 : Ψ (P₂ * (T + S) * P₁) = Ψ (P₂ * T * P₁) + Ψ (P₂ * S * P₁) := by
    rw [mul_add, add_mul]
    exact map_add_peirce_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΨ hΨ₁ hΨ₂
      (Or.inr rfl) (Or.inl rfl) (peirce_corner_eq hP₂ hP₁ T) (peirce_corner_eq hP₂ hP₁ S)
  have hb22 : Ψ (P₂ * (T + S) * P₂) = Ψ (P₂ * T * P₂) + Ψ (P₂ * S * P₂) := by
    rw [mul_add, add_mul]
    exact map_add_peirce_of_isNonlinearDerivation hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hΨ hΨ₁ hΨ₂
      (Or.inr rfl) (Or.inr rfl) (peirce_corner_eq hP₂ hP₂ T) (peirce_corner_eq hP₂ hP₂ S)
  change Ψ (T + S) = Ψ T + Ψ S
  rw [hdecomp (T + S), hdecomp T, hdecomp S, hb11, hb12, hb21, hb22]
  abel

/-- **Automatic Additivity of Nonlinear Derivations**: if `M : VonNeumannAlgebra H` has no central
summands of type $\mathrm{I}_1$, then every nonlinear derivation `Φ : M → M` is an additive
derivation. -/
theorem isAdditiveDerivation_of_isNonlinearDerivation
    {M : VonNeumannAlgebra H} (hM : HasNoTypeI1Summand M)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    Ring.IsAdditiveDerivation Φ := by
  by_cases hH : Nontrivial H
  · obtain ⟨P₁, hP₁_cf, hc₁, -, -, hP₂_cf, hc₂⟩ :=
      exists_nontrivial_isCoreFreeProjection_centralSupport_eq_one hM
    have hP₁ : IsStarProjection P₁ := hP₁_cf.isStarProjection
    have hP₂ : IsStarProjection (1 - P₁) := hP₂_cf.isStarProjection
    have hP₁P₂ : P₁ * (1 - P₁) = 0 := by
      rw [mul_sub, mul_one, hP₁.isIdempotentElem.eq, sub_self]
    exact isAdditiveDerivation_of_isNonlinearDerivation_of_centralSupport_eq_one
      hP₁ hP₂ hP₁P₂ (add_sub_cancel P₁ 1) hc₁ hc₂ hΦ
  · have hSub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    refine Ring.isAdditiveDerivation_iff.mpr ⟨fun T S ↦ ?_, hΦ⟩
    exact Subtype.ext (ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _)

/-- Every nonlinear derivation `Φ : M → M` on a von Neumann algebra `M : VonNeumannAlgebra H`
without central summands of type $\mathrm{I}_1$ arises from an additive (`ℤ`-linear) derivation in
`TauCeti.derivationLieAlgebra ℤ M`. -/
theorem exists_derivationLieAlgebra_int_of_isNonlinearDerivation
    {M : VonNeumannAlgebra H} (hM : HasNoTypeI1Summand M)
    {Φ : M → M} (hΦ : Ring.IsNonlinearDerivation Φ) :
    ∃ D ∈ TauCeti.derivationLieAlgebra ℤ M, ⇑D = Φ :=
  Ring.isAdditiveDerivation_iff_exists_derivationLieAlgebra_int.mp
    (isAdditiveDerivation_of_isNonlinearDerivation hM hΦ)

/-- Concrete intended-domain specialization: every nonlinear derivation on the full operator
algebra $\mathcal{B}(\ell^2(\mathbb{N}))$ (`⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)`) is an
additive derivation. -/
theorem isAdditiveDerivation_of_isNonlinearDerivation_top_lp_two
    {Φ : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) →
      (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))}
    (hΦ : Ring.IsNonlinearDerivation Φ) :
    Ring.IsAdditiveDerivation Φ :=
  isAdditiveDerivation_of_isNonlinearDerivation hasNoTypeI1Summand_top_lp_two hΦ

end MainTheorem

end VonNeumannAlgebra

end Papers.arxiv_1302_3927
