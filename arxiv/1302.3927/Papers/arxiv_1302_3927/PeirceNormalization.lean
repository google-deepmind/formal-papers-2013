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
public import Papers.arxiv_1302_3927.PeirceBlock
public import Papers.arxiv_1302_3927.PeirceXiLie

import Mathlib.Tactic.NoncommRing

/-!
# Inner-Derivation Normalization and Mixed Peirce Additivity for $\xi$-Lie Derivations

This module formalizes the inner-derivation projection normalization, mixed diagonal/off-diagonal
two-block Peirce additivity, off-diagonal Peirce block additivity for nonlinear $\xi$-Lie
derivations ($\xi \neq 0, 1$) on concrete von Neumann algebras, and a concrete rank-one Peirce
witness on $\mathcal{B}(\ell^2(\mathbb{N}))$ illustrating why minimal core-free projections have
abelian corners, under standard Lean axioms.

## Main declarations

* `VonNeumannAlgebra.xiLie_diag_sum_map_proj_peirce_eq_zero`,
  `VonNeumannAlgebra.peirce_diag_sum_map_proj_mem_xi_central`,
  `VonNeumannAlgebra.peirce_corners_map_proj_eq_zero_of_xiLie`,
  `VonNeumannAlgebra.peirce_one_map_proj_one_eq_zero_of_xiLie`,
  `VonNeumannAlgebra.peirce_two_map_proj_two_eq_zero_of_xiLie`,
  `VonNeumannAlgebra.map_proj_add_map_proj_eq_zero_of_xiLie`,
  `VonNeumannAlgebra.exists_inner_eq_on_peirce_proj_of_xiLie`: diagonal Peirce centralizer
  identities, corner vanishing for $\Phi(P_1)$ and $\Phi(P_2)$, anti-symmetry
  $\Phi(P_1) + \Phi(P_2) = 0$, and inner-derivation normalization on complementary Peirce
  projections of central carrier $1$ for $\xi \neq 0, 1$.
* `VonNeumannAlgebra.map_add_peirce_diag_offDiag_right_of_xiLie`,
  `VonNeumannAlgebra.map_add_peirce_diag_offDiag_left_of_xiLie`,
  `VonNeumannAlgebra.map_add_peirce_diag_offDiag_of_xiLie`: mixed two-block Peirce additivity
  $\Phi(T_{ii} + T_{ij}) = \Phi(T_{ii}) + \Phi(T_{ij})$ and
  $\Phi(T_{ii} + T_{ji}) = \Phi(T_{ii}) + \Phi(T_{ji})$ ($1 \le i \neq j \le 2$).
* `VonNeumannAlgebra.map_add_peirce_offDiag_one_two_of_xiLie`,
  `VonNeumannAlgebra.map_add_peirce_offDiag_of_xiLie`: additivity of a normalized nonlinear
  $\xi$-Lie derivation on the off-diagonal Peirce blocks $P_1 M P_2$ and $P_2 M P_1$.
* `VonNeumannAlgebra.exists_coreFree_abelian_corner_comm_annihilator_top_lp_two`: concrete witness
  in $\mathcal{B}(\ell^2(\mathbb{N}))$ exhibiting a nontrivial core-free projection $P_1$ with
  central carrier $1$ (and core-free complement $1 - P_1$ of central carrier $1$) whose corner
  $P_1 \mathcal{M} P_1$ is commutative, together with $X \in (1 - P_1) \mathcal{M} P_1$ satisfying
  $X R_{11} [N_{11}, M_{11}] = 0$ for all $R_{11}, N_{11}, M_{11} \in P_1 \mathcal{M} P_1$ while
  $X P_1 \neq 0$.

## Source correspondence

* Zhaofang Bai, Shuanping Du, and Yu Guo, *The automatic additivity of $\xi$-Lie derivations on
  von Neumann algebras*, `arXiv:1302.3927v1`, Section 3 (`Proof of Theorem 1.2`):
  * Claim 1 and equations (2)–(4), inner-derivation normalization (lines 323–369):
    `xiLie_diag_sum_map_proj_peirce_eq_zero`,
    `peirce_diag_sum_map_proj_mem_xi_central`,
    `peirce_corners_map_proj_eq_zero_of_xiLie`,
    `peirce_one_map_proj_one_eq_zero_of_xiLie`,
    `peirce_two_map_proj_two_eq_zero_of_xiLie`,
    `map_proj_add_map_proj_eq_zero_of_xiLie`,
    `exists_inner_eq_on_peirce_proj_of_xiLie`.
  * Claim 4 (lines 436–460):
    `map_add_peirce_diag_offDiag_right_of_xiLie`,
    `map_add_peirce_diag_offDiag_left_of_xiLie`,
    `map_add_peirce_diag_offDiag_of_xiLie`.
  * Claim 5 (lines 462–474):
    `map_add_peirce_offDiag_one_two_of_xiLie`,
    `map_add_peirce_offDiag_of_xiLie`.
  * Formalization note witness for Claim 2 at $\xi = -1$ (line 420):
    `exists_coreFree_abelian_corner_comm_annihilator_top_lp_two`.
-/

@[expose] public section

open scoped InnerProductSpace
open VonNeumannAlgebra

namespace Papers.arxiv_1302_3927

namespace VonNeumannAlgebra

/-! ### Section 1: Internal Peirce Algebra Helpers -/

section PeirceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma proj_mul_symm {P Q : M} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = 0) : Q * P = 0 :=
  StarProjection.mul_eq_zero_symm_of_isStarProjection hP hQ hPQ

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

/-! ### Section 2: Inner-Derivation Normalization on Complementary Peirce Projections -/

section InnerNormalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- For orthogonal `$*$-projections` `P₁, P₂ : M` and any nonlinear `ξ`-Lie derivation `Φ : M → M`,
the diagonal corner sum `P₁ * Φ P₁ * P₁ + P₂ * Φ P₁ * P₂` has vanishing `ξ`-Lie bracket with
`P₁ * m * P₂` for every `m : M`. -/
theorem xiLie_diag_sum_map_proj_peirce_eq_zero
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) {ξ : ℂ} {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (m : M) :
    Ring.xiLie ξ (P₁ * Φ P₁ * P₁ + P₂ * Φ P₁ * P₂) (P₁ * m * P₂) = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  let M₁₂ : M := P₁ * m * P₂
  have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
  have hexp : Φ M₁₂ =
      Φ P₁ * M₁₂ - ξ • (M₁₂ * Φ P₁) + (P₁ * Φ M₁₂ - ξ • (Φ M₁₂ * P₁)) := by
    have heq := Ring.isNonlinearXiLieDerivation_iff.mp hΦ P₁ M₁₂
    rwa [xiLie_proj_left_peirce_offDiag hP₁ hP₂ hP₁P₂ hM₁₂, Ring.xiLie_def, Ring.xiLie_def] at heq
  have hcorner := congrArg (fun x ↦ P₁ * x * P₂) hexp
  have ht1 : P₁ * (Φ P₁ * M₁₂) * P₂ = (P₁ * Φ P₁ * P₁) * M₁₂ := by
    calc P₁ * (Φ P₁ * M₁₂) * P₂
        = P₁ * Φ P₁ * (M₁₂ * P₂) := by simp only [mul_assoc]
      _ = P₁ * Φ P₁ * (P₁ * M₁₂) := by
          rw [mul_right_of_peirce hP₂ hM₁₂, left_mul_of_peirce hP₁ hM₁₂]
      _ = (P₁ * Φ P₁ * P₁) * M₁₂ := by simp only [mul_assoc]
  have ht2 : P₁ * (ξ • (M₁₂ * Φ P₁)) * P₂ = ξ • (M₁₂ * (P₂ * Φ P₁ * P₂)) := by
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc P₁ * (M₁₂ * Φ P₁) * P₂
        = (P₁ * M₁₂) * Φ P₁ * P₂ := by simp only [mul_assoc]
      _ = (M₁₂ * P₂) * Φ P₁ * P₂ := by
          rw [left_mul_of_peirce hP₁ hM₁₂, mul_right_of_peirce hP₂ hM₁₂]
      _ = M₁₂ * (P₂ * Φ P₁ * P₂) := by simp only [mul_assoc]
  have ht3 : P₁ * (P₁ * Φ M₁₂) * P₂ = P₁ * Φ M₁₂ * P₂ := by
    rw [← mul_assoc P₁ P₁ (Φ M₁₂), hP₁.isIdempotentElem.eq]
  have ht4 : P₁ * (ξ • (Φ M₁₂ * P₁)) * P₂ = 0 := by
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc P₁ (Φ M₁₂) P₁,
      mul_assoc (P₁ * Φ M₁₂) P₁ P₂, hP₁P₂, mul_zero, smul_zero]
  have hsplit :
      P₁ * (Φ P₁ * M₁₂ - ξ • (M₁₂ * Φ P₁) + (P₁ * Φ M₁₂ - ξ • (Φ M₁₂ * P₁))) * P₂ =
        (P₁ * (Φ P₁ * M₁₂) * P₂ - P₁ * (ξ • (M₁₂ * Φ P₁)) * P₂) +
          (P₁ * (P₁ * Φ M₁₂) * P₂ - P₁ * (ξ • (Φ M₁₂ * P₁)) * P₂) := by
    noncomm_ring
  rw [hsplit, ht1, ht2, ht3, ht4, sub_zero] at hcorner
  have hdiff0 : (P₁ * Φ P₁ * P₁) * M₁₂ - ξ • (M₁₂ * (P₂ * Φ P₁ * P₂)) = 0 :=
    add_eq_right.mp hcorner.symm
  have h11 : P₁ * (P₁ * Φ P₁ * P₁) * P₁ = P₁ * Φ P₁ * P₁ := peirce_corner_eq hP₁ hP₁ (Φ P₁)
  have h22 : P₂ * (P₂ * Φ P₁ * P₂) * P₂ = P₂ * Φ P₁ * P₂ := peirce_corner_eq hP₂ hP₂ (Φ P₁)
  change Ring.xiLie ξ (P₁ * Φ P₁ * P₁ + P₂ * Φ P₁ * P₂) M₁₂ = 0
  rw [Ring.xiLie_def, add_mul, mul_add, peirce_mul_eq_zero h22 hM₁₂ hP₂P₁, add_zero,
    peirce_mul_eq_zero hM₁₂ h11 hP₂P₁, zero_add]
  exact hdiff0

/-- For complementary `$*$-projections` `P₁, P₂ : M` with central carrier `1`, any `ξ ≠ 0`, and any
nonlinear `ξ`-Lie derivation `Φ : M → M`, there exists `Z ∈ Subalgebra.center ℂ M` such that
`P₁ * Φ P₁ * P₁ + P₂ * Φ P₁ * P₂ = (ξ • P₁ + P₂) * Z`. -/
theorem peirce_diag_sum_map_proj_mem_xi_central
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    ∃ Z ∈ Subalgebra.center ℂ M,
      P₁ * Φ P₁ * P₁ + P₂ * Φ P₁ * P₂ = (ξ • P₁ + P₂) * Z := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  obtain ⟨-, Z, hZ, heq⟩ :=
    exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0
      (xiLie_diag_sum_map_proj_peirce_eq_zero hP₁ hP₂ hP₁P₂ hΦ)
  have h12 : P₁ * (P₁ * Φ P₁ * P₁ + P₂ * Φ P₁ * P₂) * P₂ = 0 := by
    calc P₁ * (P₁ * Φ P₁ * P₁ + P₂ * Φ P₁ * P₂) * P₂
        = P₁ * (P₁ * Φ P₁) * (P₁ * P₂) + (P₁ * P₂) * Φ P₁ * P₂ * P₂ := by noncomm_ring
      _ = 0 := by rw [hP₁P₂, mul_zero, zero_mul, zero_mul, zero_mul, add_zero]
  rw [h12, zero_add] at heq
  exact ⟨Z, hZ, heq⟩

/-- For orthogonal `$*$-projections` `P₁, P₂ : M`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear `ξ`-Lie
derivation `Φ : M → M`, expanding `Φ ([P₁, P₂]_ξ) = 0` yields `P₁ * Φ P₂ * P₁ = 0`,
`P₂ * Φ P₁ * P₂ = 0`, `P₁ * Φ P₁ * P₂ + P₁ * Φ P₂ * P₂ = 0`, and
`P₂ * Φ P₁ * P₁ + P₂ * Φ P₂ * P₁ = 0`. -/
theorem peirce_corners_map_proj_eq_zero_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    P₁ * Φ P₂ * P₁ = 0 ∧ P₂ * Φ P₁ * P₂ = 0 ∧
      P₁ * Φ P₁ * P₂ + P₁ * Φ P₂ * P₂ = 0 ∧
      P₂ * Φ P₁ * P₁ + P₂ * Φ P₂ * P₁ = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  have hlie0 : Ring.xiLie ξ P₁ P₂ = 0 := by
    rw [Ring.xiLie_def, hP₁P₂, hP₂P₁, smul_zero, sub_zero]
  have hE : Φ P₁ * P₂ - ξ • (P₂ * Φ P₁) + (P₁ * Φ P₂ - ξ • (Φ P₂ * P₁)) = 0 := by
    have heq := Ring.isNonlinearXiLieDerivation_iff.mp hΦ P₁ P₂
    rw [hlie0, hΦ.map_zero, Ring.xiLie_def, Ring.xiLie_def] at heq
    exact heq.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := congrArg (fun x ↦ P₁ * x * P₁) hE
    have hrew :
        P₁ * (Φ P₁ * P₂ - ξ • (P₂ * Φ P₁) + (P₁ * Φ P₂ - ξ • (Φ P₂ * P₁))) * P₁ =
          P₁ * Φ P₁ * (P₂ * P₁) - ξ • ((P₁ * P₂) * Φ P₁ * P₁) +
            ((P₁ * P₁) * Φ P₂ * P₁ - ξ • (P₁ * Φ P₂ * (P₁ * P₁))) := by
      rw [mul_add, add_mul, mul_sub, sub_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]
    rw [hrew, hP₂P₁, hP₁P₂, hP₁.isIdempotentElem.eq, mul_zero, zero_mul, zero_mul,
      smul_zero, sub_zero, zero_add, mul_zero, zero_mul] at hc
    have hc' : (1 - ξ) • (P₁ * Φ P₂ * P₁) = 0 := by rw [sub_smul, one_smul]; exact hc
    exact smul_eq_zero_cancel h1ξ hc'
  · have hc := congrArg (fun x ↦ P₂ * x * P₂) hE
    have hrew' :
        P₂ * (Φ P₁ * P₂ - ξ • (P₂ * Φ P₁) + (P₁ * Φ P₂ - ξ • (Φ P₂ * P₁))) * P₂ =
          (P₂ * Φ P₁ * (P₂ * P₂) - ξ • ((P₂ * P₂) * Φ P₁ * P₂)) +
            ((P₂ * P₁) * Φ P₂ * P₂ - ξ • (P₂ * Φ P₂ * (P₁ * P₂))) := by
      rw [mul_add, add_mul, mul_sub, sub_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]
    rw [hrew', hP₂.isIdempotentElem.eq, hP₂P₁, hP₁P₂, zero_mul, zero_mul, mul_zero,
      smul_zero, sub_zero, add_zero, mul_zero, zero_mul] at hc
    have hc' : (1 - ξ) • (P₂ * Φ P₁ * P₂) = 0 := by rw [sub_smul, one_smul]; exact hc
    exact smul_eq_zero_cancel h1ξ hc'
  · have hc := congrArg (fun x ↦ P₁ * x * P₂) hE
    have hrew :
        P₁ * (Φ P₁ * P₂ - ξ • (P₂ * Φ P₁) + (P₁ * Φ P₂ - ξ • (Φ P₂ * P₁))) * P₂ =
          (P₁ * Φ P₁ * (P₂ * P₂) - ξ • ((P₁ * P₂) * Φ P₁ * P₂)) +
            ((P₁ * P₁) * Φ P₂ * P₂ - ξ • (P₁ * Φ P₂ * (P₁ * P₂))) := by
      rw [mul_add, add_mul, mul_sub, sub_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]
    rw [hrew, hP₂.isIdempotentElem.eq, hP₁.isIdempotentElem.eq, hP₁P₂, zero_mul, zero_mul,
      mul_zero, smul_zero, sub_zero, sub_zero, mul_zero, zero_mul] at hc
    exact hc
  · have hc := congrArg (fun x ↦ P₂ * x * P₁) hE
    have hrew :
        P₂ * (Φ P₁ * P₂ - ξ • (P₂ * Φ P₁) + (P₁ * Φ P₂ - ξ • (Φ P₂ * P₁))) * P₁ =
          (P₂ * Φ P₁ * (P₂ * P₁) - ξ • ((P₂ * P₂) * Φ P₁ * P₁)) +
            ((P₂ * P₁) * Φ P₂ * P₁ - ξ • (P₂ * Φ P₂ * (P₁ * P₁))) := by
      rw [mul_add, add_mul, mul_sub, sub_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]
    rw [hrew, hP₂.isIdempotentElem.eq, hP₁.isIdempotentElem.eq, hP₂P₁, mul_zero, zero_mul,
      zero_mul, zero_sub, zero_sub, mul_zero, zero_mul, ← neg_add, ← smul_add] at hc
    exact smul_eq_zero_cancel hξ0 (neg_eq_zero.mp hc)

/-- For complementary `$*$-projections` `P₁, P₂ : M` with central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`,
and any nonlinear `ξ`-Lie derivation `Φ : M → M`, `P₁ * Φ P₁ * P₁ = 0`. -/
theorem peirce_one_map_proj_one_eq_zero_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    P₁ * Φ P₁ * P₁ = 0 := by
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  obtain ⟨Z, hZ, hZeq⟩ :=
    peirce_diag_sum_map_proj_mem_xi_central hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hΦ
  have h22 : P₂ * Φ P₁ * P₂ = 0 :=
    (peirce_corners_map_proj_eq_zero_of_xiLie hP₁ hP₂ hP₁P₂ hξ0 hξ1 hΦ).2.1
  rw [h22, add_zero] at hZeq
  have hlie0 : Ring.xiLie ξ ((ξ • P₁ + P₂) * Z) P₂ = 0 := by
    rw [← hZeq]
    exact xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ (peirce_corner_eq hP₁ hP₁ (Φ P₁))
  rw [xiLie_xi_proj_central_proj_right hP₁ hP₂ hP₁P₂ hZ] at hlie0
  have hZP₂ : Z * P₂ = 0 := smul_eq_zero_cancel h1ξ hlie0
  have hZ0 : Z = 0 := eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZ hc₂ hZP₂
  rw [hZeq, hZ0, mul_zero]

/-- For complementary `$*$-projections` `P₁, P₂ : M` with central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`,
and any nonlinear `ξ`-Lie derivation `Φ : M → M`, `P₂ * Φ P₂ * P₂ = 0`. -/
theorem peirce_two_map_proj_two_eq_zero_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    P₂ * Φ P₂ * P₂ = 0 :=
  peirce_one_map_proj_one_eq_zero_of_xiLie hP₂ hP₁ (proj_mul_symm hP₁ hP₂ hP₁P₂)
    (by rw [add_comm]; exact hsum) hc₂ hc₁ hξ0 hξ1 hΦ

/-- For complementary `$*$-projections` `P₁, P₂ : M` with central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`,
and any nonlinear `ξ`-Lie derivation `Φ : M → M`, `Φ P₁ + Φ P₂ = 0`. -/
theorem map_proj_add_map_proj_eq_zero_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    Φ P₁ + Φ P₂ = 0 := by
  obtain ⟨hc11_2, hc22_1, hc12, hc21⟩ :=
    peirce_corners_map_proj_eq_zero_of_xiLie hP₁ hP₂ hP₁P₂ hξ0 hξ1 hΦ
  have hc11_1 :=
    peirce_one_map_proj_one_eq_zero_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΦ
  have hc22_2 :=
    peirce_two_map_proj_two_eq_zero_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΦ
  have h11 : P₁ * (Φ P₁ + Φ P₂) * P₁ = 0 := by
    rw [mul_add, add_mul, hc11_1, hc11_2, add_zero]
  have h12 : P₁ * (Φ P₁ + Φ P₂) * P₂ = 0 := by
    rw [mul_add, add_mul, hc12]
  have h21 : P₂ * (Φ P₁ + Φ P₂) * P₁ = 0 := by
    rw [mul_add, add_mul, hc21]
  have h22 : P₂ * (Φ P₁ + Φ P₂) * P₂ = 0 := by
    rw [mul_add, add_mul, hc22_1, hc22_2, add_zero]
  rw [← peirce_four_sum hsum (Φ P₁ + Φ P₂), h11, h12, h21, h22, add_zero, add_zero, add_zero]

/-- **Inner-derivation normalization for nonlinear `ξ`-Lie derivations**: for complementary
`$*$-projections` `P₁, P₂ : M` (`P₁ * P₂ = 0`, `P₁ + P₂ = 1`) with central carrier `1`, `ξ ≠ 0`,
`ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation `Φ : M → M`, there exists `T₀ : M` (explicitly
`P₁ * Φ P₁ * P₂ - P₂ * Φ P₁ * P₁`) such that `Φ P₁ = P₁ * T₀ - T₀ * P₁`,
`Φ P₂ = P₂ * T₀ - T₀ * P₂`, and the perturbed map `Ψ T := Φ T - (T * T₀ - T₀ * T)` is a nonlinear
`ξ`-Lie derivation vanishing at `P₁` and `P₂`. -/
theorem exists_inner_eq_on_peirce_proj_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    ∃ T₀ : M, Φ P₁ = P₁ * T₀ - T₀ * P₁ ∧ Φ P₂ = P₂ * T₀ - T₀ * P₂ ∧
      Ring.IsNonlinearXiLieDerivation ξ (fun T : M ↦ Φ T - (T * T₀ - T₀ * T)) ∧
      (fun T : M ↦ Φ T - (T * T₀ - T₀ * T)) P₁ = 0 ∧
      (fun T : M ↦ Φ T - (T * T₀ - T₀ * T)) P₂ = 0 := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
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
  have h11 := peirce_one_map_proj_one_eq_zero_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΦ
  have h22 := (peirce_corners_map_proj_eq_zero_of_xiLie hP₁ hP₂ hP₁P₂ hξ0 hξ1 hΦ).2.1
  have hΦP₁ : Φ P₁ = P₁ * T₀ - T₀ * P₁ := by
    rw [← peirce_four_sum hsum (Φ P₁), h11, h22, zero_add, add_zero, hP₁T₀, hT₀P₁, sub_neg_eq_add]
  have hΦP₂ : Φ P₂ = P₂ * T₀ - T₀ * P₂ := by
    have hanti := map_proj_add_map_proj_eq_zero_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΦ
    have hcomm_sum : (P₁ * T₀ - T₀ * P₁) + (P₂ * T₀ - T₀ * P₂) = 0 := by
      calc (P₁ * T₀ - T₀ * P₁) + (P₂ * T₀ - T₀ * P₂)
          = (P₁ + P₂) * T₀ - T₀ * (P₁ + P₂) := by noncomm_ring
        _ = 0 := by rw [hsum, one_mul, mul_one, sub_self]
    rw [eq_neg_of_add_eq_zero_right hanti, hΦP₁, eq_neg_of_add_eq_zero_right hcomm_sum]
  refine ⟨T₀, hΦP₁, hΦP₂, (Ring.isNonlinearXiLieDerivation_sub_inner_iff ξ T₀).mpr hΦ, ?_, ?_⟩
  · dsimp only; rw [hΦP₁, sub_self]
  · dsimp only; rw [hΦP₂, sub_self]

end InnerNormalization

/-! ### Section 3: Mixed Diagonal/Off-Diagonal and Off-Diagonal Peirce Additivity -/

section MixedAndOffDiagAdditivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Mixed `(1, 1)` + `(1, 2)` Peirce additivity: for complementary `$*$-projections` `P₁, P₂ : M`
with central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation `Φ : M → M`
vanishing at `P₁` and `P₂`, `Φ (T₁₁ + T₁₂) = Φ T₁₁ + Φ T₁₂` whenever `P₁ * T₁₁ * P₁ = T₁₁` and
`P₁ * T₁₂ * P₂ = T₁₂`. -/
theorem map_add_peirce_diag_offDiag_right_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₁₂ : M} (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂) :
    Φ (T₁₁ + T₁₂) = Φ T₁₁ + Φ T₁₂ := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  have hΦT₁₁ : P₁ * Φ T₁₁ * P₁ = Φ T₁₁ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₁ hξ0 hξ1 hΦ hΦ₁ hT₁₁
  have hΦT₁₂ : P₁ * Φ T₁₂ * P₂ = Φ T₁₂ :=
    peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hT₁₂
  have hcent : ∀ m : M, Ring.xiLie ξ (Φ (T₁₁ + T₁₂) - Φ T₁₁) (P₁ * m * P₂) = 0 := fun m ↦ by
    let M₁₂ : M := P₁ * m * P₂
    have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
    have hΦM₁₂ : P₁ * Φ M₁₂ * P₂ = Φ M₁₂ :=
      peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hM₁₂
    have hbr_in : Ring.xiLie ξ (T₁₁ + T₁₂) M₁₂ = Ring.xiLie ξ T₁₁ M₁₂ := by
      rw [Ring.xiLie_add_left, xiLie_peirce_offDiag_same hP₁ hP₂ hP₁P₂ hT₁₂ hM₁₂, add_zero]
    have hbr_ΦM : Ring.xiLie ξ (T₁₁ + T₁₂) (Φ M₁₂) = Ring.xiLie ξ T₁₁ (Φ M₁₂) := by
      rw [Ring.xiLie_add_left, xiLie_peirce_offDiag_same hP₁ hP₂ hP₁P₂ hT₁₂ hΦM₁₂, add_zero]
    have heq := congrArg Φ hbr_in
    rw [hleib (T₁₁ + T₁₂) M₁₂, hleib T₁₁ M₁₂, hbr_ΦM] at heq
    rw [Ring.xiLie_sub_left, add_right_cancel heq, sub_self]
  obtain ⟨-, Z, hZ, hZeq⟩ :=
    exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hcent
  have hΦT₁₁_12 : P₁ * Φ T₁₁ * P₂ = 0 := by
    calc P₁ * Φ T₁₁ * P₂ = P₁ * (P₁ * Φ T₁₁ * P₁) * P₂ := by rw [hΦT₁₁]
      _ = (P₁ * P₁) * Φ T₁₁ * (P₁ * P₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hP₁P₂, mul_zero]
  have hbr_P₂ : Ring.xiLie ξ (T₁₁ + T₁₂) P₂ = T₁₂ := by
    rw [Ring.xiLie_add_left, xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ hT₁₁,
      xiLie_peirce_offDiag_proj_right hP₁ hP₂ hP₁P₂ hT₁₂, zero_add]
  have hΦT₁₂_eq_br : Φ T₁₂ = Ring.xiLie ξ (Φ (T₁₁ + T₁₂)) P₂ := by
    have heq := hleib (T₁₁ + T₁₂) P₂
    rwa [hbr_P₂, hΦ₂, Ring.xiLie_zero_right, add_zero] at heq
  have hcorner12 : P₁ * Φ (T₁₁ + T₁₂) * P₂ = Φ T₁₂ := by
    have hc := congrArg (fun x ↦ P₁ * x * P₂) hΦT₁₂_eq_br
    rw [Ring.xiLie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc P₁ (Φ (T₁₁ + T₁₂)) P₂, mul_assoc (P₁ * Φ (T₁₁ + T₁₂)) P₂ P₂,
      hP₂.isIdempotentElem.eq, ← mul_assoc P₁ P₂ (Φ (T₁₁ + T₁₂)), hP₁P₂, zero_mul, zero_mul,
      smul_zero, sub_zero] at hc
    exact hc.symm.trans hΦT₁₂
  have hsum_Z : Φ (T₁₁ + T₁₂) = Φ T₁₁ + Φ T₁₂ + (ξ • P₁ + P₂) * Z := by
    rw [mul_sub, sub_mul, hcorner12, hΦT₁₁_12, sub_zero] at hZeq
    calc Φ (T₁₁ + T₁₂) = Φ T₁₁ + (Φ (T₁₁ + T₁₂) - Φ T₁₁) := (add_sub_cancel _ _).symm
      _ = Φ T₁₁ + Φ T₁₂ + (ξ • P₁ + P₂) * Z := by rw [hZeq, add_assoc]
  have hZ_br : Ring.xiLie ξ ((ξ • P₁ + P₂) * Z) P₂ = 0 := by
    have heq := hΦT₁₂_eq_br
    rw [hsum_Z, Ring.xiLie_add_left, Ring.xiLie_add_left,
      xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ hΦT₁₁,
      xiLie_peirce_offDiag_proj_right hP₁ hP₂ hP₁P₂ hΦT₁₂, zero_add] at heq
    exact add_eq_left.mp heq.symm
  rw [xiLie_xi_proj_central_proj_right hP₁ hP₂ hP₁P₂ hZ] at hZ_br
  have hZP₂ : Z * P₂ = 0 := smul_eq_zero_cancel h1ξ hZ_br
  have hZ0 : Z = 0 := eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZ hc₂ hZP₂
  rw [hsum_Z, hZ0, mul_zero, add_zero]

/-- Mixed `(1, 1)` + `(2, 1)` Peirce additivity: for complementary `$*$-projections` `P₁, P₂ : M`
with central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation `Φ : M → M`
vanishing at `P₁` and `P₂`, `Φ (T₁₁ + T₂₁) = Φ T₁₁ + Φ T₂₁` whenever `P₁ * T₁₁ * P₁ = T₁₁` and
`P₂ * T₂₁ * P₁ = T₂₁`. -/
theorem map_add_peirce_diag_offDiag_left_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₂₁ : M} (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₂₁ : P₂ * T₂₁ * P₁ = T₂₁) :
    Φ (T₁₁ + T₂₁) = Φ T₁₁ + Φ T₂₁ := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  have hξ_prod : ξ * (1 - ξ) ≠ 0 := mul_ne_zero hξ0 (sub_ne_zero.mpr hξ1.symm)
  have hΦT₁₁ : P₁ * Φ T₁₁ * P₁ = Φ T₁₁ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₁ hξ0 hξ1 hΦ hΦ₁ hT₁₁
  have hΦT₂₁ : P₂ * Φ T₂₁ * P₁ = Φ T₂₁ :=
    peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation hP₂ hP₁ hP₂P₁ hsum' hξ0 hΦ hΦ₂ hT₂₁
  have hcent : ∀ m : M, Ring.xiLie ξ (Φ (T₁₁ + T₂₁) - Φ T₁₁) (P₂ * m * P₁) = 0 := fun m ↦ by
    let M₂₁ : M := P₂ * m * P₁
    have hM₂₁ : P₂ * M₂₁ * P₁ = M₂₁ := peirce_corner_eq hP₂ hP₁ m
    have hΦM₂₁ : P₂ * Φ M₂₁ * P₁ = Φ M₂₁ :=
      peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation
        hP₂ hP₁ hP₂P₁ hsum' hξ0 hΦ hΦ₂ hM₂₁
    have hbr_in : Ring.xiLie ξ (T₁₁ + T₂₁) M₂₁ = Ring.xiLie ξ T₁₁ M₂₁ := by
      rw [Ring.xiLie_add_left, xiLie_peirce_offDiag_same hP₂ hP₁ hP₂P₁ hT₂₁ hM₂₁, add_zero]
    have hbr_ΦM : Ring.xiLie ξ (T₁₁ + T₂₁) (Φ M₂₁) = Ring.xiLie ξ T₁₁ (Φ M₂₁) := by
      rw [Ring.xiLie_add_left, xiLie_peirce_offDiag_same hP₂ hP₁ hP₂P₁ hT₂₁ hΦM₂₁, add_zero]
    have heq := congrArg Φ hbr_in
    rw [hleib (T₁₁ + T₂₁) M₂₁, hleib T₁₁ M₂₁, hbr_ΦM] at heq
    rw [Ring.xiLie_sub_left, add_right_cancel heq, sub_self]
  obtain ⟨-, Z, hZ, hZeq⟩ :=
    exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero
      hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hcent
  have hΦT₁₁_21 : P₂ * Φ T₁₁ * P₁ = 0 := by
    calc P₂ * Φ T₁₁ * P₁ = P₂ * (P₁ * Φ T₁₁ * P₁) * P₁ := by rw [hΦT₁₁]
      _ = (P₂ * P₁) * Φ T₁₁ * (P₁ * P₁) := by simp only [mul_assoc]
      _ = 0 := by rw [hP₂P₁, zero_mul, zero_mul]
  have hbr_P₂ : Ring.xiLie ξ P₂ (T₁₁ + T₂₁) = T₂₁ := by
    rw [Ring.xiLie_add_right, xiLie_proj_left_peirce_diag hP₁ hP₂ hP₁P₂ hT₁₁,
      xiLie_proj_left_peirce_offDiag hP₂ hP₁ hP₂P₁ hT₂₁, zero_add]
  have hΦT₂₁_eq_br : Φ T₂₁ = Ring.xiLie ξ P₂ (Φ (T₁₁ + T₂₁)) := by
    have heq := hleib P₂ (T₁₁ + T₂₁)
    rwa [hbr_P₂, hΦ₂, Ring.xiLie_zero_left, zero_add] at heq
  have hcorner21 : P₂ * Φ (T₁₁ + T₂₁) * P₁ = Φ T₂₁ := by
    have hc := congrArg (fun x ↦ P₂ * x * P₁) hΦT₂₁_eq_br
    rw [hΦT₂₁, Ring.xiLie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc P₂ P₂ (Φ (T₁₁ + T₂₁)), hP₂.isIdempotentElem.eq,
      ← mul_assoc P₂ (Φ (T₁₁ + T₂₁)) P₂, mul_assoc (P₂ * Φ (T₁₁ + T₂₁)) P₂ P₁,
      hP₂P₁, mul_zero, smul_zero, sub_zero] at hc
    exact hc.symm
  have hsum_Z : Φ (T₁₁ + T₂₁) = Φ T₁₁ + Φ T₂₁ + (ξ • P₂ + P₁) * Z := by
    rw [mul_sub, sub_mul, hcorner21, hΦT₁₁_21, sub_zero] at hZeq
    calc Φ (T₁₁ + T₂₁) = Φ T₁₁ + (Φ (T₁₁ + T₂₁) - Φ T₁₁) := (add_sub_cancel _ _).symm
      _ = Φ T₁₁ + Φ T₂₁ + (ξ • P₂ + P₁) * Z := by rw [hZeq, add_assoc]
  have hZ_br : Ring.xiLie ξ P₂ ((ξ • P₂ + P₁) * Z) = 0 := by
    have heq := hΦT₂₁_eq_br
    rw [hsum_Z, Ring.xiLie_add_right, Ring.xiLie_add_right,
      xiLie_proj_left_peirce_diag hP₁ hP₂ hP₁P₂ hΦT₁₁,
      xiLie_proj_left_peirce_offDiag hP₂ hP₁ hP₂P₁ hΦT₂₁, zero_add] at heq
    exact add_eq_left.mp heq.symm
  rw [xiLie_proj_left_xi_proj_central hP₁ hP₂ hP₁P₂ hZ] at hZ_br
  have hZP₂ : Z * P₂ = 0 := smul_eq_zero_cancel hξ_prod hZ_br
  have hZ0 : Z = 0 := eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZ hc₂ hZP₂
  rw [hsum_Z, hZ0, mul_zero, add_zero]

/-- **Symmetric mixed diagonal/off-diagonal Peirce additivity**: for complementary `$*$-projections`
`P₁, P₂ : M` with central carrier `1`, `(Pi, Pj)` equal to `(P₁, P₂)` or `(P₂, P₁)`, `ξ ≠ 0`,
`ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation `Φ : M → M` vanishing at `P₁` and `P₂`,
`Φ (Tii + Tij) = Φ Tii + Φ Tij` and `Φ (Tii + Tji) = Φ Tii + Φ Tji` whenever `Tii`, `Tij`, `Tji`
lie in the `(Pi, Pi)`-, `(Pi, Pj)`-, and `(Pj, Pi)`-Peirce blocks. -/
theorem map_add_peirce_diag_offDiag_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {Pi Pj Tii Tij Tji : M} (hPiPj : (Pi = P₁ ∧ Pj = P₂) ∨ (Pi = P₂ ∧ Pj = P₁))
    (hTii : Pi * Tii * Pi = Tii) (hTij : Pi * Tij * Pj = Tij) (hTji : Pj * Tji * Pi = Tji) :
    Φ (Tii + Tij) = Φ Tii + Φ Tij ∧ Φ (Tii + Tji) = Φ Tii + Φ Tji := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  rcases hPiPj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨map_add_peirce_diag_offDiag_right_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
        hΦ hΦ₁ hΦ₂ hTii hTij,
      map_add_peirce_diag_offDiag_left_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
        hΦ hΦ₁ hΦ₂ hTii hTji⟩
  · exact ⟨map_add_peirce_diag_offDiag_right_of_xiLie hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hξ1
        hΦ hΦ₂ hΦ₁ hTii hTij,
      map_add_peirce_diag_offDiag_left_of_xiLie hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hξ1
        hΦ hΦ₂ hΦ₁ hTii hTji⟩

/-- Off-diagonal `(1, 2)` Peirce additivity: for complementary `$*$-projections` `P₁, P₂ : M` with
central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation `Φ : M → M` vanishing
at `P₁` and `P₂`, `Φ (T₁₂ + S₁₂) = Φ T₁₂ + Φ S₁₂` on `P₁ * M * P₂`. -/
theorem map_add_peirce_offDiag_one_two_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₂ S₁₂ : M} (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂) (hS₁₂ : P₁ * S₁₂ * P₂ = S₁₂) :
    Φ (T₁₂ + S₁₂) = Φ T₁₂ + Φ S₁₂ := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  have hP₁_diag : P₁ * P₁ * P₁ = P₁ := by
    rw [hP₁.isIdempotentElem.eq, hP₁.isIdempotentElem.eq]
  have hP₂_diag : P₂ * P₂ * P₂ = P₂ := by
    rw [hP₂.isIdempotentElem.eq, hP₂.isIdempotentElem.eq]
  have hΦT₁₂ : P₁ * Φ T₁₂ * P₂ = Φ T₁₂ :=
    peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hT₁₂
  have hΦS₁₂ : P₁ * Φ S₁₂ * P₂ = Φ S₁₂ :=
    peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hS₁₂
  have hmap1 : Φ (P₁ + T₁₂) = Φ T₁₂ := by
    rw [map_add_peirce_diag_offDiag_right_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ hP₁_diag hT₁₂, hΦ₁, zero_add]
  have hmap2 : Φ (P₂ + S₁₂) = Φ S₁₂ := by
    rw [map_add_peirce_diag_offDiag_left_of_xiLie hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hξ1
      hΦ hΦ₂ hΦ₁ hP₂_diag hS₁₂, hΦ₂, zero_add]
  rw [← xiLie_proj_add_offDiag hP₁ hP₂ hP₁P₂ hT₁₂ hS₁₂, hleib, hmap1, hmap2,
    Ring.xiLie_add_right, Ring.xiLie_add_left,
    xiLie_peirce_offDiag_proj_right hP₁ hP₂ hP₁P₂ hΦT₁₂,
    xiLie_peirce_offDiag_same hP₁ hP₂ hP₁P₂ hΦT₁₂ hS₁₂, add_zero,
    xiLie_proj_left_peirce_offDiag hP₁ hP₂ hP₁P₂ hΦS₁₂,
    xiLie_peirce_offDiag_same hP₁ hP₂ hP₁P₂ hT₁₂ hΦS₁₂, add_zero]

/-- **Off-diagonal Peirce additivity**: for complementary `$*$-projections` `P₁, P₂ : M` with
central carrier `1`, `(Pi, Pj)` equal to `(P₁, P₂)` or `(P₂, P₁)`, `ξ ≠ 0`, `ξ ≠ 1`, and any
nonlinear `ξ`-Lie derivation `Φ : M → M` vanishing at `P₁` and `P₂`, `Φ (T + S) = Φ T + Φ S` on
`Pi * M * Pj`. -/
theorem map_add_peirce_offDiag_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {Pi Pj T S : M} (hPiPj : (Pi = P₁ ∧ Pj = P₂) ∨ (Pi = P₂ ∧ Pj = P₁))
    (hT : Pi * T * Pj = T) (hS : Pi * S * Pj = S) :
    Φ (T + S) = Φ T + Φ S := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  rcases hPiPj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact map_add_peirce_offDiag_one_two_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ hT hS
  · exact map_add_peirce_offDiag_one_two_of_xiLie hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hξ1
      hΦ hΦ₂ hΦ₁ hT hS

end MixedAndOffDiagAdditivity

/-! ### Section 4: Rank-One Core-Free Abelian Corner Witness on $\mathcal{B}(\ell^2(\mathbb{N}))$ -/

section AbelianCornerWitness

private noncomputable def rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : H →L[ℂ] H :=
  (ContinuousLinearMap.toSpanSingleton ℂ u).comp (innerSL ℂ v)

private lemma rankOneOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v x : H) : rankOneOp u v x = ⟪v, x⟫_ℂ • u :=
  rfl

private lemma rankOneOp_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u₁ v₁ u₂ v₂ : H) :
    rankOneOp u₁ v₁ * rankOneOp u₂ v₂ = ⟪v₁, u₂⟫_ℂ • rankOneOp u₁ v₂ := by
  ext x
  change ⟪v₁, ⟪v₂, x⟫_ℂ • u₂⟫_ℂ • u₁ = ⟪v₁, u₂⟫_ℂ • ⟪v₂, x⟫_ℂ • u₁
  rw [inner_smul_right, smul_smul, mul_comm]

private lemma star_rankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : H) :
    star (rankOneOp u v) = rankOneOp v u := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪⟪u, x⟫_ℂ • v, y⟫_ℂ = ⟪x, ⟪v, y⟫_ℂ • u⟫_ℂ
  rw [inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

private lemma centralSupport_eq_one_of_ne_zero_top_lp_two
    {A : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))} (hA : A ≠ 0) :
    (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)).centralSupport A = 1 := by
  let M := (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))
  let z : M := M.centralSupport A
  have hzc : StarProjection.IsCentralStarProjection z := M.isCentralStarProjection_centralSupport A
  have h1_ne : (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ≠ 0 := fun h0 ↦
    ContinuousLinearMap.isInfiniteProjection_one_lp_two.not_isFiniteProjection
      (h0 ▸ StarProjection.isFiniteProjection_zero)
  have hz_bot : z.1 ∈ (⊥ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [← center_top]
    exact (isCentralStarProjection_iff_mem_center_coe.mp hzc).2
  obtain ⟨c, hc⟩ := mem_bot.mp hz_bot
  have hidem : (c * c) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = c • 1 := by
    have h1 := congrArg Subtype.val hzc.isStarProjection.isIdempotentElem.eq
    change z.1 * z.1 = z.1 at h1
    rw [← hc, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, one_mul] at h1
    exact h1
  have hsub : (c * (c - 1)) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = 0 := by
    rw [mul_sub, mul_one, sub_smul, hidem, sub_self]
  rcases (smul_eq_zero.mp hsub).resolve_right h1_ne |> mul_eq_zero.mp with rfl | h1
  · exfalso
    have hz0 : z = 0 := Subtype.ext (hc.symm.trans (map_zero _))
    exact hA ((M.centralSupport_eq_zero_iff A).mp hz0)
  · rw [sub_eq_zero.mp h1] at hc
    exact Subtype.ext (hc.symm.trans (map_one _))

/-- Concrete witness on $\mathcal{B}(\ell^2(\mathbb{N}))$: although
`M := (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))` has no central summands of type
$\mathrm{I}_1$, there exist a nontrivial core-free projection `P₁ : M` with central carrier `1`
(and core-free complement `1 - P₁` of central carrier `1`) and an operator `X : M` in
`(1 - P₁) * M * P₁` such that every commutator in the corner `P₁ * M * P₁` vanishes, hence
`X * R₁₁ * (N₁₁ * M₁₁ - M₁₁ * N₁₁) = 0` for all `R₁₁, N₁₁, M₁₁` in `P₁ * M * P₁`, while
`X * P₁ ≠ 0`. -/
theorem exists_coreFree_abelian_corner_comm_annihilator_top_lp_two :
    let M := (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))
    HasNoTypeI1Summand M ∧
      ∃ P₁ X : M,
        IsCoreFreeProjection M P₁ ∧ M.centralSupport P₁ = 1 ∧ P₁ ≠ 0 ∧ P₁ ≠ 1 ∧
          IsCoreFreeProjection M (1 - P₁) ∧ M.centralSupport (1 - P₁) = 1 ∧
          (1 - P₁) * X * P₁ = X ∧
          (∀ N₁₁ M₁₁ : M, P₁ * N₁₁ * P₁ = N₁₁ → P₁ * M₁₁ * P₁ = M₁₁ →
            N₁₁ * M₁₁ - M₁₁ * N₁₁ = 0) ∧
          (∀ R₁₁ N₁₁ M₁₁ : M, P₁ * R₁₁ * P₁ = R₁₁ → P₁ * N₁₁ * P₁ = N₁₁ →
            P₁ * M₁₁ * P₁ = M₁₁ → X * R₁₁ * (N₁₁ * M₁₁ - M₁₁ * N₁₁) = 0) ∧
          X * P₁ ≠ 0 := by
  let M := (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))
  refine ⟨hasNoTypeI1Summand_top_lp_two, ?_⟩
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, lp.inner_single_left]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hc : (e₀ : ℕ → ℂ) 0 = 0 := by rw [h0]; rfl
    simp [e₀] at hc
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have hc : (e₁ : ℕ → ℂ) 1 = 0 := by rw [h0]; rfl
    simp [e₁] at hc
  let P₁ : M := ⟨rankOneOp e₀ e₀, mem_top⟩
  let X : M := ⟨rankOneOp e₁ e₀, mem_top⟩
  have hP₁ : IsStarProjection P₁ := by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change rankOneOp e₀ e₀ * rankOneOp e₀ e₀ = rankOneOp e₀ e₀
      rw [rankOneOp_mul, he₀₀, one_smul]
    · change star (rankOneOp e₀ e₀) = rankOneOp e₀ e₀
      exact star_rankOneOp e₀ e₀
  have hP₁_ne0 : P₁ ≠ 0 := fun h0 ↦ he₀_ne <| by
    have happ := DFunLike.congr_fun (congrArg Subtype.val h0) e₀
    change rankOneOp e₀ e₀ e₀ = 0 at happ
    rwa [rankOneOp_apply, he₀₀, one_smul] at happ
  have h1sub_ne0 : 1 - P₁ ≠ 0 := fun h0 ↦ he₁_ne <| by
    have happ := DFunLike.congr_fun (congrArg Subtype.val h0) e₁
    change e₁ - rankOneOp e₀ e₀ e₁ = 0 at happ
    rwa [rankOneOp_apply, he₀₁, zero_smul, sub_zero] at happ
  have hP₁_ne1 : P₁ ≠ 1 := fun h1 ↦ h1sub_ne0 (by rw [h1, sub_self])
  have hc₁ : M.centralSupport P₁ = 1 := centralSupport_eq_one_of_ne_zero_top_lp_two hP₁_ne0
  have hc₂ : M.centralSupport (1 - P₁) = 1 :=
    centralSupport_eq_one_of_ne_zero_top_lp_two h1sub_ne0
  have hcf₁ : IsCoreFreeProjection M P₁ :=
    (isCoreFreeProjection_iff_centralSupport_one_sub_eq_one hP₁).mpr hc₂
  have hcf₂ : IsCoreFreeProjection M (1 - P₁) :=
    isCoreFreeProjection_one_sub_of_centralSupport_eq_one hP₁ hc₁
  have hP₁X : P₁ * X = 0 := Subtype.ext <| by
    change rankOneOp e₀ e₀ * rankOneOp e₁ e₀ = 0
    rw [rankOneOp_mul, he₀₁, zero_smul]
  have hXP₁ : X * P₁ = X := Subtype.ext <| by
    change rankOneOp e₁ e₀ * rankOneOp e₀ e₀ = rankOneOp e₁ e₀
    rw [rankOneOp_mul, he₀₀, one_smul]
  have hX_peirce : (1 - P₁) * X * P₁ = X := by
    rw [sub_mul, one_mul, hP₁X, sub_zero, hXP₁]
  have hXP₁_ne0 : X * P₁ ≠ 0 := fun h0 ↦ he₁_ne <| by
    rw [hXP₁] at h0
    have happ := DFunLike.congr_fun (congrArg Subtype.val h0) e₀
    change rankOneOp e₁ e₀ e₀ = 0 at happ
    rwa [rankOneOp_apply, he₀₀, one_smul] at happ
  have hcorner_scalar : ∀ m : M, P₁ * m * P₁ = ⟪e₀, m.1 e₀⟫_ℂ • P₁ := fun m ↦ Subtype.ext <|
    ContinuousLinearMap.ext fun y ↦ by
      change rankOneOp e₀ e₀ (m.1 (rankOneOp e₀ e₀ y)) = ⟪e₀, m.1 e₀⟫_ℂ • rankOneOp e₀ e₀ y
      rw [rankOneOp_apply e₀ e₀ y, map_smul, rankOneOp_apply, inner_smul_right, smul_smul, mul_comm]
  have hcomm_zero : ∀ N₁₁ M₁₁ : M, P₁ * N₁₁ * P₁ = N₁₁ → P₁ * M₁₁ * P₁ = M₁₁ →
      N₁₁ * M₁₁ - M₁₁ * N₁₁ = 0 := fun N₁₁ M₁₁ hN hM ↦ by
    rw [← hN, ← hM, hcorner_scalar N₁₁, hcorner_scalar M₁₁, smul_mul_smul_comm,
      smul_mul_smul_comm, mul_comm ⟪e₀, N₁₁.1 e₀⟫_ℂ, sub_self]
  refine ⟨P₁, X, hcf₁, hc₁, hP₁_ne0, hP₁_ne1, hcf₂, hc₂, hX_peirce, hcomm_zero,
    fun R₁₁ N₁₁ M₁₁ _ hN hM ↦ ?_, hXP₁_ne0⟩
  rw [hcomm_zero N₁₁ M₁₁ hN hM, mul_zero]

end AbelianCornerWitness

end VonNeumannAlgebra

end Papers.arxiv_1302_3927
