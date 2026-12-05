module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaofang Bai, Shuanping Du, and Yu Guo,
   "The automatic additivity of \xi-Lie derivations on von Neumann algebras", arXiv:1302.3927 (v1),
   https://arxiv.org/abs/1302.3927. Original paper copyright (c) 2013 the author(s), licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_1302_3927.NonlinearDerivation
public import Papers.arxiv_1302_3927.PeirceNormalization

import Mathlib.Tactic.NoncommRing

/-!
# Automatic Additivity of Nonlinear $\xi$-Lie Derivations on Von Neumann Algebras

This module completes the proof of automatic additivity and $\xi$-homogeneity for nonlinear
$\xi$-Lie derivations ($\xi \neq 1$) on concrete von Neumann algebras `M : VonNeumannAlgebra H`
without central summands of type $\mathrm{I}_1$, under standard Lean axioms.

## Main declarations

* `VonNeumannAlgebra.map_add_peirce_diag_one_two_of_xiLie`: opposite-diagonal Peirce additivity
  $\Phi(T_{11} + T_{22}) = \Phi(T_{11}) + \Phi(T_{22})$.
* `VonNeumannAlgebra.map_add_peirce_diag_self_one_of_xiLie`,
  `VonNeumannAlgebra.map_add_peirce_diag_self_of_xiLie`,
  `VonNeumannAlgebra.map_add_peirce_of_xiLie`: additivity on each diagonal Peirce block $P_i M P_i$
  and unified additivity across all four Peirce blocks $P_i M P_j$.
* `VonNeumannAlgebra.map_add_peirce_three_one_two_of_xiLie`,
  `VonNeumannAlgebra.map_add_peirce_three_of_xiLie`: three-block Peirce additivity
  $\Phi(T_{ii} + T_{jj} + T_{ij}) = \Phi(T_{ii}) + \Phi(T_{jj}) + \Phi(T_{ij})$ ($i \neq j$).
* `VonNeumannAlgebra.exists_center_peirce_four_sum_sub_of_xiLie`,
  `VonNeumannAlgebra.map_peirce_sum_of_xiLie_of_ne_neg_one`,
  `VonNeumannAlgebra.map_peirce_sum_of_xiLie_neg_one`,
  `VonNeumannAlgebra.map_peirce_sum_of_xiLie`: four-block Peirce sum additivity
  $\Phi(T_{11} + T_{12} + T_{21} + T_{22}) = \Phi(T_{11}) + \Phi(T_{12}) + \Phi(T_{21}) +
  \Phi(T_{22})$ for both $\xi \neq -1$ and $\xi = -1$.
* `VonNeumannAlgebra.isAdditive_of_xiLie_of_centralSupport_eq_one`,
  `VonNeumannAlgebra.isAdditiveDerivation_and_map_smul_of_xiLie_of_centralSupport_eq_one`,
  `VonNeumannAlgebra.isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation`: every
  nonlinear $\xi$-Lie derivation ($\xi \neq 0, 1$) on a von Neumann algebra without central
  summands of type $\mathrm{I}_1$ is an additive derivation satisfying
  $\Phi(\xi \cdot T) = \xi \cdot \Phi(T)$.
* `VonNeumannAlgebra.isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation_of_ne_one`,
  `VonNeumannAlgebra.isAdditiveDerivation_of_isNonlinearXiLieDerivation`,
  `VonNeumannAlgebra.isAdditiveDerivation_of_isNonlinearJordanDerivation`,
  `VonNeumannAlgebra.exists_derivationLieAlgebra_int_of_isNonlinearXiLieDerivation`,
  `VonNeumannAlgebra.isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation_top_lp_two`,
  `VonNeumannAlgebra.exists_nontrivial_isNonlinearXiLieDerivation_top_lp_two`: unified $\xi \neq 1$
  automatic additivity, Jordan specialization at $\xi = -1$, bridge to
  `TauCeti.derivationLieAlgebra ℤ M`, and intended-domain specialization and non-trivial joint
  inhabitation on $\mathcal{B}(\ell^2(\mathbb{N}))$.

## Source correspondence

* Zhaofang Bai, Shuanping Du, and Yu Guo, *The automatic additivity of $\xi$-Lie derivations on
  von Neumann algebras*, `arXiv:1302.3927v1`:
  * Abstract (lines 30–33): `isAdditiveDerivation_of_isNonlinearXiLieDerivation`,
    `isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation_of_ne_one`.
  * Section 1, Theorem 1.2 (lines 106–111) and Section 3 post-additivity synthesis (lines 371–391):
    `isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation`,
    `isAdditiveDerivation_of_isNonlinearJordanDerivation`,
    `exists_derivationLieAlgebra_int_of_isNonlinearXiLieDerivation`,
    `isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation_top_lp_two`,
    `exists_nontrivial_isNonlinearXiLieDerivation_top_lp_two`.
  * Section 3, Proof of Theorem 1.2, Claim 6 (lines 476–505):
    `map_add_peirce_diag_one_two_of_xiLie`.
  * Section 3, Proof of Theorem 1.2, Claim 7 (lines 507–530):
    `map_add_peirce_diag_self_one_of_xiLie`,
    `map_add_peirce_diag_self_of_xiLie`,
    `map_add_peirce_of_xiLie`.
  * Section 3, Proof of Theorem 1.2, Claim 8 (lines 532–563):
    `map_add_peirce_three_one_two_of_xiLie`,
    `map_add_peirce_three_of_xiLie`.
  * Section 3, Proof of Theorem 1.2, Claim 9 (lines 565–590):
    `exists_center_peirce_four_sum_sub_of_xiLie`,
    `map_peirce_sum_of_xiLie_of_ne_neg_one`.
  * Section 3, Proof of Theorem 1.2, Claim 10 (lines 592–619):
    `map_peirce_sum_of_xiLie_neg_one`,
    `map_peirce_sum_of_xiLie`.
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

private lemma xiLie_diag_one_offDiag_peirce
    {P₁ P₂ T₁₁ M₁₂ : M} {ξ : ℂ} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂) :
    P₁ * Ring.xiLie ξ T₁₁ M₁₂ * P₂ = Ring.xiLie ξ T₁₁ M₁₂ := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  rw [Ring.xiLie_def, peirce_mul_eq_zero hM₁₂ hT₁₁ hP₂P₁, smul_zero, sub_zero]
  exact peirce_mul_peirce hP₁ hP₂ hT₁₁ hM₁₂

private lemma xiLie_diag_two_offDiag_peirce
    {P₁ P₂ T₂₂ M₁₂ : M} {ξ : ℂ} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) (hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂) :
    P₁ * Ring.xiLie ξ T₂₂ M₁₂ * P₂ = Ring.xiLie ξ T₂₂ M₁₂ := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  rw [Ring.xiLie_def, peirce_mul_eq_zero hT₂₂ hM₁₂ hP₂P₁, zero_sub, mul_neg, neg_mul,
    mul_smul_comm, smul_mul_assoc, peirce_mul_peirce hP₁ hP₂ hM₁₂ hT₂₂]

end PeirceHelpers

/-! ### Section 2: Diagonal, Three-Block, and Four-Block Peirce Additivity -/

section PeirceAdditivitySteps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Opposite-diagonal Peirce additivity: for complementary `$*$-projections` `P₁, P₂ : M` with
central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation `Φ : M → M` vanishing
at `P₁` and `P₂`, `Φ (T₁₁ + T₂₂) = Φ T₁₁ + Φ T₂₂` whenever `P₁ * T₁₁ * P₁ = T₁₁` and
`P₂ * T₂₂ * P₂ = T₂₂`. -/
theorem map_add_peirce_diag_one_two_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₂₂ : M} (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) :
    Φ (T₁₁ + T₂₂) = Φ T₁₁ + Φ T₂₂ := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have hξ_prod : ξ * (1 - ξ) ≠ 0 := mul_ne_zero hξ0 (sub_ne_zero.mpr hξ1.symm)
  have hΦT₁₁ : P₁ * Φ T₁₁ * P₁ = Φ T₁₁ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₁ hξ0 hξ1 hΦ hΦ₁ hT₁₁
  have hΦT₂₂ : P₂ * Φ T₂₂ * P₂ = Φ T₂₂ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₂ hξ0 hξ1 hΦ hΦ₂ hT₂₂
  have hcent : ∀ m : M, Ring.xiLie ξ (Φ (T₁₁ + T₂₂) - Φ T₁₁ - Φ T₂₂) (P₁ * m * P₂) = 0 := fun m ↦ by
    let M₁₂ : M := P₁ * m * P₂
    have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
    have heq : Φ (Ring.xiLie ξ (T₁₁ + T₂₂) M₁₂) =
        Φ (Ring.xiLie ξ T₁₁ M₁₂) + Φ (Ring.xiLie ξ T₂₂ M₁₂) := by
      rw [Ring.xiLie_add_left]
      exact map_add_peirce_offDiag_one_two_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
        hΦ hΦ₁ hΦ₂
        (xiLie_diag_one_offDiag_peirce hP₁ hP₂ hP₁P₂ hT₁₁ hM₁₂)
        (xiLie_diag_two_offDiag_peirce hP₁ hP₂ hP₁P₂ hT₂₂ hM₁₂)
    rw [hleib (T₁₁ + T₂₂) M₁₂, hleib T₁₁ M₁₂, hleib T₂₂ M₁₂, Ring.xiLie_add_left] at heq
    have hcancel :
        Ring.xiLie ξ (Φ (T₁₁ + T₂₂)) M₁₂ =
          Ring.xiLie ξ (Φ T₁₁) M₁₂ + Ring.xiLie ξ (Φ T₂₂) M₁₂ := by
      have hsub :
          Ring.xiLie ξ (Φ (T₁₁ + T₂₂)) M₁₂ -
            (Ring.xiLie ξ (Φ T₁₁) M₁₂ + Ring.xiLie ξ (Φ T₂₂) M₁₂) =
            (Ring.xiLie ξ (Φ (T₁₁ + T₂₂)) M₁₂ +
                (Ring.xiLie ξ T₁₁ (Φ M₁₂) + Ring.xiLie ξ T₂₂ (Φ M₁₂))) -
              ((Ring.xiLie ξ (Φ T₁₁) M₁₂ + Ring.xiLie ξ T₁₁ (Φ M₁₂)) +
                (Ring.xiLie ξ (Φ T₂₂) M₁₂ + Ring.xiLie ξ T₂₂ (Φ M₁₂))) := by
        abel
      exact sub_eq_zero.mp (by rw [hsub, heq, sub_self])
    change Ring.xiLie ξ (Φ (T₁₁ + T₂₂) - Φ T₁₁ - Φ T₂₂) M₁₂ = 0
    rw [Ring.xiLie_sub_left, Ring.xiLie_sub_left, hcancel]
    abel
  obtain ⟨-, Z, hZ, hZeq⟩ :=
    exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hcent
  have hΦT₁₁_12 : P₁ * Φ T₁₁ * P₂ = 0 := by
    calc P₁ * Φ T₁₁ * P₂ = P₁ * (P₁ * Φ T₁₁ * P₁) * P₂ := by rw [hΦT₁₁]
      _ = (P₁ * P₁) * Φ T₁₁ * (P₁ * P₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hP₁P₂, mul_zero]
  have hΦT₂₂_12 : P₁ * Φ T₂₂ * P₂ = 0 := by
    calc P₁ * Φ T₂₂ * P₂ = P₁ * (P₂ * Φ T₂₂ * P₂) * P₂ := by rw [hΦT₂₂]
      _ = (P₁ * P₂) * Φ T₂₂ * P₂ * P₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hP₁P₂, zero_mul, zero_mul, zero_mul]
  have hbr_P₁ : Ring.xiLie ξ (Φ (T₁₁ + T₂₂)) P₁ = Ring.xiLie ξ (Φ T₁₁) P₁ := by
    have hin : Ring.xiLie ξ (T₁₁ + T₂₂) P₁ = Ring.xiLie ξ T₁₁ P₁ := by
      rw [Ring.xiLie_add_left,
        xiLie_peirce_diag_proj_right hP₂ hP₁ (proj_mul_symm hP₁ hP₂ hP₁P₂) hT₂₂, add_zero]
    have heq := congrArg Φ hin
    rwa [hleib (T₁₁ + T₂₂) P₁, hleib T₁₁ P₁, hΦ₁, Ring.xiLie_zero_right, Ring.xiLie_zero_right,
      add_zero, add_zero] at heq
  have hcorner12 : P₁ * Φ (T₁₁ + T₂₂) * P₂ = 0 := by
    have hc := congrArg (fun x ↦ P₁ * x * P₂) hbr_P₁
    rw [xiLie_peirce_diag_proj_self hP₁ hΦT₁₁, mul_smul_comm, smul_mul_assoc, hΦT₁₁_12, smul_zero,
      Ring.xiLie_def, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc P₁ (Φ (T₁₁ + T₂₂)) P₁, mul_assoc (P₁ * Φ (T₁₁ + T₂₂)) P₁ P₂, hP₁P₂, mul_zero,
      ← mul_assoc P₁ P₁ (Φ (T₁₁ + T₂₂)), hP₁.isIdempotentElem.eq, zero_sub] at hc
    exact smul_eq_zero_cancel hξ0 (neg_eq_zero.mp hc)
  have hsum_Z : Φ (T₁₁ + T₂₂) = Φ T₁₁ + Φ T₂₂ + (ξ • P₁ + P₂) * Z := by
    rw [mul_sub, mul_sub, sub_mul, sub_mul, hcorner12, hΦT₁₁_12, hΦT₂₂_12, sub_zero,
      sub_zero, zero_add] at hZeq
    calc Φ (T₁₁ + T₂₂)
        = (Φ T₁₁ + Φ T₂₂) + (Φ (T₁₁ + T₂₂) - Φ T₁₁ - Φ T₂₂) := by abel
      _ = Φ T₁₁ + Φ T₂₂ + (ξ • P₁ + P₂) * Z := by rw [hZeq]
  have hZ_br : Ring.xiLie ξ ((ξ • P₁ + P₂) * Z) P₁ = 0 := by
    have heq := hbr_P₁
    rw [hsum_Z, Ring.xiLie_add_left, Ring.xiLie_add_left,
      xiLie_peirce_diag_proj_right hP₂ hP₁ (proj_mul_symm hP₁ hP₂ hP₁P₂) hΦT₂₂, add_zero] at heq
    exact add_eq_left.mp heq
  rw [xiLie_xi_proj_central_proj_left hP₁ hP₂ hP₁P₂ hZ] at hZ_br
  have hZP₁ : Z * P₁ = 0 := smul_eq_zero_cancel hξ_prod hZ_br
  have hZ0 : Z = 0 := eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZ hc₁ hZP₁
  rw [hsum_Z, hZ0, mul_zero, add_zero]

/-- Diagonal `(1, 1)` Peirce additivity: for complementary `$*$-projections` `P₁, P₂ : M` with
central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation `Φ : M → M` vanishing
at `P₁` and `P₂`, `Φ (T₁₁ + S₁₁) = Φ T₁₁ + Φ S₁₁` on `P₁ * M * P₁`. -/
theorem map_add_peirce_diag_self_one_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ S₁₁ : M} (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hS₁₁ : P₁ * S₁₁ * P₁ = S₁₁) :
    Φ (T₁₁ + S₁₁) = Φ T₁₁ + Φ S₁₁ := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  have hTS : P₁ * (T₁₁ + S₁₁) * P₁ = T₁₁ + S₁₁ := by rw [mul_add, add_mul, hT₁₁, hS₁₁]
  have hΦTS : P₁ * Φ (T₁₁ + S₁₁) * P₁ = Φ (T₁₁ + S₁₁) :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₁ hξ0 hξ1 hΦ hΦ₁ hTS
  have hΦT₁₁ : P₁ * Φ T₁₁ * P₁ = Φ T₁₁ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₁ hξ0 hξ1 hΦ hΦ₁ hT₁₁
  have hΦS₁₁ : P₁ * Φ S₁₁ * P₁ = Φ S₁₁ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₁ hξ0 hξ1 hΦ hΦ₁ hS₁₁
  have hcent : ∀ m : M, Ring.xiLie ξ (Φ (T₁₁ + S₁₁) - Φ T₁₁ - Φ S₁₁) (P₁ * m * P₂) = 0 := fun m ↦ by
    let M₁₂ : M := P₁ * m * P₂
    have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
    have heq : Φ (Ring.xiLie ξ (T₁₁ + S₁₁) M₁₂) =
        Φ (Ring.xiLie ξ T₁₁ M₁₂) + Φ (Ring.xiLie ξ S₁₁ M₁₂) := by
      rw [Ring.xiLie_add_left]
      exact map_add_peirce_offDiag_one_two_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
        hΦ hΦ₁ hΦ₂
        (xiLie_diag_one_offDiag_peirce hP₁ hP₂ hP₁P₂ hT₁₁ hM₁₂)
        (xiLie_diag_one_offDiag_peirce hP₁ hP₂ hP₁P₂ hS₁₁ hM₁₂)
    rw [hleib (T₁₁ + S₁₁) M₁₂, hleib T₁₁ M₁₂, hleib S₁₁ M₁₂, Ring.xiLie_add_left] at heq
    have hcancel :
        Ring.xiLie ξ (Φ (T₁₁ + S₁₁)) M₁₂ =
          Ring.xiLie ξ (Φ T₁₁) M₁₂ + Ring.xiLie ξ (Φ S₁₁) M₁₂ := by
      have hsub :
          Ring.xiLie ξ (Φ (T₁₁ + S₁₁)) M₁₂ -
            (Ring.xiLie ξ (Φ T₁₁) M₁₂ + Ring.xiLie ξ (Φ S₁₁) M₁₂) =
            (Ring.xiLie ξ (Φ (T₁₁ + S₁₁)) M₁₂ +
                (Ring.xiLie ξ T₁₁ (Φ M₁₂) + Ring.xiLie ξ S₁₁ (Φ M₁₂))) -
              ((Ring.xiLie ξ (Φ T₁₁) M₁₂ + Ring.xiLie ξ T₁₁ (Φ M₁₂)) +
                (Ring.xiLie ξ (Φ S₁₁) M₁₂ + Ring.xiLie ξ S₁₁ (Φ M₁₂))) := by
        abel
      exact sub_eq_zero.mp (by rw [hsub, heq, sub_self])
    change Ring.xiLie ξ (Φ (T₁₁ + S₁₁) - Φ T₁₁ - Φ S₁₁) M₁₂ = 0
    rw [Ring.xiLie_sub_left, Ring.xiLie_sub_left, hcancel]
    abel
  obtain ⟨-, Z, hZ, hZeq⟩ :=
    exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hcent
  have h12_kill : ∀ {X : M}, P₁ * X * P₁ = X → P₁ * X * P₂ = 0 := fun {X} hX ↦ by
    calc P₁ * X * P₂ = P₁ * (P₁ * X * P₁) * P₂ := by rw [hX]
      _ = (P₁ * P₁) * X * (P₁ * P₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hP₁P₂, mul_zero]
  have hsum_Z : Φ (T₁₁ + S₁₁) = Φ T₁₁ + Φ S₁₁ + (ξ • P₁ + P₂) * Z := by
    rw [mul_sub, mul_sub, sub_mul, sub_mul, h12_kill hΦTS, h12_kill hΦT₁₁, h12_kill hΦS₁₁,
      sub_zero, sub_zero, zero_add] at hZeq
    calc Φ (T₁₁ + S₁₁)
        = (Φ T₁₁ + Φ S₁₁) + (Φ (T₁₁ + S₁₁) - Φ T₁₁ - Φ S₁₁) := by abel
      _ = Φ T₁₁ + Φ S₁₁ + (ξ • P₁ + P₂) * Z := by rw [hZeq]
  have hZ_br : Ring.xiLie ξ ((ξ • P₁ + P₂) * Z) P₂ = 0 := by
    have h0 := hleib (T₁₁ + S₁₁) P₂
    rw [xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ hTS, hΦ.map_zero, hΦ₂,
      Ring.xiLie_zero_right, add_zero, hsum_Z, Ring.xiLie_add_left, Ring.xiLie_add_left,
      xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ hΦT₁₁,
      xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ hΦS₁₁, add_zero, zero_add] at h0
    exact h0.symm
  rw [xiLie_xi_proj_central_proj_right hP₁ hP₂ hP₁P₂ hZ] at hZ_br
  have hZP₂ : Z * P₂ = 0 := smul_eq_zero_cancel h1ξ hZ_br
  have hZ0 : Z = 0 := eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZ hc₂ hZP₂
  rw [hsum_Z, hZ0, mul_zero, add_zero]

/-- Symmetric diagonal Peirce additivity: for complementary `$*$-projections` `P₁, P₂ : M` with
central carrier `1`, `Pi = P₁ ∨ Pi = P₂`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation
`Φ : M → M` vanishing at `P₁` and `P₂`, `Φ (Tii + Sii) = Φ Tii + Φ Sii` on `Pi * M * Pi`. -/
theorem map_add_peirce_diag_self_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {Pi Tii Sii : M} (hPi : Pi = P₁ ∨ Pi = P₂)
    (hTii : Pi * Tii * Pi = Tii) (hSii : Pi * Sii * Pi = Sii) :
    Φ (Tii + Sii) = Φ Tii + Φ Sii := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  rcases hPi with rfl | rfl
  · exact map_add_peirce_diag_self_one_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ hTii hSii
  · exact map_add_peirce_diag_self_one_of_xiLie hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hξ1
      hΦ hΦ₂ hΦ₁ hTii hSii

/-- **Peirce block additivity for nonlinear `ξ`-Lie derivations**: for complementary
`$*$-projections` `P₁, P₂ : M` with central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear
`ξ`-Lie derivation `Φ : M → M` vanishing at `P₁` and `P₂`, `Φ` is additive on each of the four
Peirce blocks `Pi * M * Pj` (`Pi, Pj ∈ {P₁, P₂}`). -/
theorem map_add_peirce_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {Pi Pj T S : M} (hPi : Pi = P₁ ∨ Pi = P₂) (hPj : Pj = P₁ ∨ Pj = P₂)
    (hT : Pi * T * Pj = T) (hS : Pi * S * Pj = S) :
    Φ (T + S) = Φ T + Φ S := by
  rcases hPi with rfl | rfl <;> rcases hPj with rfl | rfl
  · exact map_add_peirce_diag_self_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ (Or.inl rfl) hT hS
  · exact map_add_peirce_offDiag_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ (Or.inl ⟨rfl, rfl⟩) hT hS
  · exact map_add_peirce_offDiag_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ (Or.inr ⟨rfl, rfl⟩) hT hS
  · exact map_add_peirce_diag_self_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ (Or.inr rfl) hT hS

/-- Three-block `(1, 1)` + `(2, 2)` + `(1, 2)` Peirce additivity: for complementary
`$*$-projections` `P₁, P₂ : M` with central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear
`ξ`-Lie derivation `Φ : M → M` vanishing at `P₁` and `P₂`,
`Φ (T₁₁ + T₂₂ + T₁₂) = Φ T₁₁ + Φ T₂₂ + Φ T₁₂` whenever `T₁₁`, `T₂₂`, `T₁₂` lie in the `(1, 1)`-,
`(2, 2)`-, and `(1, 2)`-Peirce blocks. -/
theorem map_add_peirce_three_one_two_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₂₂ T₁₂ : M}
    (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂) :
    Φ (T₁₁ + T₂₂ + T₁₂) = Φ T₁₁ + Φ T₂₂ + Φ T₁₂ := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ1.symm
  have hΦT₁₁ : P₁ * Φ T₁₁ * P₁ = Φ T₁₁ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₁ hξ0 hξ1 hΦ hΦ₁ hT₁₁
  have hΦT₂₂ : P₂ * Φ T₂₂ * P₂ = Φ T₂₂ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₂ hξ0 hξ1 hΦ hΦ₂ hT₂₂
  have hcent : ∀ m : M, Ring.xiLie ξ (Φ (T₁₁ + T₂₂ + T₁₂) - Φ T₁₁ - Φ T₂₂) (P₁ * m * P₂) = 0 :=
    fun m ↦ by
      let M₁₂ : M := P₁ * m * P₂
      have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
      have hΦM₁₂ : P₁ * Φ M₁₂ * P₂ = Φ M₁₂ :=
        peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation
          hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hM₁₂
      have hbr_in : Ring.xiLie ξ (T₁₁ + T₂₂ + T₁₂) M₁₂ = Ring.xiLie ξ (T₁₁ + T₂₂) M₁₂ := by
        rw [Ring.xiLie_add_left, xiLie_peirce_offDiag_same hP₁ hP₂ hP₁P₂ hT₁₂ hM₁₂, add_zero]
      have hbr_ΦM : Ring.xiLie ξ (T₁₁ + T₂₂ + T₁₂) (Φ M₁₂) = Ring.xiLie ξ (T₁₁ + T₂₂) (Φ M₁₂) := by
        rw [Ring.xiLie_add_left, xiLie_peirce_offDiag_same hP₁ hP₂ hP₁P₂ hT₁₂ hΦM₁₂, add_zero]
      have heq := congrArg Φ hbr_in
      rw [hleib (T₁₁ + T₂₂ + T₁₂) M₁₂, hleib (T₁₁ + T₂₂) M₁₂, hbr_ΦM,
        map_add_peirce_diag_one_two_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
          hΦ hΦ₁ hΦ₂ hT₁₁ hT₂₂] at heq
      have h1 := add_right_cancel heq
      have hsub : Φ (T₁₁ + T₂₂ + T₁₂) - Φ T₁₁ - Φ T₂₂ =
          Φ (T₁₁ + T₂₂ + T₁₂) - (Φ T₁₁ + Φ T₂₂) := by abel
      rw [hsub, Ring.xiLie_sub_left, h1, sub_self]
  obtain ⟨h21_sub, Z, hZ, hZeq⟩ :=
    exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hcent
  have hΦT₁₁_12 : P₁ * Φ T₁₁ * P₂ = 0 := by
    calc P₁ * Φ T₁₁ * P₂ = P₁ * (P₁ * Φ T₁₁ * P₁) * P₂ := by rw [hΦT₁₁]
      _ = (P₁ * P₁) * Φ T₁₁ * (P₁ * P₂) := by simp only [mul_assoc]
      _ = 0 := by rw [hP₁P₂, mul_zero]
  have hΦT₂₂_12 : P₁ * Φ T₂₂ * P₂ = 0 := by
    calc P₁ * Φ T₂₂ * P₂ = P₁ * (P₂ * Φ T₂₂ * P₂) * P₂ := by rw [hΦT₂₂]
      _ = (P₁ * P₂) * Φ T₂₂ * P₂ * P₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hP₁P₂, zero_mul, zero_mul, zero_mul]
  have hΦT₁₁_21 : P₂ * Φ T₁₁ * P₁ = 0 := by
    calc P₂ * Φ T₁₁ * P₁ = P₂ * (P₁ * Φ T₁₁ * P₁) * P₁ := by rw [hΦT₁₁]
      _ = (P₂ * P₁) * Φ T₁₁ * P₁ * P₁ := by simp only [mul_assoc]
      _ = 0 := by rw [hP₂P₁, zero_mul, zero_mul, zero_mul]
  have hΦT₂₂_21 : P₂ * Φ T₂₂ * P₁ = 0 := by
    calc P₂ * Φ T₂₂ * P₁ = P₂ * (P₂ * Φ T₂₂ * P₂) * P₁ := by rw [hΦT₂₂]
      _ = (P₂ * P₂) * Φ T₂₂ * (P₂ * P₁) := by simp only [mul_assoc]
      _ = 0 := by rw [hP₂P₁, mul_zero]
  have h21 : P₂ * Φ (T₁₁ + T₂₂ + T₁₂) * P₁ = 0 := by
    rw [mul_sub, mul_sub, sub_mul, sub_mul, hΦT₁₁_21, hΦT₂₂_21, sub_zero, sub_zero] at h21_sub
    exact h21_sub
  have hiter_in : Ring.xiLie ξ P₁ (Ring.xiLie ξ (T₁₁ + T₂₂ + T₁₂) P₂) = T₁₂ := by
    rw [xiLie_proj_xiLie_proj_right hP₁ hP₂ hP₁P₂]
    have hc1 : P₁ * (T₁₁ + T₂₂ + T₁₂) * P₂ = T₁₂ := by
      rw [mul_add, mul_add, add_mul, add_mul, hT₁₂]
      have h1 : P₁ * T₁₁ * P₂ = 0 := by
        calc P₁ * T₁₁ * P₂ = P₁ * (P₁ * T₁₁ * P₁) * P₂ := by rw [hT₁₁]
          _ = (P₁ * P₁) * T₁₁ * (P₁ * P₂) := by simp only [mul_assoc]
          _ = 0 := by rw [hP₁P₂, mul_zero]
      have h2 : P₁ * T₂₂ * P₂ = 0 := by
        calc P₁ * T₂₂ * P₂ = P₁ * (P₂ * T₂₂ * P₂) * P₂ := by rw [hT₂₂]
          _ = (P₁ * P₂) * T₂₂ * P₂ * P₂ := by simp only [mul_assoc]
          _ = 0 := by rw [hP₁P₂, zero_mul, zero_mul, zero_mul]
      rw [h1, h2, add_zero, zero_add]
    have hc2 : P₂ * (T₁₁ + T₂₂ + T₁₂) * P₁ = 0 := by
      rw [mul_add, mul_add, add_mul, add_mul]
      have h1 : P₂ * T₁₁ * P₁ = 0 := by
        calc P₂ * T₁₁ * P₁ = P₂ * (P₁ * T₁₁ * P₁) * P₁ := by rw [hT₁₁]
          _ = (P₂ * P₁) * T₁₁ * P₁ * P₁ := by simp only [mul_assoc]
          _ = 0 := by rw [hP₂P₁, zero_mul, zero_mul, zero_mul]
      have h2 : P₂ * T₂₂ * P₁ = 0 := by
        calc P₂ * T₂₂ * P₁ = P₂ * (P₂ * T₂₂ * P₂) * P₁ := by rw [hT₂₂]
          _ = (P₂ * P₂) * T₂₂ * (P₂ * P₁) := by simp only [mul_assoc]
          _ = 0 := by rw [hP₂P₁, mul_zero]
      have h3 : P₂ * T₁₂ * P₁ = 0 := by
        calc P₂ * T₁₂ * P₁ = P₂ * (P₁ * T₁₂ * P₂) * P₁ := by rw [hT₁₂]
          _ = (P₂ * P₁) * T₁₂ * (P₂ * P₁) := by simp only [mul_assoc]
          _ = 0 := by rw [hP₂P₁, zero_mul, zero_mul]
      rw [h1, h2, h3, add_zero, add_zero]
    rw [hc1, hc2, smul_zero, add_zero]
  have h12 : P₁ * Φ (T₁₁ + T₂₂ + T₁₂) * P₂ = Φ T₁₂ := by
    have heq := congrArg Φ hiter_in
    rw [hleib P₁ _, hΦ₁, Ring.xiLie_zero_left, zero_add,
      hleib (T₁₁ + T₂₂ + T₁₂) P₂, hΦ₂, Ring.xiLie_zero_right, add_zero,
      xiLie_proj_xiLie_proj_right hP₁ hP₂ hP₁P₂, h21, smul_zero, add_zero] at heq
    exact heq
  have hsum_Z : Φ (T₁₁ + T₂₂ + T₁₂) = Φ T₁₁ + Φ T₂₂ + Φ T₁₂ + (ξ • P₁ + P₂) * Z := by
    rw [mul_sub, mul_sub, sub_mul, sub_mul, h12, hΦT₁₁_12, hΦT₂₂_12, sub_zero, sub_zero] at hZeq
    calc Φ (T₁₁ + T₂₂ + T₁₂)
        = (Φ T₁₁ + Φ T₂₂) + (Φ (T₁₁ + T₂₂ + T₁₂) - Φ T₁₁ - Φ T₂₂) := by abel
      _ = Φ T₁₁ + Φ T₂₂ + Φ T₁₂ + (ξ • P₁ + P₂) * Z := by rw [hZeq]; abel
  have hbr_P₂ : Ring.xiLie ξ (Φ (T₁₁ + T₂₂ + T₁₂)) P₂ =
      Ring.xiLie ξ (Φ T₂₂ + Φ T₁₂) P₂ := by
    have hin : Ring.xiLie ξ (T₁₁ + T₂₂ + T₁₂) P₂ = Ring.xiLie ξ (T₂₂ + T₁₂) P₂ := by
      have hcomm : T₁₁ + T₂₂ + T₁₂ = T₁₁ + (T₂₂ + T₁₂) := by abel
      rw [hcomm, Ring.xiLie_add_left, xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ hT₁₁, zero_add]
    have heq := congrArg Φ hin
    rw [hleib (T₁₁ + T₂₂ + T₁₂) P₂, hleib (T₂₂ + T₁₂) P₂, hΦ₂,
      Ring.xiLie_zero_right, Ring.xiLie_zero_right, add_zero, add_zero,
      map_add_peirce_diag_offDiag_left_of_xiLie hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hξ1
        hΦ hΦ₂ hΦ₁ hT₂₂ hT₁₂] at heq
    exact heq
  have hZ_br : Ring.xiLie ξ ((ξ • P₁ + P₂) * Z) P₂ = 0 := by
    have heq := hbr_P₂
    have hrew_sum : Φ T₁₁ + Φ T₂₂ + Φ T₁₂ + (ξ • P₁ + P₂) * Z =
        Φ T₁₁ + (Φ T₂₂ + Φ T₁₂) + (ξ • P₁ + P₂) * Z := by abel
    rw [hsum_Z, hrew_sum, Ring.xiLie_add_left, Ring.xiLie_add_left,
      xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ hΦT₁₁, zero_add] at heq
    exact add_eq_left.mp heq
  rw [xiLie_xi_proj_central_proj_right hP₁ hP₂ hP₁P₂ hZ] at hZ_br
  have hZP₂ : Z * P₂ = 0 := smul_eq_zero_cancel h1ξ hZ_br
  have hZ0 : Z = 0 := eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZ hc₂ hZP₂
  rw [hsum_Z, hZ0, mul_zero, add_zero]

/-- **Symmetric three-block Peirce additivity**: for complementary `$*$-projections` `P₁, P₂ : M`
with central carrier `1`, `(Pi, Pj)` equal to `(P₁, P₂)` or `(P₂, P₁)`, `ξ ≠ 0`, `ξ ≠ 1`, and any
nonlinear `ξ`-Lie derivation `Φ : M → M` vanishing at `P₁` and `P₂`,
`Φ (Tii + Tjj + Tij) = Φ Tii + Φ Tjj + Φ Tij` whenever `Tii`, `Tjj`, `Tij` lie in the `(Pi, Pi)`-,
`(Pj, Pj)`-, and `(Pi, Pj)`-Peirce blocks. -/
theorem map_add_peirce_three_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {Pi Pj Tii Tjj Tij : M} (hPiPj : (Pi = P₁ ∧ Pj = P₂) ∨ (Pi = P₂ ∧ Pj = P₁))
    (hTii : Pi * Tii * Pi = Tii) (hTjj : Pj * Tjj * Pj = Tjj) (hTij : Pi * Tij * Pj = Tij) :
    Φ (Tii + Tjj + Tij) = Φ Tii + Φ Tjj + Φ Tij := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  rcases hPiPj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact map_add_peirce_three_one_two_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ hTii hTjj hTij
  · exact map_add_peirce_three_one_two_of_xiLie hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hξ1
      hΦ hΦ₂ hΦ₁ hTii hTjj hTij

private lemma xiLie_four_sum_sub_peirce_eq_zero
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₁₂ T₂₁ T₂₂ : M}
    (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂)
    (hT₂₁ : P₂ * T₂₁ * P₁ = T₂₁) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) (m : M) :
    Ring.xiLie ξ
      (Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) - (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂))
      (P₁ * m * P₂) = 0 := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  let M₁₂ : M := P₁ * m * P₂
  have hM₁₂ : P₁ * M₁₂ * P₂ = M₁₂ := peirce_corner_eq hP₁ hP₂ m
  have hΦM₁₂ : P₁ * Φ M₁₂ * P₂ = Φ M₁₂ :=
    peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hM₁₂
  have hΦT₁₂ : P₁ * Φ T₁₂ * P₂ = Φ T₁₂ :=
    peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hT₁₂
  have hperm_in : T₁₁ + T₁₂ + T₂₁ + T₂₂ = (T₂₂ + T₁₁ + T₂₁) + T₁₂ := by abel
  have hbr_in :
      Ring.xiLie ξ (T₁₁ + T₁₂ + T₂₁ + T₂₂) M₁₂ = Ring.xiLie ξ (T₂₂ + T₁₁ + T₂₁) M₁₂ := by
    rw [hperm_in, Ring.xiLie_add_left, xiLie_peirce_offDiag_same hP₁ hP₂ hP₁P₂ hT₁₂ hM₁₂, add_zero]
  have hbr_ΦM :
      Ring.xiLie ξ (T₁₁ + T₁₂ + T₂₁ + T₂₂) (Φ M₁₂) = Ring.xiLie ξ (T₂₂ + T₁₁ + T₂₁) (Φ M₁₂) := by
    rw [hperm_in, Ring.xiLie_add_left, xiLie_peirce_offDiag_same hP₁ hP₂ hP₁P₂ hT₁₂ hΦM₁₂, add_zero]
  have heq := congrArg Φ hbr_in
  rw [hleib (T₁₁ + T₁₂ + T₂₁ + T₂₂) M₁₂, hleib (T₂₂ + T₁₁ + T₂₁) M₁₂, hbr_ΦM,
    map_add_peirce_three_one_two_of_xiLie hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hξ1
      hΦ hΦ₂ hΦ₁ hT₂₂ hT₁₁ hT₂₁] at heq
  have h1 := add_right_cancel heq
  have hperm_out :
      Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂ = (Φ T₂₂ + Φ T₁₁ + Φ T₂₁) + Φ T₁₂ := by abel
  rw [Ring.xiLie_sub_left, hperm_out, Ring.xiLie_add_left,
    xiLie_peirce_offDiag_same hP₁ hP₂ hP₁P₂ hΦT₁₂ hM₁₂, add_zero, h1, sub_self]

/-- Four-block Peirce central defect containment: for complementary `$*$-projections` `P₁, P₂ : M`
with central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`, and any nonlinear `ξ`-Lie derivation `Φ : M → M`
vanishing at `P₁` and `P₂`, the four-block defect
`Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) - (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂)` belongs to the intersection
`(ξ • P₁ + P₂) * Z(M) ∩ (P₁ + ξ • P₂) * Z(M)`. -/
theorem exists_center_peirce_four_sum_sub_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₁₂ T₂₁ T₂₂ : M}
    (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂)
    (hT₂₁ : P₂ * T₂₁ * P₁ = T₂₁) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) :
    ∃ Z₁ ∈ Subalgebra.center ℂ M, ∃ Z₂ ∈ Subalgebra.center ℂ M,
      Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) - (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂) = (ξ • P₁ + P₂) * Z₁ ∧
        Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) - (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂) = (P₁ + ξ • P₂) * Z₂ := by
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  let D : M := Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) - (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂)
  have hD₁₂ : ∀ m : M, Ring.xiLie ξ D (P₁ * m * P₂) = 0 :=
    xiLie_four_sum_sub_peirce_eq_zero hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ hT₁₁ hT₁₂ hT₂₁ hT₂₂
  have hD₂₁ : ∀ m : M, Ring.xiLie ξ D (P₂ * m * P₁) = 0 := fun m ↦ by
    have hsym := xiLie_four_sum_sub_peirce_eq_zero hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hξ1
      hΦ hΦ₂ hΦ₁ hT₂₂ hT₂₁ hT₁₂ hT₁₁ m
    have hin : T₂₂ + T₂₁ + T₁₂ + T₁₁ = T₁₁ + T₁₂ + T₂₁ + T₂₂ := by abel
    have hout : Φ T₂₂ + Φ T₂₁ + Φ T₁₂ + Φ T₁₁ = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂ := by abel
    rwa [hin, hout] at hsym
  obtain ⟨hP₂DP₁, Z₁, hZ₁, hD_eq₁⟩ :=
    exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero
      hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hD₁₂
  obtain ⟨hP₁DP₂, Z₂, hZ₂, hD_eq₂⟩ :=
    exists_mem_center_eq_peirce_add_xi_central_of_forall_xiLie_peirce_eq_zero
      hP₂ hP₁ hP₂P₁ hsum' hc₂ hc₁ hξ0 hD₂₁
  rw [hP₁DP₂, zero_add] at hD_eq₁
  rw [hP₂DP₁, zero_add, add_comm (ξ • P₂) P₁] at hD_eq₂
  exact ⟨Z₁, hZ₁, Z₂, hZ₂, hD_eq₁, hD_eq₂⟩

/-- Four-block Peirce sum additivity for `ξ ≠ -1`: for complementary `$*$-projections` `P₁, P₂ : M`
with central carrier `1`, `ξ ≠ 0`, `ξ ≠ 1`, `ξ ≠ -1`, and any nonlinear `ξ`-Lie derivation
`Φ : M → M` vanishing at `P₁` and `P₂`,
`Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂` whenever each `T_ij` lies in the
`(P_i, P_j)`-Peirce block. -/
theorem map_peirce_sum_of_xiLie_of_ne_neg_one
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) (hξ_neg1 : ξ ≠ -1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₁₂ T₂₁ T₂₂ : M}
    (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂)
    (hT₂₁ : P₂ * T₂₁ * P₁ = T₂₁) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) :
    Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂ := by
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hD₁, hD₂⟩ :=
    exists_center_peirce_four_sum_sub_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ hT₁₁ hT₁₂ hT₂₁ hT₂₂
  obtain ⟨hZ₁0, -⟩ := eq_zero_of_xi_proj_mul_center_eq hP₁ hP₂ hP₁P₂ hc₁ hc₂ hξ1 hξ_neg1
    hZ₁ hZ₂ (hD₁.symm.trans hD₂)
  rw [hZ₁0, mul_zero] at hD₁
  exact sub_eq_zero.mp hD₁

private lemma xiLie_neg_one_offDiag_sum_proj
    {Pi Pj Aij Aji : M} (hPi : IsStarProjection Pi) (hPj : IsStarProjection Pj)
    (hPiPj : Pi * Pj = 0) (hAij : Pi * Aij * Pj = Aij) (hAji : Pj * Aji * Pi = Aji) :
    Ring.xiLie (-1 : ℂ) (Aij + Aji) Pi = Aij + Aji := by
  have hPjPi : Pj * Pi = 0 := proj_mul_symm hPi hPj hPiPj
  have h1 : Ring.xiLie (-1 : ℂ) Aij Pi = Aij := by
    have hAijPi : Aij * Pi = 0 := by
      calc Aij * Pi = (Pi * Aij * Pj) * Pi := by rw [hAij]
        _ = Pi * Aij * (Pj * Pi) := by simp only [mul_assoc]
        _ = 0 := by rw [hPjPi, mul_zero]
    rw [Ring.xiLie_neg_one, hAijPi, zero_add, left_mul_of_peirce hPi hAij]
  have h2 : Ring.xiLie (-1 : ℂ) Aji Pi = Aji :=
    xiLie_peirce_offDiag_proj_right hPj hPi hPjPi hAji
  rw [Ring.xiLie_add_left, h1, h2]

/-- Four-block Peirce sum additivity at `ξ = -1`: for complementary `$*$-projections` `P₁, P₂ : M`
with central carrier `1` and any nonlinear `(-1)`-Lie derivation `Φ : M → M` vanishing at `P₁` and
`P₂`, `Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂` whenever each `T_ij` lies in the
`(P_i, P_j)`-Peirce block. -/
theorem map_peirce_sum_of_xiLie_neg_one
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {Φ : M → M} (hΦ : Ring.IsNonlinearXiLieDerivation (-1 : ℂ) Φ)
    (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₁₂ T₂₁ T₂₂ : M}
    (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂)
    (hT₂₁ : P₂ * T₂₁ * P₁ = T₂₁) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) :
    Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂ := by
  have hleib := Ring.isNonlinearXiLieDerivation_iff.mp hΦ
  have hP₂P₁ : P₂ * P₁ = 0 := proj_mul_symm hP₁ hP₂ hP₁P₂
  have hsum' : P₂ + P₁ = 1 := by rw [add_comm]; exact hsum
  have hξ0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hξ1 : (-1 : ℂ) ≠ 1 := by norm_num
  have h0_11 : P₁ * (0 : M) * P₁ = 0 := by simp
  have h0_22 : P₂ * (0 : M) * P₂ = 0 := by simp
  have hΦT₁₁ : P₁ * Φ T₁₁ * P₁ = Φ T₁₁ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₁ hξ0 hξ1 hΦ hΦ₁ hT₁₁
  have hΦT₂₂ : P₂ * Φ T₂₂ * P₂ = Φ T₂₂ :=
    peirce_diag_one_map_eq_of_isNonlinearXiLieDerivation hP₂ hξ0 hξ1 hΦ hΦ₂ hT₂₂
  have hΦT₁₂ : P₁ * Φ T₁₂ * P₂ = Φ T₁₂ :=
    peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation hP₁ hP₂ hP₁P₂ hsum hξ0 hΦ hΦ₁ hT₁₂
  have hΦT₂₁ : P₂ * Φ T₂₁ * P₁ = Φ T₂₁ :=
    peirce_offDiag_one_two_map_eq_of_isNonlinearXiLieDerivation hP₂ hP₁ hP₂P₁ hsum' hξ0 hΦ hΦ₂ hT₂₁
  -- Step 1: Φ (T₁₂ + T₂₁) = Φ T₁₂ + Φ T₂₁
  have hstep1 : Φ (T₁₂ + T₂₁) = Φ T₁₂ + Φ T₂₁ := by
    obtain ⟨Z₁, hZ₁, -, -, hD₁, -⟩ :=
      exists_center_peirce_four_sum_sub_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
        hΦ hΦ₁ hΦ₂ h0_11 hT₁₂ hT₂₁ h0_22
    rw [zero_add, add_zero, hΦ.map_zero, zero_add, add_zero] at hD₁
    have hZ₁_sum : Φ (T₁₂ + T₂₁) = (Φ T₁₂ + Φ T₂₁) + ((-1 : ℂ) • P₁ + P₂) * Z₁ := by
      calc Φ (T₁₂ + T₂₁) = (Φ T₁₂ + Φ T₂₁) + (Φ (T₁₂ + T₂₁) - (Φ T₁₂ + Φ T₂₁)) := by abel
        _ = (Φ T₁₂ + Φ T₂₁) + ((-1 : ℂ) • P₁ + P₂) * Z₁ := by rw [hD₁]
    have hbr_self : Φ (T₁₂ + T₂₁) = Ring.xiLie (-1 : ℂ) (Φ (T₁₂ + T₂₁)) P₁ := by
      have heq := hleib (T₁₂ + T₂₁) P₁
      rwa [xiLie_neg_one_offDiag_sum_proj hP₁ hP₂ hP₁P₂ hT₁₂ hT₂₁, hΦ₁, Ring.xiLie_zero_right,
        add_zero] at heq
    have hZ₁_eq : ((-1 : ℂ) • P₁ + P₂) * Z₁ = ((-1 : ℂ) * (1 - (-1 : ℂ))) • (Z₁ * P₁) := by
      have heq := hbr_self
      rw [hZ₁_sum, Ring.xiLie_add_left,
        xiLie_neg_one_offDiag_sum_proj hP₁ hP₂ hP₁P₂ hΦT₁₂ hΦT₂₁,
        xiLie_xi_proj_central_proj_left hP₁ hP₂ hP₁P₂ hZ₁] at heq
      exact add_left_cancel heq
    have hc2 := congrArg (P₂ * ·) hZ₁_eq
    have hl : P₂ * (((-1 : ℂ) • P₁ + P₂) * Z₁) = Z₁ * P₂ := by
      rw [← mul_assoc, mul_add, mul_smul_comm, hP₂P₁, smul_zero, zero_add,
        hP₂.isIdempotentElem.eq, Subalgebra.mem_center_iff.mp hZ₁ P₂]
    have hr : P₂ * (((-1 : ℂ) * (1 - (-1 : ℂ))) • (Z₁ * P₁)) = 0 := by
      rw [mul_smul_comm, ← Subalgebra.mem_center_iff.mp hZ₁ P₁, ← mul_assoc P₂ P₁ Z₁,
        hP₂P₁, zero_mul, smul_zero]
    rw [hl, hr] at hc2
    have hZ₁0 : Z₁ = 0 :=
      eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZ₁ hc₂ hc2
    rw [hZ₁_sum, hZ₁0, mul_zero, add_zero]
  -- Step 2: Φ (T₁₁ + T₁₂ + T₂₁) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁
  have hstep2 : Φ (T₁₁ + T₁₂ + T₂₁) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ := by
    obtain ⟨Z₂, hZ₂, -, -, hD₂, -⟩ :=
      exists_center_peirce_four_sum_sub_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
        hΦ hΦ₁ hΦ₂ hT₁₁ hT₁₂ hT₂₁ h0_22
    rw [add_zero, hΦ.map_zero, add_zero] at hD₂
    have hZ₂_sum : Φ (T₁₁ + T₁₂ + T₂₁) = (Φ T₁₁ + Φ T₁₂ + Φ T₂₁) + ((-1 : ℂ) • P₁ + P₂) * Z₂ := by
      calc Φ (T₁₁ + T₁₂ + T₂₁)
          = (Φ T₁₁ + Φ T₁₂ + Φ T₂₁) + (Φ (T₁₁ + T₁₂ + T₂₁) - (Φ T₁₁ + Φ T₁₂ + Φ T₂₁)) := by abel
        _ = (Φ T₁₁ + Φ T₁₂ + Φ T₂₁) + ((-1 : ℂ) • P₁ + P₂) * Z₂ := by rw [hD₂]
    have hbr_in : Ring.xiLie (-1 : ℂ) (T₁₁ + T₁₂ + T₂₁) P₂ = T₁₂ + T₂₁ := by
      have hassoc : T₁₁ + T₁₂ + T₂₁ = T₁₁ + (T₂₁ + T₁₂) := by abel
      rw [hassoc, Ring.xiLie_add_left, xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ hT₁₁, zero_add,
        xiLie_neg_one_offDiag_sum_proj hP₂ hP₁ hP₂P₁ hT₂₁ hT₁₂, add_comm T₂₁ T₁₂]
    have hbr_out : Ring.xiLie (-1 : ℂ) (Φ T₁₁ + Φ T₁₂ + Φ T₂₁) P₂ = Φ T₁₂ + Φ T₂₁ := by
      have hassoc : Φ T₁₁ + Φ T₁₂ + Φ T₂₁ = Φ T₁₁ + (Φ T₂₁ + Φ T₁₂) := by abel
      rw [hassoc, Ring.xiLie_add_left, xiLie_peirce_diag_proj_right hP₁ hP₂ hP₁P₂ hΦT₁₁, zero_add,
        xiLie_neg_one_offDiag_sum_proj hP₂ hP₁ hP₂P₁ hΦT₂₁ hΦT₁₂, add_comm (Φ T₂₁) (Φ T₁₂)]
    have hZ₂_br : Ring.xiLie (-1 : ℂ) (((-1 : ℂ) • P₁ + P₂) * Z₂) P₂ = 0 := by
      have heq := hleib (T₁₁ + T₁₂ + T₂₁) P₂
      rw [hbr_in, hstep1, hΦ₂, Ring.xiLie_zero_right, add_zero, hZ₂_sum, Ring.xiLie_add_left,
        hbr_out] at heq
      exact add_eq_left.mp heq.symm
    rw [xiLie_xi_proj_central_proj_right hP₁ hP₂ hP₁P₂ hZ₂] at hZ₂_br
    have hZ₂P₂ : Z₂ * P₂ = 0 := smul_eq_zero_cancel (by norm_num) hZ₂_br
    have hZ₂0 : Z₂ = 0 :=
      eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZ₂ hc₂ hZ₂P₂
    rw [hZ₂_sum, hZ₂0, mul_zero, add_zero]
  -- Step 3: Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂
  obtain ⟨Z₃, hZ₃, -, -, hD₃, -⟩ :=
    exists_center_peirce_four_sum_sub_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1
      hΦ hΦ₁ hΦ₂ hT₁₁ hT₁₂ hT₂₁ hT₂₂
  have hZ₃_sum : Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) =
      (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂) + ((-1 : ℂ) • P₁ + P₂) * Z₃ := by
    calc Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂)
        = (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂) +
            (Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) - (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂)) := by abel
      _ = (Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂) + ((-1 : ℂ) • P₁ + P₂) * Z₃ := by rw [hD₃]
  have hZ₃_br : Ring.xiLie (-1 : ℂ) (((-1 : ℂ) • P₁ + P₂) * Z₃) P₁ = 0 := by
    have hin : Ring.xiLie (-1 : ℂ) (T₁₁ + T₁₂ + T₂₁ + T₂₂) P₁ =
        Ring.xiLie (-1 : ℂ) (T₁₁ + T₁₂ + T₂₁) P₁ := by
      rw [Ring.xiLie_add_left, xiLie_peirce_diag_proj_right hP₂ hP₁ hP₂P₁ hT₂₂, add_zero]
    have heq := congrArg Φ hin
    rw [hleib (T₁₁ + T₁₂ + T₂₁ + T₂₂) P₁, hleib (T₁₁ + T₁₂ + T₂₁) P₁, hΦ₁,
      Ring.xiLie_zero_right, Ring.xiLie_zero_right, add_zero, add_zero, hstep2, hZ₃_sum,
      Ring.xiLie_add_left,
      Ring.xiLie_add_left (ξ := (-1 : ℂ)) (Φ T₁₁ + Φ T₁₂ + Φ T₂₁) (Φ T₂₂) P₁,
      xiLie_peirce_diag_proj_right hP₂ hP₁ hP₂P₁ hΦT₂₂, add_zero] at heq
    exact add_eq_left.mp heq
  rw [xiLie_xi_proj_central_proj_left hP₁ hP₂ hP₁P₂ hZ₃] at hZ₃_br
  have hZ₃P₁ : Z₃ * P₁ = 0 := smul_eq_zero_cancel (by norm_num) hZ₃_br
  have hZ₃0 : Z₃ = 0 :=
    eq_zero_of_mem_center_of_mul_eq_zero_of_centralSupport_eq_one hZ₃ hc₁ hZ₃P₁
  rw [hZ₃_sum, hZ₃0, mul_zero, add_zero]

/-- **Unified four-block Peirce sum additivity for nonlinear `ξ`-Lie derivations**: for
complementary `$*$-projections` `P₁, P₂ : M` with central carrier `1`, any `ξ ≠ 0`, `ξ ≠ 1`, and
any nonlinear `ξ`-Lie derivation `Φ : M → M` vanishing at `P₁` and `P₂`,
`Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂` whenever each `T_ij` lies in the
`(P_i, P_j)`-Peirce block. -/
theorem map_peirce_sum_of_xiLie
    {P₁ P₂ : M} (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) (hΦ₁ : Φ P₁ = 0) (hΦ₂ : Φ P₂ = 0)
    {T₁₁ T₁₂ T₂₁ T₂₂ : M}
    (hT₁₁ : P₁ * T₁₁ * P₁ = T₁₁) (hT₁₂ : P₁ * T₁₂ * P₂ = T₁₂)
    (hT₂₁ : P₂ * T₂₁ * P₁ = T₂₁) (hT₂₂ : P₂ * T₂₂ * P₂ = T₂₂) :
    Φ (T₁₁ + T₁₂ + T₂₁ + T₂₂) = Φ T₁₁ + Φ T₁₂ + Φ T₂₁ + Φ T₂₂ := by
  by_cases hξ_neg1 : ξ = -1
  · subst hξ_neg1
    exact map_peirce_sum_of_xiLie_neg_one hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂
      hΦ hΦ₁ hΦ₂ hT₁₁ hT₁₂ hT₂₁ hT₂₂
  · exact map_peirce_sum_of_xiLie_of_ne_neg_one hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hξ_neg1
      hΦ hΦ₁ hΦ₂ hT₁₁ hT₁₂ hT₂₁ hT₂₂

end PeirceAdditivitySteps

/-! ### Section 3: Main Automatic Additivity Theorems -/

section MainResults

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `M : VonNeumannAlgebra H` admits complementary `$*$-projections` `P₁, P₂ : M` with central
carrier `1`, then every nonlinear `ξ`-Lie derivation `Φ : M → M` (`ξ ≠ 0`, `ξ ≠ 1`) is additive. -/
theorem isAdditive_of_xiLie_of_centralSupport_eq_one
    {M : VonNeumannAlgebra H} {P₁ P₂ : M}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    ∀ T S : M, Φ (T + S) = Φ T + Φ S := by
  obtain ⟨T₀, -, -, hΨ, hΨ₁, hΨ₂⟩ :=
    exists_inner_eq_on_peirce_proj_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΦ
  let Ψ : M → M := fun X ↦ Φ X - (X * T₀ - T₀ * X)
  have hΨ_add : ∀ T S : M, Ψ (T + S) = Ψ T + Ψ S := fun T S ↦ by
    have hdecomp : ∀ X : M,
        Ψ X = Ψ (P₁ * X * P₁) + Ψ (P₁ * X * P₂) + Ψ (P₂ * X * P₁) + Ψ (P₂ * X * P₂) := fun X ↦ by
      conv_lhs => rw [← peirce_four_sum hsum X]
      exact map_peirce_sum_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΨ hΨ₁ hΨ₂
        (peirce_corner_eq hP₁ hP₁ X) (peirce_corner_eq hP₁ hP₂ X)
        (peirce_corner_eq hP₂ hP₁ X) (peirce_corner_eq hP₂ hP₂ X)
    have hb11 : Ψ (P₁ * (T + S) * P₁) = Ψ (P₁ * T * P₁) + Ψ (P₁ * S * P₁) := by
      rw [mul_add, add_mul]
      exact map_add_peirce_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΨ hΨ₁ hΨ₂
        (Or.inl rfl) (Or.inl rfl) (peirce_corner_eq hP₁ hP₁ T) (peirce_corner_eq hP₁ hP₁ S)
    have hb12 : Ψ (P₁ * (T + S) * P₂) = Ψ (P₁ * T * P₂) + Ψ (P₁ * S * P₂) := by
      rw [mul_add, add_mul]
      exact map_add_peirce_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΨ hΨ₁ hΨ₂
        (Or.inl rfl) (Or.inr rfl) (peirce_corner_eq hP₁ hP₂ T) (peirce_corner_eq hP₁ hP₂ S)
    have hb21 : Ψ (P₂ * (T + S) * P₁) = Ψ (P₂ * T * P₁) + Ψ (P₂ * S * P₁) := by
      rw [mul_add, add_mul]
      exact map_add_peirce_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΨ hΨ₁ hΨ₂
        (Or.inr rfl) (Or.inl rfl) (peirce_corner_eq hP₂ hP₁ T) (peirce_corner_eq hP₂ hP₁ S)
    have hb22 : Ψ (P₂ * (T + S) * P₂) = Ψ (P₂ * T * P₂) + Ψ (P₂ * S * P₂) := by
      rw [mul_add, add_mul]
      exact map_add_peirce_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΨ hΨ₁ hΨ₂
        (Or.inr rfl) (Or.inr rfl) (peirce_corner_eq hP₂ hP₂ T) (peirce_corner_eq hP₂ hP₂ S)
    rw [hdecomp (T + S), hdecomp T, hdecomp S, hb11, hb12, hb21, hb22]
    abel
  intro T S
  have hinner : (T + S) * T₀ - T₀ * (T + S) = (T * T₀ - T₀ * T) + (S * T₀ - T₀ * S) :=
    (Ring.isAdditiveDerivation_inner T₀).1 T S
  have hΨTS := hΨ_add T S
  dsimp only [Ψ] at hΨTS
  rw [hinner] at hΨTS
  have hlin : Φ (T + S) - (Φ T + Φ S) =
      (Φ (T + S) - ((T * T₀ - T₀ * T) + (S * T₀ - T₀ * S))) -
        ((Φ T - (T * T₀ - T₀ * T)) + (Φ S - (S * T₀ - T₀ * S))) := by abel
  exact sub_eq_zero.mp (by rw [hlin, hΨTS, sub_self])

/-- If `M : VonNeumannAlgebra H` admits complementary `$*$-projections` `P₁, P₂ : M` with central
carrier `1`, then every nonlinear `ξ`-Lie derivation `Φ : M → M` (`ξ ≠ 0`, `ξ ≠ 1`) is an additive
derivation satisfying `Φ (ξ • T) = ξ • Φ T` for all `T : M`. -/
theorem isAdditiveDerivation_and_map_smul_of_xiLie_of_centralSupport_eq_one
    {M : VonNeumannAlgebra H} {P₁ P₂ : M}
    (hP₁ : IsStarProjection P₁) (hP₂ : IsStarProjection P₂)
    (hP₁P₂ : P₁ * P₂ = 0) (hsum : P₁ + P₂ = 1)
    (hc₁ : M.centralSupport P₁ = 1) (hc₂ : M.centralSupport P₂ = 1)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    Ring.IsAdditiveDerivation Φ ∧ ∀ T : M, Φ (ξ • T) = ξ • Φ T := by
  have hadd := isAdditive_of_xiLie_of_centralSupport_eq_one hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΦ
  have hΦ1 : Φ 1 = 0 := by
    rw [← hsum, hadd P₁ P₂]
    exact map_proj_add_map_proj_eq_zero_of_xiLie hP₁ hP₂ hP₁P₂ hsum hc₁ hc₂ hξ0 hξ1 hΦ
  exact Ring.isAdditiveDerivation_and_map_smul_of_isAdditive_isNonlinearXiLieDerivation
    hξ1 hΦ hΦ1 hadd

/-- **Automatic Additivity of Nonlinear `ξ`-Lie Derivations**: if `M : VonNeumannAlgebra H` has no
central summands of type $\mathrm{I}_1$, `ξ : ℂ` satisfies `ξ ≠ 0` and `ξ ≠ 1`, and `Φ : M → M` is
a nonlinear `ξ`-Lie derivation, then `Φ` is an additive derivation and `Φ (ξ • T) = ξ • Φ T` for
all `T : M`. -/
theorem isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation
    {M : VonNeumannAlgebra H} (hM : HasNoTypeI1Summand M)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    Ring.IsAdditiveDerivation Φ ∧ ∀ T : M, Φ (ξ • T) = ξ • Φ T := by
  by_cases hH : Nontrivial H
  · obtain ⟨P₁, hP₁_cf, hc₁, -, -, hP₂_cf, hc₂⟩ :=
      exists_nontrivial_isCoreFreeProjection_centralSupport_eq_one hM
    have hP₁ : IsStarProjection P₁ := hP₁_cf.isStarProjection
    have hP₂ : IsStarProjection (1 - P₁) := hP₂_cf.isStarProjection
    have hP₁P₂ : P₁ * (1 - P₁) = 0 := by
      rw [mul_sub, mul_one, hP₁.isIdempotentElem.eq, sub_self]
    exact isAdditiveDerivation_and_map_smul_of_xiLie_of_centralSupport_eq_one
      hP₁ hP₂ hP₁P₂ (add_sub_cancel P₁ 1) hc₁ hc₂ hξ0 hξ1 hΦ
  · have hSub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hH
    refine ⟨Ring.isAdditiveDerivation_iff.mpr ⟨fun T S ↦ ?_, fun x y ↦ ?_⟩, fun T ↦ ?_⟩
    · exact Subtype.ext (ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _)
    · exact Subtype.ext (ContinuousLinearMap.ext fun z ↦ Subsingleton.elim _ _)
    · exact Subtype.ext (ContinuousLinearMap.ext fun z ↦ Subsingleton.elim _ _)

/-- **Unified `ξ ≠ 1` Automatic Additivity and `ξ`-Homogeneity**: if `M : VonNeumannAlgebra H` has
no central summands of type $\mathrm{I}_1$, `ξ : ℂ` satisfies `ξ ≠ 1` (including `ξ = 0`), and
`Φ : M → M` is a nonlinear `ξ`-Lie derivation, then `Φ` is an additive derivation and satisfies
`Φ (ξ • T) = ξ • Φ T` for all `T : M`. -/
theorem isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation_of_ne_one
    {M : VonNeumannAlgebra H} (hM : HasNoTypeI1Summand M)
    {ξ : ℂ} (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    Ring.IsAdditiveDerivation Φ ∧ ∀ T : M, Φ (ξ • T) = ξ • Φ T := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have hD : Ring.IsNonlinearDerivation Φ := Ring.isNonlinearXiLieDerivation_zero_iff.mp hΦ
    refine ⟨isAdditiveDerivation_of_isNonlinearDerivation hM hD, fun T ↦ ?_⟩
    rw [zero_smul, zero_smul, hD.map_zero]
  · exact isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation hM hξ0 hξ1 hΦ

/-- If `M : VonNeumannAlgebra H` has no central summands of type $\mathrm{I}_1$, `ξ : ℂ` satisfies
`ξ ≠ 1`, and `Φ : M → M` is a nonlinear `ξ`-Lie derivation, then `Φ` is an additive derivation. -/
theorem isAdditiveDerivation_of_isNonlinearXiLieDerivation
    {M : VonNeumannAlgebra H} (hM : HasNoTypeI1Summand M)
    {ξ : ℂ} (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    Ring.IsAdditiveDerivation Φ :=
  (isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation_of_ne_one hM hξ1 hΦ).1

/-- Every nonlinear Jordan derivation `Φ : M → M` (`Φ (x * y + y * x) = Φ x * y + x * Φ y +
Φ y * x + y * Φ x`) on a von Neumann algebra `M : VonNeumannAlgebra H` without central summands of
type $\mathrm{I}_1$ is an additive derivation. -/
theorem isAdditiveDerivation_of_isNonlinearJordanDerivation
    {M : VonNeumannAlgebra H} (hM : HasNoTypeI1Summand M)
    {Φ : M → M} (hΦ : Ring.IsNonlinearJordanDerivation Φ) :
    Ring.IsAdditiveDerivation Φ :=
  isAdditiveDerivation_of_isNonlinearXiLieDerivation hM (by norm_num : (-1 : ℂ) ≠ 1)
    (Ring.isNonlinearXiLieDerivation_neg_one_iff.mpr hΦ)

/-- Every nonlinear `ξ`-Lie derivation `Φ : M → M` (`ξ ≠ 1`) on a von Neumann algebra
`M : VonNeumannAlgebra H` without central summands of type $\mathrm{I}_1$ arises from an additive
(`ℤ`-linear) derivation in `TauCeti.derivationLieAlgebra ℤ M`. -/
theorem exists_derivationLieAlgebra_int_of_isNonlinearXiLieDerivation
    {M : VonNeumannAlgebra H} (hM : HasNoTypeI1Summand M)
    {ξ : ℂ} (hξ1 : ξ ≠ 1) {Φ : M → M}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    ∃ D ∈ TauCeti.derivationLieAlgebra ℤ M, ⇑D = Φ :=
  Ring.isAdditiveDerivation_iff_exists_derivationLieAlgebra_int.mp
    (isAdditiveDerivation_of_isNonlinearXiLieDerivation hM hξ1 hΦ)

/-- Concrete intended-domain specialization on $\mathcal{B}(\ell^2(\mathbb{N}))$: for every
`ξ : ℂ` with `ξ ≠ 0` and `ξ ≠ 1`, every nonlinear `ξ`-Lie derivation on
`⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)` is an additive derivation commuting with `ξ • ·`. -/
theorem isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation_top_lp_two
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1)
    {Φ : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)) →
      (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))}
    (hΦ : Ring.IsNonlinearXiLieDerivation ξ Φ) :
    Ring.IsAdditiveDerivation Φ ∧ ∀ T, Φ (ξ • T) = ξ • Φ T :=
  isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation hasNoTypeI1Summand_top_lp_two
    hξ0 hξ1 hΦ

/-- Joint intended-domain non-vacuity on $\mathcal{B}(\ell^2(\mathbb{N}))$: for every scalar
`ξ : ℂ` with `ξ ≠ 0` and `ξ ≠ 1`, `M := (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))` satisfies
`M.HasNoTypeI1Summand` and admits a non-zero map `Φ : M → M` (`Φ ≠ 0`) satisfying
`Ring.IsNonlinearXiLieDerivation ξ Φ`, `Ring.IsAdditiveDerivation Φ`, and
`∀ T : M, Φ (ξ • T) = ξ • Φ T`. -/
theorem exists_nontrivial_isNonlinearXiLieDerivation_top_lp_two
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ1 : ξ ≠ 1) :
    let M := (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))
    HasNoTypeI1Summand M ∧
      ∃ Φ : M → M, Φ ≠ 0 ∧ Ring.IsNonlinearXiLieDerivation ξ Φ ∧
        Ring.IsAdditiveDerivation Φ ∧ ∀ T : M, Φ (ξ • T) = ξ • Φ T := by
  let M := (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))
  obtain ⟨hM, P₁, X, hcf₁, -, -, -, -, -, hX_peirce, -, -, hXP₁_ne0⟩ :=
    exists_coreFree_abelian_corner_comm_annihilator_top_lp_two
  have hP₁ : IsStarProjection P₁ := hcf₁.isStarProjection
  let Φ : M → M := fun T ↦ T * P₁ - P₁ * T
  have hΦ_xi : Ring.IsNonlinearXiLieDerivation ξ Φ := (Ring.isAdditiveXiLieDerivation_inner ξ P₁).2
  have hΦ_ne0 : Φ ≠ 0 := fun h0 ↦ hXP₁_ne0 <| by
    have hP₁X : P₁ * X = 0 := by
      calc P₁ * X = P₁ * ((1 - P₁) * X * P₁) := by rw [hX_peirce]
        _ = (P₁ * (1 - P₁)) * X * P₁ := by simp only [mul_assoc]
        _ = 0 := by rw [mul_sub, mul_one, hP₁.isIdempotentElem.eq, sub_self, zero_mul, zero_mul]
    have happ : Φ X = 0 := congrFun h0 X
    dsimp only [Φ] at happ
    rwa [hP₁X, sub_zero] at happ
  obtain ⟨hadd, hsmul⟩ :=
    isAdditiveDerivation_and_map_smul_of_isNonlinearXiLieDerivation hM hξ0 hξ1 hΦ_xi
  exact ⟨hM, Φ, hΦ_ne0, hΦ_xi, hadd, hsmul⟩

end MainResults

end VonNeumannAlgebra

end Papers.arxiv_1302_3927
