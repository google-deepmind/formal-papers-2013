module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Murat Gubes, Durmus Bozkurt, "Positive integer powers of symmetric (0,1)-Heptadiagonal matrix",
arXiv:1312.5238, https://arxiv.org/abs/1312.5238. Original paper copyright (c) 2013-2014 the
authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1312_5238.Powers

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Formal counterexamples on the genuine constructed carriers of `arXiv:1312.5238` (`heptaP`,
`heptaPInv`, `heptaDiag`, `heptaPowSumOdd`, `heptaPowSumEven`) documenting two statement
discrepancies in Section 2, contrasted with the sharp repaired theorems in `Powers.lean`.

## Main declarations

* `Papers.arxiv_1312_5238.heptaPInvLiteral`, `Papers.arxiv_1312_5238.heptaPInvLiteral_def`,
  `Papers.arxiv_1312_5238.heptaPInvLiteral_apply`: literal transcription of Equation (2.12) with
  `h_1` in `1`-indexed rows `5-6` of the rightmost three-column block (`j / 3 = M - 1`).
* `Papers.arxiv_1312_5238.heptaPInvLiteral_two_entry_ne`,
  `Papers.arxiv_1312_5238.heptaP_mul_heptaPInvLiteral_two_ne_one`,
  `Papers.arxiv_1312_5238.heptaPInvLiteral_mul_heptaP_two_ne_one`: proof at `n = 6` (`M = 2`)
  that `heptaPInvLiteral 2` differs from `heptaPInv 2` at `(4, 4)` (`-1/2 ≠ 1/2`) and fails to be
  either a right or left inverse of `heptaP 2`, contrasting with `heptaP_mul_heptaPInv`.
* `Papers.arxiv_1312_5238.heptaP_mul_heptaPInvLiteral_ne_one`,
  `Papers.arxiv_1312_5238.heptaPInvLiteral_mul_heptaP_ne_one`: general disproof for all `M ≥ 2`.
* `Papers.arxiv_1312_5238.heptaPow_off_block_not_dvd`: divisibility failure over `ℤ` for
  `(i₁, j₁) = (4, 5)` (`3 ∤ 4 - δ_{4,5}`, `3 ∤ 5 - δ_{4,5}`, `3 ∤ 6 - σ_{4,5}`,
  `3 ∤ 9 - σ_{4,5}`).
* `Papers.arxiv_1312_5238.heptaPowSumEven_six_off_block_ne`: counterexample to unguarded
  Equation (2.16) at `n = 6` (`M = 2`), `m = 1`, `(i, j) = (3, 4)` (`0 ≠ 1`).
* `Papers.arxiv_1312_5238.heptaPowSumOdd_nine_off_block_ne`: counterexample to unguarded
  Equation (2.15) at `n = 9` (`M = 3`), `m = 2`, `(i, j) = (3, 4)` (`0 ≠ 1`).

## Source correspondence

* Equation (2.12) (Section 2, `main.tex`, lines 536–537): `heptaPInvLiteral`,
  `heptaPInvLiteral_two_entry_ne`, `heptaP_mul_heptaPInvLiteral_two_ne_one`,
  `heptaPInvLiteral_mul_heptaP_two_ne_one`, `heptaP_mul_heptaPInvLiteral_ne_one`,
  `heptaPInvLiteral_mul_heptaP_ne_one`.
* Equations (2.15) and (2.16) (Section 2, `main.tex`, lines 579–628):
  `heptaPow_off_block_not_dvd`, `heptaPowSumEven_six_off_block_ne`,
  `heptaPowSumOdd_nine_off_block_ne`.
-/

public section

namespace Papers.arxiv_1312_5238

open Matrix

private lemma eig_six_one : heptaEigenvalue 6 1 = 1 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((1 : ℕ) : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 3) = Real.pi / 3 := by push_cast; ring
  rw [h, Real.cos_pi_div_three]; norm_num

private lemma eig_six_two : heptaEigenvalue 6 2 = -1 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((2 : ℕ) : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 3) = Real.pi - Real.pi / 3 := by
    push_cast; ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

private lemma eig_nine_one : heptaEigenvalue 9 1 = Real.sqrt 2 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((1 : ℕ) : ℝ) * Real.pi / (((9 : ℕ) : ℝ) + 3) = Real.pi / 4 := by push_cast; ring
  rw [h, Real.cos_pi_div_four]; ring

private lemma eig_nine_two : heptaEigenvalue 9 2 = 0 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((2 : ℕ) : ℝ) * Real.pi / (((9 : ℕ) : ℝ) + 3) = Real.pi / 2 := by push_cast; ring
  rw [h, Real.cos_pi_div_two]; norm_num

private lemma eig_nine_three : heptaEigenvalue 9 3 = -Real.sqrt 2 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((3 : ℕ) : ℝ) * Real.pi / (((9 : ℕ) : ℝ) + 3) = Real.pi - Real.pi / 4 := by
    push_cast; ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]; ring

/-! ### 1. Discrepancy in Equation (2.12) (`P⁻¹` Rightmost-Block Rows 5–6) -/

/-- Literal matrix printed in Equation (2.12) (`main.tex`, lines 536–537), which writes `h_1`
instead of `h_2` in `1`-indexed rows `5-6` (`0`-indexed `i = 4, 5`) of the rightmost three columns
(`j / 3 = M - 1`). -/
@[expose] noncomputable def heptaPInvLiteral (M : ℕ) : Matrix (Fin (3 * M)) (Fin (3 * M)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) % 3 = (j : ℕ) % 3 then
      let weightIdx : ℕ :=
        if ((i : ℕ) = 4 ∨ (i : ℕ) = 5) ∧ (j : ℕ) / 3 = M - 1 then 1 else (i : ℕ) / 3 + 1
      heptaWeight (3 * M) weightIdx *
        (Polynomial.Chebyshev.U ℝ (((j : ℕ) / 3 : ℕ) : ℤ)).eval
          (heptaEigenvalue (3 * M) ((i : ℕ) / 3 + 1) / 2)
    else 0

/-- Definitional expansion of `heptaPInvLiteral`. -/
theorem heptaPInvLiteral_def (M : ℕ) :
    heptaPInvLiteral M = Matrix.of fun (i j : Fin (3 * M)) ↦
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        let weightIdx : ℕ :=
          if ((i : ℕ) = 4 ∨ (i : ℕ) = 5) ∧ (j : ℕ) / 3 = M - 1 then 1 else (i : ℕ) / 3 + 1
        heptaWeight (3 * M) weightIdx *
          (Polynomial.Chebyshev.U ℝ (((j : ℕ) / 3 : ℕ) : ℤ)).eval
            (heptaEigenvalue (3 * M) ((i : ℕ) / 3 + 1) / 2)
      else 0 :=
  rfl

/-- Entrywise evaluation of `heptaPInvLiteral`. -/
@[simp, grind =]
theorem heptaPInvLiteral_apply (M : ℕ) (i j : Fin (3 * M)) :
    heptaPInvLiteral M i j =
      if (i : ℕ) % 3 = (j : ℕ) % 3 then
        let weightIdx : ℕ :=
          if ((i : ℕ) = 4 ∨ (i : ℕ) = 5) ∧ (j : ℕ) / 3 = M - 1 then 1 else (i : ℕ) / 3 + 1
        heptaWeight (3 * M) weightIdx *
          (Polynomial.Chebyshev.U ℝ (((j : ℕ) / 3 : ℕ) : ℤ)).eval
            (heptaEigenvalue (3 * M) ((i : ℕ) / 3 + 1) / 2)
      else 0 :=
  rfl

/-- At `n = 6` (`M = 2`), the literal `(4, 4)` (`1`-indexed `(5, 5)`) entry in Equation (2.12) is
`-1 / 2`, whereas the true inverse entry from Equation (2.10) is `1 / 2`. -/
theorem heptaPInvLiteral_two_entry_ne :
    heptaPInvLiteral 2 4 4 = -1 / 2 ∧
      heptaPInv 2 4 4 = 1 / 2 ∧
      heptaPInvLiteral 2 4 4 ≠ heptaPInv 2 4 4 := by
  have h1 : heptaWeight 6 1 = 1 / 2 := by
    rw [heptaWeight_def, eig_six_one]
    norm_num
  have h2 : heptaWeight 6 2 = -1 / 2 := by
    rw [heptaWeight_def, eig_six_two]
    norm_num
  have hlit : heptaPInvLiteral 2 4 4 = -1 / 2 := by
    rw [heptaPInvLiteral_apply]
    simp [eig_six_two, h1, Polynomial.Chebyshev.U_one]
  have htrue : heptaPInv 2 4 4 = 1 / 2 := by
    rw [heptaPInv_apply]
    simp [eig_six_two, h2, Polynomial.Chebyshev.U_one]
    norm_num
  refine ⟨hlit, htrue, ?_⟩
  rw [hlit, htrue]
  norm_num

/-- At `n = 6` (`M = 2`), `heptaP 2 * heptaPInvLiteral 2 ≠ 1` (contrasting with
`heptaP_mul_heptaPInv`). -/
theorem heptaP_mul_heptaPInvLiteral_two_ne_one :
    heptaP 2 * heptaPInvLiteral 2 ≠ 1 := by
  intro hmul
  have heq : heptaPInvLiteral 2 = heptaPInv 2 := by
    calc
      heptaPInvLiteral 2 = (heptaPInv 2 * heptaP 2) * heptaPInvLiteral 2 := by
        rw [heptaPInv_mul_heptaP, Matrix.one_mul]
      _ = heptaPInv 2 * (heptaP 2 * heptaPInvLiteral 2) := Matrix.mul_assoc _ _ _
      _ = heptaPInv 2 := by rw [hmul, Matrix.mul_one]
  exact heptaPInvLiteral_two_entry_ne.2.2 (congrFun (congrFun heq 4) 4)

/-- At `n = 6` (`M = 2`), `heptaPInvLiteral 2 * heptaP 2 ≠ 1` (contrasting with
`heptaPInv_mul_heptaP`). -/
theorem heptaPInvLiteral_mul_heptaP_two_ne_one :
    heptaPInvLiteral 2 * heptaP 2 ≠ 1 := by
  intro hmul
  have heq : heptaPInvLiteral 2 = heptaPInv 2 := by
    calc
      heptaPInvLiteral 2 = heptaPInvLiteral 2 * (heptaP 2 * heptaPInv 2) := by
        rw [heptaP_mul_heptaPInv, Matrix.mul_one]
      _ = (heptaPInvLiteral 2 * heptaP 2) * heptaPInv 2 := (Matrix.mul_assoc _ _ _).symm
      _ = heptaPInv 2 := by rw [hmul, Matrix.one_mul]
  exact heptaPInvLiteral_two_entry_ne.2.2 (congrFun (congrFun heq 4) 4)

private lemma heptaPInvLiteral_entry_ne_for_ge_two {M : ℕ} (hM : 2 ≤ M) :
    heptaPInvLiteral M ⟨4, by omega⟩ ⟨3 * (M - 1) + 1, by omega⟩ ≠
      heptaPInv M ⟨4, by omega⟩ ⟨3 * (M - 1) + 1, by omega⟩ := by
  have hm1 : (4 : ℕ) % 3 = 1 := by decide
  have hm2 : (3 * (M - 1) + 1) % 3 = 1 := by omega
  have hd1 : (4 : ℕ) / 3 = 1 := by decide
  have hd2 : (3 * (M - 1) + 1) / 3 = M - 1 := by omega
  have hrev := chebyshevU_rev_eval_tridiagEigenvalue M ⟨0, by omega⟩ ⟨1, by omega⟩
  have hU : (Polynomial.Chebyshev.U ℝ ((M - 1 : ℕ) : ℤ)).eval
      (heptaEigenvalue (3 * M) 2 / 2) = -1 := by
    have hlam : heptaEigenvalue (3 * M) 2 = tridiagEigenvalue M 1 :=
      heptaEigenvalue_three_mul_succ M 1
    rw [hlam]
    simpa using hrev
  have hw1_pos : 0 < heptaWeight (3 * M) 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, heptaWeight_three_mul_succ, pow_zero, one_mul,
      tridiagEigenWeight_eq_sin_sq]
    simp only [Nat.cast_zero, zero_add]
    have ha_pos : 0 < (1 : ℝ) * Real.pi / ((M : ℝ) + 1) := by positivity
    have ha_lt : (1 : ℝ) * Real.pi / ((M : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, (show (2 : ℝ) ≤ M by exact_mod_cast hM)]
    have hsin : 0 < Real.sin ((1 : ℝ) * Real.pi / ((M : ℝ) + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt
    positivity
  have hw2_neg : heptaWeight (3 * M) 2 < 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, heptaWeight_three_mul_succ, pow_one, neg_one_mul,
      tridiagEigenWeight_eq_sin_sq]
    simp only [Nat.cast_one]
    have ha_pos : 0 < ((1 : ℝ) + 1) * Real.pi / ((M : ℝ) + 1) := by positivity
    have ha_lt : ((1 : ℝ) + 1) * Real.pi / ((M : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, (show (2 : ℝ) ≤ M by exact_mod_cast hM)]
    have hsin : 0 < Real.sin (((1 : ℝ) + 1) * Real.pi / ((M : ℝ) + 1)) :=
      Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt
    have hw_pos : 0 < 2 * Real.sin (((1 : ℝ) + 1) * Real.pi / ((M : ℝ) + 1)) ^ 2 /
        ((M : ℝ) + 1) := by positivity
    linarith
  rw [heptaPInvLiteral_apply, heptaPInv_apply]
  simp only [hm1, hm2, hd1, hd2, ↓reduceIte, hU]
  norm_num
  linarith

/-- For every `M ≥ 2`, `heptaP M * heptaPInvLiteral M ≠ 1`. -/
theorem heptaP_mul_heptaPInvLiteral_ne_one {M : ℕ} (hM : 2 ≤ M) :
    heptaP M * heptaPInvLiteral M ≠ 1 := by
  intro hmul
  have heq : heptaPInvLiteral M = heptaPInv M := by
    calc
      heptaPInvLiteral M = (heptaPInv M * heptaP M) * heptaPInvLiteral M := by
        rw [heptaPInv_mul_heptaP, Matrix.one_mul]
      _ = heptaPInv M * (heptaP M * heptaPInvLiteral M) := Matrix.mul_assoc _ _ _
      _ = heptaPInv M := by rw [hmul, Matrix.mul_one]
  exact heptaPInvLiteral_entry_ne_for_ge_two hM
    (congrFun (congrFun heq ⟨4, by omega⟩) ⟨3 * (M - 1) + 1, by omega⟩)

/-- For every `M ≥ 2`, `heptaPInvLiteral M * heptaP M ≠ 1`. -/
theorem heptaPInvLiteral_mul_heptaP_ne_one {M : ℕ} (hM : 2 ≤ M) :
    heptaPInvLiteral M * heptaP M ≠ 1 := by
  intro hmul
  have heq : heptaPInvLiteral M = heptaPInv M := by
    calc
      heptaPInvLiteral M = heptaPInvLiteral M * (heptaP M * heptaPInv M) := by
        rw [heptaP_mul_heptaPInv, Matrix.mul_one]
      _ = (heptaPInvLiteral M * heptaP M) * heptaPInv M := (Matrix.mul_assoc _ _ _).symm
      _ = heptaPInv M := by rw [hmul, Matrix.one_mul]
  exact heptaPInvLiteral_entry_ne_for_ge_two hM
    (congrFun (congrFun heq ⟨4, by omega⟩) ⟨3 * (M - 1) + 1, by omega⟩)

/-! ### 2. Discrepancy in Unguarded Equations (2.15) and (2.16) (`i ≢ j (mod 3)`) -/

/-- For `1`-indexed `(i₁, j₁) = (4, 5)` (`4 ≢ 5 mod 3`), none of the Chebyshev degree numerators
`4 - δ_{4,5}`, `5 - δ_{4,5}`, `6 - σ_{4,5}`, `9 - σ_{4,5}` in Equations (2.15)–(2.16) is
divisible by `3` over `ℤ`. -/
theorem heptaPow_off_block_not_dvd :
    heptaDelta 4 5 = 3 ∧
      heptaSigma 4 5 = 4 ∧
      ¬ ((3 : ℤ) ∣ (4 - (heptaDelta 4 5 : ℤ))) ∧
      ¬ ((3 : ℤ) ∣ (5 - (heptaDelta 4 5 : ℤ))) ∧
      ¬ ((3 : ℤ) ∣ (6 - (heptaSigma 4 5 : ℤ))) ∧
      ¬ ((3 : ℤ) ∣ (9 - (heptaSigma 4 5 : ℤ))) := by
  have hd : heptaDelta 4 5 = 3 := by
    rw [heptaDelta_def]; decide
  have hs : heptaSigma 4 5 = 4 := by
    rw [heptaSigma_def]; decide
  refine ⟨hd, hs, ?_, ?_, ?_, ?_⟩ <;> simp only [hd, hs] <;> decide

/-- Concrete counterexample to unguarded Equation (2.16) at `n = 6` (`M = 2`, even), `m = 1`, and
off-block entry `(3, 4)` (`1`-indexed `(4, 5)`):
`((H_6)^1)_{3,4} = 0 ≠ 1 = heptaPowSumEven 2 1 3 4`, contrasting with
`heptaDiag_pow_apply_even`. -/
theorem heptaPowSumEven_six_off_block_ne :
    ((heptaDiag ℝ (3 * 2)) ^ 1) 3 4 = 0 ∧
      heptaPowSumEven 2 1 3 4 = 1 ∧
      ((heptaDiag ℝ (3 * 2)) ^ 1) 3 4 ≠ heptaPowSumEven 2 1 3 4 := by
  have hzero : ((heptaDiag ℝ (3 * 2)) ^ 1) 3 4 = 0 := by simp
  have hd : heptaDelta (((3 : Fin 6) : ℕ) + 1) (((4 : Fin 6) : ℕ) + 1) = 3 := by
    rw [heptaDelta_def]; decide
  have hs : heptaSigma (((3 : Fin 6) : ℕ) + 1) (((4 : Fin 6) : ℕ) + 1) = 4 := by
    rw [heptaSigma_def]; decide
  have h1 : heptaWeight 6 1 = 1 / 2 := by
    rw [heptaWeight_def, eig_six_one]; norm_num
  have h2 : heptaWeight 6 2 = -1 / 2 := by
    rw [heptaWeight_def, eig_six_two]; norm_num
  have hsum : heptaPowSumEven 2 1 3 4 = 1 := by
    rw [heptaPowSumEven_def]
    dsimp only
    rw [hd, hs]
    have hIcc : Finset.Icc 1 (3 * 2 / 6) = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    norm_num
    rw [eig_six_one, eig_six_two, h1, h2]
    norm_num
  refine ⟨hzero, hsum, ?_⟩
  rw [hzero, hsum]
  norm_num

/-- Concrete counterexample to unguarded Equation (2.15) at `n = 9` (`M = 3`, odd), `m = 2`, and
off-block entry `(3, 4)` (`1`-indexed `(4, 5)`): `((H_9)^2)_{3,4} = 0 ≠ 1 = heptaPowSumOdd 3 2 3 4`.
Contrasts with the sharp repaired formula `heptaDiag_pow_apply_odd`. -/
theorem heptaPowSumOdd_nine_off_block_ne :
    ((heptaDiag ℝ (3 * 3)) ^ 2) 3 4 = 0 ∧
      heptaPowSumOdd 3 2 3 4 = 1 ∧
      ((heptaDiag ℝ (3 * 3)) ^ 2) 3 4 ≠ heptaPowSumOdd 3 2 3 4 := by
  have hzero : ((heptaDiag ℝ (3 * 3)) ^ 2) 3 4 = 0 := by
    have h := heptaDiag_pow_apply 3 2 3 4
    simp only [show (((3 : Fin 9) : ℕ) % 3 = ((4 : Fin 9) : ℕ) % 3) ↔ False by decide,
      ↓reduceIte] at h
    exact h
  have hd : heptaDelta (((3 : Fin 9) : ℕ) + 1) (((4 : Fin 9) : ℕ) + 1) = 3 := by
    rw [heptaDelta_def]; decide
  have hs : heptaSigma (((3 : Fin 9) : ℕ) + 1) (((4 : Fin 9) : ℕ) + 1) = 4 := by
    rw [heptaSigma_def]; decide
  have hw1 : heptaWeightOdd 3 1 = 1 / 4 := by
    rw [heptaWeightOdd_def]
    norm_num
    rw [eig_nine_three]
    norm_num
  have hw3 : heptaWeightOdd 3 3 = 1 / 4 := by
    rw [heptaWeightOdd_def]
    norm_num
    rw [eig_nine_three]
    norm_num
  have hlam1_sq : heptaEigenvalue 9 1 ^ 2 = 2 := by
    rw [eig_nine_one, Real.sq_sqrt (by norm_num)]
  have hlam3_sq : heptaEigenvalue 9 3 ^ 2 = 2 := by
    rw [eig_nine_three, neg_sq, Real.sq_sqrt (by norm_num)]
  have hsum : heptaPowSumOdd 3 2 3 4 = 1 := by
    rw [heptaPowSumOdd_def]
    dsimp only
    rw [hd, hs]
    have hIcc : Finset.Icc 1 ((3 * 3 - 3) / 6) = {1} := by decide
    rw [hIcc, Finset.sum_singleton]
    norm_num
    rw [eig_nine_two, hw1, hw3, hlam1_sq, hlam3_sq]
    norm_num
  refine ⟨hzero, hsum, ?_⟩
  rw [hzero, hsum]
  norm_num

end Papers.arxiv_1312_5238
