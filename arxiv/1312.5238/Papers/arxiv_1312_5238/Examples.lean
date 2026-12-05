module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Murat Gubes, Durmus Bozkurt, "Positive integer powers of symmetric (0,1)-Heptadiagonal matrix",
arXiv:1312.5238, https://arxiv.org/abs/1312.5238. Original paper copyright (c) 2013-2014 the
authors, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
warranties (Sections 5-6, https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1312_5238.Powers

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Numerical Examples (`n = 6` and `n = 9`)

Formalizes Section 3 of Murat Gubes and Durmus Bozkurt, *Positive integer powers of symmetric
`(0,1)`-Heptadiagonal matrix* (`arXiv:1312.5238`), deriving all closed-form entry expressions for
`(H_6)^m` (`m : ℕ`) and `(H_9)^m` (`1 ≤ m`) alongside the off-block zero entries and exact
eigenvalues.

## Main declarations

* `Papers.arxiv_1312_5238.heptaEigenvalue_six_one`,
  `Papers.arxiv_1312_5238.heptaEigenvalue_six_two`: eigenvalues `λ₁ = 1` and `λ₂ = -1` for
  `n = 6`.
* `Papers.arxiv_1312_5238.heptaDiag_six_pow_diag_top`,
  `Papers.arxiv_1312_5238.heptaDiag_six_pow_off_upper`,
  `Papers.arxiv_1312_5238.heptaDiag_six_pow_diag_bot`,
  `Papers.arxiv_1312_5238.heptaDiag_six_pow_off_lower`,
  `Papers.arxiv_1312_5238.heptaDiag_six_pow_off_block`: all `6 × 6` power formulas for
  `(H_6)^m`.
* `Papers.arxiv_1312_5238.heptaEigenvalue_nine_one`,
  `Papers.arxiv_1312_5238.heptaEigenvalue_nine_two`,
  `Papers.arxiv_1312_5238.heptaEigenvalue_nine_three`: eigenvalues `λ₁ = √2`, `λ₂ = 0`, and
  `λ₃ = -√2` for `n = 9`.
* `Papers.arxiv_1312_5238.heptaDiag_nine_pow_zero_zero`,
  `Papers.arxiv_1312_5238.heptaDiag_nine_pow_zero_one`,
  `Papers.arxiv_1312_5238.heptaDiag_nine_pow_zero_two`,
  `Papers.arxiv_1312_5238.heptaDiag_nine_pow_one_zero`,
  `Papers.arxiv_1312_5238.heptaDiag_nine_pow_one_one`,
  `Papers.arxiv_1312_5238.heptaDiag_nine_pow_one_two`,
  `Papers.arxiv_1312_5238.heptaDiag_nine_pow_two_zero`,
  `Papers.arxiv_1312_5238.heptaDiag_nine_pow_two_one`,
  `Papers.arxiv_1312_5238.heptaDiag_nine_pow_two_two`,
  `Papers.arxiv_1312_5238.heptaDiag_nine_pow_off_block`: all `9 × 9` power formulas for
  `(H_9)^m` (`1 ≤ m`).

## Source correspondence

* Section 3, `n = 6` display (`h_{11} = h_{22} = h_{33}` through `h_{41} = h_{52} = h_{63}` and
  zero off-block entries): `heptaDiag_six_pow_diag_top`, `heptaDiag_six_pow_off_upper`,
  `heptaDiag_six_pow_diag_bot`, `heptaDiag_six_pow_off_lower`, `heptaDiag_six_pow_off_block`.
* Section 3, `n = 9` display (`a_{11} = a_{22} = a_{33}` through `a_{77} = a_{88} = a_{99}` and
  zero off-block entries): `heptaDiag_nine_pow_zero_zero` through `heptaDiag_nine_pow_two_two`
  and `heptaDiag_nine_pow_off_block`.

## Formalization notes

All `n = 9` formulas hold verbatim for positive integer powers `1 ≤ m` (the title scope of the
paper). At `m = 0`, the displayed `n = 9` formulas print `(-1)^2` instead of `(-1)^3` on the
`4 λ₂^m` term in `a_{11}`, `a_{17}`, `a_{71}` (which prints `4 λ₂^m (-1)^2`), and `a_{77}`, all
of which vanish identically for `1 ≤ m` since `λ₂ = 0`. See `Papers/arxiv_1312_5238/README.md`.
-/

public section

namespace Papers.arxiv_1312_5238

open scoped BigOperators

/-! ### 1. Numerical Example `n = 6` -/

/-- First eigenvalue `λ₁ = 1` of `H_6`. -/
theorem heptaEigenvalue_six_one : heptaEigenvalue 6 1 = 1 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((1 : ℕ) : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 3) = Real.pi / 3 := by
    push_cast; ring
  rw [h, Real.cos_pi_div_three]
  norm_num

/-- Second eigenvalue `λ₂ = -1` of `H_6`. -/
theorem heptaEigenvalue_six_two : heptaEigenvalue 6 2 = -1 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((2 : ℕ) : ℝ) * Real.pi / (((6 : ℕ) : ℝ) + 3) = Real.pi - Real.pi / 3 := by
    push_cast; ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private lemma heptaDiag_six_pow_block (m q₁ q₂ : ℕ) (hq₁ : q₁ < 2) (hq₂ : q₂ < 2) (r : Fin 3) :
    ((heptaDiag ℝ 6) ^ m) ⟨3 * q₁ + (r : ℕ), by omega⟩ ⟨3 * q₂ + (r : ℕ), by omega⟩ =
      (1 / 6 : ℝ) *
        (heptaEigenvalue 6 1 ^ m * (-1 : ℝ) ^ 1 * (heptaEigenvalue 6 1 ^ 2 - 4) *
            (Polynomial.Chebyshev.U ℝ (q₁ : ℤ)).eval (heptaEigenvalue 6 1 / 2) *
            (Polynomial.Chebyshev.U ℝ (q₂ : ℤ)).eval (heptaEigenvalue 6 1 / 2) +
          heptaEigenvalue 6 2 ^ m * (-1 : ℝ) ^ 2 * (heptaEigenvalue 6 2 ^ 2 - 4) *
            (Polynomial.Chebyshev.U ℝ ((1 - q₁ : ℕ) : ℤ)).eval (heptaEigenvalue 6 2 / 2) *
            (Polynomial.Chebyshev.U ℝ (q₂ : ℤ)).eval (heptaEigenvalue 6 2 / 2)) := by
  have heven : Even (2 : ℕ) := ⟨1, rfl⟩
  have hpow := heptaDiag_pow_apply_even heven m ⟨3 * q₁ + (r : ℕ), by omega⟩
    ⟨3 * q₂ + (r : ℕ), by omega⟩
  have hm : (3 * q₁ + (r : ℕ)) % 3 = (3 * q₂ + (r : ℕ)) % 3 := by omega
  simp only [hm, ↓reduceIte, heptaPowSumEven_def] at hpow
  have hhi := (heptaDelta_sub_div_three (M := 2) ⟨3 * q₁ + (r : ℕ), by omega⟩
    ⟨3 * q₂ + (r : ℕ), by omega⟩ hm).1
  have hhj := (heptaDelta_sub_div_three (M := 2) ⟨3 * q₂ + (r : ℕ), by omega⟩
    ⟨3 * q₁ + (r : ℕ), by omega⟩ hm.symm).1
  have hd_sym : heptaDelta (3 * q₂ + (r : ℕ) + 1) (3 * q₁ + (r : ℕ) + 1) =
      heptaDelta (3 * q₁ + (r : ℕ) + 1) (3 * q₂ + (r : ℕ) + 1) := by
    simp only [heptaDelta_def, add_comm]
  have hhs := (heptaSigma_sub_div_three (M := 2) ⟨3 * q₁ + (r : ℕ), by omega⟩
    ⟨3 * q₂ + (r : ℕ), by omega⟩ hm).1
  have hq1_div : (3 * q₁ + (r : ℕ)) / 3 = q₁ := by omega
  have hq2_div : (3 * q₂ + (r : ℕ)) / 3 = q₂ := by omega
  have hrs : 2 - 1 - (3 * q₁ + (r : ℕ)) / 3 = 1 - q₁ := by omega
  have hd1 : (3 * q₁ + (r : ℕ) + 1 -
      heptaDelta (3 * q₁ + (r : ℕ) + 1) (3 * q₂ + (r : ℕ) + 1)) / 3 = q₁ := by
    simpa [hq1_div] using hhi
  have hd2 : (3 * q₂ + (r : ℕ) + 1 -
      heptaDelta (3 * q₁ + (r : ℕ) + 1) (3 * q₂ + (r : ℕ) + 1)) / 3 = q₂ := by
    simpa [hd_sym, hq2_div] using hhj
  have hsig : (3 * 2 -
      heptaSigma (3 * q₁ + (r : ℕ) + 1) (3 * q₂ + (r : ℕ) + 1)) / 3 = 1 - q₁ := by
    simpa [hrs] using hhs
  rw [hd1, hd2, hsig] at hpow
  have hIcc : Finset.Icc 1 (3 * 2 / 6) = {1} := by decide
  rw [hIcc, Finset.sum_singleton, heptaWeight_def, heptaWeight_def] at hpow
  change ((heptaDiag ℝ 6) ^ m) ⟨3 * q₁ + (r : ℕ), by omega⟩
    ⟨3 * q₂ + (r : ℕ), by omega⟩ = _
  rw [hpow]
  norm_num
  ring

/-- `n = 6` diagonal top block (`h_{11} = h_{22} = h_{33}`) from Section 3. -/
theorem heptaDiag_six_pow_diag_top (m : ℕ) (r : Fin 3) :
    ((heptaDiag ℝ 6) ^ m) ⟨r, by omega⟩ ⟨r, by omega⟩ =
      (1 / 6 : ℝ) *
        (heptaEigenvalue 6 1 ^ m * (-1 : ℝ) ^ 1 * (heptaEigenvalue 6 1 ^ 2 - 4) +
          heptaEigenvalue 6 2 ^ (m + 1) * (-1 : ℝ) ^ 2 * (heptaEigenvalue 6 2 ^ 2 - 4)) := by
  have h := heptaDiag_six_pow_block m 0 0 (by omega) (by omega) r
  simp only [mul_zero, zero_add, tsub_zero, Nat.cast_zero, Nat.cast_one,
    Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h
  rw [h]
  ring

/-- `n = 6` upper off-diagonal block (`h_{14} = h_{25} = h_{36}`) from Section 3. -/
theorem heptaDiag_six_pow_off_upper (m : ℕ) (r : Fin 3) :
    ((heptaDiag ℝ 6) ^ m) ⟨r, by omega⟩ ⟨3 + r, by omega⟩ =
      (1 / 6 : ℝ) *
        (heptaEigenvalue 6 1 ^ (m + 1) * (-1 : ℝ) ^ 1 * (heptaEigenvalue 6 1 ^ 2 - 4) +
          heptaEigenvalue 6 2 ^ (m + 2) * (-1 : ℝ) ^ 2 * (heptaEigenvalue 6 2 ^ 2 - 4)) := by
  have h := heptaDiag_six_pow_block m 0 1 (by omega) (by omega) r
  simp only [mul_zero, mul_one, zero_add, tsub_zero, Nat.cast_zero, Nat.cast_one,
    Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h
  rw [h]
  ring

/-- `n = 6` diagonal bottom block (`h_{44} = h_{55} = h_{66}`) from Section 3. -/
theorem heptaDiag_six_pow_diag_bot (m : ℕ) (r : Fin 3) :
    ((heptaDiag ℝ 6) ^ m) ⟨3 + r, by omega⟩ ⟨3 + r, by omega⟩ =
      (1 / 6 : ℝ) *
        (heptaEigenvalue 6 1 ^ (m + 2) * (-1 : ℝ) ^ 1 * (heptaEigenvalue 6 1 ^ 2 - 4) +
          heptaEigenvalue 6 2 ^ (m + 1) * (-1 : ℝ) ^ 2 * (heptaEigenvalue 6 2 ^ 2 - 4)) := by
  have h := heptaDiag_six_pow_block m 1 1 (by omega) (by omega) r
  simp only [mul_one, tsub_self, Nat.cast_zero, Nat.cast_one,
    Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h
  rw [h]
  ring

/-- `n = 6` lower off-diagonal block (`h_{41} = h_{52} = h_{63}`) from Section 3. -/
theorem heptaDiag_six_pow_off_lower (m : ℕ) (r : Fin 3) :
    ((heptaDiag ℝ 6) ^ m) ⟨3 + r, by omega⟩ ⟨r, by omega⟩ =
      (1 / 6 : ℝ) *
        (heptaEigenvalue 6 1 ^ (m + 1) * (-1 : ℝ) ^ 1 * (heptaEigenvalue 6 1 ^ 2 - 4) +
          heptaEigenvalue 6 2 ^ m * (-1 : ℝ) ^ 2 * (heptaEigenvalue 6 2 ^ 2 - 4)) := by
  have h := heptaDiag_six_pow_block m 1 0 (by omega) (by omega) r
  simp only [mul_zero, mul_one, zero_add, tsub_self, Nat.cast_zero, Nat.cast_one,
    Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h
  rw [h]
  ring

/-- Off-block entries of `(H_6)^m` vanish whenever `i ≢ j (mod 3)`. -/
theorem heptaDiag_six_pow_off_block (m : ℕ) {i j : Fin 6}
    (hij : (i : ℕ) % 3 ≠ (j : ℕ) % 3) : ((heptaDiag ℝ 6) ^ m) i j = 0 := by
  have h := heptaDiag_pow_apply 2 m i j
  simp only [hij, ↓reduceIte] at h
  exact h

/-! ### 2. Numerical Example `n = 9` -/

/-- First eigenvalue `λ₁ = √2` of `H_9`. -/
theorem heptaEigenvalue_nine_one : heptaEigenvalue 9 1 = Real.sqrt 2 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((1 : ℕ) : ℝ) * Real.pi / (((9 : ℕ) : ℝ) + 3) = Real.pi / 4 := by
    push_cast; ring
  rw [h, Real.cos_pi_div_four]
  ring

/-- Second eigenvalue `λ₂ = 0` of `H_9`. -/
theorem heptaEigenvalue_nine_two : heptaEigenvalue 9 2 = 0 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((2 : ℕ) : ℝ) * Real.pi / (((9 : ℕ) : ℝ) + 3) = Real.pi / 2 := by
    push_cast; ring
  rw [h, Real.cos_pi_div_two]
  norm_num

/-- Third eigenvalue `λ₃ = -√2` of `H_9`. -/
theorem heptaEigenvalue_nine_three : heptaEigenvalue 9 3 = -Real.sqrt 2 := by
  rw [heptaEigenvalue_def]
  have h : 3 * ((3 : ℕ) : ℝ) * Real.pi / (((9 : ℕ) : ℝ) + 3) = Real.pi - Real.pi / 4 := by
    push_cast; ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

private lemma heptaDiag_nine_pow_block {m : ℕ} (hm : 1 ≤ m) (q₁ q₂ : ℕ)
    (hq₁ : q₁ < 3) (hq₂ : q₂ < 3) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨3 * q₁ + (r : ℕ), by omega⟩ ⟨3 * q₂ + (r : ℕ), by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ m *
              (Polynomial.Chebyshev.U ℝ (q₁ : ℤ)).eval (heptaEigenvalue 9 1 / 2) *
              (Polynomial.Chebyshev.U ℝ (q₂ : ℤ)).eval (heptaEigenvalue 9 1 / 2) +
            heptaEigenvalue 9 3 ^ m *
              (Polynomial.Chebyshev.U ℝ (q₁ : ℤ)).eval (heptaEigenvalue 9 3 / 2) *
              (Polynomial.Chebyshev.U ℝ (q₂ : ℤ)).eval (heptaEigenvalue 9 3 / 2)) *
          (-1 : ℝ) ^ 2 * heptaEigenvalue 9 3 ^ 2) := by
  have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
  have hpow := heptaDiag_pow_apply_odd hodd m ⟨3 * q₁ + (r : ℕ), by omega⟩
    ⟨3 * q₂ + (r : ℕ), by omega⟩
  have hm_mod : (3 * q₁ + (r : ℕ)) % 3 = (3 * q₂ + (r : ℕ)) % 3 := by omega
  simp only [hm_mod, ↓reduceIte, heptaPowSumOdd_def] at hpow
  have hhi := (heptaDelta_sub_div_three (M := 3) ⟨3 * q₁ + (r : ℕ), by omega⟩
    ⟨3 * q₂ + (r : ℕ), by omega⟩ hm_mod).1
  have hhj := (heptaDelta_sub_div_three (M := 3) ⟨3 * q₂ + (r : ℕ), by omega⟩
    ⟨3 * q₁ + (r : ℕ), by omega⟩ hm_mod.symm).1
  have hd_sym : heptaDelta (3 * q₂ + (r : ℕ) + 1) (3 * q₁ + (r : ℕ) + 1) =
      heptaDelta (3 * q₁ + (r : ℕ) + 1) (3 * q₂ + (r : ℕ) + 1) := by
    simp only [heptaDelta_def, add_comm]
  have hq1_div : (3 * q₁ + (r : ℕ)) / 3 = q₁ := by omega
  have hq2_div : (3 * q₂ + (r : ℕ)) / 3 = q₂ := by omega
  have hd1 : (3 * q₁ + (r : ℕ) + 1 -
      heptaDelta (3 * q₁ + (r : ℕ) + 1) (3 * q₂ + (r : ℕ) + 1)) / 3 = q₁ := by
    simpa [hq1_div] using hhi
  have hd2 : (3 * q₂ + (r : ℕ) + 1 -
      heptaDelta (3 * q₁ + (r : ℕ) + 1) (3 * q₂ + (r : ℕ) + 1)) / 3 = q₂ := by
    simpa [hd_sym, hq2_div] using hhj
  have hIcc : Finset.Icc 1 ((3 * 3 - 3) / 6) = {1} := by decide
  rw [hd1, hd2, hIcc, Finset.sum_singleton] at hpow
  have hw1 : heptaWeightOdd 3 1 = (1 / 8 : ℝ) * (-1 : ℝ) ^ 2 * heptaEigenvalue 9 3 ^ 2 := by
    rw [heptaWeightOdd_def]
    norm_num
    ring
  have hw3 : heptaWeightOdd 3 3 = (1 / 8 : ℝ) * (-1 : ℝ) ^ 2 * heptaEigenvalue 9 3 ^ 2 := by
    rw [heptaWeightOdd_def]
    norm_num
    ring
  have h2_zero : heptaEigenvalue (3 * 3) 2 ^ m = 0 := by
    have hlam2 : heptaEigenvalue (3 * 3) 2 = 0 := heptaEigenvalue_nine_two
    rw [hlam2, zero_pow (by omega)]
  have htail : 3 * 3 / 3 = 3 := by decide
  rw [htail, hw1, hw3, h2_zero] at hpow
  change ((heptaDiag ℝ 9) ^ m) ⟨3 * q₁ + (r : ℕ), by omega⟩
    ⟨3 * q₂ + (r : ℕ), by omega⟩ = _
  rw [hpow]
  norm_num
  ring

private lemma chebyshevU_two_eval_div_two (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ 2).eval (x / 2) = x ^ 2 - 1 := by
  rw [Polynomial.Chebyshev.U_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- `n = 9` block `(0, 0)` (`a_{11} = a_{22} = a_{33}`) from Section 3 (`1 ≤ m`). -/
theorem heptaDiag_nine_pow_zero_zero {m : ℕ} (hm : 1 ≤ m) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨r, by omega⟩ ⟨r, by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ m + heptaEigenvalue 9 3 ^ m) * (-1 : ℝ) ^ 2 *
            heptaEigenvalue 9 3 ^ 2 +
          4 * heptaEigenvalue 9 2 ^ m * (-1 : ℝ) ^ 2 * (heptaEigenvalue 9 2 ^ 2 - 1)) := by
  have h := heptaDiag_nine_pow_block hm 0 0 (by omega) (by omega) r
  simp only [mul_zero, zero_add, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
    Polynomial.eval_one, mul_one] at h
  rw [h, heptaEigenvalue_nine_two, zero_pow (by omega)]
  ring

/-- `n = 9` block `(0, 1)` (`a_{14} = a_{25} = a_{36}`) from Section 3 (`1 ≤ m`). -/
theorem heptaDiag_nine_pow_zero_one {m : ℕ} (hm : 1 ≤ m) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨r, by omega⟩ ⟨3 + r, by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ (m + 1) + heptaEigenvalue 9 3 ^ (m + 1)) * (-1 : ℝ) ^ 2 *
            heptaEigenvalue 9 3 ^ 2 +
          4 * heptaEigenvalue 9 2 ^ m * (-1 : ℝ) ^ 2 *
            (heptaEigenvalue 9 2 ^ 3 - heptaEigenvalue 9 2)) := by
  have h := heptaDiag_nine_pow_block hm 0 1 (by omega) (by omega) r
  simp only [mul_zero, mul_one, zero_add, Nat.cast_zero, Nat.cast_one,
    Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h
  rw [h, heptaEigenvalue_nine_two, zero_pow (by omega)]
  ring

/-- `n = 9` block `(0, 2)` (`a_{17} = a_{28} = a_{39}`) from Section 3 (`1 ≤ m`). -/
theorem heptaDiag_nine_pow_zero_two {m : ℕ} (hm : 1 ≤ m) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨r, by omega⟩ ⟨6 + r, by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ m * (heptaEigenvalue 9 1 ^ 2 - 1) +
              heptaEigenvalue 9 3 ^ m * (heptaEigenvalue 9 3 ^ 2 - 1)) * (-1 : ℝ) ^ 2 *
            heptaEigenvalue 9 3 ^ 2 +
          4 * heptaEigenvalue 9 2 ^ m * (-1 : ℝ) ^ 2 * (heptaEigenvalue 9 2 ^ 2 - 1) ^ 2) := by
  have h := heptaDiag_nine_pow_block hm 0 2 (by omega) (by omega) r
  simp only [mul_zero, zero_add, Nat.reduceMul, Nat.cast_zero, Nat.cast_ofNat,
    Polynomial.Chebyshev.U_zero, Polynomial.eval_one, chebyshevU_two_eval_div_two] at h
  rw [h, heptaEigenvalue_nine_two, zero_pow (by omega)]
  ring

/-- `n = 9` block `(1, 0)` (`a_{41} = a_{52} = a_{63}`) from Section 3 (`1 ≤ m`). -/
theorem heptaDiag_nine_pow_one_zero {m : ℕ} (hm : 1 ≤ m) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨3 + r, by omega⟩ ⟨r, by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ (m + 1) + heptaEigenvalue 9 3 ^ (m + 1)) * (-1 : ℝ) ^ 2 *
            heptaEigenvalue 9 3 ^ 2 +
          4 * heptaEigenvalue 9 2 ^ (m + 1) * (-1 : ℝ) ^ 2) := by
  have h := heptaDiag_nine_pow_block hm 1 0 (by omega) (by omega) r
  simp only [mul_zero, mul_one, zero_add, Nat.cast_zero, Nat.cast_one,
    Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at h
  rw [h, heptaEigenvalue_nine_two, zero_pow (by omega)]
  ring

/-- `n = 9` block `(1, 1)` (`a_{44} = a_{55} = a_{66}`) from Section 3 (`1 ≤ m`). -/
theorem heptaDiag_nine_pow_one_one {m : ℕ} (hm : 1 ≤ m) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨3 + r, by omega⟩ ⟨3 + r, by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ (m + 2) + heptaEigenvalue 9 3 ^ (m + 2)) * (-1 : ℝ) ^ 2 *
            heptaEigenvalue 9 3 ^ 2 +
          4 * heptaEigenvalue 9 2 ^ (m + 2) * (-1 : ℝ) ^ 2) := by
  have h := heptaDiag_nine_pow_block hm 1 1 (by omega) (by omega) r
  simp only [mul_one, Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X] at h
  rw [h, heptaEigenvalue_nine_two, zero_pow (by omega)]
  ring

/-- `n = 9` block `(1, 2)` (`a_{47} = a_{58} = a_{69}`) from Section 3 (`1 ≤ m`). -/
theorem heptaDiag_nine_pow_one_two {m : ℕ} (hm : 1 ≤ m) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨3 + r, by omega⟩ ⟨6 + r, by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ m * (heptaEigenvalue 9 1 ^ 3 - heptaEigenvalue 9 1) +
              heptaEigenvalue 9 3 ^ m * (heptaEigenvalue 9 3 ^ 3 - heptaEigenvalue 9 3)) *
            (-1 : ℝ) ^ 2 * heptaEigenvalue 9 3 ^ 2 +
          4 * heptaEigenvalue 9 2 ^ m * (heptaEigenvalue 9 2 ^ 3 - heptaEigenvalue 9 2)) := by
  have h := heptaDiag_nine_pow_block hm 1 2 (by omega) (by omega) r
  simp only [mul_one, Nat.reduceMul, Nat.cast_one, Nat.cast_ofNat,
    Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    chebyshevU_two_eval_div_two] at h
  rw [h, heptaEigenvalue_nine_two, zero_pow (by omega)]
  ring

/-- `n = 9` block `(2, 0)` (`a_{71} = a_{82} = a_{93}`) from Section 3 (`1 ≤ m`). -/
theorem heptaDiag_nine_pow_two_zero {m : ℕ} (hm : 1 ≤ m) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨6 + r, by omega⟩ ⟨r, by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ m * (heptaEigenvalue 9 1 ^ 2 - 1) +
              heptaEigenvalue 9 3 ^ m * (heptaEigenvalue 9 3 ^ 2 - 1)) * (-1 : ℝ) ^ 2 *
            heptaEigenvalue 9 3 ^ 2 +
          4 * heptaEigenvalue 9 2 ^ m * (-1 : ℝ) ^ 2) := by
  have h := heptaDiag_nine_pow_block hm 2 0 (by omega) (by omega) r
  simp only [mul_zero, zero_add, Nat.reduceMul, Nat.cast_zero, Nat.cast_ofNat,
    Polynomial.Chebyshev.U_zero, Polynomial.eval_one, chebyshevU_two_eval_div_two] at h
  rw [h, heptaEigenvalue_nine_two, zero_pow (by omega)]
  ring

/-- `n = 9` block `(2, 1)` (`a_{74} = a_{85} = a_{96}`) from Section 3 (`1 ≤ m`). -/
theorem heptaDiag_nine_pow_two_one {m : ℕ} (hm : 1 ≤ m) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨6 + r, by omega⟩ ⟨3 + r, by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ m * (heptaEigenvalue 9 1 ^ 3 - heptaEigenvalue 9 1) +
              heptaEigenvalue 9 3 ^ m * (heptaEigenvalue 9 3 ^ 3 - heptaEigenvalue 9 3)) *
            (-1 : ℝ) ^ 2 * heptaEigenvalue 9 3 ^ 2 +
          4 * heptaEigenvalue 9 2 ^ (m + 1) * (-1 : ℝ) ^ 2) := by
  have h := heptaDiag_nine_pow_block hm 2 1 (by omega) (by omega) r
  simp only [mul_one, Nat.reduceMul, Nat.cast_one, Nat.cast_ofNat,
    Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    chebyshevU_two_eval_div_two] at h
  rw [h, heptaEigenvalue_nine_two, zero_pow (by omega)]
  ring

/-- `n = 9` block `(2, 2)` (`a_{77} = a_{88} = a_{99}`) from Section 3 (`1 ≤ m`). -/
theorem heptaDiag_nine_pow_two_two {m : ℕ} (hm : 1 ≤ m) (r : Fin 3) :
    ((heptaDiag ℝ 9) ^ m) ⟨6 + r, by omega⟩ ⟨6 + r, by omega⟩ =
      (1 / 8 : ℝ) *
        ((heptaEigenvalue 9 1 ^ m * (heptaEigenvalue 9 1 ^ 2 - 1) ^ 2 +
              heptaEigenvalue 9 3 ^ m * (heptaEigenvalue 9 3 ^ 2 - 1) ^ 2) * (-1 : ℝ) ^ 2 *
            heptaEigenvalue 9 3 ^ 2 +
          4 * heptaEigenvalue 9 2 ^ m * (-1 : ℝ) ^ 2 * (heptaEigenvalue 9 2 ^ 2 - 1)) := by
  have h := heptaDiag_nine_pow_block hm 2 2 (by omega) (by omega) r
  simp only [Nat.reduceMul, Nat.cast_ofNat, chebyshevU_two_eval_div_two] at h
  rw [h, heptaEigenvalue_nine_two, zero_pow (by omega)]
  ring

/-- Off-block entries of `(H_9)^m` vanish whenever `i ≢ j (mod 3)`. -/
theorem heptaDiag_nine_pow_off_block (m : ℕ) {i j : Fin 9}
    (hij : (i : ℕ) % 3 ≠ (j : ℕ) % 3) : ((heptaDiag ℝ 9) ^ m) i j = 0 := by
  have h := heptaDiag_pow_apply 3 m i j
  simp only [hij, ↓reduceIte] at h
  exact h

end Papers.arxiv_1312_5238
