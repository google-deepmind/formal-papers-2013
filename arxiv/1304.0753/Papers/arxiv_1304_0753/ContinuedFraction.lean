module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacopo D'Aurizio, "A generalization of the Shafer-Fink inequality", arXiv:1304.0753v1 (April 2013;
manuscript dated 02-03-2013), https://arxiv.org/abs/1304.0753. Original paper copyright (c) 2013
Jacopo D'Aurizio, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Continued Fraction Approximants for $\arctan$ and Uniform Error Bounds

Formalization of the continued fraction approximants $K_n(x)$ to $\arctan x$ and their uniform
error bounds from `main.tex` (lines 244–255, `arXiv:1304.0753`).

## Main declarations

- **Continued fraction approximants and continuants**:
  - `Papers.arxiv_1304_0753.arctanCfTail`, `Papers.arxiv_1304_0753.arctanCf` ($K_n(x)$),
    `Papers.arxiv_1304_0753.arctanCfNum` ($A_m(x)$),
    `Papers.arxiv_1304_0753.arctanCfDen` ($B_m(x)$).
  - `Papers.arxiv_1304_0753.arctanCf_one`, `Papers.arxiv_1304_0753.arctanCf_two_cf`,
    `Papers.arxiv_1304_0753.arctanCf_two`, `Papers.arxiv_1304_0753.arctanCf_three_cf`,
    `Papers.arxiv_1304_0753.arctanCf_three`, `Papers.arxiv_1304_0753.arctanCf_eq_div`,
    `Papers.arxiv_1304_0753.prod_odd_le_arctanCfDen`.
- **Exact integral remainder and recurrence**:
  - `Papers.arxiv_1304_0753.arctanRemInt` ($J_m(x)$), `Papers.arxiv_1304_0753.arctanRem` ($R_m(x)$).
  - `Papers.arxiv_1304_0753.arctanRem_succ_succ`, `Papers.arxiv_1304_0753.arctanRem_recurrence`,
    `Papers.arxiv_1304_0753.arctanCfDen_mul_arctan_sub_arctanCfNum`.
- **Uniform error bounds and convergence on $[-1, 1]$, $[0, 1]$, and $\mathbb{R}$**:
  - `Papers.arxiv_1304_0753.abs_arctan_sub_arctanCf_le_of_abs_le_one`,
    `Papers.arxiv_1304_0753.abs_arctan_sub_arctanCf_le`, `Papers.arxiv_1304_0753.tendsto_arctanCf`.
  - `Papers.arxiv_1304_0753.arctan_eq_two_mul_arctan_halfAngle`,
    `Papers.arxiv_1304_0753.abs_arctan_sub_two_mul_arctanCf_halfAngle_le`,
    `Papers.arxiv_1304_0753.exists_not_abs_arctan_sub_arctanCf_halfAngle_le`.

## Source correspondence

- `main.tex`, lines 244–255 (`arXiv:1304.0753v1`, April 2013; manuscript dated `02-03-2013`).
  The lifted uniform bound (`abs_arctan_sub_two_mul_arctanCf_halfAngle_le`) includes the
  half-angle factor of $2$; see `README.md` (`## Formalization Notes`) for details and the
  counterexample `exists_not_abs_arctan_sub_arctanCf_halfAngle_le`.
-/

public section

namespace Papers.arxiv_1304_0753

open MeasureTheory
open scoped BigOperators

/-! ### Continued fraction approximants and continuants -/

/-- Tail denominator of the continued fraction for `Real.arctan`, starting from partial
denominator `2 * k + 1` with `r` remaining continued fraction steps. -/
@[expose] noncomputable def arctanCfTail (k : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 2 * (k : ℝ) + 1
  | r + 1, x =>
      2 * (k : ℝ) + 1 + ((k : ℝ) + 1) ^ 2 * x ^ 2 / arctanCfTail (k + 1) r x

/-- Definitional unfolding of `arctanCfTail`. -/
theorem arctanCfTail_def (k r : ℕ) (x : ℝ) :
    arctanCfTail k r x =
      match r with
      | 0 => 2 * (k : ℝ) + 1
      | r' + 1 =>
          2 * (k : ℝ) + 1 + ((k : ℝ) + 1) ^ 2 * x ^ 2 / arctanCfTail (k + 1) r' x := by
  cases r <;> rfl

@[simp, grind =]
theorem arctanCfTail_zero (k : ℕ) (x : ℝ) : arctanCfTail k 0 x = 2 * (k : ℝ) + 1 := rfl

@[simp, grind =]
theorem arctanCfTail_succ (k r : ℕ) (x : ℝ) :
    arctanCfTail k (r + 1) x =
      2 * (k : ℝ) + 1 + ((k : ℝ) + 1) ^ 2 * x ^ 2 / arctanCfTail (k + 1) r x := rfl

/-- Lower bound `2 * k + 1 ≤ arctanCfTail k r x`. -/
theorem le_arctanCfTail (k r : ℕ) (x : ℝ) : 2 * (k : ℝ) + 1 ≤ arctanCfTail k r x := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
      rw [arctanCfTail_succ]
      have hpos : 0 < arctanCfTail (k + 1) r x := by
        linarith [ih (k + 1), Nat.cast_nonneg (α := ℝ) (k + 1)]
      linarith [show 0 ≤ ((k : ℝ) + 1) ^ 2 * x ^ 2 / arctanCfTail (k + 1) r x by positivity]

/-- Strict positivity of `arctanCfTail k r x`. -/
theorem arctanCfTail_pos (k r : ℕ) (x : ℝ) : 0 < arctanCfTail k r x := by
  linarith [le_arctanCfTail k r x, Nat.cast_nonneg (α := ℝ) k]

/-- The `n`-th continued fraction approximant `K_n(x)` to `Real.arctan x`. -/
@[expose] noncomputable def arctanCf (n : ℕ) (x : ℝ) : ℝ :=
  x / arctanCfTail 0 n x

/-- Definitional unfolding of `arctanCf`. -/
theorem arctanCf_def (n : ℕ) (x : ℝ) : arctanCf n x = x / arctanCfTail 0 n x := rfl

@[simp, grind =]
theorem arctanCf_zero (x : ℝ) : arctanCf 0 x = x := by
  simp [arctanCf_def]

/-- Explicit evaluation of `K_1(x)` as `x / (1 + x ^ 2 / 3)`. -/
theorem arctanCf_one (x : ℝ) : arctanCf 1 x = x / (1 + x ^ 2 / 3) := by
  simp [arctanCf_def]; norm_num

/-- Explicit nested continued fraction evaluation of `K_2(x)`. -/
theorem arctanCf_two_cf (x : ℝ) :
    arctanCf 2 x = x / (1 + x ^ 2 / (3 + 4 * x ^ 2 / 5)) := by
  simp [arctanCf_def]; norm_num

/-- Explicit nested continued fraction evaluation of `K_3(x)`. -/
theorem arctanCf_three_cf (x : ℝ) :
    arctanCf 3 x = x / (1 + x ^ 2 / (3 + 4 * x ^ 2 / (5 + 9 * x ^ 2 / 7))) := by
  simp [arctanCf_def]; norm_num

/-- Continuant numerators `A_m(x)` satisfying `A_0 = 0`, `A_1 = x`, and
`A_{m+2} = (2m + 3) A_{m+1} + (m + 1)^2 x^2 A_m`. -/
@[expose] noncomputable def arctanCfNum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => x
  | m + 2, x =>
      (2 * (m : ℝ) + 3) * arctanCfNum (m + 1) x +
        ((m : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfNum m x

/-- Definitional unfolding of `arctanCfNum`. -/
theorem arctanCfNum_def (m : ℕ) (x : ℝ) :
    arctanCfNum m x =
      match m with
      | 0 => 0
      | 1 => x
      | k + 2 =>
          (2 * (k : ℝ) + 3) * arctanCfNum (k + 1) x +
            ((k : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfNum k x := by
  cases m with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem arctanCfNum_zero (x : ℝ) : arctanCfNum 0 x = 0 := rfl

@[simp, grind =]
theorem arctanCfNum_one (x : ℝ) : arctanCfNum 1 x = x := rfl

/-- Two-step recurrence for `arctanCfNum`. -/
@[grind =]
theorem arctanCfNum_succ_succ (m : ℕ) (x : ℝ) :
    arctanCfNum (m + 2) x =
      (2 * (m : ℝ) + 3) * arctanCfNum (m + 1) x +
        ((m : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfNum m x := rfl

/-- Continuant denominators `B_m(x)` satisfying `B_0 = 1`, `B_1 = 1`, and
`B_{m+2} = (2m + 3) B_{m+1} + (m + 1)^2 x^2 B_m`. -/
@[expose] noncomputable def arctanCfDen : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | m + 2, x =>
      (2 * (m : ℝ) + 3) * arctanCfDen (m + 1) x +
        ((m : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfDen m x

/-- Definitional unfolding of `arctanCfDen`. -/
theorem arctanCfDen_def (m : ℕ) (x : ℝ) :
    arctanCfDen m x =
      match m with
      | 0 => 1
      | 1 => 1
      | k + 2 =>
          (2 * (k : ℝ) + 3) * arctanCfDen (k + 1) x +
            ((k : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfDen k x := by
  cases m with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem arctanCfDen_zero (x : ℝ) : arctanCfDen 0 x = 1 := rfl

@[simp, grind =]
theorem arctanCfDen_one (x : ℝ) : arctanCfDen 1 x = 1 := rfl

/-- Two-step recurrence for `arctanCfDen`. -/
@[grind =]
theorem arctanCfDen_succ_succ (m : ℕ) (x : ℝ) :
    arctanCfDen (m + 2) x =
      (2 * (m : ℝ) + 3) * arctanCfDen (m + 1) x +
        ((m : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfDen m x := rfl

private lemma arctanCfDen_nonneg (m : ℕ) (x : ℝ) : 0 ≤ arctanCfDen m x := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ihk0 ihk1 =>
      rw [arctanCfDen_succ_succ]
      exact add_nonneg (mul_nonneg (by positivity) ihk1) (mul_nonneg (by positivity) ihk0)

/-- Lower bound `∏ k ∈ Finset.range m, (2 * k + 1) ≤ arctanCfDen m x` (the odd double factorial
bound `B_{n+1}(x) ≥ (2n+1)!!`). -/
theorem prod_odd_le_arctanCfDen (m : ℕ) (x : ℝ) :
    ∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) ≤ arctanCfDen m x := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m _ ih1 =>
      have hden_nonneg : 0 ≤ arctanCfDen m x := arctanCfDen_nonneg m x
      rw [Finset.prod_range_succ, mul_comm _ (2 * ((m + 1 : ℕ) : ℝ) + 1), arctanCfDen_succ_succ]
      have hcast : 2 * ((m + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      have h1 : (2 * (m : ℝ) + 3) * ∏ k ∈ Finset.range (m + 1), (2 * (k : ℝ) + 1) ≤
          (2 * (m : ℝ) + 3) * arctanCfDen (m + 1) x :=
        mul_le_mul_of_nonneg_left ih1 (by positivity)
      linarith [show 0 ≤ ((m : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfDen m x by positivity]

/-- Strict positivity of `arctanCfDen m x`. -/
theorem arctanCfDen_pos (m : ℕ) (x : ℝ) : 0 < arctanCfDen m x :=
  lt_of_lt_of_le (Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    (prod_odd_le_arctanCfDen m x)

private noncomputable def cfWithTail (k : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, _, t => t
  | r + 1, x, t => 2 * (k : ℝ) + 1 + ((k : ℝ) + 1) ^ 2 * x ^ 2 / cfWithTail (k + 1) r x t

private lemma cfWithTail_eq_arctanCfTail (k r : ℕ) (x : ℝ) :
    cfWithTail k r x (2 * ((k + r : ℕ) : ℝ) + 1) = arctanCfTail k r x := by
  induction r generalizing k with
  | zero => simp [cfWithTail]
  | succ r ih =>
      simp only [cfWithTail, arctanCfTail_succ]
      have hkr : k + (r + 1) = k + 1 + r := by omega
      rw [hkr, ih (k + 1)]

private lemma cfWithTail_succ_right (k r : ℕ) (x t : ℝ) :
    cfWithTail k (r + 1) x t =
      cfWithTail k r x
        (2 * ((k + r : ℕ) : ℝ) + 1 + ((k + r : ℕ) + 1 : ℝ) ^ 2 * x ^ 2 / t) := by
  induction r generalizing k with
  | zero => simp [cfWithTail]
  | succ r ih =>
      conv_lhs => rw [cfWithTail]
      conv_rhs => rw [cfWithTail]
      have hkr : k + (r + 1) = k + 1 + r := by omega
      rw [hkr, ih (k + 1)]

private lemma div_cfWithTail_succ (m : ℕ) (x t : ℝ) (ht : 0 < t) :
    x / cfWithTail 0 (m + 1) x t =
      (t * arctanCfNum (m + 1) x + ((m : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfNum m x) /
        (t * arctanCfDen (m + 1) x + ((m : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfDen m x) := by
  induction m generalizing t with
  | zero =>
      simp only [cfWithTail, Nat.cast_zero, mul_zero, zero_add, arctanCfNum_one,
        arctanCfNum_zero, arctanCfDen_one, arctanCfDen_zero]
      field_simp [ht.ne']
      ring
  | succ m ih =>
      rw [cfWithTail_succ_right 0 (m + 1) x t]
      set t' : ℝ :=
        2 * ((0 + (m + 1) : ℕ) : ℝ) + 1 + ((0 + (m + 1) : ℕ) + 1 : ℝ) ^ 2 * x ^ 2 / t
      have ht' : 0 < t' := by
        dsimp [t']
        positivity
      rw [ih t' ht']
      have hden1 :
          0 < t' * arctanCfDen (m + 1) x + ((m : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfDen m x := by
        have hdp1 := arctanCfDen_pos (m + 1) x
        have hdp0 := arctanCfDen_pos m x
        positivity
      have hden2 :
          0 < t * arctanCfDen (m + 2) x +
            (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * x ^ 2 * arctanCfDen (m + 1) x := by
        have hdp2 := arctanCfDen_pos (m + 2) x
        have hdp1 := arctanCfDen_pos (m + 1) x
        positivity
      rw [show m + 1 + 1 = m + 2 by omega, div_eq_div_iff hden1.ne' hden2.ne']
      have ht'_eq : t' = 2 * (m : ℝ) + 3 + ((m : ℝ) + 2) ^ 2 * x ^ 2 / t := by
        dsimp [t']; push_cast; ring
      rw [ht'_eq, arctanCfNum_succ_succ, arctanCfDen_succ_succ]
      push_cast; field_simp [ht.ne']; ring

/-- Equivalence between the continued fraction approximant `K_n(x)` and the ratio of
continuants `A_{n+1}(x) / B_{n+1}(x)`. -/
theorem arctanCf_eq_div (n : ℕ) (x : ℝ) :
    arctanCf n x = arctanCfNum (n + 1) x / arctanCfDen (n + 1) x := by
  cases n with
  | zero => simp
  | succ n =>
      rw [arctanCf_def, ← cfWithTail_eq_arctanCfTail 0 (n + 1) x]
      have hpos : 0 < 2 * ((0 + (n + 1) : ℕ) : ℝ) + 1 := by positivity
      rw [div_cfWithTail_succ n x _ hpos, arctanCfNum_succ_succ, arctanCfDen_succ_succ]
      have hcast : 2 * ((0 + (n + 1) : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 3 := by push_cast; ring
      rw [hcast]

/-- Explicit rational evaluation of `K_2(x)` as `x * (15 + 4 * x ^ 2) / (15 + 9 * x ^ 2)`. -/
theorem arctanCf_two (x : ℝ) :
    arctanCf 2 x = x * (15 + 4 * x ^ 2) / (15 + 9 * x ^ 2) := by
  rw [arctanCf_eq_div]
  simp only [arctanCfNum_succ_succ, arctanCfDen_succ_succ, arctanCfNum_one, arctanCfNum_zero,
    arctanCfDen_one, arctanCfDen_zero]
  norm_num; ring_nf

/-- Explicit rational evaluation of `K_3(x)` as
`5 * x * (21 + 11 * x ^ 2) / (105 + 90 * x ^ 2 + 9 * x ^ 4)`. -/
theorem arctanCf_three (x : ℝ) :
    arctanCf 3 x = 5 * x * (21 + 11 * x ^ 2) / (105 + 90 * x ^ 2 + 9 * x ^ 4) := by
  rw [arctanCf_eq_div]
  simp only [arctanCfNum_succ_succ, arctanCfDen_succ_succ, arctanCfNum_one, arctanCfNum_zero,
    arctanCfDen_one, arctanCfDen_zero]
  norm_num; ring_nf

/-! ### Integral remainder and recurrence via integration by parts -/

/-- Auxiliary complex integral `J_m(x) = ∫ t in (-1)..1, (1 - t^2)^m / (1 - i x t)^{m+1}`. -/
@[expose] noncomputable def arctanRemInt (m : ℕ) (x : ℝ) : ℂ :=
  ∫ t in (-1 : ℝ)..1,
    (((1 - t ^ 2 : ℝ) : ℂ) ^ m) / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 1)

/-- Definitional unfolding of `arctanRemInt`. -/
theorem arctanRemInt_def (m : ℕ) (x : ℝ) :
    arctanRemInt m x =
      ∫ t in (-1 : ℝ)..1,
        (((1 - t ^ 2 : ℝ) : ℂ) ^ m) / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 1) := rfl

/-- Complex remainder `R_m(x) = (m! * (-x^2)^m / 2^{m+1}) * J_m(x)`. -/
@[expose] noncomputable def arctanRem (m : ℕ) (x : ℝ) : ℂ :=
  ((Nat.factorial m : ℂ) * (-(x : ℂ) ^ 2) ^ m / (2 : ℂ) ^ (m + 1)) * arctanRemInt m x

/-- Definitional unfolding of `arctanRem`. -/
theorem arctanRem_def (m : ℕ) (x : ℝ) :
    arctanRem m x =
      ((Nat.factorial m : ℂ) * (-(x : ℂ) ^ 2) ^ m / (2 : ℂ) ^ (m + 1)) *
        arctanRemInt m x := rfl

private lemma one_le_norm_denom (x t : ℝ) :
    (1 : ℝ) ≤ ‖1 - Complex.I * (x : ℂ) * (t : ℂ)‖ := by
  have hre : (1 - Complex.I * (x : ℂ) * (t : ℂ)).re = 1 := by simp
  simpa [hre] using Complex.abs_re_le_norm (1 - Complex.I * (x : ℂ) * (t : ℂ))

private lemma denom_ne_zero (x t : ℝ) : 1 - Complex.I * (x : ℂ) * (t : ℂ) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (one_le_norm_denom x t))

private lemma hasDerivAt_denom (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - Complex.I * (x : ℂ) * (s : ℂ)) (-Complex.I * (x : ℂ)) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hmul : HasDerivAt (fun s : ℝ ↦ Complex.I * (x : ℂ) * (s : ℂ)) (Complex.I * (x : ℂ)) t := by
    convert ht.const_mul (Complex.I * (x : ℂ)) using 1; simp
  convert hmul.const_sub (1 : ℂ) using 1; simp

private lemma hasDerivAt_inv_denom_pow {x : ℝ} (hx : x ≠ 0) (k : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ((k + 1 : ℂ) * Complex.I * (x : ℂ))⁻¹ *
        ((1 - Complex.I * (x : ℂ) * (s : ℂ)) ^ (k + 1))⁻¹)
      (1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (k + 2)) t := by
  have hpow : HasDerivAt (fun s : ℝ ↦ (1 - Complex.I * (x : ℂ) * (s : ℂ)) ^ (k + 1))
      ((k + 1 : ℂ) * (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ k * (-Complex.I * (x : ℂ))) t := by
    convert (hasDerivAt_denom x t).fun_pow (k + 1) using 1; simp [Nat.cast_add_one]
  have hne : (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (k + 1) ≠ 0 :=
    pow_ne_zero _ (denom_ne_zero x t)
  have hinv := (hpow.inv hne).const_mul ((k + 1 : ℂ) * Complex.I * (x : ℂ))⁻¹
  have hkx : (k + 1 : ℂ) * Complex.I * (x : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hx)
  refine hinv.congr_deriv ?_
  have hd : 1 - Complex.I * (x : ℂ) * (t : ℂ) ≠ 0 := denom_ne_zero x t
  have hdk : (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ k ≠ 0 := pow_ne_zero k hd
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [pow_succ _ k, pow_add _ k 2]; field_simp [hkx, hd, hdk, hxC]

private lemma hasDerivAt_one_sub_sq_pow (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ) ^ 2) ^ (m + 1))
      ((m + 1 : ℂ) * (1 - (t : ℂ) ^ 2) ^ m * (-2 * (t : ℂ))) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hs : HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) ^ 2) (-2 * (t : ℂ)) t := by
    convert (ht.fun_pow 2).const_sub (1 : ℂ) using 1; simp [mul_comm]
  convert hs.fun_pow (m + 1) using 1; simp [Nat.cast_add_one]

private lemma intervalIntegrable_cf_term (m k : ℕ) (x : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ (((1 - t ^ 2 : ℝ) : ℂ) ^ m) /
        (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ k) volume (-1) 1 :=
  (Continuous.div (by fun_prop) (by fun_prop)
    (fun t ↦ pow_ne_zero _ (denom_ne_zero x t))).intervalIntegrable (-1) 1

/-- Base relation `x * (arctanRem 0 x).re = Real.arctan x`. -/
theorem arctanRem_zero_mul_re (x : ℝ) : x * (arctanRem 0 x).re = Real.arctan x := by
  by_cases hx : x = 0
  · subst hx; simp
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ 1 / (1 - Complex.I * (x : ℂ) * (t : ℂ))) volume (-1) 1 := by
    simpa using intervalIntegrable_cf_term 0 1 x
  have hre_int : (arctanRemInt 0 x).re = ∫ t in (-1 : ℝ)..1, 1 / (1 + (t * x) ^ 2) := by
    rw [arctanRemInt_def]
    simp only [pow_zero, zero_add, pow_one]
    rw [← RCLike.re_eq_complex_re, ← intervalIntegral.intervalIntegral_re hint]
    simp_rw [RCLike.re_eq_complex_re]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    have hre : (1 - Complex.I * (x : ℂ) * (t : ℂ)).re = 1 := by simp
    have him : (1 - Complex.I * (x : ℂ) * (t : ℂ)).im = -(x * t) := by simp
    rw [hre, him, one_div]; ring_nf
  have hsub :
      (∫ t in (-1 : ℝ)..1, 1 / (1 + (t * x) ^ 2)) = x⁻¹ * (Real.arctan x - Real.arctan (-x)) := by
    have hcomp := intervalIntegral.integral_comp_mul_right (fun u : ℝ ↦ 1 / (1 + u ^ 2)) hx
      (a := -1) (b := 1)
    simpa [one_mul, neg_one_mul, integral_one_div_one_add_sq] using hcomp
  rw [arctanRem_def]
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, zero_add, pow_one, one_div]
  have hhalf : ((2 : ℂ)⁻¹ * arctanRemInt 0 x).re = (2 : ℝ)⁻¹ * (arctanRemInt 0 x).re := by
    have h2 : ((2 : ℂ)⁻¹ : ℂ) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h2, Complex.re_ofReal_mul]
  rw [hhalf, hre_int, hsub, Real.arctan_neg]; field_simp [hx]; ring

/-- Exact identity `arctanRem 1 x = arctanRem 0 x - 1`. -/
theorem arctanRem_one_eq (x : ℝ) : arctanRem 1 x = arctanRem 0 x - 1 := by
  have hu : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ 1 - (s : ℂ) ^ 2) (-2 * (t : ℂ)) t := by
    intro t _
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert (ht.fun_pow 2).const_sub (1 : ℂ) using 1; simp [mul_comm]
  have hv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) / (1 - Complex.I * (x : ℂ) * (s : ℂ)))
        (1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ 2) t := by
    intro t _
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    refine (ht.fun_div (hasDerivAt_denom x t) (denom_ne_zero x t)).congr_deriv ?_
    have hne : 1 - Complex.I * (x : ℂ) * (t : ℂ) ≠ 0 := denom_ne_zero x t
    field_simp [hne]; ring
  have hu' : IntervalIntegrable (fun t : ℝ ↦ (-2 * (t : ℂ))) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hv' : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ 2)
      volume (-1) 1 := by simpa using intervalIntegrable_cf_term 0 2 x
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hJ1 :
      arctanRemInt 1 x =
        2 * ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ 2 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) := by
    rw [arctanRemInt_def]
    have hlhs :
        (∫ t in (-1 : ℝ)..1,
          (((1 - t ^ 2 : ℝ) : ℂ) ^ 1) / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ 2) =
          ∫ t in (-1 : ℝ)..1,
            (1 - (t : ℂ) ^ 2) * (1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ 2) :=
      intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring
    rw [hlhs, hibp]
    have hb1 : (1 - ((1 : ℝ) : ℂ) ^ 2) *
        (((1 : ℝ) : ℂ) / (1 - Complex.I * (x : ℂ) * ((1 : ℝ) : ℂ))) = 0 := by norm_num
    have hb2 : (1 - ((-1 : ℝ) : ℂ) ^ 2) *
        (((-1 : ℝ) : ℂ) / (1 - Complex.I * (x : ℂ) * ((-1 : ℝ) : ℂ))) = 0 := by norm_num
    rw [hb1, hb2, sub_zero, zero_sub, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hsplit :
      ∫ t in (-1 : ℝ)..1, (-(x : ℂ) ^ 2) * (t : ℂ) ^ 2 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) =
        arctanRemInt 0 x - 2 := by
    have hfn : ∀ t : ℝ,
        (-(x : ℂ) ^ 2) * (t : ℂ) ^ 2 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) =
          1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) - (1 + Complex.I * (x : ℂ) * (t : ℂ)) := by
      intro t
      have hne : 1 - Complex.I * (x : ℂ) * (t : ℂ) ≠ 0 := denom_ne_zero x t
      rw [div_eq_iff hne, sub_mul, div_mul_cancel₀ _ hne]; ring_nf; rw [Complex.I_sq]; ring
    have hcongr :
        (∫ t in (-1 : ℝ)..1,
          (-(x : ℂ) ^ 2) * (t : ℂ) ^ 2 / (1 - Complex.I * (x : ℂ) * (t : ℂ))) =
          ∫ t in (-1 : ℝ)..1,
            (1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) - (1 + Complex.I * (x : ℂ) * (t : ℂ))) :=
      intervalIntegral.integral_congr fun t _ ↦ hfn t
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ 1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)))
        volume (-1) 1 := by simpa using intervalIntegrable_cf_term 0 1 x
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 : ℂ) + Complex.I * (x : ℂ) * (t : ℂ))
        volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) (-1) 1
    have hlin : ∫ t in (-1 : ℝ)..1, ((1 : ℂ) + Complex.I * (x : ℂ) * (t : ℂ)) = 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      norm_num
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2, hlin, arctanRemInt_def]
    simp only [pow_zero, zero_add, pow_one]
  rw [arctanRem_def, arctanRem_def, hJ1]
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, pow_zero, pow_one, one_mul]
  have hmul :
      (-(x : ℂ) ^ 2 / 2 ^ 2) *
          (2 * ∫ t in (-1 : ℝ)..1, (t : ℂ) ^ 2 / (1 - Complex.I * (x : ℂ) * (t : ℂ))) =
        (1 / 2 : ℂ) *
          ∫ t in (-1 : ℝ)..1,
            (-(x : ℂ) ^ 2) * (t : ℂ) ^ 2 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hmul, hsplit]; ring

/-- Base relation `x * (arctanRem 1 x).re = Real.arctan x - x`. -/
theorem arctanRem_one_mul_re (x : ℝ) : x * (arctanRem 1 x).re = Real.arctan x - x := by
  rw [arctanRem_one_eq, Complex.sub_re, Complex.one_re, mul_sub, mul_one, arctanRem_zero_mul_re]

private noncomputable def arctanCfL (m : ℕ) (x : ℝ) : ℂ :=
  ∫ t in (-1 : ℝ)..1,
    (t : ℂ) * (((1 - t ^ 2 : ℝ) : ℂ) ^ (m + 1)) /
      (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 2)

private noncomputable def arctanCfK (m : ℕ) (x : ℝ) : ℂ :=
  ∫ t in (-1 : ℝ)..1,
    (((1 - t ^ 2 : ℝ) : ℂ) ^ (m + 1)) /
      (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 1)

private lemma arctanRemInt_succ_succ_eq {m : ℕ} {x : ℝ} (hx : x ≠ 0) :
    arctanRemInt (m + 2) x = (2 / (Complex.I * (x : ℂ))) * arctanCfL m x := by
  have hu1 : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ) ^ 2) ^ (m + 2))
        ((m + 2 : ℂ) * (1 - (t : ℂ) ^ 2) ^ (m + 1) * (-2 * (t : ℂ))) t := by
    intro t _
    have h := hasDerivAt_one_sub_sq_pow (m + 1) t
    have hcast : ((m + 1 : ℕ) : ℂ) + 1 = (m : ℂ) + 2 := by push_cast; ring
    have hexp : m + 1 + 1 = m + 2 := by omega
    simpa only [hcast, hexp] using h
  have hv1 : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt
        (fun s : ℝ ↦ ((m + 2 : ℂ) * Complex.I * (x : ℂ))⁻¹ *
          ((1 - Complex.I * (x : ℂ) * (s : ℂ)) ^ (m + 2))⁻¹)
        (1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 3)) t := by
    intro t _
    have h := hasDerivAt_inv_denom_pow hx (m + 1) t
    have hcast : ((m + 1 : ℕ) : ℂ) + 1 = (m : ℂ) + 2 := by push_cast; ring
    have hexp1 : m + 1 + 1 = m + 2 := by omega
    have hexp2 : m + 1 + 2 = m + 3 := by omega
    simpa only [hcast, hexp1, hexp2] using h
  have hu1' : IntervalIntegrable
      (fun t : ℝ ↦ (m + 2 : ℂ) * (1 - (t : ℂ) ^ 2) ^ (m + 1) * (-2 * (t : ℂ)))
      volume (-1) 1 := Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hv1' : IntervalIntegrable
      (fun t : ℝ ↦ 1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 3)) volume (-1) 1 := by
    simpa using intervalIntegrable_cf_term 0 (m + 3) x
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu1 hv1 hu1' hv1'
  have hlhs :
      arctanRemInt (m + 2) x =
        ∫ t in (-1 : ℝ)..1,
          (1 - (t : ℂ) ^ 2) ^ (m + 2) * (1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 3)) := by
    rw [arctanRemInt_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring
  rw [hlhs, hibp1]
  have hb1 : (1 - ((1 : ℝ) : ℂ) ^ 2) ^ (m + 2) = 0 := by norm_num
  have hb2 : (1 - ((-1 : ℝ) : ℂ) ^ 2) ^ (m + 2) = 0 := by norm_num
  rw [hb1, hb2, zero_mul, zero_mul, sub_zero, zero_sub, ← intervalIntegral.integral_neg,
    arctanCfL, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hm2 : (m + 2 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m + 1))
  have hix : Complex.I * (x : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
  set D : ℂ := (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 2)
  have hD : D ≠ 0 := pow_ne_zero _ (denom_ne_zero x t)
  push_cast; field_simp [hm2, hix, hD]

private lemma arctanCfL_ibp {m : ℕ} {x : ℝ} (hx : x ≠ 0) :
    arctanCfL m x =
      -(((2 * (m : ℂ) + 3) * arctanCfK m x - 2 * ((m : ℂ) + 1) * arctanRemInt m x) /
        (((m : ℂ) + 1) * Complex.I * (x : ℂ))) := by
  have hu2 : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (1 - (s : ℂ) ^ 2) ^ (m + 1))
        ((1 - (t : ℂ) ^ 2) ^ (m + 1) +
          (t : ℂ) * ((m + 1 : ℂ) * (1 - (t : ℂ) ^ 2) ^ m * (-2 * (t : ℂ)))) t := by
    intro t _
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    convert ht.fun_mul (hasDerivAt_one_sub_sq_pow m t) using 1; simp
  have hv2 : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt
        (fun s : ℝ ↦ ((m + 1 : ℂ) * Complex.I * (x : ℂ))⁻¹ *
          ((1 - Complex.I * (x : ℂ) * (s : ℂ)) ^ (m + 1))⁻¹)
        (1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 2)) t :=
    fun t _ ↦ hasDerivAt_inv_denom_pow hx m t
  have hu2' : IntervalIntegrable
      (fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) ^ (m + 1) +
        (t : ℂ) * ((m + 1 : ℂ) * (1 - (t : ℂ) ^ 2) ^ m * (-2 * (t : ℂ)))) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hv2' : IntervalIntegrable
      (fun t : ℝ ↦ 1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 2)) volume (-1) 1 := by
    simpa using intervalIntegrable_cf_term 0 (m + 2) x
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv2 hu2' hv2'
  have hlhs :
      arctanCfL m x = ∫ t in (-1 : ℝ)..1,
        ((t : ℂ) * (1 - (t : ℂ) ^ 2) ^ (m + 1)) *
          (1 / (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 2)) := by
    rw [arctanCfL]; exact intervalIntegral.integral_congr fun t _ ↦ by push_cast; ring
  rw [hlhs, hibp2]
  have hb1 : (1 - ((1 : ℝ) : ℂ) ^ 2) ^ (m + 1) = 0 := by norm_num
  have hb2 : (1 - ((-1 : ℝ) : ℂ) ^ 2) ^ (m + 1) = 0 := by norm_num
  rw [hb1, hb2, mul_zero, mul_zero, zero_mul, zero_mul, sub_zero, zero_sub]
  have hk_term :
      (2 * (m : ℂ) + 3) * arctanCfK m x - 2 * ((m : ℂ) + 1) * arctanRemInt m x =
        ∫ t in (-1 : ℝ)..1,
          ((2 * (m : ℂ) + 3) * (((1 - t ^ 2 : ℝ) : ℂ) ^ (m + 1)) /
              (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 1) -
            2 * ((m : ℂ) + 1) * (((1 - t ^ 2 : ℝ) : ℂ) ^ m) /
              (1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 1)) := by
    rw [intervalIntegral.integral_sub]
    · simp only [arctanCfK, arctanRemInt_def]
      simp_rw [← intervalIntegral.integral_const_mul, mul_div_assoc]
    · simpa only [mul_div_assoc] using
        (intervalIntegrable_cf_term (m + 1) (m + 1) x).const_mul (2 * (m : ℂ) + 3)
    · simpa only [mul_div_assoc] using
        (intervalIntegrable_cf_term m (m + 1) x).const_mul (2 * ((m : ℂ) + 1))
  rw [neg_inj, hk_term, div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  set A : ℂ := 1 - (t : ℂ) ^ 2
  have hA : (((1 - t ^ 2 : ℝ) : ℂ) ^ (m + 1)) = A * A ^ m := by push_cast; rw [pow_succ']
  have hAm : (((1 - t ^ 2 : ℝ) : ℂ) ^ m) = A ^ m := by push_cast; rfl
  have htsq : (t : ℂ) ^ 2 = 1 - A := by dsimp [A]; ring
  have hlhs_t : (1 - (t : ℂ) ^ 2) ^ (m + 1) +
      (t : ℂ) * ((m + 1 : ℂ) * (1 - (t : ℂ) ^ 2) ^ m * (-2 * (t : ℂ))) =
      ((2 * (m : ℂ) + 3) * A - 2 * ((m : ℂ) + 1)) * A ^ m := by
    calc
      A ^ (m + 1) + (t : ℂ) * ((m + 1 : ℂ) * A ^ m * (-2 * (t : ℂ))) =
          (A - 2 * ((m : ℂ) + 1) * (t : ℂ) ^ 2) * A ^ m := by rw [pow_succ']; ring
      _ = ((2 * (m : ℂ) + 3) * A - 2 * ((m : ℂ) + 1)) * A ^ m := by rw [htsq]; ring
  rw [hlhs_t, hA, hAm]; ring

/-- Two-step recurrence for the complex remainders:
`R_{m+2}(x) = (2m + 3) R_{m+1}(x) + (m + 1)^2 x^2 R_m(x)`. -/
theorem arctanRem_succ_succ (m : ℕ) (x : ℝ) :
    arctanRem (m + 2) x =
      (2 * (m : ℂ) + 3) * arctanRem (m + 1) x +
        (((m : ℂ) + 1) ^ 2 * (x : ℂ) ^ 2) * arctanRem m x := by
  by_cases hx : x = 0
  · subst hx; simp [arctanRem_def]
  have hJ_succ : arctanRemInt (m + 2) x = (2 / (Complex.I * (x : ℂ))) * arctanCfL m x :=
    arctanRemInt_succ_succ_eq hx
  have hKL :
      Complex.I * (x : ℂ) * arctanCfL m x = arctanRemInt (m + 1) x - arctanCfK m x := by
    rw [arctanCfL, arctanCfK, arctanRemInt_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (intervalIntegrable_cf_term (m + 1) (m + 2) x)
        (intervalIntegrable_cf_term (m + 1) (m + 1) x)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hd : 1 - Complex.I * (x : ℂ) * (t : ℂ) ≠ 0 := denom_ne_zero x t
    field_simp [hd]; ring
  have hL_ibp := arctanCfL_ibp (m := m) hx
  have hix : Complex.I * (x : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx)
  have hK_eq :
      arctanCfK m x = arctanRemInt (m + 1) x + ((x : ℂ) ^ 2 / 2) * arctanRemInt (m + 2) x := by
    have hixL : Complex.I * (x : ℂ) * arctanCfL m x =
        -((x : ℂ) ^ 2 / 2) * arctanRemInt (m + 2) x := by
      rw [hJ_succ]; field_simp [hix]; rw [Complex.I_sq]; ring
    rw [hixL] at hKL; linear_combination hKL
  have hJ_rec :
      ((m : ℂ) + 2) * ((x : ℂ) ^ 2 / 2) * arctanRemInt (m + 2) x =
        -(2 * (m : ℂ) + 3) * arctanRemInt (m + 1) x + 2 * ((m : ℂ) + 1) * arctanRemInt m x := by
    have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
    have hmix : ((m : ℂ) + 1) * Complex.I * (x : ℂ) ≠ 0 := by
      rw [mul_assoc]; exact mul_ne_zero hm1 hix
    have h1 : (((m : ℂ) + 1) * Complex.I * (x : ℂ)) * arctanCfL m x =
        -((2 * (m : ℂ) + 3) * arctanCfK m x - 2 * ((m : ℂ) + 1) * arctanRemInt m x) := by
      rw [hL_ibp, mul_neg, mul_div_cancel₀ _ hmix]
    have h2 : (((m : ℂ) + 1) * Complex.I * (x : ℂ)) * arctanCfL m x =
        -((m : ℂ) + 1) * ((x : ℂ) ^ 2 / 2) * arctanRemInt (m + 2) x := by
      rw [hJ_succ]; field_simp [hix]; rw [Complex.I_sq]; ring
    rw [h2, hK_eq] at h1; linear_combination h1
  rw [arctanRem_def, arctanRem_def, arctanRem_def]
  have hscale := congr_arg
    (fun z : ℂ ↦
      ((Nat.factorial (m + 1) : ℂ) * (-(x : ℂ) ^ 2) ^ (m + 1) / (2 : ℂ) ^ (m + 2)) * z)
    hJ_rec
  have hlhs_eq :
      ((Nat.factorial (m + 1) : ℂ) * (-(x : ℂ) ^ 2) ^ (m + 1) / (2 : ℂ) ^ (m + 2)) *
          (((m : ℂ) + 2) * ((x : ℂ) ^ 2 / 2) * arctanRemInt (m + 2) x) =
        -((Nat.factorial (m + 2) : ℂ) * (-(x : ℂ) ^ 2) ^ (m + 2) / (2 : ℂ) ^ (m + 3) *
          arctanRemInt (m + 2) x) := by
    rw [Nat.factorial_succ (m + 1)]; push_cast
    rw [pow_succ (-(x : ℂ) ^ 2) (m + 1), pow_succ (2 : ℂ) (m + 2)]; ring
  have hrhs_eq :
      ((Nat.factorial (m + 1) : ℂ) * (-(x : ℂ) ^ 2) ^ (m + 1) / (2 : ℂ) ^ (m + 2)) *
          (-(2 * (m : ℂ) + 3) * arctanRemInt (m + 1) x +
            2 * ((m : ℂ) + 1) * arctanRemInt m x) =
        -((2 * (m : ℂ) + 3) * ((Nat.factorial (m + 1) : ℂ) * (-(x : ℂ) ^ 2) ^ (m + 1) /
            (2 : ℂ) ^ (m + 2) * arctanRemInt (m + 1) x) +
          (((m : ℂ) + 1) ^ 2 * (x : ℂ) ^ 2) *
            ((Nat.factorial m : ℂ) * (-(x : ℂ) ^ 2) ^ m / (2 : ℂ) ^ (m + 1) *
              arctanRemInt m x)) := by
    rw [Nat.factorial_succ m]; push_cast
    rw [pow_succ (-(x : ℂ) ^ 2) m, pow_succ (2 : ℂ) (m + 1)]; ring
  rw [hlhs_eq, hrhs_eq] at hscale
  exact neg_inj.mp hscale

/-- Recurrence `R_{m+1}(x) = (2m + 1) R_m(x) + m^2 x^2 R_{m-1}(x)` for `1 ≤ m`. -/
theorem arctanRem_recurrence {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    arctanRem (m + 1) x =
      (2 * (m : ℂ) + 1) * arctanRem m x +
        ((m : ℂ) ^ 2 * (x : ℂ) ^ 2) * arctanRem (m - 1) x := by
  cases m with
  | zero => omega
  | succ k =>
      have h := arctanRem_succ_succ k x
      have h2 : 2 * ((k + 1 : ℕ) : ℂ) + 1 = 2 * (k : ℂ) + 3 := by push_cast; ring
      have h3 : (((k + 1 : ℕ) : ℂ) ^ 2) = ((k : ℂ) + 1) ^ 2 := by push_cast; rfl
      rw [h2, h3]
      exact h

/-- Exact error identity `B_m(x) * arctan x - A_m(x) = x * Re(R_m(x))`. -/
theorem arctanCfDen_mul_arctan_sub_arctanCfNum (m : ℕ) (x : ℝ) :
    arctanCfDen m x * Real.arctan x - arctanCfNum m x = x * (arctanRem m x).re := by
  induction m using Nat.twoStepInduction with
  | zero => simp [arctanRem_zero_mul_re]
  | one => simp [arctanRem_one_mul_re]
  | more m ih0 ih1 =>
      rw [arctanCfDen_succ_succ, arctanCfNum_succ_succ, arctanRem_succ_succ]
      have hre1 : ((2 * (m : ℂ) + 3) * arctanRem (m + 1) x).re =
          (2 * (m : ℝ) + 3) * (arctanRem (m + 1) x).re := by
        have hc : (2 * (m : ℂ) + 3) = ((2 * (m : ℝ) + 3 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.re_ofReal_mul]
      have hre2 : ((((m : ℂ) + 1) ^ 2 * (x : ℂ) ^ 2) * arctanRem m x).re =
          ((m : ℝ) + 1) ^ 2 * x ^ 2 * (arctanRem m x).re := by
        have hc : ((m : ℂ) + 1) ^ 2 * (x : ℂ) ^ 2 =
            ((((m : ℝ) + 1) ^ 2 * x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.re_ofReal_mul]
      rw [Complex.add_re, hre1, hre2]
      linear_combination (2 * (m : ℝ) + 3) * ih1 + ((m : ℝ) + 1) ^ 2 * x ^ 2 * ih0

/-! ### Uniform error bounds on `[-1, 1]`, `[0, 1]`, and `ℝ` -/

private noncomputable def wallisOneSubSq (m : ℕ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ m

private lemma wallisOneSubSq_zero : wallisOneSubSq 0 = 2 := by
  simp [wallisOneSubSq]
  norm_num

private lemma wallisOneSubSq_succ (m : ℕ) :
    wallisOneSubSq (m + 1) = (2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3) * wallisOneSubSq m := by
  have hu : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (m + 1))
        ((m + 1 : ℝ) * (1 - t ^ 2) ^ m * (-2 * t)) t := by
    intro t _
    have hs : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      convert (hasDerivAt_pow 2 t).const_sub (1 : ℝ) using 1
      simp
    convert hs.fun_pow (m + 1) using 1
    simp [Nat.cast_add_one]
  have hv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s) 1 t :=
    fun t _ ↦ hasDerivAt_id t
  have hu' : IntervalIntegrable
      (fun t : ℝ ↦ (m + 1 : ℝ) * (1 - t ^ 2) ^ m * (-2 * t)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hv' : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-1) 1 := intervalIntegrable_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hibp' :
      wallisOneSubSq (m + 1) =
        2 * ((m : ℝ) + 1) * ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ m := by
    have hmul : wallisOneSubSq (m + 1) = ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (m + 1) * 1 := by
      simp [wallisOneSubSq]
    rw [hmul, hibp]
    have hb1 : (1 - (1 : ℝ) ^ 2) ^ (m + 1) = 0 := by norm_num
    have hb2 : (1 - (-1 : ℝ) ^ 2) ^ (m + 1) = 0 := by norm_num
    rw [hb1, hb2, zero_mul, zero_mul, sub_zero, zero_sub, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hsub :
      ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ m =
        wallisOneSubSq m - wallisOneSubSq (m + 1) := by
    rw [wallisOneSubSq, wallisOneSubSq, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hlhs : wallisOneSubSq (m + 1) =
      2 * ((m : ℝ) + 1) * (wallisOneSubSq m - wallisOneSubSq (m + 1)) := by
    rw [← hsub]
    exact hibp'
  have hden : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  field_simp [hden]
  linarith

private lemma wallisOneSubSq_pos (m : ℕ) : 0 < wallisOneSubSq m := by
  induction m with
  | zero => rw [wallisOneSubSq_zero]; norm_num
  | succ m ih => rw [wallisOneSubSq_succ]; positivity

private lemma norm_arctanRemInt_le (m : ℕ) (x : ℝ) :
    ‖arctanRemInt m x‖ ≤ wallisOneSubSq m := by
  rw [arctanRemInt_def]
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (-1 : ℝ) ≤ 1)).trans ?_
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) ?_ ?_ ?_
  · exact (Continuous.norm (Continuous.div (by fun_prop) (by fun_prop)
      (fun t ↦ pow_ne_zero _ (denom_ne_zero x t)))).intervalIntegrable (-1) 1
  · exact Continuous.intervalIntegrable (by fun_prop) (-1) 1
  · intro t ht
    have ht1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hnum : ‖(((1 - t ^ 2 : ℝ) : ℂ) ^ m)‖ = (1 - t ^ 2) ^ m := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg ht1]
    have hden : (1 : ℝ) ≤ ‖(1 - Complex.I * (x : ℂ) * (t : ℂ)) ^ (m + 1)‖ := by
      rw [norm_pow]; exact one_le_pow₀ (one_le_norm_denom x t)
    rw [norm_div, hnum]
    exact div_le_self (pow_nonneg ht1 m) hden

private noncomputable def cfErrBound (m : ℕ) : ℝ :=
  (Nat.factorial m : ℝ) * wallisOneSubSq m /
    (2 ^ (m + 1) * ∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1))

private lemma cfErrBound_nonneg (m : ℕ) : 0 ≤ cfErrBound m := by
  have hw := (wallisOneSubSq_pos m).le
  have hp : 0 < ∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) :=
    Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold cfErrBound; positivity

private lemma cfErrBound_succ (m : ℕ) :
    cfErrBound (m + 1) =
      ((m : ℝ) + 1) ^ 2 / ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3)) * cfErrBound m := by
  unfold cfErrBound
  rw [Nat.factorial_succ, wallisOneSubSq_succ, Finset.prod_range_succ, pow_succ (2 : ℝ) (m + 1)]
  have hprod : ∏ k ∈ Finset.range m, (2 * (k : ℝ) + 1) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
  push_cast; field_simp [hprod, h2m1, h2m3]

private noncomputable def cfScaledErr (m : ℕ) : ℝ :=
  (1 + 1 / (2 * (m : ℝ))) * 4 ^ (m - 1) * cfErrBound m

private lemma cfScaledErr_two : cfScaledErr 2 = 4 / 9 := by
  have hw1 : wallisOneSubSq 1 = 4 / 3 := by
    rw [wallisOneSubSq_succ, wallisOneSubSq_zero]; norm_num
  have hw2 : wallisOneSubSq 2 = 16 / 15 := by rw [wallisOneSubSq_succ, hw1]; norm_num
  unfold cfScaledErr cfErrBound
  rw [hw2, Finset.prod_range_succ, Finset.prod_range_one]; norm_num

private lemma cfScaledErr_succ_le {m : ℕ} (hm : 1 ≤ m) :
    cfScaledErr (m + 1) ≤ cfScaledErr m := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow : (4 : ℝ) ^ (m + 1 - 1) = 4 * (4 : ℝ) ^ (m - 1) := by
    rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
  have h1 : cfScaledErr (m + 1) =
      (2 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1)) * ((4 : ℝ) ^ (m - 1) * cfErrBound m) := by
    rw [cfScaledErr, hpow, cfErrBound_succ]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have h2m3 : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
    push_cast; field_simp [hm1, h2m1, h2m3]; ring
  have h2 : cfScaledErr m =
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ))) * ((4 : ℝ) ^ (m - 1) * cfErrBound m) := by
    rw [cfScaledErr, mul_assoc]; field_simp [hm0.ne']
  have hcoeff : 2 * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ≤ (2 * (m : ℝ) + 1) / (2 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by positivity) (cfErrBound_nonneg m))

private lemma cfScaledErr_le_of_two_le {m : ℕ} (hm : 2 ≤ m) : cfScaledErr m ≤ 4 / 9 :=
  Nat.le_induction cfScaledErr_two.le (fun _ hk ih ↦ (cfScaledErr_succ_le (by omega)).trans ih)
    m hm

/-- Uniform error bound `|arctan x - K_n(x)| ≤ 1 / (2 * 4^n)` on `[-1, 1]`. -/
theorem abs_arctan_sub_arctanCf_le_of_abs_le_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : |x| ≤ 1) :
    |Real.arctan x - arctanCf n x| ≤ 1 / (2 * 4 ^ n) := by
  have hden_pos : 0 < arctanCfDen (n + 1) x := arctanCfDen_pos (n + 1) x
  have hprod_pos : 0 < ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1) :=
    Finset.prod_pos fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiff :
      |Real.arctan x - arctanCf n x| =
        |x * (arctanRem (n + 1) x).re| / arctanCfDen (n + 1) x := by
    rw [arctanCf_eq_div, ← arctanCfDen_mul_arctan_sub_arctanCfNum (n + 1) x]
    have hdiv :
        Real.arctan x - arctanCfNum (n + 1) x / arctanCfDen (n + 1) x =
          (arctanCfDen (n + 1) x * Real.arctan x - arctanCfNum (n + 1) x) /
            arctanCfDen (n + 1) x := by field_simp [hden_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hden_pos]
  have hrem_norm :
      |x * (arctanRem (n + 1) x).re| ≤
        (Nat.factorial (n + 1) : ℝ) * wallisOneSubSq (n + 1) / 2 ^ (n + 2) := by
    have hre : |x * (arctanRem (n + 1) x).re| ≤ |x| * ‖arctanRem (n + 1) x‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg x)
    have hnorm :
        ‖arctanRem (n + 1) x‖ =
          ((Nat.factorial (n + 1) : ℝ) * (x ^ 2) ^ (n + 1) / 2 ^ (n + 2)) *
            ‖arctanRemInt (n + 1) x‖ := by
      rw [arctanRem_def, norm_mul, norm_div, norm_mul, Complex.norm_natCast, norm_pow,
        norm_neg, norm_pow, Complex.norm_real, norm_pow, Complex.norm_ofNat,
        Real.norm_eq_abs, sq_abs]
    have hxpow : (x ^ 2) ^ (n + 1) ≤ 1 :=
      pow_le_one₀ (sq_nonneg x) (by nlinarith [abs_le.mp hx])
    have hfac :
        ((Nat.factorial (n + 1) : ℝ) * (x ^ 2) ^ (n + 1) / 2 ^ (n + 2)) *
            ‖arctanRemInt (n + 1) x‖ ≤
          (Nat.factorial (n + 1) : ℝ) / 2 ^ (n + 2) * wallisOneSubSq (n + 1) := by
      refine mul_le_mul ?_ (norm_arctanRemInt_le (n + 1) x) (norm_nonneg _) (by positivity)
      have : (Nat.factorial (n + 1) : ℝ) * (x ^ 2) ^ (n + 1) ≤
          (Nat.factorial (n + 1) : ℝ) * 1 := mul_le_mul_of_nonneg_left hxpow (Nat.cast_nonneg _)
      simpa using div_le_div_of_nonneg_right this (by positivity)
    calc
      |x * (arctanRem (n + 1) x).re| ≤ |x| * ‖arctanRem (n + 1) x‖ := hre
      _ ≤ 1 * ‖arctanRem (n + 1) x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = ((Nat.factorial (n + 1) : ℝ) * (x ^ 2) ^ (n + 1) / 2 ^ (n + 2)) *
            ‖arctanRemInt (n + 1) x‖ := by rw [one_mul, hnorm]
      _ ≤ (Nat.factorial (n + 1) : ℝ) / 2 ^ (n + 2) * wallisOneSubSq (n + 1) := hfac
      _ = (Nat.factorial (n + 1) : ℝ) * wallisOneSubSq (n + 1) / 2 ^ (n + 2) := by ring
  have hw := (wallisOneSubSq_pos (n + 1)).le
  have hbound : |Real.arctan x - arctanCf n x| ≤ cfErrBound (n + 1) := by
    rw [hdiff]
    have h1 :
        |x * (arctanRem (n + 1) x).re| / arctanCfDen (n + 1) x ≤
          ((Nat.factorial (n + 1) : ℝ) * wallisOneSubSq (n + 1) / 2 ^ (n + 2)) /
            ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1) :=
      div_le_div₀ (by positivity) hrem_norm hprod_pos (prod_odd_le_arctanCfDen (n + 1) x)
    refine h1.trans_eq ?_; unfold cfErrBound; rw [div_div]
  have hscaled := cfScaledErr_le_of_two_le (by omega : 2 ≤ n + 1)
  have hcf : cfErrBound (n + 1) ≤ 1 / (2 * (4 : ℝ) ^ n) := by
    have hpos_coeff : (1 : ℝ) ≤ 1 + 1 / (2 * ((n + 1 : ℕ) : ℝ)) :=
      le_add_of_nonneg_right (by positivity)
    have hmul1 : (1 : ℝ) * (4 : ℝ) ^ n * cfErrBound (n + 1) ≤ cfScaledErr (n + 1) := by
      unfold cfScaledErr
      rw [show n + 1 - 1 = n by omega]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpos_coeff (by positivity)) (cfErrBound_nonneg (n + 1))
    have hmul2 : (4 : ℝ) ^ n * cfErrBound (n + 1) ≤ 4 / 9 := by linarith
    have hdiv : cfErrBound (n + 1) ≤ (1 / 2 : ℝ) / (4 : ℝ) ^ n :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)).mpr (hmul2.trans (by norm_num))
    refine hdiv.trans_eq (by ring)
  exact hbound.trans hcf

/-- Uniform error bound `|arctan x - K_n(x)| ≤ 1 / (2 * 4^n)` on `[0, 1]` for `1 ≤ n`. -/
theorem abs_arctan_sub_arctanCf_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Real.arctan x - arctanCf n x| ≤ 1 / (2 * 4 ^ n) :=
  abs_arctan_sub_arctanCf_le_of_abs_le_one hn (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)

/-- Convergence of the continued fraction approximants `arctanCf n x` to `Real.arctan x` for
`|x| ≤ 1`. -/
theorem tendsto_arctanCf {x : ℝ} (hx : |x| ≤ 1) :
    Filter.Tendsto (fun n : ℕ ↦ arctanCf n x) Filter.atTop (nhds (Real.arctan x)) := by
  have h4 : Filter.Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using h4.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hpow)
    (by simpa only [add_zero] using tendsto_const_nhds.add hpow) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hb := (abs_sub_le_iff.mp (abs_arctan_sub_arctanCf_le_of_abs_le_one hn hx)).1
    have heq : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n = 1 / (2 * 4 ^ n) := by
      rw [one_div_pow, one_div_mul_one_div]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hb := (abs_sub_le_iff.mp (abs_arctan_sub_arctanCf_le_of_abs_le_one hn hx)).2
    have heq : (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ n = 1 / (2 * 4 ^ n) := by
      rw [one_div_pow, one_div_mul_one_div]
    linarith

private lemma abs_halfAngle_lt_one (x : ℝ) : |x / (1 + √(1 + x ^ 2))| < 1 := by
  have hden_pos : 0 < 1 + √(1 + x ^ 2) := by positivity
  have hsqrt : |x| < √(1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (lt_one_add (x ^ 2))
  rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos]
  linarith

/-- Half-angle identity `arctan x = 2 * arctan (x / (1 + √(1 + x^2)))` valid on all of `ℝ`. -/
theorem arctan_eq_two_mul_arctan_halfAngle (x : ℝ) :
    Real.arctan x = 2 * Real.arctan (x / (1 + √(1 + x ^ 2))) := by
  set s : ℝ := √(1 + x ^ 2)
  set u : ℝ := x / (1 + s)
  have hu : |u| < 1 := abs_halfAngle_lt_one x
  rw [Real.two_mul_arctan (abs_lt.mp hu).1 (abs_lt.mp hu).2]
  congr 1
  have hs2 : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have h1s : 1 + s ≠ 0 := by positivity
  have h1u : 1 - u ^ 2 = 2 / (1 + s) := by
    dsimp [u]; field_simp [h1s]; rw [add_sq, hs2]; ring
  rw [h1u]; dsimp [u]; field_simp [h1s]

/-- Uniform lifted error bound on `ℝ`:
`|arctan x - 2 * K_n(x / (1 + √(1 + x^2)))| ≤ 1 / 4^n` for all `1 ≤ n` and `x : ℝ`. -/
theorem abs_arctan_sub_two_mul_arctanCf_halfAngle_le {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |Real.arctan x - 2 * arctanCf n (x / (1 + √(1 + x ^ 2)))| ≤ 1 / 4 ^ n := by
  set u : ℝ := x / (1 + √(1 + x ^ 2))
  have hu : |u| ≤ 1 := (abs_halfAngle_lt_one x).le
  rw [arctan_eq_two_mul_arctan_halfAngle x, ← mul_sub, abs_mul, abs_of_pos two_pos]
  have hbound := abs_arctan_sub_arctanCf_le_of_abs_le_one hn hu
  calc
    2 * |Real.arctan u - arctanCf n u| ≤ 2 * (1 / (2 * 4 ^ n)) := by linarith
    _ = 1 / 4 ^ n := by ring

/-- Counterexample showing that without the factor of `2` in front of `K_n`, the uniform bound
`|arctan x - K_n(x / (1 + √(1 + x^2)))| ≤ 1 / 4^n` fails for every `1 ≤ n` (at `x = 1`). -/
theorem exists_not_abs_arctan_sub_arctanCf_halfAngle_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ x : ℝ, 1 / 4 ^ n < |Real.arctan x - arctanCf n (x / (1 + √(1 + x ^ 2)))| := by
  refine ⟨1, ?_⟩
  set u : ℝ := 1 / (1 + √(1 + (1 : ℝ) ^ 2))
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    linarith [Real.sqrt_nonneg (1 + (1 : ℝ) ^ 2)]
  have harctan_u : Real.arctan u = Real.pi / 8 := by
    have h := arctan_eq_two_mul_arctan_halfAngle 1
    rw [Real.arctan_one] at h; dsimp [u]; linarith
  have hbound := abs_arctan_sub_arctanCf_le hn hu_mem
  rw [harctan_u] at hbound
  have hcf_upper : arctanCf n u ≤ Real.pi / 8 + 1 / (2 * 4 ^ n) := by
    linarith [(abs_sub_le_iff.mp hbound).2]
  have hpow : (4 : ℝ) ≤ 4 ^ n := by
    calc (4 : ℝ) = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hpi : 3 / (2 * (4 : ℝ) ^ n) < Real.pi / 8 := by
    have h1 : 3 / (2 * (4 : ℝ) ^ n) ≤ 3 / (2 * 4) := by gcongr
    have h2 : (3 / (2 * 4) : ℝ) < Real.pi / 8 := by linarith [Real.pi_gt_three]
    exact lt_of_le_of_lt h1 h2
  have hsplit : 1 / (4 : ℝ) ^ n + 1 / (2 * (4 : ℝ) ^ n) = 3 / (2 * (4 : ℝ) ^ n) := by ring
  have hdiff : 1 / (4 : ℝ) ^ n < Real.arctan 1 - arctanCf n u := by
    rw [Real.arctan_one]; linarith [hcf_upper, hpi, hsplit]
  exact lt_of_lt_of_le hdiff (le_abs_self _)

end Papers.arxiv_1304_0753
