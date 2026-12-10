module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather and Suhail Gulzar,
   "On an Operator Preserving Inequalities between Polynomials", arXiv:1304.0067 (v1),
   https://arxiv.org/abs/1304.0067v1 (Adv. Inequal. Appl., 2 (2013), No. 1, 16-30). Original paper
   copyright (c) 2013 N. A. Rather and Suhail Gulzar, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.CircleModulus
public import PaperLib.Analysis.Polynomial.RahmanOperator

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two-Parameter Radial Operator Comparison Inequalities for Polynomials

This module formalizes the two-parameter radial comparison weight $\Phi_k(R, r, \alpha, \beta)$,
the preliminary radial growth and disk root-preservation lemmas (Section 1, Lemmas 1.1–1.2), and
the disk-root operator domination theorem together with its maximum-modulus and minimum-modulus
corollaries and sharpness witnesses (Section 2, Theorem 2.1 and Corollaries 2.2–2.5) from
N. A. Rather and Suhail Gulzar, *"On an Operator Preserving Inequalities between Polynomials"*,
`arXiv:1304.0067v1` (*Adv. Inequal. Appl.* **2** (2013), no. 1, 16–30), with standard Lean
axioms.

## Main declarations

- `Papers.arxiv_1304_0067.phiWeight`, `Papers.arxiv_1304_0067.phiWeight_def`,
  `Papers.arxiv_1304_0067.phiWeight_zero_alpha`, `Papers.arxiv_1304_0067.phiWeight_zero_beta`,
  `Papers.arxiv_1304_0067.phiWeight_zero_both`,
  `Papers.arxiv_1304_0067.norm_phiWeight_le_pow_div`,
  `Papers.arxiv_1304_0067.norm_phiWeight_mul_pow_lt_pow`,
  `Papers.arxiv_1304_0067.pow_add_pow_mul_phiWeight_ne_zero`.
- `Papers.arxiv_1304_0067.pow_div_mul_norm_eval_le_aziz_zargar`,
  `Papers.arxiv_1304_0067.norm_le_of_eval_rahmanOperator_eq_zero`.
- `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le`,
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_exp_mul_I_eq`.
- `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_pow_div_le`,
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_pow_div_exp_mul_I_eq`.
- `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le`,
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus`,
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_C_mul_X_pow_eq`.
- `Papers.arxiv_1304_0067.mul_circleMinModulus_le_norm_eval_apply_comp_add_phiWeight`,
  `Papers.arxiv_1304_0067.mul_circleMinModulus_le_circleMinModulus_apply_comp_add_phiWeight`,
  `Papers.arxiv_1304_0067.mul_circleMinModulus_C_mul_X_pow_eq`,
  `Papers.arxiv_1304_0067.mul_circleMinModulus_C_mul_X_pow_eq_circleMinModulus`,
  `Papers.arxiv_1304_0067.circleMinModulus_apply_comp_add_phiWeight_lt_counterexample`.
- `Papers.arxiv_1304_0067.norm_eval_apply_comp_sub_le_circleMaxModulus`,
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_sub_C_mul_X_pow_eq`.

## Source correspondence

- Equations `(14)` (`main.tex:135-137`) and `(18)` (`main.tex:204-206`, weight $\Phi_k$ in
  Section 1, Lemma 1.3 and Section 2, Theorem 2.1 in `arXiv:1304.0067v1`):
  `Papers.arxiv_1304_0067.phiWeight`, `Papers.arxiv_1304_0067.phiWeight_def`,
  `Papers.arxiv_1304_0067.phiWeight_zero_alpha`, `Papers.arxiv_1304_0067.phiWeight_zero_beta`,
  `Papers.arxiv_1304_0067.phiWeight_zero_both`,
  `Papers.arxiv_1304_0067.norm_phiWeight_le_pow_div`,
  `Papers.arxiv_1304_0067.norm_phiWeight_mul_pow_lt_pow`,
  `Papers.arxiv_1304_0067.pow_add_pow_mul_phiWeight_ne_zero`.
- Section 1, Lemma 1.1 (`main.tex:119-124`, Aziz–Zargar):
  `Papers.arxiv_1304_0067.pow_div_mul_norm_eval_le_aziz_zargar` (with routine nonnegativity and
  positivity guards `0 ≤ r` and `0 < r + k` ensuring a nonzero denominator).
- Section 1, Lemma 1.2 (`main.tex:126-128`, Marden–Rahman):
  `Papers.arxiv_1304_0067.norm_le_of_eval_rahmanOperator_eq_zero` (for positive degree `1 ≤ n`).
- Section 2, Theorem 2.1 (`main.tex:193-208`, Equation `(17)`):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le` and sharpness witness
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_exp_mul_I_eq`.
- Section 2, Corollary 2.2 (`main.tex:290-302`, Equation `(25)`):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_pow_div_le` and sharpness witness
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_pow_div_exp_mul_I_eq`.
- Section 2, Corollary 2.3 (`main.tex:304-311`, Equation `(26)`):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le`
  (general degree-bounded exterior form for `P.degree ≤ n` and `1 ≤ ‖z‖`),
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus` (exact
  unit-circle statement for `P.degree = n` and `‖z‖ = 1`), and sharpness witness
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_C_mul_X_pow_eq`.
- Section 2, Corollary 2.4 (`main.tex:314-322`, Equation `(27)`; see `README.md` for the
  formalization note):
  `Papers.arxiv_1304_0067.mul_circleMinModulus_le_norm_eval_apply_comp_add_phiWeight` (pointwise
  exterior lower bound for `1 ≤ ‖z‖`),
  `Papers.arxiv_1304_0067.mul_circleMinModulus_le_circleMinModulus_apply_comp_add_phiWeight`
  (unit-circle minimum-modulus lower bound), sharpness witnesses
  `Papers.arxiv_1304_0067.mul_circleMinModulus_C_mul_X_pow_eq` and
  `Papers.arxiv_1304_0067.mul_circleMinModulus_C_mul_X_pow_eq_circleMinModulus`, and counterexample
  `Papers.arxiv_1304_0067.circleMinModulus_apply_comp_add_phiWeight_lt_counterexample`.
- Section 2, Corollary 2.5 (`main.tex:325-332`, Equation `(28)`):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_sub_le_circleMaxModulus` and sharpness witness
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_sub_C_mul_X_pow_eq`.
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_1304_0067

/-! ### Two-Parameter Radial Weight `phiWeight` -/

/-- The two-parameter radial comparison weight
$\Phi_k(R, r, \alpha, \beta) = \beta\bigl(((R + k) / (k + r))^n - |\alpha|\bigr) - \alpha$
(Section 1, Equation `(14)`, `main.tex:135-137`, and Section 2, Equation `(18)`,
`main.tex:204-206`) associated with degree `n : ℕ`, circle radius `k : ℝ`, dilation radii
`R r : ℝ`, and complex parameters `α β : ℂ`. -/
@[expose] noncomputable def phiWeight (n : ℕ) (k R r : ℝ) (α β : ℂ) : ℂ :=
  β * ((((R + k) / (k + r) : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) - α

/-- Unfolding equation for `Papers.arxiv_1304_0067.phiWeight`. -/
theorem phiWeight_def (n : ℕ) (k R r : ℝ) (α β : ℂ) :
    phiWeight n k R r α β =
      β * ((((R + k) / (k + r) : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) - α := rfl

/-- Specialization of `Papers.arxiv_1304_0067.phiWeight` at `α = 0`. -/
@[simp, grind =]
theorem phiWeight_zero_alpha (n : ℕ) (k R r : ℝ) (β : ℂ) :
    phiWeight n k R r 0 β = β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n := by
  simp [phiWeight_def]

/-- Specialization of `Papers.arxiv_1304_0067.phiWeight` at `β = 0`. -/
@[simp, grind =]
theorem phiWeight_zero_beta (n : ℕ) (k R r : ℝ) (α : ℂ) :
    phiWeight n k R r α 0 = -α := by
  simp [phiWeight_def]

/-- Specialization of `Papers.arxiv_1304_0067.phiWeight` at `α = 0` and `β = 0`. -/
@[simp high, grind =]
theorem phiWeight_zero_both (n : ℕ) (k R r : ℝ) :
    phiWeight n k R r 0 0 = 0 := by
  simp [phiWeight_def]

/-- Concrete nonzero evaluation witness confirming `phiWeight` does not collapse to `0`. -/
example : phiWeight 2 (1 / 2) 2 (3 / 4) (1 / 2) 1 = 3 := by
  rw [phiWeight_def]
  have hnorm : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hnorm]
  norm_num

/-- Triangle-inequality upper bound on `‖phiWeight n k R r α β‖`: for every `n : ℕ`,
`0 < k ≤ r < R`, `‖α‖ ≤ 1`, and `‖β‖ ≤ 1`, one has
`‖phiWeight n k R r α β‖ ≤ ((R + k) / (k + r)) ^ n`. -/
theorem norm_phiWeight_le_pow_div {n : ℕ} {k R r : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R)
    {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    ‖phiWeight n k R r α β‖ ≤ ((R + k) / (k + r)) ^ n := by
  have hkr_pos : 0 < k + r := by linarith
  have hratio_ge : 1 ≤ (R + k) / (k + r) := (one_le_div hkr_pos).mpr (by linarith)
  have hpow_ge : 1 ≤ ((R + k) / (k + r)) ^ n := one_le_pow₀ hratio_ge
  have hdiff_nn : 0 ≤ ((R + k) / (k + r)) ^ n - ‖α‖ := sub_nonneg.mpr (hα.trans hpow_ge)
  have hcast :
      ((((R + k) / (k + r) : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) =
        ((((R + k) / (k + r)) ^ n - ‖α‖ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [phiWeight_def, hcast]
  calc
    ‖β * ((((R + k) / (k + r)) ^ n - ‖α‖ : ℝ) : ℂ) - α‖
      ≤ ‖β * ((((R + k) / (k + r)) ^ n - ‖α‖ : ℝ) : ℂ)‖ + ‖α‖ := norm_sub_le _ _
    _ = ‖β‖ * (((R + k) / (k + r)) ^ n - ‖α‖) + ‖α‖ := by
      rw [norm_mul, Complex.norm_of_nonneg hdiff_nn]
    _ ≤ 1 * (((R + k) / (k + r)) ^ n - ‖α‖) + ‖α‖ :=
      add_le_add_left (mul_le_mul_of_nonneg_right hβ hdiff_nn) ‖α‖
    _ = ((R + k) / (k + r)) ^ n := by ring

/-- Strict radial dominance `‖phiWeight n k R r α β‖ * r ^ n < R ^ n` for `1 ≤ n`, `0 < k ≤ r < R`,
`‖α‖ ≤ 1`, and `‖β‖ ≤ 1`. -/
theorem norm_phiWeight_mul_pow_lt_pow {n : ℕ} (hn : 1 ≤ n) {k R r : ℝ} (hk : 0 < k)
    (hkr : k ≤ r) (hrR : r < R) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    ‖phiWeight n k R r α β‖ * r ^ n < R ^ n := by
  have hr_pos : 0 < r := hk.trans_le hkr
  have hkr_pos : 0 < k + r := by linarith
  have hbase_nn : 0 ≤ (R + k) * r / (k + r) :=
    div_nonneg (mul_nonneg (by linarith) hr_pos.le) hkr_pos.le
  have hbase_lt : (R + k) * r / (k + r) < R := by
    rw [div_lt_iff₀ hkr_pos]
    nlinarith
  calc
    ‖phiWeight n k R r α β‖ * r ^ n
      ≤ ((R + k) / (k + r)) ^ n * r ^ n :=
        mul_le_mul_of_nonneg_right (norm_phiWeight_le_pow_div hk hkr hrR hα hβ)
          (pow_nonneg hr_pos.le n)
    _ = ((R + k) * r / (k + r)) ^ n := by rw [← mul_pow, div_mul_eq_mul_div]
    _ < R ^ n := pow_lt_pow_left₀ hbase_lt hbase_nn (by omega)

/-- Nonvanishing of the top-degree radial multiplier
`(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β` for `1 ≤ n`, `0 < k ≤ r < R`, `‖α‖ ≤ 1`, and
`‖β‖ ≤ 1`. -/
theorem pow_add_pow_mul_phiWeight_ne_zero {n : ℕ} (hn : 1 ≤ n) {k R r : ℝ} (hk : 0 < k)
    (hkr : k ≤ r) (hrR : r < R) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) :
    (R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β ≠ 0 := by
  intro h0
  have hr_pos : 0 < r := hk.trans_le hkr
  have hR_pos : 0 < R := hr_pos.trans hrR
  have heq : (R : ℂ) ^ n = -((r : ℂ) ^ n * phiWeight n k R r α β) := eq_neg_of_add_eq_zero_left h0
  have hnorm := congrArg norm heq
  rw [norm_pow, Complex.norm_of_nonneg hR_pos.le, norm_neg, norm_mul, norm_pow,
    Complex.norm_of_nonneg hr_pos.le, mul_comm (r ^ n)] at hnorm
  exact (norm_phiWeight_mul_pow_lt_pow hn hk hkr hrR hα hβ).ne' hnorm

/-! ### Preliminary Radial Growth and Disk Root-Preservation Lemmas -/

/-- **Aziz–Zargar radial growth inequality** (Section 1, Lemma 1.1, `main.tex:119-124`): if
`P : ℂ[X]` has exact degree `n`, `0 ≤ k`, `0 ≤ r ≤ R`, `k ^ 2 ≤ R * r`, `0 < r + k`, and every root
`w` of `P` satisfies `‖w‖ ≤ k`, then `((R + k) / (r + k)) ^ n * ‖P.eval (r * z)‖ ≤ ‖P.eval (R * z)‖`
for every `z : ℂ` with `‖z‖ = 1`. -/
theorem pow_div_mul_norm_eval_le_aziz_zargar {n : ℕ} {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) {k r R : ℝ} (hk : 0 ≤ k) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hkRr : k ^ 2 ≤ R * r) (hrk : 0 < r + k) (hP_roots : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ k)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ((R + k) / (r + k)) ^ n * ‖P.eval ((r : ℂ) * z)‖ ≤ ‖P.eval ((R : ℂ) * z)‖ :=
  pow_div_mul_norm_eval_le_norm_eval hP_deg hk hr hrR hkRr hrk hP_roots hz

/-- **Marden–Rahman disk root-preservation** (Section 1, Lemma 1.2, `main.tex:126-128`): if `1 ≤ n`,
`B : RahmanOperator n`, and `P : ℂ[X]` has exact degree `n` with all complex roots in
`{w | ‖w‖ ≤ k}`, then every complex root `z` of `B P` also satisfies `‖z‖ ≤ k`. -/
theorem norm_le_of_eval_rahmanOperator_eq_zero {n : ℕ} (hn : 1 ≤ n) (B : RahmanOperator n)
    {P : ℂ[X]} (hP_deg : P.degree = (n : WithBot ℕ)) {k : ℝ}
    (hP_roots : ∀ w : ℂ, P.eval w = 0 → ‖w‖ ≤ k) {z : ℂ} (hz : (B P).eval z = 0) :
    ‖z‖ ≤ k :=
  B.norm_le_of_eval_apply_eq_zero hn hP_deg hP_roots hz

/-! ### Disk-Root Domination and Sharp Corollaries for $\mathcal{B}_n$ Operators -/

private lemma coeff_comp_C_mul_X_aux (Q : ℂ[X]) (c : ℂ) (j : ℕ) :
    (Q.comp (C c * X)).coeff j = Q.coeff j * c ^ j := by
  induction Q using Polynomial.induction_on' with
  | add g₁ g₂ hg₁ hg₂ => simp [add_comp, hg₁, hg₂, add_mul]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with hjm
    · subst hjm; ring
    · simp

private lemma apply_C_mul (n : ℕ) (B : RahmanOperator n) (c : ℂ) (Q : ℂ[X]) :
    B (C c * Q) = C c * B Q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

private lemma eval_apply_C_mul_comp_add_mul {n : ℕ} (B : RahmanOperator n) (c φ : ℂ) (Q : ℂ[X])
    (R r : ℝ) (z : ℂ) :
    (B ((C c * Q).comp (C (R : ℂ) * X))).eval z +
        φ * (B ((C c * Q).comp (C (r : ℂ) * X))).eval z =
      c * ((B (Q.comp (C (R : ℂ) * X))).eval z +
        φ * (B (Q.comp (C (r : ℂ) * X))).eval z) := by
  rw [mul_comp, C_comp, apply_C_mul, mul_comp, C_comp, apply_C_mul, eval_mul, eval_C, eval_mul,
    eval_C]
  ring

private lemma eval_apply_C_mul_X_pow_comp_add_mul {n : ℕ} (B : RahmanOperator n) (c φ : ℂ)
    (R r : ℝ) (z : ℂ) :
    (B ((C c * X ^ n).comp (C (R : ℂ) * X))).eval z +
        φ * (B ((C c * X ^ n).comp (C (r : ℂ) * X))).eval z =
      c * ((R : ℂ) ^ n + (r : ℂ) ^ n * φ) * (B (X ^ n)).eval z := by
  have hpow : ∀ t : ℂ, (X ^ n : ℂ[X]).comp (C t * X) = C (t ^ n) * X ^ n := fun t ↦ by
    rw [pow_comp, X_comp, mul_pow, C_pow]
  rw [eval_apply_C_mul_comp_add_mul, hpow (R : ℂ), hpow (r : ℂ), apply_C_mul, apply_C_mul,
    eval_mul, eval_C, eval_mul, eval_C]
  ring

private lemma eval_apply_comp_add_phiWeight_ne_zero_of_exists_root_lt {n : ℕ} (hn : 1 ≤ n)
    (B : RahmanOperator n) {Q : ℂ[X]} (hQ_deg : Q.degree = (n : WithBot ℕ)) {k R r : ℝ}
    (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R) (hQ_roots : ∀ w : ℂ, Q.eval w = 0 → ‖w‖ ≤ k)
    (hQ_lt : ∃ w₀ : ℂ, Q.eval w₀ = 0 ∧ ‖w₀‖ < k) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (B (Q.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (Q.comp (C (r : ℂ) * X))).eval z ≠ 0 := by
  classical
  set φ : ℂ := phiWeight n k R r α β
  let T : ℂ[X] := Q.comp (C (R : ℂ) * X) + C φ * Q.comp (C (r : ℂ) * X)
  have hT_coeff : ∀ j : ℕ, T.coeff j = Q.coeff j * ((R : ℂ) ^ j + (r : ℂ) ^ j * φ) := fun j ↦ by
    dsimp only [T]
    rw [coeff_add, coeff_C_mul, coeff_comp_C_mul_X_aux, coeff_comp_C_mul_X_aux]
    ring
  have hQ0 : Q ≠ 0 := degree_ne_bot.mp (hQ_deg ▸ WithBot.coe_ne_bot)
  have hQn_ne : Q.coeff n ≠ 0 := by
    rw [← natDegree_eq_of_degree_eq_some hQ_deg]
    exact leadingCoeff_ne_zero.mpr hQ0
  have hT_deg : T.degree = (n : WithBot ℕ) := by
    refine le_antisymm ((degree_le_iff_coeff_zero _ _).mpr fun j hj ↦ ?_)
      (le_degree_of_ne_zero ?_)
    · rw [hT_coeff, coeff_eq_zero_of_degree_lt (hQ_deg ▸ hj), zero_mul]
    · rw [hT_coeff]
      exact mul_ne_zero hQn_ne (pow_add_pow_mul_phiWeight_ne_zero hn hk hkr hrR hα hβ)
  have hT_roots_lt : ∀ w : ℂ, T.eval w = 0 → ‖w‖ < 1 := fun w hw ↦ by
    by_contra! hw1
    have heval : Q.eval ((R : ℂ) * w) = -(φ * Q.eval ((r : ℂ) * w)) := by
      dsimp only [T] at hw
      simp only [eval_add, eval_mul, eval_C, eval_comp, eval_X] at hw
      exact eq_neg_of_add_eq_zero_left hw
    have hnorm_eq : ‖Q.eval ((R : ℂ) * w)‖ = ‖φ‖ * ‖Q.eval ((r : ℂ) * w)‖ := by
      rw [heval, norm_neg, norm_mul]
    have hle_pow : ‖Q.eval ((R : ℂ) * w)‖ ≤ ((R + k) / (k + r)) ^ n * ‖Q.eval ((r : ℂ) * w)‖ := by
      rw [hnorm_eq]
      exact mul_le_mul_of_nonneg_right (norm_phiWeight_le_pow_div hk hkr hrR hα hβ)
        (norm_nonneg _)
    have hlt_pow := pow_div_mul_norm_eval_lt_norm_eval_of_exists_root_lt_of_one_le_norm hQ_deg hk
      hkr hrR hQ_roots hQ_lt hw1
    linarith
  have hT0 : T ≠ 0 := degree_ne_bot.mp (hT_deg ▸ WithBot.coe_ne_bot)
  have hcard : 0 < T.roots.card := by
    rw [← (IsAlgClosed.splits T).natDegree_eq_card_roots, natDegree_eq_of_degree_eq_some hT_deg]
    omega
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  let S : Finset ℝ := T.roots.toFinset.image norm
  have hS_ne : S.Nonempty := ⟨‖r₀‖, Finset.mem_image.mpr ⟨r₀, Multiset.mem_toFinset.mpr hr₀, rfl⟩⟩
  have hk₀_lt : S.max' hS_ne < 1 := by
    obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp (S.max'_mem hS_ne)
    rw [← hw_eq]
    exact hT_roots_lt w ((mem_roots hT0).mp (Multiset.mem_toFinset.mp hw_mem))
  have hk₀_le : ∀ w : ℂ, T.eval w = 0 → ‖w‖ ≤ S.max' hS_ne := fun w hw ↦
    Finset.le_max' S ‖w‖
      (Finset.mem_image.mpr ⟨w, Multiset.mem_toFinset.mpr ((mem_roots hT0).mpr hw), rfl⟩)
  intro hBT_zero
  have hBT_eq : (B T).eval z = 0 := by
    dsimp only [T]
    rw [map_add, apply_C_mul, eval_add, eval_mul, eval_C]
    exact hBT_zero
  have hz_le := B.norm_le_of_eval_apply_eq_zero hn hT_deg hk₀_le hBT_eq
  linarith

/-- **Two-parameter radial operator domination under disk-root localization** (Section 2,
Theorem 2.1, `main.tex:193-208`): if `F : ℂ[X]` has exact degree `n` with all roots in
`{w | ‖w‖ ≤ k}` (`0 < k`) and `P : ℂ[X]` has degree at most `n` with `‖P.eval w‖ ≤ ‖F.eval w‖` on
the circle `‖w‖ = k`, then for every `B : RahmanOperator n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `k ≤ r < R`,
and `1 ≤ ‖z‖`,
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖ ≤
  ‖(B (F.comp (C R * X))).eval z + phiWeight n k R r α β * (B (F.comp (C r * X))).eval z‖`. -/
theorem norm_eval_apply_comp_add_phiWeight_le {n : ℕ} (B : RahmanOperator n) {F P : ℂ[X]}
    (hF_deg : F.degree = (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k)
    (hF_roots : ∀ w : ℂ, F.eval w = 0 → ‖w‖ ≤ k) (hP_deg : P.degree ≤ (n : WithBot ℕ))
    (hle : ∀ w : ℂ, ‖w‖ = k → ‖P.eval w‖ ≤ ‖F.eval w‖) {α β : ℂ} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      ‖(B (F.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (F.comp (C (r : ℂ) * X))).eval z‖ := by
  set φ : ℂ := phiWeight n k R r α β
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_degree_le_zero hP_deg, eq_C_of_degree_le_zero hF_deg.le]
    have hcoeff_le : ‖P.coeff 0‖ ≤ ‖F.coeff 0‖ := by
      have h := hle (k : ℂ) (by simp [abs_of_pos hk])
      rwa [eq_C_of_degree_le_zero hP_deg, eq_C_of_degree_le_zero hF_deg.le, eval_C, eval_C] at h
    simp only [C_comp, B.apply_C, eval_C]
    calc
      ‖B.c₀ * P.coeff 0 + φ * (B.c₀ * P.coeff 0)‖
        = ‖B.c₀ * (1 + φ)‖ * ‖P.coeff 0‖ := by rw [← norm_mul]; congr 1; ring
      _ ≤ ‖B.c₀ * (1 + φ)‖ * ‖F.coeff 0‖ :=
        mul_le_mul_of_nonneg_left hcoeff_le (norm_nonneg _)
      _ = ‖B.c₀ * F.coeff 0 + φ * (B.c₀ * F.coeff 0)‖ := by rw [← norm_mul]; congr 1; ring
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    rcases exists_eq_C_mul_or_factor_sphere_lt hF_deg hP_deg hk hF_roots hle with
      ⟨c, hc_le, rfl⟩ |
      ⟨m, f₁, f₂, p₁, hm_lt, hF_fac, hP_fac, hf₁_deg, hf₂_deg, hp₁_deg, hf₁_roots, hf₂_roots,
        hle₁⟩
    · rw [eval_apply_C_mul_comp_add_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hc_le
    · obtain ⟨wF, hwF_root⟩ := IsAlgClosed.exists_root f₂
        (by rw [hf₂_deg]; exact Nat.cast_ne_zero.mpr (by omega))
      have hF_lt : ∃ w₀ : ℂ, F.eval w₀ = 0 ∧ ‖w₀‖ < k :=
        ⟨wF, by rw [hF_fac, eval_mul, hwF_root, mul_zero], hf₂_roots wF hwF_root⟩
      have huF_ne := eval_apply_comp_add_phiWeight_ne_zero_of_exists_root_lt hn B hF_deg hk hkr
        hrR hF_roots hF_lt hα hβ hz
      by_contra! hgt
      set uP : ℂ := (B (P.comp (C (R : ℂ) * X))).eval z +
        φ * (B (P.comp (C (r : ℂ) * X))).eval z
      set uF : ℂ := (B (F.comp (C (R : ℂ) * X))).eval z +
        φ * (B (F.comp (C (r : ℂ) * X))).eval z
      set lam : ℂ := uP / uF
      have hlam_gt : 1 < ‖lam‖ := by
        dsimp only [lam]
        rw [norm_div]
        exact (one_lt_div (norm_pos_iff.mpr huF_ne)).mpr hgt
      obtain ⟨hg₂_deg, hg₂_roots⟩ := degree_sub_C_mul_and_norm_lt_of_one_lt_norm hf₂_deg hp₁_deg
        hk hf₂_roots hle₁ hlam_gt
      let G : ℂ[X] := P - C lam * F
      have hG_fac : G = (p₁ - C lam * f₂) * f₁ := by
        dsimp only [G]
        rw [hP_fac, hF_fac]
        ring
      have hG_deg : G.degree = (n : WithBot ℕ) := by
        rw [hG_fac, degree_mul, hg₂_deg, hf₁_deg, ← Nat.cast_add,
          Nat.sub_add_cancel (by omega)]
      have hG_roots : ∀ w : ℂ, G.eval w = 0 → ‖w‖ ≤ k := fun w hw ↦ by
        rw [hG_fac, eval_mul, mul_eq_zero] at hw
        rcases hw with hw₂ | hw₁
        · exact (hg₂_roots w hw₂).le
        · exact (hf₁_roots w hw₁).le
      obtain ⟨wG, hwG_root⟩ := IsAlgClosed.exists_root (p₁ - C lam * f₂)
        (by rw [hg₂_deg]; exact Nat.cast_ne_zero.mpr (by omega))
      have hG_lt : ∃ w₀ : ℂ, G.eval w₀ = 0 ∧ ‖w₀‖ < k :=
        ⟨wG, by rw [hG_fac, eval_mul, hwG_root, zero_mul], hg₂_roots wG hwG_root⟩
      have huG_ne := eval_apply_comp_add_phiWeight_ne_zero_of_exists_root_lt hn B hG_deg hk hkr
        hrR hG_roots hG_lt hα hβ hz
      have huG_zero : (B (G.comp (C (R : ℂ) * X))).eval z +
          φ * (B (G.comp (C (r : ℂ) * X))).eval z = 0 := by
        have hcomp : ∀ t : ℂ,
            (B (G.comp (C t * X))).eval z =
              (B (P.comp (C t * X))).eval z - lam * (B (F.comp (C t * X))).eval z := fun t ↦ by
          dsimp only [G]
          rw [sub_comp, mul_comp, C_comp, map_sub, apply_C_mul, eval_sub, eval_mul, eval_C]
        rw [hcomp (R : ℂ), hcomp (r : ℂ)]
        have hcancel : lam * uF = uP := div_mul_cancel₀ uP huF_ne
        dsimp only [uP, uF] at hcancel
        linear_combination -hcancel
      exact huG_ne huG_zero

/-- Sharpness of `norm_eval_apply_comp_add_phiWeight_le`: equality holds for every phase multiple
`P = C (Complex.exp (γ * Complex.I)) * F` with `γ : ℝ`. -/
theorem norm_eval_apply_comp_add_phiWeight_exp_mul_I_eq {n : ℕ} (B : RahmanOperator n) (F : ℂ[X])
    (k R r γ : ℝ) (α β z : ℂ) :
    ‖(B ((C (Complex.exp ((γ : ℂ) * Complex.I)) * F).comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β *
          (B ((C (Complex.exp ((γ : ℂ) * Complex.I)) * F).comp (C (r : ℂ) * X))).eval z‖ =
      ‖(B (F.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (F.comp (C (r : ℂ) * X))).eval z‖ := by
  rw [eval_apply_C_mul_comp_add_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **One-parameter (`α = 0`) radial operator domination under disk-root localization** (Section 2,
Corollary 2.2, `main.tex:290-302`): if `F : ℂ[X]` has exact degree `n` with all roots in
`{w | ‖w‖ ≤ k}` (`0 < k`) and `P : ℂ[X]` has degree at most `n` with `‖P.eval w‖ ≤ ‖F.eval w‖` on
`‖w‖ = k`, then for every `B : RahmanOperator n`, `‖β‖ ≤ 1`, `k ≤ r < R`, and `1 ≤ ‖z‖`,
`‖(B (P.comp (C R * X))).eval z + β * ((R + k) / (k + r)) ^ n * (B (P.comp (C r * X))).eval z‖ ≤
  ‖(B (F.comp (C R * X))).eval z +
    β * ((R + k) / (k + r)) ^ n * (B (F.comp (C r * X))).eval z‖`. -/
theorem norm_eval_apply_comp_add_pow_div_le {n : ℕ} (B : RahmanOperator n) {F P : ℂ[X]}
    (hF_deg : F.degree = (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k)
    (hF_roots : ∀ w : ℂ, F.eval w = 0 → ‖w‖ ≤ k) (hP_deg : P.degree ≤ (n : WithBot ℕ))
    (hle : ∀ w : ℂ, ‖w‖ = k → ‖P.eval w‖ ≤ ‖F.eval w‖) {β : ℂ} (hβ : ‖β‖ ≤ 1)
    {R r : ℝ} (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      ‖(B (F.comp (C (R : ℂ) * X))).eval z +
        β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n * (B (F.comp (C (r : ℂ) * X))).eval z‖ := by
  simpa using norm_eval_apply_comp_add_phiWeight_le B hF_deg hk hF_roots hP_deg hle
    (α := 0) (by simp) hβ hkr hrR hz

/-- Sharpness of `norm_eval_apply_comp_add_pow_div_le`: equality holds for every phase multiple
`P = C (Complex.exp (γ * Complex.I)) * F` with `γ : ℝ`. -/
theorem norm_eval_apply_comp_add_pow_div_exp_mul_I_eq {n : ℕ} (B : RahmanOperator n) (F : ℂ[X])
    (k R r γ : ℝ) (β z : ℂ) :
    ‖(B ((C (Complex.exp ((γ : ℂ) * Complex.I)) * F).comp (C (R : ℂ) * X))).eval z +
        β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n *
          (B ((C (Complex.exp ((γ : ℂ) * Complex.I)) * F).comp (C (r : ℂ) * X))).eval z‖ =
      ‖(B (F.comp (C (R : ℂ) * X))).eval z +
        β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n * (B (F.comp (C (r : ℂ) * X))).eval z‖ := by
  simpa using norm_eval_apply_comp_add_phiWeight_exp_mul_I_eq B F k R r γ 0 β z

/-- **Degree-bounded exterior maximum-modulus upper bound** for `B : RahmanOperator n`: if
`P : ℂ[X]` has degree at most `n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `0 < k ≤ r < R`, and `1 ≤ ‖z‖`, then
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖ ≤
  (1 / k ^ n) * ‖R ^ n + r ^ n * phiWeight n k R r α β‖ * ‖(B (X ^ n)).eval z‖ *
    P.circleMaxModulus k`. -/
theorem norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le {n : ℕ}
    (B : RahmanOperator n) {P : ℂ[X]} (hP_deg : P.degree ≤ (n : WithBot ℕ)) {α β : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {k R r : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      (1 / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ *
        ‖(B (X ^ n)).eval z‖ * P.circleMaxModulus k := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · set M : ℝ := P.circleMaxModulus k
    have hM_pos : 0 < M := circleMaxModulus_pos_of_ne_zero hP0 hk
    have hkn_pos : 0 < k ^ n := pow_pos hk n
    have hc_pos : 0 < M / k ^ n := div_pos hM_pos hkn_pos
    let c : ℂ := ((M / k ^ n : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    let F : ℂ[X] := C c * X ^ n
    have hF_deg : F.degree = (n : WithBot ℕ) := by
      rw [degree_C_mul hc_ne, degree_X_pow]
    have hF_roots : ∀ w : ℂ, F.eval w = 0 → ‖w‖ ≤ k := fun w hw ↦ by
      simp only [F, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero, hc_ne, false_or] at hw
      rcases eq_or_ne n 0 with rfl | hn0
      · simp at hw
      · rw [(pow_eq_zero_iff hn0).mp hw, norm_zero]
        exact hk.le
    have hle : ∀ w : ℂ, ‖w‖ = k → ‖P.eval w‖ ≤ ‖F.eval w‖ := fun w hw ↦ by
      have hFw : ‖F.eval w‖ = M := by
        simp only [F, c, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hw,
          Complex.norm_of_nonneg hc_pos.le]
        exact div_mul_cancel₀ M hkn_pos.ne'
      rw [hFw]
      exact norm_eval_le_circleMaxModulus hw
    have hmain := norm_eval_apply_comp_add_phiWeight_le B hF_deg hk hF_roots hP_deg hle hα hβ
      hkr hrR hz
    rw [eval_apply_C_mul_X_pow_comp_add_mul, norm_mul, norm_mul,
      Complex.norm_of_nonneg hc_pos.le] at hmain
    exact hmain.trans_eq (by ring)

/-- **Unit-circle maximum-modulus upper bound** (Section 2, Corollary 2.3, `main.tex:304-311`) for
`B : RahmanOperator n` on polynomials of exact degree `n`: if `P.degree = n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`,
`0 < k ≤ r < R`, and `‖z‖ = 1`, then
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖ ≤
  (1 / k ^ n) * ‖R ^ n + r ^ n * phiWeight n k R r α β‖ * ‖(B (X ^ n)).eval z‖ *
    P.circleMaxModulus k`. -/
theorem norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus {n : ℕ} (B : RahmanOperator n)
    {P : ℂ[X]} (hP_deg : P.degree = (n : WithBot ℕ)) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {k R r : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      (1 / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ *
        ‖(B (X ^ n)).eval z‖ * P.circleMaxModulus k :=
  norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le B hP_deg.le hα hβ hk hkr hrR
    hz.ge

/-- Sharpness of `norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus`: every monomial
`P = C a * X ^ n` achieves equality at every `z : ℂ` for `0 < k`. -/
theorem norm_eval_apply_comp_add_phiWeight_C_mul_X_pow_eq {n : ℕ} (B : RahmanOperator n)
    {k : ℝ} (hk : 0 < k) (R r : ℝ) (a α β z : ℂ) :
    ‖(B ((C a * X ^ n).comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B ((C a * X ^ n).comp (C (r : ℂ) * X))).eval z‖ =
      (1 / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ *
        ‖(B (X ^ n)).eval z‖ * (C a * X ^ n).circleMaxModulus k := by
  have hkn_ne : k ^ n ≠ 0 := (pow_pos hk n).ne'
  rw [eval_apply_C_mul_X_pow_comp_add_mul, norm_mul, norm_mul, circleMaxModulus_C_mul,
    circleMaxModulus_X_pow hk.le]
  field_simp [hkn_ne]

/-- **Exterior minimum-modulus lower bound under disk-root localization**: if `F : ℂ[X]` has exact
degree `n` with all roots in `{w | ‖w‖ ≤ k}` (`0 < k`), `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `k ≤ r < R`, and
`1 ≤ ‖z‖`, then
`(‖(B (X ^ n)).eval z‖ / k ^ n) * ‖R ^ n + r ^ n * phiWeight n k R r α β‖ *
    F.circleMinModulus k ≤
  ‖(B (F.comp (C R * X))).eval z + phiWeight n k R r α β * (B (F.comp (C r * X))).eval z‖`. -/
theorem mul_circleMinModulus_le_norm_eval_apply_comp_add_phiWeight {n : ℕ} (B : RahmanOperator n)
    {F : ℂ[X]} (hF_deg : F.degree = (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k)
    (hF_roots : ∀ w : ℂ, F.eval w = 0 → ‖w‖ ≤ k) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {R r : ℝ} (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    (‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ *
        F.circleMinModulus k ≤
      ‖(B (F.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (F.comp (C (r : ℂ) * X))).eval z‖ := by
  set m₀ : ℝ := F.circleMinModulus k
  have hm₀_nn : 0 ≤ m₀ := circleMinModulus_nonneg k F
  have hkn_pos : 0 < k ^ n := pow_pos hk n
  have hc_nn : 0 ≤ m₀ / k ^ n := div_nonneg hm₀_nn hkn_pos.le
  let c : ℂ := ((m₀ / k ^ n : ℝ) : ℂ)
  let P : ℂ[X] := C c * X ^ n
  have hP_deg : P.degree ≤ (n : WithBot ℕ) := by
    dsimp only [P]
    by_cases hc : c = 0
    · simp [hc]
    · rw [degree_C_mul hc, degree_X_pow]
  have hle : ∀ w : ℂ, ‖w‖ = k → ‖P.eval w‖ ≤ ‖F.eval w‖ := fun w hw ↦ by
    have hPw : ‖P.eval w‖ = m₀ := by
      simp only [P, c, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hw,
        Complex.norm_of_nonneg hc_nn]
      exact div_mul_cancel₀ m₀ hkn_pos.ne'
    rw [hPw]
    exact circleMinModulus_le_norm_eval hw
  have hmain := norm_eval_apply_comp_add_phiWeight_le B hF_deg hk hF_roots hP_deg hle hα hβ hkr
    hrR hz
  rw [eval_apply_C_mul_X_pow_comp_add_mul, norm_mul, norm_mul,
    Complex.norm_of_nonneg hc_nn] at hmain
  exact (show (‖(B (X ^ n)).eval z‖ / k ^ n) *
      ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ * m₀ =
      m₀ / k ^ n * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ *
        ‖(B (X ^ n)).eval z‖ by ring).trans_le hmain

/-- **Unit-circle minimum-modulus lower bound under disk-root localization** (Section 2,
Corollary 2.4, `main.tex:314-322`, amended; see `README.md`): if `F : ℂ[X]` has exact degree `n`
with all roots in `{w | ‖w‖ ≤ k}` (`0 < k`), `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, and `k ≤ r < R`, then
`(‖(B (X ^ n)).eval 1‖ / k ^ n) * ‖R ^ n + r ^ n * phiWeight n k R r α β‖ *
    F.circleMinModulus k ≤
  (B (F.comp (C R * X)) + C (phiWeight n k R r α β) * B (F.comp (C r * X))).circleMinModulus 1`. -/
theorem mul_circleMinModulus_le_circleMinModulus_apply_comp_add_phiWeight {n : ℕ}
    (B : RahmanOperator n) {F : ℂ[X]} (hF_deg : F.degree = (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k)
    (hF_roots : ∀ w : ℂ, F.eval w = 0 → ‖w‖ ≤ k) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {R r : ℝ} (hkr : k ≤ r) (hrR : r < R) :
    (‖(B (X ^ n)).eval 1‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ *
        F.circleMinModulus k ≤
      (B (F.comp (C (R : ℂ) * X)) +
        C (phiWeight n k R r α β) * B (F.comp (C (r : ℂ) * X))).circleMinModulus 1 := by
  refine (le_circleMinModulus_iff zero_le_one).mpr fun z hz ↦ ?_
  rw [eval_add, eval_mul, eval_C, ← B.norm_eval_X_pow_self_of_norm_eq_one hz]
  exact mul_circleMinModulus_le_norm_eval_apply_comp_add_phiWeight B hF_deg hk hF_roots hα hβ hkr
    hrR hz.ge

/-- Sharpness of `mul_circleMinModulus_le_norm_eval_apply_comp_add_phiWeight`: every monomial
`F = C a * X ^ n` achieves equality at every `z : ℂ` for `0 < k`. -/
theorem mul_circleMinModulus_C_mul_X_pow_eq {n : ℕ} (B : RahmanOperator n) {k : ℝ} (hk : 0 < k)
    (R r : ℝ) (a α β z : ℂ) :
    (‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ *
        (C a * X ^ n).circleMinModulus k =
      ‖(B ((C a * X ^ n).comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B ((C a * X ^ n).comp (C (r : ℂ) * X))).eval z‖ := by
  have hkn_ne : k ^ n ≠ 0 := (pow_pos hk n).ne'
  rw [eval_apply_C_mul_X_pow_comp_add_mul, norm_mul, norm_mul, circleMinModulus_C_mul,
    circleMinModulus_X_pow hk.le]
  field_simp [hkn_ne]

/-- Sharpness of `mul_circleMinModulus_le_circleMinModulus_apply_comp_add_phiWeight` on the unit
circle for every monomial `F = C a * X ^ n` (`0 < k`). -/
theorem mul_circleMinModulus_C_mul_X_pow_eq_circleMinModulus {n : ℕ} (B : RahmanOperator n)
    {k : ℝ} (hk : 0 < k) (R r : ℝ) (a α β : ℂ) :
    (‖(B (X ^ n)).eval 1‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ *
        (C a * X ^ n).circleMinModulus k =
      (B ((C a * X ^ n).comp (C (R : ℂ) * X)) +
        C (phiWeight n k R r α β) * B ((C a * X ^ n).comp (C (r : ℂ) * X))).circleMinModulus 1 := by
  refine le_antisymm ?_ ?_
  · refine (le_circleMinModulus_iff zero_le_one).mpr fun z hz ↦ ?_
    rw [eval_add, eval_mul, eval_C, ← B.norm_eval_X_pow_self_of_norm_eq_one hz,
      mul_circleMinModulus_C_mul_X_pow_eq B hk R r a α β z]
  · have h1 := circleMinModulus_le_norm_eval
      (p := B ((C a * X ^ n).comp (C (R : ℂ) * X)) +
        C (phiWeight n k R r α β) * B ((C a * X ^ n).comp (C (r : ℂ) * X))) (z := 1) norm_one
    rwa [eval_add, eval_mul, eval_C, ← mul_circleMinModulus_C_mul_X_pow_eq B hk R r a α β 1] at h1

/-- Counterexample to the literal unbound-polynomial reading of the unit-circle minimum-modulus
bound: for `n = 1`, `B = RahmanOperator.id 1`, `F = X`, `P = C 2 * X`, `k = 1`, `r = 1`, `R = 2`,
and `α = β = 0`, both `F` and `P` have exact degree `1` and all roots of `F` lie in
`{w | ‖w‖ ≤ 1}`, while replacing `F.circleMinModulus k` by `P.circleMinModulus k` makes the
left-hand side strictly exceed the unit-circle minimum modulus on the right-hand side (`2 < 4`). -/
theorem circleMinModulus_apply_comp_add_phiWeight_lt_counterexample :
    let B := RahmanOperator.id 1
    let F : ℂ[X] := X
    let P : ℂ[X] := C 2 * X
    F.degree = (1 : WithBot ℕ) ∧
      P.degree = (1 : WithBot ℕ) ∧
      (∀ w : ℂ, F.eval w = 0 → ‖w‖ ≤ (1 : ℝ)) ∧
      (B (F.comp (C (2 : ℂ) * X)) +
          C (phiWeight 1 1 2 1 0 0) * B (F.comp (C (1 : ℂ) * X))).circleMinModulus 1 <
        (‖(B (X ^ 1)).eval 1‖ / (1 : ℝ) ^ 1) *
          ‖(2 : ℂ) ^ 1 + (1 : ℂ) ^ 1 * phiWeight 1 1 2 1 0 0‖ * P.circleMinModulus 1 := by
  dsimp only
  refine ⟨degree_X, by rw [degree_C_mul two_ne_zero, degree_X], fun w hw ↦ ?_, ?_⟩
  · rw [eval_X] at hw
    simp [hw]
  · simp only [RahmanOperator.id_apply, X_comp, phiWeight_zero_both, C_0, zero_mul, add_zero,
      circleMinModulus_C_mul, circleMinModulus_X zero_le_one, pow_one, eval_X, norm_one, div_one,
      mul_zero]
    norm_num

/-- **One-parameter (`β = 0`) radial difference upper bound** (Section 2, Corollary 2.5,
`main.tex:325-332`) for `B : RahmanOperator n`: if `P : ℂ[X]` has exact degree `n`, `‖α‖ ≤ 1`,
`0 < k ≤ r < R`, and `1 ≤ ‖z‖`, then
`‖(B (P.comp (C R * X))).eval z - α * (B (P.comp (C r * X))).eval z‖ ≤
  (1 / k ^ n) * ‖R ^ n - α * r ^ n‖ * ‖(B (X ^ n)).eval z‖ * P.circleMaxModulus k`. -/
theorem norm_eval_apply_comp_sub_le_circleMaxModulus {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) {α : ℂ} (hα : ‖α‖ ≤ 1) {k R r : ℝ} (hk : 0 < k)
    (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z - α * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      (1 / k ^ n) * ‖(R : ℂ) ^ n - α * (r : ℂ) ^ n‖ *
        ‖(B (X ^ n)).eval z‖ * P.circleMaxModulus k := by
  have h := norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le B hP_deg.le hα
    (β := 0) (by simp) hk hkr hrR hz
  rw [phiWeight_zero_beta, neg_mul, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg,
    mul_comm ((r : ℂ) ^ n) α] at h
  exact h

/-- Sharpness of `norm_eval_apply_comp_sub_le_circleMaxModulus`: every monomial `P = C a * X ^ n`
achieves equality at every `z : ℂ` for `0 < k`. -/
theorem norm_eval_apply_comp_sub_C_mul_X_pow_eq {n : ℕ} (B : RahmanOperator n) {k : ℝ}
    (hk : 0 < k) (R r : ℝ) (a α z : ℂ) :
    ‖(B ((C a * X ^ n).comp (C (R : ℂ) * X))).eval z -
        α * (B ((C a * X ^ n).comp (C (r : ℂ) * X))).eval z‖ =
      (1 / k ^ n) * ‖(R : ℂ) ^ n - α * (r : ℂ) ^ n‖ *
        ‖(B (X ^ n)).eval z‖ * (C a * X ^ n).circleMaxModulus k := by
  have h := norm_eval_apply_comp_add_phiWeight_C_mul_X_pow_eq B hk R r a α 0 z
  rw [phiWeight_zero_beta, neg_mul, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg,
    mul_comm ((r : ℂ) ^ n) α] at h
  exact h

end Papers.arxiv_1304_0067
