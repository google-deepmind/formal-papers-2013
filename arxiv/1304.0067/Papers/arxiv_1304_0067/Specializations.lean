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

public import Papers.arxiv_1304_0067.Comparison

/-!
# Classical Specializations, Compact Generalizations, and Intended-Domain Benchmarks

This module formalizes the classical and operator-theoretic polynomial inequalities in the
Introduction (`"1. Introduction"`, starred) of N. A. Rather and Suhail Gulzar, *"On an Operator
Preserving Inequalities between Polynomials"*, `arXiv:1304.0067v1` (*Adv. Inequal. Appl.* **2**
(2013), no. 1, 16–30), together with a joint intended-domain second-order non-vacuity benchmark for
the main two-parameter radial operator domination theorem (Section 2, Theorem 2.1), with standard
Lean axioms.

Specifically, we deduce Bernstein's derivative inequality, the Bernstein–Walsh radial growth
inequality, the Aziz–Rather compact two-parameter radial inequality (with its monomial sharpness
identity), and Q. I. Rahman's exterior $\mathcal{B}_n$ operator bound directly as specializations
and right-hand radial limits ($R \to 1^+$) of Section 2's two-parameter operator bounds, establish
the Erdős–Lax, Ankeny–Rivlin, and Rahman nonvanishing-disk inequalities for polynomials free of
zeros in $\{|w| < 1\}$, and construct a concrete degree-$2$ non-proportional Case 2 witness with a
genuine second-order operator $B \in \mathcal{B}_2$ having $c_0, c_1, c_2 \ne 0$.

## Main declarations

- `Papers.arxiv_1304_0067.circleSupNorm_derivative_le_bernstein`,
  `Papers.arxiv_1304_0067.circleMaxModulus_le_pow_mul_circleSupNorm`,
  `Papers.arxiv_1304_0067.circleSupNorm_derivative_le_erdos_lax`,
  `Papers.arxiv_1304_0067.circleMaxModulus_le_ankeny_rivlin`.
- `Papers.arxiv_1304_0067.norm_eval_aziz_rather_le`,
  `Papers.arxiv_1304_0067.norm_eval_aziz_rather_C_mul_X_pow_eq`.
- `Papers.arxiv_1304_0067.norm_eval_apply_rahman_le`,
  `Papers.arxiv_1304_0067.norm_eval_apply_rahman_le_of_ne_zero_ball`.
- `Papers.arxiv_1304_0067.comparison_intended_domain_degree_two_witness`.

## Source correspondence

- Introduction, Equation `(1)` (Bernstein, `main.tex` lines 53–56 in `arXiv:1304.0067v1`):
  `Papers.arxiv_1304_0067.circleSupNorm_derivative_le_bernstein`.
- Introduction, Equation `(2)` (radial growth, `main.tex` lines 57–61):
  `Papers.arxiv_1304_0067.circleMaxModulus_le_pow_mul_circleSupNorm`.
- Introduction, Equation `(3)` (Erdős–Lax, `main.tex` lines 62–65):
  `Papers.arxiv_1304_0067.circleSupNorm_derivative_le_erdos_lax`.
- Introduction, Equation `(4)` (Ankeny–Rivlin, `main.tex` lines 67–70):
  `Papers.arxiv_1304_0067.circleMaxModulus_le_ankeny_rivlin`.
- Introduction, Equation `(7)` (Aziz–Rather, `main.tex` lines 77–82):
  `Papers.arxiv_1304_0067.norm_eval_aziz_rather_le` and sharpness witness
  `Papers.arxiv_1304_0067.norm_eval_aziz_rather_C_mul_X_pow_eq`.
- Introduction, Equation `(11)` (Rahman, `main.tex` lines 98–101):
  `Papers.arxiv_1304_0067.norm_eval_apply_rahman_le`.
- Introduction, Equation `(12)` (Rahman zero-free, `main.tex` lines 102–106):
  `Papers.arxiv_1304_0067.norm_eval_apply_rahman_le_of_ne_zero_ball`.
- Section 2, Theorem 2.1 (`main.tex` lines 193–208) intended-domain second-order benchmark:
  `Papers.arxiv_1304_0067.comparison_intended_domain_degree_two_witness`.
-/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_1304_0067

/-! ### Classical, Compact, and $\mathcal{B}_n$ Specializations from the Introduction -/

private lemma norm_eval_apply_le_via_radial_limit {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP_deg : P.degree ≤ (n : WithBot ℕ)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B P).eval z‖ ≤ ‖(B (X ^ n)).eval z‖ * P.circleSupNorm := by
  have hstep : ∀ R : ℝ, 1 < R →
      ‖(B P).eval ((R : ℂ) * z)‖ ≤ R ^ n * ‖(B (X ^ n)).eval z‖ * P.circleSupNorm := by
    intro R hR
    have hR0 : 0 ≤ R := by linarith
    have h := norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le B hP_deg
      (α := 0) (β := 0) (by simp) (by simp) zero_lt_one le_rfl hR hz
    rw [phiWeight_zero_both, zero_mul, add_zero, mul_zero, add_zero,
      B.eval_apply_comp_C_mul_X, one_pow, div_one, one_mul, norm_pow,
      Complex.norm_of_nonneg hR0, circleMaxModulus_one] at h
    exact h
  have hcont_lhs : ContinuousAt (fun R : ℝ ↦ ‖(B P).eval ((R : ℂ) * z)‖) 1 := by fun_prop
  have hcont_rhs : ContinuousAt
      (fun R : ℝ ↦ R ^ n * ‖(B (X ^ n)).eval z‖ * P.circleSupNorm) 1 := by fun_prop
  have hev : ∀ᶠ (R : ℝ) in nhdsWithin 1 (Set.Ioi 1),
      ‖(B P).eval ((R : ℂ) * z)‖ ≤ R ^ n * ‖(B (X ^ n)).eval z‖ * P.circleSupNorm :=
    eventually_nhdsWithin_of_forall fun R hR ↦ hstep R hR
  have hle := le_of_tendsto_of_tendsto hcont_lhs.continuousWithinAt hcont_rhs.continuousWithinAt hev
  simpa using hle

/-- **Bernstein's unit-circle derivative inequality** recovered from the two-parameter
$\mathcal{B}_n$ radial comparison bound via `RahmanOperator.scaledDeriv` as $R \to 1^+$: if
`P : ℂ[X]` has exact degree `n`, then `P.derivative.circleSupNorm ≤ (n : ℝ) * P.circleSupNorm`. -/
theorem circleSupNorm_derivative_le_bernstein {n : ℕ} {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) :
    P.derivative.circleSupNorm ≤ (n : ℝ) * P.circleSupNorm := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_degree_le_zero hP_deg.le, derivative_C, circleSupNorm_zero, Nat.cast_zero, zero_mul]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
    let B := RahmanOperator.scaledDeriv n hn
    have hB := norm_eval_apply_le_via_radial_limit B hP_deg.le hz.ge
    have hBP : ‖(B P).eval z‖ = ((n : ℝ) / 2) * ‖P.derivative.eval z‖ := by
      dsimp only [B]
      rw [RahmanOperator.scaledDeriv_apply, eval_mul, eval_mul, eval_C, eval_X, norm_mul, norm_mul,
        hz, mul_one, show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg hn_pos.le]
    have hBXn : ‖(B (X ^ n)).eval z‖ = ((n : ℝ) / 2) * (n : ℝ) := by
      dsimp only [B]
      rw [RahmanOperator.apply_X_pow_self, RahmanOperator.eval_charPoly,
        RahmanOperator.scaledDeriv_c₀, RahmanOperator.scaledDeriv_c₁,
        RahmanOperator.scaledDeriv_c₂, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hz,
        one_pow, mul_one]
      have hval : (0 : ℂ) + (n : ℂ) * 1 * ((n : ℂ) / 2) +
          (n * (n - 1) : ℂ) / 2 * 0 * ((n : ℂ) / 2) ^ 2 =
          ((((n : ℝ) / 2) * (n : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hval, Complex.norm_of_nonneg (by positivity)]
    rw [hBP, hBXn, mul_assoc] at hB
    exact le_of_mul_le_mul_left hB hn_pos

/-- **Bernstein–Walsh circle growth inequality** deduced from the two-parameter $\mathcal{B}_n$
radial bound at the identity operator: if `P : ℂ[X]` has exact degree `n` and `1 ≤ R`, then
`P.circleMaxModulus R ≤ R ^ n * P.circleSupNorm`. -/
theorem circleMaxModulus_le_pow_mul_circleSupNorm {n : ℕ} {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) {R : ℝ} (hR : 1 ≤ R) :
    P.circleMaxModulus R ≤ R ^ n * P.circleSupNorm := by
  rcases eq_or_lt_of_le hR with rfl | hR_gt
  · rw [circleMaxModulus_one, one_pow, one_mul]
  · have hR_pos : 0 < R := by linarith
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    refine (circleMaxModulus_le_iff hR_pos.le).mpr fun w hw ↦ ?_
    let z : ℂ := w / (R : ℂ)
    have hz : ‖z‖ = 1 := by
      dsimp only [z]
      rw [norm_div, hw, Complex.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
    have h := norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le
      (RahmanOperator.id n) hP_deg.le (α := 0) (β := 0) (by simp) (by simp) zero_lt_one le_rfl
      hR_gt hz.ge
    rw [phiWeight_zero_both, zero_mul, add_zero, mul_zero, add_zero, RahmanOperator.id_apply,
      RahmanOperator.id_apply, eval_comp, eval_mul, eval_C, eval_X, mul_div_cancel₀ w hR_ne,
      eval_pow, eval_X, norm_pow, norm_pow, Complex.norm_of_nonneg hR_pos.le, hz, one_pow,
      div_one, one_mul, mul_one, circleMaxModulus_one] at h
    exact h

/-- **Erdős–Lax unit-circle derivative inequality**: if `P : ℂ[X]` has exact degree `n` and has no
zeros in the open unit disk `{w | ‖w‖ < 1}`, then
`P.derivative.circleSupNorm ≤ ((n : ℝ) / 2) * P.circleSupNorm`. -/
theorem circleSupNorm_derivative_le_erdos_lax {n : ℕ} {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) (hP_zero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) :
    P.derivative.circleSupNorm ≤ ((n : ℝ) / 2) * P.circleSupNorm := by
  have hdeg : ∀ j > n, P.coeff j = 0 := fun _ hj ↦
    coeff_eq_zero_of_degree_lt (hP_deg ▸ Nat.cast_lt.mpr hj)
  exact circleSupNorm_derivative_le_half_of_eval_ne_zero_ball hdeg hP_zero

/-- **Ankeny–Rivlin circle growth inequality**: if `P : ℂ[X]` has exact degree `n`, has no zeros in
the open unit disk `{w | ‖w‖ < 1}`, and `1 ≤ R`, then
`P.circleMaxModulus R ≤ ((R ^ n + 1) / 2) * P.circleSupNorm`. -/
theorem circleMaxModulus_le_ankeny_rivlin {n : ℕ} {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) (hP_zero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) :
    P.circleMaxModulus R ≤ ((R ^ n + 1) / 2) * P.circleSupNorm := by
  refine (circleMaxModulus_le_iff (by linarith : 0 ≤ R)).mpr fun z hz ↦ ?_
  have hz1 : 1 ≤ ‖z‖ := hz ▸ hR
  have h := (RahmanOperator.id n).norm_eval_apply_le_of_ne_zero_ball hP_deg hP_zero hz1
  rwa [RahmanOperator.id_apply, RahmanOperator.id_apply, RahmanOperator.id_c₀, eval_pow, eval_X,
    norm_pow, norm_one, hz] at h

/-- **Aziz–Rather compact two-parameter radial inequality**: if `P : ℂ[X]` has exact degree `n`,
`‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `1 < R`, and `1 ≤ ‖z‖`, then
`‖P.eval (R * z) - α * P.eval z + β * (((R + 1) / 2) ^ n - ‖α‖) * P.eval z‖ ≤
  ‖z‖ ^ n * ‖R ^ n - α + β * (((R + 1) / 2) ^ n - ‖α‖)‖ * P.circleSupNorm`. -/
theorem norm_eval_aziz_rather_le {n : ℕ} {P : ℂ[X]} (hP_deg : P.degree = (n : WithBot ℕ))
    {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖P.eval ((R : ℂ) * z) - α * P.eval z +
        β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) * P.eval z‖ ≤
      ‖z‖ ^ n * ‖(R : ℂ) ^ n - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ))‖ *
        P.circleSupNorm := by
  have h := norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le
    (RahmanOperator.id n) hP_deg.le hα hβ zero_lt_one le_rfl hR hz
  rw [RahmanOperator.id_apply, RahmanOperator.id_apply, RahmanOperator.id_apply, phiWeight_def,
    show (1 + 1 : ℝ) = 2 by norm_num, eval_comp, eval_mul, eval_C, eval_X, eval_comp,
    Complex.ofReal_one, C_1, one_mul, eval_X, eval_pow, eval_X, norm_pow, one_pow, div_one,
    one_mul, circleMaxModulus_one] at h
  have hlhs : P.eval ((R : ℂ) * z) +
      (β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) - α) * P.eval z =
      P.eval ((R : ℂ) * z) - α * P.eval z +
        β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) * P.eval z := by ring
  have hrhs : (R : ℂ) ^ n + (1 : ℂ) ^ n *
      (β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) - α) =
      (R : ℂ) ^ n - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) := by ring
  rw [hlhs, hrhs] at h
  exact h.trans_eq (by ring)

/-- Sharpness of `norm_eval_aziz_rather_le`: every monomial `P = C a * X ^ n` achieves equality at
every `R : ℝ` and `α, β, z : ℂ`. -/
theorem norm_eval_aziz_rather_C_mul_X_pow_eq (n : ℕ) (R : ℝ) (a α β z : ℂ) :
    ‖(C a * X ^ n).eval ((R : ℂ) * z) - α * (C a * X ^ n).eval z +
        β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) * (C a * X ^ n).eval z‖ =
      ‖z‖ ^ n * ‖(R : ℂ) ^ n - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ))‖ *
        (C a * X ^ n).circleSupNorm := by
  simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow, circleSupNorm_C_mul, circleSupNorm_X_pow,
    mul_one]
  have hfac : a * ((R : ℂ) ^ n * z ^ n) - α * (a * z ^ n) +
      β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) * (a * z ^ n) =
      z ^ n * ((R : ℂ) ^ n - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ))) * a := by ring
  rw [hfac, norm_mul, norm_mul, norm_pow]

/-- **Rahman's exterior $\mathcal{B}_n$ operator growth inequality** recovered via $R \to 1^+$ from
the two-parameter $\mathcal{B}_n$ radial maximum-modulus bound: for every `B : RahmanOperator n`,
`P : ℂ[X]` of exact degree `n`, and `z : ℂ` with `1 ≤ ‖z‖`,
`‖(B P).eval z‖ ≤ ‖(B (X ^ n)).eval z‖ * P.circleSupNorm`. -/
theorem norm_eval_apply_rahman_le {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B P).eval z‖ ≤ ‖(B (X ^ n)).eval z‖ * P.circleSupNorm :=
  norm_eval_apply_le_via_radial_limit B hP_deg.le hz

/-- **Rahman's exterior $\mathcal{B}_n$ operator inequality for nonvanishing-disk polynomials**: if
`P : ℂ[X]` has exact degree `n` and no zeros in `{w | ‖w‖ < 1}`, then for every
`B : RahmanOperator n` and `z : ℂ` with `1 ≤ ‖z‖`,
`‖(B P).eval z‖ ≤ (1 / 2) * (‖(B (X ^ n)).eval z‖ + ‖B.c₀‖) * P.circleSupNorm`. -/
theorem norm_eval_apply_rahman_le_of_ne_zero_ball {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) (hP_zero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B P).eval z‖ ≤ (1 / 2) * (‖(B (X ^ n)).eval z‖ + ‖B.c₀‖) * P.circleSupNorm :=
  (B.norm_eval_apply_le_of_ne_zero_ball hP_deg hP_zero hz).trans_eq (by ring)

/-! ### Joint Intended-Domain Second-Order Non-Vacuity Benchmark -/

/-- **Intended-domain second-order non-vacuity benchmark** for
`norm_eval_apply_comp_add_phiWeight_le` at degree `n = 2`: exhibits a genuine second-order
operator `B ∈ ℬ₂` with all three parameters `B.c₀, B.c₁, B.c₂` nonzero, a quadratic polynomial `F`
with one strictly interior root `1 / 4` (`‖1 / 4‖ < 1 / 2`) and one peripheral root `-1 / 2` on
`‖w‖ = 1 / 2`, a genuinely non-proportional quadratic polynomial `P` (`∀ c, P ≠ C c * F`) sharing
the peripheral factor `X + C (1 / 2)` and dominated by `F` on `‖w‖ = 1 / 2`, radii
`k = 1 / 2 < r = 3 / 4 < R = 2`, parameters `α = (3 + 4 * I) / 5` (`‖α‖ = 1`), `β = I / 2`
(`‖β‖ ≤ 1`), and exterior point `z = 1 + I` (`1 ≤ ‖z‖`), verifying all hypotheses jointly together
with the resulting radial operator domination inequality. -/
theorem comparison_intended_domain_degree_two_witness :
    let B : RahmanOperator 2 :=
      RahmanOperator.ofHalfPlaneRoots (by decide : 2 ≤ 2) 1 (-1) (-2) one_ne_zero
        (by norm_num) (by norm_num)
    let F : ℂ[X] := (X - C (1 / 4 : ℂ)) * (X + C (1 / 2 : ℂ))
    let P : ℂ[X] := C (1 / 3 : ℂ) * (X + C (1 / 8 : ℂ)) * (X + C (1 / 2 : ℂ))
    let k : ℝ := 1 / 2
    let r : ℝ := 3 / 4
    let R : ℝ := 2
    let α : ℂ := (3 + 4 * Complex.I) / 5
    let β : ℂ := Complex.I / 2
    let z : ℂ := 1 + Complex.I
    (B.c₀ ≠ 0 ∧ B.c₁ ≠ 0 ∧ B.c₂ ≠ 0) ∧
      (F.degree = (2 : WithBot ℕ) ∧ ∀ w : ℂ, F.eval w = 0 → ‖w‖ ≤ k) ∧
      (P.degree ≤ (2 : WithBot ℕ) ∧ ∀ c : ℂ, P ≠ C c * F) ∧
      (∀ w : ℂ, ‖w‖ = k → ‖P.eval w‖ ≤ ‖F.eval w‖) ∧
      (‖α‖ ≤ 1 ∧ ‖β‖ ≤ 1 ∧ 1 ≤ ‖z‖) ∧
      ‖(B (P.comp (C (R : ℂ) * X))).eval z +
          phiWeight 2 k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
        ‖(B (F.comp (C (R : ℂ) * X))).eval z +
          phiWeight 2 k R r α β * (B (F.comp (C (r : ℂ) * X))).eval z‖ := by
  dsimp only
  have hdeg_add : ∀ c : ℂ, (X + C c : ℂ[X]).degree = 1 := fun c ↦ by
    rw [show (X + C c : ℂ[X]) = X - C (-c) by rw [C_neg, sub_neg_eq_add], degree_X_sub_C]
  have hB_coeffs :
      (RahmanOperator.ofHalfPlaneRoots (by decide : 2 ≤ 2) 1 (-1) (-2) one_ne_zero
          (by norm_num) (by norm_num)).c₀ ≠ 0 ∧
        (RahmanOperator.ofHalfPlaneRoots (by decide : 2 ≤ 2) 1 (-1) (-2) one_ne_zero
          (by norm_num) (by norm_num)).c₁ ≠ 0 ∧
        (RahmanOperator.ofHalfPlaneRoots (by decide : 2 ≤ 2) 1 (-1) (-2) one_ne_zero
          (by norm_num) (by norm_num)).c₂ ≠ 0 := by
    rw [RahmanOperator.ofHalfPlaneRoots_c₀, RahmanOperator.ofHalfPlaneRoots_c₁,
      RahmanOperator.ofHalfPlaneRoots_c₂]
    norm_num
  have hF_deg : ((X - C (1 / 4 : ℂ)) * (X + C (1 / 2 : ℂ))).degree = (2 : WithBot ℕ) := by
    rw [degree_mul, degree_X_sub_C, hdeg_add]
    rfl
  have hF_roots : ∀ w : ℂ,
      ((X - C (1 / 4 : ℂ)) * (X + C (1 / 2 : ℂ))).eval w = 0 → ‖w‖ ≤ (1 / 2 : ℝ) := by
    intro w hw
    simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C, mul_eq_zero] at hw
    rcases hw with hw1 | hw2
    · rw [sub_eq_zero.mp hw1]
      norm_num
    · rw [eq_neg_of_add_eq_zero_left hw2, norm_neg]
      norm_num
  have hP_deg :
      (C (1 / 3 : ℂ) * (X + C (1 / 8 : ℂ)) * (X + C (1 / 2 : ℂ))).degree ≤ (2 : WithBot ℕ) := by
    rw [mul_assoc, degree_C_mul (by norm_num), degree_mul, hdeg_add, hdeg_add]
    rfl
  have hP_nonprop : ∀ c : ℂ,
      C (1 / 3 : ℂ) * (X + C (1 / 8 : ℂ)) * (X + C (1 / 2 : ℂ)) ≠
        C c * ((X - C (1 / 4 : ℂ)) * (X + C (1 / 2 : ℂ))) := by
    intro c hc
    have hev := congrArg (eval (1 / 4 : ℂ)) hc
    norm_num at hev
  have hle : ∀ w : ℂ, ‖w‖ = (1 / 2 : ℝ) →
      ‖(C (1 / 3 : ℂ) * (X + C (1 / 8 : ℂ)) * (X + C (1 / 2 : ℂ))).eval w‖ ≤
        ‖((X - C (1 / 4 : ℂ)) * (X + C (1 / 2 : ℂ))).eval w‖ := by
    intro w hw
    simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, norm_mul]
    have h13 : ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) := by norm_num
    have h18 : ‖(1 / 8 : ℂ)‖ = (1 / 8 : ℝ) := by norm_num
    have h14 : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
    have hup : ‖w + (1 / 8 : ℂ)‖ ≤ 5 / 8 := by
      linarith [norm_add_le w (1 / 8 : ℂ)]
    have hlow : (1 / 4 : ℝ) ≤ ‖w - (1 / 4 : ℂ)‖ := by
      linarith [norm_sub_norm_le w (1 / 4 : ℂ)]
    have hfac_le : ‖(1 / 3 : ℂ)‖ * ‖w + (1 / 8 : ℂ)‖ ≤ ‖w - (1 / 4 : ℂ)‖ := by
      rw [h13]
      linarith
    exact mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
  have hα : ‖((3 + 4 * Complex.I) / 5 : ℂ)‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re,
      Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    norm_num
  have hβ : ‖(Complex.I / 2 : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_I]
    norm_num
  have hz : 1 ≤ ‖(1 + Complex.I : ℂ)‖ := by
    rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im]
    norm_num
  refine ⟨hB_coeffs, ⟨hF_deg, hF_roots⟩, ⟨hP_deg, hP_nonprop⟩, hle, ⟨hα, hβ, hz⟩,
    norm_eval_apply_comp_add_phiWeight_le _ hF_deg (by norm_num) hF_roots hP_deg hle hα hβ
      (by norm_num) (by norm_num) hz⟩

end Papers.arxiv_1304_0067
