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
# Zero-Free Radial Operator Inequalities and Minimum-Modulus Refinements

This module formalizes the conjugate-reciprocal radial comparison and sum lemmas (Section 1,
Lemmas 1.3–1.4), the zero-free operator upper bounds and minimum-modulus refinements together with
their corollaries and binomial sharpness witnesses (Section 2, Theorems 2.6–2.7 and
Corollaries 2.8–2.9), and the classical zero-free specializations of Aziz–Dawood and Aziz–Rather
(Introduction, equations `(5)`, `(6)`, and `(8)`) from N. A. Rather and Suhail Gulzar, *"On an
Operator Preserving Inequalities between Polynomials"*, `arXiv:1304.0067v1` (*Adv. Inequal. Appl.*
**2** (2013), no. 1, 16–30), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_conjReverse_of_degree_le`,
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_conjReverse`.
- `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus_of_degree_le`,
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus`.
- `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_of_ne_zero_ball`.
- `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_max_sub_min_of_one_le_norm`,
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_max_sub_min`.
- `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_pow_div_le_max_sub_min`,
  `Papers.arxiv_1304_0067.erratum_corollary_c5_operator_extrema_counterexample`,
  `Papers.arxiv_1304_0067.erratum_corollary_c5_denominator_counterexample`.
- `Papers.arxiv_1304_0067.norm_eval_apply_comp_sub_le_max_sub_min`,
  `Papers.arxiv_1304_0067.exists_norm_eq_one_apply_comp_add_phiWeight_binomial_eq`,
  `Papers.arxiv_1304_0067.exists_norm_eq_one_apply_comp_sub_binomial_eq`.
- `Papers.arxiv_1304_0067.circleSupNorm_derivative_le_aziz_dawood`,
  `Papers.arxiv_1304_0067.circleMaxModulus_le_aziz_dawood`,
  `Papers.arxiv_1304_0067.norm_eval_aziz_rather_le_of_ne_zero_ball`,
  `Papers.arxiv_1304_0067.exists_norm_eq_aziz_rather_binomial_eq`,
  `Papers.arxiv_1304_0067.zeroFree_intended_domain_degree_two_witness`.

## Source correspondence

- Section 1, Lemma 1.3 (`main.tex:129-138`, Equations `(13)`–`(14)` in `arXiv:1304.0067v1`):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_conjReverse_of_degree_le`
  (for `P.degree ≤ n`) and
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_conjReverse` (exact degree
  `P.degree = n`).
- Section 1, Lemma 1.4 (`main.tex:149-155`, Equation `(15)`):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus_of_degree_le`
  and `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus`
  (valid for every `0 < k`, generalizing `k ≤ 1`).
- Section 2, Theorem 2.6 (`main.tex:336-344`, Equation `(29)`):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_of_ne_zero_ball` (valid for every
  `0 < k`, generalizing `k ≤ 1`).
- Section 2, Theorem 2.7 (`main.tex:362-371`, Equation `(31)`):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_max_sub_min_of_one_le_norm`
  (exterior degree-bounded form for `P.degree ≤ n` and `1 ≤ ‖z‖`) and
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_phiWeight_le_max_sub_min` (unit-circle
  exact-degree statement for `P.degree = n` and `‖z‖ = 1`, valid for every `0 < k`), with binomial
  sharpness witness
  `Papers.arxiv_1304_0067.exists_norm_eq_one_apply_comp_add_phiWeight_binomial_eq`.
- Section 2, Corollary 2.8 (`main.tex:419-430`, Equation `(37)`; see `README.md` for the
  formalization note):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_add_pow_div_le_max_sub_min` and counterexamples
  `Papers.arxiv_1304_0067.erratum_corollary_c5_operator_extrema_counterexample` and
  `Papers.arxiv_1304_0067.erratum_corollary_c5_denominator_counterexample`.
- Section 2, Corollary 2.9 (`main.tex:432-442`, Equation `(38)`):
  `Papers.arxiv_1304_0067.norm_eval_apply_comp_sub_le_max_sub_min` and extremal binomial sharpness
  witness `Papers.arxiv_1304_0067.exists_norm_eq_one_apply_comp_sub_binomial_eq`.
- Introduction, Equations `(5)` (`main.tex:71-73`), `(6)` (`main.tex:74-76`), and `(8)`
  (`main.tex:83-88`):
  `Papers.arxiv_1304_0067.circleSupNorm_derivative_le_aziz_dawood`,
  `Papers.arxiv_1304_0067.circleMaxModulus_le_aziz_dawood`,
  `Papers.arxiv_1304_0067.norm_eval_aziz_rather_le_of_ne_zero_ball`, and sharpness witness
  `Papers.arxiv_1304_0067.exists_norm_eq_aziz_rather_binomial_eq`, together with the concrete
  degree-`2` benchmark `Papers.arxiv_1304_0067.zeroFree_intended_domain_degree_two_witness`.
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_1304_0067

/-! ### Private Algebraic and Phase-Alignment Helpers -/

private lemma coeff_comp_C_mul_X_zf (Q : ℂ[X]) (c : ℂ) (j : ℕ) :
    (Q.comp (C c * X)).coeff j = Q.coeff j * c ^ j := by
  induction Q using Polynomial.induction_on' with
  | add g₁ g₂ hg₁ hg₂ => simp [add_comp, hg₁, hg₂, add_mul]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with hjm
    · subst hjm; ring
    · simp

private lemma apply_C_mul_zf (n : ℕ) (B : RahmanOperator n) (c : ℂ) (Q : ℂ[X]) :
    B (C c * Q) = C c * B Q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

private lemma comp_C_inv_sq_mul_X_comp (Q : ℂ[X]) (k t : ℂ) :
    (Q.comp (C ((k ^ 2)⁻¹) * X)).comp (C t * X) = Q.comp (C (t / k ^ 2) * X) := by
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_eq_div]

private lemma eval_apply_C_mul_comp_add_mul_zf {n : ℕ} (B : RahmanOperator n) (c φ : ℂ) (Q : ℂ[X])
    (s₁ s₂ z : ℂ) :
    (B ((C c * Q).comp (C s₁ * X))).eval z +
        φ * (B ((C c * Q).comp (C s₂ * X))).eval z =
      c * ((B (Q.comp (C s₁ * X))).eval z +
        φ * (B (Q.comp (C s₂ * X))).eval z) := by
  rw [mul_comp, C_comp, apply_C_mul_zf, mul_comp, C_comp, apply_C_mul_zf, eval_mul, eval_C,
    eval_mul, eval_C]
  ring

private lemma eval_apply_C_mul_X_pow_comp_add_mul_zf {n : ℕ} (B : RahmanOperator n) (c φ : ℂ)
    (s₁ s₂ z : ℂ) :
    (B ((C c * X ^ n).comp (C s₁ * X))).eval z +
        φ * (B ((C c * X ^ n).comp (C s₂ * X))).eval z =
      c * (s₁ ^ n + s₂ ^ n * φ) * (B (X ^ n)).eval z := by
  have hpow : ∀ t : ℂ, (X ^ n : ℂ[X]).comp (C t * X) = C (t ^ n) * X ^ n := fun t ↦ by
    rw [pow_comp, X_comp, mul_pow, C_pow]
  rw [eval_apply_C_mul_comp_add_mul_zf, hpow s₁, hpow s₂, apply_C_mul_zf, apply_C_mul_zf,
    eval_mul, eval_C, eval_mul, eval_C]
  ring

private lemma conjReverse_comp_inv_sq_degree_and_roots {n : ℕ} {P : ℂ[X]}
    (hP_deg : P.degree ≤ (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k)
    (hP_zero : ∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) :
    ((P.conjReverse n).comp (C (((k : ℂ) ^ 2)⁻¹) * X)).degree = (n : WithBot ℕ) ∧
      ∀ w : ℂ, ((P.conjReverse n).comp (C (((k : ℂ) ^ 2)⁻¹) * X)).eval w = 0 → ‖w‖ ≤ k := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hP_coeff : ∀ j > n, P.coeff j = 0 := fun j hj ↦
    coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hP_deg (WithBot.coe_lt_coe.mpr hj))
  have hP0_ne : P.eval 0 ≠ 0 := hP_zero 0 (by simp [hk])
  let Q : ℂ[X] := P.conjReverse n
  refine ⟨le_antisymm ((degree_le_iff_coeff_zero _ _).mpr fun j hj ↦ ?_) (le_degree_of_ne_zero ?_),
    fun w hw ↦ ?_⟩
  · have hjn : n < j := WithBot.coe_lt_coe.mp hj
    rw [coeff_comp_C_mul_X_zf, coeff_conjReverse_eq_zero_of_gt hjn, zero_mul]
  · rw [coeff_comp_C_mul_X_zf]
    have hQn : Q.coeff n ≠ 0 := by
      dsimp only [Q]
      rw [coeff_conjReverse, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
      exact star_ne_zero.mpr hP0_ne
    exact mul_ne_zero hQn (pow_ne_zero n (inv_ne_zero (pow_ne_zero 2 hk_ne)))
  · rw [eval_comp, eval_mul, eval_C, eval_X] at hw
    have hinv_le := norm_le_inv_of_isRoot_conjReverse hP_coeff hk hP_zero hw
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le] at hinv_le
    have hmul := mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hk.le 2)
    have h1 : (k ^ 2) * ((k ^ 2)⁻¹ * ‖w‖) = ‖w‖ := by field_simp [hk.ne']
    have h2 : (k ^ 2) * k⁻¹ = k := by field_simp [hk.ne']
    linarith

private lemma eval_apply_sub_C_comp_add_mul {n : ℕ} (B : RahmanOperator n) (P : ℂ[X]) (c φ : ℂ)
    (R r : ℝ) (z : ℂ) :
    (B ((P - C c).comp (C (R : ℂ) * X))).eval z +
        φ * (B ((P - C c).comp (C (r : ℂ) * X))).eval z =
      ((B (P.comp (C (R : ℂ) * X))).eval z + φ * (B (P.comp (C (r : ℂ) * X))).eval z) -
        c * B.c₀ * ((1 : ℂ) + φ) := by
  simp only [sub_comp, C_comp, map_sub, B.apply_C, eval_sub, eval_C]
  ring

private lemma eval_apply_conjReverse_sub_C_comp_add_mul {n : ℕ} (B : RahmanOperator n) (P : ℂ[X])
    (c φ : ℂ) (k R r : ℝ) (z : ℂ) :
    (B (((P - C c).conjReverse n).comp (C ((R : ℂ) / (k : ℂ) ^ 2) * X))).eval z +
        φ * (B (((P - C c).conjReverse n).comp (C ((r : ℂ) / (k : ℂ) ^ 2) * X))).eval z =
      ((B ((P.conjReverse n).comp (C ((R : ℂ) / (k : ℂ) ^ 2) * X))).eval z +
        φ * (B ((P.conjReverse n).comp (C ((r : ℂ) / (k : ℂ) ^ 2) * X))).eval z) -
      starRingEnd ℂ c *
        ((((R : ℂ) ^ n + (r : ℂ) ^ n * φ) * (B (X ^ n)).eval z) / ((k : ℂ) ^ 2) ^ n) := by
  have hcr : (P - C c).conjReverse n = P.conjReverse n - C (starRingEnd ℂ c) * X ^ n := by
    rw [conjReverse_sub, conjReverse_C, ← C_mul_X_pow_eq_monomial]
  rw [hcr, sub_comp, sub_comp, map_sub, map_sub, eval_sub, eval_sub]
  have hpow := eval_apply_C_mul_X_pow_comp_add_mul_zf B (starRingEnd ℂ c) φ
    ((R : ℂ) / (k : ℂ) ^ 2) ((r : ℂ) / (k : ℂ) ^ 2) z
  have hdiv : (((R : ℂ) / (k : ℂ) ^ 2) ^ n + ((r : ℂ) / (k : ℂ) ^ 2) ^ n * φ) =
      ((R : ℂ) ^ n + (r : ℂ) ^ n * φ) / ((k : ℂ) ^ 2) ^ n := by
    rw [div_pow, div_pow, div_mul_eq_mul_div, add_div]
  rw [hdiv] at hpow
  linear_combination -hpow

private lemma exists_norm_eq_and_norm_sub_conj_mul_eq (u v : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ μ : ℂ, ‖μ‖ = t ∧ ‖u - starRingEnd ℂ μ * v‖ = |‖u‖ - t * ‖v‖| := by
  by_cases hu : u = 0
  · refine ⟨(t : ℂ), Complex.norm_of_nonneg ht, ?_⟩
    rw [hu, zero_sub, norm_neg, Complex.conj_ofReal, norm_mul, Complex.norm_of_nonneg ht,
      norm_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg ht (norm_nonneg v))]
  · by_cases hv : v = 0
    · refine ⟨(t : ℂ), Complex.norm_of_nonneg ht, ?_⟩
      rw [hv, mul_zero, sub_zero, norm_zero, mul_zero, sub_zero, abs_of_nonneg (norm_nonneg u)]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let eu : ℂ := u / (‖u‖ : ℂ)
      let ev : ℂ := v / (‖v‖ : ℂ)
      have heu_norm : ‖eu‖ = 1 := by
        dsimp only [eu]
        rw [norm_div, Complex.norm_of_nonneg hu_pos.le, div_self hu_pos.ne']
      have hev_norm : ‖ev‖ = 1 := by
        dsimp only [ev]
        rw [norm_div, Complex.norm_of_nonneg hv_pos.le, div_self hv_pos.ne']
      have hev_ne : ev ≠ 0 := norm_ne_zero_iff.mp (hev_norm.symm ▸ one_ne_zero)
      let ω : ℂ := eu / ev
      have hω_norm : ‖ω‖ = 1 := by rw [norm_div, heu_norm, hev_norm, div_one]
      refine ⟨(t : ℂ) * starRingEnd ℂ ω, ?_, ?_⟩
      · rw [norm_mul, Complex.norm_of_nonneg ht, Complex.norm_conj, hω_norm, mul_one]
      · have hu_eq : u = (‖u‖ : ℂ) * eu :=
          (mul_div_cancel₀ u (Complex.ofReal_ne_zero.mpr hu_pos.ne')).symm
        have hv_eq : v = (‖v‖ : ℂ) * ev :=
          (mul_div_cancel₀ v (Complex.ofReal_ne_zero.mpr hv_pos.ne')).symm
        have hω_mul : ω * ev = eu := div_mul_cancel₀ eu hev_ne
        have hsub : u - starRingEnd ℂ ((t : ℂ) * starRingEnd ℂ ω) * v =
            ((‖u‖ - t * ‖v‖ : ℝ) : ℂ) * eu := by
          conv_lhs => rw [map_mul, Complex.conj_ofReal, Complex.conj_conj, hu_eq, hv_eq]
          calc
            (‖u‖ : ℂ) * eu - (t : ℂ) * ω * ((‖v‖ : ℂ) * ev)
              = (‖u‖ : ℂ) * eu - (t : ℂ) * (‖v‖ : ℂ) * (ω * ev) := by ring
            _ = ((‖u‖ - t * ‖v‖ : ℝ) : ℂ) * eu := by rw [hω_mul]; push_cast; ring
        rw [hsub, norm_mul, heu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma le_of_forall_gt_one_mul_le_nonneg {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ρ : ℝ, 1 < ρ → a ≤ ρ * b) : a ≤ b := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa using h 2 one_lt_two
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hρ := h (1 + ε / b) (by linarith [div_pos hε hb_pos])
    have hid : (1 + ε / b) * b = b + ε := by field_simp [hb_pos.ne']
    linarith

private lemma le_of_forall_Ioo_zero_one_mul_le {a d : ℝ}
    (h : ∀ t : ℝ, 0 < t → t < 1 → a ≤ t * d) : a ≤ d := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t : ℝ := max (1 / 2) (1 - ε / (|d| + 1))
  have hd1_pos : 0 < |d| + 1 := by positivity
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt : t < 1 := max_lt (by norm_num) (by linarith [div_pos hε hd1_pos])
  have h1 : 1 - t ≤ ε / (|d| + 1) := by
    linarith [le_max_right (1 / 2) (1 - ε / (|d| + 1))]
  have h2 : (1 - t) * |d| ≤ ε := by
    calc (1 - t) * |d| ≤ (ε / (|d| + 1)) * (|d| + 1) :=
          mul_le_mul h1 (by linarith) (abs_nonneg d) (div_pos hε hd1_pos).le
      _ = ε := div_mul_cancel₀ ε hd1_pos.ne'
  have h3 : t * d - d ≤ (1 - t) * |d| := by
    rw [show t * d - d = (1 - t) * (-d) by ring]
    exact mul_le_mul_of_nonneg_left (neg_le_abs d) (sub_nonneg.mpr ht_lt.le)
  linarith [h t ht_pos ht_lt]

private lemma binomial_degree_and_ne_zero_ball {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk1 : k ≤ 1)
    {a b : ℂ} (ha : a ≠ 0) (hab : ‖a‖ = ‖b‖) :
    (C a * X ^ n + C b).degree = (n : WithBot ℕ) ∧
      ∀ w : ℂ, ‖w‖ < k → (C a * X ^ n + C b).eval w ≠ 0 := by
  have hdeg_left : (C a * X ^ n).degree = (n : WithBot ℕ) := by
    rw [degree_C_mul ha, degree_X_pow]
  have h0n : (0 : WithBot ℕ) < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr (by omega : 0 < n)
  have hlt : (C b).degree < (C a * X ^ n).degree :=
    degree_C_le.trans_lt (hdeg_left.symm ▸ h0n)
  refine ⟨(degree_add_eq_left_of_degree_lt hlt).trans hdeg_left, fun w hw h0 ↦ ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h0
  have heq := congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [norm_mul, norm_pow, norm_neg, ← hab] at heq
  have hw1 : ‖w‖ < 1 := hw.trans_le hk1
  have hpow_lt : ‖w‖ ^ n < 1 := by
    simpa using pow_lt_pow_left₀ hw1 (norm_nonneg w) (by omega : n ≠ 0)
  nlinarith [norm_pos_iff.mpr ha, mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) hpow_lt]

/-! ### Conjugate-Reciprocal Comparison and Sum Inequalities for $\mathcal{B}_n$ Operators -/

/-- **Degree-bounded conjugate-reciprocal radial operator comparison**: if `P : ℂ[X]` has degree at
most `n` and no zeros in the open disk `{w | ‖w‖ < k}` (`0 < k`), then for every
`B : RahmanOperator n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `k ≤ r < R`, and `1 ≤ ‖z‖`,
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖ ≤
  k ^ n * ‖(B ((P.conjReverse n).comp (C (R / k ^ 2) * X))).eval z +
    phiWeight n k R r α β * (B ((P.conjReverse n).comp (C (r / k ^ 2) * X))).eval z‖`. -/
theorem norm_eval_apply_comp_add_phiWeight_le_conjReverse_of_degree_le {n : ℕ}
    (B : RahmanOperator n) {P : ℂ[X]} (hP_deg : P.degree ≤ (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k)
    (hP_zero : ∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {R r : ℝ} (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      k ^ n *
        ‖(B ((P.conjReverse n).comp (C ((R : ℂ) / (k : ℂ) ^ 2) * X))).eval z +
          phiWeight n k R r α β *
            (B ((P.conjReverse n).comp (C ((r : ℂ) / (k : ℂ) ^ 2) * X))).eval z‖ := by
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hkn_pos : 0 < k ^ n := pow_pos hk n
  obtain ⟨hQ_deg, hQ_roots⟩ := conjReverse_comp_inv_sq_degree_and_roots hP_deg hk hP_zero
  let Q_inv : ℂ[X] := (P.conjReverse n).comp (C (((k : ℂ) ^ 2)⁻¹) * X)
  let F : ℂ[X] := C ((k : ℂ) ^ n) * Q_inv
  have hF_deg : F.degree = (n : WithBot ℕ) := (degree_C_mul (pow_ne_zero n hk_ne)).trans hQ_deg
  have hF_roots : ∀ w : ℂ, F.eval w = 0 → ‖w‖ ≤ k := fun w hw ↦ by
    simp only [F, eval_mul, eval_C, mul_eq_zero, pow_ne_zero n hk_ne, false_or] at hw
    exact hQ_roots w hw
  have hle : ∀ w : ℂ, ‖w‖ = k → ‖P.eval w‖ ≤ ‖F.eval w‖ := fun w hw ↦ by
    have hFw : ‖F.eval w‖ = ‖P.eval w‖ := by
      dsimp only [F, Q_inv]
      rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, inv_mul_eq_div, norm_mul,
        norm_pow, Complex.norm_of_nonneg hk.le, norm_eval_conjReverse_div_sq hP_deg hk hw,
        mul_div_cancel₀ _ hkn_pos.ne']
    exact hFw.symm.le
  have hmain := norm_eval_apply_comp_add_phiWeight_le B hF_deg hk hF_roots hP_deg hle hα hβ hkr
    hrR hz
  dsimp only [F, Q_inv] at hmain
  rw [eval_apply_C_mul_comp_add_mul_zf, comp_C_inv_sq_mul_X_comp, comp_C_inv_sq_mul_X_comp,
    norm_mul, norm_pow, Complex.norm_of_nonneg hk.le] at hmain
  exact hmain

/-- **Conjugate-reciprocal radial operator comparison** (Section 1, Lemma 1.3, `main.tex:129-138`)
for polynomials of exact degree `n` zero-free in `{w | ‖w‖ < k}` (`0 < k`): for every
`B : RahmanOperator n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `k ≤ r < R`, and `1 ≤ ‖z‖`,
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖ ≤
  k ^ n * ‖(B ((P.conjReverse n).comp (C (R / k ^ 2) * X))).eval z +
    phiWeight n k R r α β * (B ((P.conjReverse n).comp (C (r / k ^ 2) * X))).eval z‖`. -/
theorem norm_eval_apply_comp_add_phiWeight_le_conjReverse {n : ℕ} (B : RahmanOperator n)
    {P : ℂ[X]} (hP_deg : P.degree = (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k)
    (hP_zero : ∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {R r : ℝ} (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      k ^ n *
        ‖(B ((P.conjReverse n).comp (C ((R : ℂ) / (k : ℂ) ^ 2) * X))).eval z +
          phiWeight n k R r α β *
            (B ((P.conjReverse n).comp (C ((r : ℂ) / (k : ℂ) ^ 2) * X))).eval z‖ :=
  norm_eval_apply_comp_add_phiWeight_le_conjReverse_of_degree_le B hP_deg.le hk hP_zero hα hβ hkr
    hrR hz

/-- **Degree-bounded radial sum inequality** for `B : RahmanOperator n` and conjugate-reciprocal
reflection across `‖w‖ = k`: if `P : ℂ[X]` has degree at most `n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`,
`0 < k ≤ r < R`, and `1 ≤ ‖z‖`, then
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖ +
  k ^ n * ‖(B ((P.conjReverse n).comp (C (R / k ^ 2) * X))).eval z +
    phiWeight n k R r α β * (B ((P.conjReverse n).comp (C (r / k ^ 2) * X))).eval z‖ ≤
  (‖B.c₀‖ * ‖1 + phiWeight n k R r α β‖ +
    (‖(B (X ^ n)).eval z‖ / k ^ n) * ‖R ^ n + r ^ n * phiWeight n k R r α β‖) *
    P.circleMaxModulus k`. -/
theorem norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus_of_degree_le {n : ℕ}
    (B : RahmanOperator n) {P : ℂ[X]} (hP_deg : P.degree ≤ (n : WithBot ℕ)) {α β : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {k R r : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ +
      k ^ n *
        ‖(B ((P.conjReverse n).comp (C ((R : ℂ) / (k : ℂ) ^ 2) * X))).eval z +
          phiWeight n k R r α β *
            (B ((P.conjReverse n).comp (C ((r : ℂ) / (k : ℂ) ^ 2) * X))).eval z‖ ≤
      (‖B.c₀‖ * ‖(1 : ℂ) + phiWeight n k R r α β‖ +
        (‖(B (X ^ n)).eval z‖ / k ^ n) *
          ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖) *
        P.circleMaxModulus k := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · set φ : ℂ := phiWeight n k R r α β
    set M : ℝ := P.circleMaxModulus k
    have hM_pos : 0 < M := circleMaxModulus_pos_of_ne_zero hP0 hk
    have hkn_pos : 0 < k ^ n := pow_pos hk n
    let Q_inv : ℂ[X] := (P.conjReverse n).comp (C (((k : ℂ) ^ 2)⁻¹) * X)
    have hQ_inv_deg : Q_inv.degree ≤ (n : WithBot ℕ) :=
      (degree_le_iff_coeff_zero _ _).mpr fun j hj ↦ by
        have hjn : n < j := WithBot.coe_lt_coe.mp hj
        rw [coeff_comp_C_mul_X_zf, coeff_conjReverse_eq_zero_of_gt hjn, zero_mul]
    set uP : ℂ := (B (P.comp (C (R : ℂ) * X))).eval z + φ * (B (P.comp (C (r : ℂ) * X))).eval z
    set uQ : ℂ := (B ((P.conjReverse n).comp (C ((R : ℂ) / (k : ℂ) ^ 2) * X))).eval z +
      φ * (B ((P.conjReverse n).comp (C ((r : ℂ) / (k : ℂ) ^ 2) * X))).eval z
    let V : ℂ := (M : ℂ) * ((((R : ℂ) ^ n + (r : ℂ) ^ n * φ) * (B (X ^ n)).eval z) /
      ((k : ℂ) ^ 2) ^ n)
    have hV_norm : ‖V‖ = (1 / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * φ‖ *
        ‖(B (X ^ n)).eval z‖ * (M / k ^ n) := by
      dsimp only [V]
      rw [norm_mul, Complex.norm_of_nonneg hM_pos.le, norm_div, norm_mul, norm_pow, norm_pow,
        Complex.norm_of_nonneg hk.le]
      field_simp [hk.ne', hkn_pos.ne']
      ring
    have huQ_le : ‖uQ‖ ≤ ‖V‖ := by
      have hc2 := norm_eval_apply_comp_add_phiWeight_le_circleMaxModulus_of_degree_le B hQ_inv_deg
        hα hβ hk hkr hrR hz
      dsimp only [Q_inv] at hc2
      rw [comp_C_inv_sq_mul_X_comp, comp_C_inv_sq_mul_X_comp,
        circleMaxModulus_conjReverse_comp_inv_sq hP_deg hk] at hc2
      exact hc2.trans_eq hV_norm.symm
    have hC_nn : 0 ≤ (‖B.c₀‖ * ‖(1 : ℂ) + φ‖ +
        (‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * φ‖) * M := by positivity
    refine le_of_forall_gt_one_mul_le_nonneg hC_nn fun ρ hρ ↦ ?_
    have hρ_nn : 0 ≤ ρ := by linarith
    obtain ⟨μ, hμ_norm, hμ_align⟩ := exists_norm_eq_and_norm_sub_conj_mul_eq uQ V hρ_nn
    let F_μ : ℂ[X] := P - C (μ * (M : ℂ))
    have hF_deg : F_μ.degree ≤ (n : WithBot ℕ) :=
      (degree_sub_le _ _).trans
        (max_le hP_deg (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))
    have hF_zero : ∀ w : ℂ, ‖w‖ < k → F_μ.eval w ≠ 0 := fun w hw h0 ↦ by
      have hPw : P.eval w = μ * (M : ℂ) := sub_eq_zero.mp (by simpa [F_μ] using h0)
      have hle_M : ‖P.eval w‖ ≤ M := norm_eval_le_circleMaxModulus_of_norm_le hw.le
      have hgt_M : M < ‖μ * (M : ℂ)‖ := by
        rw [norm_mul, hμ_norm, Complex.norm_of_nonneg hM_pos.le]
        exact lt_mul_of_one_lt_left hM_pos hρ
      linarith [hPw ▸ hle_M]
    have hl3 := norm_eval_apply_comp_add_phiWeight_le_conjReverse_of_degree_le B hF_deg hk hF_zero
      hα hβ hkr hrR hz
    dsimp only [F_μ] at hl3
    rw [eval_apply_sub_C_comp_add_mul, eval_apply_conjReverse_sub_C_comp_add_mul] at hl3
    have hconj_eq : starRingEnd ℂ (μ * (M : ℂ)) *
        ((((R : ℂ) ^ n + (r : ℂ) ^ n * φ) * (B (X ^ n)).eval z) / ((k : ℂ) ^ 2) ^ n) =
        starRingEnd ℂ μ * V := by
      dsimp only [V]
      rw [map_mul, Complex.conj_ofReal, mul_assoc]
    rw [hconj_eq] at hl3
    have hlhs_sub : ‖uP‖ - ρ * ‖B.c₀‖ * ‖(1 : ℂ) + φ‖ * M ≤
        ‖uP - μ * (M : ℂ) * B.c₀ * ((1 : ℂ) + φ)‖ := by
      have htri := norm_sub_norm_le uP (μ * (M : ℂ) * B.c₀ * ((1 : ℂ) + φ))
      have hnorm_sub : ‖μ * (M : ℂ) * B.c₀ * ((1 : ℂ) + φ)‖ =
          ρ * ‖B.c₀‖ * ‖(1 : ℂ) + φ‖ * M := by
        rw [norm_mul, norm_mul, norm_mul, hμ_norm, Complex.norm_of_nonneg hM_pos.le]; ring
      linarith
    have hrhs_eq : ‖uQ - starRingEnd ℂ μ * V‖ = ρ * ‖V‖ - ‖uQ‖ := by
      have hle_ρV : ‖uQ‖ ≤ ρ * ‖V‖ :=
        huQ_le.trans (le_mul_of_one_le_left (norm_nonneg V) hρ.le)
      rw [hμ_align, abs_of_nonpos (by linarith)]; ring
    rw [hrhs_eq] at hl3
    have hknV : k ^ n * (ρ * ‖V‖ - ‖uQ‖) =
        ρ * ((‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * φ‖ * M) -
          k ^ n * ‖uQ‖ := by
      rw [hV_norm]
      field_simp [hkn_pos.ne']
    linarith

/-- **Radial sum inequality** (Section 1, Lemma 1.4, `main.tex:149-155`) for `B : RahmanOperator n`
on polynomials of exact degree `n`: if `P.degree = n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `0 < k ≤ r < R`, and
`1 ≤ ‖z‖`, then
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖ +
  k ^ n * ‖(B ((P.conjReverse n).comp (C (R / k ^ 2) * X))).eval z +
    phiWeight n k R r α β * (B ((P.conjReverse n).comp (C (r / k ^ 2) * X))).eval z‖ ≤
  (‖B.c₀‖ * ‖1 + phiWeight n k R r α β‖ +
    (‖(B (X ^ n)).eval z‖ / k ^ n) * ‖R ^ n + r ^ n * phiWeight n k R r α β‖) *
    P.circleMaxModulus k`. -/
theorem norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus {n : ℕ} (B : RahmanOperator n)
    {P : ℂ[X]} (hP_deg : P.degree = (n : WithBot ℕ)) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {k R r : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ +
      k ^ n *
        ‖(B ((P.conjReverse n).comp (C ((R : ℂ) / (k : ℂ) ^ 2) * X))).eval z +
          phiWeight n k R r α β *
            (B ((P.conjReverse n).comp (C ((r : ℂ) / (k : ℂ) ^ 2) * X))).eval z‖ ≤
      (‖B.c₀‖ * ‖(1 : ℂ) + phiWeight n k R r α β‖ +
        (‖(B (X ^ n)).eval z‖ / k ^ n) *
          ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖) *
        P.circleMaxModulus k :=
  norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus_of_degree_le B hP_deg.le hα hβ hk hkr
    hrR hz

/-! ### Zero-Free Exterior Upper Bound and Minimum-Modulus Refinement -/

/-- **Two-parameter zero-free radial operator inequality** (Section 2, Theorem 2.6,
`main.tex:336-344`): if `P : ℂ[X]` has exact degree `n` and no zeros in `{w | ‖w‖ < k}` (`0 < k`),
then for every `B : RahmanOperator n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `k ≤ r < R`, and `1 ≤ ‖z‖`,
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖ ≤
  (1 / 2) * ((‖(B (X ^ n)).eval z‖ / k ^ n) * ‖R ^ n + r ^ n * phiWeight n k R r α β‖ +
    ‖1 + phiWeight n k R r α β‖ * ‖B.c₀‖) * P.circleMaxModulus k`. -/
theorem norm_eval_apply_comp_add_phiWeight_le_of_ne_zero_ball {n : ℕ} (B : RahmanOperator n)
    {P : ℂ[X]} (hP_deg : P.degree = (n : WithBot ℕ)) {k : ℝ}
    (hP_zero : ∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {R r : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      (1 / 2) *
        ((‖(B (X ^ n)).eval z‖ / k ^ n) *
            ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ +
          ‖(1 : ℂ) + phiWeight n k R r α β‖ * ‖B.c₀‖) *
        P.circleMaxModulus k := by
  have h1 := norm_eval_apply_comp_add_phiWeight_le_conjReverse B hP_deg hk hP_zero hα hβ hkr hrR hz
  have h2 := norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus B hP_deg hα hβ hk hkr hrR hz
  have hcomm :
      (‖B.c₀‖ * ‖(1 : ℂ) + phiWeight n k R r α β‖ +
          (‖(B (X ^ n)).eval z‖ / k ^ n) *
            ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖) *
        P.circleMaxModulus k =
      ((‖(B (X ^ n)).eval z‖ / k ^ n) *
          ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ +
        ‖(1 : ℂ) + phiWeight n k R r α β‖ * ‖B.c₀‖) *
        P.circleMaxModulus k := by ring
  linarith

/-- **Degree-bounded exterior minimum-modulus refinement** for zero-free polynomials: if
`P : ℂ[X]` has degree at most `n` and no zeros in `{w | ‖w‖ < k}` (`0 < k`), then for every
`B : RahmanOperator n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `k ≤ r < R`, and `1 ≤ ‖z‖`,
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖` is at
most `(1 / 2)` times the difference between the `P.circleMaxModulus k` and `P.circleMinModulus k`
weighted bounds. -/
theorem norm_eval_apply_comp_add_phiWeight_le_max_sub_min_of_one_le_norm {n : ℕ}
    (B : RahmanOperator n) {P : ℂ[X]} (hP_deg : P.degree ≤ (n : WithBot ℕ)) {k : ℝ}
    (hP_zero : ∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {R r : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      (1 / 2) *
        (((‖(B (X ^ n)).eval z‖ / k ^ n) *
              ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ +
            ‖(1 : ℂ) + phiWeight n k R r α β‖ * ‖B.c₀‖) *
          P.circleMaxModulus k -
        ((‖(B (X ^ n)).eval z‖ / k ^ n) *
              ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ -
            ‖(1 : ℂ) + phiWeight n k R r α β‖ * ‖B.c₀‖) *
          P.circleMinModulus k) := by
  set φ : ℂ := phiWeight n k R r α β
  set m : ℝ := P.circleMinModulus k
  have hsum := norm_eval_apply_comp_add_conjReverse_le_circleMaxModulus_of_degree_le B hP_deg hα
    hβ hk hkr hrR hz
  have hsum_comm :
      (‖B.c₀‖ * ‖(1 : ℂ) + φ‖ +
          (‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * φ‖) *
        P.circleMaxModulus k =
      ((‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * φ‖ +
        ‖(1 : ℂ) + φ‖ * ‖B.c₀‖) * P.circleMaxModulus k := by ring
  have hm_nn : 0 ≤ m := circleMinModulus_nonneg k P
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · rw [← hm0]
    have hl3 := norm_eval_apply_comp_add_phiWeight_le_conjReverse_of_degree_le B hP_deg hk hP_zero
      hα hβ hkr hrR hz
    linarith
  · have hm_pos' : 0 < m := hm_pos
    have hkn_pos : 0 < k ^ n := pow_pos hk n
    have hP_sphere : ∀ w : ℂ, ‖w‖ = k → P.eval w ≠ 0 :=
      (circleMinModulus_pos_iff hk.le).mp hm_pos'
    have hP_closed : ∀ w : ℂ, ‖w‖ ≤ k → P.eval w ≠ 0 := fun w hw ↦ by
      rcases lt_or_eq_of_le hw with hlt | heq
      · exact hP_zero w hlt
      · exact hP_sphere w heq
    obtain ⟨hQ_deg, hQ_roots⟩ := conjReverse_comp_inv_sq_degree_and_roots hP_deg hk hP_zero
    set uP : ℂ := (B (P.comp (C (R : ℂ) * X))).eval z + φ * (B (P.comp (C (r : ℂ) * X))).eval z
    set uQ : ℂ := (B ((P.conjReverse n).comp (C ((R : ℂ) / (k : ℂ) ^ 2) * X))).eval z +
      φ * (B ((P.conjReverse n).comp (C ((r : ℂ) / (k : ℂ) ^ 2) * X))).eval z
    let Vm : ℂ := (m : ℂ) * ((((R : ℂ) ^ n + (r : ℂ) ^ n * φ) * (B (X ^ n)).eval z) /
      ((k : ℂ) ^ 2) ^ n)
    have hVm_norm : ‖Vm‖ =
        (‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * φ‖ * (m / k ^ n) := by
      dsimp only [Vm]
      rw [norm_mul, Complex.norm_of_nonneg hm_pos'.le, norm_div, norm_mul, norm_pow, norm_pow,
        Complex.norm_of_nonneg hk.le]
      field_simp [hk.ne', hkn_pos.ne']
      ring
    have hVm_le : ‖Vm‖ ≤ ‖uQ‖ := by
      have hc3 := mul_circleMinModulus_le_norm_eval_apply_comp_add_phiWeight B hQ_deg hk hQ_roots
        hα hβ hkr hrR hz
      rw [comp_C_inv_sq_mul_X_comp, comp_C_inv_sq_mul_X_comp,
        circleMinModulus_conjReverse_comp_inv_sq hP_deg hk] at hc3
      exact hVm_norm.trans_le hc3
    have hdiff_le : ‖uP‖ - k ^ n * ‖uQ‖ ≤
        (‖(1 : ℂ) + φ‖ * ‖B.c₀‖ -
          (‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * φ‖) * m := by
      refine le_of_forall_Ioo_zero_one_mul_le fun t ht_pos ht_lt ↦ ?_
      obtain ⟨δ, hδ_norm, hδ_align⟩ := exists_norm_eq_and_norm_sub_conj_mul_eq uQ Vm ht_pos.le
      let H : ℂ[X] := P - C (δ * (m : ℂ))
      have hH_deg : H.degree ≤ (n : WithBot ℕ) :=
        (degree_sub_le _ _).trans
          (max_le hP_deg (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))))
      have hH_zero : ∀ w : ℂ, ‖w‖ < k → H.eval w ≠ 0 := fun w hw h0 ↦ by
        have hPw : P.eval w = δ * (m : ℂ) := sub_eq_zero.mp (by simpa [H] using h0)
        have hge_m : m ≤ ‖P.eval w‖ := circleMinModulus_le_norm_eval_of_norm_le hP_closed hw.le
        have hlt_m : ‖δ * (m : ℂ)‖ < m := by
          rw [norm_mul, hδ_norm, Complex.norm_of_nonneg hm_pos'.le]
          exact mul_lt_of_lt_one_left hm_pos' ht_lt
        linarith [hPw ▸ hge_m]
      have hl3 := norm_eval_apply_comp_add_phiWeight_le_conjReverse_of_degree_le B hH_deg hk
        hH_zero hα hβ hkr hrR hz
      dsimp only [H] at hl3
      rw [eval_apply_sub_C_comp_add_mul, eval_apply_conjReverse_sub_C_comp_add_mul] at hl3
      have hconj_eq : starRingEnd ℂ (δ * (m : ℂ)) *
          ((((R : ℂ) ^ n + (r : ℂ) ^ n * φ) * (B (X ^ n)).eval z) / ((k : ℂ) ^ 2) ^ n) =
          starRingEnd ℂ δ * Vm := by
        dsimp only [Vm]
        rw [map_mul, Complex.conj_ofReal, mul_assoc]
      rw [hconj_eq] at hl3
      have hlhs_sub : ‖uP‖ - t * (‖(1 : ℂ) + φ‖ * ‖B.c₀‖ * m) ≤
          ‖uP - δ * (m : ℂ) * B.c₀ * ((1 : ℂ) + φ)‖ := by
        have htri := norm_sub_norm_le uP (δ * (m : ℂ) * B.c₀ * ((1 : ℂ) + φ))
        have hnorm_sub : ‖δ * (m : ℂ) * B.c₀ * ((1 : ℂ) + φ)‖ =
            t * (‖(1 : ℂ) + φ‖ * ‖B.c₀‖ * m) := by
          rw [norm_mul, norm_mul, norm_mul, hδ_norm, Complex.norm_of_nonneg hm_pos'.le]; ring
        linarith
      have hrhs_eq : ‖uQ - starRingEnd ℂ δ * Vm‖ = ‖uQ‖ - t * ‖Vm‖ := by
        have htVm_le : t * ‖Vm‖ ≤ ‖uQ‖ :=
          (mul_le_of_le_one_left (norm_nonneg Vm) ht_lt.le).trans hVm_le
        rw [hδ_align, abs_of_nonneg (by linarith)]
      rw [hrhs_eq] at hl3
      have hknVm : k ^ n * (‖uQ‖ - t * ‖Vm‖) =
          k ^ n * ‖uQ‖ -
            t * ((‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n + (r : ℂ) ^ n * φ‖ * m) := by
        rw [hVm_norm]
        field_simp [hkn_pos.ne']
      linarith
    linarith

/-- **Unit-circle minimum-modulus refinement** (Section 2, Theorem 2.7, `main.tex:362-371`) for
zero-free polynomials of exact degree `n`: if `P : ℂ[X]` has exact degree `n` and no zeros in
`{w | ‖w‖ < k}` (`0 < k`), then for every `B : RahmanOperator n`, `‖α‖ ≤ 1`, `‖β‖ ≤ 1`,
`k ≤ r < R`, and `‖z‖ = 1`,
`‖(B (P.comp (C R * X))).eval z + phiWeight n k R r α β * (B (P.comp (C r * X))).eval z‖` is at
most `(1 / 2)` times the difference between the `P.circleMaxModulus k` and `P.circleMinModulus k`
weighted bounds. -/
theorem norm_eval_apply_comp_add_phiWeight_le_max_sub_min {n : ℕ} (B : RahmanOperator n)
    {P : ℂ[X]} (hP_deg : P.degree = (n : WithBot ℕ)) {k : ℝ}
    (hP_zero : ∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    {R r : ℝ} (hk : 0 < k) (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      (1 / 2) *
        (((‖(B (X ^ n)).eval z‖ / k ^ n) *
              ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ +
            ‖(1 : ℂ) + phiWeight n k R r α β‖ * ‖B.c₀‖) *
          P.circleMaxModulus k -
        ((‖(B (X ^ n)).eval z‖ / k ^ n) *
              ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ -
            ‖(1 : ℂ) + phiWeight n k R r α β‖ * ‖B.c₀‖) *
          P.circleMinModulus k) :=
  norm_eval_apply_comp_add_phiWeight_le_max_sub_min_of_one_le_norm B hP_deg.le hP_zero hα hβ hk
    hkr hrR hz.ge

/-! ### One-Parameter Corollaries, Counterexamples, and Extremal Binomial Sharpness -/

/-- **One-parameter (`α = 0`) zero-free minimum-modulus refinement** (Section 2, Corollary 2.8,
`main.tex:419-430`, amended; see `README.md`) on the unit circle: if `P : ℂ[X]` has exact degree
`n` and no zeros in `{w | ‖w‖ < k}` (`0 < k`), then for every `B : RahmanOperator n`, `‖β‖ ≤ 1`,
`k ≤ r < R`, and `‖z‖ = 1`,
`‖(B (P.comp (C R * X))).eval z + β * ((R + k) / (k + r)) ^ n * (B (P.comp (C r * X))).eval z‖`
is bounded above by the corresponding `(1 / 2)` weighted difference of `P.circleMaxModulus k` and
`P.circleMinModulus k`. -/
theorem norm_eval_apply_comp_add_pow_div_le_max_sub_min {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k)
    (hP_zero : ∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) {β : ℂ} (hβ : ‖β‖ ≤ 1) {R r : ℝ}
    (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z +
        β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      (1 / 2) *
        (((‖(B (X ^ n)).eval z‖ / k ^ n) *
              ‖(R : ℂ) ^ n + (r : ℂ) ^ n * (β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n)‖ +
            ‖(1 : ℂ) + β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n‖ * ‖B.c₀‖) *
          P.circleMaxModulus k -
        ((‖(B (X ^ n)).eval z‖ / k ^ n) *
              ‖(R : ℂ) ^ n + (r : ℂ) ^ n * (β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n)‖ -
            ‖(1 : ℂ) + β * (((R + k) / (k + r) : ℝ) : ℂ) ^ n‖ * ‖B.c₀‖) *
          P.circleMinModulus k) := by
  simpa using norm_eval_apply_comp_add_phiWeight_le_max_sub_min B hP_deg hP_zero (α := 0) (by simp)
    hβ hk hkr hrR hz

/-- Counterexample to replacing `P.circleMaxModulus k` and `P.circleMinModulus k` by
`(B P).circleMaxModulus k` and `(B P).circleMinModulus k` in the `α = 0` unit-circle bound: for
`n = 1`, `B = RahmanOperator.scaledDeriv 1 le_rfl`, `P = X + C 2`, `k = 1`, `r = 1`, `R = 2`,
`β = 0`, and `z = 1`, `P` has degree `1` and no zeros in `{w | ‖w‖ < 1}`, while the right-hand
side formed from `(B P).circleMaxModulus 1` and `(B P).circleMinModulus 1` vanishes (`0 < 1`). -/
theorem erratum_corollary_c5_operator_extrema_counterexample :
    let B := RahmanOperator.scaledDeriv 1 le_rfl
    let P : ℂ[X] := X + C 2
    let k : ℝ := 1
    let r : ℝ := 1
    let R : ℝ := 2
    let β : ℂ := 0
    let z : ℂ := 1
    P.degree = (1 : WithBot ℕ) ∧
      (∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) ∧
      k ≤ 1 ∧
      (1 / 2) *
          (((‖(B (X ^ 1)).eval z‖ / k ^ 1) *
                ‖(R : ℂ) ^ 1 + (r : ℂ) ^ 1 * (β * (((R + k) / (k + 1) : ℝ) : ℂ) ^ 1)‖ +
              ‖(1 : ℂ) + β * (((R + k) / (k + 1) : ℝ) : ℂ) ^ 1‖ * ‖B.c₀‖) *
            (B P).circleMaxModulus k -
          ((‖(B (X ^ 1)).eval z‖ / k ^ 1) *
                ‖(R : ℂ) ^ 1 + (r : ℂ) ^ 1 * (β * (((R + k) / (k + 1) : ℝ) : ℂ) ^ 1)‖ -
              ‖(1 : ℂ) + β * (((R + k) / (k + 1) : ℝ) : ℂ) ^ 1‖ * ‖B.c₀‖) *
            (B P).circleMinModulus k) <
        ‖(B (P.comp (C (R : ℂ) * X))).eval z +
          β * (((R + k) / (k + r) : ℝ) : ℂ) ^ 1 * (B (P.comp (C (r : ℂ) * X))).eval z‖ := by
  dsimp only
  refine ⟨degree_X_add_C 2, fun w hw h0 ↦ ?_, le_rfl, ?_⟩
  · simp only [eval_add, eval_X, eval_C] at h0
    have hw_eq : w = -2 := eq_neg_of_add_eq_zero_left h0
    subst hw_eq
    norm_num at hw
  · have hBP : RahmanOperator.scaledDeriv 1 le_rfl (X + C 2 : ℂ[X]) = C (1 / 2) * X := by
      rw [RahmanOperator.scaledDeriv_apply, derivative_add, derivative_X, derivative_C, add_zero,
        mul_one, Nat.cast_one]
    have hBcomp :
        (RahmanOperator.scaledDeriv 1 le_rfl
          ((X + C 2 : ℂ[X]).comp (C ((2 : ℝ) : ℂ) * X))).eval 1 = 1 := by
      rw [RahmanOperator.eval_apply_comp_C_mul_X, hBP, eval_mul, eval_C, eval_X]
      norm_num
    rw [hBP, hBcomp, RahmanOperator.scaledDeriv_c₀, circleMaxModulus_C_mul,
      circleMaxModulus_X zero_le_one, circleMinModulus_C_mul, circleMinModulus_X zero_le_one]
    simp only [pow_one, RahmanOperator.scaledDeriv_apply, derivative_X, mul_one, Nat.cast_one,
      eval_mul, eval_C, eval_X, zero_mul, add_zero, norm_zero]
    norm_num

/-- Counterexample to replacing the denominator `k + r` by `k + 1` on the right-hand side of the
`α = 0` unit-circle bound: for `n = 1`, `B = RahmanOperator.id 1`, `P = X + 1`, `k = 1 / 2`,
`r = 1 / 2`, `R = 2`, `β = 1`, and `z = 1`, `P` has degree `1` and no zeros in
`{w | ‖w‖ < 1 / 2}`, while the right-hand side formed with `((R + k) / (k + 1)) ^ 1` evaluates to
`11 / 2`, strictly below the left-hand side `27 / 4`. -/
theorem erratum_corollary_c5_denominator_counterexample :
    let B := RahmanOperator.id 1
    let P : ℂ[X] := X + 1
    let k : ℝ := 1 / 2
    let r : ℝ := 1 / 2
    let R : ℝ := 2
    let β : ℂ := 1
    let z : ℂ := 1
    P.degree = (1 : WithBot ℕ) ∧
      (∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) ∧
      k ≤ 1 ∧
      (1 / 2) *
          (((‖(B (X ^ 1)).eval z‖ / k ^ 1) *
                ‖(R : ℂ) ^ 1 + (r : ℂ) ^ 1 * (β * (((R + k) / (k + 1) : ℝ) : ℂ) ^ 1)‖ +
              ‖(1 : ℂ) + β * (((R + k) / (k + 1) : ℝ) : ℂ) ^ 1‖ * ‖B.c₀‖) *
            P.circleMaxModulus k -
          ((‖(B (X ^ 1)).eval z‖ / k ^ 1) *
                ‖(R : ℂ) ^ 1 + (r : ℂ) ^ 1 * (β * (((R + k) / (k + 1) : ℝ) : ℂ) ^ 1)‖ -
              ‖(1 : ℂ) + β * (((R + k) / (k + 1) : ℝ) : ℂ) ^ 1‖ * ‖B.c₀‖) *
            P.circleMinModulus k) <
        ‖(B (P.comp (C (R : ℂ) * X))).eval z +
          β * (((R + k) / (k + r) : ℝ) : ℂ) ^ 1 * (B (P.comp (C (r : ℂ) * X))).eval z‖ := by
  dsimp only
  have hP_eq : (X + 1 : ℂ[X]) = C 1 * X ^ 1 + C 1 := by simp
  refine ⟨by rw [← C_1]; exact degree_X_add_C 1, fun w hw h0 ↦ ?_, by norm_num, ?_⟩
  · simp only [eval_add, eval_X, eval_one] at h0
    have hw_eq : w = -1 := eq_neg_of_add_eq_zero_left h0
    subst hw_eq
    norm_num at hw
  · have hmax : (X + 1 : ℂ[X]).circleMaxModulus (1 / 2) = 3 / 2 := by
      rw [hP_eq, circleMaxModulus_C_mul_X_pow_add_C le_rfl (by positivity)]
      norm_num
    have hmin : (X + 1 : ℂ[X]).circleMinModulus (1 / 2) = 1 / 2 := by
      rw [hP_eq, circleMinModulus_C_mul_X_pow_add_C le_rfl (by positivity)]
      norm_num
    rw [hmax, hmin]
    simp only [RahmanOperator.id_apply, RahmanOperator.id_c₀, pow_one, one_mul, mul_one,
      eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_one, norm_one]
    have hc1 : (((2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * (((2 + 1 / 2) / (1 / 2 + 1) : ℝ) : ℂ)) =
        ((17 / 6 : ℝ) : ℂ) := by push_cast; norm_num
    have hc2 : ((1 : ℂ) + (((2 + 1 / 2) / (1 / 2 + 1) : ℝ) : ℂ)) = ((8 / 3 : ℝ) : ℂ) := by
      push_cast; norm_num
    have hc3 : (((2 : ℝ) : ℂ) + 1 +
        (((2 + 1 / 2) / (1 / 2 + 1 / 2) : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + 1)) =
        ((27 / 4 : ℝ) : ℂ) := by push_cast; norm_num
    rw [hc1, hc2, hc3, Complex.norm_of_nonneg (by positivity),
      Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity)]
    norm_num

/-- **One-parameter (`β = 0`) zero-free radial difference refinement** (Section 2, Corollary 2.9,
`main.tex:432-442`) on the unit circle: if `P : ℂ[X]` has exact degree `n` and no zeros in
`{w | ‖w‖ < k}` (`0 < k`), then for every `B : RahmanOperator n`, `‖α‖ ≤ 1`, `k ≤ r < R`, and
`‖z‖ = 1`, `‖(B (P.comp (C R * X))).eval z - α * (B (P.comp (C r * X))).eval z‖` is bounded above
by the `(1 / 2)` weighted difference of `P.circleMaxModulus k` and `P.circleMinModulus k`. -/
theorem norm_eval_apply_comp_sub_le_max_sub_min {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) {k : ℝ} (hk : 0 < k)
    (hP_zero : ∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) {α : ℂ} (hα : ‖α‖ ≤ 1) {R r : ℝ}
    (hkr : k ≤ r) (hrR : r < R) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(B (P.comp (C (R : ℂ) * X))).eval z - α * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
      (1 / 2) *
        (((‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n - α * (r : ℂ) ^ n‖ +
            ‖(1 : ℂ) - α‖ * ‖B.c₀‖) *
          P.circleMaxModulus k -
        ((‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n - α * (r : ℂ) ^ n‖ -
            ‖(1 : ℂ) - α‖ * ‖B.c₀‖) *
          P.circleMinModulus k) := by
  have h := norm_eval_apply_comp_add_phiWeight_le_max_sub_min B hP_deg hP_zero hα
    (β := 0) (by simp) hk hkr hrR hz
  rw [phiWeight_zero_beta, neg_mul, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg,
    ← sub_eq_add_neg, mul_comm ((r : ℂ) ^ n) α] at h
  exact h

/-- **Extremal binomial sharpness** of `norm_eval_apply_comp_add_phiWeight_le_max_sub_min`: for
`1 ≤ n`, `B : RahmanOperator n`, `0 < k ≤ 1`, and `a, b : ℂ` with `a ≠ 0` and `‖a‖ = ‖b‖`, the
binomial `P = C a * X ^ n + C b` has exact degree `n`, has no zeros in `{w | ‖w‖ < k}`, and
attains equality on the unit circle `‖z‖ = 1` for every `R, r : ℝ` and `α, β : ℂ`. -/
theorem exists_norm_eq_one_apply_comp_add_phiWeight_binomial_eq {n : ℕ} (hn : 1 ≤ n)
    (B : RahmanOperator n) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (R r : ℝ) (α β : ℂ) {a b : ℂ}
    (ha : a ≠ 0) (hab : ‖a‖ = ‖b‖) :
    let P : ℂ[X] := C a * X ^ n + C b
    P.degree = (n : WithBot ℕ) ∧
      (∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧
        ‖(B (P.comp (C (R : ℂ) * X))).eval z +
            phiWeight n k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ =
          (1 / 2) *
            (((‖(B (X ^ n)).eval z‖ / k ^ n) *
                  ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ +
                ‖(1 : ℂ) + phiWeight n k R r α β‖ * ‖B.c₀‖) *
              P.circleMaxModulus k -
            ((‖(B (X ^ n)).eval z‖ / k ^ n) *
                  ‖(R : ℂ) ^ n + (r : ℂ) ^ n * phiWeight n k R r α β‖ -
                ‖(1 : ℂ) + phiWeight n k R r α β‖ * ‖B.c₀‖) *
              P.circleMinModulus k) := by
  dsimp only
  obtain ⟨hdeg, hzero⟩ := binomial_degree_and_ne_zero_ball hn hk1 ha hab
  refine ⟨hdeg, hzero, ?_⟩
  set φ : ℂ := phiWeight n k R r α β
  have hkn_pos : 0 < k ^ n := pow_pos hk n
  have hkn_le_one : k ^ n ≤ 1 := pow_le_one₀ hk.le hk1
  have hmax : (C a * X ^ n + C b).circleMaxModulus k = ‖a‖ * (k ^ n + 1) := by
    rw [circleMaxModulus_C_mul_X_pow_add_C hn hk.le, ← hab]; ring
  have hmin : (C a * X ^ n + C b).circleMinModulus k = ‖a‖ * (1 - k ^ n) := by
    rw [circleMinModulus_C_mul_X_pow_add_C hn hk.le, ← hab]
    have hle_a : ‖a‖ * k ^ n ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg a) hkn_le_one
    rw [abs_of_nonpos (by linarith)]; ring
  let U : ℂ := a * ((R : ℂ) ^ n + (r : ℂ) ^ n * φ) * B.charPoly.eval ((n : ℂ) / 2)
  let V : ℂ := b * ((1 : ℂ) + φ) * B.c₀
  obtain ⟨z, hz, heval_max⟩ :=
    exists_norm_eq_norm_eval_eq_circleMaxModulus zero_le_one (C U * X ^ n + C V)
  rw [circleMaxModulus_C_mul_X_pow_add_C hn zero_le_one, one_pow, mul_one] at heval_max
  refine ⟨z, hz, ?_⟩
  have hlhs : (B ((C a * X ^ n + C b).comp (C (R : ℂ) * X))).eval z +
      φ * (B ((C a * X ^ n + C b).comp (C (r : ℂ) * X))).eval z =
      (C U * X ^ n + C V).eval z := by
    rw [add_comp, add_comp, C_comp, C_comp, map_add, map_add, eval_add, eval_add]
    have hpow := eval_apply_C_mul_X_pow_comp_add_mul_zf B a φ (R : ℂ) (r : ℂ) z
    have hBXn : (B (X ^ n)).eval z = B.charPoly.eval ((n : ℂ) / 2) * z ^ n := by
      rw [B.apply_X_pow_self, eval_mul, eval_C, eval_pow, eval_X]
    simp only [B.apply_C, eval_C, eval_add, eval_mul, eval_pow, eval_X, U, V]
    linear_combination hpow + a * ((R : ℂ) ^ n + (r : ℂ) ^ n * φ) * hBXn
  have hBXn_norm : ‖(B (X ^ n)).eval z‖ = ‖B.charPoly.eval ((n : ℂ) / 2)‖ := by
    rw [B.apply_X_pow_self, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hz, one_pow,
      mul_one]
  rw [hlhs, heval_max, hmax, hmin, hBXn_norm]
  dsimp only [U, V]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, ← hab]
  field_simp [hkn_pos.ne']
  ring

/-- **Extremal binomial sharpness** of `norm_eval_apply_comp_sub_le_max_sub_min`: for `1 ≤ n`,
`B : RahmanOperator n`, `0 < k ≤ 1`, and `a, b : ℂ` with `a ≠ 0` and `‖a‖ = ‖b‖`, the binomial
`P = C a * X ^ n + C b` has exact degree `n`, has no zeros in `{w | ‖w‖ < k}`, and attains
equality on `‖z‖ = 1` for every `R, r : ℝ` and `α : ℂ`. -/
theorem exists_norm_eq_one_apply_comp_sub_binomial_eq {n : ℕ} (hn : 1 ≤ n) (B : RahmanOperator n)
    {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (R r : ℝ) (α : ℂ) {a b : ℂ} (ha : a ≠ 0)
    (hab : ‖a‖ = ‖b‖) :
    let P : ℂ[X] := C a * X ^ n + C b
    P.degree = (n : WithBot ℕ) ∧
      (∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧
        ‖(B (P.comp (C (R : ℂ) * X))).eval z - α * (B (P.comp (C (r : ℂ) * X))).eval z‖ =
          (1 / 2) *
            (((‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n - α * (r : ℂ) ^ n‖ +
                ‖(1 : ℂ) - α‖ * ‖B.c₀‖) *
              P.circleMaxModulus k -
            ((‖(B (X ^ n)).eval z‖ / k ^ n) * ‖(R : ℂ) ^ n - α * (r : ℂ) ^ n‖ -
                ‖(1 : ℂ) - α‖ * ‖B.c₀‖) *
              P.circleMinModulus k) := by
  dsimp only
  obtain ⟨hdeg, hzero, z, hz, heq⟩ :=
    exists_norm_eq_one_apply_comp_add_phiWeight_binomial_eq hn B hk hk1 R r α 0 ha hab
  rw [phiWeight_zero_beta, neg_mul, ← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg,
    ← sub_eq_add_neg, mul_comm ((r : ℂ) ^ n) α] at heq
  exact ⟨hdeg, hzero, z, hz, heq⟩

/-! ### Classical Zero-Free Specializations and Intended-Domain Degree-2 Benchmark -/

/-- **Aziz–Dawood unit-circle derivative inequality** deduced from the minimum-modulus operator
refinement via `RahmanOperator.scaledDeriv` as `R → 1⁺`: if `P : ℂ[X]` has exact degree `n` and
no zeros in `{w | ‖w‖ < 1}`, then
`P.derivative.circleSupNorm ≤ ((n : ℝ) / 2) * (P.circleSupNorm - P.circleMinModulus 1)`. -/
theorem circleSupNorm_derivative_le_aziz_dawood {n : ℕ} {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) (hP_zero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) :
    P.derivative.circleSupNorm ≤ ((n : ℝ) / 2) * (P.circleSupNorm - P.circleMinModulus 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_degree_le_zero hP_deg.le, derivative_C, circleSupNorm_zero, Nat.cast_zero,
      zero_div, zero_mul]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := half_pos hn_pos
    let B := RahmanOperator.scaledDeriv n hn
    have hBXn_one : ‖(B (X ^ n)).eval 1‖ = (n : ℝ) ^ 2 / 2 := by
      dsimp only [B]
      rw [RahmanOperator.apply_X_pow_self, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one,
        RahmanOperator.eval_charPoly, RahmanOperator.scaledDeriv_c₀,
        RahmanOperator.scaledDeriv_c₁, RahmanOperator.scaledDeriv_c₂, mul_one, mul_zero, zero_mul,
        add_zero, zero_add, show (n : ℂ) * ((n : ℂ) / 2) = (((n : ℝ) ^ 2 / 2 : ℝ) : ℂ) by
          push_cast; ring,
        Complex.norm_of_nonneg (by positivity)]
    refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
    have hstep : ∀ R : ℝ, 1 < R →
        R * ‖P.derivative.eval ((R : ℂ) * z)‖ ≤
          ((n : ℝ) / 2) * R ^ n * (P.circleSupNorm - P.circleMinModulus 1) := fun R hR ↦ by
      have hR_pos : 0 < R := zero_lt_one.trans hR
      have hmain := norm_eval_apply_comp_add_phiWeight_le_max_sub_min B hP_deg hP_zero
        (α := 0) (β := 0) (by simp) (by simp) zero_lt_one le_rfl hR hz
      rw [phiWeight_zero_both, zero_mul, add_zero, mul_zero, add_zero,
        B.norm_eval_X_pow_self_of_norm_eq_one hz, hBXn_one, one_pow, div_one,
        circleMaxModulus_one] at hmain
      dsimp only [B] at hmain
      rw [RahmanOperator.scaledDeriv_c₀, norm_zero, mul_zero, add_zero, sub_zero, norm_pow,
        Complex.norm_of_nonneg hR_pos.le, RahmanOperator.eval_apply_comp_C_mul_X,
        RahmanOperator.scaledDeriv_apply, eval_mul, eval_mul, eval_C, eval_X, norm_mul, norm_mul,
        norm_mul, show ((n : ℂ) / 2) = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_of_nonneg hhalf_pos.le, Complex.norm_of_nonneg hR_pos.le, hz,
        mul_one] at hmain
      have hrhs : (1 / 2) * ((n : ℝ) ^ 2 / 2 * R ^ n * P.circleSupNorm -
            (n : ℝ) ^ 2 / 2 * R ^ n * P.circleMinModulus 1) =
          ((n : ℝ) / 2) * (((n : ℝ) / 2) * R ^ n * (P.circleSupNorm - P.circleMinModulus 1)) := by
        ring
      rw [hrhs, mul_assoc] at hmain
      exact le_of_mul_le_mul_left hmain hhalf_pos
    have hcont_lhs : ContinuousAt (fun R : ℝ ↦ R * ‖P.derivative.eval ((R : ℂ) * z)‖) 1 := by
      refine continuousAt_id.mul (ContinuousAt.norm ?_)
      exact P.derivative.continuous.continuousAt.comp
        (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have hcont_rhs : ContinuousAt
        (fun R : ℝ ↦ ((n : ℝ) / 2) * R ^ n * (P.circleSupNorm - P.circleMinModulus 1)) 1 := by
      fun_prop
    have hev : ∀ᶠ R : ℝ in nhdsWithin 1 (Set.Ioi 1),
        R * ‖P.derivative.eval ((R : ℂ) * z)‖ ≤
          ((n : ℝ) / 2) * R ^ n * (P.circleSupNorm - P.circleMinModulus 1) :=
      eventually_nhdsWithin_of_forall fun R hR ↦ hstep R hR
    have hlim := le_of_tendsto_of_tendsto hcont_lhs.continuousWithinAt
      hcont_rhs.continuousWithinAt hev
    simpa using hlim

/-- **Aziz–Dawood radial growth inequality** deduced from the minimum-modulus operator refinement:
if `P : ℂ[X]` has exact degree `n`, no zeros in `{w | ‖w‖ < 1}`, and `1 ≤ R`, then
`P.circleMaxModulus R ≤ ((R ^ n + 1) / 2) * P.circleSupNorm - ((R ^ n - 1) / 2) *
  P.circleMinModulus 1`. -/
theorem circleMaxModulus_le_aziz_dawood {n : ℕ} {P : ℂ[X]} (hP_deg : P.degree = (n : WithBot ℕ))
    (hP_zero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) {R : ℝ} (hR : 1 ≤ R) :
    P.circleMaxModulus R ≤
      ((R ^ n + 1) / 2) * P.circleSupNorm - ((R ^ n - 1) / 2) * P.circleMinModulus 1 := by
  rcases eq_or_lt_of_le hR with rfl | hR_gt
  · rw [circleMaxModulus_one, one_pow]
    linarith
  · have hR_pos : 0 < R := zero_lt_one.trans hR_gt
    refine (circleMaxModulus_le_iff hR_pos.le).mpr fun w hw ↦ ?_
    let z : ℂ := w / (R : ℂ)
    have hz : ‖z‖ = 1 := by
      dsimp only [z]
      rw [norm_div, hw, Complex.norm_of_nonneg hR_pos.le, div_self hR_pos.ne']
    have hmain := norm_eval_apply_comp_add_phiWeight_le_max_sub_min (RahmanOperator.id n) hP_deg
      hP_zero (α := 0) (β := 0) (by simp) (by simp) zero_lt_one le_rfl hR_gt hz
    rw [phiWeight_zero_both, zero_mul, add_zero, mul_zero, add_zero, add_zero,
      RahmanOperator.id_apply, RahmanOperator.id_apply, RahmanOperator.id_c₀, eval_comp, eval_mul,
      eval_C, eval_X, eval_pow, eval_X, norm_pow, hz, one_pow, div_one, one_mul, norm_pow,
      Complex.norm_of_nonneg hR_pos.le, norm_one, mul_one, circleMaxModulus_one] at hmain
    have hRz : (R : ℂ) * z = w := mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hR_pos.ne')
    rw [hRz] at hmain
    linarith

/-- **Aziz–Rather two-parameter exterior zero-free inequality** deduced from the zero-free
$\mathcal{B}_n$ bound at `B = RahmanOperator.id n`, `k = 1`, and `r = 1`: if `P : ℂ[X]` has exact
degree `n` and no zeros in `{w | ‖w‖ < 1}`, then for every `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, `1 < R`, and
`1 ≤ ‖z‖`,
`‖P.eval (R * z) - α * P.eval z + β * (((R + 1) / 2) ^ n - ‖α‖) * P.eval z‖ ≤
  (1 / 2) * (‖R ^ n - α + β * (((R + 1) / 2) ^ n - ‖α‖)‖ * ‖z‖ ^ n +
    ‖1 - α + β * (((R + 1) / 2) ^ n - ‖α‖)‖) * P.circleSupNorm`. -/
theorem norm_eval_aziz_rather_le_of_ne_zero_ball {n : ℕ} {P : ℂ[X]}
    (hP_deg : P.degree = (n : WithBot ℕ)) (hP_zero : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0) {α β : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {R : ℝ} (hR : 1 < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖P.eval ((R : ℂ) * z) - α * P.eval z +
        β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) * P.eval z‖ ≤
      (1 / 2) *
        (‖(R : ℂ) ^ n - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ))‖ * ‖z‖ ^ n +
          ‖(1 : ℂ) - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ))‖) *
        P.circleSupNorm := by
  have hmain := norm_eval_apply_comp_add_phiWeight_le_of_ne_zero_ball (RahmanOperator.id n) hP_deg
    hP_zero hα hβ zero_lt_one le_rfl hR hz
  simp only [RahmanOperator.id_apply, RahmanOperator.id_c₀, eval_comp, eval_mul, eval_C, eval_X,
    eval_pow, Complex.ofReal_one, one_mul, one_pow, div_one, norm_pow, norm_one, mul_one,
    circleMaxModulus_one, phiWeight_def, show (1 + 1 : ℝ) = 2 by norm_num] at hmain
  have hlhs : P.eval ((R : ℂ) * z) +
      (β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) - α) * P.eval z =
      P.eval ((R : ℂ) * z) - α * P.eval z +
        β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) * P.eval z := by ring
  have hr1 : (R : ℂ) ^ n + (β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) - α) =
      (R : ℂ) ^ n - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) := by ring
  have hr2 : (1 : ℂ) + (β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) - α) =
      (1 : ℂ) - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) := by ring
  rw [hlhs, hr1, hr2] at hmain
  linarith

/-- Sharpness of `norm_eval_aziz_rather_le_of_ne_zero_ball` on every balanced binomial
`P = C a * X ^ n + C b` (`1 ≤ n`, `‖a‖ = ‖b‖`) on any exterior circle `‖z‖ = ρ₀` (`1 ≤ ρ₀`). -/
theorem exists_norm_eq_aziz_rather_binomial_eq {n : ℕ} (hn : 1 ≤ n) {a b : ℂ} (hab : ‖a‖ = ‖b‖)
    (R : ℝ) (α β : ℂ) {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) :
    let P : ℂ[X] := C a * X ^ n + C b
    ∃ z : ℂ, ‖z‖ = ρ₀ ∧
      ‖P.eval ((R : ℂ) * z) - α * P.eval z +
          β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) * P.eval z‖ =
        (1 / 2) *
          (‖(R : ℂ) ^ n - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ))‖ * ‖z‖ ^ n +
            ‖(1 : ℂ) - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ))‖) *
          P.circleSupNorm := by
  dsimp only
  have hρ₀_nn : 0 ≤ ρ₀ := zero_le_one.trans hρ₀
  let W₁ : ℂ := (R : ℂ) ^ n - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ))
  let W₀ : ℂ := (1 : ℂ) - α + β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ))
  obtain ⟨z, hz, heval_max⟩ :=
    exists_norm_eq_norm_eval_eq_circleMaxModulus hρ₀_nn (C (a * W₁) * X ^ n + C (b * W₀))
  rw [circleMaxModulus_C_mul_X_pow_add_C hn hρ₀_nn] at heval_max
  have hsup : (C a * X ^ n + C b).circleSupNorm = 2 * ‖a‖ := by
    rw [← circleMaxModulus_one, circleMaxModulus_C_mul_X_pow_add_C hn zero_le_one, one_pow,
      mul_one, ← hab]
    ring
  refine ⟨z, hz, ?_⟩
  have hlhs : (C a * X ^ n + C b).eval ((R : ℂ) * z) - α * (C a * X ^ n + C b).eval z +
      β * ((((R + 1) / 2 : ℝ) : ℂ) ^ n - (‖α‖ : ℂ)) * (C a * X ^ n + C b).eval z =
      (C (a * W₁) * X ^ n + C (b * W₀)).eval z := by
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, mul_pow, W₁, W₀]
    ring
  rw [hlhs, heval_max, hsup, hz, norm_mul, norm_mul, ← hab]
  ring

/-- **Concrete degree-`2` intended-domain witness** instantiating a genuinely second-order operator
`B = RahmanOperator.ofHalfPlaneRoots` (`c₂ = 1`, `w₁ = -1`, `w₂ = -2`, so `c₀, c₁, c₂ ≠ 0`),
`P = (X - 1) * (X + C 2)`, `k = 1 / 2`, `r = 3 / 4`, `R = 2`, `α = 1 / 2`, `β = Complex.I / 2`,
and `z = 1`, verifying simultaneously non-vanishing of all three operator parameters, exact degree
`2`, root-freeness in `‖w‖ < 1 / 2`, strict positivity `0 < P.circleMinModulus (1 / 2)`, and both
the maximum-modulus and minimum-modulus refined zero-free bounds. -/
theorem zeroFree_intended_domain_degree_two_witness :
    let B := RahmanOperator.ofHalfPlaneRoots (le_rfl : 2 ≤ 2) 1 (-1) (-2) one_ne_zero
      (by norm_num) (by norm_num)
    let P : ℂ[X] := (X - 1) * (X + C 2)
    let k : ℝ := 1 / 2
    let r : ℝ := 3 / 4
    let R : ℝ := 2
    let α : ℂ := 1 / 2
    let β : ℂ := Complex.I / 2
    let z : ℂ := 1
    (B.c₀ ≠ 0 ∧ B.c₁ ≠ 0 ∧ B.c₂ ≠ 0) ∧
      P.degree = (2 : WithBot ℕ) ∧
      (∀ w : ℂ, ‖w‖ < k → P.eval w ≠ 0) ∧
      0 < P.circleMinModulus k ∧
      ‖(B (P.comp (C (R : ℂ) * X))).eval z +
          phiWeight 2 k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
        (1 / 2) *
          ((‖(B (X ^ 2)).eval z‖ / k ^ 2) *
              ‖(R : ℂ) ^ 2 + (r : ℂ) ^ 2 * phiWeight 2 k R r α β‖ +
            ‖(1 : ℂ) + phiWeight 2 k R r α β‖ * ‖B.c₀‖) *
          P.circleMaxModulus k ∧
      ‖(B (P.comp (C (R : ℂ) * X))).eval z +
          phiWeight 2 k R r α β * (B (P.comp (C (r : ℂ) * X))).eval z‖ ≤
        (1 / 2) *
          (((‖(B (X ^ 2)).eval z‖ / k ^ 2) *
                ‖(R : ℂ) ^ 2 + (r : ℂ) ^ 2 * phiWeight 2 k R r α β‖ +
              ‖(1 : ℂ) + phiWeight 2 k R r α β‖ * ‖B.c₀‖) *
            P.circleMaxModulus k -
          ((‖(B (X ^ 2)).eval z‖ / k ^ 2) *
                ‖(R : ℂ) ^ 2 + (r : ℂ) ^ 2 * phiWeight 2 k R r α β‖ -
              ‖(1 : ℂ) + phiWeight 2 k R r α β‖ * ‖B.c₀‖) *
            P.circleMinModulus k) := by
  dsimp only
  have hB_ne :
      let B := RahmanOperator.ofHalfPlaneRoots (le_rfl : 2 ≤ 2) 1 (-1) (-2) one_ne_zero
        (by norm_num) (by norm_num)
      B.c₀ ≠ 0 ∧ B.c₁ ≠ 0 ∧ B.c₂ ≠ 0 := by
    simp only [RahmanOperator.ofHalfPlaneRoots_c₀, RahmanOperator.ofHalfPlaneRoots_c₁,
      RahmanOperator.ofHalfPlaneRoots_c₂]
    norm_num
  have hP_deg : ((X - 1) * (X + C 2) : ℂ[X]).degree = (2 : WithBot ℕ) := by
    rw [← C_1, degree_mul, degree_X_sub_C, degree_X_add_C]; rfl
  have hP_closed : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ((X - 1) * (X + C 2) : ℂ[X]).eval w ≠ 0 :=
    fun w hw h0 ↦ by
      simp only [eval_mul, eval_sub, eval_add, eval_X, eval_one, eval_C, mul_eq_zero] at h0
      rcases h0 with hw1 | hw2
      · rw [sub_eq_zero.mp hw1] at hw; norm_num at hw
      · rw [eq_neg_of_add_eq_zero_left hw2] at hw; norm_num at hw
  have hP_zero : ∀ w : ℂ, ‖w‖ < 1 / 2 → ((X - 1) * (X + C 2) : ℂ[X]).eval w ≠ 0 :=
    fun w hw ↦ hP_closed w hw.le
  have hP_min_pos : 0 < ((X - 1) * (X + C 2) : ℂ[X]).circleMinModulus (1 / 2) :=
    (circleMinModulus_pos_iff (by positivity)).mpr fun w hw ↦ hP_closed w hw.le
  have hα : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have hβ : ‖Complex.I / 2‖ ≤ 1 := by rw [norm_div, Complex.norm_I]; norm_num
  refine ⟨hB_ne, hP_deg, hP_zero, hP_min_pos,
    norm_eval_apply_comp_add_phiWeight_le_of_ne_zero_ball _ hP_deg hP_zero hα hβ (by norm_num)
      (by norm_num) (by norm_num) norm_one.ge,
    norm_eval_apply_comp_add_phiWeight_le_max_sub_min _ hP_deg hP_zero hα hβ (by norm_num)
      (by norm_num) (by norm_num) norm_one⟩

end Papers.arxiv_1304_0067
