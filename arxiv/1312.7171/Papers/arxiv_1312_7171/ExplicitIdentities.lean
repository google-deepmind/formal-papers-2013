module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, Takao Komatsu,
   "Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials", arXiv:1312.7171 (v1),
   https://arxiv.org/abs/1312.7171. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1312_7171.Defs

import Mathlib.Tactic.FinCases

/-!
# Explicit Identities and Sheffer Binomial Formula for Barnes Mixed-Type Polynomials

This module establishes the explicit expansion formulas and the Appell-Sheffer addition law for
Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials
`barnesPolyBernoulli a ha k n` over an arbitrary field $K$ of characteristic zero
(`[Field K] [Algebra ℚ K]`).

## Main declarations

- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_sum_barnesBernoulliNum_mul_polyBernoulli` and
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_sum_barnesBernoulliNum_mul_polyBernoulli`:
  expansion in terms of Barnes' multiple Bernoulli numbers and poly-Bernoulli polynomials.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_sum_polyBernoulliNum_mul_barnesBernoulli` and
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_sum_polyBernoulliNum_mul_barnesBernoulli`:
  expansion in terms of poly-Bernoulli numbers and Barnes' multiple Bernoulli polynomials.
- `Papers.«arxiv-1312.7171».paper100cRhs`,
  `Papers.«arxiv-1312.7171».barnesPolyBernoulli_literal_100c_counterexample`, and
  `Papers.«arxiv-1312.7171».not_forall_barnesPolyBernoulli_eq_paper100c`: explicit counterexample
  and universal refutation of the misprinted finite-difference summation limits.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_sum_binomial_diff` and
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_sum_binomial_diff`: repaired binomial
  finite-difference expansion summing $m$ over `0..n`.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_sum_stirlingSecond` and
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_sum_stirlingSecond`: Stirling-number
  monomial expansion.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_sum_choose_num` and
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_sum_choose_num`: Appell monomial
  expansion in terms of `barnesPolyBernoulliNum`.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_comp_X_add_C` and
  `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eval_add`: Sheffer binomial addition identity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1312.7171v1`), Subsections
3.1–3.2:
- Subsection 3.1, Theorem 1: Eqs. (20), (21), (22) (repaired), (23), and (24);
- Subsection 3.2, Theorem 2: Sheffer identity, Eq. (25).

## Formalization notes

In `main.tex:245` (Theorem 1, Eq. (22)) and `main.tex:296`, exchanging the independent sums
$\sum_{m=0}^n \cdots \sum_{l=0}^n$ printed the inner range as $\sum_{m=l}^n$ instead of
$\sum_{m=0}^n$, omitting the terms with $m < l$. At $r = 1$, $a = (1)$, $k = 0$, $n = 1$,
$x = 1$, `barnesPolyBernoulli` evaluates to $3/2$ whereas the literal printed expression
`paper100cRhs` evaluates to $1/2$. The repaired identity is proved in
`barnesPolyBernoulli_eq_sum_binomial_diff`.
-/

public section

open Finset PowerSeries PaperLib.PowerSeries.Umbral
open scoped Polynomial

namespace Papers.arxiv_1312_7171

section Helpers

private lemma sum_range_sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ j ∈ range (n + 1), ∑ l ∈ range (j + 1), f j l =
      ∑ l ∈ range (n + 1), ∑ j ∈ Icc l n, f j l := by
  have hrow : ∀ j ∈ range (n + 1),
      ∑ l ∈ range (j + 1), f j l = ∑ l ∈ range (n + 1), if l ≤ j then f j l else 0 := by
    intro j hj
    rw [← sum_filter]
    congr 1
    ext l
    simp only [mem_filter, mem_range]
    exact ⟨fun hl ↦ ⟨Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp hl).trans
      (Nat.lt_succ_iff.mp (mem_range.mp hj))), Nat.lt_succ_iff.mp hl⟩,
      fun ⟨_, hlj⟩ ↦ Nat.lt_succ_of_le hlj⟩
  rw [sum_congr rfl hrow, sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range, mem_Icc]
  omega

private lemma umbralOp_barnesSeries_X_sub_C_pow {K : Type*} [Field K] [Algebra ℚ K]
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (n : ℕ) (c : K) :
    umbralOp K (barnesSeries a ha) ((Polynomial.X - Polynomial.C c) ^ n) =
      (barnesBernoulli a ha n).comp (Polynomial.X - Polynomial.C c) := by
  have hshift : (Polynomial.X - Polynomial.C c) ^ n =
      umbralOp K (rescale (-c) (exp K)) (Polynomial.X ^ n) := by
    rw [umbralOp_rescale_exp, Polynomial.X_pow_comp, map_neg, ← sub_eq_add_neg]
  rw [hshift, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_comm, map_mul,
    Module.End.mul_eq_comp, LinearMap.comp_apply, ← appellSeq_eq_umbralOp, ← barnesBernoulli_def,
    umbralOp_rescale_exp, map_neg, ← sub_eq_add_neg]

private lemma barnesBernoulli_comp_sub_C {K : Type*} [Field K] [Algebra ℚ K]
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (n : ℕ) (c : K) :
    (barnesBernoulli a ha n).comp (Polynomial.X - Polynomial.C c) =
      ∑ l ∈ range (n + 1),
        ((n.choose l : K) * barnesBernoulliNum a ha (n - l)) •
          (Polynomial.X - Polynomial.C c) ^ l := by
  rw [barnesBernoulli_def, appellSeq_def, Polynomial.sum_comp]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, Polynomial.smul_eq_C_mul,
    mul_assoc, ← eval_appellSeq_zero, ← barnesBernoulli_def, ← barnesBernoulliNum_def]

end Helpers

section ProductExpansions

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Expansion of Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials in terms of
Barnes' multiple Bernoulli numbers and poly-Bernoulli polynomials:
$S_n^{(r,k)}(X \mid a) = \sum_{l=0}^n \binom{n}{l} B_{n-l}(a)\, B_l^{(k)}(X)$. -/
theorem barnesPolyBernoulli_eq_sum_barnesBernoulliNum_mul_polyBernoulli
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    barnesPolyBernoulli a ha k n =
      ∑ l ∈ range (n + 1),
        ((n.choose l : K) * barnesBernoulliNum a ha (n - l)) • polyBernoulli K k l := by
  rw [barnesPolyBernoulli_def, barnesPolyBernoulliSeries_def, appellSeq_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← barnesBernoulli_def, ← barnesBernoulliNum_def, ← polyBernoulli_def]

/-- Pointwise evaluation form of the expansion of mixed-type polynomials in terms of Barnes'
multiple Bernoulli numbers and poly-Bernoulli polynomials. -/
theorem eval_barnesPolyBernoulli_eq_sum_barnesBernoulliNum_mul_polyBernoulli
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      ∑ l ∈ range (n + 1),
        (n.choose l : K) * barnesBernoulliNum a ha (n - l) * (polyBernoulli K k l).eval x := by
  rw [barnesPolyBernoulli_eq_sum_barnesBernoulliNum_mul_polyBernoulli]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

/-- Expansion of Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials in terms of
poly-Bernoulli numbers and Barnes' multiple Bernoulli polynomials:
$S_n^{(r,k)}(X \mid a) = \sum_{l=0}^n \binom{n}{l} B_{n-l}^{(k)}\, B_l(X \mid a)$. -/
theorem barnesPolyBernoulli_eq_sum_polyBernoulliNum_mul_barnesBernoulli
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    barnesPolyBernoulli a ha k n =
      ∑ l ∈ range (n + 1),
        ((n.choose l : K) * polyBernoulliNum K k (n - l)) • barnesBernoulli a ha l := by
  rw [barnesPolyBernoulli_def, barnesPolyBernoulliSeries_def, mul_comm, appellSeq_mul]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← polyBernoulli_def, ← polyBernoulliNum_def, ← barnesBernoulli_def]

/-- Pointwise evaluation form of the expansion of mixed-type polynomials in terms of
poly-Bernoulli numbers and Barnes' multiple Bernoulli polynomials. -/
theorem eval_barnesPolyBernoulli_eq_sum_polyBernoulliNum_mul_barnesBernoulli
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      ∑ l ∈ range (n + 1),
        (n.choose l : K) * polyBernoulliNum K k (n - l) * (barnesBernoulli a ha l).eval x := by
  rw [barnesPolyBernoulli_eq_sum_polyBernoulliNum_mul_barnesBernoulli]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

end ProductExpansions

section BinomialDiffAndErratum

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Truncated triple-sum finite-difference polynomial with inner index $m$ restricted to
$\{l, \dots, n\}$ instead of $\{0, \dots, n\}$:
$\sum_{l=0}^n \sum_{m=l}^n \sum_{j=0}^m (-1)^j \binom{m}{j} \binom{n}{l} (m + 1)^{-k}
B_{n-l}(a)\, (X - j)^l$. -/
noncomputable def paper100cRhs {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    K[X] :=
  ∑ l ∈ range (n + 1),
    ∑ m ∈ Icc l n,
      ∑ j ∈ range (m + 1),
        ((-1 : K) ^ j * (m.choose j : K) * (n.choose l : K) * ((m + 1 : K) ^ (-k)) *
          barnesBernoulliNum a ha (n - l)) • (Polynomial.X - Polynomial.C (j : K)) ^ l

/-- Definitional unfolding of `paper100cRhs`. -/
theorem paper100cRhs_def {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    paper100cRhs a ha k n =
      ∑ l ∈ range (n + 1),
        ∑ m ∈ Icc l n,
          ∑ j ∈ range (m + 1),
            ((-1 : K) ^ j * (m.choose j : K) * (n.choose l : K) * ((m + 1 : K) ^ (-k)) *
              barnesBernoulliNum a ha (n - l)) • (Polynomial.X - Polynomial.C (j : K)) ^ l := by
  rw [paper100cRhs]

/-- Pointwise evaluation formula for `paper100cRhs`. -/
theorem eval_paper100cRhs {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (x : K) :
    (paper100cRhs a ha k n).eval x =
      ∑ l ∈ range (n + 1),
        ∑ m ∈ Icc l n,
          ∑ j ∈ range (m + 1),
            (-1 : K) ^ j * (m.choose j : K) * (n.choose l : K) * ((m + 1 : K) ^ (-k)) *
              barnesBernoulliNum a ha (n - l) * (x - (j : K)) ^ l := by
  rw [paper100cRhs_def]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

private lemma barnesSeries_singleton_one (ha : ∀ j : Fin 1, (![1] : Fin 1 → K) j ≠ 0) :
    barnesSeries (![1] : Fin 1 → K) ha = bernoulliPowerSeries K := by
  rw [barnesSeries_def, Fin.prod_univ_one]
  simp

private lemma barnesBernoulliNum_singleton_one_zero
    (ha : ∀ j : Fin 1, (![1] : Fin 1 → K) j ≠ 0) :
    barnesBernoulliNum (![1] : Fin 1 → K) ha 0 = 1 := by
  rw [barnesBernoulliNum_def, barnesBernoulli_def, eval_appellSeq_zero,
    barnesSeries_singleton_one, bernoulliPowerSeries, coeff_mk]
  simp

private lemma two_ne_zero_of_algebra_rat : (2 : K) ≠ 0 := by
  intro h
  have hq : (2 : ℚ) = 0 := (algebraMap ℚ K).injective (by simpa using h)
  norm_num at hq

private lemma barnesBernoulliNum_singleton_one_one
    (ha : ∀ j : Fin 1, (![1] : Fin 1 → K) j ≠ 0) :
    barnesBernoulliNum (![1] : Fin 1 → K) ha 1 = -1 / 2 := by
  rw [barnesBernoulliNum_def, barnesBernoulli_def, eval_appellSeq_zero,
    barnesSeries_singleton_one, bernoulliPowerSeries, coeff_mk]
  simp [bernoulli_one]

private lemma eval_barnesPolyBernoulli_singleton_one_zero_one_one
    (ha : ∀ j : Fin 1, (![1] : Fin 1 → K) j ≠ 0) :
    (barnesPolyBernoulli (![1] : Fin 1 → K) ha 0 1).eval 1 = 3 / 2 := by
  rw [eval_barnesPolyBernoulli_eq_sum_barnesBernoulliNum_mul_polyBernoulli, sum_range_succ,
    sum_range_one, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, polyBernoulli_natCast,
    polyBernoulli_natCast]
  have hp0 : Polynomial.polyBernoulli 0 0 = 1 := Polynomial.polyBernoulli_zero_right 0
  have hp1 : Polynomial.polyBernoulli 0 1 = Polynomial.X + 1 := by
    rw [Polynomial.polyBernoulli_def, sum_range_succ, sum_range_one]
    simp [Bernoulli.polyBernoulli_zero_left, Polynomial.monomial_one_right_eq_X_pow]
  rw [hp0, hp1, Polynomial.map_one, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    one_mul, Polynomial.eval_one, Polynomial.eval_add, Polynomial.eval_X, mul_one,
    barnesBernoulliNum_singleton_one_zero, barnesBernoulliNum_singleton_one_one]
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_algebra_rat
  field_simp
  ring

private lemma eval_paper100cRhs_singleton_one_zero_one_one
    (ha : ∀ j : Fin 1, (![1] : Fin 1 → K) j ≠ 0) :
    (paper100cRhs (![1] : Fin 1 → K) ha 0 1).eval 1 = 1 / 2 := by
  rw [eval_paper100cRhs, sum_range_succ, sum_range_one]
  have hI0 : (Icc 0 1 : Finset ℕ) = {0, 1} := by decide
  have hI1 : (Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [hI0, hI1, sum_pair (by decide), sum_singleton]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, Nat.choose_self, neg_zero, zpow_zero, pow_zero, pow_one, mul_one,
    one_mul, Nat.cast_zero, Nat.cast_one, sub_zero, sub_self,
    barnesBernoulliNum_singleton_one_zero, barnesBernoulliNum_singleton_one_one]
  have h2 : (2 : K) ≠ 0 := two_ne_zero_of_algebra_rat
  field_simp
  ring

/-- Universal refutation of the truncated summation formula `paper100cRhs` over any field $K$ of
characteristic zero, witnessed at $r = 1$, $a = (1)$, $k = 0$, $n = 1$, $x = 1$. -/
theorem not_forall_barnesPolyBernoulli_eq_paper100c :
    ¬ ∀ (r : ℕ) (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ),
      barnesPolyBernoulli a ha k n = paper100cRhs a ha k n := by
  intro h
  have ha : ∀ j : Fin 1, (![1] : Fin 1 → K) j ≠ 0 := fun j ↦ by
    fin_cases j
    exact one_ne_zero
  have hev := congrArg (Polynomial.eval (1 : K)) (h 1 (![1] : Fin 1 → K) ha 0 1)
  rw [eval_barnesPolyBernoulli_singleton_one_zero_one_one,
    eval_paper100cRhs_singleton_one_zero_one_one] at hev
  have hq : algebraMap ℚ K (3 / 2) = algebraMap ℚ K (1 / 2) := by
    simpa using hev
  have hq' : (3 / 2 : ℚ) = 1 / 2 := (algebraMap ℚ K).injective hq
  norm_num at hq'

/-- Repaired binomial finite-difference expansion for Barnes' multiple Bernoulli and
poly-Bernoulli mixed-type polynomials, summing $m$ over the full range $0 \le m \le n$:
$S_n^{(r,k)}(X \mid a) = \sum_{l=0}^n \sum_{m=0}^n \sum_{j=0}^m (-1)^j \binom{m}{j}
\binom{n}{l} (m + 1)^{-k} B_{n-l}(a)\, (X - j)^l$. -/
theorem barnesPolyBernoulli_eq_sum_binomial_diff
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    barnesPolyBernoulli a ha k n =
      ∑ l ∈ range (n + 1),
        ∑ m ∈ range (n + 1),
          ∑ j ∈ range (m + 1),
            ((-1 : K) ^ j * (m.choose j : K) * (n.choose l : K) * ((m + 1 : K) ^ (-k)) *
              barnesBernoulliNum a ha (n - l)) • (Polynomial.X - Polynomial.C (j : K)) ^ l := by
  rw [barnesPolyBernoulli_def, barnesPolyBernoulliSeries_def, ← umbralOp_appellSeq,
    ← polyBernoulli_def, polyBernoulli_eq_sum_binomial_diff, map_sum]
  have hinner :
      ∑ m ∈ range (n + 1),
        umbralOp K (barnesSeries a ha) (((m + 1 : K) ^ (-k)) •
          ∑ j ∈ range (m + 1),
            ((-1 : K) ^ j * (m.choose j : K)) • (Polynomial.X - Polynomial.C (j : K)) ^ n) =
      ∑ m ∈ range (n + 1),
        ∑ l ∈ range (n + 1),
          ∑ j ∈ range (m + 1),
            ((-1 : K) ^ j * (m.choose j : K) * (n.choose l : K) * ((m + 1 : K) ^ (-k)) *
              barnesBernoulliNum a ha (n - l)) •
              (Polynomial.X - Polynomial.C (j : K)) ^ l := by
    refine sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_sum, Finset.smul_sum]
    have hj_term :
        ∑ j ∈ range (m + 1),
          ((m + 1 : K) ^ (-k)) •
            umbralOp K (barnesSeries a ha)
              (((-1 : K) ^ j * (m.choose j : K)) • (Polynomial.X - Polynomial.C (j : K)) ^ n) =
        ∑ j ∈ range (m + 1),
          ∑ l ∈ range (n + 1),
            ((-1 : K) ^ j * (m.choose j : K) * (n.choose l : K) * ((m + 1 : K) ^ (-k)) *
              barnesBernoulliNum a ha (n - l)) •
              (Polynomial.X - Polynomial.C (j : K)) ^ l := by
      refine sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, umbralOp_barnesSeries_X_sub_C_pow, barnesBernoulli_comp_sub_C,
        Finset.smul_sum, Finset.smul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      ring
    rw [hj_term, Finset.sum_comm]
  rw [hinner, Finset.sum_comm]

/-- Pointwise evaluation form of the repaired binomial finite-difference expansion for Barnes'
multiple Bernoulli and poly-Bernoulli mixed-type polynomials. -/
theorem eval_barnesPolyBernoulli_eq_sum_binomial_diff
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      ∑ l ∈ range (n + 1),
        ∑ m ∈ range (n + 1),
          ∑ j ∈ range (m + 1),
            (-1 : K) ^ j * (m.choose j : K) * (n.choose l : K) * ((m + 1 : K) ^ (-k)) *
              barnesBernoulliNum a ha (n - l) * (x - (j : K)) ^ l := by
  rw [barnesPolyBernoulli_eq_sum_binomial_diff]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

end BinomialDiffAndErratum

section LiteralCounterexample

/-- Concrete counterexample over `ℚ` at `r = 1`, `a = ![1]`, `k = 0`, `n = 1`, `x = 1`:
`barnesPolyBernoulli` evaluates to `3 / 2`, `paper100cRhs` evaluates to `1 / 2`, and the two
polynomials are distinct. -/
theorem barnesPolyBernoulli_literal_100c_counterexample
    (ha : ∀ j : Fin 1, (![1] : Fin 1 → ℚ) j ≠ 0) :
    (barnesPolyBernoulli (![1] : Fin 1 → ℚ) ha 0 1).eval 1 = 3 / 2 ∧
      (paper100cRhs (![1] : Fin 1 → ℚ) ha 0 1).eval 1 = 1 / 2 ∧
      barnesPolyBernoulli (![1] : Fin 1 → ℚ) ha 0 1 ≠
        paper100cRhs (![1] : Fin 1 → ℚ) ha 0 1 := by
  have hlhs : (barnesPolyBernoulli (![1] : Fin 1 → ℚ) ha 0 1).eval 1 = 3 / 2 := by
    simpa using eval_barnesPolyBernoulli_singleton_one_zero_one_one ha
  have hrhs : (paper100cRhs (![1] : Fin 1 → ℚ) ha 0 1).eval 1 = 1 / 2 := by
    simpa using eval_paper100cRhs_singleton_one_zero_one_one ha
  refine ⟨hlhs, hrhs, fun h ↦ ?_⟩
  have hev := congrArg (Polynomial.eval (1 : ℚ)) h
  rw [hlhs, hrhs] at hev
  norm_num at hev

end LiteralCounterexample

section StirlingAndMonomialExpansions

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Stirling-number monomial expansion for Barnes' multiple Bernoulli and poly-Bernoulli
mixed-type polynomials:
$S_n^{(r,k)}(X \mid a) = \sum_{l=0}^n \bigl(\sum_{j=l}^n \sum_{m=0}^{n-j} (-1)^{n-m-j}
\binom{n}{j} \binom{j}{l} \frac{m!}{(m+1)^k} S_2(n - j, m)\, B_{j-l}(a)\bigr) X^l$. -/
theorem barnesPolyBernoulli_eq_sum_stirlingSecond
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    barnesPolyBernoulli a ha k n =
      ∑ l ∈ range (n + 1),
        (∑ j ∈ Icc l n, ∑ m ∈ range (n - j + 1),
          (-1 : K) ^ (n - m - j) * (n.choose j : K) * (j.choose l : K) *
            (m.factorial : K) * ((m + 1 : K) ^ (-k)) *
            (Nat.stirlingSecond (n - j) m : K) *
            barnesBernoulliNum a ha (j - l)) •
          Polynomial.X ^ l := by
  rw [barnesPolyBernoulli_def, barnesPolyBernoulliSeries_def, ← umbralOp_appellSeq,
    ← polyBernoulli_def, polyBernoulli_eq_sum_stirlingSecond, map_sum]
  have houter :
      ∑ j ∈ range (n + 1),
        umbralOp K (barnesSeries a ha)
          ((∑ m ∈ range (n - j + 1),
            (-1 : K) ^ (n - m - j) * ((m + 1 : K) ^ (-k)) * (n.choose j : K) *
              (m.factorial : K) * (Nat.stirlingSecond (n - j) m : K)) •
            Polynomial.X ^ j) =
      ∑ j ∈ range (n + 1),
        ∑ l ∈ range (j + 1),
          (∑ m ∈ range (n - j + 1),
            (-1 : K) ^ (n - m - j) * (n.choose j : K) * (j.choose l : K) *
              (m.factorial : K) * ((m + 1 : K) ^ (-k)) *
              (Nat.stirlingSecond (n - j) m : K) *
              barnesBernoulliNum a ha (j - l)) •
            Polynomial.X ^ l := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, ← appellSeq_eq_umbralOp, ← barnesBernoulli_def, barnesBernoulli_def,
      appellSeq_def, Finset.smul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, mul_assoc, ← eval_appellSeq_zero, ← barnesBernoulli_def,
      ← barnesBernoulliNum_def, smul_smul]
    congr 1
    rw [Finset.sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    ring
  rw [houter, sum_range_sum_range_succ_eq_sum_Icc]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_smul]

/-- Pointwise evaluation form of the Stirling-number monomial expansion for Barnes' multiple
Bernoulli and poly-Bernoulli mixed-type polynomials. -/
theorem eval_barnesPolyBernoulli_eq_sum_stirlingSecond
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      ∑ l ∈ range (n + 1),
        (∑ j ∈ Icc l n, ∑ m ∈ range (n - j + 1),
          (-1 : K) ^ (n - m - j) * (n.choose j : K) * (j.choose l : K) *
            (m.factorial : K) * ((m + 1 : K) ^ (-k)) *
            (Nat.stirlingSecond (n - j) m : K) *
            barnesBernoulliNum a ha (j - l)) *
          x ^ l := by
  rw [barnesPolyBernoulli_eq_sum_stirlingSecond]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

/-- Monomial expansion of Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials in
terms of the mixed-type numbers:
$S_n^{(r,k)}(X \mid a) = \sum_{j=0}^n \binom{n}{j} S_{n-j}^{(r,k)}(a)\, X^j$. -/
theorem barnesPolyBernoulli_eq_sum_choose_num
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    barnesPolyBernoulli a ha k n =
      ∑ j ∈ range (n + 1),
        ((n.choose j : K) * barnesPolyBernoulliNum a ha k (n - j)) • Polynomial.X ^ j := by
  rw [barnesPolyBernoulli_def, appellSeq_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, mul_assoc, ← eval_appellSeq_zero, ← barnesPolyBernoulli_def,
    ← barnesPolyBernoulliNum_def]

/-- Pointwise evaluation form of the monomial expansion of Barnes' multiple Bernoulli and
poly-Bernoulli mixed-type polynomials in terms of the mixed-type numbers. -/
theorem eval_barnesPolyBernoulli_eq_sum_choose_num
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      ∑ j ∈ range (n + 1),
        (n.choose j : K) * barnesPolyBernoulliNum a ha k (n - j) * x ^ j := by
  rw [barnesPolyBernoulli_eq_sum_choose_num]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

end StirlingAndMonomialExpansions

section ShefferAddition

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Sheffer binomial addition identity (polynomial shift form) for Barnes' multiple Bernoulli and
poly-Bernoulli mixed-type polynomials:
$S_n^{(r,k)}(X + y \mid a) = \sum_{j=0}^n \binom{n}{j} y^{n-j} S_j^{(r,k)}(X \mid a)$. -/
theorem barnesPolyBernoulli_comp_X_add_C
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (y : K) :
    (barnesPolyBernoulli a ha k n).comp (Polynomial.X + Polynomial.C y) =
      ∑ j ∈ range (n + 1),
        ((n.choose j : K) * y ^ (n - j)) • barnesPolyBernoulli a ha k j := by
  have h := (isShefferSeq_barnesPolyBernoulli a ha k).comp_add_C isShefferSeq_X_pow n y
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h

/-- Sheffer binomial addition identity (pointwise evaluation form) for Barnes' multiple Bernoulli
and poly-Bernoulli mixed-type polynomials:
$S_n^{(r,k)}(x + y \mid a) = \sum_{j=0}^n \binom{n}{j} S_j^{(r,k)}(x \mid a)\, y^{n-j}$. -/
theorem barnesPolyBernoulli_eval_add
    {r : ℕ} (a : Fin r → K) (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (x y : K) :
    (barnesPolyBernoulli a ha k n).eval (x + y) =
      ∑ j ∈ range (n + 1),
        (n.choose j : K) * (barnesPolyBernoulli a ha k j).eval x * y ^ (n - j) := by
  have h := (isShefferSeq_barnesPolyBernoulli a ha k).eval_add isShefferSeq_X_pow n x y
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h

end ShefferAddition

end Papers.arxiv_1312_7171
