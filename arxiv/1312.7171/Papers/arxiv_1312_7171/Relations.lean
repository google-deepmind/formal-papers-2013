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

import Mathlib.Algebra.Polynomial.Eval.Coeff
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Exp

/-!
# Umbral Relations for Barnes' Multiple Bernoulli and Poly-Bernoulli Mixed-Type Polynomials

This module establishes the umbral connection identities for Barnes' multiple Bernoulli and
poly-Bernoulli mixed-type polynomials $S_n^{(r, k)}(X \mid a_1, \dots, a_r)$ and numbers
$S_n^{(r, k)}(a_1, \dots, a_r)$ over any field $K$ of characteristic zero
(`[Field K] [Algebra ℚ K]`), together with a joint non-vacuity and separation witness on `ℚ`.

## Main declarations

- `Papers.«arxiv-1312.7171».derivative_polylog_subst`: formal derivative identity
  $\frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_k(1 - e^{-X}) =
  e^{-X} \frac{\mathrm{Li}_{k-1}(1 - e^{-X})}{1 - e^{-X}}$.
- `Papers.«arxiv-1312.7171».sum_choose_neg_one_pow_barnesPolyBernoulliNum`: alternating binomial
  relation connecting mixed-type numbers $S_m^{(r,k)}(a)$ with poly-Bernoulli numbers
  $B_m^{(k-1)}$ and Barnes' multiple Bernoulli numbers $B_{n-l}(a)$.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_sum_descPochhammer` and
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_sum_descPochhammer`: expansion of
  $S_n^{(r,k)}(X \mid a)$ in falling factorials via Stirling numbers of the second kind.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_sum_ascPochhammer` and
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_sum_ascPochhammer`: expansion of
  $S_n^{(r,k)}(X \mid a)$ in rising factorials via evaluations at $-m$.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_sum_frobeniusEuler` and
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_sum_frobeniusEuler`: expansion of
  $S_n^{(r,k)}(X \mid a)$ in higher-order Frobenius-Euler polynomials $H_m^{(s)}(X \mid \lambda)$.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_sum_higherOrderBernoulli` and
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_sum_higherOrderBernoulli`: expansion of
  $S_n^{(r,k)}(X \mid a)$ in higher-order Bernoulli polynomials $\mathfrak{B}_m^{(s)}(X)$.
- `Papers.«arxiv-1312.7171».exists_barnesPolyBernoulli_witness`: joint Sheffer satisfiability,
  exact evaluation, and polynomial separation witness on `ℚ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1312.7171v1`), Subsections
3.5–3.9 (lines 501–664):
- Subsection 3.5 (Theorem 5, Eq. (28)): `sum_choose_neg_one_pow_barnesPolyBernoulliNum`.
- Subsection 3.6 (Theorem 6, Eq. (29)): `barnesPolyBernoulli_eq_sum_descPochhammer`,
  `eval_barnesPolyBernoulli_eq_sum_descPochhammer`.
- Subsection 3.7 (Theorem 7, Eq. (30)): `barnesPolyBernoulli_eq_sum_ascPochhammer`,
  `eval_barnesPolyBernoulli_eq_sum_ascPochhammer`.
- Subsection 3.8 (Theorem 8, Eq. (31)): `barnesPolyBernoulli_eq_sum_frobeniusEuler`,
  `eval_barnesPolyBernoulli_eq_sum_frobeniusEuler`.
- Subsection 3.9 (Theorem 9, Eq. (32)): `barnesPolyBernoulli_eq_sum_higherOrderBernoulli`,
  `eval_barnesPolyBernoulli_eq_sum_higherOrderBernoulli`.
-/

public section

open Finset PowerSeries PaperLib.PowerSeries PaperLib.PowerSeries.Umbral
open scoped Polynomial

namespace Papers.arxiv_1312_7171

section RationalFactorialHelpers

private lemma factorial_mul_inv_factorial {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) :
    (n.factorial : K) * algebraMap ℚ K (1 / (n.factorial : ℚ)) = 1 := by
  rw [← map_natCast (algebraMap ℚ K) n.factorial, ← map_mul,
    mul_one_div_cancel (by positivity : (n.factorial : ℚ) ≠ 0), map_one]

private lemma factorial_mul_inv_mul_inv {K : Type*} [Field K] [Algebra ℚ K] {l n : ℕ}
    (hln : l ≤ n) :
    (n.factorial : K) * algebraMap ℚ K (1 / (l.factorial : ℚ)) *
        algebraMap ℚ K (1 / ((n - l).factorial : ℚ)) =
      (n.choose l : K) := by
  rw [← map_natCast (algebraMap ℚ K) n.factorial, ← map_mul, ← map_mul,
    ← map_natCast (algebraMap ℚ K) (n.choose l)]
  congr 1
  have hch : (n.choose l : ℚ) * (l.factorial : ℚ) * ((n - l).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
  have hl : (l.factorial : ℚ) ≠ 0 := by positivity
  have hnl : ((n - l).factorial : ℚ) ≠ 0 := by positivity
  field_simp [hl, hnl]
  linarith

private lemma factorial_div_mul_inv_sub {K : Type*} [Field K] [Algebra ℚ K] {m n : ℕ}
    (hmn : m ≤ n) :
    algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
        algebraMap ℚ K (1 / ((n - m).factorial : ℚ)) =
      (n.choose m : K) := by
  rw [← map_mul, ← map_natCast (algebraMap ℚ K) (n.choose m)]
  congr 1
  have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hnm : ((n - m).factorial : ℚ) ≠ 0 := by positivity
  field_simp [hm, hnm]
  linarith

private lemma factorial_div_mul_stirling_coeff {K : Type*} [Field K] [Algebra ℚ K]
    {m l n : ℕ} (hln : l ≤ n) :
    algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
        ((m.factorial : K) *
          algebraMap ℚ K ((Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)) *
          algebraMap ℚ K (1 / ((n - l).factorial : ℚ))) =
      (Nat.stirlingSecond l m : K) * (n.choose l : K) := by
  have hm_cancel : algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) * (m.factorial : K) =
      (n.factorial : K) := by
    rw [← map_natCast (algebraMap ℚ K) m.factorial, ← map_mul,
      div_mul_cancel₀ _ (by positivity : (m.factorial : ℚ) ≠ 0), map_natCast]
  calc
    algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
        ((m.factorial : K) *
          algebraMap ℚ K ((Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)) *
          algebraMap ℚ K (1 / ((n - l).factorial : ℚ)))
        = (algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) * (m.factorial : K)) *
            algebraMap ℚ K ((Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)) *
            algebraMap ℚ K (1 / ((n - l).factorial : ℚ)) := by ring
    _ = (Nat.stirlingSecond l m : K) *
          ((n.factorial : K) * algebraMap ℚ K (1 / (l.factorial : ℚ)) *
            algebraMap ℚ K (1 / ((n - l).factorial : ℚ))) := by
          rw [hm_cancel, div_eq_mul_inv, ← one_div, map_mul, map_natCast]
          ring
    _ = (Nat.stirlingSecond l m : K) * (n.choose l : K) := by
          rw [factorial_mul_inv_mul_inv hln]

private lemma factorial_div_mul_higherOrderBernoulli_coeff {K : Type*} [Field K] [Algebra ℚ K]
    {m l n s : ℕ} (hmn : m ≤ n) (hl : l ≤ n - m) :
    algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
        (algebraMap ℚ K ((s.factorial : ℚ) * (Nat.stirlingSecond (l + s) s : ℚ) /
            ((l + s).factorial : ℚ)) *
          algebraMap ℚ K (1 / ((n - m - l).factorial : ℚ))) =
      (n.choose m : K) * (((n - m).choose l : K) / ((l + s).choose l : K)) *
        (Nat.stirlingSecond (l + s) s : K) := by
  have hch_m : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hch_l : ((n - m).choose l : ℚ) * (l.factorial : ℚ) * ((n - m - l).factorial : ℚ) =
      ((n - m).factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  have hch_ls : ((l + s).choose l : ℚ) * (l.factorial : ℚ) * (s.factorial : ℚ) =
      ((l + s).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l s)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hpos_ls : ((l + s).choose l : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right l s)).ne'
  rw [← map_natCast (algebraMap ℚ K) (n.choose m),
    ← map_natCast (algebraMap ℚ K) ((n - m).choose l),
    ← map_natCast (algebraMap ℚ K) ((l + s).choose l),
    ← map_natCast (algebraMap ℚ K) (Nat.stirlingSecond (l + s) s),
    ← map_div₀, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  congr 1
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hls : ((l + s).factorial : ℚ) ≠ 0 := by positivity
  have hnml : ((n - m - l).factorial : ℚ) ≠ 0 := by positivity
  field_simp [hm, hls, hnml, hpos_ls]
  rw [← hch_m, ← hch_l, ← hch_ls]
  ring

end RationalFactorialHelpers

section Relations

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Formal derivative identity
$\frac{\mathrm{d}}{\mathrm{d}X} \mathrm{Li}_k(1 - e^{-X}) =
e^{-X} \frac{\mathrm{Li}_{k-1}(1 - e^{-X})}{1 - e^{-X}}$. -/
theorem derivative_polylog_subst (k : ℤ) :
    d⁄dX ((polylog K k).subst (1 - evalNegHom (exp K))) =
      evalNegHom (exp K) * polyBernoulliSeries K (k - 1) := by
  have hmul : (exp K - 1) * d⁄dX ((polylog K k).subst (1 - evalNegHom (exp K))) =
      (exp K - 1) * (evalNegHom (exp K) * polyBernoulliSeries K (k - 1)) := by
    rw [exp_sub_one_mul_derivative_polylog_subst,
      ← one_sub_evalNegHom_exp_mul_polylogDivX_subst, ← polyBernoulliSeries_def]
    have hexp : (exp K - 1) * evalNegHom (exp K) = 1 - evalNegHom (exp K) := by
      rw [sub_mul, one_mul, exp_mul_exp_neg_eq_one]
    rw [← mul_assoc, hexp]
  have hX : d⁄dX ((polylog K k).subst (1 - evalNegHom (exp K))) * PowerSeries.X =
      (evalNegHom (exp K) * polyBernoulliSeries K (k - 1)) * PowerSeries.X := by
    calc
      d⁄dX ((polylog K k).subst (1 - evalNegHom (exp K))) * PowerSeries.X
          = d⁄dX ((polylog K k).subst (1 - evalNegHom (exp K))) *
              ((exp K - 1) * bernoulliPowerSeries K) := by
            rw [mul_comm (exp K - 1), bernoulliPowerSeries_mul_exp_sub_one]
      _ = ((exp K - 1) * d⁄dX ((polylog K k).subst (1 - evalNegHom (exp K)))) *
            bernoulliPowerSeries K := by ring
      _ = ((exp K - 1) * (evalNegHom (exp K) * polyBernoulliSeries K (k - 1))) *
            bernoulliPowerSeries K := by rw [hmul]
      _ = (evalNegHom (exp K) * polyBernoulliSeries K (k - 1)) *
            (bernoulliPowerSeries K * (exp K - 1)) := by ring
      _ = (evalNegHom (exp K) * polyBernoulliSeries K (k - 1)) * PowerSeries.X := by
            rw [bernoulliPowerSeries_mul_exp_sub_one]
  exact mul_X_cancel hX

private lemma factorial_succ_mul_coeff_polylog_subst (k : ℤ) (l : ℕ) :
    ((l + 1).factorial : K) * coeff (l + 1) ((polylog K k).subst (1 - evalNegHom (exp K))) =
      ∑ m ∈ range (l + 1),
        (-1 : K) ^ (l - m) * (l.choose m : K) * polyBernoulliNum K (k - 1) m := by
  have hderiv := congrArg (coeff l) (derivative_polylog_subst (K := K) k)
  rw [coeff_derivative, mul_comm (coeff (l + 1) _) ((l : K) + 1),
    mul_comm (evalNegHom (exp K)), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hderiv
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_assoc,
    mul_left_comm ((l : K) + 1) (l.factorial : K), hderiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  dsimp only
  have hml : m ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [coeff_polyBernoulliSeries, evalNegHom, coeff_rescale, coeff_exp]
  calc
    (l.factorial : K) *
        ((algebraMap ℚ K (1 / (m.factorial : ℚ)) * polyBernoulliNum K (k - 1) m) *
          ((-1 : K) ^ (l - m) * algebraMap ℚ K (1 / ((l - m).factorial : ℚ))))
        = (-1 : K) ^ (l - m) *
            ((l.factorial : K) * algebraMap ℚ K (1 / (m.factorial : ℚ)) *
              algebraMap ℚ K (1 / ((l - m).factorial : ℚ))) *
            polyBernoulliNum K (k - 1) m := by ring
    _ = (-1 : K) ^ (l - m) * (l.choose m : K) * polyBernoulliNum K (k - 1) m := by
          rw [factorial_mul_inv_mul_inv hml]

/-- Alternating binomial relation expressing a binomial combination of Barnes' multiple Bernoulli
and poly-Bernoulli mixed-type numbers $S_m^{(r, k)}(a)$ in terms of poly-Bernoulli numbers
$B_m^{(k - 1)}$ and Barnes' multiple Bernoulli numbers $B_{n - l}(a)$. -/
theorem sum_choose_neg_one_pow_barnesPolyBernoulliNum
    {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    (∑ m ∈ range (n + 1),
      ((n + 1).choose m : K) * (-1 : K) ^ (n - m) * barnesPolyBernoulliNum a ha k m) =
      ∑ l ∈ range (n + 1),
        ∑ m ∈ range (l + 1),
          (-1 : K) ^ (l - m) * (l.choose m : K) * ((n + 1).choose (l + 1) : K) *
            polyBernoulliNum K (k - 1) m * barnesBernoulliNum a ha (n - l) := by
  let L : K⟦X⟧ := (polylog K k).subst (1 - evalNegHom (exp K))
  have hL_eq : L = (1 - evalNegHom (exp K)) * polyBernoulliSeries K k := by
    dsimp [L]
    rw [← one_sub_evalNegHom_exp_mul_polylogDivX_subst, ← polyBernoulliSeries_def]
  have hL0 : coeff 0 L = 0 := by
    rw [coeff_zero_eq_constantCoeff, hL_eq, map_mul, constantCoeff_one_sub_evalNegHom_exp,
      zero_mul]
  have hLHS :
      umbralEval K (barnesSeries a ha * L) (Polynomial.X ^ (n + 1)) =
        ∑ m ∈ range (n + 1),
          ((n + 1).choose m : K) * (-1 : K) ^ (n - m) * barnesPolyBernoulliNum a ha k m := by
    have hprod : barnesSeries a ha * L =
        barnesPolyBernoulliSeries a ha k * (1 - evalNegHom (exp K)) := by
      rw [hL_eq, ← mul_assoc, barnesPolyBernoulliSeries_def, mul_comm (barnesSeries a ha)]
      ring
    have hop : umbralOp K (1 - evalNegHom (exp K)) (Polynomial.X ^ (n + 1)) =
        ∑ m ∈ range (n + 1),
          (((n + 1).choose m : K) * (-1 : K) ^ (n - m)) • Polynomial.X ^ m := by
      rw [map_sub, map_one, Module.End.one_eq_id, LinearMap.sub_apply, LinearMap.id_apply,
        umbralOp_evalNegHom_exp, Polynomial.X_pow_comp,
        show (Polynomial.X - 1 : K[X]) = Polynomial.X + (-1 : K[X]) from sub_eq_add_neg _ _,
        (Commute.all Polynomial.X (-1 : K[X])).add_pow, sum_range_succ, Nat.sub_self, pow_zero,
        Nat.choose_self, Nat.cast_one, mul_one, mul_one, add_comm _ (Polynomial.X ^ (n + 1)),
        sub_add_cancel_left, ← sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hpow : (-1 : K[X]) ^ (n + 1 - m) = -((-1 : K[X]) ^ (n - m)) := by
        rw [show n + 1 - m = n - m + 1 by omega, pow_succ]
        ring
      rw [hpow, Polynomial.smul_eq_C_mul, map_mul, map_natCast, map_pow, map_neg, map_one]
      ring
    rw [hprod, umbralEval_mul, hop, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul, umbralEval_X_pow, coeff_barnesPolyBernoulliSeries,
      ← mul_assoc (m.factorial : K), factorial_mul_inv_factorial, one_mul, mul_assoc]
  have hRHS :
      umbralEval K (barnesSeries a ha * L) (Polynomial.X ^ (n + 1)) =
        ∑ l ∈ range (n + 1),
          ∑ m ∈ range (l + 1),
            (-1 : K) ^ (l - m) * (l.choose m : K) * ((n + 1).choose (l + 1) : K) *
              polyBernoulliNum K (k - 1) m * barnesBernoulliNum a ha (n - l) := by
    rw [mul_comm, umbralEval_mul, ← appellSeq_eq_umbralOp, ← barnesBernoulli_def,
      barnesBernoulli_def, appellSeq_def, map_sum, sum_range_succ']
    have hzero : umbralEval K L
        (Polynomial.C (((n + 1).choose 0 : K) * ((n + 1 - 0).factorial : K) *
            coeff (n + 1 - 0) (barnesSeries a ha)) *
          Polynomial.X ^ 0) = 0 := by
      rw [← Polynomial.smul_eq_C_mul, map_smul, umbralEval_X_pow, hL0, mul_zero, smul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, umbralEval_X_pow,
      Nat.add_sub_add_right, coeff_barnesSeries]
    have hbb : ((n + 1).choose (l + 1) : K) * ((n - l).factorial : K) *
        (algebraMap ℚ K (1 / ((n - l).factorial : ℚ)) * barnesBernoulliNum a ha (n - l)) =
        ((n + 1).choose (l + 1) : K) * barnesBernoulliNum a ha (n - l) := by
      rw [mul_assoc _ ((n - l).factorial : K), ← mul_assoc ((n - l).factorial : K),
        factorial_mul_inv_factorial, one_mul]
    rw [hbb, mul_assoc (((n + 1).choose (l + 1) : K)),
      factorial_succ_mul_coeff_polylog_subst (K := K) k l, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  exact hLHS.symm.trans hRHS

private lemma coeff_exp_sub_one_pow (m l : ℕ) :
    coeff l ((exp K - 1) ^ m) =
      (m.factorial : K) * algebraMap ℚ K ((Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)) := by
  have hev : (exp K - 1 : K⟦X⟧) = -(evalNegHom (1 - evalNegHom (exp K))) := by
    rw [map_sub, map_one, evalNegHom, rescale_rescale, neg_one_mul, neg_neg, rescale_one,
      RingHom.id_apply]
    ring
  have hpow : (-1 : K⟦X⟧) ^ m = PowerSeries.C ((-1 : K) ^ m) := by simp
  have hcoeff (s : K⟦X⟧) : coeff l (evalNegHom s) = (-1 : K) ^ l * coeff l s := by
    rw [evalNegHom, coeff_rescale]
  rw [hev, neg_pow, hpow, ← map_pow, coeff_C_mul, hcoeff, coeff_one_sub_evalNegHom_exp_pow]
  by_cases hlm : l < m
  · simp [Nat.stirlingSecond_eq_zero_of_lt hlm]
  · have hml : m ≤ l := Nat.le_of_not_lt hlm
    have hsign : (-1 : K) ^ m * ((-1 : K) ^ l * (-1 : K) ^ (l - m)) = 1 := by
      rw [← pow_add, ← pow_add, show m + (l + (l - m)) = 2 * l by omega, pow_mul]
      norm_num
    calc
      (-1 : K) ^ m * ((-1 : K) ^ l *
          algebraMap ℚ K ((-1 : ℚ) ^ (l - m) * (m.factorial : ℚ) *
            (Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)))
          = ((-1 : K) ^ m * ((-1 : K) ^ l * (-1 : K) ^ (l - m))) *
              ((m.factorial : K) *
                algebraMap ℚ K ((Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ))) := by
            simp only [mul_div_assoc, mul_assoc, map_mul, map_pow, map_neg, map_one,
              map_natCast]
      _ = (m.factorial : K) *
            algebraMap ℚ K ((Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)) := by
          rw [hsign, one_mul]

private lemma coeff_sheffer_stirling_sum (f : K⟦X⟧) (v : ℕ → K)
    (hf : ∀ p, coeff p f = algebraMap ℚ K (1 / (p.factorial : ℚ)) * v p) (m n : ℕ) :
    algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) * coeff n (f * (exp K - 1) ^ m) =
      ∑ l ∈ Icc m n, (Nat.stirlingSecond l m : K) * (n.choose l : K) * v (n - l) := by
  rw [mul_comm f, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  have hsub : Icc m n ⊆ range (n + 1) :=
    fun l hl ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hl).2)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    dsimp only
    have hln : l ≤ n := (mem_Icc.mp hl).2
    rw [coeff_exp_sub_one_pow, hf]
    calc
      algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
          ((m.factorial : K) *
            algebraMap ℚ K ((Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)) *
            (algebraMap ℚ K (1 / ((n - l).factorial : ℚ)) * v (n - l)))
          = algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
              ((m.factorial : K) *
                algebraMap ℚ K ((Nat.stirlingSecond l m : ℚ) / (l.factorial : ℚ)) *
                algebraMap ℚ K (1 / ((n - l).factorial : ℚ))) * v (n - l) := by ring
      _ = (Nat.stirlingSecond l m : K) * (n.choose l : K) * v (n - l) := by
          rw [factorial_div_mul_stirling_coeff hln]
  · intro l hl hnot
    dsimp only
    have hlm : l < m := by
      simp only [mem_range, mem_Icc, not_and] at hl hnot
      omega
    simp [coeff_exp_sub_one_pow, Nat.stirlingSecond_eq_zero_of_lt hlm]

/-- Expansion of $S_n^{(r, k)}(X \mid a_1, \dots, a_r)$ in falling factorials $(X)_m$ via
Stirling numbers of the second kind. -/
theorem barnesPolyBernoulli_eq_sum_descPochhammer
    {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    barnesPolyBernoulli a ha k n =
      ∑ m ∈ range (n + 1),
        (∑ l ∈ Icc m n,
          (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            barnesPolyBernoulliNum a ha k (n - l)) •
          descPochhammer K m := by
  have hconn := (isShefferSeq_barnesPolyBernoulli a ha k).connection_eq_sum
    isShefferSeq_descPochhammer
    (barnesPolyBernoulliDualSeries_mul_barnesPolyBernoulliSeries a ha k)
    (constantCoeff_X (R := K)) (subst_X HasSubst.X') n
  rw [hconn]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [X_subst, mul_one,
    coeff_sheffer_stirling_sum (barnesPolyBernoulliSeries a ha k)
      (barnesPolyBernoulliNum a ha k) (coeff_barnesPolyBernoulliSeries a ha k) m n]

/-- Evaluation form of `barnesPolyBernoulli_eq_sum_descPochhammer` at any `x : K`. -/
theorem eval_barnesPolyBernoulli_eq_sum_descPochhammer
    {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      ∑ m ∈ range (n + 1),
        (∑ l ∈ Icc m n,
          (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            barnesPolyBernoulliNum a ha k (n - l)) *
          (descPochhammer K m).eval x := by
  rw [barnesPolyBernoulli_eq_sum_descPochhammer]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

/-- Expansion of $S_n^{(r, k)}(X \mid a_1, \dots, a_r)$ in rising factorials $(X)^{(m)}$ via
Stirling numbers of the second kind and negative integer evaluations. -/
theorem barnesPolyBernoulli_eq_sum_ascPochhammer
    {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) :
    barnesPolyBernoulli a ha k n =
      ∑ m ∈ range (n + 1),
        (∑ l ∈ Icc m n,
          (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            (barnesPolyBernoulli a ha k (n - l)).eval (-(m : K))) •
          ascPochhammer K m := by
  have hconn := (isShefferSeq_barnesPolyBernoulli a ha k).connection_eq_sum
    isShefferSeq_ascPochhammer
    (barnesPolyBernoulliDualSeries_mul_barnesPolyBernoulliSeries a ha k)
    (constantCoeff_X (R := K)) (subst_X HasSubst.X') n
  rw [hconn]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow : (1 - evalNegHom (exp K)) ^ m =
      rescale (-(m : K)) (exp K) * (exp K - 1) ^ m := by
    have h1 : 1 - evalNegHom (exp K) = evalNegHom (exp K) * (exp K - 1) := by
      rw [mul_sub, mul_one, mul_comm (evalNegHom (exp K)), exp_mul_exp_neg_eq_one]
    have h2 : (evalNegHom (exp K)) ^ m = rescale (-(m : K)) (exp K) := by
      rw [evalNegHom, ← map_pow, exp_pow_eq_rescale_exp, rescale_rescale, mul_neg_one]
    rw [h1, mul_pow, h2]
  rw [X_subst, mul_one, hpow, ← mul_assoc, generating_barnesPolyBernoulli a ha k (-(m : K)),
    coeff_sheffer_stirling_sum _ (fun p ↦ (barnesPolyBernoulli a ha k p).eval (-(m : K)))
      (fun p ↦ coeff_mk p _) m n]

/-- Evaluation form of `barnesPolyBernoulli_eq_sum_ascPochhammer` at any `x : K`. -/
theorem eval_barnesPolyBernoulli_eq_sum_ascPochhammer
    {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      ∑ m ∈ range (n + 1),
        (∑ l ∈ Icc m n,
          (Nat.stirlingSecond l m : K) * (n.choose l : K) *
            (barnesPolyBernoulli a ha k (n - l)).eval (-(m : K))) *
          (ascPochhammer K m).eval x := by
  rw [barnesPolyBernoulli_eq_sum_ascPochhammer]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

/-- Expansion of $S_n^{(r, k)}(X \mid a_1, \dots, a_r)$ in higher-order Frobenius-Euler
polynomials $H_m^{(s)}(X \mid \lambda)$ for $\lambda \ne 1$. -/
theorem barnesPolyBernoulli_eq_sum_frobeniusEuler
    {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ)
    (lam : K) (hlam : lam ≠ 1) (s : ℕ) :
    barnesPolyBernoulli a ha k n =
      ∑ m ∈ range (n + 1),
        (((n.choose m : K) / (1 - lam) ^ s) *
          ∑ j ∈ range (s + 1),
            (s.choose j : K) * (-lam) ^ (s - j) *
              (barnesPolyBernoulli a ha k (n - m)).eval (j : K)) •
          frobeniusEuler lam hlam s m := by
  have hconn := (isShefferSeq_barnesPolyBernoulli a ha k).connection_eq_sum
    (isShefferSeq_frobeniusEuler lam hlam s)
    (barnesPolyBernoulliDualSeries_mul_barnesPolyBernoulliSeries a ha k)
    (constantCoeff_X (R := K)) (subst_X HasSubst.X') n
  rw [hconn]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  congr 1
  have hbin : (exp K - PowerSeries.C lam) ^ s =
      ∑ j ∈ range (s + 1),
        PowerSeries.C ((s.choose j : K) * (-lam) ^ (s - j)) * rescale (j : K) (exp K) := by
    rw [sub_eq_add_neg, ← map_neg PowerSeries.C, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [exp_pow_eq_rescale_exp, ← map_pow PowerSeries.C, ← map_natCast (PowerSeries.C (R := K)),
      map_mul]
    ring
  rw [X_subst, mul_comm _ (PowerSeries.X ^ m), coeff_X_pow_mul', ite_eq_left hmn,
    frobeniusEulerDualSeries_eq, hbin, mul_left_comm (barnesPolyBernoulliSeries a ha k),
    mul_sum, Finset.mul_sum, map_sum, Finset.mul_sum, div_eq_mul_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul, mul_left_comm (barnesPolyBernoulliSeries a ha k), coeff_C_mul,
    generating_barnesPolyBernoulli a ha k (j : K), coeff_mk]
  calc
    algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
        (((1 - lam) ^ s)⁻¹ * (((s.choose j : K) * (-lam) ^ (s - j)) *
          (algebraMap ℚ K (1 / ((n - m).factorial : ℚ)) *
            (barnesPolyBernoulli a ha k (n - m)).eval (j : K))))
        = (algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
              algebraMap ℚ K (1 / ((n - m).factorial : ℚ))) *
            ((1 - lam) ^ s)⁻¹ *
            ((s.choose j : K) * (-lam) ^ (s - j) *
              (barnesPolyBernoulli a ha k (n - m)).eval (j : K)) := by ring
    _ = (n.choose m : K) / (1 - lam) ^ s *
            ((s.choose j : K) * (-lam) ^ (s - j) *
              (barnesPolyBernoulli a ha k (n - m)).eval (j : K)) := by
          rw [factorial_div_mul_inv_sub hmn, ← div_eq_mul_inv]

/-- Evaluation form of `barnesPolyBernoulli_eq_sum_frobeniusEuler` at any `x : K`. -/
theorem eval_barnesPolyBernoulli_eq_sum_frobeniusEuler
    {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ)
    (lam : K) (hlam : lam ≠ 1) (s : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      ∑ m ∈ range (n + 1),
        (((n.choose m : K) / (1 - lam) ^ s) *
          ∑ j ∈ range (s + 1),
            (s.choose j : K) * (-lam) ^ (s - j) *
              (barnesPolyBernoulli a ha k (n - m)).eval (j : K)) *
          (frobeniusEuler lam hlam s m).eval x := by
  rw [barnesPolyBernoulli_eq_sum_frobeniusEuler ha k n lam hlam s]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

/-- Expansion of $S_n^{(r, k)}(X \mid a_1, \dots, a_r)$ in higher-order Bernoulli polynomials
$\mathfrak{B}_m^{(s)}(X)$. -/
theorem barnesPolyBernoulli_eq_sum_higherOrderBernoulli
    {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) (n s : ℕ) :
    barnesPolyBernoulli a ha k n =
      ∑ m ∈ range (n + 1),
        ((n.choose m : K) *
          ∑ l ∈ range (n - m + 1),
            (((n - m).choose l : K) / ((l + s).choose l : K)) *
              (Nat.stirlingSecond (l + s) s : K) *
              barnesPolyBernoulliNum a ha k (n - m - l)) •
          higherOrderBernoulli K s m := by
  have hconn := (isShefferSeq_barnesPolyBernoulli a ha k).connection_eq_sum
    (isShefferSeq_higherOrderBernoulli (K := K) s)
    (barnesPolyBernoulliDualSeries_mul_barnesPolyBernoulliSeries a ha k)
    (constantCoeff_X (R := K)) (subst_X HasSubst.X') n
  have hdivX : dividedExp K = divX (exp K - 1) := by
    ext n
    simp [coeff_divX, coeff_dividedExp, coeff_exp]
  rw [hconn]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  congr 1
  rw [X_subst, mul_comm _ (PowerSeries.X ^ m), coeff_X_pow_mul', ite_eq_left hmn,
    higherOrderBernoulliDualSeries_def, hdivX, mul_comm (barnesPolyBernoulliSeries a ha k),
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  dsimp only
  have hlnm : l ≤ n - m := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [coeff_divX_exp_sub_one_pow, coeff_barnesPolyBernoulliSeries]
  calc
    algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
        (algebraMap ℚ K ((s.factorial : ℚ) * (Nat.stirlingSecond (l + s) s : ℚ) /
            ((l + s).factorial : ℚ)) *
          (algebraMap ℚ K (1 / ((n - m - l).factorial : ℚ)) *
            barnesPolyBernoulliNum a ha k (n - m - l)))
        = (algebraMap ℚ K ((n.factorial : ℚ) / (m.factorial : ℚ)) *
            (algebraMap ℚ K ((s.factorial : ℚ) * (Nat.stirlingSecond (l + s) s : ℚ) /
                ((l + s).factorial : ℚ)) *
              algebraMap ℚ K (1 / ((n - m - l).factorial : ℚ)))) *
            barnesPolyBernoulliNum a ha k (n - m - l) := by ring
    _ = _ := by
          rw [factorial_div_mul_higherOrderBernoulli_coeff hmn hlnm]
          ring

/-- Evaluation form of `barnesPolyBernoulli_eq_sum_higherOrderBernoulli` at any `x : K`. -/
theorem eval_barnesPolyBernoulli_eq_sum_higherOrderBernoulli
    {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) (n s : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      ∑ m ∈ range (n + 1),
        ((n.choose m : K) *
          ∑ l ∈ range (n - m + 1),
            (((n - m).choose l : K) / ((l + s).choose l : K)) *
              (Nat.stirlingSecond (l + s) s : K) *
              barnesPolyBernoulliNum a ha k (n - m - l)) *
          (higherOrderBernoulli K s m).eval x := by
  rw [barnesPolyBernoulli_eq_sum_higherOrderBernoulli ha k n s]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul]

end Relations

section Witness

private lemma barnesSeries_two_three_coeff_one (a : Fin 2 → ℚ) (ha : ∀ j, a j ≠ 0)
    (h0 : a 0 = 2) (h1 : a 1 = 3) :
    coeff 1 (barnesSeries a ha) = -5 / 12 := by
  have hb0 : coeff 0 (bernoulliPowerSeries ℚ) = 1 := by
    rw [bernoulliPowerSeries, coeff_mk]
    norm_num [bernoulli_zero]
  have hb1 : coeff 1 (bernoulliPowerSeries ℚ) = -1 / 2 := by
    rw [bernoulliPowerSeries, coeff_mk]
    norm_num [bernoulli_one]
  rw [barnesSeries_def, Fin.prod_univ_two, h0, h1, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [coeff_C_mul, coeff_rescale, pow_zero, pow_one, mul_one, Nat.sub_zero, Nat.sub_self,
    hb0, hb1]
  norm_num

/-- Joint non-vacuity, concrete evaluation, and polynomial separation witness on `ℚ` for
`barnesPolyBernoulli`, `frobeniusEuler`, and `higherOrderBernoulli`. -/
theorem exists_barnesPolyBernoulli_witness :
    ∃ (a : Fin 2 → ℚ) (ha : ∀ j, a j ≠ 0),
      a = ![2, 3] ∧
      IsShefferSeq (barnesPolyBernoulliDualSeries a (-1)) PowerSeries.X
        (barnesPolyBernoulli a ha (-1)) ∧
      IsShefferSeq (frobeniusEulerDualSeries (3 / 5 : ℚ) (by norm_num) 2) PowerSeries.X
        (frobeniusEuler (3 / 5 : ℚ) (by norm_num) 2) ∧
      IsShefferSeq (higherOrderBernoulliDualSeries ℚ 2) PowerSeries.X
        (higherOrderBernoulli ℚ 2) ∧
      (barnesPolyBernoulli a ha (-1) 1).eval 0 = -1 / 12 ∧
      barnesPolyBernoulli a ha (-1) 1 ≠ polyBernoulli ℚ (-1) 1 ∧
      barnesPolyBernoulli a ha (-1) 1 ≠ barnesBernoulli a ha 1 ∧
      barnesPolyBernoulli a ha (-1) 1 ≠ 0 := by
  let a : Fin 2 → ℚ := ![2, 3]
  have ha : ∀ j : Fin 2, a j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [a]
  have ha0 : a 0 = 2 := rfl
  have ha1 : a 1 = 3 := rfl
  have hpb0 : polyBernoulliNum ℚ (-1) 0 = 1 := by
    rw [polyBernoulliNum_eq_sum_stirlingSecond]
    norm_num [Finset.sum_range_succ, Nat.stirlingSecond]
  have hpb1 : polyBernoulliNum ℚ (-1) 1 = 2 := by
    rw [polyBernoulliNum_eq_sum_stirlingSecond]
    norm_num [Finset.sum_range_succ, Nat.stirlingSecond]
  have hb0 : coeff 0 (barnesSeries a ha) = 1 / 6 := by
    rw [coeff_zero_eq_constantCoeff, constantCoeff_barnesSeries, Fin.prod_univ_two, ha0, ha1]
    norm_num
  have hb1 : coeff 1 (barnesSeries a ha) = -5 / 12 :=
    barnesSeries_two_three_coeff_one a ha ha0 ha1
  have hcoef : coeff 1 (barnesPolyBernoulliSeries a ha (-1)) =
      barnesPolyBernoulliNum a ha (-1) 1 := by
    have h := coeff_barnesPolyBernoulliSeries a ha (-1) 1
    simpa using h
  have heval_bp : (barnesPolyBernoulli a ha (-1) 1).eval 0 = -1 / 12 := by
    rw [← barnesPolyBernoulliNum_def, ← hcoef, barnesPolyBernoulliSeries_def, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, coeff_polyBernoulliSeries, hpb0, hpb1, hb0, hb1]
    norm_num
  have hne_pb : barnesPolyBernoulli a ha (-1) 1 ≠ polyBernoulli ℚ (-1) 1 := by
    intro heq
    have hv := congrArg (Polynomial.eval 0) heq
    rw [heval_bp, ← polyBernoulliNum_def, hpb1] at hv
    norm_num at hv
  have hne_bb : barnesPolyBernoulli a ha (-1) 1 ≠ barnesBernoulli a ha 1 := by
    intro heq
    have hv := congrArg (Polynomial.eval 0) heq
    rw [heval_bp, barnesBernoulli_def, eval_appellSeq_zero, hb1] at hv
    norm_num at hv
  have hne_zero : barnesPolyBernoulli a ha (-1) 1 ≠ 0 := by
    intro heq
    have hv := congrArg (Polynomial.eval 0) heq
    rw [heval_bp, Polynomial.eval_zero] at hv
    norm_num at hv
  exact ⟨a, ha, rfl, isShefferSeq_barnesPolyBernoulli a ha (-1),
    isShefferSeq_frobeniusEuler (3 / 5 : ℚ) (by norm_num) 2,
    isShefferSeq_higherOrderBernoulli 2, heval_bp, hne_pb, hne_bb, hne_zero⟩

end Witness

end Papers.arxiv_1312_7171
