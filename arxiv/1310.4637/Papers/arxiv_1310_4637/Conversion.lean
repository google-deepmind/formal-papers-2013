module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim and Taekyun Kim,
   "Higher-Order Daehee numbers and polynomials", arXiv:1310.4637 (v1),
   https://arxiv.org/abs/1310.4637. Original paper copyright (c) 2013 Dae San Kim and
   Taekyun Kim, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_1310_4637.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli

/-!
# Mutual Conversion Identities, Boundary Sharpness, and Low-Index Daehee Evaluations

This module formalizes the mutual conversion formulas between higher-order Daehee polynomials of the
first kind $D_n^{(k)}(x)$ and higher-order Daehee polynomials of the second kind
$\widehat{D}_n^{(k)}(x)$ on $\mathbb{C}_p$ from Dae San Kim and Taekyun Kim,
*Higher-Order Daehee numbers and polynomials* (`arXiv:1310.4637v1`), together with boundary
sharpness counterexamples at $n = 0$, closed-form low-degree polynomial formulas, rational
low-index evaluations, and a joint intended-domain non-degeneracy benchmark on $\mathbb{C}_3$.

## Main declarations

- **Unconditional all-$n$ Chu–Vandermonde conversion identities**:
  - `PadicInt.neg_one_pow_daeheePoly_div_factorial_eq_sum_range`: for all $n, k \in \mathbb{N}$ and
    $x \in \mathbb{C}_p$,
    $(-1)^n \frac{D_n^{(k)}(x)}{n!} = \sum_{m=0}^n \frac{\binom{n - 1}{n - m}}{m!}
    (-1)^m \widehat{D}_m^{(k)}(-x)$ via generalized binomial coefficients `Ring.choose`.
  - `PadicInt.daeheeSecondPoly_div_factorial_eq_sum_range`: for all $n, k \in \mathbb{N}$ and
    $x \in \mathbb{C}_p$,
    $\frac{\widehat{D}_n^{(k)}(x)}{n!} = \sum_{m=0}^n \frac{\binom{n - 1}{n - m}}{m!}
    D_m^{(k)}(-x)$ via `Ring.choose`.
  - `PadicInt.neg_one_pow_daeheeNumber_div_factorial_eq_sum_range`,
    `PadicInt.daeheeSecondNumber_div_factorial_eq_sum_range`: specializations at $x = 0$.
- **Sharp $1 \le n$ positive-index conversion identities**:
  - `PadicInt.neg_one_pow_daeheePoly_div_factorial_eq_sum_Icc`: for $1 \le n$,
    $(-1)^n \frac{D_n^{(k)}(x)}{n!} = \sum_{m=1}^n \frac{\binom{n - 1}{n - m}}{m!}
    (-1)^m \widehat{D}_m^{(k)}(-x)$.
  - `PadicInt.daeheeSecondPoly_div_factorial_eq_sum_Icc`: for $1 \le n$,
    $\frac{\widehat{D}_n^{(k)}(x)}{n!} = \sum_{m=1}^n \frac{\binom{n - 1}{n - m}}{m!}
    D_m^{(k)}(-x)$.
  - `PadicInt.neg_one_pow_daeheeNumber_div_factorial_eq_sum_Icc`,
    `PadicInt.daeheeSecondNumber_div_factorial_eq_sum_Icc`: specializations at $x = 0$.
- **Boundary counterexamples at $n = 0$**:
  - `PadicInt.neg_one_pow_daeheePoly_zero_ne_sum_Icc`,
    `PadicInt.daeheeSecondPoly_zero_ne_sum_Icc`: for every prime $p$, every $k \in \mathbb{N}$,
    every $x \in \mathbb{C}_p$, and any coefficient sequence $b : \mathbb{N} \to \mathbb{C}_p$,
    the $1 \le m \le 0$ sum vanishes whereas the $n = 0$ left-hand side equals $1$.
  - `PadicInt.theorem_twelve_counterexample_zero_three`,
    `PadicInt.eq_thirty_six_counterexample_zero_three`: concrete specializations on $\mathbb{C}_3$
    at $k = 1$, $n = 0$, $x = 0$.
- **Closed-form low-degree formulas, rational evaluations, and $\mathbb{C}_3$ benchmark**:
  - `PadicInt.daeheePoly_one_right`, `PadicInt.daeheeNumber_one_right`,
    `PadicInt.daeheePoly_two_right`, `PadicInt.daeheeNumber_two_right`,
    `PadicInt.daeheeSecondPoly_one_right`, `PadicInt.daeheeSecondNumber_one_right`,
    `PadicInt.daeheeSecondPoly_two_right`, `PadicInt.daeheeSecondNumber_two_right`.
  - `PadicInt.daeheeNumber_one_one`, `PadicInt.daeheeNumber_one_two`,
    `PadicInt.daeheeNumber_two_two`, `PadicInt.daeheeSecondNumber_one_one`,
    `PadicInt.daeheeSecondNumber_one_two`, `PadicInt.daeheeSecondNumber_two_two`.
  - `Padic.daeheeGenKernel_ne_zero`, `Padic.daeheeSecondGenKernel_ne_zero`,
    `PadicInt.daehee_benchmark_three`.

## Source correspondence

Source: Dae San Kim and Taekyun Kim, *Higher-Order Daehee numbers and polynomials*,
`arXiv:1310.4637v1` (all declarations below live in `namespace Papers.arxiv_1310_4637`):
- Equation (34) (`eq:34`, `main.tex:442-449`):
  `PadicInt.neg_one_pow_daeheePoly_div_factorial_eq_sum_range`,
  `PadicInt.neg_one_pow_daeheeNumber_div_factorial_eq_sum_range`.
- Theorem 12 (`thm:12`, `main.tex:453-460`, derived from Equation (34), `eq:34`,
  `main.tex:442-449`):
  `PadicInt.neg_one_pow_daeheePoly_div_factorial_eq_sum_Icc`,
  `PadicInt.neg_one_pow_daeheeNumber_div_factorial_eq_sum_Icc`,
  `PadicInt.neg_one_pow_daeheePoly_zero_ne_sum_Icc`,
  `PadicInt.theorem_twelve_counterexample_zero_three`.
- Equation (35) (`eq:35`, `main.tex:464-470`):
  `PadicInt.daeheeSecondPoly_div_factorial_eq_sum_range`,
  `PadicInt.daeheeSecondNumber_div_factorial_eq_sum_range`.
- Equation (36) (`eq:36`, `main.tex:474-476`, derived from Equation (35), `eq:35`,
  `main.tex:464-470`):
  `PadicInt.daeheeSecondPoly_div_factorial_eq_sum_Icc`,
  `PadicInt.daeheeSecondNumber_div_factorial_eq_sum_Icc`,
  `PadicInt.daeheeSecondPoly_zero_ne_sum_Icc`,
  `PadicInt.eq_thirty_six_counterexample_zero_three`.

## Formalization notes

In Theorem 12 (`thm:12`, `main.tex:453-460`) and Equation (36) (`eq:36`, `main.tex:474-476`) of
`arXiv:1310.4637v1`, passing from the $0 \le m \le n$ Chu–Vandermonde sums in Equations (34) and
(35) (`eq:34`, `eq:35`) to sums indexed over $1 \le m \le n$ omits the $m = 0$ summand via
$\binom{n - 1}{n} = 0$, which holds only for $n \ge 1$. Under the stated assumption
$n \in \mathbb{Z}_{\ge 0}$, at $n = 0$ the left-hand side of both identities equals $1$ whereas the
sum over $1 \le m \le 0$ is empty (`0`); retaining the $m = 0$ generalized-binomial summand
$\binom{n - 1}{n - m}$ holds unconditionally for all $n \in \mathbb{N}$, and the $1 \le m \le n$
formulas hold for all $n \ge 1$.
-/

public section

open Finset
open scoped Nat Polynomial

namespace Papers.arxiv_1310_4637

/-! ### 1. Generalized-binomial Chu–Vandermonde conversions for all $n \in \mathbb{N}$ -/

namespace PadicInt

open _root_.PadicInt

section ConversionHelpers

private noncomputable def mulLeftPadicComplexCLM {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) :
    ℂ_[p] →L[ℚ_[p]] ℂ_[p] :=
  ⟨LinearMap.mulLeft ℚ_[p] c, continuous_const.mul continuous_id⟩

private lemma iteratedVolkenbornIntegrable_const_mul {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) {k : ℕ}
    {f : (Fin k → ℤ_[p]) → ℂ_[p]} (hf : IteratedVolkenbornIntegrable k f) :
    IteratedVolkenbornIntegrable k (fun xs ↦ c * f xs) :=
  (hf.map (mulLeftPadicComplexCLM c)).1

private lemma iteratedVolkenbornIntegral_const_mul {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) {k : ℕ}
    {f : (Fin k → ℤ_[p]) → ℂ_[p]} (hf : IteratedVolkenbornIntegrable k f) :
    iteratedVolkenbornIntegral k (fun xs ↦ c * f xs) = c * iteratedVolkenbornIntegral k f :=
  (hf.map (mulLeftPadicComplexCLM c)).2.symm

private lemma smeval_descPochhammer_int_eq_eval {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (descPochhammer ℤ n).smeval x = (descPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]; simp

private lemma ringChoose_eq_inv_factorial_mul_eval {K : Type*} [Field K] [CharZero K]
    [BinomialRing K] (a : K) (n : ℕ) :
    Ring.choose a n = (n.factorial : K)⁻¹ * (descPochhammer K n).eval a := by
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_inv_mul_iff_mul_eq₀ hn, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    smeval_descPochhammer_int_eq_eval]

private lemma iteratedVolkenbornIntegrable_choose_add (p : ℕ) [Fact p.Prime] (k m : ℕ)
    (y : ℂ_[p]) :
    IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      Ring.choose ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + y) m :=
  (iteratedVolkenbornIntegrable_const_mul (m.factorial : ℂ_[p])⁻¹
    (iteratedVolkenbornIntegrable_daeheePoly p k m y)).congr fun _ ↦
      (ringChoose_eq_inv_factorial_mul_eval _ m).symm

private lemma iteratedVolkenbornIntegrable_choose_sub (p : ℕ) [Fact p.Prime] (k m : ℕ)
    (y : ℂ_[p]) :
    IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      Ring.choose (y - ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) m := by
  have hpoly : IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] m).eval
        (y - ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) :=
    (iteratedVolkenbornIntegrable_eval_sum p k
      ((descPochhammer ℂ_[p] m).comp (Polynomial.C y - Polynomial.X))).congr fun _ ↦ by simp
  exact (iteratedVolkenbornIntegrable_const_mul (m.factorial : ℂ_[p])⁻¹ hpoly).congr fun _ ↦
    (ringChoose_eq_inv_factorial_mul_eval _ m).symm

private lemma neg_one_pow_mul_ringChoose {R : Type*} [CommRing R] [BinomialRing R] (a : R)
    (n : ℕ) :
    (-1 : R) ^ n * Ring.choose a n = Ring.choose (-a + (n : R) - 1) n := by
  have hneg := Ring.choose_neg (-a) n
  rw [neg_neg, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one] at hneg
  rw [hneg, ← mul_assoc, ← mul_pow]; norm_num

private lemma ringChoose_add_natCast_sub_one {R : Type*} [CommRing R] [BinomialRing R] (b : R)
    (n : ℕ) :
    Ring.choose (b + (n : R) - 1) n =
      ∑ m ∈ Finset.range (n + 1),
        ((Ring.choose ((n : ℤ) - 1) (n - m) : ℤ) : R) * Ring.choose b m := by
  have hsplit : b + (n : R) - 1 = b + (((n : ℤ) - 1 : ℤ) : R) := by push_cast; ring
  rw [hsplit, Ring.add_choose_eq n (Commute.all _ _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmap := Ring.map_choose (Int.castRingHom R) ((n : ℤ) - 1) (n - m)
  simp only [eq_intCast] at hmap
  rw [← hmap, mul_comm]

end ConversionHelpers

/-- Equation (34) (`eq:34`, `main.tex:442-449`; unconditional repair of Theorem 12, `thm:12`,
`main.tex:453-460`): Chu–Vandermonde conversion expressing $(-1)^n \frac{D_n^{(k)}(x)}{n!}$ as a
generalized-binomial linear combination of $\widehat{D}_m^{(k)}(-x)$ over $0 \le m \le n$, valid
for all $n, k \in \mathbb{N}$ (including $n = 0$) and all $x \in \mathbb{C}_p$. -/
theorem neg_one_pow_daeheePoly_div_factorial_eq_sum_range (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (x : ℂ_[p]) :
    (-1 : ℂ_[p]) ^ n * (PadicInt.daeheePoly p k n x / (n.factorial : ℂ_[p])) =
      ∑ m ∈ Finset.range (n + 1),
        (((Ring.choose ((n : ℤ) - 1) (n - m) : ℤ) : ℂ_[p]) / (m.factorial : ℂ_[p])) *
          (-1 : ℂ_[p]) ^ m * PadicInt.daeheeSecondPoly p k m (-x) := by
  rw [daeheePoly_div_factorial_eq_iteratedVolkenbornIntegral_choose,
    ← iteratedVolkenbornIntegral_const_mul ((-1 : ℂ_[p]) ^ n)
      (iteratedVolkenbornIntegrable_choose_add p k n x)]
  have hpt : ∀ xs : Fin k → ℤ_[p],
      (-1 : ℂ_[p]) ^ n *
        Ring.choose ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x) n =
      ∑ m ∈ Finset.range (n + 1),
        ((Ring.choose ((n : ℤ) - 1) (n - m) : ℤ) : ℂ_[p]) *
          Ring.choose (-x - ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) m := fun xs ↦ by
    rw [neg_one_pow_mul_ringChoose,
      show -((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x) =
        -x - ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p]) by ring,
      ringChoose_add_natCast_sub_one]
  rw [iteratedVolkenbornIntegral_congr hpt,
    iteratedVolkenbornIntegral_sum (Finset.range (n + 1)) fun m _ ↦
      iteratedVolkenbornIntegrable_const_mul _
        (iteratedVolkenbornIntegrable_choose_sub p k m (-x))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedVolkenbornIntegral_const_mul _ (iteratedVolkenbornIntegrable_choose_sub p k m (-x))]
  have hsec := daeheeSecondPoly_div_factorial_eq_iteratedVolkenbornIntegral_choose p k m (-x)
  have hinv : iteratedVolkenbornIntegral k
      (fun xs : Fin k → ℤ_[p] ↦
        Ring.choose (-x - ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) m) =
      (-1 : ℂ_[p]) ^ m * (daeheeSecondPoly p k m (-x) / (m.factorial : ℂ_[p])) := by
    rw [hsec, ← mul_assoc, ← mul_pow]; norm_num
  rw [hinv]; ring

/-- Equation (35) (`eq:35`, `main.tex:464-470`; unconditional repair of Equation (36), `eq:36`,
`main.tex:474-476`): Chu–Vandermonde conversion expressing $\frac{\widehat{D}_n^{(k)}(x)}{n!}$ as
a generalized-binomial linear combination of $D_m^{(k)}(-x)$ over $0 \le m \le n$, valid for all
$n, k \in \mathbb{N}$ (including $n = 0$) and all $x \in \mathbb{C}_p$. -/
theorem daeheeSecondPoly_div_factorial_eq_sum_range (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (x : ℂ_[p]) :
    PadicInt.daeheeSecondPoly p k n x / (n.factorial : ℂ_[p]) =
      ∑ m ∈ Finset.range (n + 1),
        (((Ring.choose ((n : ℤ) - 1) (n - m) : ℤ) : ℂ_[p]) / (m.factorial : ℂ_[p])) *
          PadicInt.daeheePoly p k m (-x) := by
  rw [daeheeSecondPoly_div_factorial_eq_iteratedVolkenbornIntegral_choose_shift]
  have hpt : ∀ xs : Fin k → ℤ_[p],
      Ring.choose
        ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) - x + (n : ℂ_[p]) - 1) n =
      ∑ m ∈ Finset.range (n + 1),
        ((Ring.choose ((n : ℤ) - 1) (n - m) : ℤ) : ℂ_[p]) *
          Ring.choose ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + -x) m := fun xs ↦ by
    rw [sub_eq_add_neg _ x, ringChoose_add_natCast_sub_one]
  rw [iteratedVolkenbornIntegral_congr hpt,
    iteratedVolkenbornIntegral_sum (Finset.range (n + 1)) fun m _ ↦
      iteratedVolkenbornIntegrable_const_mul _
        (iteratedVolkenbornIntegrable_choose_add p k m (-x))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedVolkenbornIntegral_const_mul _ (iteratedVolkenbornIntegrable_choose_add p k m (-x)),
    ← daeheePoly_div_factorial_eq_iteratedVolkenbornIntegral_choose]
  ring

/-- Equation (34) (`eq:34`, `main.tex:442-449`, specialization at $x = 0$): expresses
$(-1)^n \frac{D_n^{(k)}}{n!}$ in terms of second-kind higher-order Daehee numbers
$\widehat{D}_m^{(k)}$ over $0 \le m \le n$ for all $n, k \in \mathbb{N}$. -/
theorem neg_one_pow_daeheeNumber_div_factorial_eq_sum_range (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    (-1 : ℂ_[p]) ^ n * (PadicInt.daeheeNumber p k n / (n.factorial : ℂ_[p])) =
      ∑ m ∈ Finset.range (n + 1),
        (((Ring.choose ((n : ℤ) - 1) (n - m) : ℤ) : ℂ_[p]) / (m.factorial : ℂ_[p])) *
          (-1 : ℂ_[p]) ^ m * PadicInt.daeheeSecondNumber p k m := by
  simpa only [neg_zero, daeheePoly_zero, daeheeSecondPoly_zero] using
    neg_one_pow_daeheePoly_div_factorial_eq_sum_range p n k 0

/-- Equation (35) (`eq:35`, `main.tex:464-470`, specialization at $x = 0$): expresses
$\frac{\widehat{D}_n^{(k)}}{n!}$ in terms of first-kind higher-order Daehee numbers $D_m^{(k)}$
over $0 \le m \le n$ for all $n, k \in \mathbb{N}$. -/
theorem daeheeSecondNumber_div_factorial_eq_sum_range (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    PadicInt.daeheeSecondNumber p k n / (n.factorial : ℂ_[p]) =
      ∑ m ∈ Finset.range (n + 1),
        (((Ring.choose ((n : ℤ) - 1) (n - m) : ℤ) : ℂ_[p]) / (m.factorial : ℂ_[p])) *
          PadicInt.daeheeNumber p k m := by
  simpa only [neg_zero, daeheePoly_zero, daeheeSecondPoly_zero] using
    daeheeSecondPoly_div_factorial_eq_sum_range p n k 0

/-! ### 2. Sharp $1 \le n$ conversion identities over `Finset.Icc 1 n` -/

section PositiveIndexConversions

private lemma range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext m
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma ringChoose_natCast_sub_one {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((Ring.choose ((n : ℤ) - 1) (n - m) : ℤ) : ℂ_[p]) = ((n - 1).choose (n - m) : ℂ_[p]) := by
  have hsub : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hsub, Ring.choose_natCast, Int.cast_natCast]

/-- Theorem 12 (`thm:12`, `main.tex:453-460`; Equation (34), `eq:34`, `main.tex:442-449`):
positive-index conversion identity expressing $(-1)^n \frac{D_n^{(k)}(x)}{n!}$ as a binomial sum
of $(-1)^m \widehat{D}_m^{(k)}(-x)$ over $1 \le m \le n$ for every $n \ge 1$, $k \in \mathbb{N}$,
and $x \in \mathbb{C}_p$. -/
theorem neg_one_pow_daeheePoly_div_factorial_eq_sum_Icc (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) (x : ℂ_[p]) :
    (-1 : ℂ_[p]) ^ n * (PadicInt.daeheePoly p k n x / (n.factorial : ℂ_[p])) =
      ∑ m ∈ Finset.Icc 1 n,
        (((n - 1).choose (n - m) : ℂ_[p]) / (m.factorial : ℂ_[p])) *
          (-1 : ℂ_[p]) ^ m * PadicInt.daeheeSecondPoly p k m (-x) := by
  rw [neg_one_pow_daeheePoly_div_factorial_eq_sum_range, range_succ_eq_insert_Icc,
    Finset.sum_insert (by simp)]
  have hzero : (((Ring.choose ((n : ℤ) - 1) (n - 0) : ℤ) : ℂ_[p]) / ((0 : ℕ).factorial : ℂ_[p])) *
      (-1 : ℂ_[p]) ^ 0 * PadicInt.daeheeSecondPoly p k 0 (-x) = 0 := by
    rw [ringChoose_natCast_sub_one hn 0, Nat.sub_zero,
      Nat.choose_eq_zero_of_lt (by omega : n - 1 < n), Nat.cast_zero, zero_div, zero_mul, zero_mul]
  rw [hzero, zero_add]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [ringChoose_natCast_sub_one hn m]

/-- Equation (36) (`eq:36`, `main.tex:474-476`; Equation (35), `eq:35`, `main.tex:464-470`):
positive-index conversion identity expressing $\frac{\widehat{D}_n^{(k)}(x)}{n!}$ as a binomial
sum of $D_m^{(k)}(-x)$ over $1 \le m \le n$ for every $n \ge 1$, $k \in \mathbb{N}$, and
$x \in \mathbb{C}_p$. -/
theorem daeheeSecondPoly_div_factorial_eq_sum_Icc (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheeSecondPoly p k n x / (n.factorial : ℂ_[p]) =
      ∑ m ∈ Finset.Icc 1 n,
        (((n - 1).choose (n - m) : ℂ_[p]) / (m.factorial : ℂ_[p])) *
          PadicInt.daeheePoly p k m (-x) := by
  rw [daeheeSecondPoly_div_factorial_eq_sum_range, range_succ_eq_insert_Icc,
    Finset.sum_insert (by simp)]
  have hzero : (((Ring.choose ((n : ℤ) - 1) (n - 0) : ℤ) : ℂ_[p]) / ((0 : ℕ).factorial : ℂ_[p])) *
      PadicInt.daeheePoly p k 0 (-x) = 0 := by
    rw [ringChoose_natCast_sub_one hn 0, Nat.sub_zero,
      Nat.choose_eq_zero_of_lt (by omega : n - 1 < n), Nat.cast_zero, zero_div, zero_mul]
  rw [hzero, zero_add]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [ringChoose_natCast_sub_one hn m]

/-- Theorem 12 (`thm:12`, `main.tex:453-460`, specialization at $x = 0$): positive-index number
conversion $(-1)^n \frac{D_n^{(k)}}{n!} =
\sum_{m=1}^n \frac{\binom{n - 1}{n - m}}{m!} (-1)^m \widehat{D}_m^{(k)}$ for $n \ge 1$ and
$k \in \mathbb{N}$. -/
theorem neg_one_pow_daeheeNumber_div_factorial_eq_sum_Icc (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    (-1 : ℂ_[p]) ^ n * (PadicInt.daeheeNumber p k n / (n.factorial : ℂ_[p])) =
      ∑ m ∈ Finset.Icc 1 n,
        (((n - 1).choose (n - m) : ℂ_[p]) / (m.factorial : ℂ_[p])) *
          (-1 : ℂ_[p]) ^ m * PadicInt.daeheeSecondNumber p k m := by
  simpa only [neg_zero, daeheePoly_zero, daeheeSecondPoly_zero] using
    neg_one_pow_daeheePoly_div_factorial_eq_sum_Icc p hn k 0

/-- Equation (36) (`eq:36`, `main.tex:474-476`, specialization at $x = 0$): positive-index number
conversion $\frac{\widehat{D}_n^{(k)}}{n!} =
\sum_{m=1}^n \frac{\binom{n - 1}{n - m}}{m!} D_m^{(k)}$ for $n \ge 1$ and $k \in \mathbb{N}$. -/
theorem daeheeSecondNumber_div_factorial_eq_sum_Icc (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    PadicInt.daeheeSecondNumber p k n / (n.factorial : ℂ_[p]) =
      ∑ m ∈ Finset.Icc 1 n,
        (((n - 1).choose (n - m) : ℂ_[p]) / (m.factorial : ℂ_[p])) *
          PadicInt.daeheeNumber p k m := by
  simpa only [neg_zero, daeheePoly_zero, daeheeSecondPoly_zero] using
    daeheeSecondPoly_div_factorial_eq_sum_Icc p hn k 0

end PositiveIndexConversions

/-! ### 3. Sharpness of `1 ≤ n`: boundary counterexamples at `n = 0` -/

section ZeroBoundaryCounterexamples

/-- Theorem 12 (`thm:12`, `main.tex:453-460`) sharpness of $1 \le n$: at $n = 0$, for every prime
$p$, every order $k \in \mathbb{N}$, every $x \in \mathbb{C}_p$, and any binomial-coefficient
convention $b : \mathbb{N} \to \mathbb{C}_p$, the left-hand side equals $1$ whereas the sum over
$1 \le m \le 0$ vanishes. -/
theorem neg_one_pow_daeheePoly_zero_ne_sum_Icc (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p])
    (b : ℕ → ℂ_[p]) :
    (-1 : ℂ_[p]) ^ 0 * (PadicInt.daeheePoly p k 0 x / ((0 : ℕ).factorial : ℂ_[p])) ≠
      ∑ m ∈ Finset.Icc 1 0,
        (b m / (m.factorial : ℂ_[p])) * (-1 : ℂ_[p]) ^ m *
          PadicInt.daeheeSecondPoly p k m (-x) := by
  simp

/-- Equation (36) (`eq:36`, `main.tex:474-476`) sharpness of $1 \le n$: at $n = 0$, for every prime
$p$, every order $k \in \mathbb{N}$, every $x \in \mathbb{C}_p$, and any binomial-coefficient
convention $b : \mathbb{N} \to \mathbb{C}_p$, the left-hand side equals $1$ whereas the sum over
$1 \le m \le 0$ vanishes. -/
theorem daeheeSecondPoly_zero_ne_sum_Icc (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p])
    (b : ℕ → ℂ_[p]) :
    PadicInt.daeheeSecondPoly p k 0 x / ((0 : ℕ).factorial : ℂ_[p]) ≠
      ∑ m ∈ Finset.Icc 1 0,
        (b m / (m.factorial : ℂ_[p])) * PadicInt.daeheePoly p k m (-x) := by
  simp

private instance instFactPrimeThreeZero : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Theorem 12 (`thm:12`, `main.tex:453-460`) concrete $n = 0$ counterexample on $\mathbb{C}_3$ at
positive order $k = 1$ and $x = 0$ for the $1 \le m \le n$ first-to-second-kind Daehee conversion
formula. -/
theorem theorem_twelve_counterexample_zero_three :
    (-1 : ℂ_[3]) ^ 0 * (PadicInt.daeheePoly 3 1 0 0 / ((0 : ℕ).factorial : ℂ_[3])) ≠
      ∑ m ∈ Finset.Icc 1 0,
        (((Ring.choose ((0 : ℤ) - 1) (0 - m) : ℤ) : ℂ_[3]) / (m.factorial : ℂ_[3])) *
          (-1 : ℂ_[3]) ^ m * PadicInt.daeheeSecondPoly 3 1 m (-0) :=
  neg_one_pow_daeheePoly_zero_ne_sum_Icc 3 1 0 fun m ↦
    ((Ring.choose ((0 : ℤ) - 1) (0 - m) : ℤ) : ℂ_[3])

/-- Equation (36) (`eq:36`, `main.tex:474-476`) concrete $n = 0$ counterexample on $\mathbb{C}_3$ at
positive order $k = 1$ and $x = 0$ for the $1 \le m \le n$ second-to-first-kind Daehee conversion
formula. -/
theorem eq_thirty_six_counterexample_zero_three :
    PadicInt.daeheeSecondPoly 3 1 0 0 / ((0 : ℕ).factorial : ℂ_[3]) ≠
      ∑ m ∈ Finset.Icc 1 0,
        (((Ring.choose ((0 : ℤ) - 1) (0 - m) : ℤ) : ℂ_[3]) / (m.factorial : ℂ_[3])) *
          PadicInt.daeheePoly 3 1 m (-0) :=
  daeheeSecondPoly_zero_ne_sum_Icc 3 1 0 fun m ↦
    ((Ring.choose ((0 : ℤ) - 1) (0 - m) : ℤ) : ℂ_[3])

end ZeroBoundaryCounterexamples

/-! ### 4. Closed-form low-degree formulas, rational evaluations, and $\mathbb{C}_3$ benchmark -/

/-- Closed-form degree-$1$ formula $D_1^{(k)}(x) = x - \frac{k}{2}$ on $\mathbb{C}_p$ for all
$k \in \mathbb{N}$ and $x \in \mathbb{C}_p$. -/
theorem daeheePoly_one_right (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheePoly p k 1 x = x - (k : ℂ_[p]) / 2 := by
  rw [daeheePoly_def]
  have hcongr : (iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] 1).eval
        ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x)) =
      iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
        (x + ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) ^ 1 :=
    iteratedVolkenbornIntegral_congr fun _ ↦ by
      rw [descPochhammer_one, Polynomial.eval_X, pow_one, add_comm]
  rw [hcongr, iteratedVolkenbornIntegral_add_sum_pow_eq k x 1,
    Polynomial.higherOrderBernoulli_one_right, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]

/-- Closed-form index-$1$ formula $D_1^{(k)} = -\frac{k}{2}$ on $\mathbb{C}_p$ for all
$k \in \mathbb{N}$. -/
theorem daeheeNumber_one_right (p : ℕ) [Fact p.Prime] (k : ℕ) :
    PadicInt.daeheeNumber p k 1 = -(k : ℂ_[p]) / 2 := by
  rw [← daeheePoly_zero, daeheePoly_one_right, zero_sub, neg_div]

/-- Closed-form degree-$2$ formula
$D_2^{(k)}(x) = x^2 - (k + 1) x + \frac{k(3k + 5)}{12}$ on $\mathbb{C}_p$ for all
$k \in \mathbb{N}$ and $x \in \mathbb{C}_p$. -/
theorem daeheePoly_two_right (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheePoly p k 2 x =
      x ^ 2 - ((k : ℂ_[p]) + 1) * x + (k : ℂ_[p]) * (3 * (k : ℂ_[p]) + 5) / 12 := by
  rw [daeheePoly_def]
  have hcongr : (iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] 2).eval
        ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x)) =
      iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
        (x + ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) ^ 2 +
          (-1 : ℂ_[p]) * (x + ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) ^ 1 :=
    iteratedVolkenbornIntegral_congr fun _ ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_right, descPochhammer_one]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Nat.cast_one,
        Polynomial.eval_one]
      ring
  rw [hcongr,
    iteratedVolkenbornIntegral_add (iteratedVolkenbornIntegrable_add_sum_pow k x 2)
      (iteratedVolkenbornIntegrable_const_mul (-1 : ℂ_[p])
        (iteratedVolkenbornIntegrable_add_sum_pow k x 1)),
    iteratedVolkenbornIntegral_const_mul (-1 : ℂ_[p])
      (iteratedVolkenbornIntegrable_add_sum_pow k x 1),
    iteratedVolkenbornIntegral_add_sum_pow_eq k x 2,
    iteratedVolkenbornIntegral_add_sum_pow_eq k x 1,
    Polynomial.aeval_higherOrderBernoulli k 2 x, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, Polynomial.higherOrderBernoulli_one_right]
  simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, higherOrderBernoulli_zero_right,
    higherOrderBernoulli_one_right, higherOrderBernoulli_two_right, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, eq_ratCast]
  push_cast
  ring

/-- Closed-form index-$2$ formula $D_2^{(k)} = \frac{k(3k + 5)}{12}$ on $\mathbb{C}_p$ for all
$k \in \mathbb{N}$. -/
theorem daeheeNumber_two_right (p : ℕ) [Fact p.Prime] (k : ℕ) :
    PadicInt.daeheeNumber p k 2 = (k : ℂ_[p]) * (3 * (k : ℂ_[p]) + 5) / 12 := by
  rw [← daeheePoly_zero, daeheePoly_two_right]; ring

/-- Closed-form degree-$1$ formula $\widehat{D}_1^{(k)}(x) = -x - \frac{k}{2}$ on $\mathbb{C}_p$
for all $k \in \mathbb{N}$ and $x \in \mathbb{C}_p$. -/
theorem daeheeSecondPoly_one_right (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheeSecondPoly p k 1 x = -x - (k : ℂ_[p]) / 2 := by
  rw [daeheeSecondPoly_eq_neg_one_pow_mul_daeheePoly, daeheePoly_one_right]; ring

/-- Closed-form index-$1$ formula $\widehat{D}_1^{(k)} = -\frac{k}{2}$ on $\mathbb{C}_p$ for all
$k \in \mathbb{N}$. -/
theorem daeheeSecondNumber_one_right (p : ℕ) [Fact p.Prime] (k : ℕ) :
    PadicInt.daeheeSecondNumber p k 1 = -(k : ℂ_[p]) / 2 := by
  rw [← daeheeSecondPoly_zero, daeheeSecondPoly_one_right]; ring

/-- Closed-form degree-$2$ formula
$\widehat{D}_2^{(k)}(x) = x^2 + (k - 1) x + \frac{k(3k - 7)}{12}$ on $\mathbb{C}_p$ for all
$k \in \mathbb{N}$ and $x \in \mathbb{C}_p$. -/
theorem daeheeSecondPoly_two_right (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheeSecondPoly p k 2 x =
      x ^ 2 + ((k : ℂ_[p]) - 1) * x + (k : ℂ_[p]) * (3 * (k : ℂ_[p]) - 7) / 12 := by
  rw [daeheeSecondPoly_eq_neg_one_pow_mul_daeheePoly, daeheePoly_two_right]; ring

/-- Closed-form index-$2$ formula $\widehat{D}_2^{(k)} = \frac{k(3k - 7)}{12}$ on $\mathbb{C}_p$
for all $k \in \mathbb{N}$. -/
theorem daeheeSecondNumber_two_right (p : ℕ) [Fact p.Prime] (k : ℕ) :
    PadicInt.daeheeSecondNumber p k 2 = (k : ℂ_[p]) * (3 * (k : ℂ_[p]) - 7) / 12 := by
  rw [← daeheeSecondPoly_zero, daeheeSecondPoly_two_right]; ring

/-- Explicit evaluation $D_1^{(1)} = -\frac{1}{2}$ on $\mathbb{C}_p$. -/
theorem daeheeNumber_one_one (p : ℕ) [Fact p.Prime] :
    PadicInt.daeheeNumber p 1 1 = -1 / 2 := by
  rw [daeheeNumber_one_right]; norm_num

/-- Explicit evaluation $D_2^{(1)} = \frac{2}{3}$ on $\mathbb{C}_p$. -/
theorem daeheeNumber_one_two (p : ℕ) [Fact p.Prime] :
    PadicInt.daeheeNumber p 1 2 = 2 / 3 := by
  rw [daeheeNumber_two_right]; norm_num

/-- Explicit evaluation $D_2^{(2)} = \frac{11}{6}$ on $\mathbb{C}_p$. -/
theorem daeheeNumber_two_two (p : ℕ) [Fact p.Prime] :
    PadicInt.daeheeNumber p 2 2 = 11 / 6 := by
  rw [daeheeNumber_two_right]; norm_num

/-- Explicit evaluation $\widehat{D}_1^{(1)} = -\frac{1}{2}$ on $\mathbb{C}_p$. -/
theorem daeheeSecondNumber_one_one (p : ℕ) [Fact p.Prime] :
    PadicInt.daeheeSecondNumber p 1 1 = -1 / 2 := by
  rw [daeheeSecondNumber_one_right]; norm_num

/-- Explicit evaluation $\widehat{D}_2^{(1)} = -\frac{1}{3}$ on $\mathbb{C}_p$. -/
theorem daeheeSecondNumber_one_two (p : ℕ) [Fact p.Prime] :
    PadicInt.daeheeSecondNumber p 1 2 = -1 / 3 := by
  rw [daeheeSecondNumber_two_right]; norm_num

/-- Explicit evaluation $\widehat{D}_2^{(2)} = -\frac{1}{6}$ on $\mathbb{C}_p$. -/
theorem daeheeSecondNumber_two_two (p : ℕ) [Fact p.Prime] :
    PadicInt.daeheeSecondNumber p 2 2 = -1 / 6 := by
  rw [daeheeSecondNumber_two_right]; norm_num

end PadicInt

namespace Padic

open _root_.Padic

/-- Nonvanishing of the first-kind $p$-adic Daehee generating kernel $\frac{\log(1 + t)}{t}$ across
the entire open disc $|t|_p < p^{-1/(p-1)}$ in $\mathbb{C}_p$. -/
theorem daeheeGenKernel_ne_zero {p : ℕ} [Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) : Padic.daeheeGenKernel t ≠ 0 := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · rw [daeheeGenKernel_of_ne_zero ht0]
    exact div_ne_zero (Padic.degLog_ne_zero ht0 (by simpa using ht)) ht0

/-- Nonvanishing of the second-kind $p$-adic Daehee generating kernel
$\frac{(1 - t)\log(1 - t)}{-t}$ across the entire open disc $|t|_p < p^{-1/(p-1)}$ in
$\mathbb{C}_p$. -/
theorem daeheeSecondGenKernel_ne_zero {p : ℕ} [Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) : Padic.daeheeSecondGenKernel t ≠ 0 := by
  rw [daeheeSecondGenKernel_eq]
  have h1t : (1 : ℂ_[p]) - t ≠ 0 := by
    intro hsub
    have ht1 : t = 1 := (sub_eq_zero.mp hsub).symm
    have hexp_le : Padic.expRadius p ≤ 1 := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
      have hdiv : -(1 : ℝ) / ((p : ℝ) - 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (sub_nonneg.mpr (mod_cast (Fact.out : p.Prime).one_le))
      exact Real.rpow_le_one_of_one_le_of_nonpos (mod_cast (Fact.out : p.Prime).one_le) hdiv
    rw [ht1, norm_one] at ht
    linarith
  exact mul_ne_zero h1t (daeheeGenKernel_ne_zero (by rwa [norm_neg]))

end Padic

namespace PadicInt

open _root_.PadicInt

section BenchmarkThree

private instance instFactPrimeThreeBench : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Joint intended-domain non-degeneracy witness on $\mathbb{C}_3$ at $k = 2$, $n = 2$, $x = 3$,
$t = 3$: the analytic convergence hypothesis $\max(1, \|x\|)\, \|t\| < p^{-1/(p-1)}$ holds with
$t \ne 0$, both Daehee generating kernels are nonzero at $t = 3$, and $D_2^{(2)}(3) = \frac{11}{6}$
and $\widehat{D}_2^{(2)}(3) = \frac{71}{6}$ are both nonzero and distinct. -/
theorem daehee_benchmark_three :
    max 1 ‖(3 : ℂ_[3])‖ * ‖(3 : ℂ_[3])‖ < Padic.expRadius 3 ∧
      (3 : ℂ_[3]) ≠ 0 ∧
      Padic.daeheeGenKernel (3 : ℂ_[3]) ≠ 0 ∧
      Padic.daeheeSecondGenKernel (3 : ℂ_[3]) ≠ 0 ∧
      PadicInt.daeheePoly 3 2 2 3 ≠ 0 ∧
      PadicInt.daeheeSecondPoly 3 2 2 3 ≠ 0 ∧
      PadicInt.daeheePoly 3 2 2 3 ≠ PadicInt.daeheeSecondPoly 3 2 2 3 := by
  have hnorm : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
      (by simpa using Padic.norm_p (p := 3))
  have ht : ‖(3 : ℂ_[3])‖ < Padic.expRadius 3 := by
    rw [hnorm]; exact Padic.inv_lt_expRadius (by decide)
  have hdom : max 1 ‖(3 : ℂ_[3])‖ * ‖(3 : ℂ_[3])‖ < Padic.expRadius 3 := by
    rw [hnorm, max_eq_left (by norm_num), one_mul]
    exact Padic.inv_lt_expRadius (by decide)
  have hd1 : PadicInt.daeheePoly 3 2 2 3 = 11 / 6 := by
    rw [daeheePoly_two_right]; norm_num
  have hd2 : PadicInt.daeheeSecondPoly 3 2 2 3 = 71 / 6 := by
    rw [daeheeSecondPoly_two_right]; norm_num
  refine ⟨hdom, by norm_num, Padic.daeheeGenKernel_ne_zero ht,
    Padic.daeheeSecondGenKernel_ne_zero ht, ?_, ?_, ?_⟩
  · rw [hd1]; norm_num
  · rw [hd2]; norm_num
  · rw [hd1, hd2]; norm_num

end BenchmarkThree

end PadicInt

end Papers.arxiv_1310_4637
