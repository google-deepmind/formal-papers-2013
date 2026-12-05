module

/- Source paper attribution (adapted work):
George T. Diderrich, "A Weyl Creation Algebra Approach to the Riemann Hypothesis",
arXiv:1302.5033 (v1), https://arxiv.org/abs/1302.5033.
Copyright © 2013 George T. Diderrich.
Licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/;
legal code: https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
(see Section 5 of CC BY 3.0).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original author is implied. -/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Harmonic and Cyclic Approximate Dirichlet–Hasse Eta Functions and Partial Fractions

This module defines the polynomials and finite Dirichlet sums introduced in Section 1.2 of
George T. Diderrich's preprint *A Weyl Creation Algebra Approach to the Riemann Hypothesis*
(`arXiv:1302.5033v1`), proves their entirety, establishes the trivial zeros of Theorems 1 and 2
via forward finite-difference vanishing, and derives the exact partial-fraction decompositions of
$1 / H^*_n(z)$ and $1 / H_n(z)$ used in `MellinEta.lean`.

## Main declarations

- `harmonicPoly`, `harmonicPolyReal`, `harmonicPoly_eq_prod_linear`, `approxHarmonicEta`,
  `differentiable_approxHarmonicEta`, `analyticAt_approxHarmonicEta`
- `cyclicPoly`, `cyclicPolyReal`, `hasseLocalEta`, `differentiable_hasseLocalEta`,
  `analyticAt_hasseLocalEta`
- `alternating_choose_mul_add_pow_eq_zero`, `hasseLocalEta_neg_eq_zero`,
  `approxHarmonicEta_neg_two_mul_eq_zero`: trivial zeros of $\eta_n$ and $\zeta^{H^*}_n$
- `inv_cyclicPoly_eq_sum`, `inv_cyclicPolyReal_eq_sum`, `hasseLocalEta_one_arg`,
  `inv_harmonicPoly_eq_sum`, `inv_harmonicPolyReal_eq_sum`: partial-fraction identities and the
  special value $\eta_n(1) = \frac{1}{n + 1}$.

## Source correspondence (`main.tex`)

- Section 1.1–1.2 (lines 39, 65–76, 94–114): `harmonicPoly`, `harmonicPoly_eq_prod_linear`,
  `approxHarmonicEta`, `differentiable_approxHarmonicEta`, `approxHarmonicEta_neg_two_mul_eq_zero`,
  `cyclicPoly`, `hasseLocalEta`, `differentiable_hasseLocalEta`, `hasseLocalEta_neg_eq_zero`.
- Sections 2–3 (lines 242–287, 328–363): `inv_harmonicPoly_eq_sum`, `inv_cyclicPoly_eq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_1302_5033

open Complex Finset
open scoped BigOperators Nat

/-! ### Harmonic polynomial $H^*_n$ and approximate alternating zeta function $\zeta^{H^*}_n$ -/

/-- The harmonic conjugate polynomial $H^*_n(z) = \prod_{k=1}^n (z^2 + k^2)$. -/
def harmonicPoly (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc 1 n, (z ^ 2 + (k : ℂ) ^ 2)

/-- Definitional unfolding of `harmonicPoly`. -/
theorem harmonicPoly_def (n : ℕ) (z : ℂ) :
    harmonicPoly n z = ∏ k ∈ Finset.Icc 1 n, (z ^ 2 + (k : ℂ) ^ 2) :=
  rfl

/-- Factorization of $H^*_n(z)$ into linear conjugate factors $\prod_{k=1}^n (z + ik)(z - ik)$. -/
theorem harmonicPoly_eq_prod_linear (n : ℕ) (z : ℂ) :
    harmonicPoly n z = ∏ k ∈ Finset.Icc 1 n, ((z + I * k) * (z - I * k)) := by
  rw [harmonicPoly_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hI : (I : ℂ) ^ 2 = -1 := I_sq
  ring_nf
  rw [hI]
  ring

/-- For $n = 0$, $H^*_0(z) = 1$. -/
@[simp, grind =]
theorem harmonicPoly_zero (z : ℂ) : harmonicPoly 0 z = 1 := by
  simp [harmonicPoly]

/-- For $n = 1$, $H^*_1(z) = z^2 + 1$. -/
@[simp, grind =]
theorem harmonicPoly_one (z : ℂ) : harmonicPoly 1 z = z ^ 2 + 1 := by
  simp [harmonicPoly]

/-- Real-valued version of $H^*_n(x) = \prod_{k=1}^n (x^2 + k^2)$ for $x \in \mathbb{R}$. -/
def harmonicPolyReal (n : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (x ^ 2 + (k : ℝ) ^ 2)

/-- Definitional unfolding of `harmonicPolyReal`. -/
theorem harmonicPolyReal_def (n : ℕ) (x : ℝ) :
    harmonicPolyReal n x = ∏ k ∈ Finset.Icc 1 n, (x ^ 2 + (k : ℝ) ^ 2) :=
  rfl

/-- Casting compatibility: `harmonicPoly n (x : ℂ) = (harmonicPolyReal n x : ℂ)`. -/
@[simp, grind =]
theorem harmonicPoly_ofReal (n : ℕ) (x : ℝ) :
    harmonicPoly n (x : ℂ) = (harmonicPolyReal n x : ℂ) := by
  simp [harmonicPoly, harmonicPolyReal]

/-- For every real $x$, $H^*_n(x) > 0$. -/
theorem harmonicPolyReal_pos (n : ℕ) (x : ℝ) : 0 < harmonicPolyReal n x := by
  rw [harmonicPolyReal_def]
  refine Finset.prod_pos fun k hk ↦ ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  positivity

/-- Lower bound $H^*_n(x) \ge x^{2n}$ for all $x \in \mathbb{R}$. -/
theorem pow_two_mul_le_harmonicPolyReal (n : ℕ) (x : ℝ) :
    x ^ (2 * n) ≤ harmonicPolyReal n x := by
  rw [harmonicPolyReal_def, pow_mul]
  calc (x ^ 2) ^ n = ∏ _k ∈ Finset.Icc 1 n, x ^ 2 := by simp
    _ ≤ ∏ k ∈ Finset.Icc 1 n, (x ^ 2 + (k : ℝ) ^ 2) := by
      gcongr with k _
      linarith [sq_nonneg (k : ℝ)]

private lemma prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ k ∈ Finset.Icc 1 n, k = n ! := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), Nat.factorial_succ, ih]

/-- Constant lower bound $H^*_n(x) \ge (n!)^2$ for all $x \in \mathbb{R}$. -/
theorem factorial_sq_le_harmonicPolyReal (n : ℕ) (x : ℝ) :
    ((n ! : ℝ) ^ 2) ≤ harmonicPolyReal n x := by
  rw [harmonicPolyReal_def]
  have hprod : ∏ k ∈ Finset.Icc 1 n, (k : ℝ) = (n ! : ℝ) := by
    rw [← Nat.cast_prod, prod_Icc_one_eq_factorial]
  calc (n ! : ℝ) ^ 2 = (∏ k ∈ Finset.Icc 1 n, (k : ℝ)) ^ 2 := by rw [hprod]
    _ = ∏ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 := by rw [Finset.prod_pow]
    _ ≤ ∏ k ∈ Finset.Icc 1 n, (x ^ 2 + (k : ℝ) ^ 2) := by
      gcongr with k _
      linarith [sq_nonneg x]

/-- The approximate alternating zeta function associated to $H^*_n$,
$\zeta^{H^*}_n(s) = \sum_{k=1}^n (-1)^{k-1} \binom{2n}{n+k} k^{-s}$. -/
noncomputable def approxHarmonicEta (n : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) * (k : ℂ) ^ (-s)

/-- Definitional unfolding of `approxHarmonicEta`. -/
theorem approxHarmonicEta_def (n : ℕ) (s : ℂ) :
    approxHarmonicEta n s =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) * (k : ℂ) ^ (-s) :=
  rfl

/-- For $n = 0$, $\zeta^{H^*}_0(s) = 0$. -/
@[simp, grind =]
theorem approxHarmonicEta_zero (s : ℂ) : approxHarmonicEta 0 s = 0 := by
  simp [approxHarmonicEta]

/-- For $n = 1$, $\zeta^{H^*}_1(s) = 1$. -/
@[simp, grind =]
theorem approxHarmonicEta_one (s : ℂ) : approxHarmonicEta 1 s = 1 := by
  simp [approxHarmonicEta]

/-- The approximate alternating zeta function $\zeta^{H^*}_n(s)$ is entire on $\mathbb{C}$. -/
theorem differentiable_approxHarmonicEta (n : ℕ) :
    Differentiable ℂ (approxHarmonicEta n) := by
  intro s
  rw [show approxHarmonicEta n = fun z ↦ ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) * (k : ℂ) ^ (-z) from rfl]
  refine DifferentiableAt.fun_sum fun k hk ↦ ?_
  have hk0 : (k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
  exact (differentiableAt_const _).mul (differentiableAt_id.neg.const_cpow (Or.inl hk0))

/-- Analyticity of $\zeta^{H^*}_n$ at every complex point. -/
theorem analyticAt_approxHarmonicEta (n : ℕ) (s : ℂ) :
    AnalyticAt ℂ (approxHarmonicEta n) s :=
  (differentiable_approxHarmonicEta n).analyticAt s

/-! ### Cyclic polynomial $H_n$ and Hasse's local eta function $\eta_n$ -/

/-- The cyclic polynomial $H_n(z) = \prod_{k=0}^n (z + k + 1) = (z + 1)(z + 2)\cdots(z + n + 1)$. -/
def cyclicPoly (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range (n + 1), (z + (k + 1 : ℕ))

/-- Definitional unfolding of `cyclicPoly`. -/
theorem cyclicPoly_def (n : ℕ) (z : ℂ) :
    cyclicPoly n z = ∏ k ∈ Finset.range (n + 1), (z + (k + 1 : ℕ)) :=
  rfl

/-- For $n = 0$, $H_0(z) = z + 1$. -/
@[simp, grind =]
theorem cyclicPoly_zero (z : ℂ) : cyclicPoly 0 z = z + 1 := by
  simp [cyclicPoly]

/-- Real-valued version of $H_n(x) = \prod_{k=0}^n (x + k + 1)$ for $x \in \mathbb{R}$. -/
def cyclicPolyReal (n : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ Finset.range (n + 1), (x + (k + 1 : ℕ))

/-- Definitional unfolding of `cyclicPolyReal`. -/
theorem cyclicPolyReal_def (n : ℕ) (x : ℝ) :
    cyclicPolyReal n x = ∏ k ∈ Finset.range (n + 1), (x + (k + 1 : ℕ)) :=
  rfl

/-- Casting compatibility: `cyclicPoly n (x : ℂ) = (cyclicPolyReal n x : ℂ)`. -/
@[simp, grind =]
theorem cyclicPoly_ofReal (n : ℕ) (x : ℝ) :
    cyclicPoly n (x : ℂ) = (cyclicPolyReal n x : ℂ) := by
  simp [cyclicPoly, cyclicPolyReal]

/-- For every real $x \ge 0$, $H_n(x) > 0$. -/
theorem cyclicPolyReal_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 < cyclicPolyReal n x := by
  rw [cyclicPolyReal_def]
  refine Finset.prod_pos fun k _ ↦ ?_
  positivity

/-- Lower bound $H_n(x) \ge x^{n + 1}$ for all $x \ge 0$. -/
theorem pow_succ_le_cyclicPolyReal (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (n + 1) ≤ cyclicPolyReal n x := by
  rw [cyclicPolyReal_def]
  calc x ^ (n + 1) = ∏ _k ∈ Finset.range (n + 1), x := by simp
    _ ≤ ∏ k ∈ Finset.range (n + 1), (x + (k + 1 : ℕ)) := by
      gcongr with k _
      linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]

/-- Constant lower bound $H_n(x) \ge (n + 1)!$ for all $x \ge 0$. -/
theorem factorial_succ_le_cyclicPolyReal (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ((n + 1)! : ℝ) ≤ cyclicPolyReal n x := by
  rw [cyclicPolyReal_def]
  have hprod : ∏ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) = ((n + 1)! : ℝ) := by
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [← hprod]
  gcongr with k _
  linarith

/-- Hasse's local eta function
$\eta_n(s) = \zeta^H_n(s) = \sum_{k=0}^n (-1)^k \binom{n}{k} (k+1)^{-s}$. -/
noncomputable def hasseLocalEta (n : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s)

/-- Definitional unfolding of `hasseLocalEta`. -/
theorem hasseLocalEta_def (n : ℕ) (s : ℂ) :
    hasseLocalEta n s =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) :=
  rfl

/-- For $n = 0$, $\eta_0(s) = 1$. -/
@[simp, grind =]
theorem hasseLocalEta_zero (s : ℂ) : hasseLocalEta 0 s = 1 := by
  simp [hasseLocalEta]

/-- For $n = 1$, $\eta_1(s) = 1 - 2^{-s}$. -/
theorem hasseLocalEta_one (s : ℂ) : hasseLocalEta 1 s = 1 - (2 : ℂ) ^ (-s) := by
  simp only [hasseLocalEta, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, one_cpow, mul_one, pow_one,
    Nat.choose_self, neg_mul, sub_eq_add_neg]
  norm_num

/-- Hasse's local eta function $\eta_n(s)$ is entire on $\mathbb{C}$. -/
theorem differentiable_hasseLocalEta (n : ℕ) :
    Differentiable ℂ (hasseLocalEta n) := by
  intro s
  rw [show hasseLocalEta n = fun z ↦ ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-z) from rfl]
  refine DifferentiableAt.fun_sum fun k _ ↦ ?_
  have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  exact (differentiableAt_const _).mul (differentiableAt_id.neg.const_cpow (Or.inl hk0))

/-- Analyticity of $\eta_n$ at every complex point. -/
theorem analyticAt_hasseLocalEta (n : ℕ) (s : ℂ) :
    AnalyticAt ℂ (hasseLocalEta n) s :=
  (differentiable_hasseLocalEta n).analyticAt s

/-! ### Finite-difference identities and trivial zeros of $\eta_n$ and $\zeta^{H^*}_n$ -/

/-- Forward-difference vanishing: for every polynomial degree $m < n$ and shift $a \in \mathbb{C}$,
$\sum_{k=0}^n (-1)^k \binom{n}{k} (k + a)^m = 0$. -/
theorem alternating_choose_mul_add_pow_eq_zero (n : ℕ) :
    ∀ m < n, ∀ a : ℂ,
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((k : ℂ) + a) ^ m = 0 := by
  induction n with
  | zero =>
    intro m hm
    omega
  | succ n ih =>
    intro m hm a
    cases m with
    | zero =>
      simp only [pow_zero, mul_one]
      have hbin := add_pow (-1 : ℂ) 1 (n + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero n), one_pow, mul_one] at hbin
      simpa [mul_comm] using hbin.symm
    | succ m =>
      have hsplit :
          ∑ k ∈ Finset.range (n + 2),
              (-1 : ℂ) ^ k * (Nat.choose (n + 1) k : ℂ) * ((k : ℂ) + a) ^ (m + 1) =
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) *
                (((k : ℂ) + a) ^ (m + 1) - ((k : ℂ) + (a + 1)) ^ (m + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one,
          one_mul, mul_one]
        have hpascal : ∀ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℂ) *
              (((k + 1 : ℕ) : ℂ) + a) ^ (m + 1) =
            (-1 : ℂ) ^ (k + 1) * (Nat.choose n k : ℂ) * ((k : ℂ) + (a + 1)) ^ (m + 1) +
            (-1 : ℂ) ^ (k + 1) * (Nat.choose n (k + 1) : ℂ) * ((k + 1 : ℂ) + a) ^ (m + 1) := by
          intro k _
          rw [Nat.choose_succ_succ, Nat.cast_add]
          push_cast
          ring
        rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
        have hshift :
            (∑ k ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ (k + 1) * (Nat.choose n (k + 1) : ℂ) * ((k + 1 : ℂ) + a) ^ (m + 1)) +
              a ^ (m + 1) =
            ∑ k ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((k : ℂ) + a) ^ (m + 1) := by
          have h1 := Finset.sum_range_succ'
            (fun k ↦ (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((k : ℂ) + a) ^ (m + 1)) (n + 1)
          have h2 := Finset.sum_range_succ
            (fun k ↦ (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((k : ℂ) + a) ^ (m + 1)) (n + 1)
          rw [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h2
          simp only [Nat.cast_zero, zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one,
            one_mul, mul_one, Nat.cast_add] at h1
          rw [← h2, h1]
        have hneg :
            ∑ k ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ (k + 1) * (Nat.choose n k : ℂ) * ((k : ℂ) + (a + 1)) ^ (m + 1) =
              -(∑ k ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((k : ℂ) + (a + 1)) ^ (m + 1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ]; ring
        rw [add_assoc, hshift, hneg, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsplit]
      have hdiff : ∀ k : ℕ,
          ((k : ℂ) + a) ^ (m + 1) - ((k : ℂ) + (a + 1)) ^ (m + 1) =
            -(∑ j ∈ Finset.range (m + 1),
              (Nat.choose (m + 1) j : ℂ) * ((k : ℂ) + a) ^ j) := by
        intro k
        have hbin := add_pow ((k : ℂ) + a) (1 : ℂ) (m + 1)
        rw [Finset.sum_range_succ] at hbin
        simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one] at hbin
        rw [show (k : ℂ) + (a + 1) = ((k : ℂ) + a) + 1 by ring, hbin]
        have hcomm :
            ∑ j ∈ Finset.range (m + 1), ((k : ℂ) + a) ^ j * (Nat.choose (m + 1) j : ℂ) =
              ∑ j ∈ Finset.range (m + 1), (Nat.choose (m + 1) j : ℂ) * ((k : ℂ) + a) ^ j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hcomm]
        ring
      simp_rw [hdiff, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm, neg_eq_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ hm)
      have hpull :
          ∑ k ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) *
                ((Nat.choose (m + 1) j : ℂ) * ((k : ℂ) + a) ^ j) =
            (Nat.choose (m + 1) j : ℂ) *
              ∑ k ∈ Finset.range (n + 1),
                (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((k : ℂ) + a) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull, ih j hjn a, mul_zero]

/-- **Theorem 2 (trivial zeros)**: for every $0 \le m \le n - 1$, $\eta_n(-m) = 0$. -/
theorem hasseLocalEta_neg_eq_zero {n m : ℕ} (hm : m < n) :
    hasseLocalEta n (-(m : ℂ)) = 0 := by
  rw [hasseLocalEta_def]
  have h := alternating_choose_mul_add_pow_eq_zero n m hm 1
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_neg, cpow_natCast]
  push_cast
  rfl

private lemma sum_range_two_mul_add_one_symm (n : ℕ) (f : ℕ → ℂ) :
    ∑ j ∈ Finset.range (2 * n + 1), (-1 : ℂ) ^ j * (Nat.choose (2 * n) j : ℂ) * f j =
      (-1 : ℂ) ^ n * (Nat.choose (2 * n) n : ℂ) * f n +
        (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) * (f (n - k) + f (n + k)) := by
  have hrange : Finset.range (2 * n + 1) =
      Finset.range n ∪ {n} ∪ Finset.Icc (n + 1) (2 * n) := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hd1 : Disjoint (Finset.range n) {n} := by simp
  have hd2 : Disjoint (Finset.range n ∪ {n}) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hj1
    simp only [Finset.mem_Icc] at hj2; omega
  rw [hrange, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hL : ∑ j ∈ Finset.range n, (-1 : ℂ) ^ j * (Nat.choose (2 * n) j : ℂ) * f j =
      (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) * f (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      have hch : Nat.choose (2 * n) j = Nat.choose (2 * n) (n + (n - j)) := by
        rw [← Nat.choose_symm (by omega : j ≤ 2 * n)]; congr 1; omega
      have hsign : (-1 : ℂ) ^ j = (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - j) := by
        have : (-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ j = (-1 : ℂ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hj)]
        calc (-1 : ℂ) ^ j = ((-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ (n - j)) * (-1 : ℂ) ^ j := by
                rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
          _ = (-1 : ℂ) ^ (n - j) * ((-1 : ℂ) ^ (n - j) * (-1 : ℂ) ^ j) := by ring
          _ = (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - j) := by rw [this, mul_comm]
      have hsub : n - (n - j) = j := by omega
      rw [hch, hsign, hsub]; ring
  have hR : ∑ j ∈ Finset.Icc (n + 1) (2 * n), (-1 : ℂ) ^ j * (Nat.choose (2 * n) j : ℂ) * f j =
      (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) * f (n + k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - n) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨n + k, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hnj : n + (j - n) = j := Nat.add_sub_of_le (by omega)
      have hsign : (-1 : ℂ) ^ j = (-1 : ℂ) ^ n * (-1 : ℂ) ^ (j - n) := by rw [← pow_add, hnj]
      rw [hnj, hsign]; ring
  rw [hL, hR]
  have hcomb :
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) * f (n - k) +
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) * f (n + k) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) * (f (n - k) + f (n + k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linear_combination (-1 : ℂ) ^ n * hcomb

/-- **Theorem 1 (trivial zeros)**: for every $1 \le m \le n - 1$,
$\zeta^{H^*}_n(-2m) = 0$. -/
theorem approxHarmonicEta_neg_two_mul_eq_zero {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    approxHarmonicEta n (-(2 * m : ℕ) : ℂ) = 0 := by
  have hvan := alternating_choose_mul_add_pow_eq_zero (2 * n) (2 * m) (by omega) (-(n : ℂ))
  rw [sum_range_two_mul_add_one_symm n (fun j ↦ ((j : ℂ) + -(n : ℂ)) ^ (2 * m))] at hvan
  have hmid : ((n : ℂ) + -(n : ℂ)) ^ (2 * m) = 0 := by
    rw [add_neg_cancel, zero_pow (by omega : 2 * m ≠ 0)]
  rw [hmid, mul_zero, zero_add] at hvan
  have hpair :
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
            ((((n - k : ℕ) : ℂ) + -(n : ℂ)) ^ (2 * m) +
              (((n + k : ℕ) : ℂ) + -(n : ℂ)) ^ (2 * m)) =
        2 * ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) * (k : ℂ) ^ (2 * m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have h1 : (((n - k : ℕ) : ℂ) + -(n : ℂ)) = -(k : ℂ) := by rw [Nat.cast_sub hkn]; ring
    have h2 : (((n + k : ℕ) : ℂ) + -(n : ℂ)) = (k : ℂ) := by push_cast; ring
    have hpow : (-(k : ℂ)) ^ (2 * m) = (k : ℂ) ^ (2 * m) := by rw [pow_mul, neg_sq, ← pow_mul]
    rw [h1, h2, hpow]; ring
  rw [hpair, ← mul_assoc] at hvan
  have hfac_ne : (-1 : ℂ) ^ n * (2 : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) two_ne_zero
  have hsum0 := (mul_eq_zero.mp hvan).resolve_left hfac_ne
  rw [approxHarmonicEta_def]
  have hrel :
      ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) *
            (k : ℂ) ^ (-(-(2 * m : ℕ) : ℂ)) =
        -(∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) * (k : ℂ) ^ (2 * m)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hnegpow : (-1 : ℂ) ^ (k - 1) = -((-1 : ℂ) ^ k) := by
      have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      conv_rhs => rw [hk', pow_succ]
      ring
    rw [neg_neg, cpow_natCast, hnegpow]
    ring
  rw [hrel, hsum0, neg_zero]

/-! ### Partial-fraction expansions of $1 / H_n(z)$ and $1 / H^*_n(z)$ -/

/-- Exact partial-fraction decomposition of $1 / H_n(z)$:
$$\frac{1}{\prod_{k=0}^n (z + k + 1)}
  = \frac{1}{n!} \sum_{k=0}^n (-1)^k \binom{n}{k} \frac{1}{z + k + 1}$$
whenever $z + k + 1 \neq 0$ for all $0 \le k \le n$. -/
theorem inv_cyclicPoly_eq_sum (n : ℕ) (z : ℂ)
    (hz : ∀ k ∈ Finset.range (n + 1), z + (k + 1 : ℕ) ≠ 0) :
    (cyclicPoly n z)⁻¹ =
      ((n ! : ℂ))⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * (z + (k + 1 : ℕ))⁻¹ := by
  induction n generalizing z with
  | zero =>
    simp [cyclicPoly]
  | succ n ih =>
    have hz_n : ∀ k ∈ Finset.range (n + 1), z + (k + 1 : ℕ) ≠ 0 :=
      fun k hk ↦ hz k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have hz_shift : ∀ k ∈ Finset.range (n + 1), (z + 1) + (k + 1 : ℕ) ≠ 0 := by
      intro k hk
      have hmem : k + 1 ∈ Finset.range (n + 2) :=
        Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk))
      have hne := hz (k + 1) hmem
      convert hne using 1
      push_cast; ring
    have hcyc_succ : cyclicPoly (n + 1) z = cyclicPoly n z * (z + (n + 2 : ℕ)) := by
      rw [cyclicPoly_def, Finset.prod_range_succ, cyclicPoly_def]
    have hcyc_shift : cyclicPoly (n + 1) z = (z + 1) * cyclicPoly n (z + 1) := by
      rw [cyclicPoly_def, Finset.prod_range_succ', cyclicPoly_def]
      simp only [zero_add, Nat.cast_one, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast; ring
    have hne1 : z + 1 ≠ 0 := by simpa using hz 0 (Finset.mem_range.mpr (Nat.succ_pos _))
    have hne2 : z + (n + 2 : ℕ) ≠ 0 := hz (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have hdiff_id :
        (cyclicPoly (n + 1) z)⁻¹ =
          ((n + 1 : ℂ))⁻¹ * ((cyclicPoly n z)⁻¹ - (cyclicPoly n (z + 1))⁻¹) := by
      have hdiff_num : (z + (n + 2 : ℕ)) - (z + 1) = (n + 1 : ℂ) := by push_cast; ring
      have hn1_ne : (n + 1 : ℂ) ≠ 0 := by
        rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hmul : (n + 1 : ℂ) * (cyclicPoly (n + 1) z)⁻¹ =
          (cyclicPoly n z)⁻¹ - (cyclicPoly n (z + 1))⁻¹ := by
        rw [← hdiff_num, sub_mul]
        have h1 : (z + (n + 2 : ℕ)) * (cyclicPoly (n + 1) z)⁻¹ = (cyclicPoly n z)⁻¹ := by
          rw [hcyc_succ, mul_inv, mul_comm (cyclicPoly n z)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ hne2, one_mul]
        have h2 : (z + 1) * (cyclicPoly (n + 1) z)⁻¹ = (cyclicPoly n (z + 1))⁻¹ := by
          rw [hcyc_shift, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne1, one_mul]
        rw [h1, h2]
      rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hn1_ne, one_mul]
    rw [hdiff_id, ih z hz_n, ih (z + 1) hz_shift]
    rw [← mul_sub, ← mul_assoc, ← mul_inv, show ((n + 1 : ℂ) * (n ! : ℂ)) = ((n + 1)! : ℂ) by
      rw [Nat.factorial_succ]; push_cast; rfl]
    congr 1
    symm
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add]
    have hpascal : ∀ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) * (Nat.choose (n + 1) (k + 1) : ℂ) * (z + ((k + 1 : ℕ) + 1 : ℕ))⁻¹ =
        (-1 : ℂ) ^ (k + 1) * (Nat.choose n k : ℂ) * ((z + 1) + (k + 1 : ℕ))⁻¹ +
        (-1 : ℂ) ^ (k + 1) * (Nat.choose n (k + 1) : ℂ) * (z + ((k + 1 : ℕ) + 1 : ℕ))⁻¹ := by
      intro k _
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have harg : z + ((k + 1 : ℕ) + 1 : ℕ) = (z + 1) + (k + 1 : ℕ) := by push_cast; ring
      rw [harg]
      ring
    rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib]
    have hshift :
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (k + 1) * (Nat.choose n (k + 1) : ℂ) * (z + ((k + 1 : ℕ) + 1 : ℕ))⁻¹) +
          (z + 1)⁻¹ =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * (z + (k + 1 : ℕ))⁻¹ := by
      have h1 := Finset.sum_range_succ'
        (fun k ↦ (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * (z + (k + 1 : ℕ))⁻¹) (n + 1)
      have h2 := Finset.sum_range_succ
        (fun k ↦ (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * (z + (k + 1 : ℕ))⁻¹) (n + 1)
      rw [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at h2
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add] at h1
      rw [← h2, h1]
    have hneg :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ (k + 1) * (Nat.choose n k : ℂ) * ((z + 1) + (k + 1 : ℕ))⁻¹ =
          -(∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((z + 1) + (k + 1 : ℕ))⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ]; ring
    rw [add_assoc, hshift, hneg, sub_eq_add_neg, add_comm]

/-- Real partial-fraction decomposition of $1 / H_n(x)$ for $x \ge 0$. -/
theorem inv_cyclicPolyReal_eq_sum (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (cyclicPolyReal n x)⁻¹ =
      ((n ! : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ k * (Nat.choose n k : ℝ) * (x + (k + 1 : ℕ))⁻¹ := by
  have hz : ∀ k ∈ Finset.range (n + 1), (x : ℂ) + (k + 1 : ℕ) ≠ 0 := by
    intro k _
    have hpos : (0 : ℝ) < x + (k + 1 : ℕ) := by positivity
    exact_mod_cast hpos.ne'
  have hC := inv_cyclicPoly_eq_sum n (x : ℂ) hz
  rw [cyclicPoly_ofReal] at hC
  refine ofReal_injective ?_
  rw [ofReal_inv, hC, ofReal_mul, ofReal_inv, ofReal_natCast, ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast; rfl

/-- Evaluation of $\eta_n(1) = \frac{1}{n + 1}$, obtained immediately from the partial-fraction
identity for $1 / H_n(0) = 1 / (n + 1)!$. -/
theorem hasseLocalEta_one_arg (n : ℕ) :
    hasseLocalEta n 1 = ((n + 1 : ℂ))⁻¹ := by
  have hz : ∀ k ∈ Finset.range (n + 1), (0 : ℂ) + (k + 1 : ℕ) ≠ 0 := by
    intro k _; rw [zero_add]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hpf := inv_cyclicPoly_eq_sum n 0 hz
  have hcyc0 : cyclicPoly n 0 = ((n + 1)! : ℂ) := by
    rw [cyclicPoly_def]
    simp only [zero_add]
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have heta : hasseLocalEta n 1 =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * ((0 : ℂ) + (k + 1 : ℕ))⁻¹ := by
    rw [hasseLocalEta_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zero_add, cpow_neg_one]
  rw [hcyc0, ← heta] at hpf
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by
    rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hstep := congrArg (fun u : ℂ ↦ (n ! : ℂ) * u) hpf
  change (n ! : ℂ) * (((n + 1)! : ℂ))⁻¹ = (n ! : ℂ) * (((n ! : ℂ))⁻¹ * hasseLocalEta n 1) at hstep
  rw [← mul_assoc, mul_inv_cancel₀ hnf, one_mul] at hstep
  rw [← hstep, Nat.factorial_succ]
  push_cast
  field_simp [hnf, hn1]

/-- For every $n \in \mathbb{N}$, $\eta_n(1) \neq 0$. -/
theorem hasseLocalEta_one_arg_ne_zero (n : ℕ) : hasseLocalEta n 1 ≠ 0 := by
  rw [hasseLocalEta_one_arg]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by
    rw [← Nat.cast_add_one]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  exact inv_ne_zero hn1

private lemma central_binom_eq_two_mul_sum {n : ℕ} (hn : 1 ≤ n) :
    (Nat.choose (2 * n) n : ℂ) =
      2 * ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) := by
  have hbin := add_pow (-1 : ℂ) 1 (2 * n)
  simp only [neg_add_cancel, zero_pow (by omega : 2 * n ≠ 0), one_pow, mul_one] at hbin
  have hsum_zero : ∑ j ∈ Finset.range (2 * n + 1),
      (-1 : ℂ) ^ j * (Nat.choose (2 * n) j : ℂ) * (1 : ℂ) = 0 := by
    simpa [mul_comm] using hbin.symm
  rw [sum_range_two_mul_add_one_symm n (fun _ ↦ (1 : ℂ))] at hsum_zero
  have hpair :
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) * ((1 : ℂ) + 1) =
        2 * ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpair, mul_one] at hsum_zero
  have hneg : ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) =
      -(∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k - 1)) := by
      have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      conv_lhs => rw [hk', pow_succ]
      ring
    rw [hpow]; ring
  have h1 : (-1 : ℂ) ^ n * (2 * ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) + (Nat.choose (2 * n) n : ℂ)) = 0 := by
    linear_combination hsum_zero
  have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero n (by norm_num))
  rw [hneg]
  linear_combination h2

/-- Exact partial-fraction decomposition of $1 / H^*_n(z)$:
$$\frac{1}{\prod_{k=1}^n (z^2 + k^2)}
  = \frac{2}{(2n)!} \sum_{k=1}^n (-1)^{k-1} \binom{2n}{n+k} \frac{k^2}{z^2 + k^2}$$
for $n \ge 1$ whenever $z^2 + k^2 \neq 0$ for all $1 \le k \le n$. -/
theorem inv_harmonicPoly_eq_sum {n : ℕ} (hn : 1 ≤ n) (z : ℂ)
    (hz : ∀ k ∈ Finset.Icc 1 n, z ^ 2 + (k : ℂ) ^ 2 ≠ 0) :
    (harmonicPoly n z)⁻¹ =
      (2 : ℂ) / ((2 * n)! : ℂ) *
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) *
            ((k : ℂ) ^ 2 / (z ^ 2 + (k : ℂ) ^ 2)) := by
  by_cases hz0 : z = 0
  · subst hz0
    have hH0 : harmonicPoly n 0 = ((n ! : ℂ) ^ 2) := by
      rw [harmonicPoly_def]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [Finset.prod_pow, ← Nat.cast_prod, prod_Icc_one_eq_factorial]
    rw [hH0]
    have hsimp :
        ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) *
              ((k : ℂ) ^ 2 / (0 ^ 2 + (k : ℂ) ^ 2)) =
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      have hk2 : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hk0
      rw [zero_pow two_ne_zero, zero_add, div_self hk2, mul_one]
    rw [hsimp]
    have hch_mul : ((2 * n)! : ℂ) = (Nat.choose (2 * n) n : ℂ) * ((n ! : ℂ) ^ 2) := by
      have hnat : Nat.choose (2 * n) n * n ! * n ! = (2 * n)! := by
        have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
        rwa [show 2 * n - n = n by omega] at this
      have hcast : ((Nat.choose (2 * n) n * n ! * n ! : ℕ) : ℂ) = ((2 * n)! : ℂ) := by
        exact_mod_cast hnat
      rw [← hcast]; push_cast; ring
    have hnf : ((n ! : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hch_ne : (Nat.choose (2 * n) n : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    rw [div_mul_eq_mul_div, ← central_binom_eq_two_mul_sum hn, hch_mul]
    field_simp [hnf, hch_ne]
  · set w : ℂ := I * z - (n + 1 : ℕ) with hw_def
    have hw_ne : ∀ j ∈ Finset.range (2 * n + 1), w + (j + 1 : ℕ) ≠ 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have harg : w + (j + 1 : ℕ) = I * z + ((j : ℂ) - (n : ℂ)) := by
        rw [hw_def]; push_cast; ring
      rw [harg]
      rcases lt_trichotomy j n with hlt | rfl | hgt
      · have hne := hz (n - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hsub : (j : ℂ) - (n : ℂ) = -((n - j : ℕ) : ℂ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]; ring
        rw [hsub]
        intro h0
        apply hne
        have hIz : I * z = ((n - j : ℕ) : ℂ) := sub_eq_zero.mp (by linear_combination h0)
        have hsq : (I * z) ^ 2 = ((n - j : ℕ) : ℂ) ^ 2 := congrArg (· ^ 2) hIz
        rw [mul_pow, I_sq] at hsq
        linear_combination -hsq
      · simp [hz0]
      · have hne := hz (j - n) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hsub : (j : ℂ) - (n : ℂ) = ((j - n : ℕ) : ℂ) := by
          rw [Nat.cast_sub (le_of_lt hgt)]
        rw [hsub]
        intro h0
        apply hne
        have hIz : I * z = -((j - n : ℕ) : ℂ) := by linear_combination h0
        have hsq : (I * z) ^ 2 = (-((j - n : ℕ) : ℂ)) ^ 2 := congrArg (· ^ 2) hIz
        rw [mul_pow, I_sq, neg_sq] at hsq
        linear_combination -hsq
    have hrange : Finset.range (2 * n + 1) =
        Finset.range n ∪ {n} ∪ Finset.Icc (n + 1) (2 * n) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Icc]
      omega
    have hd1 : Disjoint (Finset.range n) {n} := by simp
    have hd2 : Disjoint (Finset.range n ∪ {n}) (Finset.Icc (n + 1) (2 * n)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hj1
      simp only [Finset.mem_Icc] at hj2; omega
    have hcyc_w : cyclicPoly (2 * n) w = (-1 : ℂ) ^ n * (I * z) * harmonicPoly n z := by
      rw [cyclicPoly_def, hrange, Finset.prod_union hd2, Finset.prod_union hd1,
        Finset.prod_singleton]
      have hmid : w + (n + 1 : ℕ) = I * z := by rw [hw_def]; ring
      have hleft : ∏ j ∈ Finset.range n, (w + (j + 1 : ℕ)) =
          ∏ k ∈ Finset.Icc 1 n, (I * z - (k : ℂ)) := by
        refine Finset.prod_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_range] at hj
          rw [hw_def, Nat.cast_sub (le_of_lt hj)]; push_cast; ring
      have hright : ∏ j ∈ Finset.Icc (n + 1) (2 * n), (w + (j + 1 : ℕ)) =
          ∏ k ∈ Finset.Icc 1 n, (I * z + (k : ℂ)) := by
        refine Finset.prod_bij (fun j _ ↦ j - n) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨n + k, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [hw_def, Nat.cast_sub (by omega : n ≤ j)]; push_cast; ring
      rw [hmid, hleft, hright, mul_comm _ (I * z), mul_assoc, ← Finset.prod_mul_distrib]
      have hprod_eq :
          ∏ k ∈ Finset.Icc 1 n, ((I * z - (k : ℂ)) * (I * z + (k : ℂ))) =
            (-1 : ℂ) ^ n * harmonicPoly n z := by
        rw [harmonicPoly_def,
          show (-1 : ℂ) ^ n = ∏ _k ∈ Finset.Icc 1 n, (-1 : ℂ) by simp,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hI : (I : ℂ) ^ 2 = -1 := I_sq
        ring_nf; rw [hI]; ring
      rw [hprod_eq]; ring
    have hpf := inv_cyclicPoly_eq_sum (2 * n) w hw_ne
    rw [hcyc_w, sum_range_two_mul_add_one_symm n (fun j ↦ (w + (j + 1 : ℕ))⁻¹)] at hpf
    have hmid_arg : w + (n + 1 : ℕ) = I * z := by rw [hw_def]; ring
    have hpair_arg :
        ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
              ((w + ((n - k : ℕ) + 1 : ℕ))⁻¹ + (w + ((n + k : ℕ) + 1 : ℕ))⁻¹) =
          ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
              ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have h1 : w + ((n - k : ℕ) + 1 : ℕ) = I * z - (k : ℂ) := by
        rw [hw_def]; push_cast [Nat.cast_sub hkn]; ring
      have h2 : w + ((n + k : ℕ) + 1 : ℕ) = I * z + (k : ℂ) := by
        rw [hw_def]; push_cast; ring
      rw [h1, h2]
    rw [hmid_arg, hpair_arg] at hpf
    have hIz_ne : I * z ≠ 0 := mul_ne_zero I_ne_zero hz0
    have hsign_sq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hstep := congrArg (fun u : ℂ ↦ (-1 : ℂ) ^ n * (I * z) * u) hpf
    change (-1 : ℂ) ^ n * (I * z) * (((-1 : ℂ) ^ n * (I * z) * harmonicPoly n z)⁻¹) = _ at hstep
    have hlhs : (-1 : ℂ) ^ n * (I * z) * (((-1 : ℂ) ^ n * (I * z) * harmonicPoly n z)⁻¹) =
        (harmonicPoly n z)⁻¹ := by
      rw [mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero n (by norm_num)) hIz_ne), one_mul]
    rw [hlhs] at hstep
    rw [hstep]
    have hcomb :
        (-1 : ℂ) ^ n * (I * z) *
          ((-1 : ℂ) ^ n * (Nat.choose (2 * n) n : ℂ) * (I * z)⁻¹ +
            (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n,
              (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
                ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹)) =
        2 * ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) *
            ((k : ℂ) ^ 2 / (z ^ 2 + (k : ℂ) ^ 2)) := by
      have hstep1 :
          (-1 : ℂ) ^ n * (I * z) *
            ((-1 : ℂ) ^ n * (Nat.choose (2 * n) n : ℂ) * (I * z)⁻¹ +
              (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n,
                (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
                  ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹)) =
          (Nat.choose (2 * n) n : ℂ) +
            (I * z) * ∑ k ∈ Finset.Icc 1 n,
              (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
                ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹) := by
        rw [mul_add]
        have h1 : (-1 : ℂ) ^ n * (I * z) *
            ((-1 : ℂ) ^ n * (Nat.choose (2 * n) n : ℂ) * (I * z)⁻¹) =
            (Nat.choose (2 * n) n : ℂ) := by
          calc _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((I * z) * (I * z)⁻¹) *
                (Nat.choose (2 * n) n : ℂ) := by ring
            _ = (Nat.choose (2 * n) n : ℂ) := by
              rw [hsign_sq, mul_inv_cancel₀ hIz_ne, one_mul, one_mul]
        have h2 : (-1 : ℂ) ^ n * (I * z) *
            ((-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n,
              (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
                ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹)) =
            (I * z) * ∑ k ∈ Finset.Icc 1 n,
              (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
                ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹) := by
          calc _ = ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * ((I * z) * ∑ k ∈ Finset.Icc 1 n,
                (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
                  ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹)) := by ring
            _ = _ := by rw [hsign_sq, one_mul]
        rw [h1, h2]
      rw [hstep1, central_binom_eq_two_mul_sum hn, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hzk : z ^ 2 + (k : ℂ) ^ 2 ≠ 0 := hz k hk
      have hfac : (I * z - (k : ℂ)) * (I * z + (k : ℂ)) = -(z ^ 2 + (k : ℂ) ^ 2) := by
        have hI : (I : ℂ) ^ 2 = -1 := I_sq
        ring_nf; rw [hI]; ring
      have hm1 : I * z - (k : ℂ) ≠ 0 := fun h ↦ by
        rw [h, zero_mul] at hfac; exact hzk (neg_eq_zero.mp hfac.symm)
      have hp1 : I * z + (k : ℂ) ≠ 0 := fun h ↦ by
        rw [h, mul_zero] at hfac; exact hzk (neg_eq_zero.mp hfac.symm)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsignk : (-1 : ℂ) ^ k = -((-1 : ℂ) ^ (k - 1)) := by
        have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
        conv_lhs => rw [hk', pow_succ]
        ring
      have hfrac : (I * z) * ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹) =
          2 * z ^ 2 / (z ^ 2 + (k : ℂ) ^ 2) := by
        have hI : (I : ℂ) ^ 2 = -1 := I_sq
        field_simp [hm1, hp1, hzk]
        ring_nf; rw [hI]; ring
      have h1sub : (2 : ℂ) - 2 * z ^ 2 / (z ^ 2 + (k : ℂ) ^ 2) =
          2 * ((k : ℂ) ^ 2 / (z ^ 2 + (k : ℂ) ^ 2)) := by
        field_simp [hzk]; ring
      calc 2 * ((-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ)) +
            I * z * ((-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
              ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹))
          = (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) *
              (2 - (I * z) * ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹)) := by
            rw [hsignk]; ring
        _ = (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) *
              (2 * ((k : ℂ) ^ 2 / (z ^ 2 + (k : ℂ) ^ 2))) := by
            rw [hfrac, h1sub]
        _ = _ := by ring
    calc (-1 : ℂ) ^ n * (I * z) *
          (((2 * n)! : ℂ)⁻¹ *
            ((-1 : ℂ) ^ n * (Nat.choose (2 * n) n : ℂ) * (I * z)⁻¹ +
              (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n,
                (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
                  ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹)))
        = ((2 * n)! : ℂ)⁻¹ *
            ((-1 : ℂ) ^ n * (I * z) *
              ((-1 : ℂ) ^ n * (Nat.choose (2 * n) n : ℂ) * (I * z)⁻¹ +
                (-1 : ℂ) ^ n * ∑ k ∈ Finset.Icc 1 n,
                  (-1 : ℂ) ^ k * (Nat.choose (2 * n) (n + k) : ℂ) *
                    ((I * z - (k : ℂ))⁻¹ + (I * z + (k : ℂ))⁻¹))) := by
          ring
      _ = ((2 * n)! : ℂ)⁻¹ * (2 * ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) *
              ((k : ℂ) ^ 2 / (z ^ 2 + (k : ℂ) ^ 2))) := by
          rw [hcomb]
      _ = _ := by rw [div_eq_mul_inv]; ring

/-- Real partial-fraction decomposition of $1 / H^*_n(x)$ for $n \ge 1$ and $x \in \mathbb{R}$. -/
theorem inv_harmonicPolyReal_eq_sum {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (harmonicPolyReal n x)⁻¹ =
      (2 : ℝ) / ((2 * n)! : ℝ) *
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) *
            ((k : ℝ) ^ 2 / (x ^ 2 + (k : ℝ) ^ 2)) := by
  have hz : ∀ k ∈ Finset.Icc 1 n, (x : ℂ) ^ 2 + (k : ℂ) ^ 2 ≠ 0 := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hpos : (0 : ℝ) < x ^ 2 + (k : ℝ) ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hC := inv_harmonicPoly_eq_sum hn (x : ℂ) hz
  rw [harmonicPoly_ofReal] at hC
  have hcast :
      (((2 : ℝ) / ((2 * n)! : ℝ) *
          ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℝ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℝ) *
              ((k : ℝ) ^ 2 / (x ^ 2 + (k : ℝ) ^ 2)) : ℝ) : ℂ) =
        (2 : ℂ) / ((2 * n)! : ℂ) *
          ∑ k ∈ Finset.Icc 1 n,
            (-1 : ℂ) ^ (k - 1) * (Nat.choose (2 * n) (n + k) : ℂ) *
              ((k : ℂ) ^ 2 / ((x : ℂ) ^ 2 + (k : ℂ) ^ 2)) := by
    push_cast; rfl
  rw [← ofReal_inv, ← hcast] at hC
  exact ofReal_injective hC

end Papers.arxiv_1302_5033
