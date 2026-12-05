module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dae San Kim and Taekyun Kim, "A Note on Symmetric properties of the multiple q-Euler zeta
functions and higher-order q-Euler polynomials", arXiv:1312.6977v1,
https://arxiv.org/abs/1312.6977v1.
Original paper copyright (c) 2013 Dae San Kim and Taekyun Kim, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1312_6977.QEulerPoly

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Classical $q \to 1$ Limits for Higher-Order $q$-Euler Polynomials and Generating Functions

Formalization of the classical $q \to 1$ limits from Section 1 (line 63) of `arXiv:1312.6977v1`
(`2013-12-25`):

1. **Classical higher-order Euler recurrences and binomial expansion**:
   `higherOrderEulerNumber_zero_order`, `higherOrderEulerNumber_recurrence`, and
   `higherOrderEulerPoly_eq_sum_binomial` derived from `PowerSeries.exp_add_one_mul_eulerPoly_zero`.
2. **Polynomial limits**:
   `tendsto_qEulerNumber_nhdsWithin_ball` and `tendsto_qEulerPoly_nhdsWithin_ball` along
   $\mathcal{N}[\{q \in \mathbb{C} : \lVert q \rVert < 1\}](1)$ (and real specialization
   `tendsto_qEulerPoly_nhdsLT_one` along $\mathcal{N}[<](1)$), showing
   $\lim_{q \to 1} E_{n,q}^{(r)}(x) = E_n^{(r)}(x)$.
3. **Generating-function limit**:
   Uniform factorial bounds `norm_qEulerNumber_div_factorial_le` for $q \in [0, 1)$ and dominated
   convergence yielding
   $\lim_{q \to 1^-} F_q^{(r)}(t, x) = \left(\frac{2}{e^t + 1}\right)^r e^{xt} =
   \sum_{n=0}^\infty E_n^{(r)}(x) \frac{t^n}{n!}$ on $\lVert t \rVert < \log 2$
   (`tendsto_qEulerGenFun_nhdsLT_one`).

## Main declarations

* `Papers.arxiv_1312_6977.higherOrderEulerNumber_zero_order`,
  `Papers.arxiv_1312_6977.higherOrderEulerNumber_recurrence`,
  `Papers.arxiv_1312_6977.higherOrderEulerPoly_eq_sum_binomial`.
* `Papers.arxiv_1312_6977.tendsto_qEulerNumber_nhdsWithin_ball`,
  `Papers.arxiv_1312_6977.tendsto_qEulerPoly_nhdsWithin_ball`,
  `Papers.arxiv_1312_6977.tendsto_qEulerPoly_nhdsLT_one`.
* `Papers.arxiv_1312_6977.norm_qEulerNumber_div_factorial_le`,
  `Papers.arxiv_1312_6977.tendsto_qEulerGenFun_nhdsLT_one`.

## Source correspondence

* `main.tex` (`arXiv:1312.6977v1`, `2013-12-25`), Section 1:
  - Line 63 ($\lim_{q \to 1} F_q^{(r)}(t, x) = (2 / (e^t + 1))^r e^{x t} =
    \sum_{n=0}^\infty E_n^{(r)}(x) t^n / n!$):
    `Papers.arxiv_1312_6977.tendsto_qEulerPoly_nhdsWithin_ball`,
    `Papers.arxiv_1312_6977.tendsto_qEulerPoly_nhdsLT_one`,
    `Papers.arxiv_1312_6977.tendsto_qEulerGenFun_nhdsLT_one`.

## Formalization notes

None (routine local-disk radius $\lVert t \rVert < \log 2$ and real one-sided $q \to 1^-$ filter
conditions are made explicit for the analytic generating-function convergence).
-/

@[expose] public section

namespace Papers.arxiv_1312_6977

open Finset Filter
open scoped Topology BigOperators PowerSeries

/-! ### Classical higher-order Euler recurrences and binomial expansion -/

section ClassicalIdentities

private lemma coeff_eulerPoly_zero_pow (n r : ℕ) :
    (n.factorial : ℂ) * PowerSeries.coeff n ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) =
      higherOrderEulerNumber n r := by
  rw [higherOrderEulerNumber_def, higherOrderEulerPoly_def, higherOrderEulerSeries_def,
    PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one, mul_one]

/-- At order $r = 0$, the classical Euler number satisfies $E_0^{(0)} = 1$ and $E_n^{(0)} = 0$
for $n \ge 1$. -/
@[simp, grind =]
theorem higherOrderEulerNumber_zero_order (n : ℕ) :
    higherOrderEulerNumber n 0 = if n = 0 then 1 else 0 := by
  rw [← coeff_eulerPoly_zero_pow n 0, pow_zero]
  cases n with
  | zero => simp
  | succ n => simp

/-- Classical recurrence relating $E_n^{(r+1)}$ and $E_n^{(r)}$:
$2 E_n^{(r+1)} = 2 E_n^{(r)} - \sum_{l=0}^{n-1} \binom{n}{l} E_l^{(r+1)}$. -/
theorem higherOrderEulerNumber_recurrence (n r : ℕ) :
    2 * higherOrderEulerNumber n (r + 1) =
      2 * higherOrderEulerNumber n r -
        ∑ l ∈ Finset.range n, (Nat.choose n l : ℂ) * higherOrderEulerNumber l (r + 1) := by
  have hps : (PowerSeries.exp ℂ + 1) * (PowerSeries.eulerPoly (0 : ℂ)) ^ (r + 1) =
      2 * (PowerSeries.eulerPoly (0 : ℂ)) ^ r := by
    calc
      (PowerSeries.exp ℂ + 1) * (PowerSeries.eulerPoly (0 : ℂ)) ^ (r + 1)
          = ((PowerSeries.exp ℂ + 1) * PowerSeries.eulerPoly (0 : ℂ)) *
              (PowerSeries.eulerPoly (0 : ℂ)) ^ r := by
            rw [pow_succ', mul_assoc]
      _ = 2 * (PowerSeries.eulerPoly (0 : ℂ)) ^ r := by
            rw [PowerSeries.exp_add_one_mul_eulerPoly_zero ℂ]
  have hcoeff := congrArg (fun p : ℂ⟦X⟧ ↦ (n.factorial : ℂ) * PowerSeries.coeff n p) hps
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ', mul_add, Finset.mul_sum,
    show (2 : ℂ⟦X⟧) * (PowerSeries.eulerPoly (0 : ℂ)) ^ r =
      PowerSeries.C (2 : ℂ) * (PowerSeries.eulerPoly (0 : ℂ)) ^ r by rfl,
    PowerSeries.coeff_C_mul] at hcoeff
  dsimp only at hcoeff
  have hzero_term :
      (n.factorial : ℂ) * (PowerSeries.coeff 0 (PowerSeries.exp ℂ + 1) *
        PowerSeries.coeff (n - 0) ((PowerSeries.eulerPoly (0 : ℂ)) ^ (r + 1))) =
      2 * higherOrderEulerNumber n (r + 1) := by
    have hcoeff0 : PowerSeries.coeff 0 (PowerSeries.exp ℂ + 1) = 2 := by
      simp only [map_add, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
        map_one]
      norm_num
    rw [hcoeff0, Nat.sub_zero, ← mul_assoc, mul_comm (n.factorial : ℂ) 2, mul_assoc,
      coeff_eulerPoly_zero_pow]
  have hhead : (∑ x ∈ Finset.range n, (n.factorial : ℂ) *
      (PowerSeries.coeff (x + 1) (PowerSeries.exp ℂ + 1) *
        PowerSeries.coeff (n - (x + 1)) ((PowerSeries.eulerPoly (0 : ℂ)) ^ (r + 1)))) =
      ∑ l ∈ Finset.range n, (Nat.choose n l : ℂ) * higherOrderEulerNumber l (r + 1) := by
    rw [← Finset.sum_range_reflect (fun k ↦ (n.factorial : ℂ) *
      (PowerSeries.coeff (k + 1) (PowerSeries.exp ℂ + 1) *
        PowerSeries.coeff (n - (k + 1)) ((PowerSeries.eulerPoly (0 : ℂ)) ^ (r + 1)))) n]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_range] at hl
    have h1 : n - 1 - l + 1 = n - l := by omega
    have h2 : n - (n - 1 - l + 1) = l := by omega
    rw [h2, h1]
    have hnl_pos : 0 < n - l := Nat.sub_pos_of_lt hl
    have hcexp : PowerSeries.coeff (n - l) (PowerSeries.exp ℂ + 1) =
        ((n - l).factorial : ℂ)⁻¹ := by
      rw [map_add, PowerSeries.coeff_exp, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ (hnl_pos.ne' h).elim), add_zero,
        map_div₀, map_one, map_natCast, one_div]
    rw [hcexp, ← coeff_eulerPoly_zero_pow l (r + 1)]
    have hfac1 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hfac2 : ((n - l).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
    have hch : (n.factorial : ℂ) =
        (Nat.choose n l : ℂ) * (l.factorial : ℂ) * ((n - l).factorial : ℂ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hl.le).symm
    rw [hch]
    field_simp [hfac1, hfac2]
  have hrhs : (n.factorial : ℂ) * (2 * PowerSeries.coeff n ((PowerSeries.eulerPoly (0 : ℂ)) ^ r)) =
      2 * higherOrderEulerNumber n r := by
    rw [← coeff_eulerPoly_zero_pow n r]; ring
  rw [hhead, hzero_term, hrhs] at hcoeff
  linear_combination hcoeff

/-- Classical binomial expansion $E_n^{(r)}(x) = \sum_{l=0}^n \binom{n}{l} E_l^{(r)} x^{n-l}$. -/
theorem higherOrderEulerPoly_eq_sum_binomial (n r : ℕ) (x : ℂ) :
    higherOrderEulerPoly n r x = ∑ l ∈ Finset.range (n + 1),
      (Nat.choose n l : ℂ) * higherOrderEulerNumber l r * x ^ (n - l) := by
  rw [higherOrderEulerPoly_def, higherOrderEulerSeries_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hl
  have hln : l ≤ n := Nat.lt_succ_iff.mp hl
  dsimp only
  rw [← coeff_eulerPoly_zero_pow l r, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    map_div₀, map_one, map_natCast]
  have hfac1 : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hfac2 : ((n - l).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  have hch : (n.factorial : ℂ) =
      (Nat.choose n l : ℂ) * (l.factorial : ℂ) * ((n - l).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hln).symm
  rw [hch]
  field_simp [hfac1, hfac2]

end ClassicalIdentities

/-! ### Classical $q \to 1$ limits for $q$-Euler numbers and polynomials -/

section PolynomialLimits

/-- Classical limit $\lim_{q \to 1,\, \lVert q \rVert < 1} E_{n,q}^{(r)} = E_n^{(r)}$ for all
$n, r \in \mathbb{N}$. -/
theorem tendsto_qEulerNumber_nhdsWithin_ball (n r : ℕ) :
    Tendsto (fun q : ℂ ↦ qEulerNumber n r q)
      (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ)) (𝓝 (higherOrderEulerNumber n r)) := by
  induction r generalizing n with
  | zero =>
    simp only [qEulerNumber_zero_order, higherOrderEulerNumber_zero_order]
    exact tendsto_const_nhds
  | succ r ihr =>
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have h2q : Tendsto (fun q : ℂ ↦ QCalculus.qNumber q 2)
          (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ)) (𝓝 (2 : ℂ)) := by
        have hsub : 𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ) ≤ 𝓝[≠] (1 : ℂ) :=
          nhdsWithin_mono (1 : ℂ) fun q hq h1 ↦ by
            change ‖q‖ < 1 at hq
            rw [h1, norm_one] at hq
            exact lt_irrefl 1 hq
        exact (tendsto_qNumber_nhdsNE_one 2).mono_left hsub
      have hden : Tendsto (fun q : ℂ ↦ (1 : ℂ) + q ^ (n + 1))
          (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ)) (𝓝 (2 : ℂ)) := by
        have hpow : Tendsto (fun q : ℂ ↦ (1 : ℂ) + q ^ (n + 1)) (𝓝 (1 : ℂ))
            (𝓝 ((1 : ℂ) + (1 : ℂ) ^ (n + 1))) :=
          tendsto_const_nhds.add (continuous_pow (n + 1)).continuousAt.tendsto
        rw [one_pow, one_add_one_eq_two] at hpow
        exact hpow.mono_left nhdsWithin_le_nhds
      have hsum : Tendsto (fun q : ℂ ↦
          ∑ l ∈ Finset.range n, (Nat.choose n l : ℂ) * q ^ (l + 1) * qEulerNumber l (r + 1) q)
          (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ))
          (𝓝 (∑ l ∈ Finset.range n,
            (Nat.choose n l : ℂ) * higherOrderEulerNumber l (r + 1))) := by
        refine tendsto_finsetSum (Finset.range n) fun l hl ↦ ?_
        have hln : l < n := Finset.mem_range.mp hl
        have hql : Tendsto (fun q : ℂ ↦ q ^ (l + 1)) (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ))
            (𝓝 (1 : ℂ)) := by
          have hp := ((continuous_pow (l + 1)).continuousAt (x := (1 : ℂ))).tendsto
          rw [one_pow] at hp
          exact hp.mono_left nhdsWithin_le_nhds
        have hmul := ((tendsto_const_nhds (x := (Nat.choose n l : ℂ))).mul hql).mul (ihn l hln)
        simpa only [mul_one] using hmul
      have hnum : Tendsto (fun q : ℂ ↦
          QCalculus.qNumber q 2 * qEulerNumber n r q -
            ∑ l ∈ Finset.range n,
              (Nat.choose n l : ℂ) * q ^ (l + 1) * qEulerNumber l (r + 1) q)
          (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ))
          (𝓝 (2 * higherOrderEulerNumber n r -
            ∑ l ∈ Finset.range n, (Nat.choose n l : ℂ) * higherOrderEulerNumber l (r + 1))) :=
        (h2q.mul (ihr n)).sub hsum
      have hdiv := hnum.div hden (by norm_num : (2 : ℂ) ≠ 0)
      rw [← higherOrderEulerNumber_recurrence n r,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      change ‖q‖ < 1 at hq
      have hne0 : (1 : ℂ) + q ^ (n + 1) ≠ 0 := by
        intro h0
        have hqn : q ^ (n + 1) = -1 := eq_neg_of_add_eq_zero_right h0
        have hnorm : ‖q ^ (n + 1)‖ = 1 := by rw [hqn, norm_neg, norm_one]
        rw [norm_pow] at hnorm
        have hlt : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
        linarith
      exact (eq_div_of_mul_eq hne0 (by
        rw [mul_comm, qEulerNumber_recurrence n r hq])).symm

/-- Classical limit $\lim_{q \to 1,\, \lVert q \rVert < 1} E_{n,q}^{(r)}(x) = E_n^{(r)}(x)$ for
all $n, r \in \mathbb{N}$ and $x \in \mathbb{C}$. -/
theorem tendsto_qEulerPoly_nhdsWithin_ball (n r : ℕ) (x : ℂ) :
    Tendsto (fun q : ℂ ↦ qEulerPoly n r q x)
      (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ)) (𝓝 (higherOrderEulerPoly n r x)) := by
  have hsub : 𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ) ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono (1 : ℂ) fun q hq h1 ↦ by
      change ‖q‖ < 1 at hq
      rw [h1, norm_one] at hq
      exact lt_irrefl 1 hq
  have hsum : Tendsto (fun q : ℂ ↦ ∑ l ∈ Finset.range (n + 1),
      (Nat.choose n l : ℂ) * q ^ ((l : ℂ) * x) * qEulerNumber l r q *
        (QCalculus.qNumber q x) ^ (n - l))
      (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ))
      (𝓝 (∑ l ∈ Finset.range (n + 1),
        (Nat.choose n l : ℂ) * higherOrderEulerNumber l r * x ^ (n - l))) := by
    refine tendsto_finsetSum (Finset.range (n + 1)) fun l _ ↦ ?_
    have hqpow : Tendsto (fun q : ℂ ↦ q ^ ((l : ℂ) * x))
        (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ)) (𝓝 (1 : ℂ)) := by
      have hc := (Complex.hasStrictDerivAt_cpow_const
        (c := (l : ℂ) * x) Complex.one_mem_slitPlane).hasDerivAt.continuousAt.tendsto
      rw [Complex.one_cpow] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hqx : Tendsto (fun q : ℂ ↦ (QCalculus.qNumber q x) ^ (n - l))
        (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ)) (𝓝 (x ^ (n - l))) :=
      ((tendsto_qNumber_nhdsNE_one x).mono_left hsub).pow (n - l)
    have hterm := (((tendsto_const_nhds (x := (Nat.choose n l : ℂ))).mul hqpow).mul
      (tendsto_qEulerNumber_nhdsWithin_ball l r)).mul hqx
    simpa only [mul_one] using hterm
  rw [← higherOrderEulerPoly_eq_sum_binomial n r x] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  change ‖q‖ < 1 at hq
  exact (qEulerPoly_eq_sum_binomial n r hq x).symm

/-- Real one-sided classical limit $\lim_{q \to 1^-} E_{n,q}^{(r)}(x) = E_n^{(r)}(x)$ for all
$n, r \in \mathbb{N}$ and $x \in \mathbb{C}$. -/
theorem tendsto_qEulerPoly_nhdsLT_one (n r : ℕ) (x : ℂ) :
    Tendsto (fun q : ℝ ↦ qEulerPoly n r (q : ℂ) x)
      (𝓝[<] (1 : ℝ)) (𝓝 (higherOrderEulerPoly n r x)) := by
  have hmap : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[{q : ℂ | ‖q‖ < 1}] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    rw [Complex.norm_of_nonneg hq.1.le]
    exact hq.2
  exact (tendsto_qEulerPoly_nhdsWithin_ball n r x).comp hmap

end PolynomialLimits

/-! ### Uniform factorial bounds and generating-function $q \to 1^-$ limit (line 63) -/

section GeneratingLimit

private lemma sum_range_succ_pow_div_factorial_le_exp_sub_one {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    ∑ k ∈ Finset.range n, u ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp u - 1 := by
  have hs : Summable fun k : ℕ ↦ u ^ k / (k.factorial : ℝ) := Real.summable_pow_div_factorial u
  have hexp : Real.exp u = ∑' k : ℕ, u ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hle : ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ) ≤ Real.exp u := by
    rw [hexp]
    exact hs.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ by positivity
  rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hle
  linarith

/-- Uniform factorial growth bound on `qEulerNumber n r (q : ℂ)` for real $q \in [0, 1)$:
for any $u \in (0, \log 2)$,
$\frac{\lVert E_{n,q}^{(r)} \rVert}{n!} \le \left(\frac{2}{2 - e^u}\right)^r u^{-n}$. -/
theorem norm_qEulerNumber_div_factorial_le (r : ℕ) {u : ℝ} (hu_pos : 0 < u)
    (hu_lt : u < Real.log 2) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ‖qEulerNumber n r (q : ℂ)‖ / (n.factorial : ℝ) ≤
      (2 / (2 - Real.exp u)) ^ r * (u⁻¹) ^ n := by
  have hexp_lt : Real.exp u < 2 := by
    calc
      Real.exp u < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hu_lt
      _ = 2 := Real.exp_log (by norm_num)
  have hdelta_pos : 0 < 2 - Real.exp u := sub_pos.mpr hexp_lt
  have hC_pos : 0 < 2 / (2 - Real.exp u) := div_pos (by norm_num) hdelta_pos
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0]; exact hq1
  induction r generalizing n with
  | zero =>
    rw [qEulerNumber_zero_order, pow_zero, one_mul]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_ne_zero, ↓reduceIte, norm_zero, zero_div]; positivity
  | succ r ihr =>
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hrec := congrArg norm (qEulerNumber_recurrence n r hq_norm)
      have hden_ge1 : (1 : ℝ) ≤ ‖(1 : ℂ) + (q : ℂ) ^ (n + 1)‖ := by
        have hc : (1 : ℂ) + (q : ℂ) ^ (n + 1) = (((1 + q ^ (n + 1) : ℝ)) : ℂ) := by
          push_cast; rfl
        rw [hc, Complex.norm_of_nonneg (by positivity)]
        linarith [pow_nonneg hq0 (n + 1)]
      have h2q_le2 : ‖QCalculus.qNumber (q : ℂ) 2‖ ≤ 2 := by
        have hq1_ne : (q : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr hq1.ne
        have h2q_eq : QCalculus.qNumber (q : ℂ) 2 = (((1 + q : ℝ)) : ℂ) := by
          rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, QCalculus.qNumber_natCast hq1_ne 2,
            QAnalogue.qInt_succ', QAnalogue.qInt_one_right]
          push_cast; ring
        rw [h2q_eq, Complex.norm_of_nonneg (by positivity)]
        linarith
      have hrhs_le : ‖qEulerNumber n (r + 1) (q : ℂ)‖ ≤
          2 * ‖qEulerNumber n r (q : ℂ)‖ +
            ∑ l ∈ Finset.range n, (Nat.choose n l : ℝ) * ‖qEulerNumber l (r + 1) (q : ℂ)‖ := by
        calc
          ‖qEulerNumber n (r + 1) (q : ℂ)‖
              = 1 * ‖qEulerNumber n (r + 1) (q : ℂ)‖ := (one_mul _).symm
          _ ≤ ‖(1 : ℂ) + (q : ℂ) ^ (n + 1)‖ * ‖qEulerNumber n (r + 1) (q : ℂ)‖ :=
              mul_le_mul_of_nonneg_right hden_ge1 (norm_nonneg _)
          _ = ‖QCalculus.qNumber (q : ℂ) 2 * qEulerNumber n r (q : ℂ) -
                ∑ l ∈ Finset.range n,
                  (Nat.choose n l : ℂ) * (q : ℂ) ^ (l + 1) * qEulerNumber l (r + 1) (q : ℂ)‖ := by
              rw [← norm_mul, hrec]
          _ ≤ ‖QCalculus.qNumber (q : ℂ) 2 * qEulerNumber n r (q : ℂ)‖ +
                ‖∑ l ∈ Finset.range n,
                  (Nat.choose n l : ℂ) * (q : ℂ) ^ (l + 1) * qEulerNumber l (r + 1) (q : ℂ)‖ :=
              norm_sub_le _ _
          _ ≤ 2 * ‖qEulerNumber n r (q : ℂ)‖ +
                ∑ l ∈ Finset.range n,
                  (Nat.choose n l : ℝ) * ‖qEulerNumber l (r + 1) (q : ℂ)‖ := by
              refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
              · rw [norm_mul]
                exact mul_le_mul_of_nonneg_right h2q_le2 (norm_nonneg _)
              · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow,
                  Complex.norm_of_nonneg hq0]
                have hql1 : q ^ (l + 1) ≤ 1 := pow_le_one₀ hq0 hq1.le
                calc
                  (Nat.choose n l : ℝ) * q ^ (l + 1) * ‖qEulerNumber l (r + 1) (q : ℂ)‖
                      ≤ (Nat.choose n l : ℝ) * 1 * ‖qEulerNumber l (r + 1) (q : ℂ)‖ := by gcongr
                  _ = (Nat.choose n l : ℝ) * ‖qEulerNumber l (r + 1) (q : ℂ)‖ := by rw [mul_one]
      have hdiv_le : ‖qEulerNumber n (r + 1) (q : ℂ)‖ / (n.factorial : ℝ) ≤
          2 * (‖qEulerNumber n r (q : ℂ)‖ / (n.factorial : ℝ)) +
            ∑ l ∈ Finset.range n,
              (‖qEulerNumber l (r + 1) (q : ℂ)‖ / (l.factorial : ℝ)) /
                ((n - l).factorial : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        calc
          ‖qEulerNumber n (r + 1) (q : ℂ)‖
              ≤ 2 * ‖qEulerNumber n r (q : ℂ)‖ +
                  ∑ l ∈ Finset.range n,
                    (Nat.choose n l : ℝ) * ‖qEulerNumber l (r + 1) (q : ℂ)‖ := hrhs_le
          _ = (2 * (‖qEulerNumber n r (q : ℂ)‖ / (n.factorial : ℝ)) +
                ∑ l ∈ Finset.range n,
                  (‖qEulerNumber l (r + 1) (q : ℂ)‖ / (l.factorial : ℝ)) /
                    ((n - l).factorial : ℝ)) * (n.factorial : ℝ) := by
              rw [add_mul, Finset.sum_mul]
              congr 1
              · have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
                field_simp [hfac]
              · refine Finset.sum_congr rfl fun l hl ↦ ?_
                have hln : l ≤ n := (Finset.mem_range.mp hl).le
                have hch : (n.factorial : ℝ) =
                    (Nat.choose n l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) := by
                  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hln).symm
                have hfac1 : (l.factorial : ℝ) ≠ 0 := by positivity
                have hfac2 : ((n - l).factorial : ℝ) ≠ 0 := by positivity
                rw [hch]
                field_simp [hfac1, hfac2]
      have hterm1 : 2 * (‖qEulerNumber n r (q : ℂ)‖ / (n.factorial : ℝ)) ≤
          2 * ((2 / (2 - Real.exp u)) ^ r * (u⁻¹) ^ n) :=
        mul_le_mul_of_nonneg_left (ihr n) (by norm_num)
      have hterm2 : (∑ l ∈ Finset.range n,
          (‖qEulerNumber l (r + 1) (q : ℂ)‖ / (l.factorial : ℝ)) / ((n - l).factorial : ℝ)) ≤
          (2 / (2 - Real.exp u)) ^ (r + 1) * (u⁻¹) ^ n * (Real.exp u - 1) := by
        calc
          (∑ l ∈ Finset.range n,
              (‖qEulerNumber l (r + 1) (q : ℂ)‖ / (l.factorial : ℝ)) / ((n - l).factorial : ℝ))
              ≤ ∑ l ∈ Finset.range n,
                  ((2 / (2 - Real.exp u)) ^ (r + 1) * (u⁻¹) ^ l) / ((n - l).factorial : ℝ) := by
                refine Finset.sum_le_sum fun l hl ↦ ?_
                exact div_le_div_of_nonneg_right (ihn l (Finset.mem_range.mp hl)) (by positivity)
          _ = (2 / (2 - Real.exp u)) ^ (r + 1) * (u⁻¹) ^ n *
                ∑ l ∈ Finset.range n, u ^ (n - l) / ((n - l).factorial : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              have hln : l ≤ n := (Finset.mem_range.mp hl).le
              have hpow : (u⁻¹) ^ n * u ^ (n - l) = (u⁻¹) ^ l := by
                nth_rw 1 [← Nat.add_sub_of_le hln]
                rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hu_pos.ne', one_pow, mul_one]
              calc
                (2 / (2 - Real.exp u)) ^ (r + 1) * (u⁻¹) ^ l / ((n - l).factorial : ℝ)
                    = (2 / (2 - Real.exp u)) ^ (r + 1) * ((u⁻¹) ^ n * u ^ (n - l)) /
                        ((n - l).factorial : ℝ) := by rw [hpow]
                _ = (2 / (2 - Real.exp u)) ^ (r + 1) * (u⁻¹) ^ n *
                      (u ^ (n - l) / ((n - l).factorial : ℝ)) := by ring
          _ ≤ (2 / (2 - Real.exp u)) ^ (r + 1) * (u⁻¹) ^ n * (Real.exp u - 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hrefl : (∑ l ∈ Finset.range n, u ^ (n - l) / ((n - l).factorial : ℝ)) =
                  ∑ k ∈ Finset.range n, u ^ (k + 1) / ((k + 1).factorial : ℝ) := by
                rw [← Finset.sum_range_reflect
                  (fun k ↦ u ^ (k + 1) / ((k + 1).factorial : ℝ)) n]
                refine Finset.sum_congr rfl fun l hl ↦ ?_
                rw [Finset.mem_range] at hl
                rw [show n - 1 - l + 1 = n - l by omega]
              rw [hrefl]
              exact sum_range_succ_pow_div_factorial_le_exp_sub_one hu_pos.le n
      have hcomb : 2 * ((2 / (2 - Real.exp u)) ^ r * (u⁻¹) ^ n) +
          (2 / (2 - Real.exp u)) ^ (r + 1) * (u⁻¹) ^ n * (Real.exp u - 1) =
          (2 / (2 - Real.exp u)) ^ (r + 1) * (u⁻¹) ^ n := by
        rw [pow_succ']
        have h1 : 2 + (2 / (2 - Real.exp u)) * (Real.exp u - 1) = 2 / (2 - Real.exp u) := by
          field_simp [hdelta_pos.ne']; ring
        calc
          2 * ((2 / (2 - Real.exp u)) ^ r * (u⁻¹) ^ n) +
              (2 / (2 - Real.exp u)) * (2 / (2 - Real.exp u)) ^ r * (u⁻¹) ^ n *
                (Real.exp u - 1)
              = (2 + (2 / (2 - Real.exp u)) * (Real.exp u - 1)) *
                  ((2 / (2 - Real.exp u)) ^ r * (u⁻¹) ^ n) := by ring
          _ = (2 / (2 - Real.exp u)) * ((2 / (2 - Real.exp u)) ^ r * (u⁻¹) ^ n) := by rw [h1]
          _ = (2 / (2 - Real.exp u)) * (2 / (2 - Real.exp u)) ^ r * (u⁻¹) ^ n := by ring
      linarith

/-- Classical generating-function limit: for all $r \in \mathbb{N}$,
$x \in \mathbb{C}$, and $\lVert t \rVert < \log 2$,
$\lim_{q \to 1^-} F_q^{(r)}(t, x) = \left(\frac{2}{e^t + 1}\right)^r e^{x t}$. -/
theorem tendsto_qEulerGenFun_nhdsLT_one (r : ℕ) (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.log 2) :
    Tendsto (fun q : ℝ ↦ qEulerGenFun r (q : ℂ) t x)
      (𝓝[<] (1 : ℝ)) (𝓝 ((2 / (Complex.exp t + 1)) ^ r * Complex.exp (x * t))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u : ℝ := (‖t‖ + Real.log 2) / 2
  have hu_pos : 0 < u := by dsimp only [u]; linarith [norm_nonneg t]
  have htu : ‖t‖ < u := by dsimp only [u]; linarith
  have hu_lt : u < Real.log 2 := by dsimp only [u]; linarith
  have hlog2_lt_pi : Real.log 2 < Real.pi := by
    have h2_lt_exp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hlog2_lt_one : Real.log 2 < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2_lt_exp
    linarith [Real.pi_gt_three]
  have ht_pi : ‖t‖ < Real.pi := ht.trans hlog2_lt_pi
  let a : ℝ := (1 + ‖t‖ / u) / 2
  have htu_lt_one : ‖t‖ / u < 1 := (div_lt_one hu_pos).mpr htu
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_lt_one : a < 1 := by dsimp only [a]; linarith
  let ε : ℝ := if t = 0 then 1 else (a * u / ‖t‖) - 1
  have hε_pos : 0 < ε := by
    by_cases ht0 : t = 0
    · simp [ε, ht0]
    · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      have hgt : 1 < a * u / ‖t‖ := by
        rw [one_lt_div ht_pos]
        dsimp only [a]
        have hlt : ‖t‖ < (1 + ‖t‖ / u) / 2 * u := by
          have : (1 + ‖t‖ / u) / 2 * u = (u + ‖t‖) / 2 := by field_simp [hu_pos.ne']
          rw [this]; linarith
        exact hlt
      simp only [ε, ht0, ↓reduceIte]; linarith
  have h1ε_bound : (1 + ε) * ‖t‖ ≤ a * u := by
    by_cases ht0 : t = 0
    · simp only [ht0, norm_zero, mul_zero]; positivity
    · simp only [ε, ht0, ↓reduceIte]
      have htn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht0
      field_simp [htn]; linarith
  let C : ℝ := (2 / (2 - Real.exp u)) ^ r
  have hC_pos : 0 < C := by
    have hexp_lt : Real.exp u < 2 := by
      calc Real.exp u < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hu_lt
        _ = 2 := Real.exp_log (by norm_num)
    have hdelta : 0 < 2 - Real.exp u := sub_pos.mpr hexp_lt
    dsimp only [C]; positivity
  let M : ℝ := (‖x‖ + 1) * ‖t‖
  let b : ℕ → ℝ := fun n ↦
    C * ∑ l ∈ Finset.range (n + 1), a ^ l * (M ^ (n - l) / ((n - l).factorial : ℝ))
  have hb_sum : Summable b := by
    have hs1 : Summable fun l : ℕ ↦ ‖a ^ l‖ :=
      summable_norm_iff.mpr (summable_geometric_of_lt_one ha_pos.le ha_lt_one)
    have hs2 : Summable fun m : ℕ ↦ ‖M ^ m / (m.factorial : ℝ)‖ :=
      summable_norm_iff.mpr (Real.summable_pow_div_factorial M)
    have hanti := (summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2).mul_left C
    refine hanti.congr fun n ↦ ?_
    dsimp only [b]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Real.norm_of_nonneg]
    refine Finset.sum_nonneg fun l _ ↦ ?_; positivity
  have hqpow_ev : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), ‖(q : ℂ) ^ x‖ ≤ 1 + ε := by
    have hcont : ContinuousAt (fun z : ℂ ↦ z ^ x) 1 :=
      (Complex.hasStrictDerivAt_cpow_const Complex.one_mem_slitPlane).hasDerivAt.continuousAt
    have htend : Tendsto (fun q : ℝ ↦ ‖(q : ℂ) ^ x‖) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun q : ℝ ↦ (q : ℂ) ^ x) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
        simpa only [Function.comp_def, Complex.one_cpow] using
          hcont.tendsto.comp ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
      simpa only [norm_one] using h0.norm
    filter_upwards [htend.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with q hq
    exact hq.le
  have hqx_ev : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), ‖QCalculus.qNumber (q : ℂ) x‖ ≤ ‖x‖ + 1 := by
    have hmap : Tendsto (fun q : ℝ ↦ (q : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with q hq; exact Complex.ofReal_ne_one.mpr hq.ne)
    have htend : Tendsto (fun q : ℝ ↦ ‖QCalculus.qNumber (q : ℂ) x‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖x‖) :=
      ((tendsto_qNumber_nhdsNE_one x).comp hmap).norm
    filter_upwards [htend.eventually (gt_mem_nhds (by linarith : ‖x‖ < ‖x‖ + 1))] with q hq
    exact hq.le
  have hdom : ∀ᶠ q : ℝ in 𝓝[<] (1 : ℝ), ∀ n : ℕ,
      ‖qEulerPoly n r (q : ℂ) x * t ^ n / (n.factorial : ℂ)‖ ≤ b n := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hqpow_ev, hqx_ev] with q hq hqpow hqx n
    have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq.1.le]; exact hq.2
    rw [qEulerPoly_eq_sum_binomial n r hq_norm x, Finset.sum_mul, Finset.sum_div]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [b]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hch : (n.factorial : ℝ) =
        (Nat.choose n l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hln).symm
    have hqpow_l : ‖(q : ℂ) ^ ((l : ℂ) * x)‖ ≤ (1 + ε) ^ l := by
      have hmul : (q : ℂ) ^ ((l : ℂ) * x) = ((q : ℂ) ^ x) ^ l := by
        rw [mul_comm, Complex.cpow_mul_nat]
      rw [hmul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hqpow l
    have hqx_l : ‖QCalculus.qNumber (q : ℂ) x ^ (n - l)‖ ≤ (‖x‖ + 1) ^ (n - l) := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hqx (n - l)
    have ht_split : ‖t ^ n‖ = ‖t‖ ^ l * ‖t‖ ^ (n - l) := by
      rw [norm_pow]
      nth_rw 1 [← Nat.add_sub_of_le hln]
      rw [pow_add]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast, ht_split, hch]
    have hfac_l : (l.factorial : ℝ) ≠ 0 := by positivity
    have hfac_nl : ((n - l).factorial : ℝ) ≠ 0 := by positivity
    have hchoose_pos : (Nat.choose n l : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hln).ne'
    have hsplit :
        (Nat.choose n l : ℝ) * ‖(q : ℂ) ^ ((l : ℂ) * x)‖ * ‖qEulerNumber l r (q : ℂ)‖ *
            ‖QCalculus.qNumber (q : ℂ) x ^ (n - l)‖ * (‖t‖ ^ l * ‖t‖ ^ (n - l)) /
            ((Nat.choose n l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ)) =
          (‖(q : ℂ) ^ ((l : ℂ) * x)‖ * (‖qEulerNumber l r (q : ℂ)‖ / (l.factorial : ℝ)) *
            ‖t‖ ^ l) *
            ((‖QCalculus.qNumber (q : ℂ) x ^ (n - l)‖ * ‖t‖ ^ (n - l)) /
              ((n - l).factorial : ℝ)) := by
      field_simp [hchoose_pos, hfac_l, hfac_nl]
    rw [hsplit]
    have hleft_le : ‖(q : ℂ) ^ ((l : ℂ) * x)‖ *
        (‖qEulerNumber l r (q : ℂ)‖ / (l.factorial : ℝ)) * ‖t‖ ^ l ≤ C * a ^ l := by
      calc
        ‖(q : ℂ) ^ ((l : ℂ) * x)‖ * (‖qEulerNumber l r (q : ℂ)‖ / (l.factorial : ℝ)) *
            ‖t‖ ^ l
            ≤ (1 + ε) ^ l * (C * (u⁻¹) ^ l) * ‖t‖ ^ l := by
              gcongr
              exact norm_qEulerNumber_div_factorial_le r hu_pos hu_lt hq.1.le hq.2 l
        _ = C * ((1 + ε) * ‖t‖ * u⁻¹) ^ l := by rw [mul_pow, mul_pow]; ring
        _ ≤ C * a ^ l := by
              gcongr
              calc
                (1 + ε) * ‖t‖ * u⁻¹ ≤ (a * u) * u⁻¹ := by gcongr
                _ = a := by field_simp [hu_pos.ne']
    have hright_le :
        (‖QCalculus.qNumber (q : ℂ) x ^ (n - l)‖ * ‖t‖ ^ (n - l)) / ((n - l).factorial : ℝ) ≤
          M ^ (n - l) / ((n - l).factorial : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        ‖QCalculus.qNumber (q : ℂ) x ^ (n - l)‖ * ‖t‖ ^ (n - l)
            ≤ (‖x‖ + 1) ^ (n - l) * ‖t‖ ^ (n - l) := by gcongr
        _ = M ^ (n - l) := by dsimp only [M]; rw [mul_pow]
    calc
      (‖(q : ℂ) ^ ((l : ℂ) * x)‖ * (‖qEulerNumber l r (q : ℂ)‖ / (l.factorial : ℝ)) *
          ‖t‖ ^ l) *
          ((‖QCalculus.qNumber (q : ℂ) x ^ (n - l)‖ * ‖t‖ ^ (n - l)) /
            ((n - l).factorial : ℝ))
          ≤ (C * a ^ l) * (M ^ (n - l) / ((n - l).factorial : ℝ)) :=
            mul_le_mul hleft_le hright_le (by positivity) (by positivity)
      _ = C * (a ^ l * (M ^ (n - l) / ((n - l).factorial : ℝ))) := by ring
  have hterm_tend : ∀ n : ℕ,
      Tendsto (fun q : ℝ ↦ qEulerPoly n r (q : ℂ) x * t ^ n / (n.factorial : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 (higherOrderEulerPoly n r x * t ^ n / (n.factorial : ℂ))) :=
    fun n ↦ ((tendsto_qEulerPoly_nhdsLT_one n r x).mul_const (t ^ n)).div_const _
  have htsum_tend :
      Tendsto (fun q : ℝ ↦ ∑' n : ℕ, qEulerPoly n r (q : ℂ) x * t ^ n / (n.factorial : ℂ))
        (𝓝[<] (1 : ℝ))
        (𝓝 (∑' n : ℕ, higherOrderEulerPoly n r x * t ^ n / (n.factorial : ℂ))) :=
    tendsto_tsum_of_dominated_convergence hb_sum hterm_tend hdom
  rw [(hasSum_higherOrderEulerPoly r x ht_pi).tsum_eq] at htsum_tend
  refine htsum_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq.1.le]; exact hq.2
  exact (hasSum_qEulerGenFun r hq_norm t x).tsum_eq

end GeneratingLimit

end Papers.arxiv_1312_6977
