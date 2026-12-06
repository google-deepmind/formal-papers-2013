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

public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import Papers.arxiv_1310_4637.Defs

/-!
# Higher-Order Daehee Numbers and Polynomials of the First Kind

This module formalizes the generating-function identities, Stirling and Bernoulli expansions,
multinomial formulas, Nörlund–Carlitz evaluations, and Stirling inversion relations for
higher-order Daehee numbers $D_n^{(k)}$ and polynomials $D_n^{(k)}(x)$ of the first kind from
Section 1 and Section 2 of Dae San Kim and Taekyun Kim, *Higher-Order Daehee numbers and
polynomials* (`arXiv:1310.4637v1`).

All identities are proved both on $\mathbb{C}_p$ directly for the $k$-fold Volkenborn integral
objects `PadicInt.daeheeNumber` and `PadicInt.daeheePoly` and over $\mathbb{Q}$ / $\mathbb{Q}[X]$
for the canonical rational higher-order Daehee numbers `higherOrderDaehee` and polynomials
`Polynomial.higherOrderDaehee`, together with the $p$-independence bridge identifying the
Volkenborn integrals on $\mathbb{C}_p$ with rational polynomial evaluations for every prime $p$.

## Main declarations

- **$p$-adic Bernoulli generating kernel and analytic generating series**:
  - `Padic.bernoulliGenKernel`, `Padic.bernoulliGenKernel_def`, `Padic.bernoulliGenKernel_zero`,
    `Padic.bernoulliGenKernel_of_ne_zero`: removable-singularity $p$-adic kernel
    $\frac{t}{\exp(t) - 1}$ on $\mathbb{C}_p$.
  - `PadicInt.hasSum_higherOrderBernoulliPoly_gen`, `PadicInt.hasSum_higherOrderBernoulli_gen`:
    convergent $p$-adic exponential generating series of higher-order Bernoulli polynomials and
    numbers on $\mathbb{C}_p$.
  - `Padic.degLog_one_exp_sub_one`, `Padic.daeheeGenKernel_exp_sub_one`: $p$-adic analytic
    inversion $\log(1 + (\exp(t) - 1)) = t$ and kernel substitution on $|t|_p < p^{-1/(p-1)}$.
- **Direct Volkenborn Stirling–Bernoulli expansions on $\mathbb{C}_p$**:
  - `PadicInt.daeheePoly_eq_sum_signedStirlingFirst_higherOrderBernoulli`,
    `PadicInt.daeheeNumber_eq_sum_signedStirlingFirst_higherOrderBernoulli`: expansion of
    $D_n^{(k)}(x)$ and $D_n^{(k)}$ in signed Stirling numbers of the first kind and higher-order
    Bernoulli polynomials/numbers via $k$-fold Volkenborn power moments.
- **Rational higher-order Daehee numbers, polynomials, formal EGFs, and $p$-independence**:
  - `higherOrderDaehee`, `Polynomial.higherOrderDaehee`, `PowerSeries.higherOrderDaehee`,
    `PowerSeries.higherOrderDaeheePoly`: rational numbers $D_n^{(k)} \in \mathbb{Q}$, polynomials
    $D_n^{(k)}(X) \in \mathbb{Q}[X]$, and formal exponential generating series over commutative
    $\mathbb{Q}$-algebras.
  - `PowerSeries.higherOrderDaehee_eq_logOverX_pow`,
    `PowerSeries.higherOrderDaeheePoly_eq_logOverX_pow_mul_binomialSeries`,
    `PowerSeries.subst_higherOrderDaehee_exp_sub_one`,
    `PowerSeries.subst_higherOrderDaeheePoly_exp_sub_one`: formal logarithmic-binomial generating
    factorizations and compositional inversions along $\exp(X) - 1$.
  - `Polynomial.higherOrderDaehee_eq_sum_signedStirlingFirst_higherOrderBernoulli`,
    `higherOrderDaehee_eq_sum_signedStirlingFirst_higherOrderBernoulli`,
    `PadicInt.daeheePoly_eq_aeval`, `PadicInt.daeheeNumber_eq_algebraMap`: rational Stirling
    expansions and $p$-independence bridges on $\mathbb{C}_p$.
- **Closed forms, multinomial formulas, Nörlund–Carlitz shifts, and Stirling inversions**:
  - `PadicInt.daeheeNumber_eq_signedStirlingFirst_div_choose`,
    `higherOrderDaehee_eq_signedStirlingFirst_div_choose`: ratio formula
    $D_n^{(k)} = S_1(n + k, k) / \binom{n + k}{k}$.
  - `PadicInt.daeheeNumber_eq_higherOrderBernoulli_eval_one`,
    `PadicInt.daeheeNumber_corollary_two`, `higherOrderDaehee_eq_higherOrderBernoulli_eval_one`:
    evaluation $D_n^{(k)} = B_n^{(n + k + 1)}(1)$.
  - `PadicInt.daeheeNumber_eq_sum_multinomial`, `PadicInt.daeheeNumber_theorem_three`,
    `higherOrderDaehee_eq_sum_multinomial`: multinomial expansion in order-$1$ Daehee numbers.
  - `PadicInt.higherOrderBernoulli_eq_sum_daeheeNumber_stirlingSecond`,
    `higherOrderBernoulli_eq_sum_higherOrderDaehee_stirlingSecond`: Stirling second-kind inversion
    for $B_m^{(k)}$.
  - `PadicInt.daeheePoly_eq_higherOrderBernoulli_add_one`,
    `PadicInt.daeheePoly_eq_sum_higherOrderBernoulli_add_one_pow`,
    `Polynomial.higherOrderDaehee_eq_higherOrderBernoulli_comp_X_add_one`: Nörlund–Carlitz
    polynomial identity $D_n^{(k)}(x) = B_n^{(n + k + 1)}(x + 1)$ and binomial expansion.
  - `PadicInt.higherOrderBernoulli_aeval_eq_sum_stirlingSecond_daeheePoly`,
    `Polynomial.higherOrderBernoulli_eq_sum_stirlingSecond_higherOrderDaehee`: Stirling second-kind
    inversion for $B_m^{(k)}(x)$.

## Source correspondence

Source: Dae San Kim and Taekyun Kim, *Higher-Order Daehee numbers and polynomials*,
`arXiv:1310.4637v1` (all declarations below live in `namespace Papers.arxiv_1310_4637`):
- Equation (1) (`eq:1`, `main.tex:52-54`): `Padic.bernoulliGenKernel`,
  `Padic.bernoulliGenKernel_def`, `Padic.bernoulliGenKernel_zero`,
  `Padic.bernoulliGenKernel_of_ne_zero`, `PadicInt.hasSum_higherOrderBernoulliPoly_gen`,
  `PadicInt.hasSum_higherOrderBernoulli_gen`.
- Equation (11) (`eq:11`, `main.tex:148-152`) and Theorem 1 (`main.tex:157-163`):
  `PadicInt.hasSum_signedStirlingFirst_div_choose_gen`,
  `higherOrderDaehee_eq_signedStirlingFirst_div_choose`,
  `PadicInt.daeheeNumber_eq_signedStirlingFirst_div_choose`.
- Equation (12) (`eq:12`, `main.tex:167-169`) and Corollary 2 (`main.tex:173-179`):
  `PadicInt.hasSum_higherOrderBernoulli_eval_one_gen`,
  `higherOrderDaehee_eq_higherOrderBernoulli_eval_one`,
  `PadicInt.daeheeNumber_eq_higherOrderBernoulli_eval_one`,
  `PadicInt.daeheeNumber_corollary_two`.
- Equation (13) (`eq:13`, `main.tex:181-185`) and Theorem 3 (`main.tex:189-196`):
  `PadicInt.daeheeNumber_eq_sum_signedStirlingFirst_higherOrderBernoulli`,
  `higherOrderDaehee_eq_sum_signedStirlingFirst_higherOrderBernoulli`,
  `higherOrderDaehee_eq_sum_multinomial`,
  `PadicInt.daeheeNumber_eq_sum_multinomial`,
  `PadicInt.daeheeNumber_theorem_three`.
- Equations (14)–(15) (`eq:14` at `main.tex:200-202`, `eq:15` at `main.tex:204-206`) and
  Theorem 4 (`main.tex:211-217`):
  `PowerSeries.subst_higherOrderDaehee_exp_sub_one`,
  `PadicInt.hasSum_daeheeNumber_exp_sub_one`,
  `PadicInt.hasSum_sum_daeheeNumber_stirlingSecond`,
  `higherOrderBernoulli_eq_sum_higherOrderDaehee_stirlingSecond`,
  `PadicInt.higherOrderBernoulli_eq_sum_daeheeNumber_stirlingSecond`.
- Equation (17) (`eq:17`, `main.tex:228-232`) and Theorem 5 (`main.tex:236-242`):
  `PadicInt.daeheePoly_eq_sum_signedStirlingFirst_higherOrderBernoulli`,
  `Polynomial.higherOrderDaehee_eq_sum_signedStirlingFirst_higherOrderBernoulli`,
  `PadicInt.daeheePoly_eq_aeval`, `PadicInt.daeheeNumber_eq_algebraMap`.
- Equation (19) (`eq:19`, `main.tex:256-258`) and Theorem 6 (`main.tex:263-270`):
  `PadicInt.hasSum_higherOrderBernoulli_add_one_gen`,
  `Polynomial.higherOrderDaehee_eq_higherOrderBernoulli_comp_X_add_one`,
  `PadicInt.daeheePoly_eq_higherOrderBernoulli_add_one`,
  `PadicInt.daeheePoly_eq_sum_higherOrderBernoulli_add_one_pow`.
- Equations (20)–(21) (`eq:20` at `main.tex:274-276`, `eq:21` at `main.tex:278-281`) and
  Theorem 7 (`main.tex:286-292`):
  `PowerSeries.subst_higherOrderDaeheePoly_exp_sub_one`,
  `PadicInt.hasSum_daeheePoly_exp_sub_one`,
  `PadicInt.hasSum_sum_stirlingSecond_daeheePoly`,
  `Polynomial.higherOrderBernoulli_eq_sum_stirlingSecond_higherOrderDaehee`,
  `PadicInt.higherOrderBernoulli_aeval_eq_sum_stirlingSecond_daeheePoly`.
-/

public section

open Finset Filter Topology
open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_1310_4637

/-! ### 1. $p$-adic Bernoulli generating kernel and analytic generating series -/

namespace Padic

open _root_.Padic

/-- The removable-singularity $p$-adic Bernoulli generating kernel $\frac{t}{\exp(t) - 1}$ on
$\mathbb{C}_p$, equal to $1$ at $t = 0$ and `t / (Padic.exp t - 1)` for $t \ne 0$. -/
noncomputable def bernoulliGenKernel {p : ℕ} [Fact p.Prime] (t : ℂ_[p]) : ℂ_[p] :=
  @ite ℂ_[p] (t = 0) (Classical.propDecidable _) 1 (t / (Padic.exp t - 1))

/-- Definitional unfolding of `Padic.bernoulliGenKernel`. -/
theorem bernoulliGenKernel_def {p : ℕ} [Fact p.Prime] (t : ℂ_[p]) :
    bernoulliGenKernel t =
      @ite ℂ_[p] (t = 0) (Classical.propDecidable _) 1 (t / (Padic.exp t - 1)) := by
  rfl

@[simp, grind =] theorem bernoulliGenKernel_zero {p : ℕ} [Fact p.Prime] :
    bernoulliGenKernel (0 : ℂ_[p]) = 1 := by
  rw [bernoulliGenKernel_def, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- Off $t = 0$, `Padic.bernoulliGenKernel t` equals $\frac{t}{\exp(t) - 1}$. -/
theorem bernoulliGenKernel_of_ne_zero {p : ℕ} [Fact p.Prime] {t : ℂ_[p]} (ht : t ≠ 0) :
    bernoulliGenKernel t = t / (Padic.exp t - 1) := by
  rw [bernoulliGenKernel_def, ite_eq_right_of_eq_false _ _ (eq_false ht)]

private lemma degenerateExp_one_one_padic {p : ℕ} [Fact p.Prime] (z : ℂ_[p]) :
    Padic.degenerateExp (1 : ℂ_[p]) (1 : ℂ_[p]) z = 1 + z := by
  have hvan : ∀ n : ℕ, 2 ≤ n → degenerateDescFactorial (1 : ℂ_[p]) (1 : ℂ_[p]) n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction m with
    | zero => simp [degenerateDescFactorial_two]
    | succ m ih =>
      rw [show 2 + (m + 1) = (2 + m) + 1 by omega, degenerateDescFactorial_succ, ih, zero_mul]
  rw [Padic.degenerateExp_def, tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; rw [hvan n hn, zero_mul]]
  rw [Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Analytic $p$-adic inversion $\log(1 + (\exp(t) - 1)) = t$ on $\mathbb{C}_p$ inside the sharp
convergence disc $|t|_p < p^{-1/(p-1)}$. -/
theorem degLog_one_exp_sub_one {p : ℕ} [Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    Padic.degLog (1 : ℂ_[p]) (Padic.exp t - 1) = t := by
  have hnorm : ‖Padic.exp t - 1‖ = ‖t‖ := Padic.norm_exp_sub_one_eq ht
  have hu : ‖Padic.exp t - 1‖ < Padic.expRadius p := by rwa [hnorm]
  have hexp_eq : Padic.exp (Padic.degLog (1 : ℂ_[p]) (Padic.exp t - 1)) = Padic.exp t := by
    have h1 := Padic.degenerateExp_eq_exp_mul_degLog
      (lam := (1 : ℂ_[p])) (x := (1 : ℂ_[p])) (t := Padic.exp t - 1) (by simpa using hu)
    rw [degenerateExp_one_one_padic, one_mul, add_sub_cancel] at h1
    exact h1.symm
  have hw_lt : ‖Padic.degLog (1 : ℂ_[p]) (Padic.exp t - 1)‖ < Padic.expRadius p := by
    rw [Padic.norm_degLog_eq (by simpa using hu)]; exact hu
  have hdiff_lt : ‖Padic.degLog (1 : ℂ_[p]) (Padic.exp t - 1) - t‖ < Padic.expRadius p := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hw_lt (by rwa [norm_neg]))
  have hsub_one : Padic.exp (Padic.degLog (1 : ℂ_[p]) (Padic.exp t - 1) - t) - 1 = 0 := by
    rw [sub_eq_add_neg (Padic.degLog _ _) t, Padic.exp_add hw_lt (by rwa [norm_neg]), hexp_eq,
      ← Padic.exp_add ht (by rwa [norm_neg]), add_neg_cancel, Padic.exp_zero, sub_self]
  have hnorm0 : ‖Padic.degLog (1 : ℂ_[p]) (Padic.exp t - 1) - t‖ = 0 := by
    rw [← Padic.norm_exp_sub_one_eq hdiff_lt, hsub_one, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Substituting $\exp(t) - 1$ into `Padic.daeheeGenKernel` recovers `Padic.bernoulliGenKernel t`
for all $t \in \mathbb{C}_p$ with $|t|_p < p^{-1/(p-1)}$. -/
theorem daeheeGenKernel_exp_sub_one {p : ℕ} [Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    Padic.daeheeGenKernel (Padic.exp t - 1) = Padic.bernoulliGenKernel t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have hexp_ne : Padic.exp t - 1 ≠ 0 := by
      rw [← norm_ne_zero_iff, Padic.norm_exp_sub_one_eq ht]
      exact norm_ne_zero_iff.mpr ht0
    rw [Padic.daeheeGenKernel_of_ne_zero hexp_ne, Padic.bernoulliGenKernel_of_ne_zero ht0,
      degLog_one_exp_sub_one ht]

end Padic

namespace PadicInt

open _root_.PadicInt

section BernoulliSeriesHelpers

private noncomputable def expDivX (p : ℕ) [Fact p.Prime] : ℂ_[p]⟦X⟧ :=
  PowerSeries.mk fun n ↦ (((n + 1).factorial : ℂ_[p])⁻¹)

private lemma X_mul_expDivX (p : ℕ) [Fact p.Prime] :
    PowerSeries.X * expDivX p = PowerSeries.exp ℂ_[p] - 1 := by
  ext n; cases n with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, expDivX, PowerSeries.coeff_mk, map_sub,
      PowerSeries.coeff_exp, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k), sub_zero,
      one_div, map_inv₀, map_natCast]

private lemma constantCoeff_expDivX (p : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff (expDivX p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expDivX, PowerSeries.coeff_mk]; simp

private lemma bernoulliPowerSeries_eq_invOfUnit (p : ℕ) [Fact p.Prime] :
    bernoulliPowerSeries ℂ_[p] = PowerSeries.invOfUnit (expDivX p) 1 := by
  have hmul : bernoulliPowerSeries ℂ_[p] * expDivX p = 1 := by
    rw [← PowerSeries.X_mul_inj]
    calc PowerSeries.X * (bernoulliPowerSeries ℂ_[p] * expDivX p)
        = bernoulliPowerSeries ℂ_[p] * (PowerSeries.exp ℂ_[p] - 1) := by
          rw [← X_mul_expDivX]; ring
      _ = PowerSeries.X * 1 := by rw [bernoulliPowerSeries_mul_exp_sub_one, mul_one]
  calc bernoulliPowerSeries ℂ_[p]
      = bernoulliPowerSeries ℂ_[p] * (expDivX p * PowerSeries.invOfUnit (expDivX p) 1) := by
        rw [PowerSeries.mul_invOfUnit (expDivX p) 1 (constantCoeff_expDivX p), mul_one]
    _ = PowerSeries.invOfUnit (expDivX p) 1 := by rw [← mul_assoc, hmul, one_mul]

private lemma isBoundedPadic_bernoulliPowerSeries (p : ℕ) [Fact p.Prime] :
    PowerSeries.IsBoundedPadic (Padic.expRadius p) (bernoulliPowerSeries ℂ_[p]) := by
  rw [bernoulliPowerSeries_eq_invOfUnit p]
  refine PowerSeries.IsBoundedPadic.invOfUnit Padic.expRadius_pos.le 1 fun k _ ↦ ?_
  rw [expDivX, PowerSeries.coeff_mk, Units.val_one, norm_one]
  simpa only [Nat.add_sub_cancel] using
    Padic.norm_inv_natCast_factorial_mul_expRadius_pow_sub_one_le_one
      (p := p) (K := ℂ_[p]) (k := k + 1) (by omega)

private lemma ultrametricEval_bernoulliPowerSeries {p : ℕ} [Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    PowerSeries.ultrametricEval (bernoulliPowerSeries ℂ_[p]) t = Padic.bernoulliGenKernel t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [PowerSeries.ultrametricEval_at_zero, Padic.bernoulliGenKernel_zero,
      ← pow_one (bernoulliPowerSeries ℂ_[p]), ← PowerSeries.higherOrderBernoulli_eq_pow,
      PowerSeries.constantCoeff_higherOrderBernoulli]
  · have hE : PowerSeries.IsBoundedPadic (Padic.expRadius p) (PowerSeries.exp ℂ_[p] - 1) :=
      (Padic.isBoundedPadic_exp (p := p)).sub Padic.expRadius_pos.le
        (PowerSeries.IsBoundedPadic.one _)
    have hexp_ne : Padic.exp t - 1 ≠ 0 := by
      rw [← norm_ne_zero_iff, Padic.norm_exp_sub_one_eq ht]; exact norm_ne_zero_iff.mpr ht0
    rw [Padic.bernoulliGenKernel_of_ne_zero ht0, eq_div_iff hexp_ne]
    have hevE : PowerSeries.ultrametricEval (PowerSeries.exp ℂ_[p] - 1) t = Padic.exp t - 1 := by
      rw [PowerSeries.ultrametricEval_sub (Padic.isBoundedPadic_exp (p := p))
        (PowerSeries.IsBoundedPadic.one _) ht, ← Padic.exp_eq_ultrametricEval,
        PowerSeries.ultrametricEval_one]
    rw [← hevE, ← PowerSeries.ultrametricEval_mul (isBoundedPadic_bernoulliPowerSeries p) hE ht,
      bernoulliPowerSeries_mul_exp_sub_one, PowerSeries.ultrametricEval_X]

private lemma rescale_exp_eq_degExp_zero (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) :
    PowerSeries.rescale x (PowerSeries.exp ℂ_[p]) = PowerSeries.degExp (0 : ℂ_[p]) x := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_degExp,
    degenerateDescFactorial_zero_left, Algebra.smul_def, one_div, mul_comm]

end BernoulliSeriesHelpers

/-- Equation (1) (`eq:1`, `main.tex:52-54`): convergent $p$-adic exponential generating series
$\sum_{n=0}^{\infty} B_n^{(\alpha)}(x) \frac{t^n}{n!} =
\left(\frac{t}{\exp(t) - 1}\right)^{\alpha} \exp(x t)$ on $\mathbb{C}_p$ whenever
$\max(1, \|x\|)\, \|t\| < p^{-1/(p-1)}$. -/
theorem hasSum_higherOrderBernoulliPoly_gen {p : ℕ} [Fact p.Prime] (α : ℕ) {x t : ℂ_[p]}
    (h : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        Polynomial.aeval x (Polynomial.higherOrderBernoulli α n) *
          (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.bernoulliGenKernel t ^ α * Padic.exp (x * t)) := by
  set M := max 1 ‖x‖; have hM1 : 1 ≤ M := le_max_left 1 ‖x‖
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  set r := Padic.expRadius p / M; have hr : 0 < r := div_pos Padic.expRadius_pos hM0
  have hrr : r ≤ Padic.expRadius p := div_le_self Padic.expRadius_pos.le hM1
  have ht_r : ‖t‖ < r := (lt_div_iff₀' hM0).mpr h
  have ht : ‖t‖ < Padic.expRadius p := ht_r.trans_le hrr
  have hB_r : PowerSeries.IsBoundedPadic r (bernoulliPowerSeries ℂ_[p]) :=
    (isBoundedPadic_bernoulliPowerSeries p).of_le hr.le hrr
  have hExp_r : PowerSeries.IsBoundedPadic r (PowerSeries.rescale x (PowerSeries.exp ℂ_[p])) := by
    rw [rescale_exp_eq_degExp_zero]; refine Padic.isBoundedPadic_degExp (p := p) hr.le ?_
    rw [norm_zero, max_eq_left (norm_nonneg x)]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 ‖x‖) hr.le).trans_eq
      (mul_div_cancel₀ (Padic.expRadius p) hM0.ne')
  have hPoly_r : PowerSeries.IsBoundedPadic r (PowerSeries.higherOrderBernoulliPoly α x) := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp]
    exact (hB_r.pow hr.le α).mul hr.le hExp_r
  have heval : PowerSeries.ultrametricEval (PowerSeries.higherOrderBernoulliPoly α x) t =
      Padic.bernoulliGenKernel t ^ α * Padic.exp (x * t) := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      PowerSeries.ultrametricEval_mul (hB_r.pow hr.le α) hExp_r ht_r,
      PowerSeries.ultrametricEval_pow hB_r ht_r α, ultrametricEval_bernoulliPowerSeries ht,
      rescale_exp_eq_degExp_zero, ← Padic.degenerateExp_eq_ultrametricEval,
      Padic.degenerateExp_zero_left]
  rw [← heval]; refine (hPoly_r.hasSum ht_r).congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_higherOrderBernoulliPoly, Algebra.smul_def, map_inv₀, map_natCast,
    div_eq_mul_inv]; ring

/-- Equation (1) (`eq:1`, `main.tex:52-54`, at $x = 0$): convergent $p$-adic exponential generating
series $\sum_{n=0}^{\infty} B_n^{(\alpha)} \frac{t^n}{n!} =
\left(\frac{t}{\exp(t) - 1}\right)^{\alpha}$ on $\mathbb{C}_p$ for $|t|_p < p^{-1/(p-1)}$. -/
theorem hasSum_higherOrderBernoulli_gen {p : ℕ} [Fact p.Prime] (α : ℕ) {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        algebraMap ℚ ℂ_[p] (higherOrderBernoulli α n) * (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.bernoulliGenKernel t ^ α) := by
  simpa only [Polynomial.aeval_higherOrderBernoulli_zero, zero_mul, Padic.exp_zero, mul_one] using
    hasSum_higherOrderBernoulliPoly_gen α
      (show max 1 ‖(0 : ℂ_[p])‖ * ‖t‖ < Padic.expRadius p by simpa using ht)

/-! ### 2. Direct Volkenborn proof of Stirling–Bernoulli expansions on $\mathbb{C}_p$ -/

section VolkenbornHelpers

private noncomputable def mulLeftPadicComplexCLM {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) :
    ℂ_[p] →L[ℚ_[p]] ℂ_[p] := ⟨LinearMap.mulLeft ℚ_[p] c, continuous_const.mul continuous_id⟩
private lemma iteratedVolkenbornIntegrable_const_mul {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) {k : ℕ}
    {f : (Fin k → ℤ_[p]) → ℂ_[p]} (hf : IteratedVolkenbornIntegrable k f) :
    IteratedVolkenbornIntegrable k (fun xs ↦ c * f xs) := (hf.map (mulLeftPadicComplexCLM c)).1
private lemma iteratedVolkenbornIntegral_const_mul {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) {k : ℕ}
    {f : (Fin k → ℤ_[p]) → ℂ_[p]} (hf : IteratedVolkenbornIntegrable k f) :
    iteratedVolkenbornIntegral k (fun xs ↦ c * f xs) = c * iteratedVolkenbornIntegral k f :=
  (hf.map (mulLeftPadicComplexCLM c)).2.symm

end VolkenbornHelpers

/-- Theorem 5 (`main.tex:236-242`; Equation (17), `eq:17`, `main.tex:228-232`): expansion
$D_n^{(k)}(x) = \sum_{l=0}^{n} S_1(n, l)\, B_l^{(k)}(x)$ of higher-order Daehee polynomials of the
first kind on $\mathbb{C}_p$ in terms of signed Stirling numbers of the first kind and
higher-order Bernoulli polynomials, proved directly from the $k$-fold Volkenborn integral. -/
theorem daeheePoly_eq_sum_signedStirlingFirst_higherOrderBernoulli (p : ℕ) [Fact p.Prime]
    (n k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheePoly p k n x =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n l : ℂ_[p]) *
          Polynomial.aeval x (Polynomial.higherOrderBernoulli k l) := by
  rw [daeheePoly_def]
  have hexp : ∀ xs : Fin k → ℤ_[p],
      (descPochhammer ℂ_[p] n).eval
        ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x) =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n l : ℂ_[p]) *
          (x + ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) ^ l := fun xs ↦ by
    rw [add_comm _ x, Polynomial.eval_descPochhammer_eq_sum_signedStirlingFirst]
  rw [iteratedVolkenbornIntegral_congr hexp,
    iteratedVolkenbornIntegral_sum (Finset.range (n + 1)) fun l _ ↦
      iteratedVolkenbornIntegrable_const_mul _ (iteratedVolkenbornIntegrable_add_sum_pow k x l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [iteratedVolkenbornIntegral_const_mul _ (iteratedVolkenbornIntegrable_add_sum_pow k x l),
    iteratedVolkenbornIntegral_add_sum_pow_eq]

/-- Equation (13) (`eq:13`, `main.tex:181-185`): expansion
$D_n^{(k)} = \sum_{l=0}^{n} S_1(n, l)\, B_l^{(k)}$ of higher-order Daehee numbers of the first
kind on $\mathbb{C}_p$ in terms of signed Stirling numbers of the first kind and higher-order
Bernoulli numbers. -/
theorem daeheeNumber_eq_sum_signedStirlingFirst_higherOrderBernoulli (p : ℕ) [Fact p.Prime]
    (n k : ℕ) :
    PadicInt.daeheeNumber p k n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n l : ℂ_[p]) *
          algebraMap ℚ ℂ_[p] (higherOrderBernoulli k l) := by
  simpa only [daeheePoly_zero, Polynomial.aeval_higherOrderBernoulli_zero] using
    daeheePoly_eq_sum_signedStirlingFirst_higherOrderBernoulli p n k 0

end PadicInt

/-! ### 3. Rational higher-order Daehee numbers, polynomials, formal EGFs, and $p$-independence -/

section RationalHigherOrderDaehee

/-- The rational higher-order Daehee number of the first kind $D_n^{(k)} \in \mathbb{Q}$ of order
$k \in \mathbb{N}$ and index $n \in \mathbb{N}$, defined from the formal exponential generating
series by $D_n^{(k)} = n!\, [X^n]\bigl((\log(1 + X) / X)^k\bigr)$. -/
noncomputable def higherOrderDaehee (k n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.logOverX ℚ ^ k)

/-- Definitional formula for `higherOrderDaehee`. -/
theorem higherOrderDaehee_def (k n : ℕ) :
    higherOrderDaehee k n =
      (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.logOverX ℚ ^ k) := by
  rfl

/-- Dividing `higherOrderDaehee k n` by $n!$ recovers the $n$-th coefficient of
`PowerSeries.logOverX ℚ ^ k`. -/
theorem higherOrderDaehee_div_factorial (k n : ℕ) :
    higherOrderDaehee k n / (n.factorial : ℚ) =
      PowerSeries.coeff n (PowerSeries.logOverX ℚ ^ k) := by
  rw [higherOrderDaehee_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

@[simp, grind =] theorem higherOrderDaehee_zero_right (k : ℕ) : higherOrderDaehee k 0 = 1 := by
  rw [higherOrderDaehee_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, PowerSeries.constantCoeff_logOverX, one_pow]

@[simp, grind =] theorem higherOrderDaehee_zero_left (n : ℕ) :
    higherOrderDaehee 0 n = if n = 0 then 1 else 0 := by
  rw [higherOrderDaehee_def, pow_zero, PowerSeries.coeff_one]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- At order $k = 1$, `higherOrderDaehee 1 n` coincides with the classical Daehee number
`daeheeNumber n`. -/
@[simp, grind =] theorem higherOrderDaehee_one_left (n : ℕ) :
    higherOrderDaehee 1 n = daeheeNumber n := by
  rw [higherOrderDaehee_def, pow_one, PowerSeries.coeff_logOverX, Algebra.algebraMap_self,
    RingHom.id_apply, daeheeNumber_def]; push_cast; ring

/-- The rational higher-order Daehee polynomial of the first kind
$D_n^{(k)}(X) \in \mathbb{Q}[X]$ of order $k \in \mathbb{N}$ and degree $n \in \mathbb{N}$,
defined via the Cauchy-product expansion of $(\log(1 + t)/t)^k (1 + t)^X$ in the falling
Pochhammer basis:
$D_n^{(k)}(X) = \sum_{m=0}^n \binom{n}{m} D_{n-m}^{(k)} (X)_m$. -/
noncomputable def Polynomial.higherOrderDaehee (k n : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose m : ℚ) * Papers.arxiv_1310_4637.higherOrderDaehee k (n - m)) *
      descPochhammer ℚ m

/-- Definitional formula for `Polynomial.higherOrderDaehee`. -/
theorem Polynomial.higherOrderDaehee_def (k n : ℕ) :
    Polynomial.higherOrderDaehee k n =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose m : ℚ) * Papers.arxiv_1310_4637.higherOrderDaehee k (n - m)) *
          descPochhammer ℚ m := by
  rfl

@[simp, grind =] theorem Polynomial.higherOrderDaehee_zero_right (k : ℕ) :
    Polynomial.higherOrderDaehee k 0 = 1 := by
  rw [Polynomial.higherOrderDaehee_def, Finset.range_one, Finset.sum_singleton]; simp

@[simp, grind =] theorem Polynomial.higherOrderDaehee_zero_left (n : ℕ) :
    Polynomial.higherOrderDaehee 0 n = descPochhammer ℚ n := by
  rw [Polynomial.higherOrderDaehee_def, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro m hm
    have hlt : m < n := Finset.mem_range.mp hm
    rw [Papers.arxiv_1310_4637.higherOrderDaehee_zero_left,
      ite_eq_right (by omega : n - m ≠ 0), mul_zero, map_zero, zero_mul]

/-- Evaluation of `Polynomial.higherOrderDaehee k n` at $x \in R$ in any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem Polynomial.aeval_higherOrderDaehee {R : Type*} [CommRing R] [Algebra ℚ R]
    (k n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.higherOrderDaehee k n) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : R) * algebraMap ℚ R (Papers.arxiv_1310_4637.higherOrderDaehee k (n - m)) *
          (descPochhammer R m).eval x := by
  rw [Polynomial.higherOrderDaehee_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, map_mul, map_natCast, Polynomial.aeval_def,
    ← Polynomial.eval_map, descPochhammer_map]

/-- Rational evaluation at $0$: $D_n^{(k)}(0) = D_n^{(k)}$. -/
@[simp, grind =]
theorem Polynomial.eval_zero_higherOrderDaehee (k n : ℕ) :
    (Polynomial.higherOrderDaehee k n).eval 0 = Papers.arxiv_1310_4637.higherOrderDaehee k n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.higherOrderDaehee_def,
    Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [Polynomial.coeff_C_mul, coeff_descPochhammer, Nat.signedStirlingFirst_succ_zero,
      Int.cast_zero, mul_zero]
  · simp

/-- Evaluation at $0 \in R$ in any commutative $\mathbb{Q}$-algebra $R$:
$D_n^{(k)}(0) = D_n^{(k)}$. -/
@[simp, grind =]
theorem Polynomial.aeval_higherOrderDaehee_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (k n : ℕ) :
    Polynomial.aeval (0 : R) (Polynomial.higherOrderDaehee k n) =
      algebraMap ℚ R (Papers.arxiv_1310_4637.higherOrderDaehee k n) := by
  rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    Polynomial.eval_zero_higherOrderDaehee]

end RationalHigherOrderDaehee

namespace PowerSeries

open _root_.PowerSeries

section HigherOrderDaeheeSeries

/-- Agreement between the order-$1$ Daehee series `PowerSeries.daehee R` and the divided
logarithmic series `PowerSeries.logOverX R` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem daehee_eq_logOverX (R : Type*) [CommRing R] [Algebra ℚ R] :
    daehee R = logOverX R := by
  ext n
  rw [coeff_daehee, coeff_logOverX, daeheeNumber_div_factorial]
  push_cast
  rfl

/-- Formal exponential generating series
$\mathcal{D}^{(k)}(X) = \sum_{n=0}^{\infty} \frac{D_n^{(k)}}{n!} X^n \in R\llbracket X \rrbracket$
of higher-order Daehee numbers of the first kind over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def higherOrderDaehee (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (Papers.arxiv_1310_4637.higherOrderDaehee k n / (n.factorial : ℚ))

/-- Definitional formula for `PowerSeries.higherOrderDaehee`. -/
theorem higherOrderDaehee_def {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    higherOrderDaehee R k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (Papers.arxiv_1310_4637.higherOrderDaehee k n / (n.factorial : ℚ)) := by
  rfl

@[simp, grind =] theorem coeff_higherOrderDaehee {R : Type*} [CommRing R] [Algebra ℚ R]
    (k n : ℕ) :
    coeff n (higherOrderDaehee R k) =
      algebraMap ℚ R (Papers.arxiv_1310_4637.higherOrderDaehee k n / (n.factorial : ℚ)) := by
  rw [higherOrderDaehee_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_higherOrderDaehee {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) : constantCoeff (higherOrderDaehee R k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_higherOrderDaehee,
    Papers.arxiv_1310_4637.higherOrderDaehee_zero_right, Nat.factorial_zero, Nat.cast_one,
    div_one, map_one]

@[simp, grind =] theorem map_higherOrderDaehee {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    map f (higherOrderDaehee R k) = higherOrderDaehee S k := by
  ext n; simp [RingHom.map_rat_algebraMap]

/-- In $R\llbracket X \rrbracket$, `PowerSeries.higherOrderDaehee R k` equals the $k$-th power
`PowerSeries.logOverX R ^ k`. -/
theorem higherOrderDaehee_eq_logOverX_pow {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    higherOrderDaehee R k = logOverX R ^ k := by
  ext n
  rw [coeff_higherOrderDaehee, Papers.arxiv_1310_4637.higherOrderDaehee_div_factorial,
    ← map_logOverX (algebraMap ℚ R), ← map_pow, coeff_map]

/-- At order $k = 1$, `PowerSeries.higherOrderDaehee R 1` recovers `PowerSeries.daehee R`. -/
@[simp, grind =] theorem higherOrderDaehee_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    higherOrderDaehee R 1 = daehee R := by
  rw [higherOrderDaehee_eq_logOverX_pow, pow_one, daehee_eq_logOverX]

/-- Formal exponential generating series
$\mathcal{D}^{(k)}(x, X) = \sum_{n=0}^{\infty} D_n^{(k)}(x) \frac{X^n}{n!} \in
R\llbracket X \rrbracket$ of higher-order Daehee polynomials of the first kind evaluated at
$x \in R$. -/
noncomputable def higherOrderDaeheePoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.higherOrderDaehee k n)

/-- Definitional formula for `PowerSeries.higherOrderDaeheePoly`. -/
theorem higherOrderDaeheePoly_def {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (x : R) :
    higherOrderDaeheePoly k x =
      PowerSeries.mk fun n ↦
        (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.higherOrderDaehee k n) := by
  rfl

@[simp, grind =] theorem coeff_higherOrderDaeheePoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (x : R) (n : ℕ) :
    coeff n (higherOrderDaeheePoly k x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.higherOrderDaehee k n) := by
  rw [higherOrderDaeheePoly_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_higherOrderDaeheePoly {R : Type*} [CommRing R]
    [Algebra ℚ R] (k : ℕ) (x : R) : constantCoeff (higherOrderDaeheePoly k x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_higherOrderDaeheePoly, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul, Polynomial.higherOrderDaehee_zero_right, map_one]

@[simp, grind =] theorem higherOrderDaeheePoly_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) : higherOrderDaeheePoly k (0 : R) = higherOrderDaehee R k := by
  ext n
  rw [coeff_higherOrderDaeheePoly, Polynomial.aeval_higherOrderDaehee_zero,
    coeff_higherOrderDaehee, Algebra.smul_def, ← map_mul, inv_mul_eq_div]

@[simp, grind =] theorem map_higherOrderDaeheePoly {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) (x : R) :
    map f (higherOrderDaeheePoly k x) = higherOrderDaeheePoly k (f x) := by
  ext n
  have hcomp : f.comp (algebraMap ℚ R) = algebraMap ℚ S :=
    RingHom.ext (RingHom.map_rat_algebraMap f)
  rw [coeff_map, coeff_higherOrderDaeheePoly, coeff_higherOrderDaeheePoly,
    Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap,
    Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp]

/-- Generating-function factorization
$\mathcal{D}^{(k)}(x, X) = \bigl(\frac{\log(1 + X)}{X}\bigr)^k (1 + X)^x$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra binomial ring $R$. -/
theorem higherOrderDaeheePoly_eq_logOverX_pow_mul_binomialSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] [BinomialRing R] (k : ℕ) (x : R) :
    higherOrderDaeheePoly k x = logOverX R ^ k * binomialSeries R x := by
  rw [← higherOrderDaehee_eq_logOverX_pow (R := R) k]
  ext n
  rw [coeff_higherOrderDaeheePoly, Polynomial.aeval_higherOrderDaehee, Algebra.smul_def,
    Finset.mul_sum, mul_comm (higherOrderDaehee R k), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [coeff_higherOrderDaehee, coeff_binomialSeries_eq_descPochhammer]
  have hrat :
      (n.factorial : ℚ)⁻¹ *
          ((n.choose m : ℚ) * Papers.arxiv_1310_4637.higherOrderDaehee k (n - m)) =
        (Papers.arxiv_1310_4637.higherOrderDaehee k (n - m) / ((n - m).factorial : ℚ)) *
          (1 / (m.factorial : ℚ)) := by
    have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
        (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))]
    rw [← hch]; ring
  have hmap := congrArg (algebraMap ℚ R) hrat
  rw [map_mul, map_mul, map_natCast, map_mul] at hmap
  dsimp only
  linear_combination (descPochhammer R m).eval x * hmap

/-- Equation (14) (`eq:14`, `main.tex:200-202`, formal power-series counterpart): substituting
$X \mapsto \exp(X) - 1$ into `PowerSeries.higherOrderDaehee R k` yields
`PowerSeries.higherOrderBernoulli R k` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_higherOrderDaehee_exp_sub_one (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    subst (exp R - 1) (higherOrderDaehee R k) = higherOrderBernoulli R k := by
  rw [higherOrderDaehee_eq_logOverX_pow, subst_pow HasSubst.exp_sub_one,
    subst_logOverX_exp_sub_one, higherOrderBernoulli_eq_pow]

/-- Equation (21) (`eq:21`, `main.tex:278-281`, formal power-series counterpart): substituting
$X \mapsto \exp(X) - 1$ into `PowerSeries.higherOrderDaeheePoly k x` yields
`PowerSeries.higherOrderBernoulliPoly k x` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_higherOrderDaeheePoly_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (x : R) :
    subst (exp R - 1) (higherOrderDaeheePoly k x) = higherOrderBernoulliPoly k x := by
  let _ : Module ℚ≥0 R := Module.compHom R (NNRat.castHom ℚ)
  rw [higherOrderDaeheePoly_eq_logOverX_pow_mul_binomialSeries, subst_mul HasSubst.exp_sub_one,
    subst_pow HasSubst.exp_sub_one, subst_logOverX_exp_sub_one, subst_binomialSeries_exp_sub_one,
    higherOrderBernoulliPoly_eq_pow_mul_rescale_exp]

end HigherOrderDaeheeSeries

end PowerSeries

/-! ### 4. Stirling inversions, rational expansions, and $p$-independence bridges -/

section StirlingAndPIndependence

private lemma coeff_pow_eq_zero_of_constantCoeff_zero_rat {U : ℚ⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 0) {m n : ℕ} (hmn : m < n) :
    PowerSeries.coeff m (U ^ n) = 0 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · rw [hp0, PowerSeries.coeff_zero_eq_constantCoeff, hU, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- Theorem 7 (`main.tex:286-292`, polynomial form): Stirling second-kind expansion
$B_m^{(k)}(X) = \sum_{n=0}^{m} S_2(m, n)\, D_n^{(k)}(X)$ in $\mathbb{Q}[X]$ expressing
higher-order Bernoulli polynomials in terms of higher-order Daehee polynomials of the first
kind. -/
theorem Polynomial.higherOrderBernoulli_eq_sum_stirlingSecond_higherOrderDaehee (m k : ℕ) :
    Polynomial.higherOrderBernoulli k m =
      ∑ n ∈ Finset.range (m + 1),
        Polynomial.C (Nat.stirlingSecond m n : ℚ) * Polynomial.higherOrderDaehee k n := by
  apply Polynomial.funext; intro q
  have hsub := congrArg
    (fun F : ℚ⟦X⟧ ↦ (m.factorial : ℚ) * PowerSeries.coeff m F)
    (PowerSeries.subst_higherOrderDaeheePoly_exp_sub_one (R := ℚ) k q)
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [PowerSeries.coeff_higherOrderBernoulliPoly, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hm0, one_mul, Polynomial.aeval_def, Algebra.algebraMap_self,
    Polynomial.eval₂_id] at hsub
  rw [← hsub, PowerSeries.coeff_subst' PowerSeries.HasSubst.exp_sub_one,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))]
  · rw [Finset.mul_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [PowerSeries.coeff_higherOrderDaeheePoly,
      PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hm0, hn0]
  · intro n hn
    rw [Function.mem_support, smul_eq_mul] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnm
    have hU0 : PowerSeries.constantCoeff (PowerSeries.exp ℚ - 1) = 0 := by
      simp [PowerSeries.constantCoeff_exp]
    exact hn (by rw [coeff_pow_eq_zero_of_constantCoeff_zero_rat hU0 (by omega), mul_zero])

/-- Theorem 5 (`main.tex:236-242`, polynomial form): signed Stirling first-kind expansion
$D_n^{(k)}(X) = \sum_{l=0}^{n} S_1(n, l)\, B_l^{(k)}(X)$ of `Polynomial.higherOrderDaehee` in
$\mathbb{Q}[X]$. -/
theorem Polynomial.higherOrderDaehee_eq_sum_signedStirlingFirst_higherOrderBernoulli (k n : ℕ) :
    Polynomial.higherOrderDaehee k n =
      ∑ l ∈ Finset.range (n + 1),
        Polynomial.C (Nat.signedStirlingFirst n l : ℚ) * Polynomial.higherOrderBernoulli k l := by
  have hinv := (Nat.stirling_inversion_iff
    (Polynomial.higherOrderDaehee k) (Polynomial.higherOrderBernoulli k)).mp fun m ↦ by
    rw [Polynomial.higherOrderBernoulli_eq_sum_stirlingSecond_higherOrderDaehee m k]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [nsmul_eq_mul, map_natCast]
  rw [hinv n]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [zsmul_eq_mul, map_intCast]

/-- Equation (13) (`eq:13`, `main.tex:181-185`, rational form): signed Stirling first-kind
expansion $D_n^{(k)} = \sum_{l=0}^{n} S_1(n, l)\, B_l^{(k)}$ of `higherOrderDaehee` in
$\mathbb{Q}$. -/
theorem higherOrderDaehee_eq_sum_signedStirlingFirst_higherOrderBernoulli (n k : ℕ) :
    higherOrderDaehee k n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n l : ℚ) * higherOrderBernoulli k l := by
  have h := congrArg (Polynomial.eval 0)
    (Polynomial.higherOrderDaehee_eq_sum_signedStirlingFirst_higherOrderBernoulli k n)
  simpa [Polynomial.eval_finsetSum] using h

/-- **$p$-independence of Volkenborn higher-order Daehee polynomials**: for every prime $p$,
$k, n \in \mathbb{N}$, and $x \in \mathbb{C}_p$, the $k$-fold Volkenborn integral
`PadicInt.daeheePoly p k n x` equals the evaluation of `Polynomial.higherOrderDaehee k n` at
$x$. -/
theorem PadicInt.daeheePoly_eq_aeval (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheePoly p k n x = Polynomial.aeval x (Polynomial.higherOrderDaehee k n) := by
  rw [PadicInt.daeheePoly_eq_sum_signedStirlingFirst_higherOrderBernoulli,
    Polynomial.higherOrderDaehee_eq_sum_signedStirlingFirst_higherOrderBernoulli, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, Polynomial.aeval_C, map_intCast]

/-- **$p$-independence of Volkenborn higher-order Daehee numbers**: for every prime $p$ and
$k, n \in \mathbb{N}$, `PadicInt.daeheeNumber p k n` is the image of the rational number
`higherOrderDaehee k n` in $\mathbb{C}_p$. -/
theorem PadicInt.daeheeNumber_eq_algebraMap (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    PadicInt.daeheeNumber p k n = algebraMap ℚ ℂ_[p] (higherOrderDaehee k n) := by
  simpa only [PadicInt.daeheePoly_zero, Polynomial.aeval_higherOrderDaehee_zero] using
    PadicInt.daeheePoly_eq_aeval p k n 0

end StirlingAndPIndependence

/-! ### 5. Closed forms, multinomial formulas, Nörlund–Carlitz shifts, and Stirling inversions -/

section FirstKindMainTheorems

/-- Theorem 1 (`main.tex:157-163`): closed ratio formula
$D_n^{(k)} = \frac{S_1(n + k, k)}{\binom{n + k}{k}}$ for rational higher-order Daehee numbers
of the first kind. -/
theorem higherOrderDaehee_eq_signedStirlingFirst_div_choose (n k : ℕ) :
    higherOrderDaehee k n =
      (Nat.signedStirlingFirst (n + k) k : ℚ) / ((n + k).choose k : ℚ) := by
  have hpow : PowerSeries.X ^ k * PowerSeries.logOverX ℚ ^ k =
      (k.factorial : ℚ) • PowerSeries.stirlingFirstPow ℚ k := by
    rw [← mul_pow, PowerSeries.X_mul_logOverX,
      PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow]
  have hc := congrArg (PowerSeries.coeff (n + k)) hpow
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left k n), Nat.add_sub_cancel,
    PowerSeries.coeff_smul, PowerSeries.coeff_stirlingFirstPow, Algebra.algebraMap_self,
    RingHom.id_apply, smul_eq_mul] at hc
  rw [higherOrderDaehee_def, hc]
  have hch : ((n + k).choose k : ℚ) * (k.factorial : ℚ) * (n.factorial : ℚ) =
      ((n + k).factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at hnat; exact_mod_cast hnat
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + k)),
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k n)).ne']
  rw [← hch]; ring

/-- Theorem 1 (`main.tex:157-163`): closed ratio formula
$D_n^{(k)} = \frac{S_1(n + k, k)}{\binom{n + k}{k}}$ for higher-order Daehee numbers of the first
kind on $\mathbb{C}_p$. -/
theorem PadicInt.daeheeNumber_eq_signedStirlingFirst_div_choose (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    PadicInt.daeheeNumber p k n =
      (Nat.signedStirlingFirst (n + k) k : ℂ_[p]) / ((n + k).choose k : ℂ_[p]) := by
  rw [PadicInt.daeheeNumber_eq_algebraMap, higherOrderDaehee_eq_signedStirlingFirst_div_choose,
    map_div₀, map_intCast, map_natCast]

/-- Equation (11) (`eq:11`, `main.tex:148-152`): convergent $p$-adic generating identity
$\left(\frac{\log(1 + t)}{t}\right)^k =
\sum_{n=0}^{\infty} \frac{S_1(n + k, k)}{\binom{n + k}{k}} \frac{t^n}{n!}$ on $\mathbb{C}_p$ for
$|t|_p < p^{-1/(p-1)}$. -/
theorem PadicInt.hasSum_signedStirlingFirst_div_choose_gen {p : ℕ} [Fact p.Prime] (k : ℕ)
    {t : ℂ_[p]} (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        ((Nat.signedStirlingFirst (n + k) k : ℂ_[p]) / ((n + k).choose k : ℂ_[p])) *
          (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.daeheeGenKernel t ^ k) :=
  (PadicInt.hasSum_daeheeNumber_gen k ht).congr_fun fun n ↦ by
    rw [PadicInt.daeheeNumber_eq_signedStirlingFirst_div_choose]

/-- Corollary 2 (`main.tex:173-179`, rational form): Nörlund–Carlitz evaluation
$D_n^{(k)} = B_n^{(n + k + 1)}(1)$ for rational higher-order Daehee numbers of the first kind. -/
theorem higherOrderDaehee_eq_higherOrderBernoulli_eval_one (n k : ℕ) :
    higherOrderDaehee k n = (Polynomial.higherOrderBernoulli (n + k + 1) n).eval 1 := by
  simpa [higherOrderDaehee_def] using PowerSeries.factorial_smul_coeff_logOverX_pow (R := ℚ) k n

/-- Corollary 2 (`main.tex:173-179`, Nörlund–Carlitz identity): evaluation
$D_n^{(k)} = B_n^{(n + k + 1)}(1)$ for higher-order Daehee numbers of the first kind on
$\mathbb{C}_p$. -/
theorem PadicInt.daeheeNumber_eq_higherOrderBernoulli_eval_one (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    PadicInt.daeheeNumber p k n =
      Polynomial.aeval (1 : ℂ_[p]) (Polynomial.higherOrderBernoulli (n + k + 1) n) := by
  rw [PadicInt.daeheeNumber_eq_algebraMap, higherOrderDaehee_eq_higherOrderBernoulli_eval_one,
    ← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_one]

/-- Corollary 2 (`main.tex:173-179`): combined equality chain
$D_n^{(k)} = \frac{S_1(n + k, k)}{\binom{n + k}{k}} = B_n^{(n + k + 1)}(1)$ on $\mathbb{C}_p$. -/
theorem PadicInt.daeheeNumber_corollary_two (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    PadicInt.daeheeNumber p k n =
      (Nat.signedStirlingFirst (n + k) k : ℂ_[p]) / ((n + k).choose k : ℂ_[p]) ∧
    (Nat.signedStirlingFirst (n + k) k : ℂ_[p]) / ((n + k).choose k : ℂ_[p]) =
      Polynomial.aeval (1 : ℂ_[p]) (Polynomial.higherOrderBernoulli (n + k + 1) n) :=
  ⟨PadicInt.daeheeNumber_eq_signedStirlingFirst_div_choose p n k,
    (PadicInt.daeheeNumber_eq_signedStirlingFirst_div_choose p n k).symm.trans
      (PadicInt.daeheeNumber_eq_higherOrderBernoulli_eval_one p n k)⟩

/-- Equation (12) (`eq:12`, `main.tex:167-169`): convergent $p$-adic generating identity
$\left(\frac{\log(1 + t)}{t}\right)^k =
\sum_{n=0}^{\infty} B_n^{(n + k + 1)}(1) \frac{t^n}{n!}$ on $\mathbb{C}_p$ for
$|t|_p < p^{-1/(p-1)}$. -/
theorem PadicInt.hasSum_higherOrderBernoulli_eval_one_gen {p : ℕ} [Fact p.Prime] (k : ℕ)
    {t : ℂ_[p]} (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        Polynomial.aeval (1 : ℂ_[p]) (Polynomial.higherOrderBernoulli (n + k + 1) n) *
          (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.daeheeGenKernel t ^ k) :=
  (PadicInt.hasSum_daeheeNumber_gen k ht).congr_fun fun n ↦ by
    rw [PadicInt.daeheeNumber_eq_higherOrderBernoulli_eval_one]

/-- Theorem 3 (`main.tex:189-196`, rational multinomial form): multinomial expansion
$D_n^{(k)} = \sum_{l_1 + \cdots + l_k = n} \binom{n}{l_1, \dots, l_k} D_{l_1} \cdots D_{l_k}$ of
rational higher-order Daehee numbers in terms of classical order-$1$ Daehee numbers
`daeheeNumber`. -/
theorem higherOrderDaehee_eq_sum_multinomial (n k : ℕ) :
    higherOrderDaehee k n =
      ∑ l ∈ Finset.Nat.antidiagonalTuple k n,
        (Nat.multinomial Finset.univ l : ℚ) * ∏ i : Fin k, daeheeNumber (l i) := by
  have hmk : PowerSeries.logOverX ℚ =
      PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • daeheeNumber m := by
    rw [← PowerSeries.daehee_eq_logOverX ℚ]; ext m
    rw [PowerSeries.coeff_daehee, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
      smul_eq_mul, div_eq_inv_mul]
  rw [higherOrderDaehee_def, hmk, ← smul_eq_mul]
  exact PowerSeries.factorial_smul_coeff_pow_mk daeheeNumber k n

/-- Theorem 3 (`main.tex:189-196`, multinomial identity): multinomial expansion
$D_n^{(k)} = \sum_{l_1 + \cdots + l_k = n} \binom{n}{l_1, \dots, l_k}
D_{l_1}^{(1)} \cdots D_{l_k}^{(1)}$ of higher-order Daehee numbers of the first kind on
$\mathbb{C}_p$. -/
theorem PadicInt.daeheeNumber_eq_sum_multinomial (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    PadicInt.daeheeNumber p k n =
      ∑ l ∈ Finset.Nat.antidiagonalTuple k n,
        (Nat.multinomial Finset.univ l : ℂ_[p]) * ∏ i : Fin k, PadicInt.daeheeNumber p 1 (l i) := by
  rw [PadicInt.daeheeNumber_eq_algebraMap, higherOrderDaehee_eq_sum_multinomial, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_natCast, map_prod]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [PadicInt.daeheeNumber_eq_algebraMap, higherOrderDaehee_one_left]

/-- Theorem 3 (`main.tex:189-196`; Equation (13), `eq:13`, `main.tex:181-185`): combined
multinomial and Stirling–Bernoulli equalities
$D_n^{(k)} = \sum_{l_1 + \cdots + l_k = n} \binom{n}{l_1, \dots, l_k} D_{l_1} \cdots D_{l_k} =
\sum_{l=0}^{n} S_1(n, l)\, B_l^{(k)}$ on $\mathbb{C}_p$. -/
theorem PadicInt.daeheeNumber_theorem_three (p : ℕ) [Fact p.Prime] (n k : ℕ) :
    PadicInt.daeheeNumber p k n =
      (∑ l ∈ Finset.Nat.antidiagonalTuple k n,
        (Nat.multinomial Finset.univ l : ℂ_[p]) * ∏ i : Fin k, PadicInt.daeheeNumber p 1 (l i)) ∧
    (∑ l ∈ Finset.Nat.antidiagonalTuple k n,
        (Nat.multinomial Finset.univ l : ℂ_[p]) * ∏ i : Fin k, PadicInt.daeheeNumber p 1 (l i)) =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.signedStirlingFirst n l : ℂ_[p]) * algebraMap ℚ ℂ_[p] (higherOrderBernoulli k l) :=
  ⟨PadicInt.daeheeNumber_eq_sum_multinomial p n k,
    (PadicInt.daeheeNumber_eq_sum_multinomial p n k).symm.trans
      (PadicInt.daeheeNumber_eq_sum_signedStirlingFirst_higherOrderBernoulli p n k)⟩

/-- Theorem 4 (`main.tex:211-217`, rational form): Stirling second-kind inversion
$B_m^{(k)} = \sum_{n=0}^{m} D_n^{(k)} S_2(m, n)$ expressing rational higher-order Bernoulli
numbers in terms of rational higher-order Daehee numbers of the first kind. -/
theorem higherOrderBernoulli_eq_sum_higherOrderDaehee_stirlingSecond (m k : ℕ) :
    higherOrderBernoulli k m =
      ∑ n ∈ Finset.range (m + 1), higherOrderDaehee k n * (Nat.stirlingSecond m n : ℚ) := by
  have h := congrArg (Polynomial.eval 0)
    (Polynomial.higherOrderBernoulli_eq_sum_stirlingSecond_higherOrderDaehee m k)
  rw [Polynomial.eval_zero_higherOrderBernoulli, Polynomial.eval_finsetSum] at h; rw [h]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero_higherOrderDaehee, mul_comm]

/-- Theorem 4 (`main.tex:211-217`): Stirling second-kind inversion
$B_m^{(k)} = \sum_{n=0}^{m} D_n^{(k)} S_2(m, n)$ on $\mathbb{C}_p$. -/
theorem PadicInt.higherOrderBernoulli_eq_sum_daeheeNumber_stirlingSecond (p : ℕ) [Fact p.Prime]
    (m k : ℕ) :
    algebraMap ℚ ℂ_[p] (higherOrderBernoulli k m) =
      ∑ n ∈ Finset.range (m + 1),
        PadicInt.daeheeNumber p k n * (Nat.stirlingSecond m n : ℂ_[p]) := by
  rw [higherOrderBernoulli_eq_sum_higherOrderDaehee_stirlingSecond, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_mul, map_natCast, PadicInt.daeheeNumber_eq_algebraMap]

/-- Equation (14) (`eq:14`, `main.tex:200-202`): convergent $p$-adic compositional generating
series $\sum_{n=0}^{\infty} D_n^{(k)} \frac{(\exp(t) - 1)^n}{n!} =
\left(\frac{t}{\exp(t) - 1}\right)^k$ on $\mathbb{C}_p$ for $|t|_p < p^{-1/(p-1)}$. -/
theorem PadicInt.hasSum_daeheeNumber_exp_sub_one {p : ℕ} [Fact p.Prime] (k : ℕ) {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        PadicInt.daeheeNumber p k n * ((Padic.exp t - 1) ^ n / (n.factorial : ℂ_[p])))
      (Padic.bernoulliGenKernel t ^ k) := by
  have hu : ‖Padic.exp t - 1‖ < Padic.expRadius p := by rwa [Padic.norm_exp_sub_one_eq ht]
  simpa only [Padic.daeheeGenKernel_exp_sub_one ht] using PadicInt.hasSum_daeheeNumber_gen k hu

/-- Equation (15) (`eq:15`, `main.tex:204-206`): convergent $p$-adic Stirling-rearranged generating
series $\sum_{m=0}^{\infty} \left(\sum_{n=0}^{m} D_n^{(k)} S_2(m, n)\right) \frac{t^m}{m!} =
\left(\frac{t}{\exp(t) - 1}\right)^k$ on $\mathbb{C}_p$ for $|t|_p < p^{-1/(p-1)}$. -/
theorem PadicInt.hasSum_sum_daeheeNumber_stirlingSecond {p : ℕ} [Fact p.Prime] (k : ℕ)
    {t : ℂ_[p]} (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun m : ℕ ↦
        (∑ n ∈ Finset.range (m + 1),
          PadicInt.daeheeNumber p k n * (Nat.stirlingSecond m n : ℂ_[p])) *
          (t ^ m / (m.factorial : ℂ_[p])))
      (Padic.bernoulliGenKernel t ^ k) :=
  (PadicInt.hasSum_higherOrderBernoulli_gen k ht).congr_fun fun m ↦ by
    rw [PadicInt.higherOrderBernoulli_eq_sum_daeheeNumber_stirlingSecond]

/-- Theorem 6 (`main.tex:263-270`, polynomial form): Nörlund–Carlitz polynomial identity
$D_n^{(k)}(X) = B_n^{(n + k + 1)}(X + 1)$ in $\mathbb{Q}[X]$. -/
theorem Polynomial.higherOrderDaehee_eq_higherOrderBernoulli_comp_X_add_one (n k : ℕ) :
    Polynomial.higherOrderDaehee k n =
      (Polynomial.higherOrderBernoulli (n + k + 1) n).comp (Polynomial.X + 1) := by
  apply Polynomial.funext; intro q
  have hps := congrArg (fun F : ℚ⟦X⟧ ↦ (n.factorial : ℚ) • PowerSeries.coeff n F)
    (PowerSeries.higherOrderDaeheePoly_eq_logOverX_pow_mul_binomialSeries (R := ℚ) k q)
  rw [PowerSeries.coeff_higherOrderDaeheePoly,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    PowerSeries.factorial_smul_coeff_logOverX_pow_mul_binomialSeries] at hps
  simpa [Polynomial.eval_comp] using hps

/-- Theorem 6 (`main.tex:263-270`, first equality): Nörlund–Carlitz polynomial identity
$D_n^{(k)}(x) = B_n^{(n + k + 1)}(x + 1)$ on $\mathbb{C}_p$. -/
theorem PadicInt.daeheePoly_eq_higherOrderBernoulli_add_one (p : ℕ) [Fact p.Prime]
    (n k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheePoly p k n x =
      Polynomial.aeval (x + 1) (Polynomial.higherOrderBernoulli (n + k + 1) n) := by
  rw [PadicInt.daeheePoly_eq_aeval,
    Polynomial.higherOrderDaehee_eq_higherOrderBernoulli_comp_X_add_one,
    Polynomial.aeval_comp, map_add, Polynomial.aeval_X, map_one]

/-- Theorem 6 (`main.tex:263-270`, second equality): binomial shift expansion
$D_n^{(k)}(x) = \sum_{l=0}^{n} \binom{n}{l} B_l^{(n + k + 1)} (x + 1)^{n - l}$ on $\mathbb{C}_p$. -/
theorem PadicInt.daeheePoly_eq_sum_higherOrderBernoulli_add_one_pow (p : ℕ) [Fact p.Prime]
    (n k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheePoly p k n x =
      ∑ l ∈ Finset.range (n + 1), (n.choose l : ℂ_[p]) *
        algebraMap ℚ ℂ_[p] (higherOrderBernoulli (n + k + 1) l) * (x + 1) ^ (n - l) := by
  rw [PadicInt.daeheePoly_eq_higherOrderBernoulli_add_one, Polynomial.aeval_higherOrderBernoulli]

/-- Equation (19) (`eq:19`, `main.tex:256-258`): convergent $p$-adic generating identity
$\left(\frac{\log(1 + t)}{t}\right)^k (1 + t)^x =
\sum_{n=0}^{\infty} B_n^{(n + k + 1)}(x + 1) \frac{t^n}{n!}$ on $\mathbb{C}_p$ whenever
$\max(1, \|x\|)\, \|t\| < p^{-1/(p-1)}$. -/
theorem PadicInt.hasSum_higherOrderBernoulli_add_one_gen {p : ℕ} [Fact p.Prime] (k : ℕ)
    {x t : ℂ_[p]} (h : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        Polynomial.aeval (x + 1) (Polynomial.higherOrderBernoulli (n + k + 1) n) *
          (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.daeheeGenKernel t ^ k * Padic.degenerateExp (1 : ℂ_[p]) x t) :=
  (PadicInt.hasSum_daeheePoly_gen k h).congr_fun fun n ↦ by
    rw [PadicInt.daeheePoly_eq_higherOrderBernoulli_add_one]

/-- Theorem 7 (`main.tex:286-292`): Stirling second-kind inversion
$B_m^{(k)}(x) = \sum_{n=0}^{m} S_2(m, n)\, D_n^{(k)}(x)$ on $\mathbb{C}_p$. -/
theorem PadicInt.higherOrderBernoulli_aeval_eq_sum_stirlingSecond_daeheePoly (p : ℕ)
    [Fact p.Prime] (m k : ℕ) (x : ℂ_[p]) :
    Polynomial.aeval x (Polynomial.higherOrderBernoulli k m) =
      ∑ n ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m n : ℂ_[p]) * PadicInt.daeheePoly p k n x := by
  rw [Polynomial.higherOrderBernoulli_eq_sum_stirlingSecond_higherOrderDaehee m k, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [map_mul, Polynomial.aeval_C, map_natCast, PadicInt.daeheePoly_eq_aeval]

/-- Equation (21) (`eq:21`, `main.tex:278-281`): convergent $p$-adic compositional generating
series $\sum_{n=0}^{\infty} D_n^{(k)}(x) \frac{(\exp(t) - 1)^n}{n!} =
\left(\frac{t}{\exp(t) - 1}\right)^k \exp(x t)$ on $\mathbb{C}_p$ whenever
$\max(1, \|x\|)\, \|t\| < p^{-1/(p-1)}$. -/
theorem PadicInt.hasSum_daeheePoly_exp_sub_one {p : ℕ} [Fact p.Prime] (k : ℕ) {x t : ℂ_[p]}
    (h : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦
        PadicInt.daeheePoly p k n x * ((Padic.exp t - 1) ^ n / (n.factorial : ℂ_[p])))
      (Padic.bernoulliGenKernel t ^ k * Padic.exp (x * t)) := by
  have ht : ‖t‖ < Padic.expRadius p :=
    (le_mul_of_one_le_left (norm_nonneg t) (le_max_left 1 ‖x‖)).trans_lt h
  have hu : max 1 ‖x‖ * ‖Padic.exp t - 1‖ < Padic.expRadius p := by
    rwa [Padic.norm_exp_sub_one_eq ht]
  have hdeg : Padic.degenerateExp (1 : ℂ_[p]) x (Padic.exp t - 1) = Padic.exp (x * t) := by
    rw [Padic.degenerateExp_eq_exp_mul_degLog (by rwa [norm_one, max_comm]),
      Padic.degLog_one_exp_sub_one ht]
  simpa only [Padic.daeheeGenKernel_exp_sub_one ht, hdeg] using PadicInt.hasSum_daeheePoly_gen k hu

/-- Equation (20) (`eq:20`, `main.tex:274-276`): convergent $p$-adic Stirling-rearranged polynomial
generating series
$\sum_{m=0}^{\infty} \left(\sum_{n=0}^{m} S_2(m, n)\, D_n^{(k)}(x)\right) \frac{t^m}{m!} =
\left(\frac{t}{\exp(t) - 1}\right)^k \exp(x t)$ on $\mathbb{C}_p$ whenever
$\max(1, \|x\|)\, \|t\| < p^{-1/(p-1)}$. -/
theorem PadicInt.hasSum_sum_stirlingSecond_daeheePoly {p : ℕ} [Fact p.Prime] (k : ℕ)
    {x t : ℂ_[p]} (h : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun m : ℕ ↦
        (∑ n ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m n : ℂ_[p]) * PadicInt.daeheePoly p k n x) *
          (t ^ m / (m.factorial : ℂ_[p])))
      (Padic.bernoulliGenKernel t ^ k * Padic.exp (x * t)) :=
  (PadicInt.hasSum_higherOrderBernoulliPoly_gen k h).congr_fun fun m ↦ by
    rw [PadicInt.higherOrderBernoulli_aeval_eq_sum_stirlingSecond_daeheePoly]

end FirstKindMainTheorems

end Papers.arxiv_1310_4637
