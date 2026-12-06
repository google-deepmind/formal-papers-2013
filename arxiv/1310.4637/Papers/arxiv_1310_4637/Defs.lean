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

public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.VolkenbornIntegral

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Higher-Order Daehee Numbers, Polynomials, and $p$-Adic Generating Functions

This module formalizes the foundational definitions, Volkenborn integral representations,
multivariate reflection bridges, and convergent $p$-adic exponential generating functions on
$\mathbb{C}_p$ from Dae San Kim and Taekyun Kim, *Higher-Order Daehee numbers and polynomials*
(`arXiv:1310.4637v1`).

For any prime $p$, higher-order Daehee numbers $D_n^{(k)}$ and polynomials $D_n^{(k)}(x)$ of the
first kind, together with higher-order Daehee numbers $\widehat{D}_n^{(k)}$ and polynomials
$\widehat{D}_n^{(k)}(x)$ of the second kind, are defined directly on $\mathbb{C}_p$ as $k$-fold
$p$-adic Volkenborn integrals (`PadicInt.iteratedVolkenbornIntegral`) of falling and rising
Pochhammer polynomials over $\mathbb{Z}_p^k$.

## Main declarations

- **Stirling and Pochhammer preliminaries**:
  - `Nat.neg_one_pow_mul_signedStirlingFirst`: sign relation
    $(-1)^{n - l} S_1(n, l) = \genfrac{[}{]}{0pt}{}{n}{l}$ for all $n, l \in \mathbb{N}$.
  - `Polynomial.eval_ascPochhammer_eq_neg_one_pow_descPochhammer`,
    `Polynomial.eval_ascPochhammer_eq_sum_signedStirlingFirst`,
    `Polynomial.eval_descPochhammer_eq_sum_signedStirlingFirst`,
    `Polynomial.eval_descPochhammer_eq_degenerateDescFactorial_one`: rising and falling Pochhammer
    expansions and connection to `degenerateDescFactorial`.
  - `Padic.hasSum_stirlingSecond_exp_sub_one_pow`,
    `Padic.hasSum_stirlingSecond_shift_exp_sub_one_pow`: convergent $p$-adic generating series of
    Stirling numbers of the second kind on $|t|_p < p^{-1/(p-1)}$.
- **Higher-order Daehee numbers and polynomials on $\mathbb{C}_p$**:
  - `PadicInt.daeheeNumber`, `PadicInt.daeheePoly`, `PadicInt.daeheeSecondNumber`,
    `PadicInt.daeheeSecondPoly`: genuine $k$-fold Volkenborn integral definitions on
    $\mathbb{C}_p$, together with `PadicInt.IteratedVolkenbornIntegrable` witnesses and
    `Ring.choose` factorial-divided integral representations
    (`PadicInt.daeheePoly_div_factorial_eq_iteratedVolkenbornIntegral_choose`,
    `PadicInt.daeheeSecondPoly_div_factorial_eq_iteratedVolkenbornIntegral_choose`,
    `PadicInt.daeheeSecondPoly_div_factorial_eq_iteratedVolkenbornIntegral_choose_shift`).
- **Multivariate Volkenborn reflection bridge**:
  - `PadicInt.iteratedVolkenbornIntegral_eval_neg_sum`: for every $P \in \mathbb{C}_p[X]$,
    $\int_{\mathbb{Z}_p^k} P(-x_1 - \cdots - x_k) =
    \int_{\mathbb{Z}_p^k} P(x_1 + \cdots + x_k + k)$.
  - `PadicInt.daeheeSecondPoly_eq_neg_one_pow_mul_daeheePoly`,
    `PadicInt.neg_one_pow_mul_daeheeSecondPoly`,
    `PadicInt.daeheeSecondNumber_eq_neg_one_pow_mul_daeheePoly`: exact reductions of second-kind
    higher-order Daehee polynomials and numbers to shifted first-kind polynomials.
- **$p$-adic generating kernels and convergent generating series**:
  - `Padic.daeheeGenKernel`, `Padic.daeheeSecondGenKernel`: removable-singularity $p$-adic kernels
    $\frac{\log(1 + t)}{t}$ and $\frac{(1 - t)\log(1 - t)}{-t}$ on $\mathbb{C}_p$.
  - `PadicInt.volkenbornIntegral_one_add_pow`, `PadicInt.volkenbornIntegral_one_add_pow_of_ne_zero`,
    `PadicInt.iteratedVolkenbornIntegral_one_add_pow_add`,
    `PadicInt.iteratedVolkenbornIntegral_one_add_pow`: evaluation of $1$-fold and $k$-fold
    Volkenborn integrals of $(1 + t)^{x_1 + \cdots + x_k + x}$.
  - `PadicInt.hasSum_daeheePoly_gen`, `PadicInt.hasSum_daeheeNumber_gen`,
    `PadicInt.hasSum_daeheeNumber_gen_iteratedVolkenbornIntegral`,
    `PadicInt.hasSum_daeheeSecondPoly_gen`, `PadicInt.hasSum_daeheeSecondNumber_gen`: convergent
    $p$-adic exponential generating functions on $\mathbb{C}_p$.

## Source correspondence

Source: Dae San Kim and Taekyun Kim, *Higher-Order Daehee numbers and polynomials*,
`arXiv:1310.4637v1` (all declarations below live in `namespace Papers.arxiv_1310_4637`):
- Equation (2) (`eq:2`, `main.tex:61-63`): `PadicInt.hasSum_daeheePoly_gen` (at $k = 1$).
- Equations (3)–(4) (`eq:3` at `main.tex:76-78`, `eq:4` at `main.tex:83-85`):
  `PadicInt.volkenbornIntegral`, `PadicInt.ContDiffOne.volkenbornIntegral_shift_sub`
  (imported from `PaperLib` and used to prove Equation (9)).
- Equation (5) (`eq:5`, `main.tex:89-92`, and rising factorial display `main.tex:96-99`):
  `Nat.neg_one_pow_mul_signedStirlingFirst`,
  `Polynomial.eval_descPochhammer_eq_sum_signedStirlingFirst`,
  `Polynomial.eval_ascPochhammer_eq_neg_one_pow_descPochhammer`,
  `Polynomial.eval_ascPochhammer_eq_sum_signedStirlingFirst`,
  `Polynomial.eval_descPochhammer_eq_degenerateDescFactorial_one`.
- Equation (6) (`eq:6`, `main.tex:104-107`): `Padic.hasSum_stirlingSecond_exp_sub_one_pow`,
  `Padic.hasSum_stirlingSecond_shift_exp_sub_one_pow`.
- Equation (7) (`eq:7`, `main.tex:121-123`): `PadicInt.daeheeNumber`, `PadicInt.daeheeNumber_def`,
  `PadicInt.iteratedVolkenbornIntegrable_daeheeNumber`.
- Equations (8)–(10) (`eq:8` at `main.tex:128-132`, `eq:9` at `main.tex:136-138`, `eq:10` at
  `main.tex:142-144`): `Padic.daeheeGenKernel`, `PadicInt.volkenbornIntegral_one_add_pow`,
  `PadicInt.volkenbornIntegral_one_add_pow_of_ne_zero`,
  `PadicInt.iteratedVolkenbornIntegral_one_add_pow`,
  `PadicInt.hasSum_daeheeNumber_gen_iteratedVolkenbornIntegral`,
  `PadicInt.hasSum_daeheeNumber_gen`.
- Equation (16) (`eq:16`, `main.tex:222-224`): `PadicInt.daeheePoly`, `PadicInt.daeheePoly_def`,
  `PadicInt.iteratedVolkenbornIntegrable_daeheePoly`,
  `PadicInt.daeheePoly_div_factorial_eq_iteratedVolkenbornIntegral_choose`.
- Equation (18) (`eq:18`, `main.tex:247-252`):
  `PadicInt.iteratedVolkenbornIntegral_one_add_pow_add`, `PadicInt.hasSum_daeheePoly_gen`.
- Equation (22) (`eq:22`, `main.tex:297-303`): `PadicInt.daeheeSecondNumber`,
  `PadicInt.daeheeSecondNumber_def`, `PadicInt.iteratedVolkenbornIntegrable_daeheeSecondNumber`,
  `PadicInt.daeheeSecondNumber_eq_neg_one_pow_mul_daeheePoly`.
- Equation (24) (`eq:24`, `main.tex:335-340`): `Padic.daeheeSecondGenKernel`,
  `PadicInt.hasSum_daeheeSecondNumber_gen`.
- Equation (27) (`eq:27`, `main.tex:367-369`): `PadicInt.daeheeSecondPoly`,
  `PadicInt.daeheeSecondPoly_def`, `PadicInt.iteratedVolkenbornIntegrable_daeheeSecondPoly`,
  `PadicInt.daeheeSecondPoly_eq_neg_one_pow_mul_daeheePoly`,
  `PadicInt.neg_one_pow_mul_daeheeSecondPoly`.
- Equation (30) (`eq:30`, `main.tex:391-396`): `PadicInt.hasSum_daeheeSecondPoly_gen`.
- Equation (35) (`eq:35`, `main.tex:464-470`):
  `PadicInt.daeheeSecondPoly_div_factorial_eq_iteratedVolkenbornIntegral_choose`,
  `PadicInt.daeheeSecondPoly_div_factorial_eq_iteratedVolkenbornIntegral_choose_shift`.
-/

public section

namespace Papers.arxiv_1310_4637

open Finset Filter Topology
open scoped Nat Polynomial PowerSeries

/-! ### 1. Stirling numbers, Pochhammer polynomials, and $p$-adic Stirling generating series -/

namespace Nat

/-- Sign-cancellation relation $(-1)^{n - l} S_1(n, l) = \genfrac{[}{]}{0pt}{}{n}{l}$ between signed
and unsigned Stirling numbers of the first kind across all $n, l \in \mathbb{N}$ (including $n < l$,
where both sides vanish). -/
@[simp, grind =]
theorem neg_one_pow_mul_signedStirlingFirst (n l : ℕ) :
    (-1 : ℤ) ^ (n - l) * Nat.signedStirlingFirst n l = (Nat.stirlingFirst n l : ℤ) := by
  rw [Nat.signedStirlingFirst_def, ← mul_assoc, ← mul_pow]; norm_num

end Nat

namespace Polynomial

open _root_.Polynomial

/-- Evaluation reflection identity $x^{(n)} = (-1)^n (-x)_n$ relating rising and falling Pochhammer
polynomials over any commutative ring $R$. -/
theorem eval_ascPochhammer_eq_neg_one_pow_descPochhammer {R : Type*} [CommRing R] (n : ℕ)
    (x : R) :
    (ascPochhammer R n).eval x = (-1 : R) ^ n * (descPochhammer R n).eval (-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_right, descPochhammer_succ_right, eval_mul, eval_add, eval_sub,
      eval_X, eval_natCast, ih, pow_succ]
    ring

/-- Equation (5) (`eq:5`, `main.tex:89-92`): monomial expansion
$(x)_n = \sum_{l=0}^{n} S_1(n, l)\, x^l$ of the evaluated falling Pochhammer polynomial over any
commutative ring $R$. -/
theorem eval_descPochhammer_eq_sum_signedStirlingFirst {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (descPochhammer R n).eval x =
      ∑ l ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n l : R) * x ^ l := by
  rw [descPochhammer_eq_sum_C_signedStirlingFirst R n, eval_finsetSum]
  exact Finset.sum_congr rfl fun l _ ↦ by simp

/-- Monomial expansion $x^{(n)} = \sum_{l=0}^{n} (-1)^{n - l} S_1(n, l)\, x^l$ (`main.tex:96-99`)
of the evaluated rising Pochhammer polynomial over any commutative ring $R$. -/
theorem eval_ascPochhammer_eq_sum_signedStirlingFirst {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x =
      ∑ l ∈ Finset.range (n + 1),
        (((-1 : ℤ) ^ (n - l) * Nat.signedStirlingFirst n l : ℤ) : R) * x ^ l := by
  rw [ascPochhammer_eq_sum_C_stirlingFirst R n, eval_finsetSum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Nat.neg_one_pow_mul_signedStirlingFirst]; simp

/-- Agreement between the evaluated falling Pochhammer polynomial $(x)_n$ and the degenerate
falling factorial $(x)_{n, 1}$ at parameter $\lambda = 1$ over any commutative ring $R$. -/
theorem eval_descPochhammer_eq_degenerateDescFactorial_one {R : Type*} [CommRing R] (x : R)
    (n : ℕ) : (descPochhammer R n).eval x = degenerateDescFactorial (1 : R) x n :=
  (degenerateDescFactorial_one_left x n).symm

end Polynomial

namespace Padic

open _root_.Padic

/-- Equation (6) (`eq:6`, `main.tex:104-107`): analytic $p$-adic exponential generating series
$(e^t - 1)^n = \sum_{l=0}^{\infty} n!\, S_2(l, n) \frac{t^l}{l!}$ for Stirling numbers of the second
kind on $\mathbb{C}_p$ inside $|t|_p < p^{-1/(p-1)}$. -/
theorem hasSum_stirlingSecond_exp_sub_one_pow {p : ℕ} [Fact p.Prime] (n : ℕ) {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun l : ℕ ↦
        (n.factorial : ℂ_[p]) * (Nat.stirlingSecond l n : ℂ_[p]) * (t ^ l / (l.factorial : ℂ_[p])))
      ((Padic.exp t - 1) ^ n) := by
  have hsub : PowerSeries.IsBoundedPadic (expRadius p) (PowerSeries.exp ℂ_[p] - 1) :=
    (isBoundedPadic_exp (p := p)).sub expRadius_pos.le (PowerSeries.IsBoundedPadic.one _)
  have hpow : PowerSeries.IsBoundedPadic (expRadius p) ((PowerSeries.exp ℂ_[p] - 1) ^ n) :=
    hsub.pow expRadius_pos.le n
  have heval : PowerSeries.ultrametricEval ((PowerSeries.exp ℂ_[p] - 1) ^ n) t =
      (Padic.exp t - 1) ^ n := by
    rw [PowerSeries.ultrametricEval_pow hsub ht n,
      PowerSeries.ultrametricEval_sub (isBoundedPadic_exp (p := p))
        (PowerSeries.IsBoundedPadic.one _) ht,
      ← exp_eq_ultrametricEval t, PowerSeries.ultrametricEval_one]
  rw [← heval]
  refine (hpow.hasSum ht).congr_fun fun l ↦ ?_
  rw [PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, map_div₀, map_natCast, map_natCast]
  ring

/-- Equation (6) (`eq:6`, `main.tex:104-107`, shifted form): shifted-index $p$-adic exponential
generating series $(e^t - 1)^n = \sum_{l=0}^{\infty} \frac{n!}{(l + n)!} S_2(l + n, n)\, t^{l + n}$
on $\mathbb{C}_p$ inside $|t|_p < p^{-1/(p-1)}$. -/
theorem hasSum_stirlingSecond_shift_exp_sub_one_pow {p : ℕ} [Fact p.Prime] (n : ℕ) {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun l : ℕ ↦ ((n.factorial : ℂ_[p]) / ((l + n).factorial : ℂ_[p])) *
        (Nat.stirlingSecond (l + n) n : ℂ_[p]) * t ^ (l + n))
      ((Padic.exp t - 1) ^ n) := by
  have hshift := (hasSum_nat_add_iff' n).mpr (hasSum_stirlingSecond_exp_sub_one_pow n ht)
  rw [Finset.sum_eq_zero (fun l hl ↦ by
    rw [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.mp hl), Nat.cast_zero, mul_zero,
      zero_mul]), sub_zero] at hshift
  exact hshift.congr_fun fun l ↦ by ring

end Padic

/-! ### 2. Higher-order Daehee numbers and polynomials via $k$-fold Volkenborn integrals -/

namespace PadicInt

open _root_.PadicInt

section Helpers
private noncomputable def mulLeftPadicComplexCLM {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) :
    ℂ_[p] →L[ℚ_[p]] ℂ_[p] :=
  ⟨LinearMap.mulLeft ℚ_[p] c, continuous_const.mul continuous_id⟩
private lemma volkenbornIntegrable_const_mul {p : ℕ} [Fact p.Prime] (c : ℂ_[p])
    {f : ℤ_[p] → ℂ_[p]} (hf : VolkenbornIntegrable f) : VolkenbornIntegrable (fun x ↦ c * f x) :=
  hf.map (mulLeftPadicComplexCLM c)
private lemma volkenbornIntegral_const_mul {p : ℕ} [Fact p.Prime] (c : ℂ_[p])
    {f : ℤ_[p] → ℂ_[p]} (hf : VolkenbornIntegrable f) :
    volkenbornIntegral (fun x ↦ c * f x) = c * volkenbornIntegral f :=
  ((mulLeftPadicComplexCLM c).map_volkenbornIntegral hf).symm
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
private lemma ringChoose_eq_eval_descPochhammer_div {K : Type*} [Field K] [CharZero K]
    [BinomialRing K] (a : K) (n : ℕ) :
    Ring.choose a n = (descPochhammer K n).eval a / (n.factorial : K) := by
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hn, mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    smeval_descPochhammer_int_eq_eval]
private lemma ringChoose_shift_eq_eval_ascPochhammer_div {K : Type*} [Field K] [CharZero K]
    [BinomialRing K] (a : K) (n : ℕ) :
    Ring.choose (a + (n : K) - 1) n = (ascPochhammer K n).eval a / (n.factorial : K) := by
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← Ring.multichoose_eq, eq_div_iff hn, mul_comm, ← nsmul_eq_mul,
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
end Helpers

/-- Iterated Volkenborn integrability of $P(x_1 + \cdots + x_k)$ on $\mathbb{Z}_p^k$ for every
polynomial $P \in \mathbb{C}_p[X]$. -/
theorem iteratedVolkenbornIntegrable_eval_sum (p : ℕ) [Fact p.Prime] (k : ℕ) (P : ℂ_[p][X]) :
    IteratedVolkenbornIntegrable k
      (fun xs : Fin k → ℤ_[p] ↦ P.eval (∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p]))) := by
  refine ((IteratedVolkenbornIntegrable.sum (Finset.range (P.natDegree + 1)) fun i _ ↦
    iteratedVolkenbornIntegrable_const_mul (P.coeff i)
      (iteratedVolkenbornIntegrable_add_sum_pow k 0 i)).1).congr fun xs ↦ ?_
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [zero_add]

/-- Equation (7) (`eq:7`, `main.tex:121-123`): the higher-order Daehee number of the first kind
$D_n^{(k)} \in \mathbb{C}_p$, defined as the $k$-fold $p$-adic Volkenborn integral
$\int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p} (x_1 + \cdots + x_k)_n\,
d\mu(x_1) \cdots d\mu(x_k)$. -/
noncomputable def daeheeNumber (p : ℕ) [Fact p.Prime] (k n : ℕ) : ℂ_[p] :=
  PadicInt.iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
    (descPochhammer ℂ_[p] n).eval (∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p]))

/-- Definitional unfolding of `PadicInt.daeheeNumber`. -/
theorem daeheeNumber_def (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    daeheeNumber p k n = PadicInt.iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] n).eval (∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) := by
  rfl

/-- Equation (16) (`eq:16`, `main.tex:222-224`): the higher-order Daehee polynomial of the first
kind $D_n^{(k)}(x) \in \mathbb{C}_p$, defined as
$\int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p} (x_1 + \cdots + x_k + x)_n\,
d\mu(x_1) \cdots d\mu(x_k)$. -/
noncomputable def daeheePoly (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) : ℂ_[p] :=
  PadicInt.iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
    (descPochhammer ℂ_[p] n).eval ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x)

/-- Definitional unfolding of `PadicInt.daeheePoly`. -/
theorem daeheePoly_def (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) :
    daeheePoly p k n x = PadicInt.iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] n).eval
        ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x) := by
  rfl

/-- Equation (22) (`eq:22`, `main.tex:297-303`): the higher-order Daehee number of the second kind
$\widehat{D}_n^{(k)} \in \mathbb{C}_p$, defined as
$(-1)^n \int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p} (-x_1 - \cdots - x_k)_n\,
d\mu(x_1) \cdots d\mu(x_k)$. -/
noncomputable def daeheeSecondNumber (p : ℕ) [Fact p.Prime] (k n : ℕ) : ℂ_[p] :=
  (-1 : ℂ_[p]) ^ n * PadicInt.iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
    (descPochhammer ℂ_[p] n).eval (-∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p]))

/-- Definitional unfolding of `PadicInt.daeheeSecondNumber`. -/
theorem daeheeSecondNumber_def (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    daeheeSecondNumber p k n =
      (-1 : ℂ_[p]) ^ n * PadicInt.iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
        (descPochhammer ℂ_[p] n).eval (-∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) := by
  rfl

/-- Equation (27) (`eq:27`, `main.tex:367-369`): the higher-order Daehee polynomial of the second
kind $\widehat{D}_n^{(k)}(x) \in \mathbb{C}_p$, defined as
$\int_{\mathbb{Z}_p} \cdots \int_{\mathbb{Z}_p} (x_1 + \cdots + x_k - x)^{(n)}\,
d\mu(x_1) \cdots d\mu(x_k)$. -/
noncomputable def daeheeSecondPoly (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) : ℂ_[p] :=
  PadicInt.iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
    (ascPochhammer ℂ_[p] n).eval ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) - x)

/-- Definitional unfolding of `PadicInt.daeheeSecondPoly`. -/
theorem daeheeSecondPoly_def (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) :
    daeheeSecondPoly p k n x = PadicInt.iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
      (ascPochhammer ℂ_[p] n).eval ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) - x) := by
  rfl

/-- Iterated Volkenborn integrability of the integrand of `PadicInt.daeheeNumber`. -/
theorem iteratedVolkenbornIntegrable_daeheeNumber (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] n).eval (∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) :=
  iteratedVolkenbornIntegrable_eval_sum p k (descPochhammer ℂ_[p] n)

/-- Iterated Volkenborn integrability of the integrand of `PadicInt.daeheePoly`. -/
theorem iteratedVolkenbornIntegrable_daeheePoly (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) :
    IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] n).eval ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x) :=
  (iteratedVolkenbornIntegrable_eval_sum p k
    ((descPochhammer ℂ_[p] n).comp (Polynomial.X + Polynomial.C x))).congr fun _ ↦ by simp

/-- Iterated Volkenborn integrability of the integrand of `PadicInt.daeheeSecondNumber`. -/
theorem iteratedVolkenbornIntegrable_daeheeSecondNumber (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] n).eval (-∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) :=
  (iteratedVolkenbornIntegrable_eval_sum p k
    ((descPochhammer ℂ_[p] n).comp (-Polynomial.X))).congr fun _ ↦ by simp

/-- Iterated Volkenborn integrability of the integrand of `PadicInt.daeheeSecondPoly`. -/
theorem iteratedVolkenbornIntegrable_daeheeSecondPoly (p : ℕ) [Fact p.Prime] (k n : ℕ)
    (x : ℂ_[p]) :
    IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      (ascPochhammer ℂ_[p] n).eval ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) - x) :=
  (iteratedVolkenbornIntegrable_eval_sum p k
    ((ascPochhammer ℂ_[p] n).comp (Polynomial.X - Polynomial.C x))).congr fun _ ↦ by simp

@[simp, grind =] theorem daeheeNumber_zero_right (p : ℕ) [Fact p.Prime] (k : ℕ) :
    daeheeNumber p k 0 = 1 := by simp [daeheeNumber_def]
@[simp, grind =] theorem daeheePoly_zero_right (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p]) :
    daeheePoly p k 0 x = 1 := by simp [daeheePoly_def]
@[simp, grind =] theorem daeheeSecondNumber_zero_right (p : ℕ) [Fact p.Prime] (k : ℕ) :
    daeheeSecondNumber p k 0 = 1 := by simp [daeheeSecondNumber_def]
@[simp, grind =] theorem daeheeSecondPoly_zero_right (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p]) :
    daeheeSecondPoly p k 0 x = 1 := by simp [daeheeSecondPoly_def]
@[simp, grind =] theorem daeheePoly_zero (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    daeheePoly p k n 0 = daeheeNumber p k n := by
  rw [daeheePoly_def, daeheeNumber_def]
  exact iteratedVolkenbornIntegral_congr fun _ ↦ by rw [add_zero]
@[simp, grind =] theorem daeheeSecondPoly_zero (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    daeheeSecondPoly p k n 0 = daeheeSecondNumber p k n := by
  rw [daeheeSecondPoly_def, daeheeSecondNumber_def, ← iteratedVolkenbornIntegral_const_mul
    ((-1 : ℂ_[p]) ^ n) (iteratedVolkenbornIntegrable_daeheeSecondNumber p k n)]
  exact iteratedVolkenbornIntegral_congr fun _ ↦ by
    rw [sub_zero, Polynomial.eval_ascPochhammer_eq_neg_one_pow_descPochhammer]
@[simp, grind =] theorem daeheeNumber_zero_left (p : ℕ) [Fact p.Prime] (n : ℕ) :
    daeheeNumber p 0 n = (descPochhammer ℂ_[p] n).eval 0 := by simp [daeheeNumber_def]
@[simp, grind =] theorem daeheePoly_zero_left (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ℂ_[p]) :
    daeheePoly p 0 n x = (descPochhammer ℂ_[p] n).eval x := by simp [daeheePoly_def]
@[simp, grind =] theorem daeheeSecondPoly_zero_left (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ℂ_[p]) :
    daeheeSecondPoly p 0 n x = (ascPochhammer ℂ_[p] n).eval (-x) := by simp [daeheeSecondPoly_def]
@[simp, grind =] theorem daeheeSecondNumber_zero_left (p : ℕ) [Fact p.Prime] (n : ℕ) :
    daeheeSecondNumber p 0 n = (ascPochhammer ℂ_[p] n).eval 0 := by
  rw [← daeheeSecondPoly_zero, daeheeSecondPoly_zero_left, neg_zero]

/-- Binomial-coefficient integral representation
$\frac{D_n^{(k)}(x)}{n!} = \int_{\mathbb{Z}_p^k} \binom{x_1 + \cdots + x_k + x}{n}\,
d\mu(x_1) \cdots d\mu(x_k)$ via `Ring.choose`. -/
theorem daeheePoly_div_factorial_eq_iteratedVolkenbornIntegral_choose (p : ℕ) [Fact p.Prime]
    (k n : ℕ) (x : ℂ_[p]) :
    daeheePoly p k n x / (n.factorial : ℂ_[p]) =
      iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
        Ring.choose ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x) n := by
  rw [daeheePoly_def, div_eq_inv_mul, ← iteratedVolkenbornIntegral_const_mul
    (n.factorial : ℂ_[p])⁻¹ (iteratedVolkenbornIntegrable_daeheePoly p k n x)]
  exact iteratedVolkenbornIntegral_congr fun _ ↦ by
    rw [ringChoose_eq_eval_descPochhammer_div, div_eq_inv_mul]

/-- Binomial-coefficient integral representation
$\frac{\widehat{D}_n^{(k)}(x)}{n!} = (-1)^n \int_{\mathbb{Z}_p^k}
\binom{x - x_1 - \cdots - x_k}{n}\, d\mu(x_1) \cdots d\mu(x_k)$ via `Ring.choose`. -/
theorem daeheeSecondPoly_div_factorial_eq_iteratedVolkenbornIntegral_choose (p : ℕ) [Fact p.Prime]
    (k n : ℕ) (x : ℂ_[p]) :
    daeheeSecondPoly p k n x / (n.factorial : ℂ_[p]) =
      (-1 : ℂ_[p]) ^ n * iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
        Ring.choose (x - ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) n := by
  have hpoly : IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] n).eval (x - ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) :=
    (iteratedVolkenbornIntegrable_eval_sum p k
      ((descPochhammer ℂ_[p] n).comp (Polynomial.C x - Polynomial.X))).congr fun _ ↦ by simp
  have hint : IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      Ring.choose (x - ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) n :=
    (iteratedVolkenbornIntegrable_const_mul (n.factorial : ℂ_[p])⁻¹ hpoly).congr fun _ ↦ by
      rw [ringChoose_eq_eval_descPochhammer_div, div_eq_inv_mul]
  rw [daeheeSecondPoly_def, div_eq_inv_mul,
    ← iteratedVolkenbornIntegral_const_mul (n.factorial : ℂ_[p])⁻¹
      (iteratedVolkenbornIntegrable_daeheeSecondPoly p k n x),
    ← iteratedVolkenbornIntegral_const_mul ((-1 : ℂ_[p]) ^ n) hint]
  refine iteratedVolkenbornIntegral_congr fun _ ↦ ?_
  rw [Polynomial.eval_ascPochhammer_eq_neg_one_pow_descPochhammer, neg_sub,
    ringChoose_eq_eval_descPochhammer_div, div_eq_inv_mul]; ring

/-- Equation (35) (`eq:35`, `main.tex:464-470`): shifted binomial-coefficient integral
representation
$\frac{\widehat{D}_n^{(k)}(x)}{n!} = \int_{\mathbb{Z}_p^k}
\binom{x_1 + \cdots + x_k - x + n - 1}{n}\, d\mu(x_1) \cdots d\mu(x_k)$ via `Ring.choose`. -/
theorem daeheeSecondPoly_div_factorial_eq_iteratedVolkenbornIntegral_choose_shift (p : ℕ)
    [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) :
    daeheeSecondPoly p k n x / (n.factorial : ℂ_[p]) =
      iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
        Ring.choose
          ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) - x + (n : ℂ_[p]) - 1) n := by
  rw [daeheeSecondPoly_def, div_eq_inv_mul, ← iteratedVolkenbornIntegral_const_mul
    (n.factorial : ℂ_[p])⁻¹ (iteratedVolkenbornIntegrable_daeheeSecondPoly p k n x)]
  exact iteratedVolkenbornIntegral_congr fun _ ↦ by
    rw [ringChoose_shift_eq_eval_ascPochhammer_div, div_eq_inv_mul]

/-! ### 3. Fundamental multivariate Volkenborn reflection bridge -/

private noncomputable abbrev padicSum {p : ℕ} [Fact p.Prime] (k : ℕ) (xs : Fin k → ℤ_[p]) :
    ℂ_[p] :=
  ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])

private lemma padicSum_cons {p : ℕ} [Fact p.Prime] {k : ℕ} (x : ℤ_[p]) (xs : Fin k → ℤ_[p]) :
    padicSum (k + 1) (Fin.cons x xs) = algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) + padicSum k xs := by
  rw [padicSum, Fin.sum_univ_succ]; simp

private lemma contDiffOne_iteratedVolkenbornIntegral_eval_add (p : ℕ) [Fact p.Prime] (k : ℕ)
    (P : ℂ_[p][X]) (y : ℂ_[p]) :
    ContDiffOne (fun x : ℤ_[p] ↦ iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
      P.eval (padicSum k xs + y + algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]))) := by
  have hX : ContDiffOne (fun x : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) := by
    simpa only [Polynomial.aeval_X] using
      ContDiffOne.aeval_polynomial (p := p) (Polynomial.X : ℂ_[p][X])
  let c : ℕ → ℕ → ℂ_[p] := fun m j ↦ P.coeff m * (m.choose j : ℂ_[p]) *
    iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦ (y + padicSum k xs) ^ (m - j)
  have hmem : (∑ m ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (m + 1),
      (fun _ : ℤ_[p] ↦ c m j) * (fun x : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) ^ j) ∈
      contDiffOneSubalgebra p ℂ_[p] :=
    Subalgebra.sum_mem _ fun m _ ↦ Subalgebra.sum_mem _ fun j _ ↦
      mem_contDiffOneSubalgebra.mpr ((ContDiffOne.const (c m j)).mul (hX.pow j))
  rw [mem_contDiffOneSubalgebra] at hmem
  convert hmem using 1; funext x; simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
  have hexp : ∀ xs : Fin k → ℤ_[p],
      P.eval (padicSum k xs + y + algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) =
      ∑ m ∈ Finset.range (P.natDegree + 1), ∑ j ∈ Finset.range (m + 1),
        (P.coeff m * (m.choose j : ℂ_[p]) * (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) ^ j) *
          (y + padicSum k xs) ^ (m - j) := fun xs ↦ by
    rw [Polynomial.eval_eq_sum_range]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show padicSum k xs + y + algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) =
        algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) + (y + padicSum k xs) by ring, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [iteratedVolkenbornIntegral_congr hexp,
    iteratedVolkenbornIntegral_sum (Finset.range (P.natDegree + 1)) fun m _ ↦
      (IteratedVolkenbornIntegrable.sum (Finset.range (m + 1)) fun j _ ↦
        iteratedVolkenbornIntegrable_const_mul _
          (iteratedVolkenbornIntegrable_add_sum_pow k y (m - j))).1]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedVolkenbornIntegral_sum (Finset.range (m + 1)) fun j _ ↦
    iteratedVolkenbornIntegrable_const_mul _
      (iteratedVolkenbornIntegrable_add_sum_pow k y (m - j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedVolkenbornIntegral_const_mul _
    (iteratedVolkenbornIntegrable_add_sum_pow k y (m - j))]
  dsimp only [c, padicSum]; ring

/-- Multivariate $p$-adic Volkenborn reflection identity: for every polynomial
$P \in \mathbb{C}_p[X]$ and every $k \in \mathbb{N}$,
$\int_{\mathbb{Z}_p^k} P(-x_1 - \cdots - x_k)\, d\mu(x_1) \cdots d\mu(x_k) =
\int_{\mathbb{Z}_p^k} P(x_1 + \cdots + x_k + k)\, d\mu(x_1) \cdots d\mu(x_k)$. -/
theorem iteratedVolkenbornIntegral_eval_neg_sum (p : ℕ) [Fact p.Prime] (k : ℕ) (P : ℂ_[p][X]) :
    PadicInt.iteratedVolkenbornIntegral k
        (fun xs : Fin k → ℤ_[p] ↦ P.eval (-∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p]))) =
      PadicInt.iteratedVolkenbornIntegral k
        (fun xs : Fin k → ℤ_[p] ↦
          P.eval ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + (k : ℂ_[p]))) := by
  change (iteratedVolkenbornIntegral k fun xs ↦ P.eval (-padicSum k xs)) =
    iteratedVolkenbornIntegral k fun xs ↦ P.eval (padicSum k xs + (k : ℂ_[p]))
  induction k generalizing P with
  | zero => simp [padicSum]
  | succ k ih =>
    rw [iteratedVolkenbornIntegral_succ, iteratedVolkenbornIntegral_succ]
    have hinner : ∀ x : ℤ_[p],
        (iteratedVolkenbornIntegral k fun xs ↦ P.eval (-padicSum (k + 1) (Fin.cons x xs))) =
        iteratedVolkenbornIntegral k fun xs ↦
          P.eval (padicSum k xs + (k : ℂ_[p]) + algebraMap ℚ_[p] ℂ_[p] ((-x : ℤ_[p]) : ℚ_[p])) :=
      fun x ↦ by
        let Q := P.comp (Polynomial.X - Polynomial.C (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])))
        have h1 : (iteratedVolkenbornIntegral k fun xs ↦
            P.eval (-padicSum (k + 1) (Fin.cons x xs))) =
            iteratedVolkenbornIntegral k fun xs ↦ Q.eval (-padicSum k xs) :=
          iteratedVolkenbornIntegral_congr fun xs ↦ by
            simp only [Q, padicSum_cons, Polynomial.eval_comp, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]; congr 1; ring
        rw [h1, ih Q]
        exact iteratedVolkenbornIntegral_congr fun xs ↦ by
          simp only [Q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, PadicInt.coe_neg, map_neg]; congr 1; ring
    rw [volkenbornIntegral_congr hinner,
      (contDiffOne_iteratedVolkenbornIntegral_eval_add p k P (k : ℂ_[p])).volkenbornIntegral_neg]
    refine volkenbornIntegral_congr fun x ↦ iteratedVolkenbornIntegral_congr fun xs ↦ ?_
    simp only [padicSum_cons, PadicInt.coe_add, PadicInt.coe_one, map_add, map_one,
      Nat.cast_add, Nat.cast_one]; congr 1; ring

/-- Reflection identity $\widehat{D}_n^{(k)}(x) = (-1)^n D_n^{(k)}(x + k)$ expressing higher-order
Daehee polynomials of the second kind in terms of shifted higher-order Daehee polynomials of the
first kind. -/
theorem daeheeSecondPoly_eq_neg_one_pow_mul_daeheePoly (p : ℕ) [Fact p.Prime] (k n : ℕ)
    (x : ℂ_[p]) :
    daeheeSecondPoly p k n x = (-1 : ℂ_[p]) ^ n * daeheePoly p k n (x + (k : ℂ_[p])) := by
  have hint : IteratedVolkenbornIntegrable k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] n).eval (-(∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p]) - x)) :=
    (iteratedVolkenbornIntegrable_eval_sum p k
      ((descPochhammer ℂ_[p] n).comp (Polynomial.C x - Polynomial.X))).congr
      fun _ ↦ by simp [sub_eq_add_neg, add_comm]
  rw [daeheeSecondPoly_def, daeheePoly_def,
    iteratedVolkenbornIntegral_congr fun xs ↦
      Polynomial.eval_ascPochhammer_eq_neg_one_pow_descPochhammer n _,
    iteratedVolkenbornIntegral_const_mul ((-1 : ℂ_[p]) ^ n) hint]
  congr 1
  have hcomp : (iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
      (descPochhammer ℂ_[p] n).eval (-(∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p]) - x))) =
      iteratedVolkenbornIntegral k fun xs : Fin k → ℤ_[p] ↦
        ((descPochhammer ℂ_[p] n).comp (Polynomial.X + Polynomial.C x)).eval
          (-∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) :=
    iteratedVolkenbornIntegral_congr fun _ ↦ by
      simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      congr 1; ring
  rw [hcomp, iteratedVolkenbornIntegral_eval_neg_sum]
  exact iteratedVolkenbornIntegral_congr fun _ ↦ by
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    congr 1; ring

/-- Sign-cleared reflection identity $(-1)^n \widehat{D}_n^{(k)}(x) = D_n^{(k)}(x + k)$. -/
theorem neg_one_pow_mul_daeheeSecondPoly (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) :
    (-1 : ℂ_[p]) ^ n * daeheeSecondPoly p k n x = daeheePoly p k n (x + (k : ℂ_[p])) := by
  rw [daeheeSecondPoly_eq_neg_one_pow_mul_daeheePoly, ← mul_assoc, ← mul_pow]; norm_num

/-- Specialization $\widehat{D}_n^{(k)} = (-1)^n D_n^{(k)}(k)$ at $x = 0$. -/
theorem daeheeSecondNumber_eq_neg_one_pow_mul_daeheePoly (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    daeheeSecondNumber p k n = (-1 : ℂ_[p]) ^ n * daeheePoly p k n (k : ℂ_[p]) := by
  rw [← daeheeSecondPoly_zero, daeheeSecondPoly_eq_neg_one_pow_mul_daeheePoly, zero_add]

end PadicInt

/-! ### 4. $p$-adic Daehee generating kernels and convergent generating functions -/

namespace Padic

/-- The removable-singularity $p$-adic first-kind Daehee generating kernel
$\frac{\log(1 + t)}{t}$ on $\mathbb{C}_p$, equal to $1$ at $t = 0$ and
`Padic.degLog 1 t / t` for $t \ne 0$. -/
noncomputable def daeheeGenKernel {p : ℕ} [Fact p.Prime] (t : ℂ_[p]) : ℂ_[p] :=
  @ite ℂ_[p] (t = 0) (Classical.propDecidable _) 1 (Padic.degLog (1 : ℂ_[p]) t / t)

/-- Definitional unfolding of `Padic.daeheeGenKernel`. -/
theorem daeheeGenKernel_def {p : ℕ} [Fact p.Prime] (t : ℂ_[p]) :
    daeheeGenKernel t =
      @ite ℂ_[p] (t = 0) (Classical.propDecidable _) 1 (Padic.degLog (1 : ℂ_[p]) t / t) := by
  rfl

@[simp, grind =] theorem daeheeGenKernel_zero {p : ℕ} [Fact p.Prime] :
    daeheeGenKernel (0 : ℂ_[p]) = 1 := by
  rw [daeheeGenKernel_def, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- Off $t = 0$, `Padic.daeheeGenKernel t` equals $\frac{\log(1 + t)}{t}$. -/
theorem daeheeGenKernel_of_ne_zero {p : ℕ} [Fact p.Prime] {t : ℂ_[p]} (ht : t ≠ 0) :
    daeheeGenKernel t = Padic.degLog (1 : ℂ_[p]) t / t := by
  rw [daeheeGenKernel_def, ite_eq_right_of_eq_false _ _ (eq_false ht)]

/-- The removable-singularity $p$-adic second-kind Daehee generating kernel
$\frac{(1 - t)\log(1 - t)}{-t}$ on $\mathbb{C}_p$, equal to $1$ at $t = 0$ and
`(1 - t) * Padic.degLog 1 (-t) / (-t)` for $t \ne 0$. -/
noncomputable def daeheeSecondGenKernel {p : ℕ} [Fact p.Prime] (t : ℂ_[p]) : ℂ_[p] :=
  @ite ℂ_[p] (t = 0) (Classical.propDecidable _) 1
    ((1 - t) * Padic.degLog (1 : ℂ_[p]) (-t) / (-t))

/-- Definitional unfolding of `Padic.daeheeSecondGenKernel`. -/
theorem daeheeSecondGenKernel_def {p : ℕ} [Fact p.Prime] (t : ℂ_[p]) :
    daeheeSecondGenKernel t = @ite ℂ_[p] (t = 0) (Classical.propDecidable _) 1
      ((1 - t) * Padic.degLog (1 : ℂ_[p]) (-t) / (-t)) := by
  rfl

@[simp, grind =] theorem daeheeSecondGenKernel_zero {p : ℕ} [Fact p.Prime] :
    daeheeSecondGenKernel (0 : ℂ_[p]) = 1 := by
  rw [daeheeSecondGenKernel_def, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

/-- Off $t = 0$, `Padic.daeheeSecondGenKernel t` equals $\frac{(1 - t)\log(1 - t)}{-t}$. -/
theorem daeheeSecondGenKernel_of_ne_zero {p : ℕ} [Fact p.Prime] {t : ℂ_[p]} (ht : t ≠ 0) :
    daeheeSecondGenKernel t = (1 - t) * Padic.degLog (1 : ℂ_[p]) (-t) / (-t) := by
  rw [daeheeSecondGenKernel_def, ite_eq_right_of_eq_false _ _ (eq_false ht)]

/-- Algebraic relation `daeheeSecondGenKernel t = (1 - t) * daeheeGenKernel (-t)` valid for all
$t \in \mathbb{C}_p$ (including $t = 0$). -/
theorem daeheeSecondGenKernel_eq {p : ℕ} [Fact p.Prime] (t : ℂ_[p]) :
    daeheeSecondGenKernel t = (1 - t) * daeheeGenKernel (-t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [daeheeSecondGenKernel_of_ne_zero ht, daeheeGenKernel_of_ne_zero (neg_ne_zero.mpr ht),
      mul_div_assoc]

end Padic

namespace PadicInt

open _root_.PadicInt

section GeneratingHelpers

private lemma degenerateDescFactorial_one_one_of_two_le {R : Type*} [CommRing R] {n : ℕ}
    (hn : 2 ≤ n) : degenerateDescFactorial (1 : R) (1 : R) n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction m with
  | zero => simp [degenerateDescFactorial_two]
  | succ m ih =>
    rw [show 2 + (m + 1) = (2 + m) + 1 by omega, degenerateDescFactorial_succ, ih, zero_mul]

private lemma degenerateExp_one_one {p : ℕ} [Fact p.Prime] (z : ℂ_[p]) :
    Padic.degenerateExp (1 : ℂ_[p]) (1 : ℂ_[p]) z = 1 + z := by
  rw [Padic.degenerateExp_def, tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    rw [degenerateDescFactorial_one_one_of_two_le hn, zero_mul]]
  rw [Finset.sum_range_succ, Finset.sum_range_one]; simp

private lemma degenerateExp_one_natCast {p : ℕ} [Fact p.Prime] (k : ℕ) {z : ℂ_[p]}
    (hz : ‖z‖ < Padic.expRadius p) :
    Padic.degenerateExp (1 : ℂ_[p]) (k : ℂ_[p]) z = (1 + z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : max ‖(k : ℂ_[p])‖ ‖(1 : ℂ_[p])‖ * ‖z‖ < Padic.expRadius p := by
      rw [norm_one, max_eq_right (IsUltrametricDist.norm_natCast_le_one ℂ_[p] k), one_mul]; exact hz
    rw [Nat.cast_add, Nat.cast_one, Padic.degenerateExp_add hk (by simpa using hz), ih,
      degenerateExp_one_one, pow_succ]

private lemma norm_padicInt_cast_le_one {p : ℕ} [Fact p.Prime] (y : ℤ_[p]) :
    ‖algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])‖ ≤ 1 := by rw [norm_algebraMap']; exact y.norm_le_one

private lemma norm_sum_padicInt_le_one {p : ℕ} [Fact p.Prime] (k : ℕ) (xs : Fin k → ℤ_[p]) :
    ‖∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦
    norm_padicInt_cast_le_one (xs j)

private lemma degenerateExp_one_sum {p : ℕ} [Fact p.Prime] (k : ℕ) (xs : Fin k → ℤ_[p])
    {t : ℂ_[p]} (ht : ‖t‖ < Padic.expRadius p) :
    Padic.degenerateExp (1 : ℂ_[p]) (∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) t =
      ∏ j : Fin k, Padic.degenerateExp (1 : ℂ_[p]) (algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Padic.degenerateExp_add
      (by rw [norm_one, max_eq_right (norm_padicInt_cast_le_one (xs 0)), one_mul]; exact ht)
      (by rw [norm_one, max_eq_right (norm_sum_padicInt_le_one k (fun j ↦ xs j.succ)), one_mul]
          exact ht), ih (fun j ↦ xs j.succ)]

private lemma contDiffOne_degenerateExp_one_zero {p : ℕ} [Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    ContDiffOne (fun x : ℤ_[p] ↦
      Padic.degenerateExp (1 : ℂ_[p]) (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) t) := by
  simpa only [zero_add] using Padic.contDiffOne_degenerateExp_add
    (show max 1 (max ‖(0 : ℂ_[p])‖ ‖(1 : ℂ_[p])‖) * ‖t‖ < Padic.expRadius p by simpa using ht)

end GeneratingHelpers

/-- Equation (9) (`eq:9`, `main.tex:136-138`): Volkenborn integral formula
$\int_{\mathbb{Z}_p} (1 + t)^x\, d\mu(x) = \frac{\log(1 + t)}{t}$ (with removable value $1$ at
$t = 0$) on $\mathbb{C}_p$ for $|t|_p < p^{-1/(p-1)}$. -/
theorem volkenbornIntegral_one_add_pow {p : ℕ} [Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ Padic.degenerateExp (1 : ℂ_[p]) (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) t) =
      Padic.daeheeGenKernel t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · rw [Padic.daeheeGenKernel_of_ne_zero ht0]
    have h0 : max 1 (max ‖(0 : ℂ_[p])‖ ‖(1 : ℂ_[p])‖) * ‖t‖ < Padic.expRadius p := by simpa using ht
    let f : ℤ_[p] → ℂ_[p] := fun x ↦
      Padic.degenerateExp (1 : ℂ_[p]) (0 + algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) t
    have hf : ContDiffOne f := Padic.contDiffOne_degenerateExp_add h0
    have hshift := hf.volkenbornIntegral_shift_sub
    have hderiv : padicDeriv f 0 = Padic.degLog (1 : ℂ_[p]) t := by
      simpa [f] using Padic.padicDeriv_degenerateExp_add h0 0
    have hmul : (fun x : ℤ_[p] ↦ f (x + 1)) = fun x : ℤ_[p] ↦ (1 + t) * f x := funext fun x ↦ by
      dsimp only [f]; rw [zero_add, zero_add, PadicInt.coe_add, PadicInt.coe_one, map_add, map_one,
        Padic.degenerateExp_add
          (by rw [norm_one, max_eq_right (norm_padicInt_cast_le_one x), one_mul]; exact ht)
          (by simpa using ht), degenerateExp_one_one, mul_comm]
    rw [hmul, volkenbornIntegral_const_mul (1 + t) hf.volkenbornIntegrable, hderiv] at hshift
    rw [volkenbornIntegral_congr (g := f) (fun x ↦ by simp [f]), eq_div_iff ht0]
    linear_combination hshift

/-- Equation (9) (`eq:9`, `main.tex:136-138`, nonzero case):
$\int_{\mathbb{Z}_p} (1 + t)^x\, d\mu(x) = \frac{\log(1 + t)}{t}$ for $t \ne 0$ with
$|t|_p < p^{-1/(p-1)}$. -/
theorem volkenbornIntegral_one_add_pow_of_ne_zero {p : ℕ} [Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) (ht0 : t ≠ 0) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ Padic.degenerateExp (1 : ℂ_[p]) (algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])) t) =
      Padic.degLog (1 : ℂ_[p]) t / t := by
  rw [volkenbornIntegral_one_add_pow ht, Padic.daeheeGenKernel_of_ne_zero ht0]

/-- Equation (18) (`eq:18`, `main.tex:247-252`, integral step): $k$-fold Volkenborn integral
$\int_{\mathbb{Z}_p^k} (1 + t)^{x_1 + \cdots + x_k + x}\, d\mu(x_1) \cdots d\mu(x_k) =
\left(\frac{\log(1 + t)}{t}\right)^k (1 + t)^x$ for $\max(1, \|x\|)\, \|t\| < p^{-1/(p-1)}$. -/
theorem iteratedVolkenbornIntegral_one_add_pow_add {p : ℕ} [Fact p.Prime] (k : ℕ) {x t : ℂ_[p]}
    (h : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    PadicInt.iteratedVolkenbornIntegral k
        (fun xs : Fin k → ℤ_[p] ↦
          Padic.degenerateExp (1 : ℂ_[p])
            ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x) t) =
      Padic.daeheeGenKernel t ^ k * Padic.degenerateExp (1 : ℂ_[p]) x t := by
  have ht : ‖t‖ < Padic.expRadius p :=
    (le_mul_of_one_le_left (norm_nonneg t) (le_max_left 1 ‖x‖)).trans_lt h
  let g : ℤ_[p] → ℂ_[p] := fun y ↦
    Padic.degenerateExp (1 : ℂ_[p]) (algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) t
  have hg_int : VolkenbornIntegrable g :=
    (contDiffOne_degenerateExp_one_zero ht).volkenbornIntegrable
  have hsplit : ∀ xs : Fin k → ℤ_[p],
      Padic.degenerateExp (1 : ℂ_[p])
        ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) + x) t =
      Padic.degenerateExp (1 : ℂ_[p]) x t * ∏ j : Fin k, g (xs j) := fun xs ↦ by
    rw [Padic.degenerateExp_add
      (by rw [norm_one, max_eq_right (norm_sum_padicInt_le_one k xs), one_mul]; exact ht)
      (by rwa [norm_one, max_comm]), degenerateExp_one_sum k xs ht, mul_comm]
  rw [iteratedVolkenbornIntegral_congr hsplit,
    iteratedVolkenbornIntegral_const_mul _ (IteratedVolkenbornIntegrable.prod fun _ ↦ hg_int).1,
    iteratedVolkenbornIntegral_prod fun _ ↦ hg_int]
  simp only [g, volkenbornIntegral_one_add_pow ht, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]; ring

/-- Equations (8) and (10) (`eq:8` at `main.tex:128-132`, `eq:10` at `main.tex:142-144`): $k$-fold
Volkenborn integral evaluation $\int_{\mathbb{Z}_p^k} (1 + t)^{x_1 + \cdots + x_k}\,
d\mu(x_1) \cdots d\mu(x_k) = \left(\frac{\log(1 + t)}{t}\right)^k$ for
$|t|_p < p^{-1/(p-1)}$. -/
theorem iteratedVolkenbornIntegral_one_add_pow {p : ℕ} [Fact p.Prime] (k : ℕ) {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    PadicInt.iteratedVolkenbornIntegral k
        (fun xs : Fin k → ℤ_[p] ↦
          Padic.degenerateExp (1 : ℂ_[p])
            (∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) t) =
      Padic.daeheeGenKernel t ^ k := by
  simpa only [add_zero, Padic.degenerateExp_zero_arg, mul_one] using
    iteratedVolkenbornIntegral_one_add_pow_add k
      (show max 1 ‖(0 : ℂ_[p])‖ * ‖t‖ < Padic.expRadius p by simpa using ht)

section DaeheeSeriesHelpers

private lemma norm_daeheeNumber_one_le (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖daeheeNumber p 1 n‖ ≤ (p : ℝ) := by
  rw [daeheeNumber_def, iteratedVolkenbornIntegral_one,
    volkenbornIntegral_congr (g := fun y : ℤ_[p] ↦
      degenerateDescFactorial (1 : ℂ_[p]) (0 + algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) n)
      (fun _ ↦ by simp)]
  refine (norm_volkenbornIntegral_le_of_quotient
    (Φ := Padic.degDescFactorialQuotient (p := p) (1 : ℂ_[p]) 0 n)
    (fun u v ↦ Padic.sub_degenerateDescFactorial_eq_smul_quotient (1 : ℂ_[p]) 0 n u v)).trans ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  exact max_le (by cases n with | zero => simpa using hp1 | succ n => simp)
    (mul_le_of_le_one_right (by positivity)
      ((Padic.norm_degDescFactorialQuotient_le (p := p) (1 : ℂ_[p]) (0 : ℂ_[p]) n).trans (by simp)))

private noncomputable def daeheePolySeries (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p]) : ℂ_[p]⟦X⟧ :=
  PowerSeries.mk fun n ↦ daeheePoly p k n x / (n.factorial : ℂ_[p])

private lemma isBoundedPadic_daeheeNumber_one (p : ℕ) [Fact p.Prime] :
    PowerSeries.IsBoundedPadic (Padic.expRadius p) (daeheePolySeries p 1 0) :=
  ⟨p, by positivity, fun n ↦ by
    simp only [daeheePolySeries, PowerSeries.coeff_mk, daeheePoly_zero, div_eq_mul_inv, norm_mul,
      mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := ℂ_[p]) n)
      (norm_nonneg _)).trans ((mul_one _).trans_le (norm_daeheeNumber_one_le p n))⟩

private lemma coe_sub_padicInt_ne_zero {p : ℕ} [Fact p.Prime] {u v : ℤ_[p]} (huv : u ≠ v) :
    ((u - v : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
  fun h ↦ huv (sub_eq_zero.mp (PadicInt.coe_inj.mp (by simpa using h)))

private lemma hasSum_daeheeNumber_one {p : ℕ} [Fact p.Prime] {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ daeheeNumber p 1 n * (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.daeheeGenKernel t) := by
  have h0 : max 1 (max ‖(0 : ℂ_[p])‖ ‖(1 : ℂ_[p])‖) * ‖t‖ < Padic.expRadius p := by simpa using ht
  let f : ℕ → ℤ_[p] → ℂ_[p] := fun n y ↦
    degenerateDescFactorial (1 : ℂ_[p]) (0 + algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) n *
      (t ^ n / (n.factorial : ℂ_[p]))
  let Φ : ℕ → C(ℤ_[p] × ℤ_[p], ℂ_[p]) := fun n ↦
    (t ^ n / (n.factorial : ℂ_[p])) • Padic.degDescFactorialQuotient (p := p) (1 : ℂ_[p]) 0 n
  have hΦ : ∀ n u v, u ≠ v → Φ n (u, v) = ((u - v : ℤ_[p]) : ℚ_[p])⁻¹ • (f n u - f n v) :=
    fun n u v huv ↦ by
      change (t ^ n / (n.factorial : ℂ_[p])) *
          Padic.degDescFactorialQuotient (p := p) (1 : ℂ_[p]) 0 n (u, v) = _
      rw [← sub_mul, Padic.sub_degenerateDescFactorial_eq_smul_quotient, smul_mul_assoc,
        inv_smul_smul₀ (coe_sub_padicInt_ne_zero huv), mul_comm]
  have hf0 : Tendsto (fun n : ℕ ↦ ‖f n 0‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (show Summable (fun n : ℕ ↦ f n 0) by
        simpa [f] using Padic.summable_degenerateExp_term (p := p) (lam := (1 : ℂ_[p]))
          (x := (0 : ℂ_[p])) (by simpa using ht)).tendsto_atTop_zero
  have hΦ0 : Tendsto (fun n : ℕ ↦ ‖Φ n‖) atTop (𝓝 0) :=
    (Padic.tendsto_norm_degDescFactorialQuotient_mul_pow_div_factorial_zero h0).congr
      fun n ↦ by simp [Φ, norm_smul, mul_comm]
  obtain ⟨_, _, hsumm_I, htsum_eq, _⟩ := volkenbornIntegral_tsum_of_contDiffOne hΦ hf0 hΦ0
  have hI_eq : ∀ n : ℕ, volkenbornIntegral (f n) =
      daeheeNumber p 1 n * (t ^ n / (n.factorial : ℂ_[p])) := fun n ↦ by
    have hc1 : ContDiffOne (fun y : ℤ_[p] ↦
        degenerateDescFactorial (1 : ℂ_[p]) (0 + algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) n) :=
      contDiffOne_iff.mpr ⟨Padic.degDescFactorialQuotient (p := p) (1 : ℂ_[p]) 0 n, fun u v huv ↦ by
        rw [Padic.sub_degenerateDescFactorial_eq_smul_quotient,
          inv_smul_smul₀ (coe_sub_padicInt_ne_zero huv)]⟩
    rw [show f n = fun y : ℤ_[p] ↦ (t ^ n / (n.factorial : ℂ_[p])) *
        degenerateDescFactorial (1 : ℂ_[p]) (0 + algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) n from
      funext fun _ ↦ mul_comm _ _, volkenbornIntegral_const_mul _ hc1.volkenbornIntegrable,
      mul_comm, daeheeNumber_def, iteratedVolkenbornIntegral_one]
    exact congrArg (· * _) (volkenbornIntegral_congr fun _ ↦ by simp)
  have hlhs : volkenbornIntegral (fun y : ℤ_[p] ↦ ∑' n : ℕ, f n y) = Padic.daeheeGenKernel t := by
    rw [← volkenbornIntegral_one_add_pow ht]
    exact volkenbornIntegral_congr fun _ ↦ by simp [f, Padic.degenerateExp_def]
  have hsum := hsumm_I.hasSum
  rw [← htsum_eq, hlhs] at hsum
  exact hsum.congr_fun fun n ↦ (hI_eq n).symm

private lemma daeheePoly_succ_eq_sum (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) :
    daeheePoly p (k + 1) n x =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℂ_[p]) * daeheeNumber p 1 m * daeheePoly p k (n - m) x := by
  rw [daeheePoly_def, iteratedVolkenbornIntegral_succ]
  have hinner : ∀ y : ℤ_[p],
      (iteratedVolkenbornIntegral k fun xs ↦
        (descPochhammer ℂ_[p] n).eval (padicSum (k + 1) (Fin.cons y xs) + x)) =
      ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℂ_[p]) * daeheePoly p k (n - m) x) *
        (descPochhammer ℂ_[p] m).eval (algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) := fun y ↦ by
    have hsplit : ∀ xs : Fin k → ℤ_[p],
        (descPochhammer ℂ_[p] n).eval (padicSum (k + 1) (Fin.cons y xs) + x) =
        ∑ m ∈ Finset.range (n + 1),
          ((n.choose m : ℂ_[p]) *
            (descPochhammer ℂ_[p] m).eval (algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p]))) *
            (descPochhammer ℂ_[p] (n - m)).eval (padicSum k xs + x) := fun xs ↦ by
      rw [padicSum_cons, add_assoc]
      simp only [Polynomial.eval_descPochhammer_eq_degenerateDescFactorial_one,
        degenerateDescFactorial_add]
    rw [iteratedVolkenbornIntegral_congr hsplit,
      iteratedVolkenbornIntegral_sum (Finset.range (n + 1)) fun m _ ↦
        iteratedVolkenbornIntegrable_const_mul _ (iteratedVolkenbornIntegrable_daeheePoly p k _ x)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [iteratedVolkenbornIntegral_const_mul _ (iteratedVolkenbornIntegrable_daeheePoly p k _ x),
      ← daeheePoly_def]; ring
  have hy_int : ∀ m : ℕ, VolkenbornIntegrable fun y : ℤ_[p] ↦
      (descPochhammer ℂ_[p] m).eval (algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) := fun m ↦
    (ContDiffOne.aeval_polynomial (p := p) (descPochhammer ℂ_[p] m)).volkenbornIntegrable.congr
      fun _ ↦ by rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  rw [volkenbornIntegral_congr hinner,
    volkenbornIntegral_sum (Finset.range (n + 1)) fun m _ ↦
      volkenbornIntegrable_const_mul _ (hy_int m)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hd1 : daeheeNumber p 1 m = volkenbornIntegral fun y : ℤ_[p] ↦
      (descPochhammer ℂ_[p] m).eval (algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p])) := by
    rw [daeheeNumber_def, iteratedVolkenbornIntegral_one]
    exact volkenbornIntegral_congr fun _ ↦ by simp
  rw [volkenbornIntegral_const_mul _ (hy_int m), ← hd1]; ring

private lemma daeheePolySeries_eq (p : ℕ) [Fact p.Prime] (k : ℕ) (x : ℂ_[p]) :
    daeheePolySeries p k x = (daeheePolySeries p 1 0) ^ k * PowerSeries.degExp (1 : ℂ_[p]) x := by
  induction k with
  | zero =>
    ext n; simp [daeheePolySeries, PowerSeries.coeff_degExp, Algebra.smul_def, div_eq_inv_mul]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← ih]; ext n
    rw [daeheePolySeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul, daeheePoly_succ_eq_sum,
      Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [daeheePolySeries, PowerSeries.coeff_mk, daeheePoly_zero]
    have hch : (n.choose m : ℂ_[p]) * (m.factorial : ℂ_[p]) * ((n - m).factorial : ℂ_[p]) =
        (n.factorial : ℂ_[p]) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
    have hnf : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hmf : (m.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hnmf : ((n - m).factorial : ℂ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
    field_simp [hnf, hmf, hnmf]
    linear_combination daeheeNumber p 1 m * daeheePoly p k (n - m) x * hch

end DaeheeSeriesHelpers

/-- Equations (2) and (18) (`eq:2` at `main.tex:61-63` for $k = 1$, `eq:18` at `main.tex:247-252`):
convergent $p$-adic exponential generating series $\sum_{n=0}^{\infty} D_n^{(k)}(x) \frac{t^n}{n!}
= \left(\frac{\log(1 + t)}{t}\right)^k (1 + t)^x$ on $\mathbb{C}_p$ whenever
$\max(1, \|x\|)\, \|t\| < p^{-1/(p-1)}$. -/
theorem hasSum_daeheePoly_gen {p : ℕ} [Fact p.Prime] (k : ℕ) {x t : ℂ_[p]}
    (h : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ PadicInt.daeheePoly p k n x * (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.daeheeGenKernel t ^ k * Padic.degenerateExp (1 : ℂ_[p]) x t) := by
  set M := max 1 ‖x‖
  have hM1 : 1 ≤ M := le_max_left 1 ‖x‖
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  set r := Padic.expRadius p / M
  have hr : 0 < r := div_pos Padic.expRadius_pos hM0
  have hrr : r ≤ Padic.expRadius p := div_le_self Padic.expRadius_pos.le hM1
  have ht_r : ‖t‖ < r := (lt_div_iff₀' hM0).mpr h
  have ht : ‖t‖ < Padic.expRadius p := ht_r.trans_le hrr
  have hD1_r : PowerSeries.IsBoundedPadic r (daeheePolySeries p 1 0) :=
    (isBoundedPadic_daeheeNumber_one p).of_le hr.le hrr
  have hDeg_r : PowerSeries.IsBoundedPadic r (PowerSeries.degExp (1 : ℂ_[p]) x) :=
    Padic.isBoundedPadic_degExp (p := p) hr.le (by
      rw [norm_one, max_comm]; exact (mul_div_cancel₀ (Padic.expRadius p) hM0.ne').le)
  have hDk_r : PowerSeries.IsBoundedPadic r (daeheePolySeries p k x) := by
    rw [daeheePolySeries_eq]; exact (hD1_r.pow hr.le k).mul hr.le hDeg_r
  have heval1 : PowerSeries.ultrametricEval (daeheePolySeries p 1 0) t =
      Padic.daeheeGenKernel t := by
    rw [PowerSeries.ultrametricEval_def]
    refine (hasSum_daeheeNumber_one ht |>.congr_fun fun n ↦ ?_).tsum_eq
    simp only [daeheePolySeries, PowerSeries.coeff_mk, daeheePoly_zero]; ring
  have heval : PowerSeries.ultrametricEval (daeheePolySeries p k x) t =
      Padic.daeheeGenKernel t ^ k * Padic.degenerateExp (1 : ℂ_[p]) x t := by
    rw [daeheePolySeries_eq, PowerSeries.ultrametricEval_mul (hD1_r.pow hr.le k) hDeg_r ht_r,
      PowerSeries.ultrametricEval_pow hD1_r ht_r k, heval1,
      ← Padic.degenerateExp_eq_ultrametricEval]
  rw [← heval]
  refine (hDk_r.hasSum ht_r).congr_fun fun n ↦ ?_
  simp only [daeheePolySeries, PowerSeries.coeff_mk]; ring

/-- Equation (10) (`eq:10`, `main.tex:142-144`): convergent $p$-adic exponential generating series
$\sum_{n=0}^{\infty} D_n^{(k)} \frac{t^n}{n!} = \left(\frac{\log(1 + t)}{t}\right)^k$ on
$\mathbb{C}_p$ for $|t|_p < p^{-1/(p-1)}$. -/
theorem hasSum_daeheeNumber_gen {p : ℕ} [Fact p.Prime] (k : ℕ) {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ PadicInt.daeheeNumber p k n * (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.daeheeGenKernel t ^ k) := by
  simpa only [daeheePoly_zero, Padic.degenerateExp_zero_arg, mul_one] using
    hasSum_daeheePoly_gen k (show max 1 ‖(0 : ℂ_[p])‖ * ‖t‖ < Padic.expRadius p by simpa using ht)

/-- Equation (8) (`eq:8`, `main.tex:128-132`): integral-form generating series
$\sum_{n=0}^{\infty} D_n^{(k)} \frac{t^n}{n!} =
\int_{\mathbb{Z}_p^k} (1 + t)^{x_1 + \cdots + x_k}\, d\mu(x_1) \cdots d\mu(x_k)$ on $\mathbb{C}_p$
for $|t|_p < p^{-1/(p-1)}$. -/
theorem hasSum_daeheeNumber_gen_iteratedVolkenbornIntegral {p : ℕ} [Fact p.Prime] (k : ℕ)
    {t : ℂ_[p]} (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ PadicInt.daeheeNumber p k n * (t ^ n / (n.factorial : ℂ_[p])))
      (PadicInt.iteratedVolkenbornIntegral k
        (fun xs : Fin k → ℤ_[p] ↦
          Padic.degenerateExp (1 : ℂ_[p])
            (∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) t)) := by
  rw [iteratedVolkenbornIntegral_one_add_pow k ht]
  exact hasSum_daeheeNumber_gen k ht

/-- Equation (30) (`eq:30`, `main.tex:391-396`): convergent $p$-adic exponential generating series
$\sum_{n=0}^{\infty} \widehat{D}_n^{(k)}(x) \frac{t^n}{n!} =
\left(\frac{(1 - t)\log(1 - t)}{-t}\right)^k (1 - t)^x$ on $\mathbb{C}_p$ whenever
$\max(1, \|x\|)\, \|t\| < p^{-1/(p-1)}$. -/
theorem hasSum_daeheeSecondPoly_gen {p : ℕ} [Fact p.Prime] (k : ℕ) {x t : ℂ_[p]}
    (h : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ PadicInt.daeheeSecondPoly p k n x * (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.daeheeSecondGenKernel t ^ k * Padic.degenerateExp (1 : ℂ_[p]) x (-t)) := by
  have ht : ‖t‖ < Padic.expRadius p :=
    (le_mul_of_one_le_left (norm_nonneg t) (le_max_left 1 ‖x‖)).trans_lt h
  have hx_le : max 1 ‖x + (k : ℂ_[p])‖ ≤ max 1 ‖x‖ :=
    max_le (le_max_left 1 ‖x‖) ((IsUltrametricDist.norm_add_le_max x (k : ℂ_[p])).trans
      (max_le (le_max_right 1 ‖x‖)
        ((IsUltrametricDist.norm_natCast_le_one ℂ_[p] k).trans (le_max_left 1 ‖x‖))))
  have hshift : max 1 ‖x + (k : ℂ_[p])‖ * ‖-t‖ < Padic.expRadius p := by
    rw [norm_neg]; exact (mul_le_mul_of_nonneg_right hx_le (norm_nonneg t)).trans_lt h
  have h1 := hasSum_daeheePoly_gen k hshift
  have hlim : Padic.daeheeGenKernel (-t) ^ k *
      Padic.degenerateExp (1 : ℂ_[p]) (x + (k : ℂ_[p])) (-t) =
      Padic.daeheeSecondGenKernel t ^ k * Padic.degenerateExp (1 : ℂ_[p]) x (-t) := by
    have hx : max ‖x‖ ‖(1 : ℂ_[p])‖ * ‖-t‖ < Padic.expRadius p := by
      rwa [norm_one, norm_neg, max_comm]
    have hk : max ‖(k : ℂ_[p])‖ ‖(1 : ℂ_[p])‖ * ‖-t‖ < Padic.expRadius p := by
      rw [norm_one, norm_neg, max_eq_right (IsUltrametricDist.norm_natCast_le_one ℂ_[p] k),
        one_mul]; exact ht
    rw [Padic.degenerateExp_add hx hk, degenerateExp_one_natCast k (by rwa [norm_neg]),
      ← sub_eq_add_neg 1 t, Padic.daeheeSecondGenKernel_eq, mul_pow]; ring
  rw [hlim] at h1
  refine h1.congr_fun fun n ↦ ?_
  rw [daeheeSecondPoly_eq_neg_one_pow_mul_daeheePoly, neg_eq_neg_one_mul t, mul_pow]; ring

/-- Equation (24) (`eq:24`, `main.tex:335-340`): convergent $p$-adic exponential generating series
$\sum_{n=0}^{\infty} \widehat{D}_n^{(k)} \frac{t^n}{n!} =
\left(\frac{(1 - t)\log(1 - t)}{-t}\right)^k$ on $\mathbb{C}_p$ for $|t|_p < p^{-1/(p-1)}$. -/
theorem hasSum_daeheeSecondNumber_gen {p : ℕ} [Fact p.Prime] (k : ℕ) {t : ℂ_[p]}
    (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ PadicInt.daeheeSecondNumber p k n * (t ^ n / (n.factorial : ℂ_[p])))
      (Padic.daeheeSecondGenKernel t ^ k) := by
  simpa only [daeheeSecondPoly_zero, Padic.degenerateExp_zero_arg, mul_one] using
    hasSum_daeheeSecondPoly_gen k
      (show max 1 ‖(0 : ℂ_[p])‖ * ‖t‖ < Padic.expRadius p by simpa using ht)

end PadicInt

end Papers.arxiv_1310_4637
