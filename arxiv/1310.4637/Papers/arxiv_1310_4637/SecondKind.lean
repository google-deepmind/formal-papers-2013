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
# Higher-Order Daehee Numbers and Polynomials of the Second Kind

This module formalizes the second-kind higher-order Daehee identities from Dae San Kim and
Taekyun Kim, *Higher-Order Daehee numbers and polynomials* (`arXiv:1310.4637v1`).

Starting directly from the $k$-fold $p$-adic Volkenborn integral definitions on $\mathbb{C}_p$,
we establish the Stirling expansions of the first kind in terms of higher-order Bernoulli
polynomials and numbers. In parallel, we construct the formal second-kind logarithmic kernel
$\frac{(1 - X)\log(1 - X)}{-X} \in R\llbracket X \rrbracket$, the prime-independent rational
numbers $\widehat{D}_n^{(k)} \in \mathbb{Q}$ and polynomials
$\widehat{D}_n^{(k)}(X) \in \mathbb{Q}[X]$, and their formal exponential generating series over
arbitrary commutative $\mathbb{Q}$-algebras. Combining formal generating-series substitution along
$1 - \exp(-X)$, Nörlund--Carlitz logarithmic power extraction, and bidirectional Stirling
inversion yields $p$-independence of $\widehat{D}_n^{(k)}(x)$ and $\widehat{D}_n^{(k)}$ together
with all second-kind Bernoulli--Daehee identities on both $\mathbb{C}_p$ and $\mathbb{Q}[X]$.

## Main declarations

- **Direct Volkenborn Stirling-first-kind expansions on $\mathbb{C}_p$**:
  - `PadicInt.daeheeSecondPoly_eq_sum_signedStirlingFirst_higherOrderBernoulli_neg`,
    `PadicInt.daeheeSecondPoly_eq_sum_stirlingFirst_higherOrderBernoulli_neg`: expansion of
    $\widehat{D}_n^{(k)}(x)$ in terms of $B_l^{(k)}(-x)$ via signed and unsigned Stirling numbers
    of the first kind.
  - `PadicInt.daeheeSecondNumber_eq_sum_stirlingFirst_higherOrderBernoulli`,
    `PadicInt.daeheeSecondNumber_eq_sum_signedStirlingFirst_higherOrderBernoulli`: expansion of
    $\widehat{D}_n^{(k)}$ in terms of $B_l^{(k)}$.
- **Rational second-kind Daehee numbers, polynomials, formal EGFs, and $p$-independence**:
  - `PowerSeries.daeheeSecondKernel`, `higherOrderDaeheeSecond`,
    `Polynomial.higherOrderDaeheeSecond`, `PowerSeries.higherOrderDaeheeSecond`,
    `PowerSeries.higherOrderDaeheeSecondPoly`: formal second-kind kernel, rational numbers and
    polynomials, and formal exponential generating series over commutative $\mathbb{Q}$-algebras.
  - `PowerSeries.higherOrderDaeheeSecond_eq_pow`,
    `PowerSeries.higherOrderDaeheeSecondPoly_eq_pow_mul_rescale_binomialSeries`,
    `PowerSeries.rescale_neg_one_higherOrderDaeheeSecondPoly`: formal power-series factorizations
    and sign-rescaled logarithmic-binomial identity.
  - `PowerSeries.subst_one_sub_rescale_neg_one_exp_daeheeSecondKernel`,
    `PowerSeries.subst_one_sub_rescale_neg_one_exp_higherOrderDaeheeSecond`,
    `PowerSeries.subst_one_sub_rescale_neg_one_exp_higherOrderDaeheeSecondPoly`: compositional
    substitutions along $1 - \exp(-X)$ recovering higher-order Bernoulli generating series.
  - `PadicInt.daeheeSecondPoly_eq_aeval`, `PadicInt.daeheeSecondNumber_eq_algebraMap`:
    prime-independence bridges identifying the $p$-adic Volkenborn integrals on $\mathbb{C}_p$
    with the rational polynomials and numbers.
- **Nörlund--Carlitz and Stirling-second-kind inversion identities on $\mathbb{C}_p$ and
  $\mathbb{Q}$**:
  - `PadicInt.higherOrderBernoulli_eq_sum_daeheeSecondNumber_zpow_stirlingSecond`,
    `PadicInt.higherOrderBernoulli_eq_sum_daeheeSecondNumber_pow_stirlingSecond`,
    `higherOrderBernoulli_eq_sum_higherOrderDaeheeSecond_zpow_stirlingSecond`,
    `higherOrderBernoulli_eq_sum_higherOrderDaeheeSecond_pow_stirlingSecond`: expansion of
    $B_m^{(k)}$ in terms of $\widehat{D}_n^{(k)}$ and $S_2(m, n)$ (both integer-power and
    natural-power sign formulations).
  - `PadicInt.neg_one_pow_daeheeSecondPoly_eq_higherOrderBernoulli`,
    `Polynomial.neg_one_pow_higherOrderDaeheeSecond_eq_higherOrderBernoulli`: closed-form
    identification $(-1)^n \widehat{D}_n^{(k)}(x) = B_n^{(n + k + 1)}(x + k + 1)$.
  - `PadicInt.higherOrderBernoulli_neg_eq_sum_daeheeSecondPoly_stirlingSecond`,
    `PadicInt.higherOrderBernoulli_neg_eq_sum_daeheeSecondPoly_zpow_stirlingSecond`,
    `Polynomial.higherOrderBernoulli_comp_neg_X_eq_sum_daeheeSecond_stirlingSecond`: polynomial
    expansion of $B_m^{(k)}(-x)$ in terms of $\widehat{D}_n^{(k)}(x)$ and $S_2(m, n)$.

## Source correspondence

Source: Dae San Kim and Taekyun Kim, *Higher-Order Daehee numbers and polynomials*,
`arXiv:1310.4637v1` (all declarations below live in `namespace Papers.arxiv_1310_4637`):
- Equation (23) (`eq:23`, `main.tex:309-316`) and Theorem 8 (`main.tex:322-330`):
  `PadicInt.daeheeSecondNumber_eq_sum_stirlingFirst_higherOrderBernoulli`,
  `PadicInt.daeheeSecondNumber_eq_sum_signedStirlingFirst_higherOrderBernoulli`,
  `higherOrderDaeheeSecond_eq_sum_stirlingFirst_higherOrderBernoulli`,
  `higherOrderDaeheeSecond_eq_sum_signedStirlingFirst_higherOrderBernoulli`.
- Equation (24) (`eq:24`, `main.tex:335-340`, formal EGF counterpart):
  `PowerSeries.daeheeSecondKernel`, `PowerSeries.higherOrderDaeheeSecond`,
  `PowerSeries.higherOrderDaeheeSecond_eq_pow`.
- Equations (25)–(26) (`eq:25` at `main.tex:344-347`, `eq:26` at `main.tex:349-351`) and
  Theorem 9 (`main.tex:356-362`):
  `PowerSeries.subst_one_sub_rescale_neg_one_exp_higherOrderDaeheeSecond`,
  `PadicInt.higherOrderBernoulli_eq_sum_daeheeSecondNumber_zpow_stirlingSecond`,
  `PadicInt.higherOrderBernoulli_eq_sum_daeheeSecondNumber_pow_stirlingSecond`,
  `higherOrderBernoulli_eq_sum_higherOrderDaeheeSecond_zpow_stirlingSecond`,
  `higherOrderBernoulli_eq_sum_higherOrderDaeheeSecond_pow_stirlingSecond`.
- Equations (28)–(29) (`eq:28` at `main.tex:373-380`, `eq:29` at `main.tex:384-386`):
  `PadicInt.daeheeSecondPoly_eq_sum_signedStirlingFirst_higherOrderBernoulli_neg`,
  `PadicInt.daeheeSecondPoly_eq_sum_stirlingFirst_higherOrderBernoulli_neg`,
  `Polynomial.higherOrderDaeheeSecond_eq_sum_stirlingFirst_higherOrderBernoulli_neg`,
  `Polynomial.higherOrderDaeheeSecond_eq_sum_signedStirlingFirst_bernoulli_neg`.
- Equation (30) (`eq:30`, `main.tex:391-396`, formal EGF counterpart):
  `PowerSeries.higherOrderDaeheeSecondPoly`,
  `PowerSeries.higherOrderDaeheeSecondPoly_eq_pow_mul_rescale_binomialSeries`.
- Equation (31) (`eq:31`, `main.tex:401-405`) and Theorem 10 (`main.tex:409-415`):
  `PowerSeries.rescale_neg_one_higherOrderDaeheeSecondPoly`,
  `PadicInt.neg_one_pow_daeheeSecondPoly_eq_higherOrderBernoulli`,
  `PadicInt.neg_one_pow_daeheeSecondNumber_eq_higherOrderBernoulli`,
  `Polynomial.neg_one_pow_higherOrderDaeheeSecond_eq_higherOrderBernoulli`,
  `neg_one_pow_higherOrderDaeheeSecond_eq_higherOrderBernoulli`.
- Equations (32)–(33) (`eq:32` at `main.tex:419-422`, `eq:33` at `main.tex:424-427`) and
  Theorem 11 (`main.tex:432-438`):
  `PowerSeries.subst_one_sub_rescale_neg_one_exp_higherOrderDaeheeSecondPoly`,
  `PadicInt.higherOrderBernoulli_neg_eq_sum_daeheeSecondPoly_stirlingSecond`,
  `PadicInt.higherOrderBernoulli_neg_eq_sum_daeheeSecondPoly_zpow_stirlingSecond`,
  `Polynomial.higherOrderBernoulli_comp_neg_X_eq_sum_daeheeSecond_stirlingSecond`.
-/

public section

open Finset
open scoped Nat Polynomial PowerSeries

namespace Papers.arxiv_1310_4637

/-! ### 1. Direct Volkenborn proofs on $\mathbb{C}_p$ -/

namespace PadicInt

open _root_.PadicInt

section VolkenbornDirect

private noncomputable def mulLeftPadicComplexCLM {p : ℕ} [Fact p.Prime] (c : ℂ_[p]) :
    ℂ_[p] →L[ℚ_[p]] ℂ_[p] :=
  ⟨LinearMap.mulLeft ℚ_[p] c, continuous_const.mul continuous_id⟩

private lemma iteratedVolkenbornIntegrable_const_mul_cp {p : ℕ} [Fact p.Prime] (c : ℂ_[p])
    {k : ℕ} {f : (Fin k → ℤ_[p]) → ℂ_[p]} (hf : IteratedVolkenbornIntegrable k f) :
    IteratedVolkenbornIntegrable k (fun xs ↦ c * f xs) :=
  (hf.map (mulLeftPadicComplexCLM c)).1

private lemma iteratedVolkenbornIntegral_const_mul_cp {p : ℕ} [Fact p.Prime] (c : ℂ_[p])
    {k : ℕ} {f : (Fin k → ℤ_[p]) → ℂ_[p]} (hf : IteratedVolkenbornIntegrable k f) :
    iteratedVolkenbornIntegral k (fun xs ↦ c * f xs) = c * iteratedVolkenbornIntegral k f :=
  (hf.map (mulLeftPadicComplexCLM c)).2.symm

/-- Equation (28) (`eq:28`, `main.tex:373-380`): direct $k$-fold Volkenborn integral expansion
$\widehat{D}_n^{(k)}(x) = \sum_{l=0}^n (-1)^{n - l} S_1(n, l)\, B_l^{(k)}(-x)$ on $\mathbb{C}_p$
for all $n, k \in \mathbb{N}$ and $x \in \mathbb{C}_p$. -/
theorem daeheeSecondPoly_eq_sum_signedStirlingFirst_higherOrderBernoulli_neg (p : ℕ)
    [Fact p.Prime] (n k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheeSecondPoly p k n x =
      ∑ l ∈ Finset.range (n + 1),
        ((-1 : ℂ_[p]) ^ (n - l) * (Nat.signedStirlingFirst n l : ℂ_[p])) *
          Polynomial.aeval (-x) (Polynomial.higherOrderBernoulli k l) := by
  rw [daeheeSecondPoly_def]
  have hexp : ∀ xs : Fin k → ℤ_[p],
      (ascPochhammer ℂ_[p] n).eval ((∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) - x) =
        ∑ l ∈ Finset.range (n + 1),
          ((-1 : ℂ_[p]) ^ (n - l) * (Nat.signedStirlingFirst n l : ℂ_[p])) *
            (-x + ∑ j : Fin k, algebraMap ℚ_[p] ℂ_[p] (xs j : ℚ_[p])) ^ l := fun xs ↦ by
    rw [Polynomial.eval_ascPochhammer_eq_sum_signedStirlingFirst]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    congr 1
    rw [sub_eq_neg_add]
  rw [iteratedVolkenbornIntegral_congr hexp,
    iteratedVolkenbornIntegral_sum (Finset.range (n + 1)) fun l _ ↦
      iteratedVolkenbornIntegrable_const_mul_cp _
        (iteratedVolkenbornIntegrable_add_sum_pow k (-x) l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [iteratedVolkenbornIntegral_const_mul_cp _
      (iteratedVolkenbornIntegrable_add_sum_pow k (-x) l),
    iteratedVolkenbornIntegral_add_sum_pow_eq k (-x) l]

/-- Equation (29) (`eq:29`, `main.tex:384-386`): unsigned Stirling-first-kind expansion
$\widehat{D}_n^{(k)}(x) = \sum_{l=0}^n \genfrac{[}{]}{0pt}{}{n}{l} B_l^{(k)}(-x)$ on
$\mathbb{C}_p$ for all $n, k \in \mathbb{N}$ and $x \in \mathbb{C}_p$. -/
theorem daeheeSecondPoly_eq_sum_stirlingFirst_higherOrderBernoulli_neg (p : ℕ) [Fact p.Prime]
    (n k : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheeSecondPoly p k n x =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.stirlingFirst n l : ℂ_[p]) *
          Polynomial.aeval (-x) (Polynomial.higherOrderBernoulli k l) := by
  rw [daeheeSecondPoly_eq_sum_signedStirlingFirst_higherOrderBernoulli_neg]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsign := congrArg (Int.cast (R := ℂ_[p])) (Nat.neg_one_pow_mul_signedStirlingFirst n l)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at hsign
  rw [hsign]

/-- Theorem 8 (`main.tex:322-330`; Equation (23), `eq:23`, `main.tex:309-316`): unsigned
Stirling-first-kind expansion
$\widehat{D}_n^{(k)} = \sum_{l=0}^n \genfrac{[}{]}{0pt}{}{n}{l} B_l^{(k)}$ of higher-order Daehee
numbers of the second kind on $\mathbb{C}_p$. -/
theorem daeheeSecondNumber_eq_sum_stirlingFirst_higherOrderBernoulli (p : ℕ) [Fact p.Prime]
    (n k : ℕ) :
    PadicInt.daeheeSecondNumber p k n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.stirlingFirst n l : ℂ_[p]) * algebraMap ℚ ℂ_[p] (higherOrderBernoulli k l) := by
  rw [← daeheeSecondPoly_zero, daeheeSecondPoly_eq_sum_stirlingFirst_higherOrderBernoulli_neg,
    neg_zero]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Polynomial.aeval_higherOrderBernoulli_zero]

/-- Equations (22) and (23) (`eq:22` at `main.tex:297-303`, `eq:23` at `main.tex:309-316`):
signed Stirling-first-kind expansion
$\widehat{D}_n^{(k)} = \sum_{l=0}^n (-1)^{n - l} S_1(n, l)\, B_l^{(k)}$ of higher-order Daehee
numbers of the second kind on $\mathbb{C}_p$. -/
theorem daeheeSecondNumber_eq_sum_signedStirlingFirst_higherOrderBernoulli (p : ℕ) [Fact p.Prime]
    (n k : ℕ) :
    PadicInt.daeheeSecondNumber p k n =
      ∑ l ∈ Finset.range (n + 1),
        ((-1 : ℂ_[p]) ^ (n - l) * (Nat.signedStirlingFirst n l : ℂ_[p])) *
          algebraMap ℚ ℂ_[p] (higherOrderBernoulli k l) := by
  rw [← daeheeSecondPoly_zero, daeheeSecondPoly_eq_sum_signedStirlingFirst_higherOrderBernoulli_neg,
    neg_zero]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Polynomial.aeval_higherOrderBernoulli_zero]

end VolkenbornDirect

end PadicInt

/-! ### 2. Formal second-kind kernel and rational Daehee numbers and polynomials -/

namespace PowerSeries

open _root_.PowerSeries

/-- The formal second-kind Daehee generating kernel
$\frac{(1 - X)\log(1 - X)}{-X} = (1 - X) \sum_{n=0}^{\infty} \frac{X^n}{n + 1}
\in R\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def daeheeSecondKernel (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  (1 - PowerSeries.X) * PowerSeries.rescale (-1 : R) (PowerSeries.logOverX R)

/-- Definitional formula for `PowerSeries.daeheeSecondKernel`. -/
theorem daeheeSecondKernel_def {R : Type*} [CommRing R] [Algebra ℚ R] :
    daeheeSecondKernel R =
      (1 - PowerSeries.X) * PowerSeries.rescale (-1 : R) (PowerSeries.logOverX R) := by
  rfl

/-- Constant term of `PowerSeries.daeheeSecondKernel R`. -/
@[simp, grind =]
theorem constantCoeff_daeheeSecondKernel {R : Type*} [CommRing R] [Algebra ℚ R] :
    constantCoeff (daeheeSecondKernel R) = 1 := by
  rw [daeheeSecondKernel_def, map_mul, map_sub, map_one, constantCoeff_X, sub_zero, one_mul,
    ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff, constantCoeff_logOverX]

/-- Coefficient of $X^n$ in `PowerSeries.daeheeSecondKernel R`: equal to $1$ at $n = 0$ and
$-\frac{1}{n(n + 1)}$ for $n \ge 1$. -/
@[simp, grind =]
theorem coeff_daeheeSecondKernel {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    coeff n (daeheeSecondKernel R) =
      if n = 0 then 1 else algebraMap ℚ R (-1 / ((n : ℚ) * ((n + 1 : ℕ) : ℚ))) := by
  cases n with
  | zero =>
    rw [ite_eq_left rfl, coeff_zero_eq_constantCoeff, constantCoeff_daeheeSecondKernel]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), daeheeSecondKernel_def, sub_mul, one_mul, map_sub,
      coeff_succ_X_mul, coeff_rescale, coeff_rescale, coeff_logOverX, coeff_logOverX]
    have hpow : ∀ r : ℕ, (-1 : R) ^ r * algebraMap ℚ R ((-1 : ℚ) ^ r / ((r + 1 : ℕ) : ℚ)) =
        algebraMap ℚ R (1 / ((r + 1 : ℕ) : ℚ)) := fun r ↦ by
      rw [show (-1 : R) ^ r = algebraMap ℚ R ((-1 : ℚ) ^ r) by simp, ← map_mul]
      congr 1
      rw [div_eq_mul_inv, ← mul_assoc, ← mul_pow]; norm_num
    rw [hpow (m + 1), hpow m, ← map_sub]
    congr 1
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hm2 : ((m + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (m + 1))
    field_simp [hm1, hm2]
    push_cast; ring

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `daeheeSecondKernel`. -/
@[simp, grind =] theorem map_daeheeSecondKernel {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (daeheeSecondKernel R) = daeheeSecondKernel S := by
  ext n
  rw [coeff_map, coeff_daeheeSecondKernel, coeff_daeheeSecondKernel]
  split_ifs with hn
  · exact map_one f
  · exact RingHom.map_rat_algebraMap f _

/-- Rescaling `PowerSeries.daeheeSecondKernel R` by $-1$ yields $(1 + X) \frac{\log(1 + X)}{X}$. -/
theorem rescale_neg_one_daeheeSecondKernel {R : Type*} [CommRing R] [Algebra ℚ R] :
    rescale (-1 : R) (daeheeSecondKernel R) = (1 + X) * logOverX R := by
  rw [daeheeSecondKernel_def, map_mul, map_sub, map_one, rescale_X, map_neg, map_one, neg_mul,
    one_mul, sub_neg_eq_add, rescale_rescale, show (-1 : R) * (-1 : R) = 1 by ring, rescale_one,
    RingHom.id_apply]

end PowerSeries

section RationalDaeheeSecondDefs

/-- The rational higher-order Daehee number of the second kind $\widehat{D}_n^{(k)} \in \mathbb{Q}$
of order $k \in \mathbb{N}$ and index $n \in \mathbb{N}$, defined via the formal exponential
generating kernel by $\widehat{D}_n^{(k)} = n!\, [X^n]\bigl(\widehat{\mathcal{K}}(X)^k\bigr)$. -/
noncomputable def higherOrderDaeheeSecond (k n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.daeheeSecondKernel ℚ ^ k)

/-- Definitional formula for `higherOrderDaeheeSecond`. -/
theorem higherOrderDaeheeSecond_def (k n : ℕ) :
    higherOrderDaeheeSecond k n =
      (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.daeheeSecondKernel ℚ ^ k) := by
  rfl

/-- Dividing `higherOrderDaeheeSecond k n` by $n!$ recovers the $n$-th coefficient of
`PowerSeries.daeheeSecondKernel ℚ ^ k`. -/
theorem higherOrderDaeheeSecond_div_factorial (k n : ℕ) :
    higherOrderDaeheeSecond k n / (n.factorial : ℚ) =
      PowerSeries.coeff n (PowerSeries.daeheeSecondKernel ℚ ^ k) := by
  rw [higherOrderDaeheeSecond_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At index $n = 0$, $\widehat{D}_0^{(k)} = 1$ for every order $k \in \mathbb{N}$. -/
@[simp, grind =] theorem higherOrderDaeheeSecond_zero_right (k : ℕ) :
    higherOrderDaeheeSecond k 0 = 1 := by
  rw [higherOrderDaeheeSecond_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    PowerSeries.constantCoeff_daeheeSecondKernel, one_pow]

/-- At order $k = 0$, $\widehat{D}_n^{(0)} = \delta_{n, 0}$. -/
@[simp, grind =] theorem higherOrderDaeheeSecond_zero_left (n : ℕ) :
    higherOrderDaeheeSecond 0 n = if n = 0 then 1 else 0 := by
  rw [higherOrderDaeheeSecond_def, pow_zero, PowerSeries.coeff_one]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- Multinomial convolution expressing $\widehat{D}_n^{(k)}$ in terms of order-$1$ second-kind
Daehee numbers:
$\widehat{D}_n^{(k)} = \sum_{l_1 + \cdots + l_k = n} \binom{n}{l_1, \dots, l_k}
\prod_{i=1}^k \widehat{D}_{l_i}^{(1)}$. -/
theorem higherOrderDaeheeSecond_eq_sum_multinomial (k n : ℕ) :
    higherOrderDaeheeSecond k n =
      ∑ l ∈ Finset.Nat.antidiagonalTuple k n,
        (Nat.multinomial Finset.univ l : ℚ) *
          ∏ i : Fin k, higherOrderDaeheeSecond 1 (l i) := by
  have hmk : PowerSeries.daeheeSecondKernel ℚ =
      PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • higherOrderDaeheeSecond 1 m := by
    ext m
    rw [PowerSeries.coeff_mk, smul_eq_mul, inv_mul_eq_div, higherOrderDaeheeSecond_div_factorial,
      pow_one]
  rw [higherOrderDaeheeSecond_def, hmk, ← smul_eq_mul]
  exact PowerSeries.factorial_smul_coeff_pow_mk (higherOrderDaeheeSecond 1) k n

/-- The rational higher-order Daehee polynomial of the second kind
$\widehat{D}_n^{(k)}(X) \in \mathbb{Q}[X]$ of order $k \in \mathbb{N}$ and degree
$n \in \mathbb{N}$, defined in the falling Pochhammer basis by
$\widehat{D}_n^{(k)}(X) = \sum_{m=0}^n (-1)^m \binom{n}{m} \widehat{D}_{n-m}^{(k)} (X)_m$. -/
noncomputable def Polynomial.higherOrderDaeheeSecond (k n : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C
      ((-1 : ℚ) ^ m * (n.choose m : ℚ) *
        Papers.arxiv_1310_4637.higherOrderDaeheeSecond k (n - m)) *
      descPochhammer ℚ m

/-- Definitional falling-Pochhammer expansion of `Polynomial.higherOrderDaeheeSecond`. -/
theorem Polynomial.higherOrderDaeheeSecond_def (k n : ℕ) :
    Polynomial.higherOrderDaeheeSecond k n =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C
          ((-1 : ℚ) ^ m * (n.choose m : ℚ) *
            Papers.arxiv_1310_4637.higherOrderDaeheeSecond k (n - m)) *
          descPochhammer ℚ m := by
  rfl

private lemma aeval_descPochhammer_rat {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) (x : R) :
    Polynomial.aeval x (descPochhammer ℚ m) = (descPochhammer R m).eval x := by
  rw [← Polynomial.eval_map_algebraMap, descPochhammer_map]

/-- Evaluation of `Polynomial.higherOrderDaeheeSecond k n` at $x \in R$ in any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem Polynomial.aeval_higherOrderDaeheeSecond {R : Type*} [CommRing R] [Algebra ℚ R]
    (k n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n) =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : R) ^ m * (n.choose m : R) *
          algebraMap ℚ R (Papers.arxiv_1310_4637.higherOrderDaeheeSecond k (n - m)) *
          (descPochhammer R m).eval x := by
  rw [Polynomial.higherOrderDaeheeSecond_def, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, aeval_descPochhammer_rat, map_mul, map_mul, map_pow, map_neg,
    map_one, map_natCast]

/-- Rational evaluation of `Polynomial.higherOrderDaeheeSecond k n` at $x \in \mathbb{Q}$. -/
theorem Polynomial.eval_higherOrderDaeheeSecond (k n : ℕ) (x : ℚ) :
    (Polynomial.higherOrderDaeheeSecond k n).eval x =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ m * (n.choose m : ℚ) *
          Papers.arxiv_1310_4637.higherOrderDaeheeSecond k (n - m) *
          (descPochhammer ℚ m).eval x := by
  simpa using Polynomial.aeval_higherOrderDaeheeSecond (R := ℚ) k n x

/-- At degree $n = 0$, $\widehat{D}_0^{(k)}(X) = 1$ in $\mathbb{Q}[X]$. -/
@[simp, grind =] theorem Polynomial.higherOrderDaeheeSecond_zero_right (k : ℕ) :
    Polynomial.higherOrderDaeheeSecond k 0 = 1 := by
  rw [Polynomial.higherOrderDaeheeSecond_def, Finset.range_one, Finset.sum_singleton]; simp

/-- At order $k = 0$, $\widehat{D}_n^{(0)}(X) = (-1)^n (X)_n$ in $\mathbb{Q}[X]$. -/
@[simp, grind =] theorem Polynomial.higherOrderDaeheeSecond_zero_left (n : ℕ) :
    Polynomial.higherOrderDaeheeSecond 0 n = (-1) ^ n * descPochhammer ℚ n := by
  rw [Polynomial.higherOrderDaeheeSecond_def, Finset.sum_range_succ]
  have hlow : ∑ m ∈ Finset.range n,
      Polynomial.C ((-1 : ℚ) ^ m * (n.choose m : ℚ) *
        Papers.arxiv_1310_4637.higherOrderDaeheeSecond 0 (n - m)) *
        descPochhammer ℚ m = 0 := Finset.sum_eq_zero fun m hm ↦ by
    have hmn : m < n := Finset.mem_range.mp hm
    rw [Papers.arxiv_1310_4637.higherOrderDaeheeSecond_zero_left,
      ite_eq_right (by omega : n - m ≠ 0), mul_zero, map_zero, zero_mul]
  rw [hlow, zero_add, Nat.sub_self, Papers.arxiv_1310_4637.higherOrderDaeheeSecond_zero_left,
    ite_eq_left rfl, Nat.choose_self, Nat.cast_one, mul_one, mul_one, map_pow, map_neg, map_one]

/-- Rational evaluation at $0$: $\widehat{D}_n^{(k)}(0) = \widehat{D}_n^{(k)}$. -/
@[simp, grind =] theorem Polynomial.eval_zero_higherOrderDaeheeSecond (k n : ℕ) :
    (Polynomial.higherOrderDaeheeSecond k n).eval 0 =
      Papers.arxiv_1310_4637.higherOrderDaeheeSecond k n := by
  rw [Polynomial.eval_higherOrderDaeheeSecond, Finset.sum_range_succ']
  have htail : ∑ j ∈ Finset.range n,
      (-1 : ℚ) ^ (j + 1) * (n.choose (j + 1) : ℚ) *
        Papers.arxiv_1310_4637.higherOrderDaeheeSecond k (n - (j + 1)) *
        (descPochhammer ℚ (j + 1)).eval 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_descPochhammer,
      Nat.signedStirlingFirst_succ_zero, Int.cast_zero, mul_zero]
  rw [htail, zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
    descPochhammer_zero, Polynomial.eval_one]; ring

/-- Evaluation at $0 \in R$ in any commutative $\mathbb{Q}$-algebra $R$:
$\widehat{D}_n^{(k)}(0) = \widehat{D}_n^{(k)}$. -/
@[simp, grind =] theorem Polynomial.aeval_higherOrderDaeheeSecond_zero {R : Type*} [CommRing R]
    [Algebra ℚ R] (k n : ℕ) :
    Polynomial.aeval (0 : R) (Polynomial.higherOrderDaeheeSecond k n) =
      algebraMap ℚ R (Papers.arxiv_1310_4637.higherOrderDaeheeSecond k n) := by
  rw [← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    Polynomial.eval_zero_higherOrderDaeheeSecond]

end RationalDaeheeSecondDefs

/-! ### 3. Formal exponential generating series, rescaling, and compositional substitutions -/

namespace PowerSeries

open _root_.PowerSeries

section DaeheeSecondGeneratingSeries

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \widehat{D}_n^{(k)} \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of
higher-order Daehee numbers of the second kind over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def higherOrderDaeheeSecond (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (Papers.arxiv_1310_4637.higherOrderDaeheeSecond k n / (n.factorial : ℚ))

/-- Definitional formula for `PowerSeries.higherOrderDaeheeSecond`. -/
theorem higherOrderDaeheeSecond_def {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    higherOrderDaeheeSecond R k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R
          (Papers.arxiv_1310_4637.higherOrderDaeheeSecond k n / (n.factorial : ℚ)) := by
  rfl

@[simp, grind =] theorem coeff_higherOrderDaeheeSecond {R : Type*} [CommRing R] [Algebra ℚ R]
    (k n : ℕ) :
    coeff n (higherOrderDaeheeSecond R k) =
      algebraMap ℚ R
        (Papers.arxiv_1310_4637.higherOrderDaeheeSecond k n / (n.factorial : ℚ)) := by
  rw [higherOrderDaeheeSecond_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_higherOrderDaeheeSecond {R : Type*} [CommRing R]
    [Algebra ℚ R] (k : ℕ) : constantCoeff (higherOrderDaeheeSecond R k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_higherOrderDaeheeSecond,
    Papers.arxiv_1310_4637.higherOrderDaeheeSecond_zero_right, Nat.factorial_zero, Nat.cast_one,
    div_one, map_one]

/-- Equation (24) (`eq:24`, `main.tex:335-340`): formal exponential generating series factorization
$\sum_{n=0}^{\infty} \widehat{D}_n^{(k)} \frac{X^n}{n!} =
\left(\frac{(1 - X)\log(1 - X)}{-X}\right)^k$ in $R\llbracket X \rrbracket$. -/
theorem higherOrderDaeheeSecond_eq_pow {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    higherOrderDaeheeSecond R k = daeheeSecondKernel R ^ k := by
  ext n
  rw [coeff_higherOrderDaeheeSecond, Papers.arxiv_1310_4637.higherOrderDaeheeSecond_div_factorial,
    ← coeff_map, map_pow, map_daeheeSecondKernel]

@[simp, grind =] theorem map_higherOrderDaeheeSecond {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) :
    map f (higherOrderDaeheeSecond R k) = higherOrderDaeheeSecond S k := by
  ext n; simp [RingHom.map_rat_algebraMap]

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \widehat{D}_n^{(k)}(x) \frac{X^n}{n!} \in R\llbracket X \rrbracket$ of
higher-order Daehee polynomials of the second kind evaluated at $x \in R$. -/
noncomputable def higherOrderDaeheeSecondPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n)

/-- Definitional formula for `PowerSeries.higherOrderDaeheeSecondPoly`. -/
theorem higherOrderDaeheeSecondPoly_def {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (x : R) :
    higherOrderDaeheeSecondPoly k x =
      PowerSeries.mk fun n ↦
        (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n) := by
  rfl

@[simp, grind =] theorem coeff_higherOrderDaeheeSecondPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) (x : R) (n : ℕ) :
    coeff n (higherOrderDaeheeSecondPoly k x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n) := by
  rw [higherOrderDaeheeSecondPoly_def, coeff_mk]

@[simp, grind =] theorem constantCoeff_higherOrderDaeheeSecondPoly {R : Type*} [CommRing R]
    [Algebra ℚ R] (k : ℕ) (x : R) : constantCoeff (higherOrderDaeheeSecondPoly k x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_higherOrderDaeheeSecondPoly, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_smul, Polynomial.higherOrderDaeheeSecond_zero_right, map_one]

@[simp, grind =] theorem higherOrderDaeheeSecondPoly_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (k : ℕ) : higherOrderDaeheeSecondPoly k (0 : R) = higherOrderDaeheeSecond R k := by
  ext n
  rw [coeff_higherOrderDaeheeSecondPoly, Polynomial.aeval_higherOrderDaeheeSecond_zero,
    coeff_higherOrderDaeheeSecond, Algebra.smul_def, ← map_mul, inv_mul_eq_div]

@[simp, grind =] theorem map_higherOrderDaeheeSecondPoly {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommRing S] [Algebra ℚ S] (f : R →+* S) (k : ℕ) (x : R) :
    map f (higherOrderDaeheeSecondPoly k x) = higherOrderDaeheeSecondPoly k (f x) := by
  ext n
  have hcomp : f.comp (algebraMap ℚ R) = algebraMap ℚ S :=
    RingHom.ext (RingHom.map_rat_algebraMap f)
  rw [coeff_map, coeff_higherOrderDaeheeSecondPoly, coeff_higherOrderDaeheeSecondPoly,
    Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap,
    Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp]

/-- Equation (30) (`eq:30`, `main.tex:391-396`): formal exponential generating series factorization
$\sum_{n=0}^{\infty} \widehat{D}_n^{(k)}(x) \frac{X^n}{n!} =
\left(\frac{(1 - X)\log(1 - X)}{-X}\right)^k (1 - X)^x$ over any commutative $\mathbb{Q}$-algebra
binomial ring $R$. -/
theorem higherOrderDaeheeSecondPoly_eq_pow_mul_rescale_binomialSeries {R : Type*} [CommRing R]
    [Algebra ℚ R] [BinomialRing R] (k : ℕ) (x : R) :
    higherOrderDaeheeSecondPoly k x =
      daeheeSecondKernel R ^ k * rescale (-1 : R) (binomialSeries R x) := by
  rw [← higherOrderDaeheeSecond_eq_pow (R := R) k, mul_comm]
  ext n
  rw [coeff_higherOrderDaeheeSecondPoly, Polynomial.aeval_higherOrderDaeheeSecond,
    Algebra.smul_def, Finset.mul_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [coeff_rescale, coeff_binomialSeries_eq_descPochhammer, coeff_higherOrderDaeheeSecond]
  have hrat :
      (n.factorial : ℚ)⁻¹ *
          ((n.choose m : ℚ) * Papers.arxiv_1310_4637.higherOrderDaeheeSecond k (n - m)) =
        (1 / (m.factorial : ℚ)) *
          (Papers.arxiv_1310_4637.higherOrderDaeheeSecond k (n - m) /
            ((n - m).factorial : ℚ)) := by
    have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
        (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hle
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))]
    rw [← hch]; ring
  have hmap := congrArg (algebraMap ℚ R) hrat
  rw [map_mul, map_mul, map_natCast, map_mul] at hmap
  linear_combination (-1 : R) ^ m * (descPochhammer R m).eval x * hmap

/-- Equation (31) (`eq:31`, `main.tex:401-405`): sign-rescaled formal generating-series identity
$\sum_{n=0}^{\infty} (-1)^n \widehat{D}_n^{(k)}(x) \frac{X^n}{n!} =
\left(\frac{\log(1 + X)}{X}\right)^k (1 + X)^{x + k}$ over any commutative $\mathbb{Q}$-algebra
binomial ring $R$. -/
theorem rescale_neg_one_higherOrderDaeheeSecondPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    [BinomialRing R] (k : ℕ) (x : R) :
    rescale (-1 : R) (higherOrderDaeheeSecondPoly k x) =
      logOverX R ^ k * binomialSeries R (x + (k : R)) := by
  rw [higherOrderDaeheeSecondPoly_eq_pow_mul_rescale_binomialSeries, map_mul, map_pow,
    rescale_neg_one_daeheeSecondKernel, rescale_rescale, show (-1 : R) * (-1 : R) = 1 by ring,
    rescale_one, RingHom.id_apply, mul_pow, ← binomialSeries_nat (R := R) (A := R) k,
    mul_comm ((binomialSeries R (k : R))), mul_assoc, ← binomialSeries_add, add_comm (k : R) x]

private lemma hasSubst_one_sub_rescale_neg_one_exp (R : Type*) [CommRing R] [Algebra ℚ R] :
    HasSubst (1 - rescale (-1 : R) (exp R)) := by
  refine HasSubst.of_constantCoeff_zero' ?_
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff, constantCoeff_exp, sub_self]

private lemma subst_one_sub_rescale_neg_one_exp_rescale_neg_one {R : Type*} [CommRing R]
    [Algebra ℚ R] (f : R⟦X⟧) :
    subst (1 - rescale (-1 : R) (exp R)) (rescale (-1 : R) f) =
      rescale (-1 : R) (subst (exp R - 1) f) := by
  let U : R⟦X⟧ := 1 - rescale (-1 : R) (exp R)
  have hU : HasSubst U := hasSubst_one_sub_rescale_neg_one_exp R
  have hnegX : HasSubst ((-1 : R) • X : R⟦X⟧) := HasSubst.smul_X' (-1 : R)
  have hmid : subst U ((-1 : R) • X : R⟦X⟧) = subst ((-1 : R) • X : R⟦X⟧) (exp R - 1) := by
    rw [subst_smul hU (-1 : R) X, subst_X hU, ← rescale_eq_subst, map_sub, map_one]
    dsimp only [U]
    rw [neg_one_smul, neg_sub]
  rw [rescale_eq_subst (-1 : R) f, subst_comp_subst_apply hnegX hU f, hmid,
    ← subst_comp_subst_apply HasSubst.exp_sub_one hnegX f, ← rescale_eq_subst]

/-- Compositional substitution of $1 - \exp(-X)$ into `PowerSeries.daeheeSecondKernel R` recovers
`bernoulliPowerSeries R`. -/
theorem subst_one_sub_rescale_neg_one_exp_daeheeSecondKernel (R : Type*) [CommRing R]
    [Algebra ℚ R] :
    subst (1 - rescale (-1 : R) (exp R)) (daeheeSecondKernel R) = bernoulliPowerSeries R := by
  let U : R⟦X⟧ := 1 - rescale (-1 : R) (exp R)
  have hU : HasSubst U := hasSubst_one_sub_rescale_neg_one_exp R
  have h1sub : subst U (1 - X : R⟦X⟧) = rescale (-1 : R) (exp R) := by
    rw [subst_sub hU, ← coe_substAlgHom hU, map_one, substAlgHom_X hU]
    dsimp only [U]; ring
  rw [daeheeSecondKernel_def, subst_mul hU, h1sub,
    subst_one_sub_rescale_neg_one_exp_rescale_neg_one, subst_logOverX_exp_sub_one]
  let E : R⟦X⟧ := exp R
  let Em : R⟦X⟧ := rescale (-1 : R) E
  let G : R⟦X⟧ := bernoulliPowerSeries R
  let Gm : R⟦X⟧ := rescale (-1 : R) G
  change Em * Gm = G
  have h1 : G * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one R
  have h2 : Gm * (Em - 1) = -X := by
    have hres := congrArg (rescale (-1 : R)) h1
    rwa [map_mul, map_sub, map_one, rescale_X, map_neg, map_one, neg_mul, one_mul] at hres
  have hE : E * Em = 1 := by
    simpa [E, Em, rescale_one, rescale_zero] using exp_mul_exp_eq_exp_add (A := R) (1 : R) (-1 : R)
  rw [← X_mul_inj]
  linear_combination -Em * Gm * h1 + G * Gm * hE - G * h2

/-- Equation (25) (`eq:25`, `main.tex:344-347`): compositional substitution along
$1 - \exp(-X)$ transforming the $k$-th second-kind Daehee exponential generating series into the
$k$-th higher-order Bernoulli generating series:
$\sum_{n=0}^{\infty} \widehat{D}_n^{(k)} \frac{(1 - e^{-X})^n}{n!} =
\sum_{m=0}^{\infty} B_m^{(k)} \frac{X^m}{m!}$. -/
theorem subst_one_sub_rescale_neg_one_exp_higherOrderDaeheeSecond (R : Type*) [CommRing R]
    [Algebra ℚ R] (k : ℕ) :
    subst (1 - rescale (-1 : R) (exp R)) (higherOrderDaeheeSecond R k) =
      higherOrderBernoulli R k := by
  have hU : HasSubst (1 - rescale (-1 : R) (exp R)) := hasSubst_one_sub_rescale_neg_one_exp R
  rw [higherOrderDaeheeSecond_eq_pow, subst_pow hU,
    subst_one_sub_rescale_neg_one_exp_daeheeSecondKernel, higherOrderBernoulli_eq_pow]

/-- Equation (32) (`eq:32`, `main.tex:419-422`): compositional substitution along
$1 - \exp(-X)$ transforming `higherOrderDaeheeSecondPoly k x` into
`higherOrderBernoulliPoly k (-x)`:
$\sum_{n=0}^{\infty} \widehat{D}_n^{(k)}(x) \frac{(1 - e^{-X})^n}{n!} =
\sum_{m=0}^{\infty} B_m^{(k)}(-x) \frac{X^m}{m!}$. -/
theorem subst_one_sub_rescale_neg_one_exp_higherOrderDaeheeSecondPoly {R : Type*} [CommRing R]
    [Algebra ℚ R] (k : ℕ) (x : R) :
    subst (1 - rescale (-1 : R) (exp R)) (higherOrderDaeheeSecondPoly k x) =
      higherOrderBernoulliPoly k (-x) := by
  let _ : Module ℚ≥0 R := Module.compHom R (NNRat.castHom ℚ)
  have hU : HasSubst (1 - rescale (-1 : R) (exp R)) := hasSubst_one_sub_rescale_neg_one_exp R
  rw [higherOrderDaeheeSecondPoly_eq_pow_mul_rescale_binomialSeries, subst_mul hU, subst_pow hU,
    subst_one_sub_rescale_neg_one_exp_daeheeSecondKernel,
    subst_one_sub_rescale_neg_one_exp_rescale_neg_one, subst_binomialSeries_exp_sub_one,
    rescale_rescale, mul_neg_one, higherOrderBernoulliPoly_eq_pow_mul_rescale_exp]

end DaeheeSecondGeneratingSeries

end PowerSeries

/-! ### 4. Algebraic inversions, $p$-independence, and main theorems -/

section MainTheorems

private lemma neg_one_pow_mul_neg_one_pow {R : Type*} [CommRing R] {a b : ℕ} (hab : b ≤ a) :
    (-1 : R) ^ a * (-1 : R) ^ b = (-1 : R) ^ (a - b) := by
  rw [← pow_add, show a + b = (a - b) + 2 * b by omega, pow_add, pow_mul]; norm_num

private lemma coeff_one_sub_rescale_neg_one_exp_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (n m : ℕ) :
    PowerSeries.coeff m ((1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) ^ n) =
      (n.factorial : R) * (-1 : R) ^ (m - n) * (Nat.stirlingSecond m n : R) *
        algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
  have hbase : (1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) =
      (-1 : R⟦X⟧) * PowerSeries.rescale (-1 : R) (PowerSeries.exp R - 1) := by
    rw [map_sub, map_one]; ring
  rw [hbase, mul_pow, ← map_pow, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow]
  have hneg : ((-1 : R⟦X⟧) ^ n) = PowerSeries.C ((-1 : R) ^ n) := by
    rw [map_pow, map_neg, map_one]
  rw [hneg, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, div_eq_mul_inv, map_mul, map_natCast]
  rcases le_or_gt n m with hnm | hgt
  · have hsign : (-1 : R) ^ n * (-1 : R) ^ m = (-1 : R) ^ (m - n) := by
      rw [mul_comm, neg_one_pow_mul_neg_one_pow hnm]
    linear_combination (n.factorial : R) * (Nat.stirlingSecond m n : R) *
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * hsign
  · rw [Nat.stirlingSecond_eq_zero_of_lt hgt, Nat.cast_zero]; ring

private lemma neg_one_zpow_sub_eq_pow {K : Type*} [Field K] {n m : ℕ} (hnm : n ≤ m) :
    (-1 : K) ^ ((n : ℤ) - (m : ℤ)) = (-1 : K) ^ (m - n) := by
  rw [show (n : ℤ) - (m : ℤ) = -((m - n : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow,
    inv_neg, inv_one]

private lemma neg_one_zpow_sub_eq_pow' {K : Type*} [Field K] {n m : ℕ} (hnm : n ≤ m) :
    (-1 : K) ^ ((m : ℤ) - (n : ℤ)) = (-1 : K) ^ (m - n) := by
  rw [show (m : ℤ) - (n : ℤ) = ((m - n : ℕ) : ℤ) by omega, zpow_natCast]

/-- Equation (33) (`eq:33`, `main.tex:424-427`): algebraic expansion
$B_m^{(k)}(-x) = \sum_{n=0}^m \widehat{D}_n^{(k)}(x) (-1)^{m - n} S_2(m, n)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem Polynomial.aeval_higherOrderBernoulli_neg_eq_sum_higherOrderDaeheeSecond_stirlingSecond
    {R : Type*} [CommRing R] [Algebra ℚ R] (m k : ℕ) (x : R) :
    Polynomial.aeval (-x) (Polynomial.higherOrderBernoulli k m) =
      ∑ n ∈ Finset.range (m + 1),
        Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n) *
          (-1 : R) ^ (m - n) * (Nat.stirlingSecond m n : R) := by
  have hU : PowerSeries.HasSubst (1 - PowerSeries.rescale (-1 : R) (PowerSeries.exp R)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_exp, sub_self])
  have hps := congrArg (fun F : R⟦X⟧ ↦ (m.factorial : ℚ) • PowerSeries.coeff m F)
    (PowerSeries.subst_one_sub_rescale_neg_one_exp_higherOrderDaeheeSecondPoly k x)
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [PowerSeries.coeff_higherOrderBernoulliPoly, smul_inv_smul₀ hm0,
    PowerSeries.coeff_subst' hU,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))] at hps
  · rw [← hps, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [smul_eq_mul, PowerSeries.coeff_higherOrderDaeheeSecondPoly,
      coeff_one_sub_rescale_neg_one_exp_pow, Algebra.smul_def, Algebra.smul_def]
    have h1 : algebraMap ℚ R (m.factorial : ℚ) * algebraMap ℚ R (m.factorial : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hm0, map_one]
    have h2 : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R) = 1 := by
      rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul, inv_mul_cancel₀ hn0, map_one]
    linear_combination
      Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n) * (-1 : R) ^ (m - n) *
        (Nat.stirlingSecond m n : R) *
        (algebraMap ℚ R (m.factorial : ℚ) * algebraMap ℚ R (m.factorial : ℚ)⁻¹ * h2 + h1)
  · intro n hn
    rw [Function.mem_support, smul_eq_mul] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnm
    exact hn (by
      rw [coeff_one_sub_rescale_neg_one_exp_pow, Nat.stirlingSecond_eq_zero_of_lt (by omega),
        Nat.cast_zero, mul_zero, zero_mul, mul_zero])

/-- Theorem 11 (`main.tex:432-438`; Equation (33), `eq:33`, `main.tex:424-427`): polynomial identity
$B_m^{(k)}(-X) = \sum_{n=0}^m \widehat{D}_n^{(k)}(X) (-1)^{m - n} S_2(m, n)$ in $\mathbb{Q}[X]$. -/
theorem Polynomial.higherOrderBernoulli_comp_neg_X_eq_sum_daeheeSecond_stirlingSecond (m k : ℕ) :
    (Polynomial.higherOrderBernoulli k m).comp (-Polynomial.X) =
      ∑ n ∈ Finset.range (m + 1),
        Polynomial.higherOrderDaeheeSecond k n * (-1) ^ (m - n) *
          (Nat.stirlingSecond m n : ℚ[X]) := by
  apply Polynomial.funext; intro q
  have h := Polynomial.aeval_higherOrderBernoulli_neg_eq_sum_higherOrderDaeheeSecond_stirlingSecond
    (R := ℚ) m k q
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_natCast] at h ⊢
  exact h

/-- Equation (28) (`eq:28`, `main.tex:373-380`): algebraic signed Stirling-first-kind expansion
$\widehat{D}_n^{(k)}(x) = \sum_{l=0}^n (-1)^{n - l} S_1(n, l)\, B_l^{(k)}(-x)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem Polynomial.aeval_higherOrderDaeheeSecond_eq_sum_signedStirlingFirst
    {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n) =
      ∑ l ∈ Finset.range (n + 1),
        ((-1 : R) ^ (n - l) * (Nat.signedStirlingFirst n l : R)) *
          Polynomial.aeval (-x) (Polynomial.higherOrderBernoulli k l) := by
  let f : ℕ → R := fun j ↦ (-1 : R) ^ j *
    Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k j)
  let g : ℕ → R := fun m ↦ (-1 : R) ^ m *
    Polynomial.aeval (-x) (Polynomial.higherOrderBernoulli k m)
  have hfg : ∀ m, g m = ∑ j ∈ Finset.range (m + 1), Nat.stirlingSecond m j • f j := fun m ↦ by
    dsimp only [f, g]
    rw [Polynomial.aeval_higherOrderBernoulli_neg_eq_sum_higherOrderDaeheeSecond_stirlingSecond,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsign : (-1 : R) ^ m * (-1 : R) ^ (m - j) = (-1 : R) ^ j := by
      rw [neg_one_pow_mul_neg_one_pow (Nat.sub_le m j), Nat.sub_sub_self hjm]
    rw [nsmul_eq_mul]
    linear_combination
      Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k j) *
        (Nat.stirlingSecond m j : R) * hsign
  have hinv := (Nat.stirling_inversion_iff f g).mp hfg n
  have hmul := congrArg ((-1 : R) ^ n * ·) hinv
  dsimp only [f, g] at hmul
  have hlhs : (-1 : R) ^ n * ((-1 : R) ^ n *
      Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n)) =
      Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hlhs, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hsign : (-1 : R) ^ n * (-1 : R) ^ l = (-1 : R) ^ (n - l) :=
    neg_one_pow_mul_neg_one_pow hln
  rw [zsmul_eq_mul]
  linear_combination
    (Nat.signedStirlingFirst n l : R) *
      Polynomial.aeval (-x) (Polynomial.higherOrderBernoulli k l) * hsign

/-- Equation (28) (`eq:28`, `main.tex:373-380`): polynomial signed Stirling-first-kind expansion
$\widehat{D}_n^{(k)}(X) = \sum_{l=0}^n (-1)^{n - l} S_1(n, l)\, B_l^{(k)}(-X)$ in
$\mathbb{Q}[X]$. -/
theorem Polynomial.higherOrderDaeheeSecond_eq_sum_signedStirlingFirst_bernoulli_neg (n k : ℕ) :
    Polynomial.higherOrderDaeheeSecond k n =
      ∑ l ∈ Finset.range (n + 1),
        ((-1 : ℚ[X]) ^ (n - l) * (Nat.signedStirlingFirst n l : ℚ[X])) *
          (Polynomial.higherOrderBernoulli k l).comp (-Polynomial.X) := by
  apply Polynomial.funext; intro q
  have h := Polynomial.aeval_higherOrderDaeheeSecond_eq_sum_signedStirlingFirst (R := ℚ) n k q
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one, Polynomial.eval_intCast, Polynomial.eval_comp, Polynomial.eval_X] at h ⊢
  exact h

/-- Equation (29) (`eq:29`, `main.tex:384-386`): polynomial unsigned Stirling-first-kind expansion
$\widehat{D}_n^{(k)}(X) = \sum_{l=0}^n \genfrac{[}{]}{0pt}{}{n}{l} B_l^{(k)}(-X)$ in
$\mathbb{Q}[X]$. -/
theorem Polynomial.higherOrderDaeheeSecond_eq_sum_stirlingFirst_higherOrderBernoulli_neg
    (n k : ℕ) :
    Polynomial.higherOrderDaeheeSecond k n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.stirlingFirst n l : ℚ[X]) *
          (Polynomial.higherOrderBernoulli k l).comp (-Polynomial.X) := by
  rw [Polynomial.higherOrderDaeheeSecond_eq_sum_signedStirlingFirst_bernoulli_neg]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsign := congrArg (Int.cast (R := ℚ[X])) (Nat.neg_one_pow_mul_signedStirlingFirst n l)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at hsign
  rw [hsign]

/-- Theorem 8 (`main.tex:322-330`; Equation (23), `eq:23`, `main.tex:309-316`): rational unsigned
Stirling-first-kind expansion
$\widehat{D}_n^{(k)} = \sum_{l=0}^n \genfrac{[}{]}{0pt}{}{n}{l} B_l^{(k)}$ in $\mathbb{Q}$. -/
theorem higherOrderDaeheeSecond_eq_sum_stirlingFirst_higherOrderBernoulli (n k : ℕ) :
    higherOrderDaeheeSecond k n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.stirlingFirst n l : ℚ) * higherOrderBernoulli k l := by
  have h := congrArg (Polynomial.eval 0)
    (Polynomial.higherOrderDaeheeSecond_eq_sum_stirlingFirst_higherOrderBernoulli_neg n k)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_comp] using h

/-- Equation (23) (`eq:23`, `main.tex:309-316`): rational signed Stirling-first-kind expansion
$\widehat{D}_n^{(k)} = \sum_{l=0}^n (-1)^{n - l} S_1(n, l)\, B_l^{(k)}$ in $\mathbb{Q}$. -/
theorem higherOrderDaeheeSecond_eq_sum_signedStirlingFirst_higherOrderBernoulli (n k : ℕ) :
    higherOrderDaeheeSecond k n =
      ∑ l ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - l) * (Nat.signedStirlingFirst n l : ℚ)) * higherOrderBernoulli k l := by
  have h := congrArg (Polynomial.eval 0)
    (Polynomial.higherOrderDaeheeSecond_eq_sum_signedStirlingFirst_bernoulli_neg n k)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_comp] using h

/-- Prime-independence bridge for second-kind higher-order Daehee polynomials: for every prime $p$,
`PadicInt.daeheeSecondPoly p k n x` agrees with the evaluation of the rational polynomial
`Polynomial.higherOrderDaeheeSecond k n` at $x \in \mathbb{C}_p$. -/
theorem PadicInt.daeheeSecondPoly_eq_aeval (p : ℕ) [Fact p.Prime] (k n : ℕ) (x : ℂ_[p]) :
    PadicInt.daeheeSecondPoly p k n x =
      Polynomial.aeval x (Polynomial.higherOrderDaeheeSecond k n) := by
  rw [PadicInt.daeheeSecondPoly_eq_sum_signedStirlingFirst_higherOrderBernoulli_neg,
    Polynomial.aeval_higherOrderDaeheeSecond_eq_sum_signedStirlingFirst]

/-- Prime-independence bridge for second-kind higher-order Daehee numbers: for every prime $p$,
`PadicInt.daeheeSecondNumber p k n` is the image of `higherOrderDaeheeSecond k n : ℚ` in
$\mathbb{C}_p$. -/
theorem PadicInt.daeheeSecondNumber_eq_algebraMap (p : ℕ) [Fact p.Prime] (k n : ℕ) :
    PadicInt.daeheeSecondNumber p k n = algebraMap ℚ ℂ_[p] (higherOrderDaeheeSecond k n) := by
  rw [← PadicInt.daeheeSecondPoly_zero, PadicInt.daeheeSecondPoly_eq_aeval,
    Polynomial.aeval_higherOrderDaeheeSecond_zero]

/-- Equation (26) (`eq:26`, `main.tex:349-351`): rational Stirling-second-kind expansion
$B_m^{(k)} = \sum_{n=0}^m \widehat{D}_n^{(k)} (-1)^{m - n} S_2(m, n)$ in $\mathbb{Q}$. -/
theorem higherOrderBernoulli_eq_sum_higherOrderDaeheeSecond_pow_stirlingSecond (m k : ℕ) :
    higherOrderBernoulli k m =
      ∑ n ∈ Finset.range (m + 1),
        higherOrderDaeheeSecond k n * (-1 : ℚ) ^ (m - n) * (Nat.stirlingSecond m n : ℚ) := by
  have h := Polynomial.aeval_higherOrderBernoulli_neg_eq_sum_higherOrderDaeheeSecond_stirlingSecond
    (R := ℚ) m k 0
  simpa using h

/-- Theorem 9 (`main.tex:356-362`): rational Stirling-second-kind expansion with integer sign
exponent
$B_m^{(k)} = \sum_{n=0}^m \widehat{D}_n^{(k)} (-1)^{n - m} S_2(m, n)$ in $\mathbb{Q}$. -/
theorem higherOrderBernoulli_eq_sum_higherOrderDaeheeSecond_zpow_stirlingSecond (m k : ℕ) :
    higherOrderBernoulli k m =
      ∑ n ∈ Finset.range (m + 1),
        higherOrderDaeheeSecond k n * (-1 : ℚ) ^ ((n : ℤ) - (m : ℤ)) *
          (Nat.stirlingSecond m n : ℚ) := by
  rw [higherOrderBernoulli_eq_sum_higherOrderDaeheeSecond_pow_stirlingSecond]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [neg_one_zpow_sub_eq_pow hnm]

/-- Theorem 9 (`main.tex:356-362`): Stirling-second-kind expansion of higher-order Bernoulli numbers
on $\mathbb{C}_p$ with integer sign exponent:
$B_m^{(k)} = \sum_{n=0}^m \widehat{D}_n^{(k)} (-1)^{n - m} S_2(m, n)$. -/
theorem PadicInt.higherOrderBernoulli_eq_sum_daeheeSecondNumber_zpow_stirlingSecond (p : ℕ)
    [Fact p.Prime] (m k : ℕ) :
    algebraMap ℚ ℂ_[p] (higherOrderBernoulli k m) =
      ∑ n ∈ Finset.range (m + 1),
        PadicInt.daeheeSecondNumber p k n * (-1 : ℂ_[p]) ^ ((n : ℤ) - (m : ℤ)) *
          (Nat.stirlingSecond m n : ℂ_[p]) := by
  rw [higherOrderBernoulli_eq_sum_higherOrderDaeheeSecond_zpow_stirlingSecond, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [PadicInt.daeheeSecondNumber_eq_algebraMap, map_mul, map_mul, map_zpow₀, map_neg, map_one,
    map_natCast]

/-- Equation (26) (`eq:26`, `main.tex:349-351`): Stirling-second-kind expansion of higher-order
Bernoulli numbers on $\mathbb{C}_p$ with natural-number sign exponent:
$B_m^{(k)} = \sum_{n=0}^m \widehat{D}_n^{(k)} (-1)^{m - n} S_2(m, n)$. -/
theorem PadicInt.higherOrderBernoulli_eq_sum_daeheeSecondNumber_pow_stirlingSecond (p : ℕ)
    [Fact p.Prime] (m k : ℕ) :
    algebraMap ℚ ℂ_[p] (higherOrderBernoulli k m) =
      ∑ n ∈ Finset.range (m + 1),
        PadicInt.daeheeSecondNumber p k n * (-1 : ℂ_[p]) ^ (m - n) *
          (Nat.stirlingSecond m n : ℂ_[p]) := by
  rw [PadicInt.higherOrderBernoulli_eq_sum_daeheeSecondNumber_zpow_stirlingSecond]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [neg_one_zpow_sub_eq_pow hnm]

/-- Theorem 10 (`main.tex:409-415`; Equation (31), `eq:31`, `main.tex:401-405`): Nörlund--Carlitz
polynomial identity
$(-1)^n \widehat{D}_n^{(k)}(X) = B_n^{(n + k + 1)}(X + k + 1)$ in $\mathbb{Q}[X]$. -/
theorem Polynomial.neg_one_pow_higherOrderDaeheeSecond_eq_higherOrderBernoulli (n k : ℕ) :
    (-1) ^ n * Polynomial.higherOrderDaeheeSecond k n =
      (Polynomial.higherOrderBernoulli (n + k + 1) n).comp
        (Polynomial.X + Polynomial.C ((k : ℚ) + 1)) := by
  apply Polynomial.funext; intro q
  have hps := congrArg (fun F : ℚ⟦X⟧ ↦ (n.factorial : ℚ) • PowerSeries.coeff n F)
    (PowerSeries.rescale_neg_one_higherOrderDaeheeSecondPoly (R := ℚ) k q)
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.factorial_smul_coeff_logOverX_pow_mul_binomialSeries,
    PowerSeries.coeff_rescale, PowerSeries.coeff_higherOrderDaeheeSecondPoly] at hps
  simp only [smul_eq_mul, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
    at hps
  have hlhs : (n.factorial : ℚ) *
      ((-1 : ℚ) ^ n * ((n.factorial : ℚ)⁻¹ * (Polynomial.higherOrderDaeheeSecond k n).eval q)) =
      ((-1 : ℚ[X]) ^ n * Polynomial.higherOrderDaeheeSecond k n).eval q := by
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]
    calc
      (n.factorial : ℚ) *
          ((-1 : ℚ) ^ n * ((n.factorial : ℚ)⁻¹ * (Polynomial.higherOrderDaeheeSecond k n).eval q))
          = ((n.factorial : ℚ) * (n.factorial : ℚ)⁻¹) *
              ((-1 : ℚ) ^ n * (Polynomial.higherOrderDaeheeSecond k n).eval q) := by ring
      _ = (-1 : ℚ) ^ n * (Polynomial.higherOrderDaeheeSecond k n).eval q := by
            rw [mul_inv_cancel₀ hn0, one_mul]
  rw [← hlhs, hps]
  simp [Polynomial.eval_comp, add_assoc]

/-- Theorem 10 (`main.tex:409-415`): rational Nörlund--Carlitz identity
$(-1)^n \widehat{D}_n^{(k)} = B_n^{(n + k + 1)}(k + 1)$ in $\mathbb{Q}$. -/
theorem neg_one_pow_higherOrderDaeheeSecond_eq_higherOrderBernoulli (n k : ℕ) :
    (-1 : ℚ) ^ n * higherOrderDaeheeSecond k n =
      (Polynomial.higherOrderBernoulli (n + k + 1) n).eval ((k : ℚ) + 1) := by
  have h := congrArg (Polynomial.eval 0)
    (Polynomial.neg_one_pow_higherOrderDaeheeSecond_eq_higherOrderBernoulli n k)
  simpa [Polynomial.eval_comp] using h

/-- Theorem 10 (`main.tex:409-415`; Equation (31), `eq:31`, `main.tex:401-405`): Nörlund--Carlitz
identity $(-1)^n \widehat{D}_n^{(k)}(x) = B_n^{(n + k + 1)}(x + k + 1)$ on $\mathbb{C}_p$ for all
$n, k \in \mathbb{N}$ and $x \in \mathbb{C}_p$. -/
theorem PadicInt.neg_one_pow_daeheeSecondPoly_eq_higherOrderBernoulli (p : ℕ) [Fact p.Prime]
    (n k : ℕ) (x : ℂ_[p]) :
    (-1 : ℂ_[p]) ^ n * PadicInt.daeheeSecondPoly p k n x =
      Polynomial.aeval (x + (k : ℂ_[p]) + 1) (Polynomial.higherOrderBernoulli (n + k + 1) n) := by
  rw [PadicInt.daeheeSecondPoly_eq_aeval]
  have h := congrArg (Polynomial.aeval x)
    (Polynomial.neg_one_pow_higherOrderDaeheeSecond_eq_higherOrderBernoulli n k)
  simpa [Polynomial.aeval_comp, add_assoc] using h

/-- Theorem 10 (`main.tex:409-415`): specialization
$(-1)^n \widehat{D}_n^{(k)} = B_n^{(n + k + 1)}(k + 1)$ on $\mathbb{C}_p$. -/
theorem PadicInt.neg_one_pow_daeheeSecondNumber_eq_higherOrderBernoulli (p : ℕ) [Fact p.Prime]
    (n k : ℕ) :
    (-1 : ℂ_[p]) ^ n * PadicInt.daeheeSecondNumber p k n =
      Polynomial.aeval ((k : ℂ_[p]) + 1) (Polynomial.higherOrderBernoulli (n + k + 1) n) := by
  simpa using PadicInt.neg_one_pow_daeheeSecondPoly_eq_higherOrderBernoulli p n k 0

/-- Theorem 11 (`main.tex:432-438`; Equation (33), `eq:33`, `main.tex:424-427`): polynomial
Stirling-second-kind expansion
$B_m^{(k)}(-x) = \sum_{n=0}^m \widehat{D}_n^{(k)}(x) (-1)^{m - n} S_2(m, n)$ on $\mathbb{C}_p$
for all $m, k \in \mathbb{N}$ and $x \in \mathbb{C}_p$. -/
theorem PadicInt.higherOrderBernoulli_neg_eq_sum_daeheeSecondPoly_stirlingSecond (p : ℕ)
    [Fact p.Prime] (m k : ℕ) (x : ℂ_[p]) :
    Polynomial.aeval (-x) (Polynomial.higherOrderBernoulli k m) =
      ∑ n ∈ Finset.range (m + 1),
        PadicInt.daeheeSecondPoly p k n x * (-1 : ℂ_[p]) ^ (m - n) *
          (Nat.stirlingSecond m n : ℂ_[p]) := by
  rw [Polynomial.aeval_higherOrderBernoulli_neg_eq_sum_higherOrderDaeheeSecond_stirlingSecond]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [PadicInt.daeheeSecondPoly_eq_aeval]

/-- Theorem 11 (`main.tex:432-438`; Equation (33), `eq:33`, `main.tex:424-427`): integer-exponent
Stirling-second-kind expansion
$B_m^{(k)}(-x) = \sum_{n=0}^m \widehat{D}_n^{(k)}(x) (-1)^{m - n} S_2(m, n)$ on $\mathbb{C}_p$
with `(-1 : ℂ_[p]) ^ ((m : ℤ) - (n : ℤ))`. -/
theorem PadicInt.higherOrderBernoulli_neg_eq_sum_daeheeSecondPoly_zpow_stirlingSecond (p : ℕ)
    [Fact p.Prime] (m k : ℕ) (x : ℂ_[p]) :
    Polynomial.aeval (-x) (Polynomial.higherOrderBernoulli k m) =
      ∑ n ∈ Finset.range (m + 1),
        PadicInt.daeheeSecondPoly p k n x * (-1 : ℂ_[p]) ^ ((m : ℤ) - (n : ℤ)) *
          (Nat.stirlingSecond m n : ℂ_[p]) := by
  rw [PadicInt.higherOrderBernoulli_neg_eq_sum_daeheeSecondPoly_stirlingSecond]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [neg_one_zpow_sub_eq_pow' hnm]

end MainTheorems

/-! ### 5. Low-index closed forms and concrete benchmarks -/

section DaeheeSecondBenchmarks

/-- Closed-form linear formula $\widehat{D}_1^{(k)} = -k / 2$ across all orders
$k \in \mathbb{N}$. -/
@[simp, grind =]
theorem higherOrderDaeheeSecond_one_right (k : ℕ) :
    higherOrderDaeheeSecond k 1 = -(k : ℚ) / 2 := by
  rw [higherOrderDaeheeSecond_eq_sum_stirlingFirst_higherOrderBernoulli, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [Nat.stirlingFirst_self]

/-- Closed-form degree-$1$ polynomial $\widehat{D}_1^{(k)}(X) = -X - k / 2$ in $\mathbb{Q}[X]$. -/
@[simp, grind =]
theorem Polynomial.higherOrderDaeheeSecond_one_right (k : ℕ) :
    Polynomial.higherOrderDaeheeSecond k 1 = -Polynomial.X - Polynomial.C ((k : ℚ) / 2) := by
  rw [Polynomial.higherOrderDaeheeSecond_eq_sum_stirlingFirst_higherOrderBernoulli_neg,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [Nat.stirlingFirst_self, sub_eq_add_neg]

/-- Closed-form quadratic formula $\widehat{D}_2^{(k)} = \frac{k(3k - 7)}{12}$ across all orders
$k \in \mathbb{N}$. -/
theorem higherOrderDaeheeSecond_two_right (k : ℕ) :
    higherOrderDaeheeSecond k 2 = (k : ℚ) * (3 * (k : ℚ) - 7) / 12 := by
  rw [higherOrderDaeheeSecond_eq_sum_stirlingFirst_higherOrderBernoulli, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hs21 : Nat.stirlingFirst 2 1 = 1 := by decide
  simp only [Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul, hs21, Nat.stirlingFirst_self,
    Nat.cast_one, one_mul, higherOrderBernoulli_one_right, higherOrderBernoulli_two_right, zero_add]
  ring

/-- Concrete benchmark evaluation $\widehat{D}_2^{(1)} = -1 / 3$, $\widehat{D}_2^{(2)} = -1 / 6$,
and $\widehat{D}_2^{(3)} = 1 / 2$ exhibiting sign reversal between $k = 2$ and $k = 3$. -/
theorem higherOrderDaeheeSecond_two_benchmarks :
    higherOrderDaeheeSecond 1 2 = -1 / 3 ∧
      higherOrderDaeheeSecond 2 2 = -1 / 6 ∧
      higherOrderDaeheeSecond 3 2 = 1 / 2 := by
  rw [higherOrderDaeheeSecond_two_right, higherOrderDaeheeSecond_two_right,
    higherOrderDaeheeSecond_two_right]
  norm_num

end DaeheeSecondBenchmarks

end Papers.arxiv_1310_4637
