# Higher-Order Daehee Numbers and Polynomials (`arXiv:1310.4637v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dae San Kim and Taekyun Kim, *Higher-Order Daehee numbers and polynomials*,
`arXiv:1310.4637v1` (https://arxiv.org/abs/1310.4637).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Dae San Kim and Taekyun
Kim, *Higher-Order Daehee numbers and polynomials*, `arXiv:1310.4637v1`
(https://arxiv.org/abs/1310.4637).

### 1. Boundary index $n = 0$ in Theorem 12 and Equation (36)

- **Source location (`arXiv:1310.4637v1`)**: Section 2, Theorem 12 (`thm:12`, `main.tex:453-460`,
  derived from Equation (34), `eq:34`, `main.tex:442-449`) and Equation (36) (`eq:36`,
  `main.tex:474-476`, derived from Equation (35), `eq:35`, `main.tex:464-470`).
- **Stated formulas**: For $n \in \mathbb{Z}_{\ge 0}$ and $k \in \mathbb{N}$, Theorem 12 states
  $$(-1)^n \frac{D_n^{(k)}(x)}{n!} = \sum_{m=1}^n \frac{\binom{n - 1}{n - m}}{m!} (-1)^m \widehat{D}_m^{(k)}(-x),$$
  and Equation (36) states
  $$\frac{\widehat{D}_n^{(k)}(x)}{n!} = \sum_{m=1}^n \frac{\binom{n - 1}{n - m}}{m!} D_m^{(k)}(-x).$$
- **Mathematical discrepancy at $n = 0$**: In Equations (34) and (35), Chu–Vandermonde convolution
  expands the integrand into a sum over $0 \le m \le n$ weighted by $\binom{n - 1}{n - m}$, and the
  final step restricts the summation index to $1 \le m \le n$. For $n \ge 1$, the $m = 0$ weight is
  the ordinary binomial coefficient $\binom{n - 1}{n} = 0$, so omitting $m = 0$ is valid. At
  $n = 0 \in \mathbb{Z}_{\ge 0}$, however, the generalized binomial coefficient at $m = 0$ is
  $\binom{-1}{0} = 1 \neq 0$: the left-hand side of both identities evaluates to
  $D_0^{(k)}(x) / 0! = 1$ (respectively $\widehat{D}_0^{(k)}(x) / 0! = 1$), whereas the right-hand
  sum over $1 \le m \le 0$ is empty and evaluates to $0$.
- **Lean counterexamples**:
  - `Papers.arxiv_1310_4637.PadicInt.neg_one_pow_daeheePoly_zero_ne_sum_Icc` and
    `Papers.arxiv_1310_4637.PadicInt.daeheeSecondPoly_zero_ne_sum_Icc`
    (`Papers/arxiv_1310_4637/Conversion.lean`): for every prime $p$, every $k \in \mathbb{N}$,
    every $x \in \mathbb{C}_p$, and any coefficient sequence $b : \mathbb{N} \to \mathbb{C}_p$, the
    $n = 0$ left-hand side equals $1 \neq 0$ while the sum over `Finset.Icc 1 0` vanishes.
  - `Papers.arxiv_1310_4637.PadicInt.theorem_twelve_counterexample_zero_three` and
    `Papers.arxiv_1310_4637.PadicInt.eq_thirty_six_counterexample_zero_three`
    (`Papers/arxiv_1310_4637/Conversion.lean`): concrete specializations on $\mathbb{C}_3$ at
    $n = 0 \in \mathbb{Z}_{\ge 0}$, $k = 1 \in \mathbb{N}$, and $x = 0 \in \mathbb{C}_3$.
- **Formalized statements**:
  - Under the hypothesis $1 \le n$, the sums over $1 \le m \le n$ hold as written:
    `Papers.arxiv_1310_4637.PadicInt.neg_one_pow_daeheePoly_div_factorial_eq_sum_Icc` and
    `Papers.arxiv_1310_4637.PadicInt.daeheeSecondPoly_div_factorial_eq_sum_Icc`.
  - Retaining the $m = 0$ summand with the generalized binomial coefficient `Ring.choose` yields
    identities over $0 \le m \le n$ valid unconditionally for all $n \in \mathbb{N}$ (including
    $n = 0$): `Papers.arxiv_1310_4637.PadicInt.neg_one_pow_daeheePoly_div_factorial_eq_sum_range`
    and `Papers.arxiv_1310_4637.PadicInt.daeheeSecondPoly_div_factorial_eq_sum_range`.

## Source & Attribution

- **Title**: Higher-Order Daehee numbers and polynomials
- **Authors**: Dae San Kim and Taekyun Kim
- **Copyright**: Copyright © 2013 Dae San Kim and Taekyun Kim, retained under the source license
  below.
- **Source**: https://arxiv.org/abs/1310.4637 (formalized version: `arXiv:1310.4637v1`, submitted
  2013-10-17)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  https://creativecommons.org/licenses/by/3.0/ (full legal code:
  https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 3.0` without warranties
  of any kind, as set forth in Sections 5–6 of
  https://creativecommons.org/licenses/by/3.0/legalcode.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1310_4637/` and the
  accompanying `README.md` are an AI-generated formalization adapted from `arXiv:1310.4637v1` by
  translating its mathematical definitions, generating-function derivations, and theorems into
  formally verified Lean 4 code. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Foundations

Every definition, generating-function identity, theorem (Theorems 1, 3–12), corollary (Corollary 2),
and numbered display equation in `arXiv:1310.4637v1` is formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero imported megatheorems,
and zero unformalized sections:

- **$p$-adic carriers and Volkenborn integrals**: For every prime $p$, higher-order Daehee numbers
  $D_n^{(k)}$ and $\widehat{D}_n^{(k)}$ and higher-order Daehee polynomials $D_n^{(k)}(x)$ and
  $\widehat{D}_n^{(k)}(x)$ of the first and second kinds are defined directly on $\mathbb{C}_p$
  (`ℂ_[p]`) as $k$-fold $p$-adic Volkenborn integrals (`PadicInt.iteratedVolkenbornIntegral`) of
  falling and rising Pochhammer polynomials over $\mathbb{Z}_p^k$.
- **Analytic and formal generating series**: All $p$-adic exponential generating functions are
  proved as convergent `HasSum` identities on $\mathbb{C}_p$ within the $p$-adic convergence disc
  $\max(1, |x|_p)\, |t|_p < p^{-1/(p-1)}$ (hence on the full open disc $|t|_p < p^{-1/(p-1)}$
  whenever $|x|_p \le 1$, including $x = 0$), alongside formal `PowerSeries` counterparts over
  arbitrary commutative $\mathbb{Q}$-algebras and prime-independence bridges to canonical rational
  numbers and polynomials in $\mathbb{Q}$ and $\mathbb{Q}[X]$.
- **Boundary index note**: In Theorem 12 and Equation (36), omitting the $m = 0$ Chu–Vandermonde
  summand requires $1 \le n$; both the $1 \le n$ positive-index sums and the unconditional all-$n$
  generalized-binomial sums over $0 \le m \le n$ are proved, together with $n = 0$ counterexamples
  documented in `## Formalization Notes`.

## Source Correspondence

All 12 core results and 36 numbered equations of `arXiv:1310.4637v1` (`main.tex`) are mapped to
their Lean 4 declarations (all paper declarations live inside `namespace Papers.arxiv_1310_4637`):

### Core Theorems and Corollaries

| Source item | Location / Label | Lean 4 declaration(s) |
|:--- |:--- |:--- |
| Theorem 1 | `main.tex:157-163` | `PadicInt.daeheeNumber_eq_signedStirlingFirst_div_choose`, `higherOrderDaehee_eq_signedStirlingFirst_div_choose` |
| Corollary 2 | `main.tex:173-179` | `PadicInt.daeheeNumber_corollary_two`, `PadicInt.daeheeNumber_eq_higherOrderBernoulli_eval_one` |
| Theorem 3 | `main.tex:189-196` | `PadicInt.daeheeNumber_theorem_three`, `PadicInt.daeheeNumber_eq_sum_multinomial` |
| Theorem 4 | `main.tex:211-217` | `PadicInt.higherOrderBernoulli_eq_sum_daeheeNumber_stirlingSecond`, `higherOrderBernoulli_eq_sum_higherOrderDaehee_stirlingSecond` |
| Theorem 5 | `main.tex:236-242` | `PadicInt.daeheePoly_eq_sum_signedStirlingFirst_higherOrderBernoulli`, `Polynomial.higherOrderDaehee_eq_sum_signedStirlingFirst_higherOrderBernoulli` |
| Theorem 6 | `main.tex:263-270` | `PadicInt.daeheePoly_eq_higherOrderBernoulli_add_one`, `PadicInt.daeheePoly_eq_sum_higherOrderBernoulli_add_one_pow` |
| Theorem 7 | `main.tex:286-292` | `PadicInt.higherOrderBernoulli_aeval_eq_sum_stirlingSecond_daeheePoly`, `Polynomial.higherOrderBernoulli_eq_sum_stirlingSecond_higherOrderDaehee` |
| Theorem 8 | `main.tex:322-330` | `PadicInt.daeheeSecondNumber_eq_sum_stirlingFirst_higherOrderBernoulli`, `higherOrderDaeheeSecond_eq_sum_stirlingFirst_higherOrderBernoulli` |
| Theorem 9 | `main.tex:356-362` | `PadicInt.higherOrderBernoulli_eq_sum_daeheeSecondNumber_zpow_stirlingSecond`, `higherOrderBernoulli_eq_sum_higherOrderDaeheeSecond_zpow_stirlingSecond` |
| Theorem 10 | `main.tex:409-415` | `PadicInt.neg_one_pow_daeheeSecondPoly_eq_higherOrderBernoulli`, `Polynomial.neg_one_pow_higherOrderDaeheeSecond_eq_higherOrderBernoulli` |
| Theorem 11 | `main.tex:432-438` | `PadicInt.higherOrderBernoulli_neg_eq_sum_daeheeSecondPoly_stirlingSecond`, `Polynomial.higherOrderBernoulli_comp_neg_X_eq_sum_daeheeSecond_stirlingSecond` |
| Theorem 12 (`thm:12`) | `main.tex:453-460` | `PadicInt.neg_one_pow_daeheePoly_div_factorial_eq_sum_Icc`, `PadicInt.neg_one_pow_daeheePoly_div_factorial_eq_sum_range`, `PadicInt.theorem_twelve_counterexample_zero_three` |

### Numbered Equations

| Equation | Location | Lean 4 declaration(s) |
|:--- |:--- |:--- |
| Eq. (1) (`eq:1`) | `main.tex:52-54` | `PadicInt.hasSum_higherOrderBernoulliPoly_gen`, `PadicInt.hasSum_higherOrderBernoulli_gen` |
| Eq. (2) (`eq:2`) | `main.tex:61-63` | `PadicInt.hasSum_daeheePoly_gen` |
| Eq. (3) (`eq:3`) | `main.tex:76-78` | `PadicInt.volkenbornIntegral` (upstream `PaperLib`) |
| Eq. (4) (`eq:4`) | `main.tex:83-85` | `PadicInt.ContDiffOne.volkenbornIntegral_shift_sub` (upstream `PaperLib`) |
| Eq. (5) (`eq:5`) | `main.tex:89-92` | `Polynomial.eval_descPochhammer_eq_sum_signedStirlingFirst`, `Polynomial.eval_ascPochhammer_eq_sum_signedStirlingFirst` |
| Eq. (6) (`eq:6`) | `main.tex:104-107` | `Padic.hasSum_stirlingSecond_exp_sub_one_pow`, `Padic.hasSum_stirlingSecond_shift_exp_sub_one_pow` |
| Eq. (7) (`eq:7`) | `main.tex:121-123` | `PadicInt.daeheeNumber`, `PadicInt.daeheeNumber_def` |
| Eq. (8) (`eq:8`) | `main.tex:128-132` | `PadicInt.hasSum_daeheeNumber_gen_iteratedVolkenbornIntegral` |
| Eq. (9) (`eq:9`) | `main.tex:136-138` | `PadicInt.volkenbornIntegral_one_add_pow`, `PadicInt.volkenbornIntegral_one_add_pow_of_ne_zero` |
| Eq. (10) (`eq:10`) | `main.tex:142-144` | `PadicInt.hasSum_daeheeNumber_gen`, `PadicInt.iteratedVolkenbornIntegral_one_add_pow` |
| Eq. (11) (`eq:11`) | `main.tex:148-152` | `PadicInt.hasSum_signedStirlingFirst_div_choose_gen` |
| Eq. (12) (`eq:12`) | `main.tex:167-169` | `PadicInt.hasSum_higherOrderBernoulli_eval_one_gen` |
| Eq. (13) (`eq:13`) | `main.tex:181-185` | `PadicInt.daeheeNumber_eq_sum_signedStirlingFirst_higherOrderBernoulli` |
| Eq. (14) (`eq:14`) | `main.tex:200-202` | `PadicInt.hasSum_daeheeNumber_exp_sub_one`, `PowerSeries.subst_higherOrderDaehee_exp_sub_one` |
| Eq. (15) (`eq:15`) | `main.tex:204-206` | `PadicInt.hasSum_sum_daeheeNumber_stirlingSecond` |
| Eq. (16) (`eq:16`) | `main.tex:222-224` | `PadicInt.daeheePoly`, `PadicInt.daeheePoly_def` |
| Eq. (17) (`eq:17`) | `main.tex:228-232` | `PadicInt.daeheePoly_eq_sum_signedStirlingFirst_higherOrderBernoulli` |
| Eq. (18) (`eq:18`) | `main.tex:247-252` | `PadicInt.hasSum_daeheePoly_gen`, `PadicInt.iteratedVolkenbornIntegral_one_add_pow_add` |
| Eq. (19) (`eq:19`) | `main.tex:256-258` | `PadicInt.hasSum_higherOrderBernoulli_add_one_gen` |
| Eq. (20) (`eq:20`) | `main.tex:274-276` | `PadicInt.hasSum_sum_stirlingSecond_daeheePoly` |
| Eq. (21) (`eq:21`) | `main.tex:278-281` | `PadicInt.hasSum_daeheePoly_exp_sub_one`, `PowerSeries.subst_higherOrderDaeheePoly_exp_sub_one` |
| Eq. (22) (`eq:22`) | `main.tex:297-303` | `PadicInt.daeheeSecondNumber`, `PadicInt.daeheeSecondNumber_def` |
| Eq. (23) (`eq:23`) | `main.tex:309-316` | `PadicInt.daeheeSecondNumber_eq_sum_stirlingFirst_higherOrderBernoulli` |
| Eq. (24) (`eq:24`) | `main.tex:335-340` | `PadicInt.hasSum_daeheeSecondNumber_gen`, `PowerSeries.higherOrderDaeheeSecond_eq_pow` |
| Eq. (25) (`eq:25`) | `main.tex:344-347` | `PowerSeries.subst_one_sub_rescale_neg_one_exp_higherOrderDaeheeSecond` |
| Eq. (26) (`eq:26`) | `main.tex:349-351` | `PadicInt.higherOrderBernoulli_eq_sum_daeheeSecondNumber_pow_stirlingSecond` |
| Eq. (27) (`eq:27`) | `main.tex:367-369` | `PadicInt.daeheeSecondPoly`, `PadicInt.daeheeSecondPoly_def` |
| Eq. (28) (`eq:28`) | `main.tex:373-380` | `PadicInt.daeheeSecondPoly_eq_sum_signedStirlingFirst_higherOrderBernoulli_neg` |
| Eq. (29) (`eq:29`) | `main.tex:384-386` | `PadicInt.daeheeSecondPoly_eq_sum_stirlingFirst_higherOrderBernoulli_neg` |
| Eq. (30) (`eq:30`) | `main.tex:391-396` | `PadicInt.hasSum_daeheeSecondPoly_gen`, `PowerSeries.higherOrderDaeheeSecondPoly_eq_pow_mul_rescale_binomialSeries` |
| Eq. (31) (`eq:31`) | `main.tex:401-405` | `PowerSeries.rescale_neg_one_higherOrderDaeheeSecondPoly` |
| Eq. (32) (`eq:32`) | `main.tex:419-422` | `PowerSeries.subst_one_sub_rescale_neg_one_exp_higherOrderDaeheeSecondPoly` |
| Eq. (33) (`eq:33`) | `main.tex:424-427` | `Polynomial.aeval_higherOrderBernoulli_neg_eq_sum_higherOrderDaeheeSecond_stirlingSecond` |
| Eq. (34) (`eq:34`) | `main.tex:442-449` | `PadicInt.neg_one_pow_daeheePoly_div_factorial_eq_sum_range` |
| Eq. (35) (`eq:35`) | `main.tex:464-470` | `PadicInt.daeheeSecondPoly_div_factorial_eq_sum_range` |
| Eq. (36) (`eq:36`) | `main.tex:474-476` | `PadicInt.daeheeSecondPoly_div_factorial_eq_sum_Icc`, `PadicInt.eq_thirty_six_counterexample_zero_three` |

## Module Layout

All paper declarations live inside `namespace Papers.arxiv_1310_4637`.

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_1310_4637/Defs.lean` | Section 1 preliminaries (Equations (3)–(6)), $k$-fold Volkenborn integral definitions of $D_n^{(k)}$, $D_n^{(k)}(x)$, $\widehat{D}_n^{(k)}$, and $\widehat{D}_n^{(k)}(x)$ on $\mathbb{C}_p$ (Equations (7), (16), (22), and (27)), multivariate Volkenborn reflection $\widehat{D}_n^{(k)}(x) = (-1)^n D_n^{(k)}(x + k)$, and convergent $p$-adic generating functions (Equations (2), (8)–(10), (18), (24), and (30)). |
| `Papers/arxiv_1310_4637/FirstKind.lean` | $p$-adic generating series for higher-order Bernoulli polynomials (Equation (1)), prime-independence bridges to `higherOrderDaehee` and `Polynomial.higherOrderDaehee`, Theorem 1 (Equation (11)), Corollary 2 (Equation (12)), Theorem 3 (Equation (13)), Theorem 4 (Equations (14)–(15)), Theorem 5 (Equation (17)), Theorem 6 (Equation (19)), and Theorem 7 (Equations (20)–(21)). |
| `Papers/arxiv_1310_4637/SecondKind.lean` | Second-kind formal generating kernel and prime-independence bridges to `higherOrderDaeheeSecond` and `Polynomial.higherOrderDaeheeSecond`, Theorem 8 (Equation (23)), Theorem 9 (Equations (25)–(26)), Equation (29) (Equations (28)–(29)), Theorem 10 (Equation (31)), and Theorem 11 (Equations (32)–(33)). |
| `Papers/arxiv_1310_4637/Conversion.lean` | Mutual Chu–Vandermonde conversions between $D_n^{(k)}(x)$ and $\widehat{D}_n^{(k)}(x)$ (Equations (34)–(36) and Theorem 12 in both $1 \le n$ and unconditional all-$n$ forms), $n = 0$ boundary counterexamples, explicit low-index evaluations, and joint non-degeneracy benchmarks on $\mathbb{C}_3$. |
| `## Formalization Notes` | Factual note on the $n = 0$ boundary index in Theorem 12 and Equation (36). |
