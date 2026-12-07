# A Generalization of the Shafer–Fink Inequality (`arXiv:1304.0753`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jacopo D'Aurizio, *A generalization of the Shafer-Fink inequality* (`arXiv:1304.0753v1`, April 2013; compiled source `main.tex`, manuscript date `02-03-2013`).

## Formalization Notes

Compiled source: `main.tex` (`arXiv:1304.0753v1`, April 2013; manuscript date `02-03-2013`). All items below apply strictly to compiled TeX before `\end{document}` under the paper's standing assumptions, and each is accompanied by a compiling Lean 4 counterexample and proved repair.

### 1. Missing Normalization Factor in Generalized Shafer–Fink Approximant (Theorem 3)

- **Source location**: `main.tex`, Theorem 3, lines 131–133.
- **Note**: The endpoint bounds $K_{\mathrm{low}} = \min(g_n(0), g_n(\pi/2))$ and $K_{\mathrm{high}} = \max(g_n(0), g_n(\pi/2))$ are normalized so that $g_n(0) = 1$, where $p_n(x) = \prod_{k=1}^n \frac{4^k x - 1}{4^k - 1}$. However, line 133 defines
  $$a_n(x) = x \cdot \left(\sum_{j=0}^n (-1)^{n-j} L_j(x) 2^j e_j(1, 4, \ldots, 4^{n-1})\right)^{-1}$$
  without multiplying by $\prod_{k=1}^n (4^k - 1)$. Since $\prod_{k=1}^n (4^k - 1) \cdot p_n(x) = \sum_{j=0}^n (-1)^{n-j} 4^j e_j(1, 4, \dots, 4^{n-1}) x^j$, the exact identity for $x > 0$ is $\arctan x = g_n(\arctan x) \cdot \left(\prod_{k=1}^n (4^k - 1)\right) a_n(x)$. Without the factor $\prod_{k=1}^n (4^k - 1)$, the double inequality $K_{\mathrm{low}} a_n(x) < \arctan x < K_{\mathrm{high}} a_n(x)$ fails for all $n \ge 1$ and $x > 0$ (e.g., at $n = 1$, $x = 1$, where $K_{\mathrm{high}} a_1(1) = \frac{\pi}{3(1 + 2\sqrt{2})} < \frac{\pi}{4} = \arctan 1$).
- **Counterexample**: `Papers.arxiv_1304_0753.not_daurizio_master_unscaled_at_one` in [`GeneralizedShaferFink.lean`](Papers/arxiv_1304_0753/GeneralizedShaferFink.lean).
- **Formalized statement**: `Papers.arxiv_1304_0753.daurizio_master_lt` in [`GeneralizedShaferFink.lean`](Papers/arxiv_1304_0753/GeneralizedShaferFink.lean), using `masterApprox n x = (∏ k ∈ Finset.Icc 1 n, (4 ^ k - 1)) * masterApproxUnscaled n x`.

### 2. Parity-Dependent Inequality Direction in the Proof of Theorem 3

- **Source location**: `main.tex`, proof of Theorem 3, line 145.
- **Note**: Line 145 asserts that for every $n \ge 1$ and $x \in [0, \pi/2]$,
  $$x \sum_{j=0}^n (-1)^{n-j} \cot\left(\frac{x}{2^j}\right) 2^j e_j(1, 4, \ldots, 4^{n-1}) \le \prod_{k=1}^n (4^k - 1).$$
  This equals $\left(\prod_{k=1}^n (4^k - 1)\right) g_n(x)$. For $k > n$, $p_n(4^{-k})$ has sign $(-1)^n$, so $1 - g_n(x)$ has Taylor coefficients of sign $(-1)^n$. Thus $g_n(x) \le 1$ when $n$ is even, while $g_n(x) \ge 1$ when $n$ is odd. At $n = 1$ and $x = \pi/2$, the left-hand side evaluates to $\pi > 3 = \prod_{k=1}^1 (4^k - 1)$.
- **Counterexample**: `Papers.arxiv_1304_0753.not_cotBisect_sum_le_masterNormFactor_at_one` in [`GeneralizedShaferFink.lean`](Papers/arxiv_1304_0753/GeneralizedShaferFink.lean).
- **Amended statements**: `Papers.arxiv_1304_0753.cotBisect_sum_le_masterNormFactor_of_even` (even $n$, upper bound) and `Papers.arxiv_1304_0753.masterNormFactor_le_cotBisect_sum_of_odd` (odd $n$, lower bound) in [`GeneralizedShaferFink.lean`](Papers/arxiv_1304_0753/GeneralizedShaferFink.lean).

### 3. Swapped Interval Endpoint in Finite-Interval Supremum Lifting (Lemma 2)

- **Source location**: `main.tex`, second lemma, line 212.
- **Note**: For $t \in (0, 1)$, line 212 states
  $$\left\| 2 f\left(\frac{u}{1 + \sqrt{1 + u^2}}\right) - \arctan u \right\|_{(0, t)} = 2 \left\| f(u) - \arctan u \right\|_{\left(0, \frac{2t}{1 - t^2}\right)}.$$
  The substitution $\phi(u) = u / (1 + \sqrt{1 + u^2})$ maps $(0, t)$ bijectively onto $(0, \phi(t))$, whereas $\psi(t) = 2t / (1 - t^2)$ is its inverse ($\phi((0, \psi(t))) = (0, t)$). Taking $f(u) = \arctan u + \min(u, 1)$ (continuous with global error bound $1$ on $(0, \infty)$) and $t = 1/2$, the left-hand supremum over $(0, 1/2)$ is $\le 1/2$, while the right-hand expression $2 \|f - \arctan\|_{(0, 4/3)}$ equals $2$.
- **Counterexample**: `Papers.arxiv_1304_0753.exists_counterexample_lemma2_Ioo` in [`UpperBoundAndLifting.lean`](Papers/arxiv_1304_0753/UpperBoundAndLifting.lean).
- **Amended statements**: `Papers.arxiv_1304_0753.sSup_liftArctan_sub_arctan_Ioo` (for $t > 0$, endpoint $\phi(t)$) and `Papers.arxiv_1304_0753.sSup_liftArctan_sub_arctan_Ioo_inv` (for $t \in (0, 1)$, domain $(0, 2t/(1 - t^2))$) in [`UpperBoundAndLifting.lean`](Papers/arxiv_1304_0753/UpperBoundAndLifting.lean).

### 4. Omitted Factor of 2 in Lifted Continued-Fraction Uniform Bound

- **Source location**: `main.tex`, line 254.
- **Note**: Following $\| \arctan x - K_n(x) \|_{[0, 1]} \le \frac{1}{2 \cdot 4^n}$, line 254 writes
  $$\left\| \arctan x - K_n\left(\frac{x}{1 + \sqrt{1 + x^2}}\right) \right\|_{\mathbb{R}} \le \frac{1}{4^n},$$
  omitting the factor $2$ required by the angle-bisection identity $\arctan x = 2 \arctan\left(\frac{x}{1 + \sqrt{1 + x^2}}\right)$. Without the factor $2$, at $x = 1$ we have $\left|\arctan 1 - K_n(\sqrt{2} - 1)\right| \ge \frac{\pi}{8} - \frac{1}{2 \cdot 4^n} > \frac{1}{4^n}$ for every $n \ge 1$.
- **Counterexample**: `Papers.arxiv_1304_0753.exists_not_abs_arctan_sub_arctanCf_halfAngle_le` in [`ContinuedFraction.lean`](Papers/arxiv_1304_0753/ContinuedFraction.lean).
- **Formalized statement**: `Papers.arxiv_1304_0753.abs_arctan_sub_two_mul_arctanCf_halfAngle_le` in [`ContinuedFraction.lean`](Papers/arxiv_1304_0753/ContinuedFraction.lean).

### 5. Sign discrepancy in Machin's Formula and the Resulting Series for $\pi$

- **Source location**: `main.tex`, lines 275 and 277–280.
- **Note**: Line 275 writes $\frac{\pi}{4} = 4 \arctan\frac{1}{5} + \arctan\frac{1}{239}$, and lines 277–280 propagate the $+$ sign into the series expansion for $\pi$ (which sums to $\approx 3.175065 \ne \pi$). Machin's identity has a minus sign: $\frac{\pi}{4} = 4 \arctan\frac{1}{5} - \arctan\frac{1}{239}$.
- **Counterexamples**: `Papers.arxiv_1304_0753.pi_div_four_ne_four_mul_arctan_inv_five_add_arctan_inv_239` and `Papers.arxiv_1304_0753.pi_ne_eight_mul_tsum_add_tsum` in [`RationalSeries.lean`](Papers/arxiv_1304_0753/RationalSeries.lean).
- **Amended statements**: `Real.four_mul_arctan_inv_5_sub_arctan_inv_239` (Mathlib) and `Papers.arxiv_1304_0753.pi_eq_eight_mul_tsum_sub_tsum` in [`RationalSeries.lean`](Papers/arxiv_1304_0753/RationalSeries.lean).

### 6. Parity of $t_n$, Sign-Preservation of $w_n$, and Lifted `w_n` Factor / Domain

- **Source location**: `main.tex`, lines 293, 295, and 300–301.
- **Discrepancies**:
  1. Line 293 claims that $t_n(u) = \frac{\pi}{4} - s_n\left(\frac{1-u}{1+u}\right)$ is a lower/upper bound for $\arctan u$ on $[0, 1]$ if and only if $s_n$ is a lower/upper bound. Because of the minus sign in $\frac{\pi}{4} - s_n\left(\frac{1-u}{1+u}\right)$, $t_n$ has the opposite parity to $s_n$: $t_n$ is a lower bound for even $n$ and an upper bound for odd $n$. At $n = 0$, $s_0 \ge \arctan$ on $[0, 1]$ while $t_0(1/2) < \arctan(1/2)$.
  2. Lines 295 and 301 claim that any convex combination $w_n$ of $s_n$ and $t_n$ (and its half-angle lift) remains a one-sided lower/upper bound. Because $s_n$ and $t_n$ bound $\arctan$ from opposite sides, $w_0$ crosses $\arctan$ on both $[0, 1]$ and $[0, \infty)$ ($w_0(1/100) < \arctan(1/100)$ while $\arctan(1/2) < w_0(1/2)$).
  3. Line 300 writes $w_n\left(\frac{u}{1 + \sqrt{1 + u^2}}\right)$ without the factor $2$ (failing the $1/20^n$ error bound at $u = 1$ for every $n \ge 1$) and without restricting $u \ge 0$ (even with the factor $2$, at $u = -24/7$ the error exceeds $1$).
- **Counterexamples**: `Papers.arxiv_1304_0753.tApprox_zero_half_lt_arctan_half`, `Papers.arxiv_1304_0753.not_forall_arctan_le_tApprox_zero`, `Papers.arxiv_1304_0753.not_convex_comb_upper_or_lower_bound`, `Papers.arxiv_1304_0753.two_mul_wApprox_lift_sign_change`, and `Papers.arxiv_1304_0753.one_div_twenty_pow_lt_abs_wApprox_lift_one` in [`RationalSeries.lean`](Papers/arxiv_1304_0753/RationalSeries.lean).
- **Amended statements**: `Papers.arxiv_1304_0753.tApprox_le_arctan_of_even`, `Papers.arxiv_1304_0753.arctan_le_tApprox_of_odd`, `Papers.arxiv_1304_0753.abs_wApprox_sub_arctan_le`, and `Papers.arxiv_1304_0753.abs_two_mul_wApprox_lift_sub_arctan_le` (for `0 ≤ x`, since `w_n` approximates `arctan` on `[0, 1]`, while `one_lt_abs_two_mul_wApprox_lift_neg` shows negative `x` leaves that range) in [`RationalSeries.lean`](Papers/arxiv_1304_0753/RationalSeries.lean).

**Note on Proof Indexing in Theorem 4 (`main.tex`, lines 175–179)**: Inside the proof of Theorem 4, the universal quantifier $\forall m \in \mathbb{N}_0$ includes $m = 0$, where $4^0 - 1 = 0$ causes division by zero in $\zeta(2m) \le (4^m + 1)/(4^m - 1)$ (line 177), whereas the logarithmic series and bounding steps (lines 180–184) apply for $m \ge 1$. The theorem statement (`Papers.arxiv_1304_0753.arctan_lt_pi_mul_div_four_div_pi_add`) is unaffected, and the supporting lemmas in [`UpperBoundAndLifting.lean`](Papers/arxiv_1304_0753/UpperBoundAndLifting.lean) are indexed over $1 \le m$.

## Source & Attribution

- **Title**: A generalization of the Shafer-Fink inequality
- **Author**: Jacopo D'Aurizio (Università di Pisa)
- **Source**: `arXiv:1304.0753v1` ([https://arxiv.org/abs/1304.0753](https://arxiv.org/abs/1304.0753)), `arXiv math.NT` / `math.CA` (April 2013; manuscript date `02-03-2013`)
- **Copyright**: Copyright © 2013 Jacopo D'Aurizio (retained by the author under the license)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Sections 5–6 of CC BY 3.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1304_0753/*.lean` and `README.md`) is an AI-generated adaptation derived from `main.tex`, translating the definitions, theorems, series expansions, and proofs into Lean 4 and documenting compiled-source statement discrepancies with compiling counterexamples and repaired statements.
- **Non-Endorsement Notice**: No endorsement of this formalization by Jacopo D'Aurizio or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no additional axioms, and no unproven conjectures.
- **Coverage**: Formalizes every mathematical statement, series identity, and approximation bound in `main.tex` (lines 58–303; `%`-commented draft remarks are excluded).
- **Statement discrepancies (`## Formalization Notes`)**: Six compiled-source discrepancies are documented in `## Formalization Notes` alongside compiling Lean disproofs and proved amended theorems:
  1. Theorem 3 (lines 131–133): missing factor $\prod_{k=1}^n (4^k - 1)$ in the scale $a_n(x)$.
  2. Proof of Theorem 3 (line 145): upper bound $\le \prod_{k=1}^n (4^k - 1)$ holds for even $n$ and reverses to $\ge$ for odd $n$.
  3. Lemma 2 (line 212): finite-interval supremum lifting swaps $t / (1 + \sqrt{1 + t^2})$ and $2t / (1 - t^2)$.
  4. Lifted continued-fraction bound (line 254): omitted factor $2$ in front of $K_n(x / (1 + \sqrt{1 + x^2}))$.
  5. Machin formula and $\pi$ series (lines 275, 277–280): uses $+$ instead of $-$ for $\arctan(1/239)$.
  6. Approximants $t_n$ and $w_n$ (lines 293, 295, 300–301): $t_n$ has opposite parity to $s_n$, $w_0$ changes sign on $(0, 1)$, and line 300 omits the lifting factor $2$ (with $u \ge 0$ required).

## Section-to-Module Mapping

| Source Material (`main.tex`) | Line Range | Lean Module | Key Declarations (`Papers.arxiv_1304_0753.*`) |
|:--- |:--- |:--- |:--- |
| Theorem 1 (Shafer–Fink double inequality, derivative & $x \cot x$ proofs) | `main.tex:60-94` | [`ShaferFink.lean`](Papers/arxiv_1304_0753/ShaferFink.lean) | `shaferFink_ineq`, `shaferFink_ineq_via_cot`, `shaferFink_trig_equiv`, `div_tan_lt_one_sub_sq_div_three`, `hasSum_mul_cot`, `cot_half_eq`, `deg1Comb_bounds` |
| Degree-2 cotangent combination ($g_2$) | `main.tex:97-112` | [`ShaferFink.lean`](Papers/arxiv_1304_0753/ShaferFink.lean) | `deg2Comb`, `strictAntiOn_deg2Comb`, `deg2Comb_bounds`, `deg2Comb_bounds_Ioc`, `mul_cot_comb_deg2_bounds` |
| Theorem 2 (D'Aurizio degree-2 strengthening) | `main.tex:114-119` | [`ShaferFink.lean`](Papers/arxiv_1304_0753/ShaferFink.lean) | `shaferFink_deg2_strengthening`, `shaferFink_deg2_strengthening_kernel`, `deg2Denom`, `deg2Kernel` |
| Theorem 3 (arbitrary-order generalized Shafer–Fink inequality, normalized $a_n(x)$, parity-repaired proof bounds & $n=1$ counterexamples) | `main.tex:123-149` | [`GeneralizedShaferFink.lean`](Papers/arxiv_1304_0753/GeneralizedShaferFink.lean) | `daurizio_master_lt`, `masterNormFactor`, `masterPoly`, `masterNormFactor_mul_masterPoly_coeff`, `cotBisectG`, `hasSum_one_sub_cotBisectG`, `strictAntiOn_cotBisectG_of_even`, `strictMonoOn_cotBisectG_of_odd`, `masterKLow`, `masterKHigh`, `masterKHigh_sub_masterKLow_lt`, `cotBisectL`, `masterApprox`, `cotBisect_sum_le_masterNormFactor_of_even`, `masterNormFactor_le_cotBisect_sum_of_odd`, `not_daurizio_master_unscaled_at_one`, `not_cotBisect_sum_le_masterNormFactor_at_one` |
| Theorem 4 (Weierstrass cosine upper bound) | `main.tex:154-185` | [`UpperBoundAndLifting.lean`](Papers/arxiv_1304_0753/UpperBoundAndLifting.lean) | `arctan_lt_pi_mul_div_four_div_pi_add`, `four_pow_sub_one_mul_zeta_sub_one_le_two`, `tendsto_weierstrass_cos_div_prod`, `cos_div_one_sub_ge_cos_half` |
| Lemma 1 (two-sided $[0,1]$ lifting & rational Shafer–Fink proof) | `main.tex:188-204` | [`UpperBoundAndLifting.lean`](Papers/arxiv_1304_0753/UpperBoundAndLifting.lean) | `arctan_lift_bounds`, `halfAngle`, `liftArctan`, `arctan_two_mul_halfAngle_eq`, `div_three_add_sq_le_arctan_of_mem_Icc`, `shaferFink_of_mem_Ioi` |
| Lemma 2 (supremum error lifting & swapped-endpoint counterexample) | `main.tex:206-213` | [`UpperBoundAndLifting.lean`](Papers/arxiv_1304_0753/UpperBoundAndLifting.lean) | `sSup_liftArctan_sub_arctan_Ioi`, `sSup_liftArctan_sub_arctan_Ioo`, `sSup_liftArctan_sub_arctan_Ioo_inv`, `exists_counterexample_lemma2_Ioo` |
| Theorem 5 (lifted quadratic Lagrange approximation) | `main.tex:217-226` | [`UpperBoundAndLifting.lean`](Papers/arxiv_1304_0753/UpperBoundAndLifting.lean) | `lagrange_lift_abs_sub_lt`, `lagrangeApprox`, `abs_lagrangeApprox_sub_arctan_lt`, `two_mul_lagrangeApprox_halfAngle_eq` |
| Lemma 3 (Chebyshev series for $\arctan(mx)$ & uniform $[0,1]$ bound) | `main.tex:229-237` | [`ChebyshevApprox.lean`](Papers/arxiv_1304_0753/ChebyshevApprox.lean) | `abs_arctan_sub_chebArctanSum_le`, `hasSum_arctan_natCast_mul_chebyshev`, `hasSum_arctan_mul_chebyshev`, `chebArctanParam`, `chebArctanGenTerm`, `chebArctanSum` |
| Theorem 6 (lifted Chebyshev uniform bound on $\mathbb{R}$) | `main.tex:239-242` | [`ChebyshevApprox.lean`](Papers/arxiv_1304_0753/ChebyshevApprox.lean) | `abs_arctan_sub_chebArctanLift_le` |
| Continued fraction $K_n(x)$, explicit $K_1, K_2, K_3$, integral remainder, $[0,1]$ bound & lifted $\mathbb{R}$ bound | `main.tex:244-255` | [`ContinuedFraction.lean`](Papers/arxiv_1304_0753/ContinuedFraction.lean) | `arctanCf`, `arctanCf_one`, `arctanCf_two`, `arctanCf_three`, `arctanCfDen_mul_arctan_sub_arctanCfNum`, `abs_arctan_sub_arctanCf_le`, `tendsto_arctanCf`, `abs_arctan_sub_two_mul_arctanCf_halfAngle_le`, `exists_not_abs_arctan_sub_arctanCf_halfAngle_le` |
| Series around $x = 1$, Machin series, $s_n$, $t_n$, $w_n$ approximants, $1/20^n$ error bound & counterexamples | `main.tex:268-302` | [`RationalSeries.lean`](Papers/arxiv_1304_0753/RationalSeries.lean) | `arctanAboutOneTerm`, `hasSum_arctan_about_one`, `hasSum_arctan_inv_five`, `hasSum_arctan_inv_239`, `pi_eq_eight_mul_tsum_sub_tsum`, `pi_div_four_ne_four_mul_arctan_inv_five_add_arctan_inv_239`, `pi_ne_eight_mul_tsum_add_tsum`, `hasSum_arctan_one_div_two_mul_sub_one`, `hasSum_arctan_one_div`, `hasSum_arctan_Icc`, `sApprox`, `tApprox`, `wApprox`, `arctan_le_sApprox_of_even`, `sApprox_le_arctan_of_odd`, `abs_arctan_sub_sApprox_le`, `tApprox_le_arctan_of_even`, `arctan_le_tApprox_of_odd`, `abs_arctan_sub_tApprox_le`, `not_forall_arctan_le_tApprox_zero`, `not_convex_comb_upper_or_lower_bound`, `abs_wApprox_sub_arctan_le`, `abs_two_mul_wApprox_lift_sub_arctan_le`, `one_div_twenty_pow_lt_abs_wApprox_lift_one`, `one_lt_abs_two_mul_wApprox_lift_neg`, `two_mul_wApprox_lift_sign_change` |
