# Calculation of the Determinant in the Wheeler-De Witt Equation (`arXiv:1302.4497`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carlos A. Jiménez-Orjuela and Nelson Vanegas-Arbeláez, *Calculation of the determinant in the Wheeler-De Witt equation* (`arXiv:1302.4497`).

## Source & Attribution

- **Title**: *Calculation of the determinant in the Wheeler-De Witt equation*
- **Author(s)**: Carlos A. Jiménez-Orjuela, Nelson Vanegas-Arbeláez
- **Copyright**: Copyright © 2013 Carlos A. Jiménez-Orjuela, Nelson Vanegas-Arbeláez (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1302.4497 (`arXiv:1302.4497v1`); arXiv math-ph (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, spectral identities, integral/series transformations, analytic continuations, asymptotic formulas, and determinant calculations across Sections 1–3 of `main.tex` (`arXiv:1302.4497`) are formalized inside `namespace Papers.arxiv_1302_4497` and re-exported by [`Papers/arxiv_1302_4497.lean`](Papers/arxiv_1302_4497/), with zero `sorry`s and zero custom or megatheorem axioms.

- Formalized on shared `Mathlib` and `PaperLib` carriers: `UpperHalfPlane` (`ℍ`), `SL(2, ℤ)` (`Matrix.SpecialLinearGroup`), `Complex.Gamma`, `mellin`, `Real.besselK`, and complex/real Bochner integrals and `tsum`s.
- Seven mathematical and typographical discrepancies in `main.tex`—most notably omitted zero modes and cosine phases in the Poisson resummations of $\zeta_2, \zeta_3, \zeta_4$ that remove the 2D Weyl pole at $s = 1$, break $SL(2, \mathbb{Z})$ modular invariance, and alter $\zeta'(0)$ and $\det D_0$—are documented in [Formalization Notes](#formalization-notes) alongside compiling counterexamples (`erratum_*`) and proved sharp repairs (`spectralZetaCont`, `exactPsi`, `detD0`, `detD0_modular_invariant`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_1302_4497.lean`](Papers/arxiv_1302_4497/) | Top-level umbrella module re-exporting all nine submodules |
| [`Spectrum.lean`](Papers/arxiv_1302_4497/Spectrum.lean) | Section 1 torus eigenvalues `torusEigenvalue`, plane-wave eigenstates `torusEigenstate`, differential operator `torusOperator` (`-Δ_τ + V₀`), metric/quadratic-form matrices `torusMetricMatrix`, `omegaPrime`, `omegaMatrix`, coercivity, summability, Mellin representation `spectralZeta_eq_mellin`, `SL(2, ℤ)` modular invariance, and finite-subset determinant identity |
| [`Auxiliary.lean`](Papers/arxiv_1302_4497/Auxiliary.lean) | Section 2 shifted Gaussian Poisson summation (`tsum_cexp_neg_pi_mul_add_sq`, `tsum_exp_neg_pi_mul_add_sq`), Gradshteyn–Ryzhik modified Bessel-$K$ integral (`integral_rpow_mul_exp_neg_div_sub_mul`), uniform bound $z K_1(z) \le 1$, and Mellin analyticity / reciprocal-Gamma derivative lemmas |
| [`ZetaPieces.lean`](Papers/arxiv_1302_4497/ZetaPieces.lean) | Shared lattice-Gaussian decay bounds, four-way partition `spectralZeta_eq_sum_pieces` ($\zeta = \zeta_1 + \zeta_2 + \zeta_3 + \zeta_4$), `zetaPiece1_eq_mellin`, `hasDerivAt_zetaPiece1_zero` ($\zeta_1'(0) = -\ln V_0$), and parameters `paramAlpha`, `paramGamma` |
| [`OneDimZeta.lean`](Papers/arxiv_1302_4497/OneDimZeta.lean) | 1D lattice zeta series `oneDimZeta`, identifications of `zetaPiece2` and `zetaPiece3`, dual Mellin transform `oneDimDualMellin`, modified Bessel-$K$ series `oneDimDualMellin_eq_besselK_tsum`, meromorphic continuation `oneDimZetaCont`, and $s = 0$ value and derivative |
| [`Zeta4Cos.lean`](Papers/arxiv_1302_4497/Zeta4Cos.lean) | Poisson-resummed cosine kernel `zeta4CosKernel` for $m \neq 0, n \neq 0$, entire Mellin transform `zeta4CosMellin`, modified Bessel-$K$ double series `zeta4CosMellin_eq_besselK_tsum`, and $s = 0$ evaluation `zeta4CosMellin_zero_eq` |
| [`Zeta4Dual.lean`](Papers/arxiv_1302_4497/Zeta4Dual.lean) | $n$-Poisson zero-mode kernel `zeta4ZeroDualKernel`, second Poisson transform separating the $s = 1$ Weyl pole and `zeta4DualRemMellin`, `zetaPiece4_eq_mellin_split`, and $s = 0$ modified Bessel-$K_1$ series `zeta4DualRemMellin_zero_eq` |
| [`Determinant.lean`](Papers/arxiv_1302_4497/Determinant.lean) | Meromorphic continuation `spectralZetaCont` to $\mathbb{C} \setminus \{1\}$, agreement `spectralZeta_eq_spectralZetaCont`, $\zeta(0) = -V_0/(4\pi)$, exact derivative `hasDerivAt_spectralZetaCont_zero` (`exactPsi`), regularized determinant `detD0`, and full $SL(2, \mathbb{Z})$ and $\tau \mapsto \tau + 1$ invariance |
| [`Section1And2Errata.lean`](Papers/arxiv_1302_4497/Section1And2Errata.lean) | Remaining Section 1–3 algebraic and small-argument Bessel-$K_\nu$ asymptotic identities (`torusMetricMatrix_quadForm`, `tendsto_gamma_mul_sub_zero`, `tendsto_rpow_mul_besselK_zero`, `smallArg_summand_eq_two_norm_add_six_div`, `smallArg_truncation_exp_eq_prod`) and Errata 1–4 counterexamples |
| [`Section3ErrataAndWitnesses.lean`](Papers/arxiv_1302_4497/Section3ErrataAndWitnesses.lean) | Literal Section 3 formulas (`paperPsi1`, `paperPsi2`, `paperDetD0`), closed-form $K_{1/2}$ reductions, Errata 5–7 counterexamples refuting Eq. (24), and joint premise non-vacuity witnesses (`witness_*`) |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1302_4497`) |
| :--- | :--- |
| Eq. (1) (L43–45): eigenstates $\lvert m\,n\rangle$ & eigenvalues $l_{mn}$ | `torusEigenstate`, `torusEigenvalue`, `torusOperator`, `torusOperator_torusEigenstate` |
| Eq. (2) (L50–52): torus metric $d\bar{s}^2 = \tau_2^{-1}\lvert dx + \tau\,dy\rvert^2$ | `torusMetricMatrix`, `det_torusMetricMatrix`, `inv_torusMetricMatrix`, `torusMetricMatrix_quadForm` |
| Eq. (3) (L56–58): spectral zeta series $\zeta(s) = \sum_{n,m} l_{nm}^{-s}$ | `spectralZeta`, `summable_torusEigenvalue_neg_cpow` |
| Eq. (4) (L61–65): $\det D_0 = e^{-\zeta'(0)}$ | `finiteSubsetDet_eq_exp_neg_deriv`, `detD0`, `detD0_eq_exp_neg_exactPsi` |
| Eq. (5) (L68–70): Gamma/Mellin integral for $\zeta(s)$ | `heatKernelTheta`, `summable_heatKernelTheta`, `integrableOn_heatKernelTheta_mellin`, `spectralZeta_eq_mellin` |
| Eq. (6) (L73–75): heat-kernel exponential factorization | `exp_neg_torusEigenvalue_mul`, `erratum_eq6_exp_sign_counterexample` |
| Eq. (7) (L77–80): conjugate expansion of $\lvert n - m\tau\rvert^2$ | `quadFormA_eq_normSq`, `quadFormA_eq_expanded`, `normSq_sub_mul_eq_conj_mul` |
| Eqs. (8)–(10) (L83–103): matrices $\Omega', \Omega$ & Mellin form | `omegaPrime`, `det_omegaPrime`, `omegaMatrix`, `det_omegaMatrix`, `quadFormA_eq_dotProduct_omegaPrime`, `torusEigenvalue_eq_dotProduct_omegaMatrix` |
| Eq. (11) (L106–109): completed square for $A_{nm}$ | `quadFormA_def`, `erratum_eq11_quadFormA_sq_counterexample` |
| Eq. (12) (L115–119): $\Psi$ limit, shifted Poisson summation, Bessel-$K$ integral | `tendsto_gamma_mul_sub_zero`, `hasDerivAt_inv_gamma_mul_zero`, `erratum_eq12_psi_limit_counterexample`, `tsum_cexp_neg_pi_mul_add_sq`, `tsum_exp_neg_pi_mul_add_sq`, `integral_rpow_mul_exp_neg_div_sub_mul` |
| Partition (L122–125) & Eqs. (13)–(14) (L130–138): $\zeta = \sum_{j=1}^4 \zeta_j$, $\zeta_1$ | `zetaPiece1`–`zetaPiece4`, `spectralZeta_eq_sum_pieces`, `zetaPiece1_eq_mellin`, `hasDerivAt_zetaPiece1_zero` |
| Eqs. (15)–(19) (L142–173): $\zeta_2(s)$ and $\zeta_3(s)$ | `paramAlpha`, `paramGamma`, `zetaPiece2_eq_oneDimZeta`, `zetaPiece3_eq_oneDimZeta`, `oneDimZeta_eq_oneDimZetaCont`, `oneDimDualMellin_eq_besselK_tsum`, `oneDimZeta_sub_paperOneDimZeta`, `erratum_eq15_alpha_complex_sq_counterexample`, `erratum_eq17_zetaPiece2_counterexample`, `erratum_eq19_zetaPiece3_counterexample` |
| Eq. (20) (L177–180): $\zeta_4(s)$ | `zetaPiece4_eq_mellin_split`, `zeta4ZeroDual_eq`, `zeta4CosMellin_eq_besselK_tsum`, `paperZeta4_eq_besselK_tsum`, `erratum_eq20_zetaPiece4_counterexample`, `erratum_paperSpectralZeta_counterexample` |
| Eq. (22) (L198–200): parity folding on $\mathbb{Z} \setminus \{0\}$ and $(\mathbb{Z} \setminus \{0\})^2$ | `tsum_ite_zero_even_real`, `tsum_punctured_int_natAbs`, `tsum_punctured_int_prod_natAbs` |
| Eqs. (21), (23), (24) (L188–218): $\Psi = \zeta'(0)$, $\det D_0$, modular invariance | `exactPsi`, `hasDerivAt_spectralZetaCont_zero`, `detD0_eq_exp_neg_exactPsi`, `detD0_modular_invariant`, `detD0_add_one`, `paperPsi1`, `paperPsi2`, `paperDetD0`, `erratum_eq23_psi_norm_tau_counterexample`, `erratum_eq24_paperDetD0_not_add_one_invariant`, `erratum_eq24_paperDetD0_ne_detD0` |
| Eqs. (25)–(27) (L224–238): small-$z$ Bessel-$K_\nu$ asymptotic & truncation | `tendsto_rpow_mul_besselK_zero`, `tendsto_pow_mul_besselK_nat_zero`, `smallArg_summand_eq_two_norm_add_six_div`, `smallArg_truncation_exp_eq_prod`, `erratum_eq27_exp_sum_vs_sum_exp_counterexample` |
| Joint premise non-vacuity witnesses | `witness_spectralZeta_mellin_and_continuation`, `witness_detD0_and_modular_invariance` |

## Formalization Notes

The following mathematical and typographical discrepancies were identified in `main.tex` (Carlos A. Jiménez-Orjuela and Nelson Vanegas-Arbeláez, *Calculation of the determinant in the Wheeler-De Witt equation*, `arXiv:1302.4497`). Every discrepancy is paired with a compiling Lean 4 counterexample on the shared mathematical carriers (`UpperHalfPlane`, `ℝ`, `ℂ`, `Real.besselK`, `Complex.Gamma`) satisfying all standing hypotheses (`τ ∈ ℍ`, `0 < V₀`, `0 < t`, `1 < s.re`), together with the sharp repaired theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 1, Equation (6) (`main.tex` L73–75): Printed `+V₀ t` sign in the heat-kernel factor

- **Source text**: At `main.tex` L74, Equation (6) factors the heat-kernel summand for $l_{mn} = \frac{4\pi^2}{\tau_2}|n - m\tau|^2 + V_0$ as
  $$e^{-l_{nm} t} = e^{V_0 t}\, e^{-\frac{4\pi^2}{\tau_2}|n - m\tau|^2 t},$$
  with $+V_0 t$ instead of $-V_0 t$ (whereas Equation (10) at L101–102 subsequently uses $e^{-V_0 t}$).
- **Counterexample**: At $\tau = i \in \mathbb{H}$, $V_0 = 1 > 0$, $t = 1 > 0$, and $(m, n) = (0, 0)$, $e^{-l_{00} t} = e^{-1} \neq e^{+1}$ (`Papers.arxiv_1302_4497.erratum_eq6_exp_sign_counterexample` in `Section1And2Errata.lean`).
- **Repair formalized**: `Papers.arxiv_1302_4497.exp_neg_torusEigenvalue_mul` (`Section1And2Errata.lean`) proves $e^{-l_{mn} t} = e^{-V_0 t} e^{-(4\pi^2/\tau_2)|n - m\tau|^2 t}$.

---

### 2. Section 1, Equation (11) (`main.tex` L106–109): Typographical square $(n^2 - m\tau_1)^2$ instead of $(n - m\tau_1)^2$

- **Source text**: At `main.tex` L107–108, Equation (11) completes the square in $A_{nm} \equiv n^2 - 2nm\tau_1 + m^2(\tau_1^2 + \tau_2^2)$ as
  $$A_{nm} = \left(n^2 - m\tau_1\right)^2 + m^2\tau_2^2.$$
- **Counterexample**: At $\tau = i \in \mathbb{H}$, $m = 0$, $n = 2$, $A_{2,0} = 4 \neq 16 = (2^2 - 0)^2 + 0$ (`Papers.arxiv_1302_4497.erratum_eq11_quadFormA_sq_counterexample` in `Section1And2Errata.lean`).
- **Repair formalized**: `Papers.arxiv_1302_4497.quadFormA_def` and `Papers.arxiv_1302_4497.quadFormA_eq_expanded` (`Spectrum.lean`) prove $A_{mn} = (n - m\tau_1)^2 + m^2\tau_2^2 = n^2 - 2nm\tau_1 + m^2(\tau_1^2 + \tau_2^2) = |n - m\tau|^2$.

---

### 3. Section 2, Equation (12a) (`main.tex` L116): Invalid zero-derivative formula $\lim_{s \to 0}(\Gamma(s)\zeta(s) + 1/s)$

- **Source text**: At `main.tex` L116, the paper states
  $$\Psi \equiv \lim_{s \to 0} \frac{d}{ds}\zeta(s) = \lim_{s \to 0}\left(\Gamma(s)\zeta(s) + \frac{1}{s}\right).$$
- **Discrepancy & counterexample**: Because $\Gamma(s) = \frac{1}{s} - \gamma + O(s)$ near $s = 0$, for any function $\zeta$ analytic at $0$ one has $\Gamma(s)\zeta(s) + \frac{1}{s} = \frac{\zeta(0) + 1}{s} + \zeta'(0) - \gamma\zeta(0) + O(s)$. This diverges unless $\zeta(0) = -1$ (and even when $\zeta(0) = -1$ equals $\zeta'(0) + \gamma \neq \zeta'(0)$). For the 2D torus spectral zeta continuation `spectralZetaCont τ V₀`, $\zeta(0) = -V_0 / (4\pi)$ (`spectralZetaCont_zero`). At $\tau = i$, $V_0 = 1 > 0$, $\Gamma(s)\zeta(s) + 1/s$ has residue $1 - 1/(4\pi) \neq 0$ and fails to converge to any finite complex limit as $s \to 0$ (`Papers.arxiv_1302_4497.erratum_eq12_psi_limit_counterexample` in `Section1And2Errata.lean`).
- **Repair formalized**: Subtracting $\zeta(0)$ inside the product removes the pole unconditionally: for every $f : \mathbb{C} \to \mathbb{C}$ differentiable at $0$, $\lim_{s \to 0,\, s \neq 0} \Gamma(s)(f(s) - f(0)) = f'(0)$ (`Papers.arxiv_1302_4497.tendsto_gamma_mul_sub_zero` in `Section1And2Errata.lean`), and for Mellin terms $g(s) = \Gamma(s)^{-1} M(s)$ with $M$ differentiable at $0$ (where $g(0) = 0$), $g'(0) = M(0)$ (`Papers.arxiv_1302_4497.hasDerivAt_inv_gamma_mul_zero` in `Auxiliary.lean`).

---

### 4. Section 2, Equations (15)–(20) (`main.tex` L143–180): Complex $\tau^2$ vs. $|\tau|^2$ in $\alpha$, omitted Poisson zero modes in $\zeta_2, \zeta_3, \zeta_4$, and omitted $\cos(2\pi n m \tau_1)$ phase in $\zeta_4$

- **Source text**:
  1. Equation (15) (`main.tex` L144) defines $\alpha \equiv \frac{4\pi \tau^2}{\tau_2}$ using the complex square $\tau^2$ rather than $|\tau|^2 = \tau_1^2 + \tau_2^2$ (later replaced by $|\tau|^2$ at L189).
  2. Equations (16)–(17) (L149–159) and Equations (18)–(19) (L170–173) apply 1D Poisson summation directly to the punctured sum $\sum_{m \neq 0} e^{-\pi a m^2 t}$ without subtracting the $m = 0$ term on the left or separating the dual $k = 0$ mode on the right, omitting $\left(\frac{1}{\sqrt{a t}} - 1\right)$ and hence omitting $-V_0^{-s} + \frac{1}{\sqrt{a}} V_0^{1/2 - s} \frac{\Gamma(s - 1/2)}{\Gamma(s)}$.
  3. Equation (20) (L178–179) applies Poisson summation in $n$ to $\zeta_4(s)$ (`m ≠ 0, n ≠ 0`), omitting both the shift phase $e^{-2\pi i k m \tau_1} \mapsto \cos(2\pi k m \tau_1)$ from $A_{nm} = (n - m\tau_1)^2 + m^2\tau_2^2$ and the $n = 0$ / $k = 0$ zero-mode terms (which cancel $-\zeta_2(s)$ and the $\Gamma(s - 1/2)$ term of $\zeta_3(s)$, generate the 2D Weyl pole $\frac{V_0^{1 - s}}{4\pi(s - 1)}$ at $s = 1$, and produce a modified Bessel-$K_1$ remainder series).
- **Counterexamples**:
  - Complex $\tau^2$ vs. $|\tau|^2$: at $\tau = 1 + i \in \mathbb{H}$, $\frac{4\pi\tau^2}{\tau_2} = 8\pi i \neq 8\pi = \alpha(\tau)$ (`Papers.arxiv_1302_4497.erratum_eq15_alpha_complex_sq_counterexample`).
  - Omitted 1D zero modes in $\zeta_2$ and $\zeta_3$: at $\tau = i$, $V_0 = 1 > 0$, $s = 3/2$ ($\operatorname{Re}(s) > 1$), both $\zeta_2(s)$ and $\zeta_3(s)$ differ from the printed Bessel series `paperZeta2` and `paperZeta3` by $-1 + 1/\pi \neq 0$ (`Papers.arxiv_1302_4497.erratum_eq17_zetaPiece2_counterexample` and `erratum_eq19_zetaPiece3_counterexample`).
  - Omitted zero modes / Weyl pole in $\zeta_4$ and summed $\zeta$: on $\operatorname{Re}(s) > 1$ at $\tau = i$, $V_0 = 1 > 0$, `zetaPiece4` and `spectralZeta` have residue $\frac{1}{4\pi} > 0$ as $s \to 1^+$, whereas `paperZeta4` and `paperSpectralZeta` extend continuously across $s = 1$, yielding points with $\operatorname{Re}(s) > 1$ where `zetaPiece4 τ V₀ s ≠ paperZeta4 τ V₀ s` and `spectralZeta τ V₀ s ≠ paperSpectralZeta τ V₀ s` (`Papers.arxiv_1302_4497.erratum_eq20_zetaPiece4_counterexample` and `erratum_paperSpectralZeta_counterexample`).
- **Repairs formalized**:
  - `paramAlpha τ = 4 * π * ‖(τ : ℂ)‖ ^ 2 / τ.im` (`ZetaPieces.lean`, `zetaPiece2_eq_oneDimZeta`).
  - Exact 1D continuation `oneDimZeta_eq_oneDimZetaCont` (`OneDimZeta.lean`) and exact discrepancy `oneDimZeta_sub_paperOneDimZeta` (`Section1And2Errata.lean`).
  - Exact 2D `zetaPiece4` splitting `zetaPiece4_eq_mellin_split`, `zeta4ZeroDual_eq`, `zeta4CosMellin_eq_besselK_tsum` (`Zeta4Dual.lean`, `Zeta4Cos.lean`), and full continuation `spectralZeta_eq_spectralZetaCont` (`Determinant.lean`).

---

### 5. Section 3, Equations (21) vs. (23) (`main.tex` L189–195 vs. L204–207): Inverted $|\tau|$ factor in $\Psi$

- **Source text**: Passing from the first Section 3 formula for $\Psi$ (`main.tex` L189, prefactor $\sqrt{\frac{\tau_2}{\pi}}\frac{1}{|\tau|}\left(\frac{4|\tau|^2 V_0}{n^2\tau_2}\right)^{1/4} \propto |\tau|^{-1/2}$) to the folded formula (`main.tex` L204, prefactor $2|\tau_2|^{1/4}\sqrt{\frac{2}{\pi}}\frac{\sqrt{|\tau|} V_0^{1/4}}{\sqrt{n}} \propto |\tau|^{+1/2}$) places $\sqrt{|\tau|}$ in the numerator rather than the denominator. (Line L191 also has a stray delimiter `4|V_0` for `4 V_0`, normalized in L205.)
- **Counterexample**: At $\tau = 2i \in \mathbb{H}$, $V_0 = 1 > 0$, `paperPsi2 τ 1 ≠ paperPsi1 τ 1` (`Papers.arxiv_1302_4497.erratum_eq23_psi_norm_tau_counterexample` in `Section3ErrataAndWitnesses.lean`).
- **Repair formalized**: Both `paperPsi1_eq_exp_series` and `paperPsi2_eq_exp_series` (`Section3ErrataAndWitnesses.lean`) reduce the $K_{1/2}$ series in closed form, isolating the exact factor-$|\tau|$ discrepancy $2(|\tau| - 1)\sum_{n \ge 1} \frac{1}{n} e^{-n\sqrt{V_0\tau_2}/|\tau|}$.

---

### 6. Section 3, Equations (23)–(24) (`main.tex` L204–218): Headline determinant discrepancy and loss of $SL(2, \mathbb{Z})$ modular invariance

- **Source text**: Equation (24) (L213–217) states the zeta-regularized determinant $\det D_0 = e^{-\zeta'(0)}$ as `paperDetD0 τ V₀ = exp (-paperPsi2 τ V₀)`.
- **Counterexamples**:
  1. **Loss of modular translation invariance**: Whereas the spectrum $\{l_{mn}\}$ and true regularized determinant satisfy $\det D_0(\tau + 1, V_0) = \det D_0(\tau, V_0)$ and $\det D_0(g \cdot \tau, V_0) = \det D_0(\tau, V_0)$ for all $g \in SL(2, \mathbb{Z})$ (`detD0_add_one`, `detD0_modular_invariant`), at $\tau = i$, $V_0 = 1 > 0$ we have `paperPsi2 (1 + i) 1 ≠ paperPsi2 i 1` and `paperDetD0 (1 + i) 1 ≠ paperDetD0 i 1` (`Papers.arxiv_1302_4497.erratum_eq24_paperDetD0_not_add_one_invariant`).
  2. **Direct numerical/sign refutation against $e^{-\zeta'(0)}$**: At $\tau = i \in \mathbb{H}$ and $V_0 = 64 > 0$, the true derivative satisfies $\zeta'(0) = \text{exactPsi}(i, 64) > 0$ (dominated by the 2D Coleman–Weinberg term $\frac{V_0(\ln V_0 - 1)}{4\pi}$) whereas `paperPsi2 i 64 < 0`, so `paperPsi2 i 64 ≠ exactPsi i 64` and `paperDetD0 i 64 ≠ detD0 i 64` (`Papers.arxiv_1302_4497.erratum_eq24_paperDetD0_ne_detD0`).
- **Repair formalized**: `Papers.arxiv_1302_4497.hasDerivAt_spectralZetaCont_zero`, `deriv_spectralZetaCont_zero`, `detD0_eq_exp_neg_exactPsi`, and `detD0_modular_invariant` (`Determinant.lean`) establish the exact Kronecker/Chowla–Selberg formula $\zeta'(0) = \text{exactPsi}(\tau, V_0)$ and $\det D_0(\tau, V_0) = \exp(-\text{exactPsi}(\tau, V_0))$ together with full $SL(2, \mathbb{Z})$ invariance:
  $$\zeta'(0) = \frac{V_0(\ln V_0 - 1)}{4\pi} + 2\sum_{n=1}^\infty \frac{e^{-n\sqrt{\tau_2 V_0}}}{n} + 2\sum_{n=1}^\infty \frac{\sqrt{\tau_2 V_0}}{\pi n} K_1\!\left(n\sqrt{\frac{V_0}{\tau_2}}\right) + 4\sum_{m,n=1}^\infty \frac{\cos(2\pi n m \tau_1)}{n} e^{-n\sqrt{\tau_2 V_0 + 4\pi^2 m^2 \tau_2^2}}.$$

---

### 7. Section 3, Equation (27) (`main.tex` L236–238): Exponential of a finite sum replaced by a sum of exponentials

- **Source text**: From the truncated small-argument expression $\Psi_{z \ll 1} \approx \sum_{n \in S} \frac{2|\tau| + 6}{n} - \ln V_0$ (L232–234), Equation (27) (L237) writes
  $$\det D_0 \approx V_0 \sum_{\text{first } n\text{'s}} \exp\left[\frac{-2|\tau| - 6}{n}\right],$$
  replacing the product $\prod_{n \in S} \exp\left(\frac{-2|\tau| - 6}{n}\right) = \exp\left(-\sum_{n \in S} \frac{2|\tau| + 6}{n}\right)$ by a sum of exponentials.
- **Counterexample**: For $S = \{1, 2\}$, $\tau = i \in \mathbb{H}$, and $V_0 = 1 > 0$, $V_0 \exp\left(-\sum_{n \in S} \frac{2|\tau| + 6}{n}\right) = e^{-12} < e^{-8} + e^{-4} = V_0 \sum_{n \in S} \exp\left(\frac{-2|\tau| - 6}{n}\right)$ (`Papers.arxiv_1302_4497.erratum_eq27_exp_sum_vs_sum_exp_counterexample` in `Section3ErrataAndWitnesses.lean`).
- **Repair formalized**: `Papers.arxiv_1302_4497.smallArg_summand_eq_two_norm_add_six_div` and `Papers.arxiv_1302_4497.smallArg_truncation_exp_eq_prod` (`Section1And2Errata.lean`) prove both the algebraic summand reduction to $(2|\tau| + 6)/n$ and the exact finite-truncation product identity $V_0 \exp\left(-\sum_{n \in S} \frac{2|\tau| + 6}{n}\right) = V_0 \prod_{n \in S} \exp\left(\frac{-2|\tau| - 6}{n}\right)$.
