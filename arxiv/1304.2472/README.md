# Dualities for Absolute Zeta Functions and Multiple Gamma Functions (`arXiv:1304.2472v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nobushige Kurokawa and Hiroyuki Ochiai, *Dualities for absolute zeta functions and multiple gamma functions* (`arXiv:1304.2472v1`).

## Formalization Notes

Source: Nobushige Kurokawa and Hiroyuki Ochiai, *Dualities for absolute zeta functions and multiple gamma functions*, `arXiv:1304.2472v1` (submitted 9 April 2013; `main.tex`).

Below we record five minor typographical discrepancies in displayed equations of `arXiv:1304.2472v1`, together with the corresponding repaired Lean 4 statements and compiling counterexamples evaluated on concrete parameters satisfying all hypotheses of the paper.

### 1. Example 2 (`main.tex`, Section 1, line 180): omitted minus sign in $Z_{\mathbb{SL}(2)}(w; s)$

- **Source location (`arXiv:1304.2472v1`)**: Section 1, Example 2 (`main.tex`, lines 176–183).
- **Displayed formula vs. intended formula**: For $X = \mathbb{SL}(2)$ with counting function $N_X(u) = u^3 - u$, line 180 prints
  $$Z_X(w; s) = (s - 3)^{-w} (s - 1)^{-w}$$
  in place of the difference
  $$Z_X(w; s) = (s - 3)^{-w} - (s - 1)^{-w}$$
  given by Theorem A(1) for $N_X(u) = 1 \cdot u^3 + (-1) \cdot u^1$ (and needed to obtain $\zeta_X(s) = (s - 1) / (s - 3)$ on line 181).
- **Lean counterexample and amended statement** (`Papers/arxiv_1304_2472/AbsoluteZeta.lean`):
  - Counterexample at $w = 1$, $s = 5$ ($\mathrm{Re}(w) > 0$, $\mathrm{Re}(s) > 3$): `schemeAbsHurwitzZeta_sl2_ne_mul` proves `schemeAbsHurwitzZeta (Matrix.SpecialLinearGroup (Fin 2)) 1 5 = 1 / 4` whereas $(5 - 3)^{-1} (5 - 1)^{-1} = 1 / 8 \ne 1 / 4$.
  - Amended statement: `schemeAbsHurwitzZeta_sl2`.

### 2. Theorem B(2) (`main.tex`, Section 1, line 221): subscript typo in exponent $-m_1(\alpha_2) m_2(\alpha_2)$

- **Source location (`arXiv:1304.2472v1`)**: Section 1, Theorem B(2) (`main.tex`, line 221; cf. Section 4, line 562).
- **Displayed formula vs. intended formula**: In the introduction statement of Theorem B(2), line 221 prints
  $$\zeta_{N_1 \otimes N_2}(s) = \prod_{\alpha_1, \alpha_2} (s - (\alpha_1 + \alpha_2))^{-m_1(\alpha_2) m_2(\alpha_2)}$$
  with $m_1(\alpha_2)$ in the exponent, whereas the proof in Section 4 (`main.tex`, line 562) writes the intended exponent $-m_1(\alpha_1) m_2(\alpha_2)$.
- **Lean counterexample and amended statement** (`Papers/arxiv_1304_2472/AbsoluteZeta.lean`):
  - Counterexample for finite sums $N_1(u) = u$ ($m_1(1) = 1$) and $N_2(u) = u^2$ ($m_2(2) = 1$) at $s = 5$ ($\mathrm{Re}(s) > 3$): `absZeta_countingTensorProd_ne_typo` proves $\zeta_{N_1 \otimes N_2}(5) = 1 / 2$, whereas the product with exponent $-m_1(\alpha_2) m_2(\alpha_2)$ evaluates to $(5 - 3)^{-m_1(2) m_2(2)} = 2^0 = 1 \ne 1 / 2$.
  - Amended statements: `absZeta_countingTensorProd_evalExpPoly` and `absZeta_countingTensorProd_evalIntExpPoly`.

### 3. Theorem C(2) (`main.tex`, Section 1, line 252): lower index $j = 0$ omitted in finite product

- **Source location (`arXiv:1304.2472v1`)**: Section 1, Theorem C(2) (`main.tex`, line 252).
- **Displayed formula vs. intended formula**: For a positive integer $r$, line 252 writes
  $$\zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(s) = \Gamma_{-r}(s - r) = \prod_{j=1}^r (s - j)^{(-1)^{r - j - 1} \binom{r}{j}} = \left((1 - 1 / s)^{\otimes r}\right)^{-1}.$$
  Under the change of summation index $j = r - n$ from Theorem 1(1) (`main.tex`, line 320, where $0 \le n \le r$ in $\Gamma_{-r}(s - r) = \prod_{n=0}^r (s - r + n)^{(-1)^{n + 1} \binom{r}{n}}$), the index $j$ runs over $0 \le j \le r$, including the $j = 0$ factor $s^{(-1)^{r - 1}}$.
- **Lean counterexample and amended statement** (`Papers/arxiv_1304_2472/FunctionalEquations.lean`):
  - Counterexample at $r = 1$, $s = 2$ ($\mathrm{Re}(s) > 1$): `schemeAbsZeta_splitTorus_ne_prod_Icc_one` proves $\zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes 1}}(2) = \Gamma_{-1}(1) = ((1 - 1 / 2)^{\otimes 1})^{-1} = 2$, whereas the $1 \le j \le 1$ product equals $(2 - 1)^{-1} = 1 \ne 2$.
  - Amended statements: `schemeAbsZeta_splitTorus_eq_prod` and `schemeAbsZeta_splitTorus_eq_prod_neg_one_pow` (over `Finset.range (r + 1)`).

### 4. Multi-period Hurwitz integral (`main.tex`, Section 2, line 381): upper integration limit $\int_0^w$ vs. $\int_0^\infty$

- **Source location (`arXiv:1304.2472v1`)**: Section 2 (`main.tex`, line 381).
- **Displayed formula vs. intended formula**: For $\underline{\omega} = (\omega_1, \dots, \omega_r)$ with $\omega_i > 0$, line 381 prints the upper limit of integration as $w$:
  $$\zeta_{-r}(w; x, \underline{\omega}) = \frac{1}{\Gamma(w)} \int_0^w (1 - e^{-t \omega_1}) \cdots (1 - e^{-t \omega_r}) e^{-x t} t^{w - 1} \, dt,$$
  whereas the Laplace–Mellin representation integrates over $(0, \infty)$ (`\int_0^\infty`, cf. line 296).
- **Lean counterexample and amended statement** (`Papers/arxiv_1304_2472/MultiPeriod.lean`):
  - Counterexample at $r = 1$, $\underline{\omega} = (1)$, $w = 1$, $x = 1$ ($\omega_1 > 0$, $\mathrm{Re}(w) > 0$, $\mathrm{Re}(x) > 0$): `multiPeriodHurwitzZeta_ne_integral_zero_to_w` proves $\zeta_{-1}(1; 1, (1)) = 1 / 2$, whereas $\Gamma(1)^{-1} \int_0^1 (1 - e^{-t}) e^{-t} \, dt = (1 - e^{-1})^2 / 2 \ne 1 / 2$.
  - Amended statement: `multiPeriodHurwitzZeta_eq_integral_Ioi`.

### 5. Multi-period gamma product (`main.tex`, Section 2, line 384): sign exponent $(-1)^k$ vs. $(-1)^{k + 1}$

- **Source location (`arXiv:1304.2472v1`)**: Section 2 (`main.tex`, line 384).
- **Displayed formula vs. intended formula**: Line 384 prints
  $$\Gamma_{-r}(x, \underline{\omega}) = \prod_{1 \le i_1 < \dots < i_k \le r} (x + \omega_{i_1} + \dots + \omega_{i_k})^{(-1)^k}.$$
  Differentiating $\zeta_{-r}(w; x, \underline{\omega}) = \sum_{I \subseteq \{1, \dots, r\}} (-1)^{|I|} (x + \sum_{i \in I} \omega_i)^{-w}$ at $w = 0$ introduces a factor $-\log(x + \sum_{i \in I} \omega_i)$, yielding the exponent $(-1)^{k + 1}$ rather than $(-1)^k$ (consistent with Theorem 1(1) on line 320 at $\underline{\omega} = (1, \dots, 1)$ and with the $\mathbb{SL}(2)$ evaluation $\Gamma_{-1}(s - 3, 2) = (s - 1) / (s - 3)$ immediately following on line 391).
- **Lean counterexample and amended statement** (`Papers/arxiv_1304_2472/MultiPeriod.lean`):
  - Counterexample at $r = 1$, $\underline{\omega} = (2)$, $x = 2$ ($\omega_1 > 0$, $\mathrm{Re}(x) > 0$): `multiPeriodGamma_ne_prod_neg_one_pow` proves $\Gamma_{-1}(2, (2)) = 2$, whereas the product with exponent $(-1)^k$ evaluates to $2^1 \cdot 4^{-1} = 1 / 2 \ne 2$.
  - Amended statement: `multiPeriodGamma_eq_prod`.

## Source & Attribution

- **Title**: Dualities for absolute zeta functions and multiple gamma functions
- **Authors**: Nobushige Kurokawa, Hiroyuki Ochiai
- **Copyright**: Copyright © 2013 Nobushige Kurokawa and Hiroyuki Ochiai (retained under the source license)
- **Source**: <https://arxiv.org/abs/1304.2472v1> (formalized version: `arXiv:1304.2472v1`, submitted 9 April 2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — <https://creativecommons.org/licenses/by/3.0/> (legal code: <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: The original preprint is licensed and provided without warranties of any kind, as set forth in Sections 5–6 (Representations, Warranties and Disclaimer; Limitation on Liability) of the CC BY 3.0 legal code (<https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1304_2472.lean` and `Papers/arxiv_1304_2472/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:1304.2472v1`, translating its mathematical definitions, statements, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All formal definitions, lemmas, theorems, examples, and multi-period / linear-group functional-equation dualities in Sections 1–6 of `arXiv:1304.2472v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms, megatheorems, or unproven conjecture hypotheses:

1. **Canonical Riemann–Hurwitz normalization and analytic continuation**:
   Starting from the Mellin–Riemann integral
   $$Z_N(w; s) = \frac{1}{\Gamma(w)} \int_1^\infty N(u) u^{-s - 1} (\log u)^{w - 1} \, du,$$
   the formalization constructs canonical right-half-plane meromorphic/analytic continuation (`Complex.rhpContinuation`, `absHurwitzZeta`, `absZeta`) on punctured rightward domains so that $\zeta_N(s) = \exp(\partial_w Z_N(w; s)|_{w = 0})$ extends analytically across $\mathbb{C}$ away from poles and branch slits, accommodating simultaneous evaluation at $s$ and $r - s$ in reflection functional equations.
2. **Polynomial-count $\mathbb{F}_1$-schemes and the Kurokawa tensor product**:
   Group and scheme examples ($\mathrm{Spec}\,\mathbb{F}_1$, $\mathbb{G}_{\mathrm{m}}^{\otimes r}$, $\mathbb{GL}(r)$, and $\mathbb{SL}(r)$) are modeled directly as commutative-ring functors (`SpecF1`, `SplitTorus r`, `Matrix.GeneralLinearGroup (Fin r)`, and `Matrix.SpecialLinearGroup (Fin r)`), with interpolated counting polynomials uniquely determined by finite-field point counts `Nat.card (X 𝔽)`. The Kurokawa tensor product is defined directly on complex functions `ℂ → ℂ` via unique real-divisor factorizations (`kurokawaTensor`, `kurokawaTensorPow`).
3. **Multiple Hurwitz zeta, multiple gamma, and multiple sine functions**:
   Defines $\zeta_r(w; x)$, $\Gamma_r(x)$, and $S_r(x)$ across real orders $r \in \mathbb{R}$ (and integer orders $r \in \mathbb{Z}$ for $S_r$), proves equivalence of the generalized binomial Dirichlet series and the $(0, \infty)$ and $(1, \infty)$ Riemann integrals, establishes Theorem 1 (rational product for $\Gamma_r$ and $S_r(x) = 1$ for negative integers $r < 0$), Theorem 2 (trivial zeros $\zeta_r(m; x) = 0$ for $r < m \le 0$ and the $(1, \infty)$ exponential integral formula for $\Gamma_r(x)$ for negative real $r < 0$), Examples 3–4 (including $\zeta_{-m}(-m; x) = (-1)^m m!$ and $\sum_{n=1}^\infty \binom{2n}{n} / ((2n - 1) 4^n) = 1$), and the multi-period generalization $\zeta_{-r}(w; x, \underline{\omega})$, $\Gamma_{-r}(x, \underline{\omega})$, and $S_{-r}(x, \underline{\omega}) = 1$.
4. **Split-torus and linear-group functional equations**:
   Establishes Theorems A, B, C, 3, and 4, including the equivalence between $\zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(s) = \zeta_{\mathbb{G}_{\mathrm{m}}^{\otimes r}}(r - s)^{(-1)^r}$ and $S_{-r}(x) = 1$, together with the multi-period gamma identities and reflection functional equations for $\mathbb{GL}(r)$ ($r \ge 1$) and $\mathbb{SL}(r)$ ($r \ge 2$). Heuristic remarks at the end of Section 1 suggesting an extension of $\mathbb{G}_{\mathrm{m}}^{\otimes r}$ to $r < 0$ are informal motivating commentary in the source paper and are not formalized as scheme definitions.

Five minor typographical discrepancies in displayed equations of `arXiv:1304.2472v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:1304.2472v1`) | Lean 4 module | Contents |
|:--- |:--- |:--- |
| Sections 1–3 (analytic continuation & Gamma kernels) | `Papers/arxiv_1304_2472/Continuation.lean` | `Complex.IsRightwardDomain`, `Complex.rhpContinuation`, complex-rate Gamma and logarithmic `(1, ∞)` integrals, `w = 0` reciprocal-Gamma derivative |
| Sections 1, 2, 4 (counting polynomials & Kurokawa $\otimes$) | `Papers/arxiv_1304_2472/CountingFunctors.lean` | `HasPolynomialCount`, `countingFunction` for `SpecF1`, `SplitTorus`, `GL(r)`, `SL(r)`; `kurokawaTensorPow` on `ℂ → ℂ`; exponential-polynomial independence |
| Sections 1–2 (multiple Hurwitz, gamma, & sine defs) | `Papers/arxiv_1304_2472/MultipleGamma.lean` | `Complex.multipleHurwitzZeta`, `Complex.multipleGamma`, `Complex.multipleSine`; series and `(0, ∞)` / `(1, ∞)` integral representations |
| Section 2 (Theorems 1–2 & Examples 3–4) | `Papers/arxiv_1304_2472/MultipleGammaReal.lean` | Negative-integer rational product and $S_r = 1$; negative-real trivial zeros and integral formula for $\Gamma_r$; $r = -3$, $r = -m$, and $r = -1/2$ evaluations |
| Sections 1, 3, 4 (Lemma, Theorems A–B, Examples 1–2) | `Papers/arxiv_1304_2472/AbsoluteZeta.lean` | `absHurwitzZeta`, `absZeta`, `schemeAbsHurwitzZeta`, `schemeAbsZeta`; monomial lemma; Theorem A; `SpecF1` and `SL(2)` examples; Theorem B (`HasAbsHurwitzAt`, `HasAbsZetaAt`, $\oplus$, and $\otimes$) |
| Section 2 (multi-period functions, `SL(r)`, `GL(r)`) | `Papers/arxiv_1304_2472/MultiPeriod.lean` | `multiPeriodHurwitzZeta`, `multiPeriodGamma`, `multiPeriodSine`; integral, product, and $S_{-r} = 1$ formulas; `GL(r)` and `SL(r)` zeta evaluations and functional equations |
| Sections 1, 2, 5, 6 (Theorem C, Theorem 3, Theorem 4) | `Papers/arxiv_1304_2472/FunctionalEquations.lean` | Unit-period bridge; multiple-Hurwitz kernel `HasAbsHurwitzAt` / `HasAbsZetaAt` bridge; split-torus Hurwitz, multiple-gamma, product, Kurokawa tensor-power, and integral identities; ratio with $S_{-r}^{-1}$ and functional-equation equivalence |
| Paper umbrella | `Papers/arxiv_1304_2472.lean` | Public re-export of all paper modules |
