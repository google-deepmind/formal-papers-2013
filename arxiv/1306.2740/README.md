# A Partial Hamiltonian Approach for Current Value Hamiltonian Systems (`arXiv:1306.2740v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. Naz, F. M. Mahomed, and Azam Chaudhry, *"A Partial Hamiltonian
Approach for Current Value Hamiltonian Systems"* (`arXiv:1306.2740v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

In formalizing R. Naz, F. M. Mahomed, and Azam Chaudhry, *"A Partial Hamiltonian Approach for
Current Value Hamiltonian Systems"* (`arXiv:1306.2740v1`, `main.tex`),
four algebraic/transcription discrepancies in printed formulas and non-resonance / domain-regularity
notes were identified and verified with machine-checked counterexamples and adjusted formulations.

### 1. Off-Shell Action Symmetry Condition in Theorem 1 (Section 2, Eq. `(9)`)

- **Compiled location**: `main.tex`, lines 212–218 (Theorem 1, Eq. `(9)`).
- **Printed statement**:
  $$\zeta_i \frac{\partial H}{\partial p_i} + p_i D(\eta^i) - X(H) - H D(\xi) - D(B) = 0.$$
- **Note**: For an arbitrary curve $(q(t), p(t))$, the first-order variation of the
  Poincaré–Cartan action integrand $p_i \dot q^i - H(t, q, p)$ under the generator
  $X = \xi \partial_t + \eta^i \partial_{q^i} + \zeta_i \partial_{p_i}$ has leading term
  $\zeta_i \dot q^i$ rather than $\zeta_i \frac{\partial H}{\partial p_i}$ (as written in Identity
  `(b)`, Eq. `(b)` at lines 301–308). On solutions of $\dot q^i = \partial H / \partial p_i$, the
  two expressions coincide (`printedActionSymmetryLHS_eq_sub_of_qdot_eq`), whereas off-shell neither
  implies the other.
- **Lean verification & repair**:
  - Repaired off-shell characterization: `actionVariation_eq_totalDeriv_iff` and
    `hasDerivAt_deformedAction_eq_sub_of_gauge` in
    [`PhaseCalculus.lean`](Papers/arxiv_1306_2740/PhaseCalculus.lean).
  - Counterexamples (both directions): `counterexample_gauge_not_printedEq9` (1D harmonic
    oscillator $H = (q_0^2 + p_0^2)/2$, rotation $X = p_0 \partial_{q_0} - q_0 \partial_{p_0}$,
    $B = (p_0^2 - q_0^2)/2$) and `counterexample_printedEq9_not_gauge` ($H = p_0$, $X = \partial_{p_0}$,
    $B = 0$) in [`PhaseCalculus.lean`](Papers/arxiv_1306_2740/PhaseCalculus.lean).

### 2. Coefficient of $\dot a$ in the $q^2$ Determining Equation (Section 3, Eq. `(29)`)

- **Compiled location**: `main.tex`, lines 396–398 (Eq. `(29)`).
- **Printed statement**:
  $$\frac{1}{2}\alpha \dddot a + \frac{3}{2}\alpha r \ddot a + (\alpha r - 2\beta)\dot a - 2\beta r a = 0.$$
- **Note**: Differentiating $B(t, q)$ from Eq. `(28)` with respect to $t$ produces
  $\alpha r^2 \dot a(t) q^2$ from the term $\alpha r^2 a(t) q^2$, so substituting Eq. `(28)` into
  Eq. `(27)` and collecting powers of $q^2$ yields $(\alpha r^2 - 2\beta)\dot a$ rather than
  $(\alpha r - 2\beta)\dot a$. At the benchmark parameter $r = 1$ (used in Eq. `(32)`),
  $\alpha r^2 - 2\beta = \alpha r - 2\beta$, so Eqs. `(32)`–`(34)` are unaffected; for $r \notin \{0, 1\}$,
  the printed equation does not hold along valid partial Hamiltonian generators.
- **Lean verification & repair**:
  - Repaired ODE system equivalence: `IllustrativeRepairedODESystemAt` and
    `illustrativeFourthPDE_iff_repairedODESystem` in
    [`IllustrativeExample.lean`](Papers/arxiv_1306_2740/IllustrativeExample.lean).
  - Positive-parameter counterexample: `counterexample_printedIllustrativeEq29` (at
    $\alpha = 1, \beta = 2, \gamma = 1/2, r = 2$ and $a(t) = e^{-2t}, b = 0, d = 0$) in
    [`IllustrativeExample.lean`](Papers/arxiv_1306_2740/IllustrativeExample.lean).

### 3. Constant vs. Linear-$q$ Term in First Integral $I_1$ (Section 3, Eq. `(35)`)

- **Compiled location**: `main.tex`, line 455 (Eq. `(35)`).
- **Printed statement**:
  $$I_1 = \left[\frac{1}{2}pq - (q - 2q^2 - u^2 - u + pu) + \frac{1}{2}\right]e^{-t}.$$
- **Note**: Evaluating $I = p\eta - \xi H - B$ for $X_1 = e^{-t}\partial_t + \frac{1}{2}q e^{-t}\partial_q$
  and $B_1 = -\frac{1}{2}e^{-t}q$ from Eq. `(34)` gives $-B_1 = +\frac{1}{2}q e^{-t}$, so the final
  term inside the bracket is $+\frac{1}{2}q$ rather than $+\frac{1}{2}$. With $+\frac{1}{2}q$, $I_1$ is
  conserved along solutions of Eqs. `(18)`–`(20)` and satisfies $I_1 = -\frac{1}{4}I_4 I_5$; with
  $+\frac{1}{2}$, $I_1$ differs by $\frac{1}{2}(1 - q)e^{-t}$ and is non-constant along genuine
  solutions.
- **Lean verification & repair**:
  - Repaired first integral, conservation, and algebraic identity: `illustrativeI1`,
    `noetherIntegral_illustrativeGen1`, `hasDerivAt_illustrativeI1_zero`, and
    `illustrativeI1_eq_neg_quarter_I4_mul_I5` in
    [`IllustrativeSolutions.lean`](Papers/arxiv_1306_2740/IllustrativeSolutions.lean).
  - Counterexample along a genuine global solution: `counterexample_printedIllustrativeI1_not_const`
    (along $q(t) = e^{-t}, u(t) = -e^{-t}, p(t) = 1 - 2e^{-t}$) in
    [`IllustrativeSolutions.lean`](Papers/arxiv_1306_2740/IllustrativeSolutions.lean).

### 4. Particular Solution Sign & Denominator in Closed-Form $q(t)$ (Section 3, Eq. `(40)`)

- **Compiled location**: `main.tex`, line 482 (Eq. `(40)`).
- **Printed statement**:
  $$q(t) = \frac{A_1}{2}e^{-t} + A_2 e^{2t}.$$
- **Note**: Substituting $q(t) = c_0 e^{-t} + A_2 e^{2t}$ into Eq. `(39)`,
  $\dot q = \frac{4q + A_1 e^{-t}}{2} = 2q + \frac{A_1}{2}e^{-t}$, requires
  $-c_0 = 2c_0 + \frac{A_1}{2}$, hence $c_0 = -\frac{A_1}{6}$ rather than $\frac{A_1}{2}$. For every
  $A_1 \neq 0$, the printed formula fails Eq. `(39)`.
- **Lean verification & repair**:
  - Repaired general solution and bidirectional characterization: `illustrativeRepairedQ`,
    `hasDerivAt_illustrativeReducedODE_iff_repairedQ`, and `isIllustrativeSystemSol_benchmark_iff`
    in [`IllustrativeSolutions.lean`](Papers/arxiv_1306_2740/IllustrativeSolutions.lean).
  - Counterexample: `not_hasDerivAt_printedIllustrativeQ` in
    [`IllustrativeSolutions.lean`](Papers/arxiv_1306_2740/IllustrativeSolutions.lean).

### 5. Non-Resonance Notes in the AK Model (Section 4.2, Eqs. `(ck7)`–`(ck11)`)

- **Compiled location**: `main.tex`, lines 664–681 (Eqs. `(ck7)`–`(ck11)`).
- **Formalization notes**:
  1. Separating powers of $c$ in Eq. `(ck7)` to deduce Eq. `(ck8)` requires $\theta \neq 2$ so that
     the five exponents $\{2 - \theta, 1, 0, 1 - \theta, -\theta\}$ are pairwise distinct (`ak_determiningEq_iff_ansatz`
     in [`AKSymmetries.lean`](Papers/arxiv_1306_2740/AKSymmetries.lean)). At the resonant value $\theta = 2$, $c^{2 - \theta} = 1$
     merges two exponents and admits additional quadratic-in-$k$ partial Hamiltonian generators
     (`ak_theta_two_extra_generator_witness` in [`AKSymmetries.lean`](Papers/arxiv_1306_2740/AKSymmetries.lean)).
  2. Spanning the full two-dimensional solution space of Eq. `(ck9)` via Eq. `(ck11)` requires
     distinct characteristic roots, i.e., $\phi = \frac{1}{\theta}[\rho - n\theta + (\theta - 1)(A - \delta)] \neq 0$
     (`akSatisfiesODE_a1_iff` in [`AKSymmetries.lean`](Papers/arxiv_1306_2740/AKSymmetries.lean)). The forward operators
     `(ckb13)`, first integrals `(ck13)`, and closed-form trajectories `(ck20)`–`(ck27)` hold
     unconditionally for all $\theta > 0, \theta \neq 1$ (including $\theta = 2$) whenever $\phi \neq 0$.

### 6. Non-Resonance Note in the Ramsey Model (Section 4.1, Eqs. `(e8)`–`(e15)`)

- **Compiled location**: `main.tex`, lines 540–569 (Eqs. `(e8)`–`(e15)`).
- **Formalization notes**:
  1. Separating the five powers of consumption $c$ in Eq. `(e8)` ($\{2 - \sigma, 1 - \sigma, -\sigma, 1, 0\}$)
     to deduce the determining system Eqs. `(e9)`–`(e12)` requires the non-resonance assumption
     $\sigma \notin \{0, 1, 2, -1\}$ so that the five exponents are pairwise distinct
     (`ramsey_separated_of_consumption_determining` and `ramsey_consumption_determining_iff_separated`
     in [`RamseyModel.lean`](Papers/arxiv_1306_2740/RamseyModel.lean)).
  2. Separating powers of capital $k$ in Eq. `(e11)` to deduce Eqs. `(e14)`–`(e15)` uses
     $0 < \beta < 1$, $\sigma \neq 1$, and $\beta\sigma \neq 1$ (`ramsey_state_separation_iff_odes`
     in [`RamseyModel.lean`](Papers/arxiv_1306_2740/RamseyModel.lean)), matching the paper's explicit assumption
     $\beta\sigma \neq 1$ in Eq. `(e14)`.

## Source & Attribution

- **Title**: *A Partial Hamiltonian Approach for Current Value Hamiltonian Systems*
- **Author(s)**: R. Naz, F. M. Mahomed, Azam Chaudhry
- **Copyright**: Copyright © 2013 R. Naz, F. M. Mahomed, Azam Chaudhry (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1306.2740 (`arXiv:1306.2740`); DOI: https://doi.org/10.1016/j.cnsns.2014.03.023; Commun Nonlinear Sci Numer Simulat 19 (2014) 3600-3610
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, determining equation, conservation theorem, reduction to quadratures, and
closed-form optimal growth trajectory from Sections 2–4 of `arXiv:1306.2740v1` is formalized and
proved under standard Lean axioms inside `namespace Papers.arxiv_1306_2740`:

- **Section 2 (General Partial Hamiltonian Theory)**: Multi-variable phase-space differential
  calculus (`PhaseFun`, `totalDeriv`), variational Euler operators (`variationalEulerQ`,
  `variationalEulerP`) on the Legendre phase Lagrangian `L = p_i q̇^i - H`, point-symmetry
  prolongations for canonical and current-value Hamiltonian systems, off-shell Poincaré–Cartan
  action symmetries (Theorem 1), fundamental identities `(a)` and `(b)`, canonical and
  current-value Noether conservation theorems (Theorems 2 and 3), the Legendre charge bridge to
  `TauCeti.noetherCharge`, Pontryagin control-envelope bridges, and a non-degenerate `n = 2`
  coupled discounted oscillator benchmark.
- **Section 3 (Linear-Quadratic Illustrative Optimal Control Example)**: Pontryagin first-order
  conditions, envelope reduction and elimination to a second-order scalar ODE, determining PDEs
  and polynomial-in-`q` gauge integration, the six-parameter symmetry algebra at
  `α = γ = r = 1, β = 2`, five linearly independent partial Hamiltonian operators, failure of
  point-symmetry prolongation for `X₄`, five conserved first integrals (with functional
  independence of `(I₄, I₅)`), closed-form general solution, unique transversal path, and
  infinite-horizon optimality.
- **Section 4.1 (Ramsey Neoclassical Growth Model with CRRA Utility)**: Control-dependent and
  reduced current-value Hamiltonians on `ramseyPhaseDomain σ`, Pontryagin conditions and
  Keynes–Ramsey consumption Euler equation, power separation in `c` and `k` leading to the
  Barro–Sala-i-Martin parameter restriction `σ = (r + δ) / (β * δ)`, partial Hamiltonian
  generator and conserved first integral, closed-form `A₁ = 0` trajectory (with uniqueness and
  transversality), general `A₁` reduction to quadratures, and a concrete parameter instantiation.
- **Section 4.2 (One-Sector Endogenous Growth AK Model)**: Competitive linear technology (`r = A - δ`,
  `w = 0`) and closed-economy asset clearing, isoelastic utility and Pontryagin conditions,
  power separation in the determining PDE (with resonant-exponent sharpness at `θ = 2`),
  three-parameter partial Hamiltonian generator family and conserved first integrals, closed-form
  general trajectories, sharp transversality characterization (`a₁ = 0` and `φ > 0`), balanced
  growth `k(t) = (1 / φ) c(t)`, infinite-horizon utility optimality, and a concrete parameter
  instantiation.

Four minor algebraic/transcription discrepancies in the printed equations of Sections 2–3 are
documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-1306.2740.lean`](Papers/arxiv_1306_2740/) | Umbrella module re-exporting all formalization leaves |
| [`PhaseCalculus.lean`](Papers/arxiv_1306_2740/PhaseCalculus.lean) | Phase-space calculus, Euler operators, point symmetries, and Theorem 1 action symmetries (Eqs. `(1)`–`(9)`, `(11)`–`(11a)`) |
| [`PartialHamiltonian.lean`](Papers/arxiv_1306_2740/PartialHamiltonian.lean) | Identities `(a)`–`(b)`, partial Hamiltonian operators, Theorems 2–3, Legendre & envelope bridges (Eqs. `(10)`, `(12a)`) |
| [`IllustrativeExample.lean`](Papers/arxiv_1306_2740/IllustrativeExample.lean) | Section 3 control Hamiltonian, Pontryagin FOCs, determining PDEs, and repaired Eq. `(29)` (Eqs. `(12)`–`(31)`) |
| [`IllustrativeSolutions.lean`](Papers/arxiv_1306_2740/IllustrativeSolutions.lean) | Section 3 symmetry generators, first integrals `(35)`, closed-form solution `(40)`, and infinite-horizon optimality |
| [`RamseyModel.lean`](Papers/arxiv_1306_2740/RamseyModel.lean) | Section 4.1 Ramsey CRRA setup, Euler equation, determining PDE separation, and parameter restriction (Eqs. `(e1)`–`(e17)`) |
| [`RamseySolutions.lean`](Papers/arxiv_1306_2740/RamseySolutions.lean) | Section 4.1 Ramsey generator, first integral, closed-form trajectory, uniqueness, transversality, and quadratures (Eqs. `(e18)`–`(e32)`) |
| [`AKModel.lean`](Papers/arxiv_1306_2740/AKModel.lean) | Section 4.2 AK competitive technology, isoelastic utility, Pontryagin FOCs, and reduced Hamiltonian (Eqs. `(ck1)`–`(ck6)`) |
| [`AKSymmetries.lean`](Papers/arxiv_1306_2740/AKSymmetries.lean) | Section 4.2 AK determining PDE separation, symmetry family, first integrals, and phase bijection (Eqs. `(ck7)`–`(ck13)`, `(ckb13)`) |
| [`AKSolutions.lean`](Papers/arxiv_1306_2740/AKSolutions.lean) | Section 4.2 AK closed-form trajectories, transversality characterization, balanced growth, and utility optimality (Eqs. `(ck20)`–`(ck27)`) |
