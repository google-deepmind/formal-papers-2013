# Stochastic Switching in Slow-Fast Systems: A Large Fluctuation Approach (`arXiv:1307.7581v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Christoffer R. Heckman and Ira B. Schwartz,
*Stochastic switching in slow-fast systems: a large fluctuation approach* (`arXiv:1307.7581v2`,
*Physical Review E* **89**, 022919 (2014), DOI `10.1103/PhysRevE.89.022919`).

## Formalization Notes

All notes below refer to the compiled source of Christoffer R. Heckman and Ira B. Schwartz,
*Stochastic switching in slow-fast systems: a large fluctuation approach*, `arXiv:1307.7581v2`
(`article_111513_arxiv.tex`, updated `2013-11-15`), published in *Physical Review E* **89**,
022919 (2014), DOI `10.1103/PhysRevE.89.022919`.

### 1. Fast-Time Rescaling Typo Before the Layer Equations (Section 2, Line 217)

- **Source location (`arXiv:1307.7581v2`)**: `article_111513_arxiv.tex`, Section 2, line 217,
  immediately preceding Eqs. `(3)`–`(5)`.
- **Note**: The prose writes *"Rescaling $\tau = \epsilon t$ and temporarily removing the
  stochastic terms results in the layer equations"* $\bm{x}' = \epsilon \bm{F}(\bm{x}, \bm{y})$,
  $\bm{y}' = \bm{G}(\bm{x}, \bm{y})$, $\epsilon' = 0$ with $(\cdot)' = d/d\tau$. Under
  $\tau = \epsilon t$ (i.e., $t = \tau / \epsilon$), the chain rule produces
  $\bm{x}' = \epsilon^{-1} \bm{F}$ and $\bm{y}' = \epsilon^{-2} \bm{G}$ rather than Eqs. `(3)`–`(4)`.
  The intended fast-time rescaling (used explicitly later in Section 4, line 620) is
  $t = \epsilon \tau$ (equivalently $\tau = t / \epsilon$).
- **Lean counterexample & amended statement** ([`Papers/arxiv_1307_7581/FokkerPlanck.lean`](Papers/arxiv_1307_7581/FokkerPlanck.lean)):
  - `Papers.arxiv_1307_7581.hasDerivAt_inverted_rescaling` and
    `Papers.arxiv_1307_7581.not_layerEq_of_inverted_rescaling` exhibit the smooth hyperbolic linear
    slow-fast system $F(x, y) = -x$, $G(x, y) = -y$ on $\mathbb{R}^1 \times \mathbb{R}^1$ with
    equilibrium $(0, 0)$ and $\epsilon = 1/2$, proving that its smooth solution fails the layer
    equations under $\tau = \epsilon t$.
  - `Papers.arxiv_1307_7581.slowFast_iff_layerEq`, `Papers.arxiv_1307_7581.slowFast_deriv_iff_layerEq`,
    and `Papers.arxiv_1307_7581.slowFast_forall_iff_layerEq` prove exact equivalence under
    $t = \epsilon \tau$ ($\epsilon \neq 0$).

### 2. Center Manifold Hypothesis for Multi-Dimensional Fast Variables (Section 2, Line 233)

- **Source location (`arXiv:1307.7581v2`)**: `article_111513_arxiv.tex`, Section 2, lines 233–248,
  surrounding Eq. `(6)`.
- **Note**: The text states that if $\bm{G}(\bm{x}, \bm{y})$ has a linear part at the origin
  with nonzero determinant, then there exists an $m$-dimensional center manifold (or $(m+1)$-dimensional
  when including $\epsilon$) locally given by $\bm{y} = \bm{h}(\bm{x}, \epsilon)$ to which all
  nearby solutions collapse exponentially. For $n = 1$ fast variable, $\det(D_{\bm{y}} \bm{G}(0, 0))
  \neq 0$ indeed implies hyperbolicity (and exponential attraction when the single real eigenvalue is
  negative, as in Sections 3–6). For $n \ge 2$, however, $\det(D_{\bm{y}} \bm{G}(0, 0)) \neq 0$
  permits nonzero purely imaginary eigenvalues, for which the fast subsystem is not hyperbolic and
  solutions oscillate without collapsing to $\bm{y} = \bm{h}(\bm{x}, \epsilon)$.
- **Lean counterexample & amended statements** ([`Papers/arxiv_1307_7581/FokkerPlanck.lean`](Papers/arxiv_1307_7581/FokkerPlanck.lean)):
  - `Papers.arxiv_1307_7581.not_hyperbolic_of_det_ne_zero_nontrivial` constructs the smooth system
    $F(x, y) = 0$, $G(x, (y_0, y_1)) = (-y_1, y_0)$ on $\mathbb{R}^1 \times \mathbb{R}^2$ with
    equilibrium $(0, 0)$ and $\det(D_y G(0, 0)) = 1 \neq 0$, proving that $D_y G(0, 0)$ has purely
    imaginary spectrum and that every nonzero fast initial state $y_0 \neq 0$ produces a periodic
    orbit with constant norm $\lVert y(\tau)\rVert = \lVert y_0\rVert > 0$ for all $\tau \in \mathbb{R}$.
  - `Papers.arxiv_1307_7581.exists_local_c1_slowFast_centerManifold` and
    `Papers.arxiv_1307_7581.exists_local_c1_slowFast_centerManifold_of_charpoly` establish local $C^1$
    existence, tangency, and PDE invariance of $\bm{y} = \bm{h}(\bm{x}, \epsilon)$ for general
    $(m, n)$ under hyperbolicity of $D_{\bm{y}} \bm{G}(0, 0)$, and
    `Papers.arxiv_1307_7581.exists_local_c1_slowFast_centerManifold_one` recovers the $n = 1$ statement
    directly from $\det(D_y G(0, 0)) \neq 0$.

### 3. Parenthetical Initial Value on the Singular Optimal Path (Section 3, Line 586)

- **Source location (`arXiv:1307.7581v2`)**: `article_111513_arxiv.tex`, Section 3, lines 586–591,
  immediately preceding Eq. `(30)`.
- **Note**: Choosing $A = -1$ on the negative branch $x(t) = -(1 - A e^{2t})^{-1/2}$ gives Eq.
  `(30)`, $x(t) = -(1 + e^{2t})^{-1/2}$. At $t = 0$, $x(0) = -1/\sqrt{2}$ (so $x(0)^2 = 1/2$),
  whereas line 586 parenthetically writes $x(0) = \frac{1}{2}$.
- **Lean counterexample & amended statements** ([`Papers/arxiv_1307_7581/Duffing.lean`](Papers/arxiv_1307_7581/Duffing.lean)):
  - `Papers.arxiv_1307_7581.duffingOptimalX_neg_one_zero` proves `duffingOptimalX (-1) 0 = -(√2)⁻¹`,
    `Papers.arxiv_1307_7581.duffingOptimalX_neg_one_zero_ne_half` proves
    `duffingOptimalX (-1) 0 ≠ 1 / 2`, and `Papers.arxiv_1307_7581.duffingOptimalX_neg_one_zero_sq`
    proves `duffingOptimalX (-1) 0 ^ 2 = 1 / 2`.

### 4. Degree-4 Center Manifold Truncation Polynomials and Prose Cross-References (Section 4, Lines 655–702)

- **Source location (`arXiv:1307.7581v2`)**: `article_111513_arxiv.tex`, Section 4, lines 655–665
  (Eqs. `(39)`–`(40)`) and lines 691–702 (Eqs. `(41)`–`(42)`).
- **Note**:
  1. In lines 655–665, the prose cross-references before Eqs. `(39)` and `(40)`
     are transposed: Eq. `(39)` for $k$ arises from Eq. `(33)` ($\lambda_2' =
     \lambda_2 - \lambda_1$), while Eq. `(40)` for $h$ arises from Eq. `(34)`
     ($y' = x - x^3 - y$).
  2. Expanding the center manifold PDEs `(40)` and `(39)` under the joint scaling
     $(\alpha x, \alpha \lambda_1, \alpha \epsilon)$ through fourth order in $\alpha$ yields
     $$
     \begin{aligned}
     h_4(x, \lambda_1, \epsilon) &= (x - x^3) - (x + \lambda_1 - 4x^3 - 3x^2\lambda_1)\epsilon
       + (2x + \lambda_1)\epsilon^2 - (5x + 2\lambda_1)\epsilon^3, \\
     k_4(x, \lambda_1, \epsilon) &= \lambda_1 + (-\lambda_1 + 3x^2\lambda_1)\epsilon
       + 2\lambda_1 \epsilon^2 - 5\lambda_1 \epsilon^3.
     \end{aligned}
     $$
     In printed Eq. `(41)`, the degree-4 term $-(5x + 2\lambda_1)\epsilon^3$ is omitted,
     leaving a nonzero $\mathcal{O}(\alpha^4)$ PDE residual $(5x + 2\lambda_1)\epsilon^3 \alpha^4$
     rather than $\mathcal{O}(\lvert\alpha\rvert^5)$. In printed Eq. `(42)`, the term
     $6x\lambda_1^2 \epsilon^2$ has $\alpha$-degree $5$ (while the companion degree-5 terms
     $-6x^2\lambda_1 \epsilon^2$ and $14\lambda_1 \epsilon^4$ are not included). Because the optimal
     action calculation through $\mathcal{O}(\epsilon^2)$ in Eq. `(43)` depends only on terms
     through $\epsilon^2$ (with $6x\lambda_1^2 \epsilon^2$ multiplied by an extra factor of $\epsilon$
     in $\epsilon \lambda_2 \dot{y}$), Eq. `(43)` ($\mathcal{R} = \frac{1}{2} -
     \frac{1}{4}\epsilon^2 + \mathcal{O}(\epsilon^3)$) is unaffected.
- **Lean counterexamples & amended statements** ([`Papers/arxiv_1307_7581/ActionExpansion.lean`](Papers/arxiv_1307_7581/ActionExpansion.lean),
  [`Papers/arxiv_1307_7581/CenterManifold.lean`](Papers/arxiv_1307_7581/CenterManifold.lean)):
  - `Papers.arxiv_1307_7581.cmPdeDefectH_paperHComp_leading`,
    `Papers.arxiv_1307_7581.cmPdeDefectH_paperHComp_tendsto_witness`, and
    `Papers.arxiv_1307_7581.not_isBigO_cmPdeDefectH_paperHComp` prove that the printed formula
    `paperHComp` has nonvanishing $\alpha^4$ residual along $(\alpha, 0, \alpha)$ (limit $5 \neq 0$)
    and is not $\mathcal{O}(\alpha^5)$.
  - `Papers.arxiv_1307_7581.paperKComp_sub_duffingK4`,
    `Papers.arxiv_1307_7581.cmPdeDefectK_paperKComp_quintic_coeff`, and
    `Papers.arxiv_1307_7581.cmPdeDefectK_paperKComp_witness` analyze the degree-5 term in `paperKComp`.
  - `Papers.arxiv_1307_7581.cmPdeDefectH_duffingH4_isBigO` and
    `Papers.arxiv_1307_7581.cmPdeDefectK_duffingK4_isBigO` prove that `(duffingH4, duffingK4)` satisfy
    both center manifold PDEs to $\mathcal{O}(\alpha^5)$, and
    `Papers.arxiv_1307_7581.cmApprox2_coeff_unique` proves uniqueness of the $\mathcal{O}(\epsilon^2)$
    coefficients for general $C^3$ forcing.

### 5. Minor Notation and Numerical Notes (Table 1 & Appendix A)

- **Appendix A, Eqs. `(A5)`–`(A6)` (`article_111513_arxiv.tex`, lines
  1045–1049)**: The right-hand sides print the tuple $(\bm{x}_k, \bm{y}_k)$ as the base state in each
  component equation instead of $\bm{x}_k \in \mathbb{R}^m$ in Eq. `(A5)` and
  $\bm{y}_k \in \mathbb{R}^n$ in Eq. `(A6)`. `Papers.arxiv_1307_7581.IsImplicitStep` and
  `Papers.arxiv_1307_7581.implicitStepMap` ([`Papers/arxiv_1307_7581/Numerics.lean`](Papers/arxiv_1307_7581/Numerics.lean))
  use the well-typed component base states $\bm{x}_k$ and $\bm{y}_k$.
- **Section 5, Table 1, $\epsilon = 1.0$ row (`article_111513_arxiv.tex`, line 833)**: Evaluating
  $C_S \times 10^2 = \frac{1/2 - \epsilon^2/4}{2 \ln 10} \times 100$ at $\epsilon = 1.0$ gives
  $5.428681\ldots$ (`Papers.arxiv_1307_7581.duffingScalingCoeff_10` in [`Papers/arxiv_1307_7581/Duffing.lean`](Papers/arxiv_1307_7581/Duffing.lean)
  proves `5.4286 < duffingScalingCoeff 1.0 < 5.4288`), which Table 1 records truncated to four
  digits as `5.428` rather than rounded to `5.429`.

## Source & Attribution

- **Title**: *Stochastic switching in slow-fast systems: a large fluctuation approach*
- **Authors**: Christoffer R. Heckman and Ira B. Schwartz (U.S. Naval Research Laboratory, Code
  6792, Plasma Physics Division, Nonlinear Dynamical Systems Section, Washington, DC 20375, USA)
- **Source**: [https://arxiv.org/abs/1307.7581](https://arxiv.org/abs/1307.7581) (`arXiv:1307.7581v2`,
  `article_111513_arxiv.tex`), published in *Physical Review E*
  **89**, 022919 (2014), DOI [https://doi.org/10.1103/PhysRevE.89.022919](https://doi.org/10.1103/PhysRevE.89.022919)
- **Copyright / Public-Domain Status**: Distributed on arXiv under the Creative Commons Public
  Domain Dedication (`https://creativecommons.org/licenses/publicdomain/`, U.S. Naval Research
  Laboratory work)
- **Disclaimer of Warranties**: The original preprint and its public-domain dedication are provided
  "as-is", without warranties or conditions of any kind
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1307_7581/` and
  `Papers/arxiv_1307_7581.lean`, together with `README.md`, are an AI-generated
  mathematical formalization adapted from `arXiv:1307.7581v2`. No endorsement by or affiliation
  with the original authors or the U.S. Naval Research Laboratory is implied.

## Mathematical Scope

- **Scope and modeling boundaries**:
  - Sections 2, 3, 4, 5 (analytical scaling law and Table 1 perturbation column), 6 (unsymmetric
    Duffing oscillator and $\mathcal{O}(\epsilon^2)$ action expansion), and Appendix A
    (explicit Euler stiffness, implicit Euler–Milstein contraction solvability and A-stability,
    and $\epsilon$-independent Duffing implicit cubic solvability) are formalized in full on
    Euclidean Hilbert spaces `EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin n)` using
    standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  - Large-scale Monte Carlo stochastic ensemble averages reported empirically in Section 5 / Table
    1 (`stochastic simulation` column, 1,000-trial MATLAB ensembles) and TikZ sample-path plots
    (Figures 1–3) are empirical simulation outputs rather than formal theorems; the analytical
    perturbation formulas, logarithmic MFPT scaling law, and all seven Table 1 perturbation-method
    values are verified rigorously with interval bounds.
  - Statement discrepancies and typographical slips in `arXiv:1307.7581v2` are documented with
    compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

All paper-specific declarations live in `namespace Papers.arxiv_1307_7581` and are re-exported by
[`Papers/arxiv_1307_7581.lean`](Papers/arxiv_1307_7581/):

| Module | Source section (`article_111513_arxiv.tex`) | Key mathematical content |
|:--- |:--- |:--- |
| [`Papers/arxiv_1307_7581/FokkerPlanck.lean`](Papers/arxiv_1307_7581/FokkerPlanck.lean) | Section 2 preamble & Subsection 2.1 (lines 194–353) | Fast-time rescaling $t = \epsilon \tau$ equivalence with the layer equations, local $C^1$ slow-fast center manifold $\bm{y} = \bm{h}(\bm{x}, \epsilon)$ under fast hyperbolicity (via Lyapunov–Perron contraction and radial cutoff localization), time-dependent and general-diffusion Fokker–Planck residuals, exact pre-limit WKB identity, and small-noise $D \to 0$ Eikonal reduction |
| [`Papers/arxiv_1307_7581/Theory.lean`](Papers/arxiv_1307_7581/Theory.lean) | Subsection 2.2 (lines 354–514) | Slow-fast variational action $\mathcal{R}[\bm{x}, \bm{y}, \bm{\Phi}, \bm{\lambda}_x, \bm{\lambda}_y]$, all five Gateaux variations, integration by parts, exact stationarity equivalence with the five Euler–Lagrange equations via the fundamental lemma of calculus of variations, slow and expanded Hamiltonians, Eikonal equivalence, zero-energy Maupertuis identity, and $\log_{10}(T_S)$ switching-time scaling |
| [`Papers/arxiv_1307_7581/Duffing.lean`](Papers/arxiv_1307_7581/Duffing.lean) | Sections 3, 5 & 6 (lines 515–613, 817–843, 889–905) | General 1D double-well singular slow Hamiltonian and heteroclinic action reduction, damped Duffing equilibria and explicit optimal path $x(t) = -(1 - A e^{2t})^{-1/2}$ ($A < 0$) with $A$-independent singular action $1/2$, unsymmetric Duffing equilibria $\{-1, 0, 2\}$ and singular actions $5/6$ and $16/3$, and rigorous bounds for all seven Table 1 $C_S \times 10^2$ entries |
| [`Papers/arxiv_1307_7581/CenterManifold.lean`](Papers/arxiv_1307_7581/CenterManifold.lean) | Section 4 (lines 614–690) | 5D variational layer system, shifted center–hyperbolic coordinates, exact exponential trichotomy, equivalence of the center manifold PDEs with `Dynamics.invarianceDefect`, trajectory lifting from 2D reduced equations to 5D layer orbits, and closed-form $\mathcal{O}(\epsilon^2)$ center manifold expansion with coefficient uniqueness for general $C^3$ forcing |
| [`Papers/arxiv_1307_7581/ActionExpansion.lean`](Papers/arxiv_1307_7581/ActionExpansion.lean) | Sections 4 & 6 (lines 691–777, 895–918) | Exact degree-4 damped Duffing center manifold polynomials (`duffingH4`, `duffingK4`) with $\mathcal{O}(\lvert\alpha\rvert^5)$ PDE residuals, local $C^1$ invariant center manifold existence and jet approximation (`exists_local_c1_duffing_centerManifold_jet`), analysis of printed Eqs. `(41)`–`(42)` (`paperHComp`, `paperKComp`), general $\mathcal{O}(\epsilon^2)$ optimal-path action expansion $\mathcal{R}(\epsilon) = \int_{x_0}^{x_1} (-2 f(x))\,dx + \bigl(2 \int_{x_0}^{x_1} f(x)(f'(x))^2\,dx\bigr)\epsilon^2 + \mathcal{O}(\epsilon^3)$, and exact specializations $1/2 - \frac{1}{4}\epsilon^2 + \mathcal{O}(\epsilon^3)$ (damped Duffing) and $5/6 - \frac{13}{12}\epsilon^2 + \mathcal{O}(\epsilon^3)$ (unsymmetric Duffing) |
| [`Papers/arxiv_1307_7581/Numerics.lean`](Papers/arxiv_1307_7581/Numerics.lean) | Appendix A (lines 988–1071) | Explicit Euler map, $\nu / \epsilon$ Jacobian scaling, sharp $\mathcal{O}(\epsilon)$ linear stability threshold, implicit Euler–Milstein fixed-point formulation, Banach contraction existence/uniqueness and Picard convergence, unconditional A-stability, and $\epsilon$-independent nonlinear cubic solvability for the stochastic damped Duffing step |

## Verification Commands

```bash
lake build
```
