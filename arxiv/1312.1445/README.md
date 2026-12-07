# Bayesian Machine Learning via Category Theory (`arXiv:1312.1445v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jared Culbertson and Kirk Sturtz, *Bayesian Machine Learning via Category
Theory* (`arXiv:1312.1445v1`, 2013-12-05), verified in Lean (`v4.36.0`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or unproven
conjecture assumptions. All paper declarations are isolated in `namespace Papers.arxiv_1312_1445`.

## Formalization Notes

All entries below refer specifically to the compiled LaTeX text of Jared Culbertson and Kirk Sturtz,
*Bayesian Machine Learning via Category Theory*, `arXiv:1312.1445v1` (`bmlvct.tex`,
submitted 2013-12-05). Each item cites a compiled source location, states the mathematical
discrepancy on genuine carriers satisfying the paper's standing assumptions, points to the compiling
Lean counterexample, and identifies the amended theorem proved in Lean.

---

### 1. Borel Measurability via Countable Unions of Rectangles (`bmlvct.tex`, Section 2.1, line 403)

- **Compiled statement**: Line 403 asserts in deriving Fubini's theorem that every measurable set in
  the product $\sigma$-algebra of $X \times Y$ is a countable union of rectangles $A \times B$.
- **Note**: For uncountable standard Borel spaces such as $X = Y = \mathbb{R}$, the diagonal
  $S = \{(x, x) \mid x \in \mathbb{R}\}$ is Borel measurable, yet any rectangle $A \times B \subseteq S$
  is at most a singleton, so $S$ cannot be written as a countable union of rectangles.
- **Lean counterexample**: `Papers.arxiv_1312_1445.exists_measurableSet_real_prod_not_countable_iUnion_rect`
  (`Papers/arxiv_1312_1445/TensorFunctionSpaces.lean`).
- **Amended theorems**: Fubini's theorem (`Papers.arxiv_1312_1445.fubini_prod_eq_lintegral`,
  `Papers.arxiv_1312_1445.fubini_prod_swap`) holds on all $\sigma$-finite product measures via
  Dynkin's $\pi$-$\lambda$ theorem on measurable rectangles.

---

### 2. Measurability and Countable Generation of Tensor Products, Function Spaces, and Graph Maps (`bmlvct.tex`, Sections 5.1–5.3, 6.1–6.2, & 7.1, lines 1245–1766, 2082–2128)

- **Compiled statements**:
  1. Sections 5.1–5.3 treat the tensor product $\sigma$-algebra $X \otimes Y$ (`TensorProd X Y`)
     as an object of $\mathcal{P}$ (countably generated) and define the conditional graph kernel
     $\Gamma_Q : X \to X \otimes Y$ and left-identity tensor $1_X \otimes P : X \otimes Z \to X \otimes Y$
     as Markov kernels in full generality (the commutative diagrams of Sections 5.1 and 5.2).
  2. Section 6.1 (lines 1615–1686, the graph-map diagrams) defines the graph map
     $\Gamma_{\cdot} : Y^X \to (X \otimes Y)^X$ sending $f \mapsto (x \mapsto (x, f(x)))$ into
     $(X \otimes Y)^X$, and Section 7.1 (lines 2082–2128) pulls back distributions through
     $\Gamma_{\cdot}$ to build the noise-free sampling distribution $\mathcal{S}_{nf}$.
  3. Section 6.2 treats the cylindrical function space $Y^X$ (`MeasurableFunc X Y`) as an object of
     $\mathcal{P}$ and defines the evaluation transpose $\overline{P} : X \otimes Z \to Y$ of any
     parameterized stochastic process $P : Z \to Y^X$ as a Markov kernel (the SMwCC
     evaluation-transpose diagram, lines 1733–1766).
- **Discrepancies**:
  1. When $X = Y = \mathbb{R}$, the tensor product $\mathbb{R} \otimes \mathbb{R}$ and the function
     space $\mathbb{R}^{\mathbb{R}}$ are not countably generated (`CountablyGenerated` fails), and
     every set $D_N = \{(t, t) \mid t \in N\}$ for arbitrary $N \subseteq \mathbb{R}$ is measurable in
     $\mathbb{R} \otimes \mathbb{R}$. Consequently, the diagonal $x \mapsto (x, x)$ into
     $\mathbb{R} \otimes \mathbb{R}$ is not measurable; this breaks both the graph kernel
     $x \mapsto \delta_x \circ \Gamma_{\overline{x}}^{-1} = \delta_{(x, x)}$ for $Q = \delta_{\mathrm{Id}_{\mathbb{R}}}$
     and the graph map $\Gamma_{\mathrm{Id}_{\mathbb{R}}} : \mathbb{R} \to \mathbb{R} \otimes \mathbb{R}$,
     showing that $\Gamma_{\cdot} : Y^X \to (X \otimes Y)^X$ is not well-typed on `TensorProd ℝ ℝ`.
  2. Even for an unparameterized stochastic process on $\mathbb{R}^\mathbb{R}$ whose measure is a
     perfect probability measure, the fiber evaluation $x \mapsto P(\mathrm{ev}_x^{-1}(\{1\}))$
     can fail to be Borel measurable on $\mathbb{R}$, so $\overline{P}$ need not be a measurable
     Markov kernel into $\mathbb{R}$ without an explicit slice-measurability hypothesis (or countable
     $X$, or the product $\sigma$-algebra $X \times Y$).
- **Lean counterexamples**:
  - `MeasurableSpace.not_countablyGenerated_tensorProd_real`
    (`PaperLib/MeasureTheory/MeasurableSpace/TensorClosed.lean:404`)
  - `MeasurableSpace.not_measurable_diag_tensorProd_real`
    (`PaperLib/MeasureTheory/MeasurableSpace/TensorClosed.lean:431`)
  - `MeasurableSpace.not_countablyGenerated_measurableFunc_real`
    (`PaperLib/MeasureTheory/MeasurableSpace/TensorClosed.lean:599`)
  - `Papers.arxiv_1312_1445.not_measurable_graphMeasure_id_tensorProd_real`
    (`Papers/arxiv_1312_1445/TensorFunctionSpaces.lean`)
  - `Papers.arxiv_1312_1445.not_measurable_tensorGraphFun_id_real`
    (`Papers/arxiv_1312_1445/TensorFunctionSpaces.lean`)
  - `Papers.arxiv_1312_1445.exists_perfect_stochasticProcess_nonMeasurable_eval`
    (`Papers/arxiv_1312_1445/TensorFunctionSpaces.lean`)
- **Amended theorems**:
  - Graph map and noise-free sampling on the product $\sigma$-algebra $X \times Y$:
    `MeasurableSpace.MeasurableFunc.graphMap` / `MeasurableSpace.MeasurableFunc.graphToPi`
    (`PaperLib/MeasureTheory/MeasurableSpace/TensorClosed.lean`) and
    `Papers.arxiv_1312_1445.nonparamNoiseFreeSampling`.
  - Product-space kernels `Papers.arxiv_1312_1445.productGraphKernel` and
    `Papers.arxiv_1312_1445.tensorIdLeftProduct`, and the countably generated preservation theorem
    `Papers.arxiv_1312_1445.stoch_tensor_countablyGenerated` in `Stoch`.
  - Slice-measurable tensor kernels `Papers.arxiv_1312_1445.tensorIdLeft` (valid unconditionally
    when $P$ is deterministic or $X$ is countable with measurable singletons via
    `sliceMeasurable_deterministic` / `sliceMeasurable_of_countable`).
  - `Papers.arxiv_1312_1445.ParameterizedStochasticProcess.evalTransposeKernel` (under explicit
    slice measurability) and `ParameterizedStochasticProcess.evalTransposeKernelOfCountable` (on
    $X \times Z$ for countable $X$), together with
    `Papers.arxiv_1312_1445.evalTransposeKernel_productStochasticProcess`.

---

### 3. Characterization of Covariance Kernels (`bmlvct.tex`, Section 6.2, lines 1900–1906)

- **Compiled statement**: Lines 1900–1906 stipulate that a covariance function $k : X \times X \to \mathbb{R}$
  of a Gaussian process satisfies for all $x, z \in X$:
  (1) $k(x, z) \ge 0$, (2) $k(x, z) = k(z, x)$, and (3) $k(x, x) k(z, z) - k(x, z)^2 \ge 0$.
- **Note**: Nonnegativity (1) is not necessary for a genuine covariance kernel, and conditions
  (1)–(3) together are insufficient for positive semidefiniteness on finite subsets of size $\ge 3$.
- **Lean counterexamples**:
  - `Papers.arxiv_1312_1445.exists_isCovarianceKernel_neg_entry`: $k(x, z) = xz$ is a valid
    covariance kernel on $\mathbb{R}$ with $k(-1, 1) = -1 < 0$
    (`Papers/arxiv_1312_1445/GaussianModels.lean`).
  - `Papers.arxiv_1312_1445.exists_nonneg_symm_twoMinor_not_isCovarianceKernel`: the kernel with
    value $1$ on the diagonal and on $\{0, 1\}, \{1, 2\}$, and $0$ otherwise satisfies (1)–(3)
    everywhere on $\mathbb{R}$, yet its $3 \times 3$ Gram matrix on $\{0, 1, 2\}$ has quadratic form
    $-1$ on $(1, -1, 1)$ (`Papers/arxiv_1312_1445/GaussianModels.lean`).
- **Amended theorems**: All Gaussian process constructions use `ProbabilityTheory.IsCovarianceKernel`,
  requiring symmetry and positive semidefiniteness on every finite subset $I \subseteq X$.

---

### 4. Conditional Mean Display Discrepancies (`bmlvct.tex`, Section 8.1, lines 2600 and 2720)

- **Compiled statement**: While Equation (44) (line 2587) gives the right update
  $m^1(z) = m(z) + \frac{k(z, x)}{k(x, x)} (y - m(x))$, line 2600 writes $m(x)$ in place of the
  first term $m(z)$, and line 2720 writes $(y - x)$ in place of $(y - m(x))$ in the integrand
  exponent for $\overline{P^1_{Y^X}}$.
- **Note**: Whenever $m$ is nonzero at $x$, substituting $(y - x)$ or replacing $m(z)$ with
  $m(x)$ alters the posterior mean. For example, with $m \equiv 2$, $k \equiv 1$, $x = 0$, $z = 1$,
  and $y = 5$, the true updated mean is $5$, whereas the line 2720 expression evaluates to $7$.
- **Lean counterexample**: `Papers.arxiv_1312_1445.erratum_condMean_eval_discrepancy`
  (`Papers/arxiv_1312_1445/InferenceMaps.lean`).
- **Amended theorems**: `ProbabilityTheory.gpCondMean`,
  `Papers.arxiv_1312_1445.noiseFree_isBayesianInverse`,
  `Papers.arxiv_1312_1445.noiseFree_isBayesianInverse_func`, and
  `Papers.arxiv_1312_1445.gpCondKernel_map_eval`.

---

### 5. Identity Map $\mathcal{I}_\star = \delta_{\mathrm{Id}_{Y^X}}$ and Posterior Covariance $\kappa^1$ in the Noisy GP Model (`bmlvct.tex`, Section 8.2, lines 2797–2806)

- **Compiled statements**:
  1. Line 2797 decomposes the noisy GP Bayesian model through the white-noise transition $N : Y^X \to Y^X$
     and states that the Bayesian inverse of $N$ with respect to prior $P$ is the identity kernel
     $\mathcal{I}_\star = \delta_{\mathrm{Id}_{Y^X}}$.
  2. Lines 2799–2806 apply the noise-free conditioning formula with covariance $k$ replaced by
     $\kappa = k + k_N$ (where $k_N(u, v) = \sigma^2 \mathbf{1}_{u = v}$), producing posterior
     covariance $\tilde{\kappa}((w, z) \mid X_0) = \kappa(w, z) - K(w, X_0) \kappa(X_0, X_0)^{-1} \kappa(X_0, z)$.
- **Discrepancies**:
  1. Even in the one-point case $X = \{\star\}$ (where $Y^X \cong \mathbb{R}$) with prior
     $\mathcal{N}(0, 1)$ and additive Gaussian noise $\mathcal{N}(0, 1)$ ($\sigma = 1$), the identity
     kernel fails Bayes' product rule on $(-\infty, 0] \times (0, \infty)$ because its marginal on
     $(0, \infty)$ concentrates on $y > 0$ and assigns mass $0$ to $(-\infty, 0]$, whereas the joint
     mass on $(-\infty, 0] \times (0, \infty)$ is strictly positive.
  2. Forming the Schur complement using $\kappa = k + k_N$ everywhere instead of the true joint
     covariance between the latent function $f$ and noisy observations $y_i = f(x_i) + \varepsilon_i$
     yields $\kappa^1(x, x) = 0$ at observed points (whereas the true posterior variance of the latent
     function at $x$ given one noisy observation is $\frac{k(x, x)\sigma^2}{k(x, x) + \sigma^2} > 0$)
     and $\kappa^1(w, w) = k^1(w, w) + \sigma^2$ at unobserved points $w \ne x$ (adding a spurious
     noise variance $\sigma^2$ to the latent function variance).
- **Lean counterexamples**:
  - `Papers.arxiv_1312_1445.erratum_noisy_identity_not_isBayesianInverse`
    (`Papers/arxiv_1312_1445/InferenceMaps.lean`)
  - `Papers.arxiv_1312_1445.erratum_noisy_kappa_one_discrepancy`
    (`Papers/arxiv_1312_1445/InferenceMaps.lean`)
- **Amended theorems**: Conditioning directly via the joint covariance between the latent field
  $f$ and noisy observations (`ProbabilityTheory.gpCondKernel` with $\tau = \sigma^2$) gives a
  valid Bayesian inverse for `ProbabilityTheory.additiveGaussEvalKernel` and the noisy GP prior on
  both path space (`Papers.arxiv_1312_1445.noisy_gp_isBayesianInverse`) and `MeasurableFunc X ℝ`
  (`Papers.arxiv_1312_1445.noisy_gp_isBayesianInverse_func`).

---

### 6. Measurability of Dual Basis Functionals and Parametric Posterior Formula (`bmlvct.tex`, Section 8.3, lines 2960–3034)

- **Compiled statements**:
  1. Lines 2960–2977 extend a dual basis $\{f_j^*\}_{j=1}^p$ for the $p$-dimensional image of an
     injective linear parametric map $i : \mathbb{R}^p \to Y^X$ to all of $Y^X$ and treat
     $f_1^* \times \dots \times f_p^* : Y^X \to \mathbb{R}^p$ as a measurable map.
  2. Lines 3012–3029 project $\mathcal{I}_n(\bullet \mid y) \sim \mathcal{GP}(i_{\mathbf{m}}^1, \kappa^1)$
     onto a finite set $X_0 = \{\mathbf{x}_1, \dots, \mathbf{x}_n\}$ and label that un-inverted
     evaluation law $\mathcal{I}_p(\bullet \mid y)$, omitting the evaluation-matrix inverse
     $M^{-1}$ ($M_{k, j} = f_j(\mathbf{x}_k)$) required to return to parameter space $\mathbb{R}^p$.
  3. Line 3032 writes the resulting updated normal distribution on $\mathbb{R}^p$ after a single
     noisy observation $(x, y)$ using $\kappa^1|_{X_0}$ and the offset $(y - m^T x)$.
- **Discrepancies**:
  1. Under the cylindrical $\sigma$-algebra on $\mathrm{MeasurableFunc}\,\mathbb{R}\,\mathbb{R}$
     (generated by countable coordinate evaluations), every measurable set depends on only countably
     many coordinates. An algebraic linear functional on $\mathbb{R}^\mathbb{R}$ that vanishes on all
     countably supported functions and takes value $1$ on the constant function $1$ is well-defined
     by Zorn's lemma / submodule complementation, yet its restriction to measurable functions is not
     cylindrically measurable.
  2. In lines 3025–3032, omitting $M^{-1}$ yields the updated GP evaluations $(i_{\mathbf{m}}^1(\mathbf{x}_k))$
     rather than parameter-space coordinates $\mathbf{a}$, using $\kappa^1$ introduces the Section 8.2
     noise variance discrepancy (`kappaOneCov`), and the prior predictive mean of $y$ at $x$ is
     $\sum_j \mu_j f_j(x)$ rather than $\mathbf{m}^T \mathbf{x}$. For instance, with
     $f_0(x) = 2x$, $\mu = 1$, $S = (1)$, $x_0 = 1$, $x = 1$, $v = 1$, $y = 2$, the true Bayesian
     posterior on $\mathbb{R}^1$ has mean $1$ and variance $1/5$, whereas line 3025/3032 gives mean
     $2$ and `kappaOneCov` gives $0$.
- **Lean counterexamples**:
  - `Papers.arxiv_1312_1445.erratum_nonMeasurable_linearFunctional`
    (`Papers/arxiv_1312_1445/InferenceMaps.lean`)
  - `Papers.arxiv_1312_1445.erratum_parametric_posterior_line3032_discrepancy`
    (`Papers/arxiv_1312_1445/InferenceMaps.lean`)
- **Amended theorems**:
  - `Papers.arxiv_1312_1445.exists_evalMatrix_isUnit_of_linearIndependent` extracts $p$ evaluation
    points `xs : Fin p → X` whose evaluation matrix $(f_j(x_k))$ is invertible whenever
    `f : Fin p → X → ℝ` is linearly independent.
  - `Papers.arxiv_1312_1445.parametricLeftInverse` and
    `Papers.arxiv_1312_1445.parametricLeftInverseFunc` use `xs` to define explicitly measurable
    left inverses on $(X \to \mathbb{R})$ and `MeasurableFunc X ℝ`, proving
    `Papers.arxiv_1312_1445.parametric_star_isBayesianInverse`,
    `Papers.arxiv_1312_1445.parametric_star_isBayesianInverse_func`,
    `Papers.arxiv_1312_1445.parametric_noisy_isBayesianInverse`, and
    `Papers.arxiv_1312_1445.parametric_noisy_isBayesianInverse_func`.
  - `Papers.arxiv_1312_1445.parametric_noisy_posterior_law` and
    `Papers.arxiv_1312_1445.parametric_noisy_posterior_law_func` derive the exact closed-form
    Gaussian posterior `multivariateGaussian (paramPostMean μ S u v y) (paramPostCov S u v)` on
    parameter space without any $M^{-1}$ omission, $\sigma^2$ offset, or inner-product notation
    discrepancy.

## Source & Attribution

- **Title**: Bayesian Machine Learning via Category Theory
- **Authors**: Jared Culbertson, Kirk Sturtz
- **Source**: `arXiv:1312.1445v1` (`https://arxiv.org/abs/1312.1445`, submitted 2013-12-05,
  [arXiv:math.CT](https://arxiv.org/abs/1312.1445))
- **License & Dedication**: Creative Commons Public Domain Dedication
  ([https://creativecommons.org/licenses/publicdomain/](https://creativecommons.org/licenses/publicdomain/)).
  No copyright statement appears in the compiled source manuscript `bmlvct.tex`; the source work
  is distributed under the arXiv public-domain dedication (`CC-PDDC`).
- **Warranty Disclaimer**: This formalization is provided as-is without warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1312_1445/` (and `Papers/arxiv_1312_1445.lean`)
  together with `README.md` are an AI-generated Lean 4 formalization adapted from
  the source preprint `arXiv:1312.1445v1`, including explicit repairs for several mathematical
  discrepancies in the compiled text.
- **Non-Endorsement Notice**: Neither the original authors (Jared Culbertson and Kirk Sturtz) nor
  their institutions endorse this formalization.

## Scope & Formalization Boundaries

Every formalizable mathematical definition, lemma, theorem, corollary, worked example, and appendix
result in the compiled source `bmlvct.tex` (`arXiv:1312.1445v1`) is
formalized over genuine measure-theoretic, probabilistic, linear-algebraic, and categorical carriers
(`MeasurableSpace`, `MeasurableSpace.CountablyGenerated`, `Measure`, `IsPerfectMeasure`,
`ProbabilityTheory.Kernel`, `CategoryTheory.Category`, `multivariateGaussian`, and projective-limit
Gaussian process laws), with the following explicit boundaries:

1. **Category $\mathcal{P}$ vs. `Stoch` in Sections 9–10**: Sections 2–4 formalize Culbertson–Sturtz's
   category $\mathcal{P}$ (`Papers.arxiv_1312_1445.CondProbCat`) of countably generated measurable
   spaces and equiperfect Markov kernels, including regular conditional disintegration (Theorem 1 /
   `CondProbCat.regularConditional`) and Bayesian inversion (`CondProbCat.inferenceExistence`,
   `BayesianModel`). Sections 9–10 (`FunctorProcesses.lean`) formalize Markov transformations,
   generalized stochastic processes, Hidden Markov Model filtering, and the Kalman filter using
   `CategoryTheory.Stoch.{u}` (all measurable spaces and Markov kernels, without `CountablyGenerated`
   or `IsPerfectMeasure` restrictions) and prove faithfulness of
   `Papers.arxiv_1312_1445.stochToKleisliGiry` (`Stoch.{u} ⥤ Kleisli MeasCat.Giry.{u}`), rather
   than proving a full equivalence $K(\mathcal{G}) \simeq \mathcal{P}$ under equiperfectness.
2. **Elliptic parametric model parameter redundancy (Example 15, Section 7.2)**:
   `Papers.arxiv_1312_1445.ellipticParametricMap` reproduces the quadratic model (`bmlvct.tex`
   lines 2425–2440) verbatim over `Fin (n * n + n + 1) → ℝ`. When applying Section 8.3's
   injectivity-based inference construction (`exists_evalMatrix_isUnit_of_linearIndependent`) for
   $n \ge 2$, symmetric cross-terms $x_j x_k$ and $x_k x_j$ must be collapsed so the basis functions
   are linearly independent.
3. **Statement discrepancies and repairs**: Several compiled assertions in Sections 2.1, 5.1–5.3,
   6.1–6.2, 7.1, and 8.1–8.3 fail in full generality as stated in `arXiv:1312.1445v1` (e.g., Borel
   product measurability via countable unions of rectangles, countable generation of $X \otimes Y$
   and $Y^X$, measurability of $\Gamma_Q$, $\Gamma_{\cdot}$, and evaluation transposes on
   $\mathbb{R}^\mathbb{R}$, pairwise vs. finite-dimensional positive semidefiniteness of covariance
   kernels, and the Section 8.2–8.3 Gaussian inference displays). All such items are documented in
   `## Formalization Notes` with compiling Lean counterexamples and amended theorems. Routine LaTeX
   typographical slips that do not affect the formalized statements (such as the missing subscript
   `2` on `\mathcal{S}_2` at `bmlvct.tex` line 870, the repeated `{2}` entry at line 1131 in the
   partial Monty Hall table, the `\gamma_2` variable typo at line 360, or `k(f(x), f(x))` at line
   2173) are handled transparently in the definitions and noted in module headers.

## Section-to-Module Map

All declarations listed below live in `namespace Papers.arxiv_1312_1445`:

- **`Papers/arxiv_1312_1445.lean`**: Umbrella re-export module for all Section 2–10 and Appendix A–B
  formalizations.
- **`Papers/arxiv_1312_1445/CategoryProb.lean`** (Sections 2–3 and Appendix A):
  - Appendix A integration rules (`lintegral_dirac_eval`, `integral_dirac_eval`,
    `lintegral_map_pullback`, `integral_map_pullback`, `lintegral_deterministic_apply`).
  - Perfection permanence (`isPerfectMeasure_of_countable`, `isPerfectMeasure_of_fst_snd`,
    `isPerfectMeasure_prod`, `isPerfectMeasure_compProd_of_standardBorelSpace`).
  - Category $\mathcal{P}$ (`CondProbCat`, `CondProbCat.Hom`, `CondProbCat.terminal`,
    `CondProbCat.isTerminalOfIndiscrete`, `CondProbCat.terminalIsTerminal`,
    `CondProbCat.distFromUnit`, `CondProbCat.toMeasure`).
  - Weak binary products, joint-from-conditional constructions (`CondProbCat.tensorProd`,
    `CondProbCat.exists_nonUnique_weakProduct_pairing`, `CondProbCat.jointOfLeftCond`,
    `CondProbCat.jointOfRightCond`, `CondProbCat.jointOfLeftCond_eq_jointOfRightCond_iff`,
    `CondProbCat.isIndependent_of_factors_through_terminal`).
  - Disintegration and Bayesian models (`CondProbCat.regularConditional` / Theorem 1,
    `CondProbCat.regularConditional_unique_of_comp_snd`,
    `CondProbCat.inferenceExistence` / Corollary 2, `BayesianModel`, `BayesianModel.productRule`,
    `BayesianModel.exists_inferenceMap`, `BayesianModel.posterior_eq_of_absolutelyContinuous`,
    `BayesianModel.isInferenceMap_iff_countable` / Remark 3).
- **`Papers/arxiv_1312_1445/DiscreteExamples.lean`** (Section 4):
  - Example 4 (Million Dollar Draw urn problem): `urnModel`, `urnInference`, `urn_isInferenceMap`,
    `urn_inference_unique`, `urnPredJoint`, `urn_pred_blue_red`, `urn_pred_blue_blue`,
    `urn_pred_cond_red_given_blue`, `urnSwitchJoint`, `urn_switch_eq_stay`.
  - Example 5 (Three-Card problem): `threeCardModel`, `cardInference`, `threeCard_isInferenceMap`,
    `cardFlipSampling`, `cardFlipAltSampling`, `threeCard_null_ae_eq`,
    `threeCard_alt_joint_ne_and_eq`, `threeCard_pred_values`.
  - Example 6 (Monty Hall problem): `montyModel`, `montyInference`, `monty_isInferenceMap`,
    `monty_inference_open_one`, `monty_inference_open_two`, `monty_switch_strictly_better`,
    `monty_posterior_independent_of_null`.
- **`Papers/arxiv_1312_1445/TensorFunctionSpaces.lean`** (Sections 5, 6.1–6.2, and Appendix B):
  - Line 403 rectangle counterexample and Fubini symmetry
    (`exists_measurableSet_real_prod_not_countable_iUnion_rect`, `fubini_prod_eq_lintegral`,
    `fubini_prod_swap`).
  - Coinduced and induced universal properties (Lemmas 7 and 8), tensor product `TensorProd X Y`,
    left/right tensor fibers (`ltensorFiber`, `rtensorFiber`), non-measurability of $\Gamma_{\mathrm{id}}$
    on $\mathbb{R} \otimes \mathbb{R}$ (`not_measurable_graphMeasure_id_tensorProd_real`,
    `not_measurable_tensorGraphFun_id_real`), product-space graph kernels (`productGraphKernel`), and
    slice-measurable $1_X \otimes P$ (`tensorIdLeft`, `tensorIdLeftProduct`).
  - Symmetric monoidal closed category structure on `MeasCat` (scoped instances
    `instMonoidalCategoryTensorProd`, `instSymmetricCategoryTensorProd`,
    `instMonoidalClosedMeasCat`), compared with `Stoch` (`stoch_tensor_countablyGenerated`).
  - Stochastic processes, evaluation transposes, atom-separated cylinder $\pi$-system (Definition 9,
    Definition 10, Lemma 11, and Remark 12), perfect-fiber non-measurability witness
    (`exists_perfect_stochasticProcess_nonMeasurable_eval`), independent product stochastic processes
    (`productStochasticProcess`), and Appendix B unique-currying counterexample (`appBP`, `appBQ`,
    `appB_ne`, `appB_evalTranspose_eq`).
- **`Papers/arxiv_1312_1445/GaussianModels.lean`** (Sections 6.2–6.3 and Section 7):
  - Function-space restrictions (`restrictSubset`, `restrictFinset`, `restrictSubsetEquivFin`) and
    Gaussian process laws (`IsGaussianProcessOnFunc`, `gaussianProcessOnFunc`, Definition 13), plus
    covariance formalization notes (`exists_isCovarianceKernel_neg_entry`,
    `exists_nonneg_symm_twoMinor_not_isCovarianceKernel`).
  - Joint normal disintegration and mutual Bayesian inversion (`jointNormalMeasure`,
    `compProd_gaussianCondKernel_eq_jointNormal`, `gaussianCondKernel_comp_marginal`,
    `gaussianCondKernel_eq_of_isUnit`, `jointNormal_isBayesianInverse`).
  - Nonparametric noise-free and additive-Gaussian-noise models (`tensorSlicePrior`,
    `nonparamNoiseFreeSampling`, `whiteNoiseGPKernel`, `nonparamNoisySampling`) and parametric models
    (`affineParametricMap` Example 14, `ellipticParametricMap` Example 15, `paramSampling`).
- **`Papers/arxiv_1312_1445/InferenceMaps.lean`** (Section 8):
  - Noise-free GP inference maps (`gpCondKernelFunc`, `noiseFree_isBayesianInverse`,
    `noiseFree_isBayesianInverse_func`, `gpCondKernel_map_eval`, `gpSeq_eq_gpBatch_summary`) and
    mean-shift witness (`erratum_condMean_eval_discrepancy`).
  - Noisy GP inference maps (`noisy_gp_isBayesianInverse`, `noisy_gp_isBayesianInverse_func`) with
    counterexamples to $I_\star = \delta_{\mathrm{Id}}$ and $\kappa^1$
    (`erratum_noisy_identity_not_isBayesianInverse`, `erratum_noisy_kappa_one_discrepancy`).
  - Parametric inference maps: Lemma 16 (`map_linearParam_multivariateGaussian`,
    `linearParamMap`, `map_linearParam_multivariateGaussian_func`), algebraic dual non-measurability
    witness (`erratum_nonMeasurable_linearFunctional`), finite evaluation matrix invertibility
    (`exists_evalMatrix_isUnit_of_linearIndependent`), measurable left inverses
    (`parametricLeftInverse`, `parametricLeftInverseFunc`), exact parametric Gaussian posteriors
    (`parametric_star_isBayesianInverse`, `parametric_star_isBayesianInverse_func`,
    `parametric_noisy_isBayesianInverse`, `parametric_noisy_isBayesianInverse_func`,
    `parametric_noisy_posterior_law`, `parametric_noisy_posterior_law_func`), and line 3032
    discrepancy witness (`erratum_parametric_posterior_line3032_discrepancy`).
- **`Papers/arxiv_1312_1445/FunctorProcesses.lean`** (Sections 9–10):
  - Universe-polymorphic Markov transformations and Chapman–Kolmogorov (`MarkovTransformation`,
    `markovTransformation_chapmanKolmogorov`, Definition 17), terminal constant functor and
    generalized stochastic processes (`GeneralizedStochasticProcess`, Definition 18,
    `discreteStochasticProcessEquiv`, `gaussianProcessFunctorialPoint`).
  - Hidden Markov Models and Kalman filtering (`hmmPosterior`, `hmmPredictedPrior`,
    `hmm_bayes_consistency`, `kalmanPosteriorKernel`, `kalmanUpdateMean`,
    `kalmanPosteriorKernel_apply_eq`, `kalman_observation_isBayesianInverse`,
    `kalman_filter_predict_step`).
  - Giry Kleisli embedding, mixture models, and Eilenberg–Moore decision rules (`stochToKleisliGiry`,
    `instFaithfulStochToKleisliGiry`, `giryBindProb`, `giryMixtureKernel`, `IsDecisionRule`,
    `not_isDecisionRule_of_indistinguishable`, `boolPositiveDecisionRule`,
    `isDecisionRule_boolPositive`, `boolMajorityDecisionRule`, `not_isDecisionRule_boolMajority`).

## Companion Theory Modules

Domain-general measure-theoretic and probabilistic results supporting this formalization live in:

- `PaperLib.MeasureTheory.MeasurableSpace.TensorClosed`: coinduced/induced universal
  properties, `MeasurableSpace.TensorProd`, `MeasurableSpace.MeasurableFunc`,
  `separatedCylinders`, and Halmos thick-subset measure transfer (`Measure.toMeasurableFunc`).
- `PaperLib.Probability.Kernel.PerfectDisintegration`: Marczewski real-valued pullback map
  `marczewskiReal`, perfection permanence, regular conditional disintegration on countably generated
  spaces, and general calculus for `ProbabilityTheory.IsBayesianInverse`.
- `PaperLib.Probability.StochasticProcess.ProjectiveLimit.Conditioning`: additive Gaussian
  kernel convolution, path-space GP Bayesian disintegration (`gpCondKernel`), and equivalence of
  sequential recursive and batch matrix updates.
- `PaperLib.Probability.Filtering.KalmanRecursion`: single-step and sequential Kalman filter
  innovation/gain/update operators (`kalmanInnovCov`, `kalmanFilterGain`, `kalmanMeasUpdateCov`,
  `kalmanCovarianceStep`) and positive-semidefiniteness/Riccati identities.
