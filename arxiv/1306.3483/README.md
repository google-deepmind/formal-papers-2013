# On the realization problem of plane real algebraic curves as Hessian curves (`arXiv:1306.3483v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the realization problem of plane real algebraic curves as Hessian curves*
- **Author(s)**: Angelito Camacho Calderón, Adriana Ortiz Rodríguez
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1306.3483 (`arXiv:1306.3483v1`); arXiv math.DG (2013)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all definitions, remarks, lemmas, propositions, and theorems in the compiled LaTeX source of `arXiv:1306.3483v1` (`ACC-AOR.tex` and its `\input` files `ovalos-exteriores.tex`, `ovalos-anidados-par.tex`, and `ovalos-anidados-impar.tex`). Every declaration is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms and no `sorry`, reusing canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`EuclideanSpace`, `Projectivization`, `MvPolynomial`, `TauCeti.IsJordanCurve`, `TauCeti.filledHull`, `MvPolynomial.linearSubst`, `WaveFront.partialU`/`partialV`/`planarHessian`, and `ParametricSurface.secondFundFormMat`/`gaussCurvature`).

## Formalization Notes

All main theorems and lemmas of `arXiv:1306.3483v1` hold as stated and are proved in full. In the course of formalizing every intermediate calculation in `arXiv:1306.3483v1`, we recorded the following minor printed discrepancies in the source TeX together with their exact repairs and compiling counterexamples:

1. **Remark 8 (`ovalos-exteriores.tex:129-147`) — formula for $\beta(x)$**:
   - *Source text*: In the grouping identity $\mathrm{Hess}\,f(x, y) = \beta(x)\bigl(y - \frac{(a+b)x}{2}\bigr)^2 + \alpha(x)$, lines 141–145 print $\beta(x) = 2\bigl(y - \frac{(a+b)x}{2}\bigr)^2\bigl[Q(x) Q''(x) - 2 Q'(x)\bigr]$ (where $Q(x) = \prod_{i=1}^m (x - a_i) \prod_{j=1}^n (x - b_j)$), repeating the factor $(y - \frac{(a+b)x}{2})^2$ inside $\beta(x)$ and omitting the square exponent on $Q'(x)$.
   - *Counterexample & repair*: For the good-position arrangement $m = n = 1$, $a = 1$, $b = -1$, $a_1 = -1$, $b_1 = 1$ at $p = (1, 1)$, the true Hessian value is $-16$ whereas the printed expression yields $-8$ (`Papers.arxiv_1306_3483.erratum_remark6_printedBeta_counterexample` in `Papers/arxiv_1306_3483/OuterOvalsSetup.lean`). Defining $\beta(x) = 2\bigl(Q(x) Q''(x) - 2 Q'(x)^2\bigr)$ (`Papers.arxiv_1306_3483.outerOvalBeta`) makes the grouping identity hold identically (`Papers.arxiv_1306_3483.hessianFunc_outerOvalFn`, `Papers.arxiv_1306_3483.outerOvalBeta_eval_expanded`).

2. **Proof of Lemma 7 (`ovalos-exteriores.tex:200-207`) — partial derivative coordinate**:
   - *Source text*: At a parabolic-inflexion intersection point $p = \bigl(x_0, \frac{(a+b)x_0}{2}\bigr)$ on a vertical line $x = x_0 \in \{a_1, \dots, a_m, b_1, \dots, b_n\}$, line 206 prints $\frac{\partial}{\partial y}\mathrm{Hess}\,f(p) = \alpha'(x_0) \neq 0$.
   - *Counterexample & repair*: For $m = n = 1$, $a = 1$, $b = -1$, $a_1 = -1$, $b_1 = 1$ at $p = (1, 0)$, one has $\frac{\partial}{\partial y}\mathrm{Hess}\,f(1, 0) = 0$ (vertical tangent), whereas $\frac{\partial}{\partial x}\mathrm{Hess}\,f(1, 0) = \alpha'(1) = -40 \neq 0$ (`Papers.arxiv_1306_3483.erratum_lemma6_partialY_counterexample` in `Papers/arxiv_1306_3483/OuterOvalsParabolic.lean`). Using the $x$-partial derivative $\frac{\partial}{\partial x}\mathrm{Hess}\,f(p) = \alpha'(x_0) \neq 0$ (`Papers.arxiv_1306_3483.partialU_hessianFunc_outerOvalFn`) establishes non-singularity of the Hessian curve at $p$ (`Papers.arxiv_1306_3483.fderiv_hessianFunc_outerOvalFn_ne_zero_on_inter`).

3. **Proof of Theorem 10 (`ovalos-anidados-par.tex:35`) — factor of $2$ in $\widetilde{f}_{xx}$**:
   - *Source text*: With $\widetilde{f}(x) = \prod_{i=1}^n (x^2 - m_i^2)$ and $\widetilde{t}(x)$ defined on line 23, line 35 prints $\widetilde{f}_{xx}(x) = 2\sum_{j=1}^n \prod_{i \neq j} (x^2 - m_i^2) + 4 x^2 \sum_{j=1}^n \sum_{l \neq j} \prod_{i \neq j, l} (x^2 - m_i^2) = \widetilde{t}(x)$, omitting the factor of $2$ in the final equality.
   - *Counterexample & repair*: For $n = 2$ and $(m_1, m_2) = (1, 2)$ at $x = 0$, $\widetilde{f}_{xx}(0) = -10$ while $\widetilde{t}(0) = -5$ (`Papers.arxiv_1306_3483.erratum_teoPar_ftilde_second_deriv_counterexample` in `Papers/arxiv_1306_3483/ConcentricCircles.lean`). The exact identity is $\widetilde{f}_{xx}(x) = 2\widetilde{t}(x)$ (`Papers.arxiv_1306_3483.iteratedDeriv_two_evenRadialFtilde`), which leaves the root set and sign of $\widetilde{t}$ unchanged.

4. **Proof of Lemma 6 (`ovalos-exteriores.tex:93`) and positive-index conventions (Theorem 2, Theorem 10, Theorem 11)**:
   - In `ovalos-exteriores.tex:93`, the inequality $b a_i < \frac{(a+b)a_i}{2} < a a_i$ (for $a_i < 0$) assumes $a < b$, whereas Figure 1 (`reg.jpg`) depicts $a > 0 > b$ (where $a a_i < \frac{(a+b)a_i}{2} < b a_i$). `Papers.arxiv_1306_3483.outerOval_midpoint_mem_Ioo` proves the two-sided open interval membership $\frac{a+b}{2} x_0 \in (\min(a x_0, b x_0), \max(a x_0, b x_0))$ for arbitrary $a \neq b$.
   - Throughout `arXiv:1306.3483v1`, 1-based indexing $i = 1, \dots, m$, $j = 1, \dots, n$, and $k = 1, \dots, n$ uses the positive-integer convention $\mathbb{N} = \{1, 2, \dots\}$. Accordingly, `Papers.arxiv_1306_3483.theorem_outerOvals` assumes `1 ≤ m + n` (noting that for $(m, n) = (0, 0)$ and $a \neq b$, $f(x, y) = (y - ax)(y - bx)$ is a ruled quadric whose inflexion curve is the entire plane $\mathbb{R}^2$, proved in `Papers.arxiv_1306_3483.outerOvals_zero_zero_inflexionCurve_eq_univ`), and `Papers.arxiv_1306_3483.theorem_concentricCircles_even` / `Papers.arxiv_1306_3483.theorem_concentricCircles_odd` assume `1 ≤ n`.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_1306_3483.lean` | Umbrella export | Re-exports all 9 submodules |
| `Papers/arxiv_1306_3483/SurfaceContact.lean` | Introduction & Preliminaries (`ACC-AOR.tex`) | `graphPoint`, `surfaceGraph`, `planeProj`, `hessianFunc`, `hessianCurve`, `IsHessianCurve`, `secondFundForm`, `secondFundDiscriminant`, `IsEllipticPointAt`, `IsHyperbolicPointAt`, `IsParabolicPointAt`, `inflexionCurve`, `ParametricSurface` curvature bridges |
| `Papers/arxiv_1306_3483/CurveTopology.lean` | Preliminaries & Proposition 12 (`ACC-AOR.tex`) | `hessianFunc_comp_affineEquiv_div_det`, `isHessianCurve_preimage_affineEquiv`, `isHessianCurve_image_affineEquiv`, `isHessianCurve_of_affineEquiv`, `IsLocallySmoothCurveAt`, `ConsistsOfOuterOvals`, `IsFormedByConcentricCircles` |
| `Papers/arxiv_1306_3483/ParabolicClassification.lean` | Preliminaries & Lemma 5 (`ovalos-exteriores.tex`) | `reducedFourJet`, `IsGenericParabolicPointAt`, `IsSpecialParabolicPointAt`, `IsDegenerateParabolicPointAt`, `mem_hessianCurve_inter_inflexionCurve_iff` |
| `Papers/arxiv_1306_3483/PolynomialRoots.lean` | Analytic & algebraic prerequisites | Rolle root interlacing, multiplicity drop, Wronskian positivity, `ovalSet`, `isJordanCurve_ovalSet`, `normSq2_eq_norm_sq`, `radial_hessian_det`, `radial_fderiv_ne_zero` |
| `Papers/arxiv_1306_3483/ConcentricCircles.lean` | Sections 2–3: Theorems 10 & 11 | `evenRadialPoly`, `evenRadialMvPoly`, `totalDegree_evenRadialMvPoly`, `theorem_concentricCircles_even`, `oddRadialFunc`, `theorem_concentricCircles_odd`, `erratum_teoPar_ftilde_second_deriv_counterexample` |
| `Papers/arxiv_1306_3483/OuterOvalsSetup.lean` | Section 1: Definition 1 (good position), Remark 3, Lemma 4, Remark 8 | `InGoodPosition`, `outerOvalLines`, `outerOvalPoly`, `outerOvalFn`, `outerOval_line_inflexion_nondegenerate`, `inflexionCurve_outerOvalFn`, `hessianFunc_outerOvalFn`, `inGoodPosition_outerOvalLines_iff`, `outerOvals_zero_zero_inflexionCurve_eq_univ`, `erratum_remark6_printedBeta_counterexample` |
| `Papers/arxiv_1306_3483/OuterOvalsParabolic.lean` | Section 1: Lemmas 6 & 7 | `hessianCurve_inter_inflexionCurve_outerOvalFn`, `no_degenerateParabolicPoint_on_zeroLocus_outerOvalFn`, `specialParabolicPoints_outerOvalFn`, `erratum_lemma6_partialY_counterexample` |
| `Papers/arxiv_1306_3483/OuterOvalsTopology.lean` | Section 1: Lemma 9 & outer-oval decomposition | `outerOvalExteriorW`, `isHyperbolicPointAt_of_mem_outerOvalExteriorW`, `isNonSingularHessianCurve_outerOvalFn`, `verticalTangents_outerOvalFn`, `consistsOfOuterOvals_outerOvalFn` |
| `Papers/arxiv_1306_3483/OuterOvalsMain.lean` | Section 1: Theorem 2 & witnesses | `theorem_outerOvals`, `isHessianCurve_image_affineEquiv_outerOvalFn`, `outerOvals_witness_one_one`, `outerOvals_witness_one_zero` |
