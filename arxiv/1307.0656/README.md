# Stability of the Parametric Fundamental Equation of Information for Nonpositive Parameters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1307.0656v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or megatheorems.

## Formalization Notes

- In Theorem 3.2 of `arXiv:1307.0656v1`, the preamble prints $\alpha < 0$ before stating both the
  $\alpha < 0$ conclusion (3.10) and the $\alpha = 0$ conclusion (3.11), writes $\Gamma_n^\circ$ in
  place of $\Gamma_3^\circ$ after the ternary semi-symmetry inequality (3.9), and omits the $\le$
  symbol between the two lines of display (3.11). The combined theorem
  `Papers.arxiv_1307_0656.stability_recursiveEntropy_openProbSimplex` is stated for all
  $\alpha \le 0$ with (3.9) on $\Gamma_3^\circ$ and $\le$ in (3.11), matching the proof in
  Section 3.
- Probability vectors $p \in \Gamma_n^\circ$ are represented as `Fin n → ℝ` (`0`-indexed), so the
  first coordinate $p_1$ is `p 0` and the $k$-term partial sums $\sum_{i=1}^k p_i^\alpha$ and
  $(\sum_{i=1}^k p_i)^\alpha$ are written over `{i : Fin n | (i : ℕ) < k}` for
  `k ∈ Finset.Icc 2 (n - 1)` (which evaluates to `0` at $n = 2$, matching the paper's empty-sum
  convention).

## Source & Attribution

- **Title**: *Stability of the parametric fundamental equation of information for nonpositive
  parameters*
- **Authors**: Eszter Gselmann and Gyula Maksa (Institute of Mathematics, University of Debrecen)
- **Copyright**: Copyright © 2013 Eszter Gselmann, Gyula Maksa (retained under the source paper
  license)
- **Source**: [https://arxiv.org/abs/1307.0656](https://arxiv.org/abs/1307.0656), formalized
  version `arXiv:1307.0656v1` (2 July 2013); journal DOI:
  [10.1007/s00010-009-2980-z](https://doi.org/10.1007/s00010-009-2980-z) (*Aequationes
  Mathematicae*)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original source paper is provided without warranties of any
  kind, as set forth in Sections 5 and 6 of the CC BY 3.0 legal code
  ([https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1307_0656/`,
  `Papers/arxiv_1307_0656.lean`, and the accompanying `README.md` file constitute an AI-generated
  formalization adapted from the source preprint `arXiv:1307.0656v1`, translating its mathematical
  definitions, theorems, remarks, and proofs into machine-checked Lean 4. No endorsement by, or
  affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, corollaries, and mathematical remarks of
`arXiv:1307.0656v1` unconditionally under standard Lean axioms:

1. **Open-domain Hyers–Ulam stability (Section 2, Theorem 2.1 and Remark 2.2)**:
   For fixed $\alpha \le 0$ and $\varepsilon \ge 0$, if $f : (0, 1) \to \mathbb{R}$ satisfies
   $$\left|f(x) + (1 - x)^\alpha f\!\left(\frac{y}{1 - x}\right)
     - f(y) - (1 - y)^\alpha f\!\left(\frac{x}{1 - y}\right)\right| \le \varepsilon$$
   for all $(x, y) \in D^\circ = \{(x, y) \in \mathbb{R}^2 \mid x, y, x + y \in (0, 1)\}$, then:
   - when $\alpha < 0$, there exist $a, b \in \mathbb{R}$ such that
     $|f(x) - (a x^\alpha + b(1 - x)^\alpha - b)| \le 15\varepsilon$ for all $x \in (0, 1)$,
     derived via the sharp $\alpha$-dependent error factor
     $(8 + 6 \cdot 2^\alpha + 2^{-\alpha}) / (2^{1 - \alpha} - 1) < 15$ whose supremum over
     $\alpha < 0$ equals $15$;
   - when $\alpha = 0$, there exist a logarithmic function $l : (0, 1) \to \mathbb{R}$ satisfying
     $l(x y) = l(x) + l(y)$ and a constant $c \in \mathbb{R}$ such that
     $|f(x) - (l(1 - x) + c)| \le 63\varepsilon$ for all $x \in (0, 1)$ (with the cited Hyers
     stability step for approximately logarithmic functions on $(0, +\infty)$ proved directly via
     a dyadic Cauchy sequence);
   - specializing $\varepsilon = 0$ yields the complete general solution of Eq. (1.1) on $D^\circ$
     for all $\alpha \le 0$ (Remark 2.2).

2. **Half-closed-domain Hyers–Ulam stability (Section 3, Theorem 3.1)**:
   When the approximate functional equation (2.1) holds on
   $D = \{(x, y) \in \mathbb{R}^2 \mid x, y \in [0, 1),\; x + y \le 1\}$, boundary evaluations
   force $f(0) = 0$ and $f(1) = a - b$ for $\alpha < 0$ (giving uniform $15\varepsilon$
   approximation (3.1) on $[0, 1]$ by the exact closed-domain solution $h_1$), while for
   $\alpha = 0$ extending $l$ uniquely from $(0, 1)$ to $(0, +\infty)$ shows that $l$ is bounded
   and hence identically zero, giving uniform $63\varepsilon$ approximation (3.2) on $[0, 1]$ by
   the exact piecewise-constant solution $h_2$.

3. **Stability of recursive, $3$-semi-symmetric information measures (Section 3, Theorem 3.2,
   Remark 3.3, and Remark 3.4)**:
   For a sequence of functionals $I_n : \Gamma_n^\circ \to \mathbb{R}$ ($n \ge 2$) on the open
   probability simplices $\Gamma_n^\circ$ satisfying approximate $\alpha$-recursivity (3.8) with
   error $\varepsilon_{n - 1}$ ($n \ge 3$) and approximate $3$-semi-symmetry (3.9) on
   $\Gamma_3^\circ$ with error $\varepsilon_1$:
   - when $\alpha < 0$, there exist $c, d \in \mathbb{R}$ approximating $I_n$ by
     $c H_n^\alpha(p) + d(p_1^\alpha - 1)$ within both the sharper partial-sum-power bound
     $\sum_{k=2}^{n-1} \varepsilon_k + 15(2\varepsilon_2 + \varepsilon_1)\bigl(1 + \sum_{k=2}^{n-1} (\sum_{i=1}^k p_i)^\alpha\bigr)$
     established in the proof and the stated coordinate-power bound (3.10)
     $\sum_{k=2}^{n-1} \varepsilon_k + 15(2\varepsilon_2 + \varepsilon_1)\bigl(1 + \sum_{k=2}^{n-1} \sum_{i=1}^k p_i^\alpha\bigr)$;
   - when $\alpha = 0$, there exist a logarithmic function $l$ on $(0, 1)$ and $c \in \mathbb{R}$
     approximating $I_n$ by $c H_n^0(p) + l(p_1)$ within (3.11)
     $\sum_{k=2}^{n-1} \varepsilon_k + 63(n - 1)(2\varepsilon_2 + \varepsilon_1)$;
   - specializing $\varepsilon_n = 0$ characterizes all $\alpha$-recursive, $3$-semi-symmetric
     information measures on $\Gamma_n^\circ$ ($n \ge 2$) for $\alpha \le 0$ (Remarks 3.3 and 3.4).

## Module Structure

| Paper section & source items | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 & 3 definitions (Eqs. (1.1), (3.12), $D^\circ$, $D$, $\Gamma_n^\circ$, $H_n^\alpha$) | `Papers/arxiv_1307_0656/ParametricEquation.lean` | `Papers.arxiv_1307_0656.openTriangle`, `Papers.arxiv_1307_0656.closedTriangle`, `Papers.arxiv_1307_0656.openProbSimplex`, `Papers.arxiv_1307_0656.IsParametricInfoSolution`, `Papers.arxiv_1307_0656.IsClosedParametricInfoSolution`, `Papers.arxiv_1307_0656.degreeAlphaEntropy` |
| Section 2 & Section 3 logarithmic tools | `Papers/arxiv_1307_0656/Logarithmic.lean` | `Papers.arxiv_1307_0656.IsLogarithmicOnIoi`, `Papers.arxiv_1307_0656.IsLogarithmicOnIoo`, `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoi_abs_sub_le`, `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoi_eq_on_Ioo_and_unique`, `Papers.arxiv_1307_0656.eq_zero_of_isLogarithmicOnIoo_of_abs_one_sub_sub_le` |
| Section 2 homogeneous lift & $\alpha < 0$ stability (Eqs. (2.1)–(2.21)) | `Papers/arxiv_1307_0656/HomogeneousLift.lean` | `Papers.arxiv_1307_0656.IsApproxParametricInfoSolution`, `Papers.arxiv_1307_0656.homogeneousInfoLift`, `Papers.arxiv_1307_0656.symmetrizedInfoLift`, `Papers.arxiv_1307_0656.abs_symmetrizedInfoLift_sub_swap_le`, `Papers.arxiv_1307_0656.abs_reducedInfoDefect_cross_le`, `Papers.arxiv_1307_0656.exists_parametricInfoModel_abs_sub_le_sharp_of_neg`, `Papers.arxiv_1307_0656.exists_parametricInfoModel_abs_sub_le_of_neg` |
| Section 2 $\alpha = 0$ stability, Theorem 2.1 (Eq. (2.3)), and Remark 2.2 | `Papers/arxiv_1307_0656/MainTheorem.lean` | `Papers.arxiv_1307_0656.exists_isLogarithmicOnIoo_abs_sub_le_of_zero`, `Papers.arxiv_1307_0656.exists_approx_solution_on_openTriangle_of_nonpos`, `Papers.arxiv_1307_0656.stability_parametricInfo_openTriangle`, `Papers.arxiv_1307_0656.isParametricInfoSolution_zero_iff_exists_isLogarithmicOnIoo`, `Papers.arxiv_1307_0656.isParametricInfoSolution_iff_of_nonpos` |
| Section 3 Theorem 3.1 (Eqs. (3.1)–(3.7)) | `Papers/arxiv_1307_0656/ClosedStability.lean` | `Papers.arxiv_1307_0656.closedZeroParametricModel`, `Papers.arxiv_1307_0656.exists_closedParametricInfoModel_abs_sub_le_of_neg`, `Papers.arxiv_1307_0656.exists_closedZeroParametricModel_abs_sub_le_of_zero`, `Papers.arxiv_1307_0656.stability_parametricInfo_closedTriangle`, `Papers.arxiv_1307_0656.isClosedParametricInfoSolution_zero_iff_exists_eq` |
| Section 3 Theorem 3.2 (Eqs. (3.8)–(3.12)), Remark 3.3, and Remark 3.4 | `Papers/arxiv_1307_0656/RecursiveStability.lean` | `Papers.arxiv_1307_0656.IsApproxAlphaRecursive`, `Papers.arxiv_1307_0656.IsApproxThreeSemiSymmetric`, `Papers.arxiv_1307_0656.zeroDegreeEntropyModel`, `Papers.arxiv_1307_0656.exists_parametricEntropyModel_abs_sub_le_sharp_of_neg`, `Papers.arxiv_1307_0656.exists_parametricEntropyModel_abs_sub_le_of_neg`, `Papers.arxiv_1307_0656.exists_zeroDegreeEntropyModel_abs_sub_le`, `Papers.arxiv_1307_0656.stability_recursiveEntropy_openProbSimplex`, `Papers.arxiv_1307_0656.isAlphaRecursive_and_isThreeSemiSymmetric_iff_of_nonpos` |
| Paper umbrella | `Papers/arxiv_1307_0656.lean` | Re-exports all six modules above |
