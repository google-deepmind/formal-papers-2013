# Fast Subspace Approximation via Greedy Least-Squares (`arXiv:1312.1413v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Mark Iwen and Felix Krahmer, *Fast Subspace Approximation via Greedy Least-Squares* (`arXiv:1312.1413v1`).

## Formalization Notes

The following discrepancies in `Kolm_Width_JVer_SUBMITTED.tex` (`arXiv:1312.1413v1`) were identified during formalization, verified with compiling counterexamples in `Papers/arxiv_1312_1413/Errata.lean`, and corrected in the main theorems:

1. **Lemma 1(6) (Section 2.2): Singular value index offset in the ellipsoid width formula**
   - **Preprint statement**: For an ellipsoid $\mathcal{E} = \{ \mathbf{x} \in \mathbb{R}^N \mid \mathbf{x}^T Q \mathbf{x} \leq 1 \}$ with $Q \in \mathbb{R}^{N \times N}$ symmetric positive definite and singular values $\sigma_1(Q) \geq \cdots \geq \sigma_N(Q) > 0$ (1-indexed), Lemma 1(6) states $d^{(\infty)}_n(\mathcal{E}, \mathbb{R}^N) = \sqrt{1 / \sigma_{N - n + 1}(Q)}$ for $n = 1, \dots, N$, attained by the span of eigenvectors corresponding to $\sigma_N(Q), \dots, \sigma_{N - n + 1}(Q)$.
   - **Note**: Projecting onto the $n$-dimensional subspace spanned by the eigenvectors for $\sigma_N(Q), \dots, \sigma_{N - n + 1}(Q)$ leaves the orthogonal complement spanned by the eigenvectors for $\sigma_1(Q), \dots, \sigma_{N - n}(Q)$, whose largest semi-axis has length $\sqrt{1 / \sigma_{N - n}(Q)}$ when $1 \leq n < N$ (and $0$ when $n = N$), rather than $\sqrt{1 / \sigma_{N - n + 1}(Q)}$.
   - **Counterexamples (`Papers/arxiv_1312_1413/Errata.lean`)**:
     - `erratum_lemma1_part6_fin_two`: For $N = 2$, $n = 1$, and $Q = \mathrm{diag}(4, 1)$, $d^{(\infty)}_1(\mathcal{E}, \mathbb{R}^2) = 1/2$, whereas $\sqrt{1 / \sigma_{2 - 1 + 1}(Q)} = \sqrt{1 / \sigma_2(Q)} = 1$.
     - `erratum_lemma1_part6_fin_one`: For $N = 1$, $n = 1$, and $Q = \mathrm{diag}(1)$, $\mathcal{E} = [-1, 1] \subseteq \mathbb{R}^1$ has $d^{(\infty)}_1(\mathcal{E}, \mathbb{R}^1) = 0$, whereas $\sqrt{1 / \sigma_{1 - 1 + 1}(Q)} = \sqrt{1 / \sigma_1(Q)} = 1$.
   - **Resolution (`Papers.arxiv_1312_1413.widthBasics_part6`)**: Formalizes the exact width $\sqrt{1 / \sigma_{N - n}(Q)}$ (`0`-indexed `N - n - 1`) for $1 \leq n < N$ and $0$ for $n = N$.

2. **Lemma 3 (Section 3, Eq. (28)): Strict inequality `<` in the degenerate case $d^{(\infty)}_n(P, \mathbb{R}^N) = 0$**
   - **Preprint statement**: Lemma 3 states that for $n \in \{1, \dots, N\}$, the greedy subset $P' \subset P$ and $n$-dimensional subspace $\mathcal{S}$ satisfy the strict inequality $d^{(\infty)}(P', \mathcal{S}) < \sqrt{\xi} \cdot d^{(\infty)}_n(P, \mathbb{R}^N)$.
   - **Note**: Even under the paper's standing Section 2.2 assumptions that $P$ is symmetric and spans $\mathbb{R}^N$, choosing $n = N$ (which Lemma 3 permits)—or more generally having $P$ lie in an $n$-dimensional subspace—yields $d^{(\infty)}_n(P, \mathbb{R}^N) = 0$. The right-hand side is then $0$ while $d^{(\infty)}(P', \mathcal{S}) \geq 0$ for every nonempty $P' \subseteq P$ and subspace $\mathcal{S}$, so equality holds instead of strict inequality.
   - **Counterexample (`Papers/arxiv_1312_1413/Errata.lean`)**:
     - `erratum_lemma3_strict_ineq_degenerate`: For $N = 2$, $n = 2$, $\xi = 2 \in (1, \infty)$, and the symmetric full-spanning point set $P = \{0, e_0, -e_0, e_1, -e_1\} \subset \mathbb{R}^2$ ($\mathrm{span}(P) = \mathbb{R}^2$), we have $d^{(\infty)}_2(P, \mathbb{R}^2) = 0$, while every $2$-dimensional subspace $\mathcal{S} \leq \mathbb{R}^2$ and nonempty $P' \subseteq P$ satisfies $0 \leq d^{(\infty)}(P', \mathcal{S})$.
   - **Resolution (`Papers.arxiv_1312_1413.lemma_froblem`)**: Proves the non-strict bound $d^{(\infty)}(P', \mathcal{S}) \leq \sqrt{\xi} \cdot d^{(\infty)}_n(P, \mathbb{R}^N)$ unconditionally and the strict bound $d^{(\infty)}(P', \mathcal{S}) < \sqrt{\xi} \cdot d^{(\infty)}_n(P, \mathbb{R}^N)$ whenever $0 < d^{(\infty)}_n(P, \mathbb{R}^N)$ and $1 \leq M$.

## Source & Attribution

- **Title**: *Fast Subspace Approximation via Greedy Least-Squares*
- **Author(s)**: Mark Iwen, Felix Krahmer
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1312.1413 (`arXiv:1312.1413v1`); arXiv cs.CG (2013)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axioms

- **Axioms**: Every declaration compiles cleanly with zero `sorry`s and depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical coverage**: Formalizes all mathematical definitions, constructions, lemmas, theorems, remarks, and Appendix proofs in `Kolm_Width_JVer_SUBMITTED.tex` (`arXiv:1312.1413v1`):
  - **Section 2 & Appendix A**: Affine subspace families $\Gamma_n(\mathcal{S})$, minimum-norm offsets $\mathbf{a}_{\mathcal{A}}$, parallel linear subspaces $\mathcal{S}_{\mathcal{A}}$, orthogonal affine projections $\Pi_{\mathcal{A}}$, worst-case $\ell^\infty$ and cumulative $\ell^p$ projection errors $d^{(\infty)}$, $d^{(p)}$, Kolmogorov-type $n$-widths $d^{(\infty)}_n$, $d^{(p)}_n$, point-set symmetrization $\bar{P}$, positive-definite ellipsoids $\mathcal{E}$, Weyl's additive singular value perturbation bound (Theorem 1), attainment of optimal $n$-dimensional affine subspaces, reduction to linear subspaces through the origin for symmetric point sets ($p \in [2, \infty]$), John's ellipsoid containment theorem (Theorem 2), and all six properties of Kolmogorov $n$-widths in Lemma 1 (incorporating the corrected singular value index in Lemma 1(6); see `## Formalization Notes`).
  - **Section 3**: Residual order-statistic bounds via truncated SVD and Weyl perturbation (Lemma 2), greedy least-squares subset selection for $p = \infty$ (Lemma 3, proving both the unconditional non-strict bound and the strict bound when $d^{(\infty)}_n(P, \mathbb{R}^N) > 0$), approximate low-rank factor extension (Remark 1), greedy least-squares subset selection for $2 < p < \infty$ with explicit constant $4$ (Lemma 4), empirical width sandwiching via the residual ratio $\alpha$ (Remark 2), iterated greedy least-squares subspace embedding for $p = \infty$ (Theorem 3), and simultaneous subspace embedding for all $2 < p < \infty$ with explicit constant $C = 4$ (Theorem 4).
  - **Section 4 & Section 2.2**: Parametric $(\varepsilon, \xi)$ John-ellipsoid plus dimensionality-reduction bound (Remark 4, Eq. (65)), fast $p = \infty$ subspace approximation with explicit constant $C = 10$ (Theorem 5), and the reduction for general non-symmetric finite point sets via symmetrization and centroid translation (Section 2.2, constant $20$).
- **Algorithmic runtime remarks**: The Lean theorems establish the explicit subspace constructions and exact approximation guarantees for all results in the paper; informal big-$\tilde{O}$ runtime complexity remarks (e.g., $\tilde{O}(MN^2)$ and $\tilde{O}(MNn)$) are not modeled in a machine-cost formalism.

## Module Map

- `Papers/arxiv-1312.1413.lean`: Root export module importing all formalization leaves.
- `Papers/arxiv_1312_1413/Defs.lean`: Core definitions (`Gamma`, `affineOffset`, `affineParallelSubspace`, `affineProj`, `dInfty`, `dInftyWidth`, `errorVec`, `lpVecNorm`, `dLp`, `dLpWidth`, `finsetDLp`, `finsetDLpWidth`, `pointMean`, `symmetrizeFinset`, `IsSymmetricPointSet`, `psdEllipsoid`, `pointMatrix`).
- `Papers/arxiv_1312_1413/WidthOpt.lean`: Weyl's singular value perturbation bound (`weyl_singularValue_bound`, `weyl_singularValue_bound_oneIndexed`, Theorem 1), compactness-based existence of optimal $n$-dimensional affine subspaces, and linear-subspace optimality for symmetric point sets (Lemma 1(2)).
- `Papers/arxiv_1312_1413/WidthBasics.lean`: John's ellipsoid containment theorem (`john_ellipsoid_containment`, Theorem 2) and Lemma 1 parts 1–6 (`widthBasics_part1` through `widthBasics_part6` and `widthBasics_part6_eigenvectorSpan`).
- `Papers/arxiv_1312_1413/DimReduction.lean`: Top-$n$ singular subspace `svdSubspace`, nondecreasing residual order `residualOrder`, greedy subset `greedySubset`, Lemma 2 (`lemma_orderstat_lp`, `lemma_orderstat_infty`), Lemma 3 (`lemma_froblem`), Remark 1 (`remark_randSVD`), Lemma 4 (`lemma_froblemlp`), and Remark 2 (`remark_estKolWidth_infty`, `remark_estKolWidth_lp`).
- `Papers/arxiv_1312_1413/EmbedWidth.lean`: Iterated greedy least-squares subspace embedding (`theorem_embedWidth_joint`, `theorem_embedWidth` for Theorem 3, and `theorem_embedWidthlp` for Theorem 4).
- `Papers/arxiv_1312_1413/InftyApprox.lean`: Fast $p = \infty$ subspace approximation (`theorem_ellipsPlusDimReduct_parametric` for Remark 4, `theorem_ellipsPlusDimReduct` for Theorem 5, and `theorem_ellipsPlusDimReduct_general` for Section 2.2).
- `Papers/arxiv_1312_1413/Errata.lean`: Compiling counterexamples documenting the two statement discrepancies in `## Formalization Notes`.
- `PaperLib/Analysis/Matrix/WeylSingularValue.lean`: Reusable library module proving Weyl's additive singular value perturbation inequality (`LinearMap.singularValues_add_le`, `Matrix.singularValue_add_le`) and sharpness witnesses.
