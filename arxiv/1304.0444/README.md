# Zygmund-Type Inequalities for an Operator Preserving Inequalities Between Polynomials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Nisar A. Rather, Suhail Gulzar, and K. A. Thakur, *"Zygmund-type inequalities for an operator preserving inequalities between polynomials"* (`arXiv:1304.0444`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Foundations

Every compiled definition, lemma, theorem, corollary, remark, and binomial sharpness equality of `arXiv:1304.0444` is formalized in full generality for all $0 \le p < \infty$ (where $p = 0$ is the Mahler measure and $p > 0$ is the normalized circle $L^p$ quasinorm, unified via `Polynomial.circleHardyNorm`), without additional axioms or open-conjecture hypotheses.

The paper's cited classical prerequisites—Grace's apolarity theorem, Schur–Szegő composition, Rahman $\mathcal{B}_n$-operators (`Polynomial.RahmanOperator`), concentric circle moduli (`Polynomial.circleMinModulus`), and Arestov's 1981 convex-monotone and $L^p$ integral inequalities for admissible multipliers (`Polynomial.circleHardyNorm_multiplierOp_le`)—are proved unconditionally under standard Lean axioms in the supporting `PaperLib.Analysis.Polynomial.RahmanOperator`, `PaperLib.Analysis.Polynomial.CircleModulus`, and `PaperLib.Analysis.Polynomial.Arestov.*` modules.

## Formalization Notes

The formalization faithfully captures all 15 statements of the paper while making four benign, implicit parameter conventions explicit in the Lean hypotheses:

- **Lemma 2.2 (`rahmanOperator_roots_norm_le_one`)**: Adds the non-degeneracy hypothesis `B.charPoly ≠ 0`, which holds automatically for all $n \ge 1$ and only rules out the degenerate zero operator $B.c_0 = 0$ when $n = 0$.
- **Lemma 2.4 (`norm_eval_twoRadiusRahmanOp_ge_minMod`)**: Explicitly includes `1 ≤ r` and `r ≤ R` in the statement, matching the standing assumption $R > r \ge 1$ used in the paper's proof.
- **Lemma 2.6 (`norm_eval_twoRadiusRahmanOp_le_conjReverse_sub_gap`)**: Explicitly includes `‖β‖ ≤ 1`, which is omitted from the statement header in the source preprint but is required by the proof and for the inequality to hold.
- **Lemma 2.8 (`symmTwoRadiusPoly_circleLpNorm_le`, `symmTwoRadiusPoly_rpow_integral_le`, `symmTwoRadiusPoly_circleHardyNorm_le`)**: Explicitly includes the standing parameter bounds `‖α‖ ≤ 1`, `‖β‖ ≤ 1`, and `1 ≤ r < R` used in the proof (where the preprint header wrote only $R > 1$), while generalizing to all polynomials with `P.natDegree ≤ n` (without requiring open-disk nonvanishing), all $\eta \in \mathbb{R}$, and all $0 \le q < \infty$.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_1304_0444`) | Module |
| --- | --- | --- |
| Section 1, Eqs. (1.8)–(1.12) | `Polynomial.RahmanOperator`, `B.charPoly.eval ((n : ℂ) / 2)` | `PaperLib/Analysis/Polynomial/RahmanOperator.lean` |
| Section 1, $m(P,k)$ | `Polynomial.circleMinModulus` | `PaperLib/Analysis/Polynomial/CircleModulus.lean` |
| Section 1, Eqs. (1.7), (1.8), (1.12) | `phiParam`, `twoRadiusRahmanOp`, `azizRatherGap` | `Papers/arxiv_1304_0444/OperatorDefinitions.lean` |
| Section 2, Lemma 2.1 | `norm_eval_twoCircle_ge` | `Papers/arxiv_1304_0444/OperatorDefinitions.lean` |
| Section 2, Lemma 2.2 | `rahmanOperator_roots_norm_le_one` | `Papers/arxiv_1304_0444/OperatorDefinitions.lean` |
| Section 2, Lemma 2.3 | `norm_eval_twoRadiusRahmanOp_le` | `Papers/arxiv_1304_0444/PointwiseLemmas.lean` |
| Section 2, Lemma 2.4 | `norm_eval_twoRadiusRahmanOp_ge_minMod` | `Papers/arxiv_1304_0444/PointwiseLemmas.lean` |
| Section 2, Lemma 2.5 | `norm_eval_twoRadiusRahmanOp_le_conjReverse` | `Papers/arxiv_1304_0444/PointwiseLemmas.lean` |
| Section 2, Lemma 2.6 | `norm_eval_twoRadiusRahmanOp_le_conjReverse_sub_gap` | `Papers/arxiv_1304_0444/PointwiseLemmas.lean` |
| Section 2, Lemma 2.7 | `Polynomial.arestov_circleAverage_convex_log_le`, `Polynomial.circleHardyNorm_multiplierOp_le` | `PaperLib/Analysis/Polynomial/Arestov/IntegralInequality.lean` |
| Section 2, Lemma 2.8 | `symmTwoRadiusPoly_circleLpNorm_le`, `symmTwoRadiusPoly_rpow_integral_le`, `symmTwoRadiusPoly_circleHardyNorm_le` | `Papers/arxiv_1304_0444/IntegralLemmas.lean` |
| Section 2, Lemma 2.9 | `aziz_rather_norm_add_le` | `Papers/arxiv_1304_0444/IntegralLemmas.lean` |
| Section 1, Theorem 1.2 & Section 3 proof | `twoRadiusRahmanOp_add_gap_circleHardyNorm_le` | `Papers/arxiv_1304_0444/MainTheorems.lean` |
| Section 1, Theorem 1.1 & Remark 1.3 | `twoRadiusRahmanOp_circleHardyNorm_le` | `Papers/arxiv_1304_0444/MainTheorems.lean` |
| Section 1, Remark 1.1 & Eq. (1.5) | `twoRadius_circleHardyNorm_le` | `Papers/arxiv_1304_0444/MainTheorems.lean` |
| Section 1, Corollary 1.1 | `twoRadiusRahmanOp_sub_circleHardyNorm_le` | `Papers/arxiv_1304_0444/MainTheorems.lean` |
| Section 1, Theorem A & Remark 1.2 | `rahmanOp_comp_scale_circleHardyNorm_le` | `Papers/arxiv_1304_0444/MainTheorems.lean` |
| Section 1, Theorem B & Remark 1.2 | `rahmanOp_comp_scale_sub_circleHardyNorm_le` | `Papers/arxiv_1304_0444/MainTheorems.lean` |
| Section 1, Corollary 1.2 | `twoRadius_add_gap_circleHardyNorm_le` | `Papers/arxiv_1304_0444/MainTheorems.lean` |
| Section 1, sharpness on $P(z) = a z^n + b$ ($|a| = |b| \ne 0$) | `twoRadiusRahmanOp_add_gap_circleHardyNorm_eq_of_binomial` through `twoRadius_add_gap_circleHardyNorm_eq_of_binomial` | `Papers/arxiv_1304_0444/Sharpness.lean` |

## Verification

Build the paper entry point and supporting polynomial analysis modules with:

```bash
lake build
```

## Source & Attribution

- **Title**: *Zygmund-type inequalities for an operator preserving inequalities between polynomials*
- **Author(s)**: Nisar. A. Rather, Suhail Gulzar, K. A. Thakur
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1304.0444 (`arXiv:1304.0444v2`); arXiv math.CV (2013)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
