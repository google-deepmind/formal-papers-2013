# Perturbation Analysis of Bounded Homogeneous Generalized Inverses on Banach Spaces (`arXiv:1302.3965v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jianbing Cao and Yifeng Xue, *Perturbation analysis of bounded homogeneous
generalized inverses on Banach spaces* (`arXiv:1302.3965v1`, dated 2013-02-16).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Jianbing Cao and Yifeng
Xue, *Perturbation analysis of bounded homogeneous generalized inverses on Banach spaces*
(`arXiv:1302.3965v1`, dated 2013-02-16; `main.tex`).

### 1. Corollary 4.6 (`main.tex` lines 619–644, `arXiv:1302.3965v1`)

- **Source location**: Section 4, Corollary 4.6 (lines 619–626) and its proof
  (line 633) in `main.tex` (`arXiv:1302.3965v1`).
- **Observation**: Corollary 4.6 assumes $T, \delta T \in B(X, Y)$ such that $T^H$ exists, $T^H$ is
  quasi-additive on $\mathcal{R}(\delta T)$, and
  $\|T^H \delta T x\| \le \lambda_1 \|x\| + \lambda_2 \|(I_X + T^H \delta T) x\|$ for all $x \in X$
  with $\lambda_1, \lambda_2 \in [0, 1)$, and concludes that
  $\bar{T}^H = (I_X + T^H \delta T)^{-1} T^H$ is a well-defined quasi-linear projector generalized
  inverse of $\bar{T} = T + \delta T$ satisfying
  \[
    \frac{\|\bar{T}^H - T^H\|}{\|T^H\|}
    \le \frac{(2 + \lambda_1)(1 + \lambda_2)}{(1 - \lambda_1)(1 - \lambda_2)}.
  \]
  Line 633 of the proof deduces well-definedness of $\bar{T}^H = (I_X + T^H \delta T)^{-1} T^H$ from
  Theorem 4.4, whose condition (1) additionally requires the
  stable-perturbation condition $\mathcal{R}(\bar{T}) \cap \mathcal{N}(T^H) = \{0\}$. Without
  $\mathcal{R}(\bar{T}) \cap \mathcal{N}(T^H) = \{0\}$, a rank-increasing perturbation $\delta T$
  with $T^H \delta T = 0$ satisfies all stated hypotheses of Corollary 4.6 for arbitrarily small
  $\|\delta T\| > 0$, yet $(I_X + T^H \delta T)^{-1} T^H = T^H$ fails to be a generalized inverse of
  $\bar{T}$ and the unique generalized inverse $\bar{T}^{-1}$ of $\bar{T}$ has arbitrarily large
  norm.
- **Lean counterexample**: `Papers.arxiv_1302_3965.cor46_unconditional_counterexample` in
  `Papers/arxiv_1302_3965/QuasiLinearPerturbation.lean` constructs on the real Banach space
  `EuclideanSpace ℝ (Fin 2)` the nonzero projection $T(x_0, x_1) = (x_0, 0)$ with linear
  generalized inverse $T^H = T$ ($\|T^H\| = 1$), perturbation $\delta T(x_0, x_1) = (0, x_1 / 10)$,
  and $\lambda_1 = \lambda_2 = 1 / 4 \in [0, 1)$. All stated assumptions of Corollary 4.6 hold
  ($T^H \delta T = 0$), $I_X + T^H \delta T = I_X$ is invertible, $(I_X + T^H \delta T)^{-1} T^H$ is
  not a bounded homogeneous generalized inverse of $T + \delta T$, and every bounded homogeneous
  generalized inverse $G$ of $T + \delta T$ satisfies $\|G - T^H\| / \|T^H\| \ge 10 > 5 =
  (2 + \lambda_1)(1 + \lambda_2)/((1 - \lambda_1)(1 - \lambda_2))$.
- **Formalized statement**: `Papers.arxiv_1302_3965.isQuasiLinearProjGenInv_and_norm_sub_div_le_of_norm_apply_le`
  in `Papers/arxiv_1302_3965/QuasiLinearPerturbation.lean` includes the stable-perturbation
  hypothesis `IsStableHomogeneousPerturbation (T + δT) TH`
  ($\mathcal{R}(\bar{T}) \cap \mathcal{N}(T^H) = \{0\}$) from Theorem 4.4(1) and proves both that
  $(I_X + T^H \delta T)^{-1} T^H$ is a quasi-linear projector generalized inverse of $T + \delta T$
  and the stated relative error bound.

## Source & Attribution

- **Title**: Perturbation analysis of bounded homogeneous generalized inverses on Banach spaces
- **Authors**: Jianbing Cao (Henan Institute of Science and Technology; East China Normal
  University) and Yifeng Xue (East China Normal University)
- **Source**: `arXiv:1302.3965v1` ([https://arxiv.org/abs/1302.3965](https://arxiv.org/abs/1302.3965)),
  `arXiv math.FA (2013)`, publication date `2013-02-16`
- **Copyright**: Copyright © 2013 Jianbing Cao and Yifeng Xue (retained by the authors under the
  license)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) —
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without
  warranties of any kind (see Sections 5–6 of CC BY 3.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1302_3965.lean`,
  `Papers/arxiv_1302_3965/*.lean`, and `README.md`) is an AI-generated adaptation
  translated and formalized from `main.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Jianbing Cao, Yifeng Xue, or the
  licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven
  conjectures.
- **Generality**: Algebraic perturbation identities and equivalences are formalized over an
  arbitrary nontrivially normed field `𝕜`, while analytic closed-range, Chebyshev metric-projection,
  and Casazza–Christensen perturbation theorems are proved over `[RCLike 𝕜]` (specializing directly
  to `ℝ` as in the source preprint).
- **Statement discrepancy in Corollary 4.6 (`## Formalization Notes`)**: Corollary 4.6
  (lines 619–644) invokes Theorem 4.4 without explicitly assuming the
  stable-perturbation condition $\mathcal{R}(\bar{T}) \cap \mathcal{N}(T^H) = \{0\}$. Both a
  counterexample on `EuclideanSpace ℝ (Fin 2)` to the unguarded statement
  (`Papers.arxiv_1302_3965.cor46_unconditional_counterexample`) and the sharp amended corollary
  incorporating stability
  (`Papers.arxiv_1302_3965.isQuasiLinearProjGenInv_and_norm_sub_div_le_of_norm_apply_le`) are proved;
  see `## Formalization Notes`.
- **Non-degenerate intended-domain witnesses**: Explicit infinite-dimensional witnesses verify joint
  satisfiability of the perturbation hypotheses both for genuinely nonlinear quasi-linear projector
  generalized inverses on `EuclideanSpace ℝ (Fin 3) × C₀(ℕ, ℝ)`
  (`Papers.arxiv_1302_3965.infiniteDim_nonlinear_quasiLinearProjGenInv_witness`) and for Chebyshev
  Moore–Penrose metric generalized inverses on `lp (fun _ : ℕ ↦ ℝ) 2`
  (`Papers.arxiv_1302_3965.infiniteDim_lpTwo_moorePenrose_perturbation_witness`).

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire preprint | `Papers.arxiv_1302_3965` | Re-exports `HomogeneousPerturbation`, `MetricGeneralizedInverse`, `QuasiLinearPerturbation` |
| Section 2 (reduced minimum modulus $\gamma(T)$, closed range) | Lines 129–137 (Eq. (2.1)) | `PaperLib.Analysis.Normed.HomogeneousOperator.ReducedModulus` | `ContinuousLinearMap.reducedMinModulus`, `ContinuousLinearMap.reducedMinModulus_mul_infDist_le`, `ContinuousLinearMap.isClosed_range_iff_reducedMinModulus_pos` |
| Section 2 ($H(X, Y)$, quasi-additivity, projectors, Liu–Wang, Chebyshev $\pi_V$) | Lines 139–175, 239–242 (Def. 2.2) | `PaperLib.Analysis.Normed.HomogeneousOperator.{Basic,Projector}` | `BoundedHomogeneousMap`, `IsQuasiAdditiveOn`, `BoundedHomogeneousMap.IsProjector`, `BoundedHomogeneousMap.IsQuasiLinearProjector`, `Submodule.chebyshevHomogeneousProj` |
| Section 2 (existence of $T^h$, Moore–Penrose metric inverse $T^M$) | Lines 176–268 (Def. 2.3, Prop. 2.4, Cor. 2.5, Cor. 2.6) | `HomogeneousPerturbation`, `MetricGeneralizedInverse` | `Papers.arxiv_1302_3965.IsHomogeneousGenInv`, `Papers.arxiv_1302_3965.exists_isHomogeneousGenInv_iff`, `Papers.arxiv_1302_3965.moorePenroseMetricInv`, `Papers.arxiv_1302_3965.moorePenroseMetricInv_eq_comp_of_isHomogeneousGenInv` |
| Section 3 (Jacobson duality, stable perturbations of $T^h$, $T^M$ bound) | Lines 270–482 (Lem. 3.1, Lem. 3.2, Lem. 3.3, Thm. 3.4, Cor. 3.5, Prop. 3.6) | `Basic`, `HomogeneousPerturbation`, `MetricGeneralizedInverse` | `BoundedHomogeneousMap.isInvertible_id_add_comp_iff`, `Papers.arxiv_1302_3965.perturbedHomogeneousInv`, `Papers.arxiv_1302_3965.homogeneousGenInv_perturbation_tfae`, `Papers.arxiv_1302_3965.isHomogeneousGenInv_perturbed_of_ker_le_or_range_le`, `Papers.arxiv_1302_3965.opNorm_moorePenroseMetricInv_add_le` |
| Section 4 (quasi-linear projector inverse $T^H$, direct-sum equivalence, Casazza–Christensen, $T^M$ corollary) | Lines 484–671 (Prop. 4.1, Def. 4.2, Lem. 4.3, Thm. 4.4, Lem. 4.5, Cor. 4.6, Cor. 4.7) | `ReducedModulus`, `QuasiLinearPerturbation`, `MetricGeneralizedInverse` | `Papers.arxiv_1302_3965.exists_isQuasiLinearGenInv_iff`, `Papers.arxiv_1302_3965.IsQuasiLinearProjGenInv`, `Papers.arxiv_1302_3965.quasiLinearProjGenInv_perturbation_tfae`, `Papers.arxiv_1302_3965.cor46_unconditional_counterexample`, `Papers.arxiv_1302_3965.isQuasiLinearProjGenInv_and_norm_sub_div_le_of_norm_apply_le`, `Papers.arxiv_1302_3965.opNorm_moorePenroseMetricInv_add_sub_div_le` |
