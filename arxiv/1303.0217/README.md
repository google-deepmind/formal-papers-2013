# A Stochastic Diffusion Process for the Dirichlet Distribution

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. Bakosi and J. R. Ristorcelli, *"A stochastic diffusion process for the Dirichlet distribution"* (`arXiv:1303.0217`, 2013).

## Formalization Notes

The following minor statement and notational discrepancies appear in the compiled LaTeX source (`md-1.2.tex`, `arXiv:1303.0217`, submitted 2013-03-01). Each item is handled cleanly in the Lean 4 formalization and accompanied by a verifying counterexample on the paper's canonical objects under the paper's standing assumptions.

---

### 1. Boundary drift at lower-dimensional corners $Y_\alpha = Y_N = 0$ for $N \ge 3$

- **Source location**: Section 2, `md-1.2.tex:179–182` (`arXiv:1303.0217`).
- **Source statement**: For $b_\alpha > 0$, $\kappa_\alpha > 0$, $0 < S_\alpha < 1$, and $Y_N = 1 - \sum_{\beta=1}^{N-1} Y_\beta$ on $\{0 \le Y_\alpha, \sum_{\alpha=1}^{N-1} Y_\alpha \le 1\}$,
  > *"Indeed, inspection of Eq. (2) shows that for example when $Y_1 = 0$, the diffusion is zero and the drift is strictly positive, while if $Y_1 = 1$, the diffusion is zero ($Y_N = 0$) and the drift is strictly negative."*
- **Note**: From Eq. (2), when $Y_1 = 0$ the drift is $a_1(\mathbf{Y}) = \frac{b_1}{2} S_1 Y_N$. When $N = 2$, $Y_1 = 0$ forces $Y_2 = 1 > 0$, so $a_1 > 0$. However, for $N \ge 3$, the closed $(N - 1)$-simplex contains boundary points with $Y_1 = 0$ and $\sum_{\beta=2}^{N-1} Y_\beta = 1$ (for instance $(Y_1, Y_2) = (0, 1)$ when $N = 3$), where $Y_N = 0$ and hence $a_1(\mathbf{Y}) = 0$ rather than $a_1(\mathbf{Y}) > 0$ (while for $N = 3$ the second coordinate has $a_2(0, 1) < 0$, pushing the state inward along $Y_2$).
- **Formalization & Counterexample**: `Papers/arxiv_1303_0217/Defs.lean` proves global non-negativity $a_\alpha(\mathbf{Y}) \ge 0$ everywhere on $\{Y_\alpha = 0\}$ in `closedSimplexChartRegion` (`dirichletDiffusionDrift_nonneg_of_zero`), strict positivity $a_\alpha(\mathbf{Y}) > 0$ whenever $Y_\alpha = 0$ and $Y_{i_0}(\mathbf{Y}) > 0$ (`dirichletDiffusionDrift_pos_of_zero_pos`), and the corner vanishing counterexample `not_pos_drift_at_zero_corner_fin_three` under the Table 1 compatible SDE parameters:

```lean
import Papers.arxiv_1303_0217

open Papers.arxiv_1303_0217

example :
    let b := dirichletTableOneB
    let κ := dirichletTableOneKappa
    let S := dirichletTableOneS
    let y : {i : Fin 3 // i ≠ 2} → ℝ := fun j ↦ if (j : Fin 3) = 0 then 0 else 1
    (∀ α, 0 < b α ∧ 0 < κ α ∧ 0 < S α ∧ S α < 1) ∧
      SatisfiesDirichletCompat b κ S ∧
      y ∈ closedSimplexChartRegion (2 : Fin 3) ∧
      y ⟨0, by decide⟩ = 0 ∧
      ¬ (0 < dirichletDiffusionDrift (2 : Fin 3) b S y ⟨0, by decide⟩) := by
  intro b κ S y
  obtain ⟨hmem, hy0, hdrift⟩ := not_pos_drift_at_zero_corner_fin_three b S
  refine ⟨?_, satisfiesDirichletCompat_tableOne, hmem, hy0, by rw [hdrift]; norm_num⟩
  intro α
  fin_cases α <;> norm_num [b, κ, S]
```

---

### 2. Off-diagonal radicand in the multivariate Wright–Fisher SDE (Eq. 23) for $N \ge 3$

- **Source location**: Section 5, Eq. (23), `md-1.2.tex:421–426` (`arXiv:1303.0217`).
- **Source statement**:
  $$\mathrm{d}Y_\alpha(t) = \frac{1}{2}(\omega_\alpha - \omega Y_\alpha)\,\mathrm{d}t + \sum_{\beta=1}^{N-1} \sqrt{Y_\alpha(\delta_{\alpha\beta} - Y_\beta)}\,\mathrm{d}W_{\alpha\beta}(t), \qquad \alpha = 1, \dots, N - 1.$$
- **Note**: While the multivariate Wright–Fisher diffusion covariance matrix $B^{\mathrm{WF}}_{\alpha\beta}(\mathbf{Y}) = Y_\alpha(\delta_{\alpha\beta} - Y_\beta)$ is symmetric positive definite on the open simplex and positive semidefinite on the closed simplex, writing the SDE dispersion coefficient entrywise as $\sqrt{Y_\alpha(\delta_{\alpha\beta} - Y_\beta)}$ places a strictly negative quantity $-Y_\alpha Y_\beta < 0$ inside the real square root whenever $N \ge 3$ and $\alpha \ne \beta$ on the open simplex. Standard real SDE realizations instead use a matrix square root $b(\mathbf{Y})$ satisfying $b(\mathbf{Y}) b(\mathbf{Y})^\top = B^{\mathrm{WF}}(\mathbf{Y})$, such as the symmetric positive semidefinite square root (`exists_symm_sqrt_wrightFisherCov`) or the $(N - 1) \times N$ multinomial dispersion $b_{\alpha\beta}(\mathbf{Y}) = (\delta_{\alpha\beta} - Y_\alpha)\sqrt{Y_\beta}$ (`wrightFisherCov_eq_reduced_jacobi_mul_transpose`).
- **Formalization & Counterexample**: `Papers/arxiv_1303_0217/WrightFisher.lean` formalizes the Wright–Fisher Fokker–Planck theory directly from the intended covariance matrix `wrightFisherCov`, proves `exists_symm_sqrt_wrightFisherCov`, and records the off-diagonal radicand counterexample `wrightFisher_literal_sqrt_discrepancy` / `wrightFisher_literal_sqrt_counterexample_fin_three` on the open $2$-simplex:

```lean
import Papers.arxiv_1303_0217

open Papers.arxiv_1303_0217 TauCeti.Probability
open scoped Matrix

example :
    let y : {i : Fin 3 // i ≠ 2} → ℝ := fun j ↦ if (j : Fin 3) = 0 then 1 / 2 else 1 / 5
    let α : {i : Fin 3 // i ≠ 2} := ⟨0, by decide⟩
    let β : {i : Fin 3 // i ≠ 2} := ⟨1, by decide⟩
    y ∈ dirichletChartRegion (2 : Fin 3) ∧
      y α * ((if α = β then (1 : ℝ) else 0) - y β) < 0 ∧
      wrightFisherLiteralRoot (2 : Fin 3) y *
        (wrightFisherLiteralRoot (2 : Fin 3) y)ᵀ ≠ wrightFisherCov (2 : Fin 3) y := by
  intro y α β
  obtain ⟨hy, _, _, _⟩ := wrightFisher_literal_sqrt_counterexample_fin_three
  have hdisc := wrightFisher_literal_sqrt_discrepancy hy (α := α) (β := β) (by decide)
  exact ⟨hy, hdisc.1, hdisc.2.2.2.2⟩
```

---

### 3. Upper summation limit in the multivariate Jacobi SDE (Eq. 24)

- **Source location**: Section 5, Eq. (24), `md-1.2.tex:441–448` (`arXiv:1303.0217`).
- **Source statement**:
  $$\mathrm{d}Y_\alpha(t) = a(Y_\alpha - \pi_\alpha)\,\mathrm{d}t + \sqrt{c Y_\alpha}\,\mathrm{d}W_\alpha(t) - \sum_{\beta=1}^{N-1} Y_\alpha \sqrt{c Y_\beta}\,\mathrm{d}W_\beta(t), \qquad \alpha = 1, \dots, N,$$
  with $a < 0$, $c > 0$, $\pi_\alpha > 0$, and $\sum_{\beta=1}^N \pi_\beta = 1$, followed by the claim (lines 450–455) that in the univariate ($N = 2$) case it reduces to $\mathrm{d}Y(t) = \frac{b}{2}(S - Y)\,\mathrm{d}t + \sqrt{\kappa Y(1 - Y)}\,\mathrm{d}W(t)$.
- **Note**: In Gourieroux and Jasiak (*J. Econometrics* 131:475–505, 2006), the centering noise sum runs over $\beta = 1, \dots, N$ (all $N$ coordinates), which ensures $\sum_{\alpha=1}^N \sigma_{\alpha\beta}(\mathbf{Y}) = 0$ for every $\beta \in \{1, \dots, N\}$ when $\sum_{\alpha=1}^N Y_\alpha = 1$. Truncating the sum at $\beta = N - 1$ while letting $\alpha = 1, \dots, N$ leaves the $N$-th column sum equal to $\sqrt{c Y_N} > 0$ on the open simplex (breaking unit-sum conservation $\sum_{\alpha=1}^N \mathrm{d}Y_\alpha = 0$ for every $N \ge 2$) and, for $N = 2$, gives first-coordinate quadratic variation $c Y_1 (1 - Y_1)^2$ rather than the Beta diffusion variance $c Y_1 (1 - Y_1)$ of Eq. (25).
- **Formalization & Counterexample**: `Papers/arxiv_1303_0217/JacobiBeta.lean` defines the full $N$-term dispersion `jacobiDispersion` (proving `jacobiDispersion_col_sum_eq_zero`, `fokkerPlanckOperator_jacobi_eq_zero`, and the $N = 2$ Beta reduction `jacobiChartCov_fin_two_eq_beta`), alongside the truncated-sum counterexamples `jacobi_literal_sum_discrepancy`, `jacobi_literal_chart_discrepancy`, and `jacobi_literal_fin_two_variance_ne`:

```lean
import Papers.arxiv_1303_0217

open Papers.arxiv_1303_0217
open scoped Matrix

example :
    let c : ℝ := 1
    let y₀ : ℝ := 1 / 2
    let Y : Fin 2 → ℝ := ![y₀, 1 - y₀]
    0 < c ∧ 0 < y₀ ∧ y₀ < 1 ∧ (∑ i : Fin 2, Y i = 1) ∧
      ∑ α : Fin 2, jacobiLiteralDispersion (1 : Fin 2) c Y α 1 ≠ 0 ∧
      (jacobiLiteralDispersion (1 : Fin 2) c Y *
        (jacobiLiteralDispersion (1 : Fin 2) c Y)ᵀ) 0 0 ≠ c * y₀ * (1 - y₀) := by
  intro c y₀ Y
  have hc : 0 < c := by norm_num [c]
  have hy0 : 0 < y₀ := by norm_num [y₀]
  have hy1 : y₀ < 1 := by norm_num [y₀]
  have hY_pos : ∀ i : Fin 2, 0 < Y i := fun i ↦ by fin_cases i <;> norm_num [Y, y₀]
  have hsum : ∑ i : Fin 2, Y i = 1 := by simp [Fin.sum_univ_two, Y]
  have hcol := (jacobi_literal_sum_discrepancy (1 : Fin 2) hc hY_pos).2.1
  have hvar := (jacobi_literal_fin_two_variance_ne hc hy0 hy1).2
  exact ⟨hc, hy0, hy1, hsum, hcol, hvar⟩
```

## Source & Attribution

- **Title**: *A stochastic diffusion process for the Dirichlet distribution*
- **Author(s)**: J. Bakosi, J. R. Ristorcelli
- **Copyright**: Copyright © 2013 J. Bakosi, J. R. Ristorcelli (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1303.0217 (`arXiv:1303.0217v2`); International Journal of Stochastic Analysis, 2013
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, analytical derivations, propositions, and theorems of `arXiv:1303.0217` are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Simplex chart & Dirichlet carriers**: The $(N - 1)$-dimensional simplex chart away from an arbitrary eliminated index $i_0 \in \iota$ and the Dirichlet distribution are modeled directly on `TauCeti.Probability.dirichletChart`, `TauCeti.Probability.dirichletChartRegion`, `TauCeti.Probability.dirichletChartPDFReal`, and `TauCeti.Probability.dirichletMeasure`, while univariate Beta laws and densities use Mathlib's `ProbabilityTheory.betaPDFReal` and `ProbabilityTheory.betaMeasure`.
- **Fokker–Planck potential theory**: Gardiner's multivariate stationary Fokker–Planck operator $\mathcal{L}^*_{a, B}$, probability current $J_\alpha$, row-wise diffusion divergence $\nabla \cdot B$, potential force $B(x)^{-1}(2 a(x) - \nabla \cdot B(x))$, and potential-solution stationarity criterion are formalized on general finite index types $\iota$ in `PaperLib.Probability.Diffusion.FokkerPlanckPotential`.
- **Formalized coverage & formalization notes**: Every mathematical definition, analytical derivation, admissibility condition, stationary Fokker–Planck theorem, parameter-correspondence characterization, $N = 3$ specialization, exact Table 1 stationary moment (`StationaryMoments.lean`), and Section 5 comparison with the multivariate Wright–Fisher, multivariate Jacobi, and univariate Pearson/Beta diffusions is proved in Lean 4 (Section 4 also reports Monte-Carlo particle plots in Figures 1–4 and approximate initial sample statistics marked with $\approx$ in Table 1 as empirical numerical illustrations). Three minor statement/notational discrepancies in `md-1.2.tex` are documented with Lean counterexamples in `## Formalization Notes`.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(4)) & Section 6 (Eqs. (26)–(27)) | Dirichlet density $\mathscr{D}(\mathbf{Y}, \boldsymbol{\omega})$ on the convex simplex chart, unit-sum constraint $\sum_{\alpha=1}^N Y_\alpha = 1$, Dirichlet SDE drift $a_\alpha$ and diagonal noise root $b_{\alpha\beta}$, compatibility condition $\frac{b_1}{\kappa_1}(1 - S_1) = \dots = \frac{b_{N-1}}{\kappa_{N-1}}(1 - S_{N-1})$, and boundary diffusion/drift behavior at $Y_\alpha = 0$ and $Y_\alpha = 1$ | `Papers.arxiv_1303_0217.Defs` (`closedSimplexChartRegion`, `convex_closedSimplexChartRegion`, `convex_dirichletChartRegion`, `dirichletChart_unitSum`, `dirichletChartPDFReal_eq_prod_dirichletChart`, `dirichletDiffusionDrift`, `dirichletDiffusionVar`, `dirichletDiffusionCov`, `dirichletDiffusionRoot`, `SatisfiesDirichletCompat`, `dirichletOrderParams`, `dirichletDiffusionVar_eq_zero_of_zero`, `dirichletDiffusionDrift_nonneg_of_zero`, `dirichletDiffusionDrift_pos_of_zero_pos`, `dirichletDiffusionDrift_neg_of_one`) |
| Section 3 (Eqs. (5)–(13)) | Stationary multivariate Fokker–Planck operator and probability current, Gardiner potential condition, symmetry / positive semidefiniteness / positive definiteness / invertibility ($\det B \ne 0$) of $B$, iff characterization of Eqs. (12)–(13), vanishing current and stationary Fokker–Planck solution $\mathcal{L}^*_{a, B}\mathscr{D} = 0$, and non-uniqueness of $(b_\alpha, \kappa_\alpha, S_\alpha)$ for fixed $\boldsymbol{\omega}$ | `PaperLib.Probability.Diffusion.FokkerPlanckPotential` (`fokkerPlanckCurrent`, `fokkerPlanckOperator`, `SatisfiesPotentialCondition`, `fokkerPlanckOperator_eq_zero_of_potentialCondition`), `Papers.arxiv_1303_0217.DirichletSDE` (`dirichletDiffusionCov_isSymm`, `dirichletDiffusionCov_eq_root_mul_transpose`, `posSemidef_dirichletDiffusionCov`, `posDef_dirichletDiffusionCov`, `det_dirichletDiffusionCov_ne_zero`, `satisfiesPotentialCondition_dirichlet_iff`, `fokkerPlanckCurrent_dirichlet_eq_zero`, `fokkerPlanckOperator_dirichlet_eq_zero`, `fokkerPlanckOperator_dirichlet_of_compat`), `Papers.arxiv_1303_0217.Defs` (`dirichletOrderParams_smul_invariant`, `exists_distinct_dirichletDiffusionParams_same_omega`) |
| Section 3 (Eqs. (14)–(19)) & Section 4 (Eqs. (20)–(22), Table 1) | Three-variable ($N = 3$) potential, force, and SDE formulas, strict negativity of distinct-coordinate Dirichlet covariances, unit sum of coordinate means, and Table 1 SDE coefficients $(b_1, b_2) = (\tfrac{1}{10}, \tfrac{3}{2})$, $(S_1, S_2) = (\tfrac{5}{8}, \tfrac{2}{5})$, $(\kappa_1, \kappa_2) = (\tfrac{1}{80}, \tfrac{3}{10})$ with $\boldsymbol{\omega} = (5, 2, 3)$ and exact stationary means, variances, and covariances | `Papers.arxiv_1303_0217.StationaryMoments` (`neg_dirichletPotential_fin_three`, `fokkerPlanckPotentialForce_dirichlet_fin_three`, `fokkerPlanckOperator_dirichlet_fin_three`, `dirichletDiffusion_fin_three_eq`, `sum_integral_eval_dirichletMeasure`, `covariance_eval_dirichletMeasure_neg`, `satisfiesDirichletCompat_tableOne`, `dirichletOrderParams_tableOne_eq`, `fokkerPlanckOperator_dirichlet_tableOne_eq_zero`, `dirichletTableOne_means`, `dirichletTableOne_variances`, `dirichletTableOne_covariances`) |
| Section 5 (Eq. (23)) | Multivariate Wright–Fisher drift and full covariance matrix $B^{\mathrm{WF}}_{\alpha\beta} = Y_\alpha(\delta_{\alpha\beta} - Y_\beta)$, off-diagonal negativity, quadratic-form positive definiteness and symmetric square root, Gardiner potential condition, and stationary Fokker–Planck theorem | `Papers.arxiv_1303_0217.WrightFisher` (`wrightFisherDrift`, `wrightFisherCov`, `wrightFisherCov_offDiag_neg`, `wrightFisherCov_quadraticForm_eq`, `posSemidef_wrightFisherCov`, `posDef_wrightFisherCov`, `exists_symm_sqrt_wrightFisherCov`, `satisfiesPotentialCondition_wrightFisher`, `fokkerPlanckCurrent_wrightFisher_eq_zero`, `fokkerPlanckOperator_wrightFisher_eq_zero`) |
| Section 5 (Eqs. (24)–(25)) | Multivariate Jacobi drift and dispersion matrix, drift and noise unit-sum conservation, equivalence up to positive scale $c > 0$ with Wright–Fisher, stationary Dirichlet Fokker–Planck theorem with $\omega_i = (-2a/c)\pi_i$, and univariate $N = 2$ Pearson/Beta reduction on $(0, 1)$ | `Papers.arxiv_1303_0217.JacobiBeta` (`jacobiDrift`, `jacobiDispersion`, `jacobiCov`, `jacobiOrderParams`, `jacobiDrift_sum_eq_zero`, `jacobiDispersion_col_sum_eq_zero`, `jacobiChartCov_eq_smul_wrightFisherCov`, `wrightFisherCov_eq_reduced_jacobi_mul_transpose`, `fokkerPlanckOperator_jacobi_eq_zero`, `betaDiffusionDrift`, `betaDiffusionVar`, `dirichletDiffusionDrift_fin_two_eq_beta`, `wrightFisherDrift_fin_two_eq_beta`, `jacobiChartDrift_fin_two_eq_beta`, `dirichletChartPDFReal_fin_two_eq_betaPDFReal`, `betaMeasure_eq_map_dirichletMeasure_fin_two`, `betaDiffusion_fokkerPlanck_eq_zero`) |

## Reusable Infrastructure

- `PaperLib.Probability.Diffusion.FokkerPlanckPotential` — multivariate Fokker–Planck probability current (`ProbabilityTheory.fokkerPlanckCurrent`), stationary Fokker–Planck operator (`ProbabilityTheory.fokkerPlanckOperator`), divergence representation $-\nabla \cdot J$, Gardiner's potential force and potential-solution stationarity criterion (`ProbabilityTheory.SatisfiesPotentialCondition`, `ProbabilityTheory.fokkerPlanckOperator_eq_zero_of_potentialCondition`, `ProbabilityTheory.fokkerPlanckOperator_eq_zero_of_exp_neg_potential`), and diagonal diffusion simplifications.
