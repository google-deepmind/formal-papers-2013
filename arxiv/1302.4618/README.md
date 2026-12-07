# Saving Phase: Injectivity and Stability for Phase Retrieval (`arXiv:1302.4618`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below target the compiled source
`stability_acha_2013_10_11_mixon.tex` (`arXiv:1302.4618v3`, submitted
2013-02-19, updated 2013-10-14).

### 1. `3 × 3` Discrete Fractional Fourier Transform Four-Power Conjecture (`§2.2`, L835 & `Conjecture 13`, L838–842)

- **Note**: Line 835 states that applying the HMW test shows $\Phi = [I \; F^{1/2} \; F \; F^{3/2}]$ for the $3 \times 3$ discrete fractional Fourier transform $F^\alpha$ yields injective intensity measurements, motivating Conjecture 13 (L838–842) for every $M \ge 3$. However, every eigenspace projection defining the $3 \times 3$ DFrFT `dfrft3 α` (`dfrft3Proj0`, `dfrft3Proj2`, `dfrft3Proj1`) is invariant under swapping coordinates `1` and `2`, so any ensemble constructed solely from columns of `dfrft3 α` fails to separate $(1, 1, -1)$ from $(1, -1, 1)$.
- **Formal counterexample** ([`DFrFT3.lean`](Papers/arxiv_1302_4618/DFrFT3.lean)):
  - `dfrft3_intensity_eq`: proves `‖⟪(dfrft3 α)_j, (1, 1, -1)⟫‖² = ‖⟪(dfrft3 α)_j, (1, -1, 1)⟫‖²` for every `α : ℝ` and every column `j : Fin 3`.
  - `not_injective_intensityQuotientComplex_dfrft3Ensemble`, `not_passesHMWTest_dfrft3Ensemble`, and `not_isFourPowerInjective_dfrft3`: prove that `dfrft3Ensemble` fails injectivity and the HMW test, giving a counterexample to Conjecture 13 at $M = 3$.

### 2. Self-Localized Finite Frame DFT Inner-Product Index Upper Limit (`§3.1`, L1117–1118)

- **Note**: Line 1104 defines $F = \{f_n\}_{n \in \mathbb{Z}_N}$ (with $M = 2K$ and $N = 2P$ even) as the $(M/2) \times N = K \times (2P)$ submatrix consisting of the first $M/2$ rows of the $N \times N$ DFT matrix. However, lines 1117–1118 write $|\langle f_n, f_{n'} \rangle|^2$ with an $M$-term geometric sum $\sum_{m=0}^{M-1}$ and numerator $\sin^2(M\pi(n - n')/N)$ instead of the $(M/2)$-term sum $\sum_{m=0}^{M/2-1}$ and numerator $\sin^2((M/2)\pi(n - n')/N)$.
- **Formal counterexample** ([`SelfLocalizedFrame.lean`](Papers/arxiv_1302_4618/SelfLocalizedFrame.lean)):
  - `selfLocalized_dft_sum_counterexample`: for $K = 1$, $P = 2$ ($M = 2$, $N = 4$, $n = 1$, $n' = 0$), the true squared inner product is $|\langle f_1, f_0 \rangle|^2 = 1$, whereas both the $M$-term sum and $\sin^2(M\pi(n-n')/N) / \sin^2(\pi(n-n')/N)$ evaluate to $2 \neq 1$.
- **Amended statement** ([`SelfLocalizedFrame.lean`](Papers/arxiv_1302_4618/SelfLocalizedFrame.lean)):
  - `selfLocalized_dft_inner_sq_eq`: for all $K \ge 1$, $P \ge 1$, and $n \neq n'$, proves
    `‖⟪selfLocalizedDFTCol K P n, selfLocalizedDFTCol K P n'⟫_ℂ‖² = sin²(Kπ(n - n')/(2P)) / sin²(π(n - n')/(2P)) ≤ 1 / sin²(π(n - n')/(2P))`, preserving the downstream $1 / \sin^2(\pi(n-n')/N)$ inequality (L1119) and the $\sigma^2 \le 4N/M^2$ strong complement bound (`sq_le_of_isStrongComplementProperty_selfLocalizedFrame`).

### 3. Real Cramér–Rao Bound: Exact Unbiasedness Impossibility on Neighborhoods (`§3.2`, `Theorem 21`, L1331–1339)

- **Note**: Theorem 21 (L1331–1336) and the remark at L1339 assume an estimator $\hat{\theta}(Y)$ that is globally unbiased on $\Omega = \text{realNormalizedParamSet } M$ (with $\theta \in \operatorname{int}(\Omega)$) or on $\{x : \mathbb{R}^M \mid 0 \le \theta_k x_k\}$ (`realSignAlignedSet k θ`), with finite covariance / second moment at $\theta$. Because the noiseless intensity map $\mathcal{A}(t\theta_0) = t^2\mathcal{A}(\theta_0)$ is even in $t$, the expectation $t \mapsto \mathbb{E}_{t\theta_0}[\hat{\theta}(Y)_i]$ of any measurable estimator with a finite second moment at $\theta_0 \neq 0$ extends analytically in $r = t^2 \in \mathbb{C}$ to an even entire function, making exact unbiasedness impossible on any neighborhood of $\theta_0 \neq 0$. Thus, as stated with exact neighborhood unbiasedness, the theorem hypotheses are jointly uninhabited.
- **Formal counterexamples** ([`GaussianScore.lean`](Papers/arxiv_1302_4618/GaussianScore.lean), [`RealCramerRao.lean`](Papers/arxiv_1302_4618/RealCramerRao.lean)):
  - `not_exists_ray_unbiased_of_integrable_sq`: proves via analytic continuation in $r \in \mathbb{C}$ that no measurable real function with finite second moment under a fixed Gaussian density can satisfy $\mathbb{E}_{t^2 \mu_0}[g(Y)] = c t$ ($c \neq 0$) on any nonempty open interval $(a, b)$.
  - `not_exists_unbiased_real_estimator_with_finite_second_moment`, `not_exists_unbiased_real_estimator_on_normalizedSet`, and `not_exists_unbiased_real_estimator_on_signAlignedSet`: prove no measurable estimator with finite second moment at $\theta_0 \neq 0$ can be unbiased on any $U \in \mathcal{N}(\theta_0)$, on `realNormalizedParamSet M`, or on `realSignAlignedSet k θ₀`.
- **Amended statement & non-vacuity** ([`RealCramerRao.lean`](Papers/arxiv_1302_4618/RealCramerRao.lean)):
  - `IsLocallyFirstOrderUnbiasedReal`: replaces exact unbiasedness on a neighborhood with exact expectation at $\theta$ and first-order unbiasedness $\partial_{t_i} \mathbb{E}_{\theta + t e_i}[\hat{\theta}(Y)_j]\big|_{t=0} = \delta_{ij}$ (implied by neighborhood unbiasedness via `isLocallyFirstOrderUnbiasedReal_of_nhds`).
  - `posSemidef_estimatorCovReal_sub_fisherInfoReal_inv_of_locallyFirstOrderUnbiased` and `mse_ge_trace_fisherInfoReal_inv_of_locallyFirstOrderUnbiased`: establish $C(\hat{\theta}) - J(\theta)^{-1} \succeq 0$ and $\operatorname{Tr}[J(\theta)^{-1}] \le \mathbb{E}\|\hat{\theta}(Y) - \theta\|^2$.
  - Non-vacuity witnesses: `exists_affineScoreRealEst_eq_cramer_rao` (attaining $C(\hat{\theta}) = J(\theta)^{-1}$ for every injective $\Phi$ and $\theta \neq 0$) and `exists_bounded_realNormalized_locallyFirstOrderUnbiasedReal` (bounded estimator taking values strictly inside `realNormalizedParamSet 2`).

### 4. Complex Fisher Matrix and Cramér–Rao Bound: Relative Interior, `(2M, 2M)` Score Identity, and Unbiasedness Impossibility (`§3.2`, `Lemma 22`, L1378–1401; `Theorem 23`, L1403–1469)

- **Discrepancies**:
  1. **Empty ambient interior (L1381, L1398, L1407)**: The phase-normalized parameter set $\Omega = \text{complexNormalizedParamSet } M \subseteq \mathbb{R}^{2M}$ requires the imaginary part of the last coordinate to vanish ($\theta_{2M-1} = 0$), so its ambient interior in $\mathbb{R}^{2M}$ is empty (even after excluding $0$); its interior exists only as the relative interior inside the hyperplane $\{\theta \in \mathbb{R}^{2M} \mid \theta_{2M-1} = 0\}$.
  2. **Failure of the $2M \times 2M$ score cross-moment identity (L1434)**: In the proof of Theorem 23, lines 1433–1436 write $I_{2M} = \int_{\mathbb{R}^N} (\hat{\theta}(y) - \theta)(\nabla_\theta \log f(y; \theta))^\mathrm{T} f(y; \theta) \, dy$. Because $\hat{\theta}(y)_{2M-1} = 0$ and $\theta_{2M-1} = 0$ on $\Omega$, the entire $(2M - 1)$-th row of this matrix vanishes, so its $(2M - 1, 2M - 1)$ entry is $0 \neq 1$.
  3. **Exact unbiasedness impossibility (L1406–1408)**: As in the real case, $\mathcal{A}(t z_0) = t^2 \mathcal{A}(z_0)$ is even in $t$, so no measurable estimator with finite second moment at $\theta_0 \in \operatorname{relint}(\Omega)$ can be unbiased on $\operatorname{relint}(\Omega)$ or on $\Omega$.
- **Formal counterexamples** ([`ComplexCramerRao.lean`](Papers/arxiv_1302_4618/ComplexCramerRao.lean)):
  - `interior_complexNormalizedParamSet_eq_empty` and `interior_complexNormalizedParam_nonzero_eq_empty`: prove $\operatorname{int}(\Omega) = \emptyset$ and $\operatorname{int}(\Omega \setminus \{0\}) = \emptyset$ in $\mathbb{R}^{2M}$ for all $M \ge 1$.
  - `complex_score_cross_matrix_last_row_eq_zero` and `complex_score_cross_matrix_ne_one`: prove the last row of `complexScoreCrossMatrix` vanishes identically when `est` and `θ` lie in `complexNormalizedParamSet M`, so `complexScoreCrossMatrix ≠ 1`.
  - `not_exists_unbiased_complex_estimator_with_finite_second_moment` and `not_exists_unbiased_complex_estimator_on_normalizedSet`: prove no measurable estimator with finite second moment at $\theta_0 \in \text{complexParamRelInterior } M$ is unbiased on `complexParamRelInterior M` or `complexNormalizedParamSet M`.
- **Amended statements & non-vacuity** ([`ComplexCramerRao.lean`](Papers/arxiv_1302_4618/ComplexCramerRao.lean), [`ComplexCramerRaoWitnesses.lean`](Papers/arxiv_1302_4618/ComplexCramerRaoWitnesses.lean)):
  - `interior_preimage_complexNormalizedParamSet_eq`: identifies the topological interior of $\Omega$ inside $\{\theta \mid \theta_{2M-1} = 0\}$ with `complexParamRelInterior M`.
  - `posDef_reducedFisherInfoComplex`: proves $\widetilde{J}(\theta) \succ 0$ on `complexParamRelInterior M` whenever $\mathcal{A}$ is injective.
  - `complex_score_cross_reduced_eq_one`: proves the $(2M - 1) \times (2M - 1)$ top-left block of `complexScoreCrossMatrix` equals $I_{2M-1}$ under first-order local unbiasedness.
  - `IsLocallyFirstOrderUnbiasedComplex`, `complex_cramer_rao_phase_retrieval_of_locallyFirstOrderUnbiased`, and `mse_ge_trace_reducedFisherInfoComplex_inv_of_locallyFirstOrderUnbiased`: establish the reduced covariance and trace-MSE bounds, witnessed non-vacuously by `exists_affineScoreComplexEst_eq_cramer_rao` (and on `balanFourFrame2D` by `exists_balanFourFrame2D_affineScoreComplexEst`) and by the bounded `complexParamRelInterior 2`-valued estimator in `exists_bounded_complexNormalized_locallyFirstOrderUnbiasedComplex`.

### Minor Typographical Note (`§3.1`, L1246)

- Line 1246 prints the cited Davidson–Szarek operator-norm tail probability exponent as $-\varepsilon(\sqrt{N}^2 + \sqrt{M})^2 / 2$ (squaring $\sqrt{N}$ inside the sum and omitting the square on $\varepsilon$); [`StabilityCurves.lean`](Papers/arxiv_1302_4618/StabilityCurves.lean) formalizes the standard Davidson–Szarek tail $\exp(-(\delta(\sqrt{N} + \sqrt{M}))^2 / 2)$ (`measureReal_norm_analysisContinuousMap_matrixCols_gt_le`).

## Source & Attribution

- **Title**: *Saving phase: Injectivity and stability for phase retrieval*
- **Author(s)**: Afonso S. Bandeira, Jameson Cahill, Dustin G. Mixon, Aaron A. Nelson
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1302.4618 (`arXiv:1302.4618v3`); arXiv math.FA (2013), submitted 2013-02-19, updated 2013-10-14
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable compiled definitions, propositions, lemmas, theorems,
algorithms, and conjectures in `stability_acha_2013_10_11_mixon.tex`
(`arXiv:1302.4618`), isolated inside `namespace Papers.arxiv_1302_4618` and proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and
zero external megatheorems.

Notes on scope:
- External background results referenced solely in prose context (such as the
  Heinosaari–Mazzarella–Wolf `4M - 2α(M-1) - O(1)` differential-topology lower bound or
  Bodmann–Hammen's `4M - 4` Vandermonde construction) are outside the target paper's own proofs,
  whereas the paper's own `N^*(2) = 4`, `N^*(3) = 8`, `N^*_ℝ(M) = 2M - 1`, `3M - 2` unitary
  column pruning, HMW test (`Algorithm 1`), and `4M - 4` conjecture proofs for `M = 2, 3` are
  formalized in full.
- `Figure 1` (Section 3.1) is a numerical illustration plot whose
  `.eps` assets are absent from the arXiv source archive; the underlying closed-form stability
  curves `randomStabilityCurveA`, `randomStabilityCurveB`, their inequality `a(R, M) ≤ b(R)`,
  asymptotic limit `a(R, M) → b(R)`, and probabilistic worst-case stability bounds are all proved
  in `StabilityCurves.lean`.
- Four statement discrepancies discovered during formalization (together with compiling Lean
  counterexamples and sharp amended formulations) are documented upfront in
  `## Formalization Notes`, and Section 3.1 line 1246 contains a minor prose typographical slip
  in the cited Davidson–Szarek tail exponent (`-ε(√N² + √M)² / 2`), where
  `StabilityCurves.lean` formalizes the exact Davidson–Szarek tail `exp(-(δ(√N + √M))² / 2)`.

## Module-to-Section Mapping

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_1302_4618/Basic.lean) | §1.1, §2.1–2.2, §3.1 | Quotient carriers `RealPhaseQuotient`, `ComplexPhaseQuotient`, `ComplexSignQuotient`, `ComplexRealRayQuotient`; metric on `ℝ^M / {±1}`; `intensityMap`, `sqrtIntensityMap`, `sqInnerQuotient`; `IsComplementProperty`, `IsFullSpark`; `realImagStack`, `HermitianMat`, `superAnalysisOp` |
| [`Injectivity.lean`](Papers/arxiv_1302_4618/Injectivity.lean) | §2.1 | `injective_intensityQuotientReal_iff_isComplementProperty`, `isComplementProperty_real_iff_span_rankOne`, `injective_intensityQuotientReal_iff_isFullSpark`, `frameMatrix` bridges to `Matrix.IsFullSpark`/`Matrix.InGeneralLinearPosition`, `injective_intensityQuotientComplex_tfae`, `injective_intensityQuotientComplex_iff_phaseOnly`, `isComplementProperty_of_injective_intensityQuotientComplex`, `realThreeFrame2D` counterexample |
| [`RankNullity4M4.lean`](Papers/arxiv_1302_4618/RankNullity4M4.lean) | §2.2 | `not_injective_intensityQuotientComplex_iff_exists_rank_one_or_two`, `rank_le_two_iff_forall_submatrix_three_det_eq_zero`, `IsNonemptyZariskiOpen`, real full-spark genericity (`measure_not_isFullSpark_real_eq_zero`, `isGeneric_isFullSpark_and_injective_real`), `Conjecture4M4At` (`M = 2, 3`), `smallestInjectiveCount_two` (`4`), `smallestInjectiveCount_three` (`8`), `smallestInjectiveCountReal_eq` (`2M - 1`), `PassesHMWTest`, `injective_intensityQuotientComplex_iff_passesHMWTest`, `cahillFrame3x8`, `injective_of_unitary_drop_last_cols`, `smallestInjectiveCount_le_of_unitary_triple` |
| [`DFrFT3.lean`](Papers/arxiv_1302_4618/DFrFT3.lean) | §2.2 (L802–845) | `dfrft3` (`3 × 3` DFrFT), unitary group laws (`dfrft3_zero`, `dfrft3_add`, `dfrft3_mem_unitaryGroup`), `dfrft3_intensity_eq`, `not_injective_intensityQuotientComplex_dfrft3Ensemble`, `not_passesHMWTest_dfrft3Ensemble`, `not_isFourPowerInjective_dfrft3` |
| [`WorstCaseStability.lean`](Papers/arxiv_1302_4618/WorstCaseStability.lean) | §3.1 (L848–1103) | `IsWorstCaseStable`, `isWorstCaseStable_smul_iff`, `IsBilipschitzPhase`, `isClosed_range_of_isBilipschitzPhase`, `isWorstCaseStable_of_isBilipschitzPhase`, `not_holder_intensityQuotientReal`, `isLeast_upperLipschitz_sqrtIntensityQuotientReal`, `IsStrongComplementProperty`, `lowerLipschitzSqrtIntensity_bounds`, `isWorstCaseStable_sqrtIntensityQuotientReal_of_isStrongComplementProperty` |
| [`SelfLocalizedFrame.lean`](Papers/arxiv_1302_4618/SelfLocalizedFrame.lean) | §3.1 (L1104–1135) | `selfLocalizedFrame`, `norm_selfLocalizedFrame`, `sq_le_of_isStrongComplementProperty_selfLocalizedFrame` (`σ² ≤ 4N / M²`), `selfLocalized_dft_sum_counterexample`, `selfLocalized_dft_inner_sq_eq` |
| [`GaussianWishartTail.lean`](Papers/arxiv_1302_4618/GaussianWishartTail.lean) | §3.1 (L1139–1148) | `measureReal_minEigenvalue_le_nonsingularWishartMeasure_le_gamma`, `measureReal_minEigenvalue_le_div_sq_nonsingularWishartMeasure` (Householder–Gamma Chen–Dongarra Wishart lower-tail bound) |
| [`GaussianSCP.lean`](Papers/arxiv_1302_4618/GaussianSCP.lean) | §3.1 (L1139–1244) | `matrixCols`, `indepFun_submatrix_cols_stdGaussianMatrix`, `measureReal_minEigenvalue_gramSym_stdGaussianMatrix_le`, `gaussianSCPConst`, `measureReal_isStrongComplementProperty_stdGaussianMatrix_ge` |
| [`StabilityCurves.lean`](Papers/arxiv_1302_4618/StabilityCurves.lean) | §3.1 (L1246–1281) | `randomStabilityCurveA`, `randomStabilityCurveB`, `randomStabilityCurveA_le_randomStabilityCurveB`, `tendsto_randomStabilityCurveA`, `measureReal_norm_analysisContinuousMap_matrixCols_gt_le`, `measureReal_isWorstCaseStable_curveA_stdGaussianMatrix_ge`, `measureReal_isWorstCaseStable_curveB_stdGaussianMatrix_ge` |
| [`GaussianScore.lean`](Papers/arxiv_1302_4618/GaussianScore.lean) | §3.2 & Appendix | `gaussianIntensityPdf`, `realIntensityPdf`, `complexIntensityPdf`, finite first/second moments, `fisherInfoReal_eq_four_div_sq_mul`, `fisherInfoComplex_eq_four_div_sq_mul`, `hasDerivAt_integral_gaussianIntensityPdf` (Appendix Lemma), `not_exists_ray_unbiased_of_integrable_sq` |
| [`RealCramerRao.lean`](Papers/arxiv_1302_4618/RealCramerRao.lean) | §3.2 (L1319–1354) | `posDef_fisherInfoReal_iff_injective`, `cramerRao_core`, `mem_interior_realNormalizedParamSet_iff`, `not_exists_unbiased_real_estimator_with_finite_second_moment`, `not_exists_unbiased_real_estimator_on_normalizedSet`, `not_exists_unbiased_real_estimator_on_signAlignedSet`, `IsLocallyFirstOrderUnbiasedReal`, `posSemidef_estimatorCovReal_sub_fisherInfoReal_inv_of_locallyFirstOrderUnbiased`, `mse_ge_trace_fisherInfoReal_inv_of_locallyFirstOrderUnbiased`, `exists_affineScoreRealEst_eq_cramer_rao`, `exists_bounded_realNormalized_locallyFirstOrderUnbiasedReal` |
| [`ComplexCramerRao.lean`](Papers/arxiv_1302_4618/ComplexCramerRao.lean) | §3.2 (L1355–1469) | `interior_complexNormalizedParamSet_eq_empty`, `complexParamRelInterior`, `interior_preimage_complexNormalizedParamSet_eq`, `posDef_reducedFisherInfoComplex`, `complex_score_cross_matrix_last_row_eq_zero`, `complex_score_cross_matrix_ne_one`, `complex_score_cross_reduced_eq_one`, `not_exists_unbiased_complex_estimator_with_finite_second_moment`, `not_exists_unbiased_complex_estimator_on_normalizedSet`, `IsLocallyFirstOrderUnbiasedComplex`, `complex_cramer_rao_phase_retrieval_of_locallyFirstOrderUnbiased`, `mse_ge_trace_reducedFisherInfoComplex_inv_of_locallyFirstOrderUnbiased` |
| [`ComplexCramerRaoWitnesses.lean`](Papers/arxiv_1302_4618/ComplexCramerRaoWitnesses.lean) | §3.2 (L1403–1469) | `affineScoreComplexEst`, `exists_affineScoreComplexEst_eq_cramer_rao`, `exists_balanFourFrame2D_affineScoreComplexEst`, `exists_bounded_complexNormalized_locallyFirstOrderUnbiasedComplex` |
