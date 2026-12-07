# Managing Interference Correlation Through Random Medium Access (`arXiv:1304.1851v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source of Yi Zhong, Wenyi Zhang, and Martin Haenggi, *Managing Interference Correlation Through Random Medium Access* (`arXiv:1304.1851v2`, `paper.tex`), together with their formal counterexamples and amended statements in `namespace Papers.arxiv_1304_1851`.

---

### 1. Thermal-Noise Factor in Bounded-Path-Loss Variance (Section III-E, Eq. 30)

- **Source location**: `arXiv:1304.1851v2`, Section III-E, Eq. (30) (`paper.tex` lines 669–675).
- **Printed statement**: Under the bounded path-loss model $l(r) = \kappa (r^\alpha + \varepsilon)^{-1}$ ($\varepsilon > 0$), Eq. (29) (`paper.tex` lines 663–666) gives the mean local delay
  $$D_\varepsilon(N) = N \exp\left(\frac{(r_0^\alpha + \varepsilon)\theta W N_0}{N} + \frac{\lambda c_d (r_0^\alpha + \varepsilon)\theta C(\delta)}{(N\varepsilon + (N - 1)\theta(r_0^\alpha + \varepsilon))^{1 - \delta} N^\delta}\right),$$
  whereas Eq. (30) prints the variance $V_\varepsilon(N)$ with $2\theta r_0^\alpha W N_0 / N$ in the first exponential term instead of $2\theta (r_0^\alpha + \varepsilon) W N_0 / N$:
  $$V_{\varepsilon,\mathrm{printed}}(N) = N(N+1)\exp\left(\frac{2\theta r_0^\alpha W N_0}{N} + \cdots\right) - D_\varepsilon(N) - D_\varepsilon^2(N).$$
- **Details**: Under $l(r) = \kappa(r^\alpha + \varepsilon)^{-1}$, the desired signal power is $h_{k,x_0} l(r_0) = h_{k,x_0}\kappa(r_0^\alpha + \varepsilon)^{-1}$, so the SINR threshold event $h_{k,x_0}(r_0^\alpha + \varepsilon)^{-1} > \theta((W/N)N_0 + I_k)$ carries the factor $(r_0^\alpha + \varepsilon)$ in the thermal-noise exponent of $\mathbb{P}^{x_0}(\mathcal{C}_\Phi) = \exp(-\theta(r_0^\alpha + \varepsilon) W N_0 / N)\prod_{x \in \Phi \setminus \{x_0\}} (\cdots)$, as used in Eq. (29). Squaring $1/\mathbb{P}^{x_0}(\mathcal{C}_\Phi)$ in $\mathbb{E}^{x_0}_\Phi[(\mathbb{P}^{x_0}(\mathcal{C}_\Phi))^{-2}]$ therefore produces $\exp(2\theta(r_0^\alpha + \varepsilon) W N_0 / N)$. Whenever $\varepsilon, \theta, W, N_0 > 0$, $r_0^\alpha < r_0^\alpha + \varepsilon$ makes $V_{\varepsilon,\mathrm{printed}}(N) < V_\varepsilon(N)$ strictly.
- **Formalization**:
  - Counterexamples: `printedEq20BoundedFhmaVariance`, `counterexample_boundedFhmaDelayVariance_eq20`, `counterexample_boundedFhmaDelayVariance_eq20_witness`, and `counterexample_boundedFhmaDelayVariance_measure_ne_printed` in [`Papers/arxiv_1304_1851/HeavyTailBounded.lean`](Papers/arxiv_1304_1851/HeavyTailBounded.lean).
  - Amended definition and proof: `boundedFhmaDelayVariance` in [`Papers/arxiv_1304_1851/Defs.lean`](Papers/arxiv_1304_1851/Defs.lean) and `boundedFhma_local_delay_variance` in [`Papers/arxiv_1304_1851/HeavyTailBounded.lean`](Papers/arxiv_1304_1851/HeavyTailBounded.lean).

---

### 2. Transposed Lambert-$W$ and Exponential in Noise-Limited ALOHA Threshold Optimization (Section V-B, Eq. 47)

- **Source location**: `arXiv:1304.1851v2`, Section V-B, Theorem 8, Eq. (47) (`paper.tex` lines 878–882, line 881).
- **Printed statement**: In the noise-limited regime ($A = 0$, $B = \theta r_0^\alpha W N_0 > 0$) for ALOHA, the optimal SINR threshold minimizing $\widetilde{D}(p)/\log_2(1 + \theta)$ is printed as
  $$\theta_{\mathrm{opt}} = W_0\left(\exp\left(\frac{1}{r_0^\alpha W N_0}\right)\right) - 1,$$
  where $W_0$ is the principal branch of the Lambert $W$ function.
- **Details**: Differentiating $\exp(c\,\theta) / \ln(1 + \theta)$ ($c = r_0^\alpha W N_0 > 0$) with respect to $\theta > 0$ yields the stationarity condition $c(1 + \theta)\ln(1 + \theta) = 1$, i.e., $\ln(1 + \theta) e^{\ln(1 + \theta)} = 1 / c$. Solving via the principal Lambert $W$ branch gives $\ln(1 + \theta) = W_0(1 / c)$, hence $\theta_{\mathrm{opt}} = \exp(W_0(1 / (r_0^\alpha W N_0))) - 1$. In the printed formula $W_0$ and $\exp$ are transposed; for instance, when $r_0 = W = N_0 = 1$, $W_0(e^1) - 1 = 1 - 1 = 0$ (where the spectral efficiency $\log_2(1 + \theta)$ vanishes), whereas the true minimizer is $\exp(W_0(1)) - 1 \approx 0.7632 > 0$.
- **Formalization**:
  - Counterexample: `counterexample_aloha_opt_threshold_eq31` in [`Papers/arxiv_1304_1851/Optimization.lean`](Papers/arxiv_1304_1851/Optimization.lean).
  - Repaired proof: `thm_aloha_opt_threshold_noise_limited` in [`Papers/arxiv_1304_1851/Optimization.lean`](Papers/arxiv_1304_1851/Optimization.lean).

## Source & Attribution

- **Title**: *Managing Interference Correlation Through Random Medium Access*
- **Author(s)**: Yi Zhong, Wenyi Zhang, Martin Haenggi
- **Copyright**: Copyright © 2013 Yi Zhong, Wenyi Zhang, Martin Haenggi (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1304.1851 (`arXiv:1304.1851v2`); DOI: https://doi.org/10.1109/TWC.2013.122313.131613; arXiv cs.NI (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers every mathematical definition, construction, intermediate identity, lemma, proposition, theorem, and corollary in `arXiv:1304.1851v2` (Sections I–VI), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms. All paper-specific declarations live inside `namespace Papers.arxiv_1304_1851`, built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib.Probability.StochasticGeometry.GeneratingFunctional`.

Numerical simulation plots in Figures 1–6 (drawn from the closed-form formulas proved in Theorems 1–8) are visual illustrations of the proved analytical expressions rather than separate mathematical claims.

## Module Map

- [`Papers/arxiv_1304_1851/Defs.lean`](Papers/arxiv_1304_1851/Defs.lean) — System model parameters (`δ = d / α`, `c_d`, `C(δ) = 1 / sinc(δ)`, `A`, `B`), Palm point process `palmPoissonConfigMeasure` on `EuclideanSpace ℝ (Fin d)`, Slivnyak translation/removal `map_erasePt_palmPoissonConfigMeasure`, single-slot conditional success probabilities (`fhmaCondSuccessProb`, `alohaCondSuccessProb`, `boundedFhmaCondSuccessProb`), and closed-form mean/variance expressions `D(N)`, `V(N)`, `D̃(p)`, `Ṽ(p)`, `D_ε(N)`, `V_ε(N)`.
- [`Papers/arxiv_1304_1851/SlotChannel.lean`](Papers/arxiv_1304_1851/SlotChannel.lean) — Explicit Rayleigh fading (`exp(1)`), i.i.d. sub-band selection (`Fin N`), and ALOHA transmission-gate (`Bernoulli(p)`) slot probability space on finite interferer configurations, deriving Eqs. (1)–(4), (6), (15), and the bounded-path-loss capture bridge (`boundedFhmaFiniteSlotMeasure_real_capture`, `toReal_boundedFhmaCondSuccessProb_configOfFinset`).
- [`Papers/arxiv_1304_1851/SlotChannelInfinite.lean`](Papers/arxiv_1304_1851/SlotChannelInfinite.lean) — Countable infinite-product Rayleigh-MAC slot laws (`fhmaSlotMeasure`, `alohaSlotMeasure`) on arbitrary locally finite `PointConfig` realizations (`ω.erasePt x₀`), exact agreement with `fhmaCondSuccessProb`, `boundedFhmaCondSuccessProb`, and `alohaCondSuccessProb`, almost-sure Palm PPP interference summability (`ae_summable_norm_neg_rpow_palmPoissonConfigMeasure`), almost-sure `{θ < SINR}` bridges (`fhmaSlotMeasure_real_sinr_gt_ae_palm`, `boundedFhmaSlotMeasure_real_sinr_gt_ae_palm`, `alohaSlotMeasure_real_sinr_gt_ae_palm`), and direct two-stage mixture identifications with `fhmaLocalDelayMeasure`, `alohaLocalDelayMeasure`, and `boundedFhmaLocalDelayMeasure` (`*_eq_slotCapture_mixture`, `*_eq_sinr_mixture`).
- [`Papers/arxiv_1304_1851/DtsRadial.lean`](Papers/arxiv_1304_1851/DtsRadial.lean) — Geometric delay-till-success (`dtsMeasure`) and `N`-fold convolution (`dtsSumMeasure`) probability measures (`fhmaLocalDelayMeasure`, `alohaLocalDelayMeasure`, `boundedFhmaLocalDelayMeasure`), first and second moment identities, and Euclidean radial power-law integrals on `ℝ^d`.
- [`Papers/arxiv_1304_1851/MeanVariance.lean`](Papers/arxiv_1304_1851/MeanVariance.lean) — Section III-A through III-C: FHMA mean local delay (Theorem 1: `fhma_mean_local_delay`, `fhma_mean_local_delay_one_eq_top`, Eq. 5), large-`N` expansion `D(N) = N + A + B + O(1 / N)` (`fhmaMeanDelay_asymptotic`, Eq. 10), static-allocation divergence (`static_fhma_mean_local_delay_eq_top`, `static_fhma_packet_mean_local_delay_eq_top`), FHMA variance (Theorem 2: `fhma_local_delay_variance`, Eq. 11), ALOHA mean and variance (Theorem 3: `aloha_mean_local_delay`, `aloha_mean_local_delay_one_eq_top`, Eq. 14; Theorem 4: `aloha_local_delay_variance`, Eq. 17), noiseless mean coincidence (`alohaMeanDelay_one_div_eq_fhmaMeanDelay`), strict variance dominance (`fhmaDelayVariance_lt_alohaDelayVariance_one_div`), and Proposition 1 scaling (`fhmaDelayVariance_asymptotic`, `fhmaDelayVariance_isTheta_one`, `alohaDelayVariance_one_div_isTheta_sq`, Eqs. 20–21).
- [`Papers/arxiv_1304_1851/HeavyTailBounded.lean`](Papers/arxiv_1304_1851/HeavyTailBounded.lean) — Sections III-D and III-E: Palm ball void probability, nearest-interferer distance CDF, heavy-tail CCDF lower bound at `N = 1` (Eqs. 25–27), direct layer-cake tail-integral divergence (Eq. 28), bounded path loss `l_ε(r) = κ (r^α + ε)^{-1}` mean `D_ε(N)` (`boundedFhma_mean_local_delay`, Eq. 29) and repaired variance `V_ε(N)` (`boundedFhma_local_delay_variance`, Eq. 30) for all `N ≥ 1`, counterexamples to printed Eq. (30) (`counterexample_boundedFhmaDelayVariance_eq20`, `counterexample_boundedFhmaDelayVariance_measure_ne_printed`), `ε → 0⁺` convergence (`N ≥ 2`) and divergence (`N = 1`), and small-`ε` asymptotic equivalence (Eq. 31).
- [`Papers/arxiv_1304_1851/Optimization.lean`](Papers/arxiv_1304_1851/Optimization.lean) — Sections IV, V, and VI-B: Optimal number of FHMA sub-bands `N_opt ∈ [⌊t₀⌋, ⌈t₀⌉ + 2]` (Theorem 5: `thm_fhma_opt_subbands_bounds_cont`, `thm_fhma_opt_subbands_bounds`, Eq. 32) and exact condition on `λ` for `N_opt = 2` (Corollary 1: `cor_fhma_opt_subbands_eq_two`, Eq. 38), optimal ALOHA transmit probability `p_opt ∈ (1 / (A + 2), 1 / A)` (Theorem 6: `thm_aloha_opt_prob_bounds`, Eq. 39), optimal SINR threshold `θ_opt` in FHMA (Theorem 7: `thm_fhma_opt_threshold_noise_limited`, Eq. 40, and `thm_fhma_opt_threshold_interference_limited`, Eq. 41), optimal SINR threshold `θ_opt` in ALOHA (Theorem 8: `thm_aloha_opt_threshold_noise_limited`, repaired Eq. 47, and `thm_aloha_opt_threshold_interference_limited`, Eq. 48) with counterexample to printed Eq. (47) (`counterexample_aloha_opt_threshold_eq31`), and Cantelli upper-tail delay bounds (`cantelli_local_delay_tail_bound`, `fhmaLocalDelayMeasure_tail_bound`, `fhmaLocalDelayMeasure_tail_bound_gt`, `alohaLocalDelayMeasure_tail_bound`, `alohaLocalDelayMeasure_tail_bound_gt`, Eq. 49).
- `## Formalization Notes` — Documentation and formal counterexamples for two typographical discrepancies in `arXiv:1304.1851v2`.
