# Formalization of `arXiv:1307.3384v1` (Yutaka Shikano, 2013)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, module system) formalization of Yutaka Shikano, *"From Discrete Time Quantum Walk to Continuous Time Quantum Walk in Limit Distribution"* (`arXiv:1307.3384v1`, `shikano3.tex`). All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axioms.

## Source & Attribution

- **Title**: *From Discrete Time Quantum Walk to Continuous Time Quantum Walk in Limit Distribution*
- **Author(s)**: Yutaka Shikano
- **Copyright**: Copyright © 2013 Yutaka Shikano (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1307.3384 (`arXiv:1307.3384v1`); DOI: https://doi.org/10.1166/jctn.2013.3097; J. Comput. Theor. Nanosci. 10, 1558-1570 (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and their documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes every mathematical definition, proposition, lemma, theorem, and corollary in Sections 2–5 and Appendix A of `shikano3.tex` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℂ (Fin 2)`, `lp (fun _ : ℤ => CoinState) 2`, `Matrix.unitaryGroup (Fin 2) ℂ`, `MeasureTheory.charFun`, `MeasureTheory.TendstoInDistribution`, `TauCeti.Probability.arcsineMeasure`, `Real.besselJ`, `Real.besselI`, and Lyapunov/Lindeberg–Feller CLT). Sections 1 and 6 and Figure 4 (`conventionalspace1000.eps`) consist of introductory/concluding commentary and numerical simulation plots; Figures 1–3 (`rwdtqw.eps`, `dtqwuni.eps`, `dynamics.eps`) are captured through `dtqwStepHom` and the explicit 3-step Hadamard calculation `hadamard_step_three_probs`, and Figure 5 (`dtqw.eps`) diagrams the continuum-limit relationships established across Sections 4–5.
- **Statement Discrepancies**: Six mathematical statement discrepancies in the source text are paired with compiling standard-axiom counterexamples and sharp repaired theorems; see [Formalization Notes](#formalization-notes).

## Module Map

All declarations live in `namespace Papers.arxiv_1307_3384` and are re-exported by [`Papers/arxiv_1307_3384.lean`](Papers/arxiv_1307_3384/).

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [`WalkDefs.lean`](Papers/arxiv_1307_3384/WalkDefs.lean) | §2 (Equations (1)–(2), (4), Fig. 3) | `CoinState`, `WalkState`, `coinOp`, `shiftOp`, `dtqwStep`, `dtqwStateHom`, `dtqwRealMeasure`, `hadamardCoin`, `hadamard_step_three_probs`, `walkFourier`, `dtqwFourierStep`, `charFun_dtqwRealMeasureHom` |
| [`KonnoDensity.lean`](Papers/arxiv_1307_3384/KonnoDensity.lean) | §3 (Theorem 3.1, Equations (8)–(9)) | `konnoBias`, `konnoCoinBias`, `abs_konnoCoinBias_le_inv`, `konnoDensityReal`, `konnoMeasure`, `isProbabilityMeasure_konnoMeasure`, `charFun_konnoMeasure_eq_circle_integral` |
| [`KonnoLimit.lean`](Papers/arxiv_1307_3384/KonnoLimit.lean) | §3 (Theorem 3.1, Equation (7)) | `konnoDetHalf`, `konnoPhaseShift`, `konnoEigval`, `konnoProj`, `dtqwFourierStep_pow_eq`, `hasDerivAt_konnoEigval`, `tendsto_charFun_dtqwRealMeasure_div`, `konno_weak_limit`, `konno_tendstoInDistribution` |
| [`DiracLimit.lean`](Papers/arxiv_1307_3384/DiracLimit.lean) | §4 (Equations (24)–(29)) | `pauliX`, `pauliZ`, `diracCoin`, `diracQ`, `diracP`, `diracStepField`, `dtqwStepHom_diracCoin_lattice`, `tendsto_diracStepField_sub_div`, `tendsto_diracFourierStep_pow`, `dirac_planeWave_pde`, `dirac_missing_i_counterexample` |
| [`ContinuousWalk.lean`](Papers/arxiv_1307_3384/ContinuousWalk.lean) | §5.1 (Theorem 5.1, Equations (30)–(33)) | `ctqwAmp`, `ctqwAmp_pde`, `ctqwFourier`, `ctqwRealMeasure`, `symmetricArcsineMeasure`, `symmetricArcsineMeasure_eq_withDensity`, `cdf_symmetricArcsineMeasure`, `charFun_symmetricArcsineMeasure`, `ctqw_weak_limit`, `ctqw_arcsine_cdf_typo_counterexample` |
| [`LazyRandomWalk.lean`](Papers/arxiv_1307_3384/LazyRandomWalk.lean) | §5.2 (Equations (38)–(46)) | `lazyRWProb`, `IsLazyRWLaw`, `exists_lazyRW_space`, `lazyRWRealMeasure`, `ctrwProb`, `ctrwProb_ode`, `lazyRWProb_tendsto_ctrwProb`, `lazyRW_central_limit`, `lazyRW_crossover_normal`, `lazyRW_crossover_bessel`, `lazyRW_crossover_localized` |
| [`FtdQuantumWalk.lean`](Papers/arxiv_1307_3384/FtdQuantumWalk.lean) | §5.3 (Equation (50), Lemma 5.2, Theorem 5.3) | `ftdCoin`, `ftdFlipMatrix`, `ftdAngle`, `ftdEigvalPlus`/`Minus`, `ftdProjPlus`/`Minus`, `ftdApproxState`, `ftdApproxState_pde`, `ftd_dtoC_state_asymp`, `ftd_dtoC_printed_ic_counterexample`, `kamakuraKernel`, `ftd_kamakura_asymp` |
| [`FtdBiasedArcsine.lean`](Papers/arxiv_1307_3384/FtdBiasedArcsine.lean) | §5.3 (Theorem 5.4, Equations (63)–(64)) | `ftdArcsineBias`, `ftdCoinArcsineBias`, `abs_ftdCoinArcsineBias_le_one`, `biasedArcsineDensityReal`, `biasedArcsineMeasure`, `isProbabilityMeasure_biasedArcsineMeasure`, `biasedArcsineMeasure_eq_withDensity`, `charFun_biasedArcsineMeasure` |
| [`FtdWeakLimit.lean`](Papers/arxiv_1307_3384/FtdWeakLimit.lean) | §5.3 (Theorem 5.4) | `tendsto_charFun_ftdCoin_scaled`, `ftd_coqcd_scaled_weak_limit`, `ftd_coqcd_weak_limit`, `ftd_coqcd_tendstoInDistribution` |
| [`FtdCrossover.lean`](Papers/arxiv_1307_3384/FtdCrossover.lean) | §5.3 (Corollary 5.5, Equations (71)–(73)) | `ftdCrossoverSeq`, `ftd_dq_to_cq_alpha_zero`, `ftd_dq_to_cq_alpha_between`, `ftd_dq_to_cq_alpha_one`, `ftdOddLimitMeasure`, `ftd_dq_to_cq_alpha_gt_one_odd_zero`, `ftd_dq_to_cq_alpha_gt_one_even`, `ftd_dq_to_cq_alpha_gt_one_odd`, `ftd_dq_to_cq_alpha_gt_one_counterexample`, `ftd_dq_to_cq_crossover` |
| [`AppendixStochastic.lean`](Papers/arxiv_1307_3384/AppendixStochastic.lean) | Appendix A (Definitions A.1–A.3, Theorem A.1, Corollary A.2) | `IsOneDimRWLaw`, `rwSum`, `exists_oneDimRW_space`, `tendstoInMeasure_implies_tendstoInDistribution`, `weakConvergence_not_implies_tendstoInMeasure`, `bernoulli_central_limit`, `rwSum_centered_div_sqrt_tendstoInDistribution`, `rwSum_unbiased_div_sqrt_tendstoInDistribution`, `not_tendstoInDistribution_rwSum_div_sqrt_of_ne_half` |

## Formalization Notes

Six mathematical statement discrepancies were identified while formalizing Yutaka Shikano, *"From Discrete Time Quantum Walk to Continuous Time Quantum Walk in Limit Distribution"*, `arXiv:1307.3384v1` (`shikano3.tex`). Each item below is backed by both a compiling counterexample theorem and a sharp repaired theorem in `namespace Papers.arxiv_1307_3384`, proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical mathematical carriers satisfying all standing hypotheses of the paper.

### 1. Missing `i` Factor on `σ_z ∂_x` in the Dirac Continuum Limit (Section 4)

- **Source location**: Section 4, Equations (28) and (29) (`shikano3.tex:448-456`, `arXiv:1307.3384v1`).
- **Printed statement**: Equations (28) and (29) write the generator of the continuum evolution as `-i (σ_x + σ_z ∂_x)` rather than `-i σ_x + σ_z ∂_x = -i (σ_x + i σ_z ∂_x)`.
- **Why it disagrees**: Expanding `Q(ε) Ψ(x - ε) + P(ε) Ψ(x + ε)` from Equations (25)–(27) (`shikano3.tex:435-445`) yields
  $$\varepsilon^{-1}(Q(\varepsilon)\Psi(x-\varepsilon) + P(\varepsilon)\Psi(x+\varepsilon) - \Psi(x)) \to (-i\sigma_x + \sigma_z \partial_x)\Psi(x).$$
  On plane waves `e^{ikx}` (`k ≠ 0`), `∂_x` contributes `i k`, so the true Fourier generator `-i σ_x + i k σ_z` is skew-Hermitian and generates a unitary propagator `exp(t(-i σ_x + i k σ_z)) ∈ U(2)`. By contrast, `-i(σ_x + σ_z ∂_x)` evaluates on `e^{ikx}` to `-i σ_x + k σ_z`, which has non-zero Hermitian part `k σ_z` and yields a non-unitary exponential whenever `k ≠ 0`.
- **Formalization**:
  - Counterexample (`Papers.arxiv_1307_3384.dirac_missing_i_counterexample` in [`DiracLimit.lean`](Papers/arxiv_1307_3384/DiracLimit.lean)): proves inequality with `diracHamiltonianFourier k` for all `k ≠ 0`, and constructs an explicit non-unitary evolution at `k = 2`, `t = 1` with `‖U |L⟩‖ ≠ 1`.
  - Repaired formulation: `tendsto_diracStepField_sub_div`, `tendsto_diracFourierStep_pow`, `exp_diracHamiltonianFourier_mem_unitaryGroup`, and `dirac_planeWave_pde`.

### 2. Upper Branch Condition in the Arcsine CDF (Section 5.1)

- **Source location**: Section 5.1, Equation (33) (`shikano3.tex:497-502`, `arXiv:1307.3384v1`).
- **Printed statement**: The cumulative distribution function of `Z(γ)` gives `1` on `|γ| ≤ 1` instead of `1` on `|γ| ≤ x`.
- **Why it disagrees**: The probability density of `Z(γ)` is supported on `(-|γ|, |γ|)`, so the CDF must equal `1` precisely for `x ≥ |γ|`. Checking `|γ| ≤ 1` instead of `|γ| ≤ x` classifies `Z(1/2)` at `x = -2` as `1` (actual value `0`) and fails to give `1` for `Z(2)` at `x = 3`.
- **Formalization**:
  - Counterexample (`Papers.arxiv_1307_3384.ctqw_arcsine_cdf_typo_counterexample` in [`ContinuousWalk.lean`](Papers/arxiv_1307_3384/ContinuousWalk.lean)): verifies both counterexamples on `symmetricArcsineMeasure`.
  - Repaired formulation: `cdf_symmetricArcsineMeasure` and `symmetricArcsineMeasure_Iic`.

### 3. Swapped `δ_{x, 1}` and `δ_{x, -1}` in Lemma 5.2 Initial Conditions (Section 5.3)

- **Source location**: Lemma 5.2, Equation (53) (`shikano3.tex:669-670`, `arXiv:1307.3384v1`).
- **Printed statement**: Equation (53) states
  $$\Psi_0^{(\pm, L)}(x) = q_L \delta_{x, 0} \pm q_R \delta_{x, 1}, \qquad \Psi_0^{(\pm, R)}(x) = q_R \delta_{x, 0} \pm q_L \delta_{x, -1}.$$
- **Why it disagrees**: In the convention `W |n, L⟩ = |n - 1, L⟩`, `W |n, R⟩ = |n + 1, R⟩` (Equation (2), `shikano3.tex:152`) and Fourier phase `e^{+ikx}` (Equation (34), `shikano3.tex:510`), `V_{σ_x}(k) = [[0, e^{-ik}], [e^{ik}, 0]]` (`shikano3.tex:681`) maps `|R⟩` to `e^{-ik}|L⟩` (position `-1`) and `|L⟩` to `e^{ik}|R⟩` (position `+1`). Consequently, the inverse Fourier transform of `(I ± V_{σ_x}(k)) |φ₀⟩` has initial conditions `q_L δ_{x, 0} ± q_R δ_{x, -1}` in the `|L⟩` component and `q_R δ_{x, 0} ± q_L δ_{x, 1}` in the `|R⟩` component. With the swapped shifts, odd-time amplitudes differ by order `1` even as `r(n) → 0`.
- **Formalization**:
  - Counterexample (`Papers.arxiv_1307_3384.ftd_dtoC_printed_ic_counterexample` in [`FtdQuantumWalk.lean`](Papers/arxiv_1307_3384/FtdQuantumWalk.lean)): compares `dtqwStateHom` against the linear combination using `ftdPrintedState` for `φ₀ = |L⟩` at `x = ±1`, exhibiting distance `1` at `r = 0, n = 1` and limit distance `1` along `r(n) = (n + 1)^{-4}` at odd times `n = 2m + 1`.
  - Repaired formulation: `ftdApproxIC`, `ftdApproxState`, `norm_dtqwStateHom_ftdCoin_sub_approx_le`, and `ftd_dtoC_state_asymp`.

### 4. Parity Oscillation in Corollary 5.5 for `α > 1` (Section 5.3)

- **Source location**: Corollary 5.5, Equation (73) (`shikano3.tex:802-806`, `arXiv:1307.3384v1`).
- **Printed statement**: In the regime `√r(n) = r₀ / n^α` with `α > 1`, Corollary 5.5 (Equation (73)) writes `Pr(X_n^{(F)} = x) → δ(x)` as `n → ∞`.
- **Why it disagrees**: Every DTQW on `ℤ` with nearest-neighbor shifts preserves bipartite parity (`dtqwStateHom_eq_zero_of_odd_add`), so at every odd step `n = 2m + 1`, `X_{2m+1}^{(F)}` is supported strictly on odd integers and `Pr(X_{2m+1}^{(F)} = 0) = 0` identically, preventing full-sequence convergence to `δ_0`. Theorem 5.3 (Equation (60)) already contains the parity factor `(1 + (-1)^{n+x}) / 2`, which concentrates even steps at `0` and odd steps at `±1` with weights `|q_L|²` and `|q_R|²`.
- **Formalization**:
  - Counterexample (`Papers.arxiv_1307_3384.ftd_dq_to_cq_alpha_gt_one_counterexample` and `ftd_dq_to_cq_alpha_gt_one_odd_zero` in [`FtdCrossover.lean`](Papers/arxiv_1307_3384/FtdCrossover.lean)): proves `Pr(X_{2m+1}^{(F)} = 0) = 0` for all parameters and unit coin states, refuting convergence to `1` universally, and gives the explicit witness `r(n) = (1/2) / n²`, `φ₀ = |L⟩`.
  - Repaired formulation: `ftd_dq_to_cq_alpha_gt_one_even` (`X_{2m}^{(F)} ⇒ δ_0`), `ftd_dq_to_cq_alpha_gt_one_odd` (`X_{2m+1}^{(F)} ⇒ |q_L|² δ_1 + |q_R|² δ_{-1}`), and `ftd_dq_to_cq_crossover`.

### 5. Convergence in Probability vs. Weak Convergence in Definition A.3 (Appendix A)

- **Source location**: Appendix A, Definition A.3, Equations (77) and (78) (`shikano3.tex:868-884`, `arXiv:1307.3384v1`).
- **Printed statement**: Definition A.3 (Equation (77)) defines weak convergence `X_n ⇒ Y` by `Pr[|X_n - Y| > ε] → 0` for every `ε > 0` ("if and only if"), while Equation (78) characterizes weak convergence in distribution via expectations of bounded continuous functions.
- **Why it disagrees**: Convergence in probability implies convergence in distribution, but not conversely. For `X_n(ω) = (-1)^n ω` and `Y(ω) = ω` on the symmetric Rademacher space `{-1, 1}`, every `X_n` has the same distribution as `Y`, so `X_n ⇒ Y` in distribution, yet `Pr[|X_{2k+1} - Y| > 1] = 1` for all `k`.
- **Formalization**:
  - Counterexample (`Papers.arxiv_1307_3384.weakConvergence_not_implies_tendstoInMeasure` and `not_tendsto_strict_rademacher` in [`AppendixStochastic.lean`](Papers/arxiv_1307_3384/AppendixStochastic.lean)).
  - Sound implication: `tendstoInMeasure_implies_tendstoInDistribution`.

### 6. Missing Drift Centering in Corollary A.2 (Appendix A)

- **Source location**: Appendix A, Corollary A.2, Equation (86) (`shikano3.tex:934-943`, `arXiv:1307.3384v1`).
- **Printed statement**: Corollary A.2 (Equation (86)) states `X_t / √t ⇒ N(2p - 1, 4p(1 - p))` for a biased 1D random walk with step parameter `p` (while Equation (87) states the unbiased `p = 1/2` case `X_t / √t ⇒ N(0, 1)`).
- **Why it disagrees**: Since `𝔼[X_t] = t(2p - 1)`, the uncentered mean `𝔼[X_t / √t] = √t (2p - 1)` diverges whenever `p ≠ 1 / 2` (equivalently, the characteristic function contains an oscillating factor `exp(i √t (2p - 1))` that fails to converge), so `X_t / √t` cannot converge in distribution to `N(2p - 1, 4p(1 - p))` or any limiting law unless `p = 1 / 2`. Subtracting the mean gives `(X_t - t(2p - 1)) / √t ⇒ N(0, 4p(1 - p))`.
- **Formalization**:
  - Counterexample (`Papers.arxiv_1307_3384.not_tendstoInDistribution_rwSum_div_sqrt_of_ne_half` and `not_tendstoInDistribution_rwSum_div_sqrt_of_ne_half_any` in [`AppendixStochastic.lean`](Papers/arxiv_1307_3384/AppendixStochastic.lean)): refutes convergence for every `p ≠ 1 / 2`.
  - Repaired formulation: `rwSum_centered_div_sqrt_tendstoInDistribution` (general `0 < p < 1`) and `rwSum_unbiased_div_sqrt_tendstoInDistribution` (uncentered `p = 1 / 2`).

### Minor Typographical Notes

In addition to the six items above, the source TeX contains minor typographical slips whose intended mathematical formulas are formalized cleanly in the corresponding Lean modules:

- Section 5.2 (`shikano3.tex:566, 581`): writes `x ∈ ℕ` instead of `x ∈ ℤ` for spatial lattice sites (`LazyRandomWalk.lean`).
- Section 5.2 (`shikano3.tex:609`): remarks "without `\tilde{t} r(\tilde{t}) → 0`" where the continuum-approximation assumption from line 583 is `\tilde{t} r^2(\tilde{t}) → 0` (the formal theorem `lazyRW_central_limit` proves the CLT under only `n r(n) → ∞`, without `r(n) → 0` or `n r(n)² → 0`).
- Section 5.2, Equation (48) (`shikano3.tex:627`): prints the integrand of `Γ(z)` as `y^{1-z} e^{-t}` instead of `y^{z-1} e^{-y}` (`LazyRandomWalk.lean` uses Mathlib's `Real.Gamma` and `Real.besselI`).
- Theorem 5.3, Equation (62) (`shikano3.tex:730`): prints `Γ(m)` in the series denominator of `J_ν(z)` instead of `Γ(m + 1)` (`FtdQuantumWalk.lean` uses Mathlib's `Real.besselJ`).
- Corollary 5.5 proof (`shikano3.tex:810`): prints `√r(\tilde{t}) = \tilde{t}^α` and `\tilde{t} √r(n) → 0` instead of `r₀ / \tilde{t}^α` and `\tilde{t} √r(\tilde{t}) → ∞` (`FtdCrossover.lean`).
- Definition A.2 (`shikano3.tex:857`): calls the walk position `X_t` i.i.d. rather than its increments `W_k` (`AppendixStochastic.lean`).
- Theorem A.1, Equation (79) (`shikano3.tex:893`): prints `\Pr[Y_n = 1] = 1 - p` in place of `\Pr[Y_n = 0] = 1 - p` (`AppendixStochastic.lean`).
- Theorem A.1, Equation (81) (`shikano3.tex:902`): denotes the normal probability density by `\Pr[N(μ, ν) = x]` (`AppendixStochastic.lean` uses Mathlib's `gaussianReal` / `gaussianPDFReal`).
- Corollary A.2 proof, Equation (89) (`shikano3.tex:951`): omits outer parentheses around `[p + (1 - p)] - (2p - 1)^2` in the single-step variance summand (`AppendixStochastic.lean`).
