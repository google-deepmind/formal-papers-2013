# An Information-Spectrum Approach to the Capacity Region of the Interference Channel (`arXiv:1310.1536v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, lemmas, main capacity theorem, trellis/BCJR rate computation algorithms, and normal-graph iterative decoding algorithms in Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, and Baoming Bai, *"An Information-Spectrum Approach to the Capacity Region of the Interference Channel"* (`arXiv:1310.1536v1`).

## Source & Attribution

- **Title**: *An Information-Spectrum Approach to the Capacity Region of the Interference Channel* (arXiv metadata title: *An information spectrum approach to the capacity region of GIFC*)
- **Author(s)**: Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, Baoming Bai
- **Copyright**: Copyright © 2013 Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, Baoming Bai (retained by the author(s) under the license below)
- **Source**: <https://arxiv.org/abs/1310.1536> (`arXiv:1310.1536v1`, submitted 2013-10-05)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), <https://creativecommons.org/licenses/by/3.0/> (legal code: <https://creativecommons.org/licenses/by/3.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties of any kind, as set out in Sections 5 and 6 of the CC BY 3.0 Unported license (<https://creativecommons.org/licenses/by/3.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (including all `.lean` modules under `Papers/arxiv_1310_1536/`, `formalization.yaml`, and this `README.md`) is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of the preprint into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Formalized Results

All mathematical definitions, lemmas, theorems, and algorithms in the compiled LaTeX source (`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex`, `arXiv:1310.1536v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without extra axioms:

1. **General Two-User Interference Channels & Information-Spectrum Primitives (`Papers.arxiv_1310_1536.Defs`)**:
   - Block transition kernels $\mathbf{W} = \{W^n\}_{n=1}^{\infty}$ and marginal channels $W_1^n, W_2^n$ (Section II.A, eqs. (1)–(2)).
   - $(n, M_n^{(1)}, M_n^{(2)}, \varepsilon_n^{(1)}, \varepsilon_n^{(2)})$ block codes (`InterferenceChannelCode`), average error probabilities, and maximum-likelihood decoding optimality and attainability (`mlDecoding_optimal₁`, `exists_mlDecoding_attains₁`, `mlDecoding_optimal₂`, `exists_mlDecoding_attains₂`, Section II.A, Definition 1 & unnumbered Remark).
   - Achievable rate pairs (`IsAchievableRatePair`), capacity region $\mathcal{C}(\mathbf{W})$ (`capacityRegion`, Definitions 2–3), $\overline{\mathbb{R}}$-valued limit inferior in probability $p\text{-}\liminf_{n \to \infty} Z^n$ (`pLiminf`, Definition 4, together with `pLiminf_eq_bot_iff`, `pLiminf_eq_top_iff`, `pLiminf_eq_probLiminf`, `pLiminf_neg_nat_eq_bot`, and `pLiminf_nat_eq_top`), independent input process pairs $S_I$ (`AreIndependentProcesses`, `indepProcessPairSet`, Definition 5, eq. (3)), effective single-user channels $P_{Y_1^n \mid X_1^n}, P_{Y_2^n \mid X_2^n}$ (eqs. (6)–(7)), spectral inf-mutual information rates $\underline{I}(\mathbf{X}_1; \mathbf{Y}_1), \underline{I}(\mathbf{X}_2; \mathbf{Y}_2)$ (`spectralInfMutualInfo₁`, `spectralInfMutualInfo₂`, Definition 6, eqs. (4)–(5), identified with `pLiminf` via `spectralInfMutualInfo₁_coe_eq_pLiminf`, `spectralInfMutualInfo₂_coe_eq_pLiminf`), and achievable rate rectangles $\mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2)$ (Section II.B; Theorem 1, eqs. (9)–(10)).

2. **Feinstein Random-Coding & Verdú–Han Converse Bounds (`Papers.arxiv_1310_1536.CodingBounds`)**:
   - **Lemma 1** (`exists_code_err_add_le`, Section III.A, eq. (11)): random codebook generation and threshold typical-set decoding yielding $\varepsilon_n^{(1)} + \varepsilon_n^{(2)} \le \Pr\{T_n^c(1)\} + \Pr\{T_n^c(2)\} + 2 e^{-n\gamma}$.
   - **Lemma 2** (`converse_error_lower_bound₁`, `converse_error_lower_bound₂`, Section III.A, eq. (13)): converse lower bounds on $\varepsilon_n^{(1)}$ and $\varepsilon_n^{(2)}$ in terms of normalized information density tail probabilities, together with a nontrivial `(2, 2, 2, 0, 0)` code witness (`nonvacuity_codingBounds_bool`).

3. **Capacity Region Characterization (`Papers.arxiv_1310_1536.CapacityTheorem`)**:
   - **Theorem 1** (`capacityRegion_eq_iUnion_achievableRect`, `capacityRegion_eq_biUnion_areIndependentProcesses`, Section III.A, eq. (8)):
     $$\mathcal{C}(\mathbf{W}) = \bigcup_{(\mathbf{X}_1, \mathbf{X}_2) \in S_I} \mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2),$$
     proved via `exists_inputProcess_of_mem_capacityRegion` (converse) and `achievableRect_subset_capacityRegion` (direct achievability), together with a non-triviality proof for $S_I$ (`exists_not_mem_indepProcessPairSet_bool`) and an exact evaluation on the noiseless orthogonal binary interference channel (`capacityRegion_orthogonalBoolIC`).

4. **Stationary Memoryless IC Rate Convergence (`Papers.arxiv_1310_1536.MarkovRateAlgorithm`)**:
   - Stationary discrete memoryless two-user interference channels (`stationaryMemorylessIC`, Section III.B, assumption 1).
   - Repaired convergence theorems (`tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_jointErgodic`, `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₂_of_jointErgodic`, `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_isWeaklyMixing`, `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₂_of_isWeaklyMixing`, Section III.B, eqs. (18)–(19)) showing $\underline{I}(\mathbf{X}_k; \mathbf{Y}_k) = \lim_{n \to \infty} \frac{1}{n} I(X_k^n; Y_k^n)$ when the independent input processes are jointly shift-ergodic (e.g., when at least one input is weakly mixing), plus a closed-form period-2 Markov counterexample (`exists_independent_ergodic_markov_spectralInfMutualInfo_lt_limit_mutualInfo`, `not_forall_independent_ergodic_markov_spectralInfMutualInfo_eq_limit_mutualInfo`) and a weakly mixing Bernoulli witness (`nonvacuity_repaired_markovRate_weaklyMixing`).

5. **Markov Source Trellises, Product Trellis & BCJR Algorithm 1 (`Papers.arxiv_1310_1536.BCJRRateAlgorithm`)**:
   - Time-invariant Markov source trellises (`MarkovSourceTrellis`), product trellises (`productTrellis`), normalized BCJR forward recursion $(\rho, \gamma_t, c_t, \alpha_t)$ (Section III.B, eqs. (20)–(27)), exact hidden-Markov-model likelihood and posterior identities for $H(Y_1^n)$ and $H(Y_1^n \mid X_1^n)$, empirical entropy-rate estimation (`bcjrEntropyRateEstimate`, Section III.B, Algorithm 1), and a positive-likelihood 2-state trellis witness (`nonvacuity_bcjrForward_pos`).

6. **Symmetric Gaussian Interference Channel & Normal-Graph Iterative Decoding (`Papers.arxiv_1310_1536.GaussianInterferenceAndDecoding`, `Papers.arxiv_1310_1536.NormalGraphDecoding`)**:
   - Symmetric Gaussian interference channel (GIFC) model (Section III.C, eqs. (28)–(29)), rate-1/2 convolutional encoder $G(D) = [1 + D + D^2, 1 + D^2]$, BPSK modulation, and the 4-state, 32-branch `(CcBPSK, UnBPSK)` super-trellis (Fig. 3).
   - Kite + convolutional concatenated coding scheme (Section IV.A, Fig. 5) connected to `TauCeti.LinearCode (ZMod 2) (Fin N)`, with nontrivial nonzero parity-check witnesses (`nonvacuity_structuredGIFCCodingScheme_nontrivial`).
   - Normal-graph extrinsic message passing (Section IV.B.1, Fig. 6, eq. (30)), independence of outgoing extrinsic messages from incoming messages on the target edge, and Gaussian / BPSK-mixture channel densities (eqs. (31), (34)) via `ProbabilityTheory.gaussianPDFReal` and `ProbabilityTheory.gaussianReal`.
   - Hard-decision rules (eqs. (32)–(33), (35)), SPA and BCJR trellis extrinsic processors, and iterative decoding Algorithms 2–6 (`algGaussianDecode`, `algBPSKDecode`, `algBCJROnceDecode`, `algBCJRRepeatDecode`, `algWholeStructureDecode`) with zero-syndrome codeword soundness and non-vacuous decoding witnesses (`nonvacuity_decodingAlgorithms_some`).

## Paper-to-Lean Correspondence

| Compiled Item | Section / Equations | TeX Source Span | Lean Declaration(s) |
| :--- | :--- | :--- | :--- |
| General IC & Marginals | Section II.A, eqs. (1)–(2) | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:218-228` | `GeneralInterferenceChannel`, `marginalChannel₁`, `marginalChannel₂` |
| Definition 1 | Section II.A | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:229-269` | `InterferenceChannelCode`, `err₁`, `err₂` |
| Remark (ML Decoding) | Section II.A | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:272-276` | `mlDecoding_optimal₁`, `exists_mlDecoding_attains₁`, `mlDecoding_optimal₂`, `exists_mlDecoding_attains₂` |
| Definition 2 | Section II.A | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:279-285` | `IsAchievableRatePair`, `eventually_rate_ge_iff_le_ereal_liminf` |
| Definition 3 | Section II.A | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:287-289` | `capacityRegion` |
| Definition 4 | Section II.B | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:293-296` | `pLiminf`, `pLiminf_eq_probLiminf`, `pLiminf_neg_nat_eq_bot`, `pLiminf_nat_eq_top` |
| Definition 5 | Section II.B, eq. (3) | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:298-305` | `AreIndependentProcesses` |
| Definition 6 | Section II.B, eqs. (4)–(7) | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:308-319` | `indepProcessPairSet`, `spectralInfMutualInfo₁`, `spectralInfMutualInfo₂`, `effectiveChannel₁`, `effectiveChannel₂` |
| Theorem 1 | Section III.A, eqs. (8)–(10) | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:328-338` | `achievableRect`, `capacityRegion_eq_iUnion_achievableRect`, `capacityRegion_eq_biUnion_areIndependentProcesses`, `exists_inputProcess_of_mem_capacityRegion`, `achievableRect_subset_capacityRegion` |
| Lemma 1 | Section III.A, eq. (11) | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:342-362` | `thresholdTypicalSet₁`, `thresholdTypicalSet₂`, `probThresholdTypicalCompl₁`, `probThresholdTypicalCompl₂`, `exists_code_err_add_le` |
| Lemma 2 | Section III.A, eq. (13) | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:404-413` | `uniformCodebookPMF`, `converse_error_lower_bound₁`, `converse_error_lower_bound₂` |
| Stationary Memoryless IC Rate Convergence | Section III.B, eqs. (18)–(19) | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:494-505` | `stationaryMemorylessIC`, `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_jointErgodic`, `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₂_of_jointErgodic`, `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_isWeaklyMixing`, `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₂_of_isWeaklyMixing`, `exists_independent_ergodic_markov_spectralInfMutualInfo_lt_limit_mutualInfo` |
| Trellises & BCJR Recursion | Section III.B, eqs. (20)–(27) | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:506-630` | `MarkovSourceTrellis`, `productTrellis`, `bcjrBranchMetric`, `bcjrGamma`, `bcjrAlpha`, `bcjrNormFactor`, `prod_bcjrNormFactor_eq_obsPrefixProb`, `bcjrAlpha_eq_posterior` |
| Algorithm 1 | Section III.B | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:636-662` | `bcjrEntropyRateEstimate`, `bcjrEntropyRateEstimate_eq_neg_log_obsPrefixProb`, `bcjrCondEntropyRateEstimate`, `bcjrCondEntropyRateEstimate_eq_neg_log_condObsProb` |
| Symmetric GIFC & Super-Trellis | Section III.C, eqs. (28)–(29), Fig. 3 | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:699-734` | `symmetricGIFCOutput₁`, `symmetricGIFCOutput₂`, `CCUnBPSKBranch` |
| Kite + CC Concatenated Coding | Section IV.A, Fig. 5 | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:757-785` | `ccEncode`, `bpskMod`, `StructuredGIFCCodingScheme` |
| Normal-Graph Extrinsic Message & Densities | Section IV.B.1–4, eqs. (30)–(35) | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:889-1210` | `extrinsicLikelihood`, `extrinsicLikelihood_indep_incoming`, `gaussianApproxInitMsg`, `bpskMixtureInitMsg`, `hardDecisionBit` |
| Algorithm 2 | Section IV.B.2 | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1089-1121` | `algGaussianDecode`, `algGaussianDecode_sound` |
| Algorithm 3 | Section IV.B.3 | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1141-1172` | `algBPSKDecode`, `algBPSKDecode_sound` |
| Algorithm 4 | Section IV.B.4 | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1214-1250` | `algBCJROnceDecode`, `algBCJROnceDecode_sound` |
| Algorithm 5 | Section IV.B.4 | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1252-1289` | `algBCJRRepeatDecode`, `algBCJRRepeatDecode_sound` |
| Algorithm 6 | Section IV.B.5 | `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:1302-1345` | `algWholeStructureDecode`, `algWholeStructureDecode_sound` |

## Formalization Notes

- **Individual vs. Joint Shift-Ergodicity in Section III.B, Eqs. (18)–(19)**:
  - **Compiled Location**: Section III.B ("The Algorithm to Compute Achievable Rate Pairs"), Eqs. (18)–(19) (lines 494–505 of `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex`, `arXiv:1310.1536v1`).
  - **Mathematical Observation**: Under assumptions (1) that the interference channel $\mathbf{W}$ is stationary and memoryless and (2) that the independent input processes $\mathbf{X}_1, \mathbf{X}_2$ are stationary and ergodic discrete Markov processes, Eqs. (18)–(19) state that $\underline{I}(\mathbf{X}_k; \mathbf{Y}_k) = \lim_{n \to \infty} \frac{1}{n} I(X_k^n; Y_k^n)$ for $k \in \{1, 2\}$. However, individual shift-ergodicity of two independent stationary Markov processes $\mu_1$ and $\mu_2$ does not automatically imply that their product process $\mu_1 \otimes \mu_2$ is jointly shift-ergodic (for example, when both chains share a common period $d \ge 2$). When $\mu_1 \otimes \mu_2$ fails to be shift-ergodic, the normalized information density $\frac{1}{n} i(X_1^n; Y_1^n)$ can converge to distinct constants on different ergodic components of the product shift, making the spectral inf-mutual information rate $\underline{I}(\mathbf{X}_1; \mathbf{Y}_1)$ strictly smaller than the average mutual information rate $\lim_{n \to \infty} \frac{1}{n} I(X_1^n; Y_1^n)$.
  - **Counterexample and Sharp Repair**: In `Papers.arxiv_1310_1536.MarkovRateAlgorithm`, `exists_independent_ergodic_markov_spectralInfMutualInfo_lt_limit_mutualInfo` (and its universal negation `not_forall_independent_ergodic_markov_spectralInfMutualInfo_eq_limit_mutualInfo`) constructs finite alphabets $X_1 = X_2 = \mathrm{Bool} \times \mathrm{Bool}$, $Y_1 = Y_2 = \mathrm{Bool}$, a stationary memoryless interference channel (`phaseCollimatedIC`) that passes User 1's payload bit noiselessly when both users have matching phase bits and outputs uniform noise otherwise, and two independent copies of a stationary irreducible (hence shift-ergodic) period-2 phase-alternating Markov chain (`phaseFlipLaw`) with i.i.d. uniform payload bits, yielding $\underline{I}(\mathbf{X}_1; \mathbf{Y}_1) = 0 < \frac{1}{2} \log 2 = \lim_{n \to \infty} \frac{1}{n} I(X_1^n; Y_1^n)$. Adding the hypothesis that the independent input processes are jointly shift-ergodic (`tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_jointErgodic` and `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₂_of_jointErgodic`) — which holds automatically whenever at least one input process is weakly mixing, e.g., an irreducible aperiodic finite-state Markov chain (`tendsto_mutualInfoRate_eq_spectralInfMutualInfo₁_of_isWeaklyMixing`, `tendsto_mutualInfoRate_eq_spectralInfMutualInfo₂_of_isWeaklyMixing`, `nonvacuity_repaired_markovRate_weaklyMixing`) — restores Eqs. (18)–(19).
- **Numerical Figures and Simulation Tables**: Figure 4 in Section III.C is a Monte Carlo achievable-rate evaluation plot, while Figures 8–10 and Tables I–II in Section IV.C of `An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex` (`arXiv:1310.1536v1`) report empirical BER simulation curves and simulation parameters rather than mathematical claims.

## Module Map

- `Papers/arxiv_1310_1536/Defs.lean`: General interference channels, codes, ML decoding optimality and attainability, capacity region, $\overline{\mathbb{R}}$-valued `pLiminf` (Definition 4), and spectral inf-mutual information rectangles.
- `Papers/arxiv_1310_1536/CodingBounds.lean`: Feinstein direct bound (Lemma 1) and Verdú–Han converse bound (Lemma 2).
- `Papers/arxiv_1310_1536/CapacityTheorem.lean`: Main capacity region characterization (Theorem 1) and orthogonal binary IC evaluation.
- `Papers/arxiv_1310_1536/MarkovRateAlgorithm.lean`: Stationary memoryless IC convergence under joint ergodicity and Section III.B period-2 Markov counterexample.
- `Papers/arxiv_1310_1536/BCJRRateAlgorithm.lean`: Markov source trellises, product trellis, BCJR forward recursion, and Algorithm 1.
- `Papers/arxiv_1310_1536/GaussianInterferenceAndDecoding.lean`: Symmetric GIFC, `(CcBPSK, UnBPSK)` trellis, Kite + CC coding, normal-graph message passing, and channel likelihoods.
- `Papers/arxiv_1310_1536/NormalGraphDecoding.lean`: Hard-decision rules, SPA and BCJR trellis processors, and iterative decoding Algorithms 2–6 with soundness and non-vacuity proofs.
- `formalization.yaml`: Machine-readable formalization metadata (`v0.4`).
- Reusable information-spectrum and ergodic channel-rate foundations imported from `PaperLib.InformationTheory.ChannelCapacity.InformationSpectrumExt` and `PaperLib.InformationTheory.ChannelCapacity.ErgodicChannelRate`.
