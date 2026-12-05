# OFDM Synthetic Aperture Radar Imaging with Sufficient Cyclic Prefix

Lean 4 formalization of the mathematical results in Section II of Tian-Xian Zhang and Xiang-Gen Xia, *OFDM Synthetic Aperture Radar Imaging with Sufficient Cyclic Prefix* (`arXiv:1306.3604v1`, DOI `10.1109/TGRS.2014.2322813`).

## Formalization Notes

1. **Section II-D, Equation (31) (`arXiv:1306.3604v1`)**:
   - **Printed statement**: Following the substitution $n \mapsto n + M - 1$ used in Equation (29) ($\bar{U}_k = \frac{1}{\sqrt{N}} \sum_{n=0}^{N-1} \bar{u}_{n+M-1} e^{-j 2\pi k n / N}$) and dividing by $S'_k = S_k e^{j 2\pi k (M - 1) / N}$, Equation (31) writes the inter-range-cell interference term as
     $$\xi_m = \frac{1}{N} \sum_{k=0}^{N-1} \frac{1}{S_k} \sum_{n=0}^{M-\bar{M}-2} \sum_{\tilde{m}=\bar{M}-M+2+n}^{M-1} d_{\tilde{m}} s_{n+M-1-\tilde{m}} \exp\left\{\frac{-j 2\pi k (n - m)}{N}\right\}.$$
   - **Note**: When shifting the outer summation index from $n \in \{M - 1, \dots, 2M - \bar{M} - 3\}$ in Equation (27) to $r = n - (M - 1) \in \{0, \dots, M - \bar{M} - 2\}$, the lower summation bound $\bar{M} - M + 2 + n$ becomes $\bar{M} + 1 + r$ (whereas $\bar{M} - M + 2 + r$ can be nonpositive, e.g., $0$ for $M = 2, \bar{M} = 0, r = 0$), and dividing by $S'_k = S_k e^{j 2\pi k (M - 1) / N}$ introduces the additional phase factor $e^{-j 2\pi k (M - 1) / N}$, changing the exponent from $-j 2\pi k (r - m) / N$ to $-j 2\pi k (r + M - 1 - m) / N$.
   - **Counterexample & Exact Repair**: In [`Papers/arxiv_1306_3604/InsufficientCP.lean`](Papers/arxiv_1306_3604/InsufficientCP.lean), `printed_eq27_counterexample_N2_M2` proves for $N = 2, M = 2, \bar{M} = 0$, $S = [1, 1]^T$, $d = [0, 1]^T$, and $m = 0$ that the exact IRCI term evaluates to $0$ while the unshifted printed formula in Equation (31) evaluates to $\sqrt{2} \neq 0$. The amended identity $\hat{d}_m = \sqrt{N} d_m - \xi_m + \tilde{w}_m$ (Equation (30)) with lower limit $\bar{M} + 1 + r$ and exponent $-j 2\pi k (r + M - 1 - m) / N$ is proved in `insufficientCp_rangeCompression_decomp`.

2. **Section II-D, Equation (28) (missing prime on $S'_k$)**:
   - Equation (28) of `paper_final.tex` prints $U_k = D_k S_k - \bar{U}_k + W_k$, omitting the prime on the cyclically shifted spectrum $S'_k = S_k e^{j 2\pi k (M - 1) / N}$ (which appears in Equation (16) and in the subsequent division by $S'_k$ leading to Equation (30)). In [`Papers/arxiv_1306_3604/InsufficientCP.lean`](Papers/arxiv_1306_3604/InsufficientCP.lean), `insufficientCp_freq_decomp` formalizes and proves the corrected identity $U_k = D_k S'_k - \bar{U}_k + W_k$.

3. **Section II-B, time-bandwidth product inequality (`tbp_bounds_of_sufficient_cp`)**:
   - Section II-B states the strict comparison $N < N + M - 1 < 2N$ for $M \le N$. Because $N + M - 1 = N$ when $M = 1$, the strict lower inequality requires $1 < M$. In [`Papers/arxiv_1306_3604/RangeCompression.lean`](Papers/arxiv_1306_3604/RangeCompression.lean), `tbp_bounds_of_sufficient_cp` explicitly includes the hypothesis `1 < M`.

## Source & Attribution

- **Title**: *OFDM Synthetic Aperture Radar Imaging with Sufficient Cyclic Prefix*
- **Author(s)**: Tian-Xian Zhang, Xiang-Gen Xia
- **Copyright**: Copyright © 2013 Tian-Xian Zhang, Xiang-Gen Xia (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1306.3604 (`arXiv:1306.3604v1`); DOI: https://doi.org/10.1109/TGRS.2014.2322813; arXiv cs.IT (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All Lean declarations reside in `namespace Papers.arxiv_1306_3604` and are exported by `Papers/arxiv_1306_3604.lean`:

- [`Papers/arxiv_1306_3604/Defs.lean`](Papers/arxiv_1306_3604/Defs.lean): Radar and OFDM waveform parameters (`SarOfdmParams`), continuous-time baseband and passband OFDM pulses (`ofdmBasebandPulse`, `ofdmPassbandPulse`, `rangeCellEcho`), normalized `N`-point DFT/IDFT on `ZMod N` (`normDft`, `normIdft`), discrete CP-OFDM sequences (`ofdmSampleWithCp`, `ofdmSample`), linear convolution echoes (`receivedSample`), circulant channel operators (`channelCirculant`), and frequency-domain range compression (`freqChannelResponse`, `freqChannelEstimate`, `rangeCompressedRcs`).
- [`Papers/arxiv_1306_3604/SignalModel.lean`](Papers/arxiv_1306_3604/SignalModel.lean): Section II-A radar timing and range-resolution identities (`Δf = 1/T`, `T_o = (N + M - 1) T_s`, swath-width matched pulse `M ρ_r = c T / 2`), continuous-time cyclic prefix periodicity (`ofdmBasebandPulse_periodic`), passband modulation identity (`ofdmPassbandPulse_eq_re_mul_exp`), subcarrier orthogonality and symbol energy over `[0, T]` (`exp_subcarrier_orthogonal`, `ofdmBasebandPulse_energy`), slant-range delay reduction (`timeDelay_reduction`), and discrete-time CP periodicity and IDFT equivalence (`ofdmSample_cp_periodic`, `ofdmSample_eq_normIdft`).
- [`Papers/arxiv_1306_3604/RangeCompression.lean`](Papers/arxiv_1306_3604/RangeCompression.lean): Section II-B Toeplitz band matrix model (`truncateReceive_eq_toeplitz_mulVec`), Toeplitz-CP to circulant-tail equivalence for `M ≤ N` (`truncateReceive_eq_circulant_mulVec`, `channelCirculant_entry_cases`), DFT cyclic-shift and circulant diagonalization (`normDft_shiftedOfdmBlock`, `dft_circulant_mulVec`, `freq_domain_received_eq`), zero-IRCI and zero-sidelobe range compression (`rangeCompression_zero_irci`, `rangeCompression_noiseless_zero_sidelobes`), Plancherel unitarity and SNR gain `N` under constant-modulus weights (`noise_power_preserved_of_unimodular`, `tbp_bounds_of_sufficient_cp`), and modulo-`N` range folding when `N < M` (`truncateReceive_eq_folded_circulant_of_lt`, `rangeCompression_folded_of_lt`).
- [`Papers/arxiv_1306_3604/WeightsAndPAPR.lean`](Papers/arxiv_1306_3604/WeightsAndPAPR.lean): Section II-C Cauchy–Schwarz optimality of constant-modulus subcarrier weights for noise enhancement (`noise_enhancement_lower_bound`, `noise_enhancement_eq_iff_unimodular`), discrete PAPR bounds `1 ≤ PAPR(s) ≤ N` (`discretePAPR_ge_one`, `discretePAPR_le_N`), worst-case constant subcarrier weights achieving `PAPR = N` (`constant_weights_idft`, `constant_weights_papr_eq_N`), best-case Zadoff–Chu CAZAC sequences achieving `PAPR = 1` (`zadoffChuSeq_norm`, `zadoffChuZMod_idft_norm`, `zadoffChuZMod_papr_eq_one`), and exact sample-point interpolation (`ofdmBasebandPulse_sample_interp`).
- [`Papers/arxiv_1306_3604/InsufficientCP.lean`](Papers/arxiv_1306_3604/InsufficientCP.lean): Section II-D insufficient cyclic prefix (`M̄ < M - 1`) interference decomposition `Δu = H s' - H̄ s' + w` (`insufficientCp_received_decomp`), tail vanishing (`cpLossVec_eq_zero_of_ge`), frequency-domain decomposition (`insufficientCp_freq_decomp`), exact IRCI recovery formula `d̂_m = √N d_m - ξ_m + w̃_m` (`insufficientCp_rangeCompression_decomp`), and a concrete counterexample (`printed_eq27_counterexample_N2_M2`) illustrating the unshifted summation index and phase in the printed Equation (31) of `arXiv:1306.3604v1`.

## Scope

All mathematical definitions, derivations, and analytical claims in Section II of `arXiv:1306.3604v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section III of the source paper consists of numerical simulation experiments and plots with fixed system parameters and is outside the scope of formal theorem proving.
