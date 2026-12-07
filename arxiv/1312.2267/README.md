# IRCI Free Range Reconstruction for SAR Imaging with Arbitrary Length OFDM Pulse

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, range reconstruction theorems, SNR/SINR
optimality bounds, and iterative clipping and filtering (ICF) pulse design algorithm from
Tian-Xian Zhang, Xiang-Gen Xia, and Lingjiang Kong, *"IRCI Free Range Reconstruction for SAR
Imaging with Arbitrary Length OFDM Pulse"* (`arXiv:1312.2267v1`, IEEE Transactions on Signal
Processing, 2014).

## Source & Attribution

- **Title**: *IRCI Free Range Reconstruction for SAR Imaging with Arbitrary Length OFDM Pulse*
- **Author(s)**: Tian-Xian Zhang, Xiang-Gen Xia, Lingjiang Kong
- **Copyright**: Copyright © 2013 Tian-Xian Zhang, Xiang-Gen Xia, Lingjiang Kong (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1312.2267 (`arXiv:1312.2267v1`); DOI: https://doi.org/10.1109/TSP.2014.2339796; arXiv cs.IT (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

All mathematical definitions, algebraic identities, range reconstruction formulas, noise and
SNR/SINR optimality inequalities, and iterative sequence-design properties in **Sections II–IV**
of `arXiv:1312.2267v1` are formalized and proved in Lean 4 **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms:

- **Stripmap SAR Geometry & OFDM Signal Model (Sections II–III.A)**: Pythagorean slant-range
  geometry $R_m(\eta) = \sqrt{\bar{R}_m^2 + v_p^2 \eta^2}$, continuous-time cyclic-prefix OFDM
  waveforms with $T$-periodicity and interval non-vanishing, discrete-time unitary inverse DFT
  sampling, equivalence between the zero-head condition $s_0 = \dots = s_{M-2} = 0$ and
  simultaneous zero head and tail on the $(N+M-1)$-sample periodic extension, and isolation of
  the interference-free $N$-sample receiver window.
- **IRCI-Free Range Reconstruction (Section III.B, eqs. (8)–(16))**: Banded lower-triangular
  Toeplitz convolution matrix $\mathbf{H} \in \mathbb{C}^{N \times (N-M+1)}$, cyclic-shift DFT
  identity $S'_i = S_i \exp(j 2\pi i (M-1)/N)$, circular-convolution diagonalization
  $U_i = D_i S'_i + W_i$, exact noiseless recovery $\hat{d}_m = \sqrt{N} d_m$ and
  $\hat{g}_m = \sqrt{N} g_m$ without inter-range-cell interference (IRCI) for arbitrary pulse
  length $N_t = N - M + 1 \ge 1$, and zero transmitted energy redundancy.
- **Noise Enhancement, Constant-Modulus Optimality & SINR Bounds (Section III.B, eqs. (18)–(28))**:
  Exact row-energy characterization of the end-to-end linear noise operator, Cauchy–Schwarz
  lower bound $\sum_{i=0}^{N-1} |S_i|^{-2} \ge N^2$ under unit symbol energy, characterization
  $\xi = 1 \iff \forall i,\, |S_i| = 1/\sqrt{N}$ for the SNR degradation factor $\xi \in (0, 1]$,
  comparison with linear frequency modulation (LFM) sidelobe interference, and swath-width
  ($M$) independent lower bounds on $\mathrm{SNR}_m$ and $\mathrm{SINR}_{\mathrm{OFDM}}$.
- **Iterative Clipping and Filtering (ICF) Pulse Design (Section IV, eqs. (29)–(34))**:
  $L$-times oversampled discrete OFDM sequences with universal PAPR bounds
  $1 \le \mathrm{PAPR} \le N$, time- and frequency-domain filtering and amplitude clipping steps
  (including the frequency-domain modulus band $[\sqrt{P_{fav}}(1 - G_f), \sqrt{P_{fav}}(1 + G_f)]$),
  post-iteration zero-head projection and unit-energy normalization, and end-to-end synthesis
  feeding directly into the IRCI-free range reconstruction theorem.

**Empirical Simulation Section**: Section V of `arXiv:1312.2267v1` presents numerical Monte Carlo
trials ($5 \times 10^5$ runs) and simulated SAR point-spread and range-line imaging plots
(Figs. 3–10, Tables I–II) rather than mathematical theorems; those empirical plots lie outside
the formal theorem-proving scope.

## Formalization Notes

The following non-degeneracy hypotheses and modeling conventions are made explicit in Lean 4 to
match the paper's intended signal-processing regime:

- **Swath-independent strict lower bounds (Section III.B, eqs. (27)–(28))**: In `NoiseAndSINR.lean`
  (`noiseEnhancementSum_lt_of_minModulus`, `ofdmRangeSNR_gt_of_minModulus`,
  `ofdmMeanSINR_gt_of_minModulus`), the strict inequalities
  $\mathrm{SNR}_m > N |d_m|^2 / (\sigma^2 S_{\min}^{-2})$ (eq. (27)) and
  $\mathrm{SINR}_{\mathrm{OFDM}} > N \sigma_d^2 / (\sigma^2 S_{\min}^{-2})$ (eq. (28)) carry
  explicit positivity and non-vanishing hypotheses `0 < S_min`, `0 < sigmaSq`, and `d_m ≠ 0`
  (for eq. (27)) or `0 < sigmaDSq` (for eq. (28)), together with `[NeZero N]`. When $d_m = 0$
  (or $\sigma_d^2 = 0$), both sides vanish and the strict inequality degenerates to $0 < 0$;
  requiring `0 < S_min` ensures squaring and reciprocation strictly preserve $|S_i| > S_{\min}$.
- **Frequency-domain two-sided clipping modulus band (Section IV, eq. (34))**: In
  `SequenceDesign.lean` (`icfFreqClip`, `norm_icfFreqClip_mem_Icc`), the amplitude containment
  $|S_i^{(q+1)}| \in [\sqrt{P_{fav}^{(q)}}(1 - G_f), \sqrt{P_{fav}^{(q)}}(1 + G_f)]$ is proved
  under the explicit hypotheses `0 ≤ G_f`, `G_f ≤ 1`, and `S_check i ≠ 0`. The parameter range
  $0 \le G_f \le 1$ guarantees $0 \le \sqrt{P_{fav}^{(q)}}(1 - G_f) \le \sqrt{P_{fav}^{(q)}}(1 + G_f)$,
  while `S_check i ≠ 0` ensures the phase-normalization factor $\check{S}_i^{(q)} / |\check{S}_i^{(q)}|$
  in eq. (34) has unit modulus (at a zero bin $\check{S}_i^{(q)} = 0$, the ratio vanishes under
  Lean's division convention and lies strictly below $\sqrt{P_{fav}^{(q)}}(1 - G_f)$ whenever
  $P_{fav}^{(q)} > 0$ and $G_f < 1$).
- **Post-iteration normalization and end-to-end synthesis (Section IV)**: In `SequenceDesign.lean`
  (`icfDesignTimeSeq_energy_eq_one`, `icfDesignFreqSeq_energy_eq_one`,
  `icfDesign_end_to_end_irci_free`), unit-energy normalization after the post-iteration filter
  $\tilde{h}$ and subsequent frequency-domain equalization in eq. (13) assume positive
  active-segment energy `0 < icfPostEnergy M (icfPostFilter M (ofdmDiscreteSeq (icfIterate ...)))`
  and non-vanishing synthesized subcarrier weights `∀ i, icfDesignFreqSeq ... i ≠ 0`. These
  hypotheses isolate the non-degenerate operating regime targeted by the iterative algorithm rather
  than holding unconditionally for arbitrary initial vectors $S^{(0)}$ and clipping parameters.
- **Deterministic noise-operator and closed-form mean-SINR formulation (Section III.B, eqs. (18),
  (25)–(26), and (28))**: White-noise variance propagation through FFT, zero-forcing equalization,
  and IFFT leading to eq. (18) is formalized deterministically in `NoiseAndSINR.lean` via the exact
  row Euclidean energy $(A A^H)_{m,m} = N^{-1} \sum_{i=0}^{N-1} |S_i|^{-2}$ of the linear noise
  operator $A = F_N^H \mathrm{diag}((S')^{-1}) F_N$ (`rangeReconstructionNoiseMatrix_row_energy`),
  yielding output variance $(\sigma^2 / N) \sum_{i=0}^{N-1} |S_i|^{-2}$ for any white noise vector
  with covariance $\sigma^2 I_N$ without introducing a probability space. Likewise, the mean LFM
  sidelobe interference power $E[|\mathrm{I}_m|^2]$ (eq. (25)), mean LFM SINR
  $\mathrm{SINR}_{\mathrm{LFM}}$ (eq. (26)), and mean OFDM SINR $\mathrm{SINR}_{\mathrm{OFDM}}$
  (eq. (28)) are modeled directly by their closed-form deterministic expressions under the paper's
  uncorrelated range-cell convention $E[d_m d_m^*] = \sigma_d^2$.
- **Zero-forcing division and discrete treatment of Dirac-delta range compression (Section III.B,
  eqs. (13)–(17))**: Frequency-domain equalization in eq. (13) (`rangeChannelEst_eq`,
  `reconstructedRCS_eq`, `reconstructedRCS_noiseless`) carries the implicit non-vanishing divisor
  guard `∀ i, S i ≠ 0` (together with `c ≠ 0` in `reconstructedAzimuthRCS_noiseless`). The informal
  Dirac-delta display in eq. (17) is captured discretely through exact noiseless recovery of the
  azimuth-compensated range-cell coefficients $\hat{g}_m = \sqrt{N} g_m$
  (`reconstructedAzimuthRCS_noiseless`), without distributional formalization of
  $\delta(t - 2 R_m(\eta)/c)$.

## Module Map

| Module | Source Correspondence | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers.arxiv_1312_2267` | `paper.tex` (umbrella) | Root module importing and exporting all submodules |
| `Papers.arxiv_1312_2267.SignalModel` | Sections II–III.A, Fig. 1, eqs. (1)–(7) | SAR slant-range geometry, continuous/discrete OFDM signals, interval non-vanishing, zero-head property, received convolution window |
| `Papers.arxiv_1312_2267.RangeReconstruction` | Section III.B, eqs. (8)–(16) | Toeplitz matrix $\mathbf{H}$, cyclic-shift DFT diagonalization, exact IRCI-free range reconstruction, energy conservation |
| `Papers.arxiv_1312_2267.NoiseAndSINR` | Section III.B, eqs. (18)–(28) | Noise enhancement row energy, Cauchy–Schwarz constant-modulus optimality for $\xi$, LFM vs. OFDM SINR lower bounds |
| `Papers.arxiv_1312_2267.SequenceDesign` | Section IV, Fig. 2, eqs. (29)–(34) | Oversampled PAPR bounds, ICF clipping/filtering iteration, post-iteration normalization, end-to-end IRCI-free synthesis |
