# Phase retrieval from power spectra of masked signals (`arXiv:1303.4458v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bandeira, Chen, and Mixon, *"Phase retrieval from power spectra of masked signals"* (`arXiv:1303.4458v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Phase retrieval from power spectra of masked signals*
- **Author(s)**: Afonso S. Bandeira, Yutong Chen, Dustin G. Mixon
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1303.4458 (`arXiv:1303.4458v2`); arXiv math.FA (2013)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**:
  - **Section 1**: Discrete Fourier transform $F^*$ (`dftStar`), complex sinusoids $f_m$ (`sinusoid`), diagonal masks $D_k$ (`diagMask`), modulation matrix $E$ (`modulationMatrix`), primitive cube root $\omega = e^{2\pi i/3}$ (`omega3`), and the masked-DFT inner product identity (`dftStar_conjTranspose_diagonal_mulVec`).
  - **Section 2**: Cube-root polarization identity (`Eq. (1)`, `polarization_identity_complex`, `polarization_inner_eq`), phase propagation across connected components of non-orthogonal measurements (`orthogonal_vertex_card_lt_of_isFullSpark`, `hasInjectiveIntensities_maskEnsemble_of_isFullSpark`), spectral edge-expansion and component connectivity under edge/vertex deletion (`Lemma 1`, `edgeBoundary_card_ge_of_spectralGap`, `exists_connectedComponent_natCard_ge_of_deleteEdges`, `exists_induce_connectedComponent_natCard_ge_of_card_le`), Vandermonde characterization and deterministic construction of full-spark vertex frames (`Lemma 2`, `isFullSpark_vertexFrame_iff`, `deterministicMaskFreq`, `isFullSpark_vertexFrame_deterministicMaskFreq`), modulation trick (`Lemma 3`, `modulation_trick`, `modulation_mask_mem_maskEnsemble`), circulant-Kronecker mask graph (`Definition 4`, `maskGraph`, `isRegularOfDegree_maskGraph`, `adjMatrix_maskGraph_eq_kronecker`), and exact spectral gap formula via Fourier bias (`Lemma 5`, `spectralGap_maskGraph`).
  - **Section 3**: Symmetric mask-set Fourier bias inequality (`Eq. (4)`, `fourierBias_symmetricMaskSet_le_two_mul`), Bernoulli collision and cardinality concentration (`Lemma 6`, `noCollisions_prob_bound`), random-subset Fourier bias concentration (`Lemma 7`, `fourierBias_le_three_mul_sqrt_prob_bound`), complex Bernstein/Chernoff concentration (`Lemma 8`, `complex_bernstein_chernoff_bound`), spectral gap guarantee (`Theorem 9`, `spectralGap_symmetricMaskSet_ge_of_good_event`, `spectralGap_symmetricMaskSet_prob_bound`), $\mathcal{O}(\log M)$ injective Fourier mask ensemble (`Theorem 10`, `hasInjectiveIntensities_and_card_le_of_good_event`, `main_result_prob_bound`, `main_result_deterministicMaskFreq_prob_bound`), and volume-packing logarithmic lower bound (`Theorem 11`, `card_ge_log_div_of_spectralGap_gt`).
  - **Section 4**: Mathematical definitions and foundational identities used in the numerical algorithm (PhaseLift SDP feasibility `IsPhaseLiftFeasible` and rank-one outer-product identity `normSq_signalInner_eq_trace`, `isPhaseLiftFeasible_outerProd_self`; noisy polarized edge weights `noisyPolarizedWeight` and zero-noise exactness `noisyPolarizedWeight_zero_noise`; Cheeger conductance `cheegerConductance`; normalized graph Laplacian `normalizedGraphLaplacian`; connection Laplacian `connectionLaplacian`; and global-phase-invariant relative $\ell^2$ error `relativePhaseError`). Empirical simulation figures (`Figures 1–3`) reporting runtime and relative reconstruction error plots are outside the formal theorem scope.

## Module Map

- `Papers/arxiv_1303_4458.lean`: Top-level umbrella importing all modules below.
- `Papers/arxiv_1303_4458/Defs.lean`: Core definitions (`dftStar`, `sinusoid`, `diagMask`, `modulationMatrix`, `omega3`, `signalInner`, `vertexFrame`, `fourierBias`, `maskGraph`, `spectralGap`, `maskEnsemble`, `HasInjectiveIntensities`, `relativePhaseError`).
- `Papers/arxiv_1303_4458/PolarizationAndFrames.lean`: Cube-root polarization (`Eq. (1)`), phase propagation, full-spark vertex frames (`Lemma 2`), and the modulation trick (`Lemma 3`).
- `Papers/arxiv_1303_4458/SpectralConnectivity.lean`: Spectral edge-boundary expansion and giant connected component persistence under edge/vertex deletion (`Lemma 1`).
- `Papers/arxiv_1303_4458/MaskGraphSpectrum.lean`: Circulant-Kronecker spectral gap identity (`Lemma 5`).
- `Papers/arxiv_1303_4458/LowerBoundAndOperators.lean`: Volume-packing logarithmic lower bound (`Theorem 11`) and Section 4 SDP/Laplacian operators.
- `Papers/arxiv_1303_4458/ConcentrationBounds.lean`: Symmetric mask set (`Eq. (4)`), collision/size concentration (`Lemma 6`), Fourier bias concentration (`Lemma 7`), and complex Bernstein/Chernoff bound (`Lemma 8`).
- `Papers/arxiv_1303_4458/MainResults.lean`: Spectral gap guarantee (`Theorem 9`), $\mathcal{O}(\log M)$ injective Fourier mask ensemble (`Theorem 10`), and non-degenerate domain witness on $\mathbb{Z}_5$.

## Formalization Notes

- **`isFullSpark_vertexFrame_iff` (`Lemma 2`, `Papers/arxiv_1303_4458/PolarizationAndFrames.lean`)**: The formalization makes the standing non-degeneracy hypotheses $2 \le K$ and $2 \le M$ explicit (for $M = 1$, the $1 \times K$ vertex frame is the all-ones row vector, which is always full spark regardless of whether $\alpha_k \alpha_{k'}^{-1}$ is a root of unity), incorporates $\forall k,\, \alpha_k \ne 0$ into the equivalence, and states the root-of-unity condition using $M$-th roots of unity (matching the paper's proof, where "$m$th root of unity" in the statement of Lemma 2 is a minor typographical slip).
- **`noCollisions_prob_bound` (`Lemma 6`, `Papers/arxiv_1303_4458/ConcentrationBounds.lean`)**: In the collision union bound over $m \in \mathbb{Z}_M$, elements satisfying $m = -m$ (namely $m = 0$, and $m = M/2$ when $M$ is even) satisfy $\Pr(m \in B \land -m \in B) = p$ rather than $p^2$. Separating these at most two self-negating elements yields the explicit finite-$M$ failure probability bound $M p^2 + 3 p + 2 e^{-(c \log M)/12}$, preserving the asymptotic high-probability guarantee of Lemma 6.
