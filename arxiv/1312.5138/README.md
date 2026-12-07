# Locating Multiple Ultrasound Targets in Chorus (`arXiv:1312.5138v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, geometric and stochastic coverage analysis,
tracking algorithms, and time-slot scheduling of *Locating Multiple Ultrasound Targets in Chorus*
by Lei Song and Yongcai Wang (`arXiv:1312.5138v1`), verified under standard Lean axioms.

## Formalization Notes

Source inspected: Lei Song and Yongcai Wang, *Locating Multiple Ultrasound Targets in Chorus*,
`arXiv:1312.5138v1` (`chorus-2.tex`, submitted 2013-12-14; `v1` is the latest arXiv version).

During formalization of the compiled LaTeX source (`chorus-2.tex`), two algebraic discrepancies
were identified in closed-form display equations. In both cases, the underlying geometric and
probabilistic claims of the paper hold once the algebraic substitutions are repaired; both the
unedited formulas (shown not to hold as stated via counterexample satisfying all standing physical
assumptions) and the sharp amended statements are formalized in `Papers/arxiv-1312.5138/`.

---

### 1. Appendix Expansion of the Pairwise Blind-Region Area (Equation (2) and Equations (12)–(15))

- **Source location (`arXiv:1312.5138v1`)**: Section III-E, Equation (2) (`chorus-2.tex` lines
  612–620) together with Section IX ("Apendix"), Equations (12)–(15) (`chorus-2.tex` lines
  1196–1215).
- **Description of discrepancy**:
  For two concurrent targets $a, b \in \mathbb{R}^2$ separated by $d = d_{a,b}$ in the intermediate
  regime $\omega < d < 2r - \omega$ (with target $a$ placed at $(-d/2, 0)$ and target $b$ at
  $(d/2, 0)$), the blind region of $a$ caused by $b$ is bounded by the audible circle
  $(x + d/2)^2 + y^2 = r^2$, the perpendicular bisector $x = 0$, and the hyperbola branch
  $d_{a,x} - d_{b,x} = \omega$. In the Appendix (`chorus-2.tex` lines 1202–1215), four algebraic
  slips enter the closed-form expansion of $S_e$:
  1. Definition 1 (`chorus-2.tex` line 407) already defines $\omega = L_{\max} v_u$ in distance
     units, whereas Equations (13) and (15) multiply
     $\omega$ by $v_u$ a second time ($\omega v_u$).
  2. Even after normalizing $v_u = 1$ so $\omega v_u = \omega$, the hyperbola
     $d_{a,x} - d_{b,x} = \omega$ has foci $(\pm d/2, 0)$ with focal half-distance $c = d/2$,
     real semi-axis $a_h = \omega/2$, and conjugate semi-axis
     $b_{\mathrm{conj}} = \sqrt{(d/2)^2 - (\omega/2)^2}$, so its right branch is
     $x_{\mathrm{hyp}}(y) = \frac{\omega}{2}\sqrt{1 + \frac{y^2}{(d/2)^2 - (\omega/2)^2}}$.
     Equation (15) instead sets $b_h = d/2$ and
     $c_h = \sqrt{a_h^2 + b_h^2}$, and Equation (13) writes denominator
     $d^2 - \frac{1}{4}\omega^2 v_u^2$ in place of $\frac{1}{4}(d^2 - \omega^2)$.
  3. On the audible circle $(x + d/2)^2 + y^2 = r^2$, the rightmost abscissa is
     $x_{\mathrm{circ}}(y) = -d/2 + \sqrt{r^2 - y^2}$, so twice the horizontal slice width
     $2\bigl(x_{\mathrm{circ}}(y) - x_{\mathrm{hyp}}(y)\bigr)$ includes a $-d$ term
     ($2\sqrt{r^2 - y^2} - d - \omega\sqrt{1 + y^2 / ((d/2)^2 - (\omega/2)^2)}$) omitted in
     Equation (13).
  4. Solving $(x + d/2)^2 + y^2 = r^2$ simultaneously with $d_{b,x} = r - \omega$ yields
     $x + d/2 = \frac{d^2 + 2r\omega - \omega^2}{2d}$ and exact intersection ordinate
     $y_\beta = \sqrt{r^2 - \bigl(\frac{d^2 + 2r\omega - \omega^2}{2d}\bigr)^2}$, rather than
     Equation (14).

  Because of the omitted $-d$ term, the unedited Appendix formula over-subtracts $S_e$ and takes
  strictly negative values on valid physical configurations (for example $r = 3$, $\omega = 1$,
  $d = 3$, where $0 < \omega < d < 2r - \omega$, yielding `paperBlindArea 3 1 1 3 < 0`), whereas a
  Lebesgue area is non-negative.
- **Lean counterexamples**:
  - `Papers.arxiv_1312_5138.paperBlindArea_neg_counterexample` (`Papers/arxiv_1312_5138/BlindArea.lean`)
  - `Papers.arxiv_1312_5138.paperBlindArea_ne_blindArea` (`Papers/arxiv_1312_5138/BlindArea.lean`)
- **Sharp amended statement**:
  - `Papers.arxiv_1312_5138.blindArea_eq_repairedBlindArea` (`Papers/arxiv_1312_5138/BlindArea.lean`),
    together with monotonicity `Papers.arxiv_1312_5138.antitoneOn_repairedBlindArea` and boundary
    limits `Papers.arxiv_1312_5138.tendsto_repairedBlindArea_nhdsWithin_zero` and
    `Papers.arxiv_1312_5138.repairedBlindArea_eq_zero_of_two_mul_le`.

---

### 2. Poisson Mean Exponent and Audible-Radius Cap in Theorem 2 (Equation (6))

- **Source location (`arXiv:1312.5138v1`)**: Section IV-A2 Equation (4) (`chorus-2.tex` lines
  645–647), Section IV-B Equation (5), and Theorem 2, Equation (6) (`chorus-2.tex` lines 709–721).
- **Description of discrepancy**:
  Section IV-B substitutes the inscribed-disk TDR area bound from Equation (4)
  ($S^D_{a \leftarrow T} \ge \pi (d/2)^2 = \frac{\pi d^2}{4}$) into the homogeneous Poisson
  three-or-more receiver tail $1 - e^{-\mu}(1 + \mu + \mu^2 / 2)$ with intensity $\lambda$.
  1. Squaring $(d/2)^2 = d^2 / 4$ gives Poisson mean $\mu = \frac{\lambda \pi d^2}{4}$ and
     quadratic term $\frac{\mu^2}{2} = \frac{\lambda^2 \pi^2 d^4}{32}$, whereas Equation (5) and
     Theorem 2, Equation (6) write $\mu = \frac{\lambda \pi d^2}{2}$ and
     $\frac{\lambda^2 \pi^2 d^4}{8}$ (simplifying $(d/2)^2$ as $d^2/2$). Even when $0 < d < 2r$
     (for instance $\lambda = 1$, $r = 1$, $\omega = 1/2$, $d = 3/2 < 2r$, with targets at $(0, 0)$
     and $(8/5, 0)$ at distance $8/5 > d$), the entire audible disk has area $\pi r^2 = \pi$,
     whereas $\frac{\pi d^2}{2} = \frac{9\pi}{8} > \pi$, so the true probability of observing at
     least three receivers in the TDR is strictly smaller than the printed bound.
  2. In addition, the disk of radius $d/2$ centered at $x_a$ is contained in the audible disk of
     radius $r$ (Equation (4) and Theorem 2) only when $d \le 2r$; for $d > 2r$, the TDR is
     bounded by the audible disk of area $\pi r^2 < \pi (d/2)^2$.
- **Lean counterexamples**:
  - `Papers.arxiv_1312_5138.paperThreeReceiverLowerBound_gt_prob_tdr_counterexample`
    (`Papers/arxiv_1312_5138/LocatingConditions.lean`, giving a counterexample to the $\lambda \pi d^2 / 2$ exponent
    even under $0 < d < 2r$ on the canonical planar Poisson point process)
  - `Papers.arxiv_1312_5138.repairedThreeReceiverLowerBound_gt_prob_tdr_of_two_mul_lt`
    (`Papers/arxiv_1312_5138/LocatingConditions.lean`, establishing sharpness of $d \le 2r$)
- **Sharp amended statements**:
  - `Papers.arxiv_1312_5138.repairedThreeReceiverLowerBound_le_prob_tdr`,
    `Papers.arxiv_1312_5138.repairedThreeReceiverLowerBound_le_prob_tdr_of_pairwise_lt`, and
    `Papers.arxiv_1312_5138.repairedThreeReceiverLowerBound_le_poissonLaw_tdr`
    (`Papers/arxiv_1312_5138/LocatingConditions.lean`), proving the lower bound
    $1 - e^{-\lambda \pi d^2 / 4}\bigl(1 + \frac{\lambda \pi d^2}{4} + \frac{\lambda^2 \pi^2 d^4}{32}\bigr)$
    for all $0 \le d \le 2r$ (and the general radius-capped bound with $\min(r, d/2)$ for arbitrary
    $d \ge 0$).

## Source & Attribution

- **Title**: *Locating Multiple Ultrasound Targets in Chorus*
- **Author(s)**: Lei Song, Yongcai Wang
- **Copyright**: Copyright © 2013 Lei Song, Yongcai Wang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1312.5138 (`arXiv:1312.5138v1`); arXiv cs.IT (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiomatic Footprint

- **Formalized version**: `arXiv:1312.5138v1` (latest version on arXiv).
- **Axioms**: Proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero custom axioms and zero external megatheorems.
- **Carriers**: Formulated on canonical Euclidean, Lebesgue-measure, Poisson point-process, and
  geometric-graph carriers (`EuclideanSpace ℝ (Fin 2)`, `MeasureTheory.volume`,
  `TauCeti.Probability.IsPoissonRandomMeasure`, `MeasureTheory.Measure.poissonLaw`,
  `EuclideanGeometry.trilaterateThreeAnchors`, and `SimpleGraph.geometricGraph`).
- **Mathematical scope**: Covers all mathematical definitions, theorems, lemmas, closed-form
  geometric and stochastic derivations, and algorithmic specifications across Sections III–VI and
  the Appendix. Oscilloscope hardware traces (Sections III-C and VII-B) and MATLAB Monte Carlo
  simulation plots (Section VII-A) are empirical evaluations outside mathematical theorem scope.
  Two algebraic discrepancies in the printed closed-form displays (Appendix Equations (12)–(15)
  and Theorem 2 Equation (6)) are documented in `## Formalization Notes` alongside compiling
  counterexamples and sharp amended theorems. For Algorithm 1,
  `updateTargetParticleFilter` ranks particles in descending likelihood order (matching Sections
  V-A2, V-C1, and Fig. 8 `"top l particles with best likelihood"`, rather than line 8's `"ascending
  order"` phrasing) and leaves the unspecified `UpdatePDF` update abstract via arbitrary velocity
  and acceleration densities `p_v` and `p_a`.

## Section-to-Module Mapping

| Paper Section (`arXiv:1312.5138v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections III–VI & Appendix (Definitions) | [`Papers/arxiv_1312_5138/Defs.lean`](Papers/arxiv_1312_5138/Defs.lean) | `confidentSeparationDist`, `audibleRegion`, physical rising-edge comparator model `comparatorDetectedSorted` & `detectedTargets`, `CanDetectTwoTOAs`, `CanDetectAllTOAs`, `blindRegion`, `blindArea`, `paperBlindArea`, `repairedBlindArea`, `blindRegionSet`, `toaDetectableRegion`, `tdrArea`, `paperThreeReceiverLowerBound`, `repairedThreeReceiverLowerBound`, `IsHistoricallyConsistent`, `selfConsistencyResidual`, `updateTargetParticleFilter`, `particleFilterOperationCount`, `divideClosestTargets`, `lbtaSchedule` |
| Section III-D & III-E (Chorus Ranging & Theorem 1, Eq. (1)) | [`Papers/arxiv_1312_5138/Ranging.lean`](Papers/arxiv_1312_5138/Ranging.lean) | Two-target TOA detection `detectedTargets_pair_of_canDetectTwoTOAs`, triangle-inequality separation necessity `dist_targets_gt_of_canDetectTwoTOAs`, blind-region masking converse `mem_and_notMem_detectedTargets_of_mem_blindRegion`, multi-target sorted-distance chain equivalence `canDetectAllTOAs_iff_sortedByDist_isChain`, `detectedTargets_eq_sortedByDist_of_isChain` & `detectedTargets_eq_sortedByDist_of_canDetectAllTOAs`, Euclidean rigid-motion invariance `blindArea_congr_dist`, and half-disk bound `blindArea_le_half_pi_sq` |
| Section III-E (Eq. (2)) & Section IX (Appendix Eqs. (12)–(15) Closed-Form Area) | [`Papers/arxiv_1312_5138/BlindArea.lean`](Papers/arxiv_1312_5138/BlindArea.lean) | Exact closed-form slice-integration identity `blindArea_eq_repairedBlindArea`, monotonicity `antitoneOn_repairedBlindArea`, boundary limits `tendsto_repairedBlindArea_nhdsWithin_zero` ($\pi r^2 / 2$) and `repairedBlindArea_eq_zero_of_two_mul_le` ($0$), and counterexamples `paperBlindArea_neg_counterexample` & `paperBlindArea_ne_blindArea` |
| Section IV (Multi-Target TDR Bounds, Eqs. (3)–(5) & Theorem 2, Eq. (6)) | [`Papers/arxiv_1312_5138/LocatingConditions.lean`](Papers/arxiv_1312_5138/LocatingConditions.lean) | Multi-target union decomposition & subadditivity `blindAreaSet_le_sum_blindArea`, inscribed-disk inclusion `closedBall_half_subset_toaDetectableRegion` and area bound `pi_mul_half_sq_le_tdrArea` ($\pi (d/2)^2$), homogeneous planar Poisson tail `measureReal_three_le_homogeneous_planar`, amended Theorem 2 `repairedThreeReceiverLowerBound_le_prob_tdr` & `repairedThreeReceiverLowerBound_le_poissonLaw_tdr`, and counterexamples `paperThreeReceiverLowerBound_gt_prob_tdr_counterexample` & `repairedThreeReceiverLowerBound_gt_prob_tdr_of_two_mul_lt` |
| Section V (Anonymous-Distance Tracking, Eqs. (7)–(11), Algorithm 1, Lemma 1) & Section VI (`DivideClosestTargets`, Algorithm 2 & LBTA) | [`Papers/arxiv_1312_5138/TrackingAndScheduling.lean`](Papers/arxiv_1312_5138/TrackingAndScheduling.lean) | Historical-consistency soundness `isHistoricallyConsistent_of_dist_le`, exact non-collinear three-anchor trilateration recovery & zero-residual uniqueness `trilaterateThreeAnchors_exact_recovery`, particle filter likelihood maximization `updateTargetParticleFilter_maximizes_likelihood`, sharp `m ⌈log₂ m⌉` merge-sort comparison bound and `O(n N_c l log(N_c l))` asymptotic complexity `particleFilterOperationCount_isBigO`, `DivideClosestTargets` correctness `divideClosestTargets_isSeparatedPartition`, equivalence with proper vertex colorings of `SimpleGraph.geometricGraph` (`chromaticNumber_geometricGraph_eq_iInf_isSeparatedPartition`), end-to-end LBTA Poisson three-receiver TDR coverage `lbtaSchedule_slot_tdr_prob_ge`, and concrete multi-target realization `exists_chorus_tracking_and_scheduling_scenario` |
| Top-Level Export | [`Papers/arxiv-1312.5138.lean`](Papers/arxiv_1312_5138/) | Re-exports all modules of `Papers.arxiv_1312_5138` |
