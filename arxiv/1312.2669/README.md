# DRSP: Dimension Reduction for Similarity Matching and Pruning of Time Series Data Streams (`arXiv:1312.2669`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical model, Multi-level Segment Mean (MSM)
dimension reduction operator, Pruning Lemma, DRSP algorithm, and space/time complexity bounds
from *DRSP : Dimension Reduction For Similarity Matching And Pruning Of Time Series Data
Streams* (`arXiv:1312.2669`), proved completely and unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom
axioms.

## Source & Attribution

- **Title**: *DRSP : Dimension Reduction For Similarity Matching And Pruning Of Time Series Data Streams*
- **Author(s)**: R H Vishwanath, T V Samartha, K C Srikantaiah, K R Venugopal, L M Patnaik
- **Copyright**: Copyright © 2013 R H Vishwanath, T V Samartha, K C Srikantaiah, K R Venugopal, L M Patnaik (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1312.2669 (`arXiv:1312.2669v1`); DOI: https://doi.org/10.5121/ijdkp.2013.3607
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every mathematical definition, equation, lemma, algorithmic specification, and complexity bound
in `paper.md` (Sections 4, 6.A, 6.B, Table 1, and the analytical
complexity and reduction-factor statements in Sections 7–8) is formalized inside
`namespace Papers.arxiv_1312_2669`. Empirical match-percentage measurements on external NYSE,
GPS, sensor, and synthetic datasets in Section 7 (`paper.md:243-347`) are experimental plots
and tables outside proof scope, though the exact integer reduction factors and dataset/window
sizes in Tables 2, 3, and 5 are formally verified.

Canonical upstream declarations reused directly:

- **Mathlib**: `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`),
  `Metric.closedBall` (`Mathlib.Topology.MetricSpace.Pseudo.Defs`),
  `sq_sum_le_card_mul_sum_sq` (`Mathlib.Algebra.Order.Chebyshev`), and
  `Asymptotics.IsBigO` (`Mathlib.Analysis.Asymptotics.Defs`).
- **Cslib**: `Cslib.Algorithms.Lean.TimeM` (`Cslib.Algorithms.Lean.TimeM`) for timed
  algorithmic cost accounting in Phase 1 (MSM) and Phase 2 (sliding-window pruning).
- **CslibFrontier**: `Cslib.CostIsBigO`
  (`CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`) for formal asymptotic
  complexity bounds.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_1312_2669.lean](Papers/arxiv_1312_2669/) | Public re-export umbrella for `Papers.arxiv_1312_2669`. |
| [Papers/arxiv_1312_2669/Defs.lean](Papers/arxiv_1312_2669/Defs.lean) | `drf`, `msmStep`, `msmLevel`, `msmLift`, `slidingWindow`, `reducedWindowSize`, `IsSimilarPair`, `HasSimilarRealization`, `Hypersphere` (backed by `Metric.closedBall` with canonical centroid/radius construction), `shouldPrune`, `BoundedObject`, and semantic API lemmas. |
| [Papers/arxiv_1312_2669/MSM.lean](Papers/arxiv_1312_2669/MSM.lean) | Exact reduced length and `DRF` space bounds (Eqs. (7)–(8)), 1-indexed recurrence matching Eq. (6), level telescoping/flattening to block size `s^l`, global mean preservation, Cauchy–Schwarz Euclidean/$L^2$ lower-bounding contraction, and Hilbert-space Pythagorean variance decomposition with monotone reconstruction error across levels. |
| [Papers/arxiv_1312_2669/Pruning.lean](Papers/arxiv_1312_2669/Pruning.lean) | Triangle-inequality distance lower bound, Pruning Lemma soundness (general `PseudoMetricSpace` and `EuclideanSpace ℝ (Fin d)`), necessary-and-sufficient tightness and strict-boundary sharpness in real normed spaces, sliding-window arrival updates, and exact filter-and-refine join soundness for DRSP Phase 2. |
| [Papers/arxiv_1312_2669/Complexity.lean](Papers/arxiv_1312_2669/Complexity.lean) | Timed Phase 1 (`msmLevelTimeM`, `msmLevelElemTimeM`) and Phase 2 (`pruneArrivalTimeM`, `pruneStreamTimeM`) algorithms via `Cslib.Algorithms.Lean.TimeM`, exact and `Cslib.CostIsBigO` bounds ($O(l \cdot n_1)$, sharpened $O(|T|)$ for $s \ge 2$, $O(\mathrm{DRF} \cdot |T|)$, $O(w \cdot d)$, $O(\mathrm{DRF} \cdot w \cdot d)$, and $O(\mathrm{DRF}^2 \cdot w \cdot d)$), `drsp_end_to_end`, non-degenerate 2D Euclidean witness `drsp_nonvacuity_witness`, Table 2/3/5 size verification, and Figure 5 source-note witness. |

## Source-to-Lean Correspondence

| Paper Reference (`paper.md`) | Lean Declaration(s) (`Papers.arxiv_1312_2669.*`) |
| :--- | :--- |
| §4 Sliding Window & shift-by-one update (`paper.md:88`) | `slidingWindow`, `slidingWindow_length_of_le`, `slidingWindow_getElem`, `slidingWindow_append_singleton`, `arrivalWindow_eq_tail_append` |
| §4 Similarity Matching & Join (`paper.md:90-91`) | `IsSimilarPair`, `HasSimilarRealization`, `isSimilarPair_symm`, `hasSimilarRealization_symm` |
| §6.A Eqs. (2)–(3) $\mathrm{MSM}_1$ (`paper.md:122-136`) | `msmStep`, `msmStep_length`, `msmStep_getElem` |
| §6.A Eqs. (4)–(6) Recursive $\mathrm{MSM}_l$ (`paper.md:137-156`) | `msmLevel`, `msmLevel_one_indexed_eq`, `msmLevel_getElem_eq_blockMean`, `msmLevel_add_levels` |
| §6.A Eqs. (7)–(8) Reduced length & DRF (`paper.md:158-166, 289, 310`) | `drf`, `msmLevel_length`, `msmLevel_length_le_drf_mul`, `msmLevel_length_eq_drf_mul`, `msmLevel_space_costIsBigO` |
| §6.A & §7 Pattern/mean/variance retention (`paper.md:164, 288, 346, 352`) | `msmLevel_sum_eq`, `msmLevel_mean_eq`, `msmLevel_euclidean_l2_lower_bound`, `msmLevel_pythagorean_variance`, `msmLevel_reconErrorSq_succ`, `msmLevel_reconErrorSq_mono`, `msmLevel_reconErrorSq_zero_iff` |
| §6.B Pruning Lemma (`paper.md:193-197`) | `Hypersphere`, `shouldPrune`, `pruning_dist_lower_bound`, `pruning_lemma`, `pruning_lemma_objects`, `pruning_lemma_euclidean_finset`, `shouldPrune_iff_forall_ball_gt`, `pruning_boundary_sharp` |
| Table 1 DRSP Algorithm & Phase 2 Filter-and-Refine (`paper.md:203-241`) | `arrivalCandidates`, `pruneCandidates`, `refineSimilar`, `drspPhase2_no_false_dismissals`, `drspPhase2_exact_join`, `drspPhase2_singleton_exact`, `drsp_end_to_end` |
| Abstract, §6.A, §8 MSM Time Complexity $O(l \cdot n_i)$ (`paper.md:10, 164, 379`) | `msmLevelTimeM`, `msmLevelTimeM_time_eq`, `msmLevelTimeM_time_le_mul_firstStage`, `msmLevelTimeM_mul_sub_one_le`, `msmLevelElemTimeM_time_le_three_mul`, `msmLevel_costIsBigO_levels_mul_segments`, `msmLevelElem_costIsBigO_linear` |
| Abstract, §7, §8 Pruning Time Complexity $O(w \cdot d)$ and $O(\mathrm{DRF} \cdot w \cdot d)$ (`paper.md:10, 297-299, 348, 380`) | `reducedWindowSize`, `pruneStreamTimeM`, `pruneStreamTimeM_time_le`, `pruneStream_costIsBigO_original`, `drspReducedPruning_time_le_drf_mul`, `drspReducedPruning_fullStream_time_le`, `drspReducedPruning_costIsBigO` |
| Non-degenerate witness & Tables 2, 3, 5 (`paper.md:259-284, 299, 335-342`) | `drsp_nonvacuity_witness`, `paper_tables_reduction_sizes` |

## Formalization Notes

1. **Figure 5 reduction parameters (`paper.md:175`, `arXiv:1312.2669`)**:
   In the prose example accompanying Figure 5, the paper states `seg_size = 4` and number of
   levels `l = 2` while reporting a compaction ratio of `1 : seg_size^l = 1 : 4` (reducing
   `1440` points to `360`). Under Equation (8) (`paper.md:161`), `seg_size = 4, l = 2` yields
   `DRF = 1 / 4^2 = 1 / 16` and `1440 / 16 = 90` points, whereas the reported `1 : 4` ratio
   (`360` points) is attained by `seg_size = 2, l = 2` (or `seg_size = 4, l = 1`). This
   arithmetic discrepancy is witnessed by
   `Papers.arxiv_1312_2669.fig5_reduction_ratio_discrepancy`.

2. **Table 1 Phase 1 loop counter indentation (`paper.md:215-220`, `arXiv:1312.2669`)**:
   In Table 1 Phase 1 step (b), `decrement k` is indented inside the `for each segment` loop
   rather than after `end for`. Decrementing `k` once per segment would halt prematurely
   whenever the segment count exceeds `MSM_levels`. The formalization (`msmLevel`,
   `msmLevelTimeM`) follows Equations (3)–(8) (`paper.md:134-162`), decrementing the level
   counter once per completed MSM stage.

3. **Table 1 Phase 2 candidate indices (`paper.md:226-241`, `arXiv:1312.2669`)**:
   In Table 1 Phase 2 step (d), the second pruning line repeats index `i` in place of `j`, and
   the `if`/`else` clause writes `{T_1[t+1], T_2[t+1]}` instead of the candidate pair under
   test. The formalization (`arrivalCandidates`, `pruneCandidates`, `drspPhase2_exact_join`)
   follows the mathematical formulation in Section 4 (`paper.md:88-91`) and Section 6.B
   (`paper.md:190-198`), applying the Pruning Lemma to every pair `(x_{t+1}, y_k)` and
   `(x_k, y_{t+1})` across the updated sliding windows (`t - wsize + 2 ≤ k ≤ t + 1`).

4. **Non-divisible stream lengths (`paper.md:283, 337-341`, `arXiv:1312.2669`)**:
   Consistent with Equations (2)–(8) (`paper.md:122-162`) and the entries `4400 / 27 = 162`,
   `4000 / 27 = 148`, `9000 / 27 = 333`, and `6000 / 27 = 222` in Tables 3 and 5, `msmStep`
   retains all `⌊|T| / seg_size⌋` complete equi-sized segments (note that Table 3 row 3 prints
   `69` where `4400 / 4^3 = 68.75`, rounding up from `68` complete segments). Exact mean
   conservation and Pythagorean variance identities explicitly include the divisibility
   hypothesis `segSize ^ levels ∣ stream.length`, while length, $L^2$ lower-bounding, and all
   time/space complexity bounds hold without any divisibility assumption.
