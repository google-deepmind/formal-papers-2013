# Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$

> This formalization is of the published version of the paper (DOI `10.4086/toc.2013.v009a027`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Satisfying Degree- $d$ Equations over GF[2] ${n}$*
- **Author(s)**: Johan Håstad
- **Copyright**: Copyright © Johan Håstad (retained under CC BY 3.0).
- **Source**: `toc-v009a027`; DOI: https://doi.org/10.4086/toc.2013.v009a027; Theory of Computing
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, theorems, examples, and the Appendix A proof of Johan Håstad's paper *"Satisfying Degree-$d$ Equations over $\mathrm{GF}[2]^n$"* (Theory of Computing, 2013; `doi:10.4086/toc.2013.v009a027`) in Lean 4 (`v4.36.0`) inside `namespace Papers.toc_v009a027`, exported via `Papers.toc_v009a027`.

All results — including Viola's pseudorandom generator for low-degree $\mathrm{GF}[2]$ polynomials (Theorem 4.2), the satisfaction density bound with affine factors and its tightness witness (Theorem 2.2 / Appendix A), the deterministic polynomial-time approximation algorithms (Theorems 3.1 and 4.1), the general folded Long Code PCP test $T_{P, D}$ (Lemmas 4.5 and 4.6), and all hardness and MAX-CSP consequences (Theorems 3.2, 4.3, 4.4, 5.1, 5.2, and 5.3) — are proved unconditionally under standard Lean axioms.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/toc_v009a027/Defs.lean) | `MAX-d-EQ` (`PolyEq`, `PolySystem`, `GapMaxDEq`), `MAX-P` (`LitCSP`, `GapMaxPred`), $r(P)$ (`randomSatProb`), $P^L$ (`liftPred`), approximation resistance (`IsApproxResistant`, `IsApproxResistantSat`), $P_d$ (`hastadBasePred`), $Q_d = P_d^L$ (`hastadPred`), and `satThreshold d = 2 ^ (1 - d) - 2 ^ (1 - 2 * d)`. |
| [ViolaPRG.lean](Papers/toc_v009a027/ViolaPRG.lean) | Unconditional proof of Viola's bias bound for $d$ independent small-bias generators and explicit polynomial-time PRG `violaMasks` built on `Cslib.BitString.poweringMasks` (Theorem 4.2). |
| [AffineFactors.lean](Papers/toc_v009a027/AffineFactors.lean) | `gf2Weight`, affine maps/equivalences, multi-form straightening, Schwartz–Zippel over $\mathrm{GF}[2]$ (Theorem 2.1), affine divisibility characterization (eq. 4.1), and affine flat indicators. |
| [FlatGeometry.lean](Papers/toc_v009a027/FlatGeometry.lean) | Slice trichotomy, parallel-flat union, codimension-1 containment, and flat translate lemmas supporting Appendix A. |
| [ThreeSliceCaseII.lean](Papers/toc_v009a027/ThreeSliceCaseII.lean) | Case (3,3)-II-B ($a \neq b$, for $d = 3$ and $d \ge 4$) of the three-slice reduction in Theorem 2.2. |
| [ThreeSliceCaseI.lean](Papers/toc_v009a027/ThreeSliceCaseI.lean) | Full three-slice reduction (8 non-transverse cases, Case (3,3)-I, Case (3,3)-II-A, and delegation to Case (3,3)-II-B). |
| [DensityBound.lean](Papers/toc_v009a027/DensityBound.lean) | Joint double strong induction proving Theorem 2.2 (`gf2Weight_ge_satThreshold_of_noAffineFactor`, `theorem_2_2`) and its sharpness witness $x^\alpha (x^\beta + x^\gamma)$ (`theorem_2_2_sharp`). |
| [ImperfectCompleteness.lean](Papers/toc_v009a027/ImperfectCompleteness.lean) | Canonical multilinear reducer, deterministic greedy $2^{-d}$-approximation (`greedyPolySolver`, Theorem 3.1), and $d$-wise product reduction from `GapExactThreeLin_npHard` (Theorem 3.2). |
| [DenseWitness.lean](Papers/toc_v009a027/DenseWitness.lean) | Polynomial-time self-reduction witness finder `denseSolveWitness` for `Cslib.Complexity.XORSAT.Dense`. |
| [AffineElim.lean](Papers/toc_v009a027/AffineElim.lean) | Eq. (4.1) implied-affine detector (`findImpliedAffine`), degree-capped elimination loop (`elimAffineLoopD`), and back-substitution (`backSubst`). |
| [SatisfiableAlg.lean](Papers/toc_v009a027/SatisfiableAlg.lean) | Polynomial-time back-substitution, factored-degree preservation, and deterministic derandomized solver `satPolySolver` proving Theorem 4.1 and the algorithmic half of Theorem 5.3. |
| [LiftedPCP.lean](Papers/toc_v009a027/LiftedPCP.lean) | Folded Long Code test $T_{P, D}$ completeness (Lemma 4.5), cutoff-free spectral soundness with exact constant $\frac{2e(1 - m_D)}{\max(1, k) 4^k}\varepsilon^2$ (Lemma 4.6), and unweighted polynomial-time reduction (`gapMaxPred_liftPred_npHard`). |
| [InapproxAndCSP.lean](Papers/toc_v009a027/InapproxAndCSP.lean) | Theorems 5.1, 5.2, 4.4 (explicit $D_d$ with $m_{D_d} \le 1/2$), 4.3, 5.3, concrete example $x_1(x_2 x_3 + x_4 x_5) = 1$, and formal witness for the Theorem 5.3 typographical slip. |
| [toc_v009a027.lean](Papers/toc_v009a027/) | Top-level umbrella export. |

## Paper-to-Lean Map

| Paper Item | Lean Declaration (`namespace Papers.toc_v009a027`) |
| :--- | :--- |
| Theorem 2.1 (Schwartz–Zippel over $\mathrm{GF}[2]$) | `theorem_2_1` ([AffineFactors.lean](Papers/toc_v009a027/AffineFactors.lean)) |
| Theorem 2.2 & Appendix A sharpness | `gf2Weight_ge_satThreshold_of_noAffineFactor`, `theorem_2_2`, `theorem_2_2_sharp` ([DensityBound.lean](Papers/toc_v009a027/DensityBound.lean)) |
| Definitions 2.3 & 2.4 (Approximation resistance) | `IsApproxResistant`, `IsApproxResistantSat`, `randomSatProb_liftPred` ([Defs.lean](Papers/toc_v009a027/Defs.lean)) |
| Theorem 3.1 (Imperfect-completeness algorithm) | `theorem_3_1`, `theorem_3_1_optVal` ([ImperfectCompleteness.lean](Papers/toc_v009a027/ImperfectCompleteness.lean)) |
| Theorem 3.2 (Imperfect-completeness hardness) | `gapMaxDEq_npHard`, `theorem_3_2` ([ImperfectCompleteness.lean](Papers/toc_v009a027/ImperfectCompleteness.lean)) |
| Section 4.1 eq. (4.1) & affine elimination | `affine_divides_iff` ([AffineFactors.lean](Papers/toc_v009a027/AffineFactors.lean)), `elimAffineLoop_spec`, `computableInPolyTime_elimAffineLoopD` ([AffineElim.lean](Papers/toc_v009a027/AffineElim.lean)) |
| Theorem 4.1 (Satisfiable `MAX-d-EQ` algorithm) | `theorem_4_1`, `satPolySolver_countSat_ge_of_factored` ([SatisfiableAlg.lean](Papers/toc_v009a027/SatisfiableAlg.lean)) |
| Theorem 4.2 (Viola's PRG) | `violaMasks_fools_lowDegree`, `theorem_4_2` ([ViolaPRG.lean](Papers/toc_v009a027/ViolaPRG.lean)) |
| Theorem 4.3 (Satisfiable `MAX-d-EQ` hardness) | `gapMaxDEq_sat_npHard`, `theorem_4_3` ([InapproxAndCSP.lean](Papers/toc_v009a027/InapproxAndCSP.lean)) |
| Theorem 4.4 (Hardness of $Q_d = P_d^L$) | `maxNonTrivialBias_hastadDist_le`, `theorem_4_4` ([InapproxAndCSP.lean](Papers/toc_v009a027/InapproxAndCSP.lean)) |
| Lemma 4.5 (Completeness of $T_{P, D}$) | `liftedTestProb_longCode`, `lemma_4_5` ([LiftedPCP.lean](Papers/toc_v009a027/LiftedPCP.lean)) |
| Lemma 4.6 (Soundness of $T_{P, D}$) | `lemma_4_6`, `gapMaxPred_liftPred_npHard` ([LiftedPCP.lean](Papers/toc_v009a027/LiftedPCP.lean)) |
| Theorem 5.1 (General resistance of $P^L$) | `theorem_5_1` ([InapproxAndCSP.lean](Papers/toc_v009a027/InapproxAndCSP.lean)) |
| Theorem 5.2 (Satisfiable resistance of $P^L$) | `theorem_5_2` ([InapproxAndCSP.lean](Papers/toc_v009a027/InapproxAndCSP.lean)) |
| Theorem 5.3 (Factored-polynomial separation) | `theorem_5_3`, `example_theorem_5_3` ([InapproxAndCSP.lean](Papers/toc_v009a027/InapproxAndCSP.lean)) |

## Formalization Notes

1. **Theorem 5.3 complexity-assumption typo (Theorem 5.3)**: The source states that under the hypotheses of Theorem 5.3, "$P^L$ is approximation resistant but not approximation resistant on satisfiable instances, unless $NP \neq P$." As the proof immediately confirms (running the polynomial-time algorithm of Theorem 4.1 distinguishes satisfiable instances from instances of value at most $r(P) + \varepsilon$), the intended hypothesis is "unless $P = NP$." Our formalized `Papers.toc_v009a027.theorem_5_3` proves `¬ IsApproxResistantSat (liftPred P)` under `P enc ≠ NP enc`, and `Papers.toc_v009a027.theorem_5_3_typo_witness` formally verifies that assuming $P = NP$ (`∀ α enc, P enc = NP enc`) makes `IsApproxResistantSat (liftPred P)` hold for every predicate $P$.
2. **Alternative proof of Theorem 2.2 (Appendix A)**: Rather than following Appendix A's inductive factorization argument verbatim, the formalization establishes Theorem 2.2 via an alternative, self-contained double strong induction on $(d, n)$ (degree and number of variables): it selects a minimum-weight hyperplane $x_0$ and carries out a three-slice affine flat analysis in `ThreeSliceCaseI`, `ThreeSliceCaseII`, and `DensityBound` to prove `gf2Weight_ge_satThreshold_of_noAffineFactor` and `theorem_2_2`.
