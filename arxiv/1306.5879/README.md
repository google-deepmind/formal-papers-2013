# Stable Intersection of Middle-$\alpha$ Cantor Sets (`arXiv:1306.5879v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Pourbarat, *"Stable intersection of middle-$\alpha$ Cantor sets"*, `arXiv:1306.5879v2` (`H.tex`).

## Overview

This package formalizes the full proof of Pourbarat's construction of two middle-$\alpha$ Cantor sets $(C_\alpha, C_\beta)$ with parameters $p = \gamma^{40}$ and $q = \gamma^{31}$ ($\gamma = 1.0321$) that have stable intersection despite having Newhouse and lateral thickness products strictly below $1$. This resolves Problem 1 in the affirmative for two-branch affine regular Cantor presentations, establishes Proposition 1 (Moreira–Yoccoz recurrent compact set criterion, including the full $C^{1+\varepsilon}$ perturbation stability bridge) from first principles under standard Lean axioms, and proves Proposition 3 ($C_\alpha - \lambda C_\beta$ contains a nonempty open interval for every $\lambda \neq 0$).

## Main Results & Source Correspondence

| Source item (`H.tex`) | Lean declaration (`Papers.arxiv_1306_5879.*`) | Module |
| --- | --- | --- |
| §1 Definitions: regular/affine Cantor sets, $C_\alpha$, $\tau_L, \tau_R, \tau$, $C^{1+\varepsilon}$ closeness, stable intersection (lines 68–134) | `RegularCantorPresentation`, `RegularCantorPresentation.IsAffine`, `middleAlphaCantor`, `middleAlphaPresentation`, `leftThickness`, `rightThickness`, `newhouseThickness`, `IsCloseRegularCantor`, `HasStableIntersection` | `MiddleAlphaThickness.lean` |
| §1 Problem 1 (lines 161–165) | `problem1_affirmative_open_affine_set` | `MainResults.lean` |
| §2 Expanding maps of type $\Sigma$, limit geometries $k^{\underline{\theta}}$, renormalization $T_{\underline{a}}$, quotient space $\mathcal{C}$, recurrent compact set $\mathcal{L}$ (lines 182–260) | `TypeSigmaExpandingMap`, `TypeSigmaExpandingMap.limitGeom`, `TypeSigmaExpandingMap.renormWord`, `AffinePairQuotient`, `quotientRenormWord`, `IsRecurrentCompact` | `ExpandingMaps.lean`, `LimitGeometries.lean`, `AffineRenormalization.lean`, `ConfigurationSpace.lean`, `PresentationForward.lean`, `PresentationConverse.lean` |
| §2 Proposition 1 (lines 262–265) | `hasIntersectingLimitGeoms_of_isRecurrentCompact`, `hasIntersectingLimitGeoms_of_isClose_isRecurrentCompact`, `exists_isOpen_hasIntersectingLimitGeoms_of_isClose_isRecurrentCompact`, `hasStableIntersection_of_isRecurrentCompact_of_isAffine` | `PropositionOne.lean`, `StabilityBridge.lean`, `AffineStabilityBridge.lean` |
| §3 Theorem 1 & transferred operators (lines 273–394) | `relativeHomeomorph`, `transitionAffineEquiv_eq_of_isAffine`, `relativeHomeomorph_renormStep_of_isAffine` | `AffineRenormalization.lean`, `ConfigurationSpace.lean`, `MiddleAlphaQuotient.lean` |
| §4 Theorem 2 (lines 400–432) | `theorem2_middleAlpha_stableIntersection_small_thickness` | `MainResults.lean` |
| §4 Proposition 2 (lines 476–481) | `renormRightWord_renormLeftWord_eq`, `returnMap` | `ReturnMaps.lean` |
| §4 Lemma 1 (lines 536–537) | `lemma1_sliceIMinus_recurrent`, `lemma1_sliceIPlus_recurrent` | `RecurrentSlices.lean` |
| §4 Lemma 2 (line 692) | `lemma2_wings_recurrent` | `RecurrentWings.lean` |
| §4 Planar & quotient recurrence of $\mathcal{L}$ (lines 712–727) | `recurrentSetL_planar_recurrent`, `isRecurrentCompact_L_quot`, `init_zero_word_mem_interior_L_quot` | `RecurrentConstruction.lean`, `MiddleAlphaQuotient.lean` |
| §4 Proposition 3 (lines 731–733) | `proposition3_difference_contains_interval` | `MainResults.lean` |
| §4 Open Problem 1 (lines 736–740) | `omegaRegion`, `mem_omegaRegion_pParam_qParam`, `OpenProblem1Statement` | `MainResults.lean` |

## Module Structure

- `Papers/arxiv_1306_5879.lean`: Root umbrella module re-exporting all 26 formalization modules.
- `MiddleAlphaThickness.lean`: Regular Cantor presentations, middle-$\alpha$ Cantor sets, lateral/Newhouse thicknesses, Hausdorff dimension, and $C^{1+\varepsilon}$ closeness.
- `ExpandingMaps.lean`, `AffineRenormalization.lean`, `ConfigurationSpace.lean`: Type-$\Sigma$ expanding maps, subshift ultrametric, affine equivalence space, and relative configuration quotient $\mathcal{C}$.
- `PresentationForward.lean`, `PresentationConverseMap.lean`, `PresentationConverse.lean`: Equivalence between `RegularCantorPresentation` and `TypeSigmaExpandingMap` presentations.
- `PropositionOne.lean`: Unperturbed limit-geometry intersection for recurrent compact sets (Moreira–Yoccoz [MY] §2.3).
- `UniformPerturbationBounds.lean`, `LimitGeometries.lean`, `LimitDensitySeries.lean`, `LimitGeometryDistortion.lean`, `TransitionMaps.lean`, `TransitionInvariance.lean`, `SquareCoverings.lean`, `StabilityPerturbation.lean`, `StabilityBridge.lean`, `AffineStabilityBridge.lean`: Full $C^{1+\varepsilon}$ perturbation analysis and stability bridge proving stable intersection from a recurrent compact set in $\mathcal{C}$.
- `ReturnMaps.lean`, `RecurrentWords.lean`, `RecurrentSlices.lean`, `RecurrentWings.lean`, `RecurrentConstruction.lean`: Explicit parameters $\gamma = 1.0321$, $p = \gamma^{40}$, $q = \gamma^{31}$, return maps, covering geometry on the 14 squares, slice/wing recurrence, and planar recurrence of $\mathcal{L}$.
- `MiddleAlphaQuotient.lean`: Lift homeomorphism $\Sigma^- \times \Sigma'^- \times \mathbb{R}^* \times \mathbb{R} \simeq_t \mathcal{C}$, recurrent compact set `L_quot`, and initial word `(0^{27}, 0^{35})`.
- `SourceErrata.lean`: Compiling counterexamples for the two minor source statement slips in Section 2.
- `MainResults.lean`: Theorem 2, affirmative resolution of Problem 1, Proposition 3, and Open Problem 1.

## Formalization Notes

Two minor statement slips appear in Section 2 of `H.tex` (`arXiv:1306.5879v2`) and are documented with explicit counterexamples in `SourceErrata.lean` alongside their exact repairs used in all downstream proofs:

1. **Nonlinear transition map target (`H.tex:239-240`, `arXiv:1306.5879v2`):** The text defines the affine rescaling $F^{\underline{\theta}}$ directly onto $I(\theta_{-1}, \theta_0)$ rather than onto the limit-geometry image $k^{\underline{\theta}}(I(\theta_{-1}, \theta_0))$. For general non-affine type-$\Sigma$ expanding maps, `Papers.arxiv_1306_5879.errExpandingMap_rawTransition_ne` proves on the explicit nonlinear expanding map `Papers.arxiv_1306_5879.errExpandingMap` that the raw interval $I(\theta_{-1}, \theta_0)$ disagrees with the limit-geometry image needed for renormalization invariance. The formalization uses the sharp limit-geometry transition `TypeSigmaExpandingMap.transitionAffineEquiv` in `AffineRenormalization.lean` (which agrees with the raw interval affine map in the affine case).
2. **Quantifier order in recurrent compact sets (`H.tex:252-259`, `arXiv:1306.5879v2`):** The text writes that for every $u \in \mathcal{L}$ and *every* $(\ell, \ell')$ with $\ell + \ell' > 0$ there exist admissible words of lengths $(\ell, \ell')$ mapping $u$ into $\operatorname{int}(\mathcal{L})$, whereas the Moreira–Yoccoz criterion ([MY] §2.3) and the paper's own construction (matching `H.tex:513`) require *some* $(\ell, \ell')$ with $\ell + \ell' > 0$. `Papers.arxiv_1306_5879.not_universalRecurrentCompact_middleAlpha` proves that no nonempty compact set in the relative configuration space of any pair of middle-$\alpha$ presentations satisfies the universal $(\forall \ell, \ell')$ condition (for instance taking $(\ell, \ell') = (1, 0)$ repeatedly scales $s$ by $p$ out of any compact set). Using the standard existential `IsRecurrentCompact` definition in `ConfigurationSpace.lean`, all results of Section 2–4 hold without further modification.

## Source & Attribution

- **Title:** Stable intersection of middle-$\alpha$ Cantor sets
- **Authors:** M. Pourbarat
- **Copyright:** Original paper copyright © 2013 M. Pourbarat
- **Source:** https://arxiv.org/abs/1306.5879 (`arXiv:1306.5879v2`)
- **License:** Creative Commons Attribution 3.0 Unported (CC BY 3.0) — https://creativecommons.org/licenses/by/3.0/ (legalcode: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties (CC BY 3.0 §5):** The original work and this adaptation are provided on an "AS-IS" basis without representations or warranties of any kind.
- **Adaptation & Non-Endorsement:** This repository provides an AI-generated Lean 4 formalization adapting the mathematical definitions, statements, and proofs of the source paper into Lean 4. No endorsement by the original author is implied.
