# Congruence Successions in Compositions (`arXiv:1307.7390v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Toufik Mansour, Mark Shattuck, and Mark C. Wilson, *Congruence successions in compositions* (`arXiv:1307.7390v1`, `main.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms, on canonical carriers (`Composition n`, `Polynomial`, `PowerSeries`, and `MvPowerSeries`).

## Formalization Notes

All references below are to the compiled text of Toufik Mansour, Mark Shattuck, and Mark C. Wilson, *Congruence successions in compositions* (`arXiv:1307.7390v1`, `main.tex`, lines 1–502). Note that the formalization establishes Section 4's main asymptotic theorem via an alternative Perron-style uniqueness argument (`Papers.arxiv_1307_7390.denomPoly_eq_zero_of_norm_le`), bypassing the Section 4 sign typos and the circle-extremum heuristic noted below.

### Statement Discrepancies in Section 4 (`arXiv:1307.7390v1`)

1. **Modulus extrema on `|x| = r` for `1 + x^a - x^m`** (`main.tex`, Section 4, lines 317–321)
   - **Compiled statement**: The text states that for fixed `|x|`, `|1 + x^a - x^m|` is maximized when `x^a - x^m` is positive real and minimized when `x^a - x^m` is negative real, and further states that the maximum over `a` of this maximum occurs at `a = 1` (and similarly for the minimum).
   - **Note**: Neither statement holds in general on the circle `|x| = r` (`0 < r < 1`):
     - At `m = 2`, `a = 1`, `r = 1 / 2`, the value `x = 1 / 2` makes `x - x^2 = 1 / 4 > 0` with `|1 + x - x^2| = 5 / 4`, whereas `x = (1 + i * sqrt 63) / 16` satisfies `|x| = 1 / 2` and `|1 + x - x^2| = 11 / 8 > 5 / 4`.
     - At `m = 3`, `r = 7 / 10`, for every `x : ℂ` with `|x| = 7 / 10`, `|1 + x - x^3| < |1 + (-7 / 10)^2 - (-7 / 10)^3| = 1833 / 1000`, so the maximum modulus over `a ∈ {1, 2, 3}` on `|x| = 7 / 10` is not attained at `a = 1`.
   - **Lean witnesses** (`Asymptotics.lean`):
     - `Papers.arxiv_1307_7390.exists_norm_denomFactor_two_gt` (`|x| = 1/2`, `‖(denomFactor 2 1).eval (1/2)‖ < ‖(denomFactor 2 1).eval x‖`).
     - `Papers.arxiv_1307_7390.exists_norm_denomFactor_three_a_two_gt_a_one` (`∀ x, ‖x‖ = 7/10 → ‖(denomFactor 3 1).eval x‖ < ‖(denomFactor 3 2).eval (-(7/10))‖`).
   - **Amended route**: Rather than bounding `|1 + x^a - x^m|` by circle extrema in a Rouché argument, `Papers.arxiv_1307_7390.denomPoly_eq_zero_of_norm_le` proves directly for all `m ≥ 2` that `rho m` is the unique root of `denomPoly m` in `{z : ℂ | ‖z‖ ≤ rho m}` by applying the triangle inequality to the resolvent matrix determinant `(denomPoly m).eval z = (Matrix.of fun i j ↦ if i = j then 1 - z^m else -z^(i.1 + 1)).det`.

2. **Sign typos in Section 4 formulas** (`main.tex`, Section 4, lines 387, 407, 422)
   - **Line 387**: In the expansion of `|H_m(x) - h(x)|`, the denominators in both sums are printed as `1 - x^a + x^m` instead of `1 + x^a - x^m` (compare line 315, where `H_m(x) = 1 - ∑_{a=1}^m x^a / (1 + x^a - x^m)`).
     - **Lean witness** (`Asymptotics.lean`): `Papers.arxiv_1307_7390.denomFactorReal_two_one_sign_ne` (`1 - (1/2)^1 + (1/2)^2 ≠ (denomFactorReal 2 1).eval (1/2)`).
     - **Verified bound**: Using the intended denominator `1 + x^a - x^m`, `Papers.arxiv_1307_7390.one_sub_pow_sub_pow_pos` proves `0 < 1 - (7/10)^a - (7/10)^m` for `1 ≤ a`, `7 ≤ m`, and `Papers.arxiv_1307_7390.carlitz_tail_bound` confirms `∑' k, (7/10)^(k + 8) / (1 - (7/10)^8) < 0.204`.
   - **Line 407**: The numerator of `F_2(x, 1, 0)` is printed as `1 + x + x^2` instead of `1 + x - x^2` (compare Section 3, line 267, which prints `F(x, 1, 0) = (1 + x - x^2) / ((1 - x^2)^2 - x^3)`).
     - **Lean witness & amended identity** (`Asymptotics.lean`): `Papers.arxiv_1307_7390.parityAltSeries_mul_denomPolyReal_two_ne_plus` shows `noMCongrSeries 2 * (1 - 2 * X^2 - X^3 + X^4) ≠ 1 + X + X^2`, while `Papers.arxiv_1307_7390.parityAltSeries_mul_denomPolyReal_two` and `Papers.arxiv_1307_7390.parityAltCount_isEquivalent` prove the exact identity with numerator `1 + X - X^2` and the resulting asymptotic equivalence.
   - **Line 422**: The `a = 2` term inside `F_2(x, y, q) = (1 - ...)^{-1}` is printed with a plus sign `+ x^2 y / (1 - x^2 - x^2 y (q - 1))` instead of `- x^2 y / (1 - x^2 - x^2 y (q - 1))` (the expanded rational form on line 423 and Eq. (7) on line 185 match the subtracted term).
     - **Lean witness & amended identity** (`Asymptotics.lean`, `GeneratingFunctions.lean`): `Papers.arxiv_1307_7390.denomPolyTwoBivar_sign_mismatch` separates the two expressions at `(x, y, q) = (1/2, 1, 0)`, while `Papers.arxiv_1307_7390.paritySeries_mul_denom` proves the cleared-denominator identity matching line 423 and Eq. (7).

3. **Singular locus of the trivariate denominator `H_2(x, y, q)`** (`main.tex`, Section 4, lines 427–435)
   - **Compiled statement**: Lines 427–429 state that one can check that the partial derivatives `H_x, H_y, H_q` never vanish simultaneously, so that the variety defined by `H_m` is smooth everywhere.
   - **Note**: For `m = 2`, `H_2(x, y, q) = (1 - x^2)^2 - x^3 y^2 - x y (1 - x^2)(1 + x) q + x^3 y^2 q^2` vanishes simultaneously with all three partial derivatives `∂H_2/∂x`, `∂H_2/∂y`, `∂H_2/∂q` along the two complex lines `(1, 0, q)` and `(-1, 0, q)` (`{(±1, 0, q) : q ∈ ℂ}`). Conversely, no other point of `ℂ³` makes all four quantities vanish simultaneously, so smoothness holds away from these two `y = 0` lines (which lie outside the minimal-singularity critical point relevant to multivariate coefficient extraction).
   - **Lean witnesses** (`Asymptotics.lean`): `Papers.arxiv_1307_7390.denomPolyTwoBivar_singular_locus_iff` proves that `H_2` and all three partial derivatives vanish simultaneously at `(x, y, q) : ℂ³` if and only if `(x = 1 ∨ x = -1) ∧ y = 0` (and `Papers.arxiv_1307_7390.denomPolyTwoBivar_singular_locus` records the `(1, 0, q)` line directly).

## Source & Attribution

- **Title**: Congruence successions in compositions
- **Authors**: Toufik Mansour, Mark Shattuck, and Mark C. Wilson
- **Copyright**: Copyright © 2013 Toufik Mansour, Mark Shattuck, and Mark C. Wilson (retained under CC BY 3.0; no explicit copyright notice was supplied in the source LaTeX)
- **Source**: [https://arxiv.org/abs/1307.7390](https://arxiv.org/abs/1307.7390) (`arXiv:1307.7390v1`, published 2013-07-28; no DOI supplied)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided without warranties; see Sections 5 and 6 of the CC BY 3.0 legal code at [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-1307.7390.lean`, `Papers/arxiv-1307.7390/*.lean`, and `Papers/arxiv-1307.7390/README.md`) is an AI-generated adaptation that translates and formalizes the mathematical definitions, statements, and proofs of `arXiv:1307.7390v1` in Lean 4, with explicit hypotheses, verified bounds, and compiled-source discrepancy notes recorded in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Boundaries

This formalization covers all compiled results in `main.tex` (lines 1–502, stopping strictly at `\end{document}`), within the following boundaries:

- **Combinatorial proofs in Section 3 (`ParityAlternating.lean`)**: Theorem 5, Proposition 6, Proposition 7, and Corollary 8 are proved faithfully on `Composition n` by first-part parity decomposition, constructive alternating-block bijections, and recurrence/binomial identities. In `countParity_two_mul_zero_all`, the `d = 0` case is stated explicitly rather than via negative binomial index conventions. The secondary combinatorial proofs via last-part `1`/`2` refinement sets (lines 197–226) and Type A / Type B colored compositions (lines 278–289) are not formalized separately.
- **Cleared-denominator form in Remark 3 (`GeneratingFunctions.lean`)**: The second `m = 1` generating-function identity (`mCongrSeries_one_alt`) is formalized in cleared-denominator form `gfQ K * mCongrSeries K 1 = gfQ K + (1 - gfX K) * Ring.inverse (1 - gfX K - gfX K * gfY K * gfQ K) - 1`, matching the formal power series identity while avoiding formal division by `q` at `q = 0`.
- **Dominant singularity proof and numerical bounds in Section 4 (`DominantRoot.lean`, `Asymptotics.lean`)**: Uniqueness of the positive dominant simple pole `rho m` on `{z : ℂ | ‖z‖ ≤ rho m}` is proved unconditionally for all `m ≥ 2` via a Perron-style matrix norm argument (`denomPoly_eq_zero_of_norm_le`) and polar singularity transfer (`noMCongrCount_isEquivalent`) rather than Rouché's theorem on the Carlitz degree-7 truncation $S_7$ and numerical circle evaluations for $m < 7$ (lines 366–398). For Theorem 9 (`m = 2`), we prove exact symbolic asymptotics (`parityAltCount_isEquivalent`, `parityAltCount_isEquivalent_HReal`) together with verified rigorous intervals (`inv_rho_two_bounds`: `1.490215 < (rho 2)⁻¹ < 1.490217`, `asympConst_two_bounds`: `0.64363 < 1 / (-rho 2 * deriv (HReal 2) (rho 2)) < 0.64365`) rather than 4-digit rounded decimals. The multivariate analytic-combinatorics sketch for `F_2(x, y, q)` using Sage/`amgf` (lines 419–435) is not formalized, beyond the cleared-denominator trivariate rational identity (`paritySeries_mul_denom`) and a complete characterization of the singular locus `{(±1, 0, q) : q ∈ ℂ}` (`denomPolyTwoBivar_singular_locus_iff`, `denomPolyTwoBivar_singular_locus`).

## Module Structure

All declarations live in `namespace Papers.arxiv_1307_7390` and are re-exported by [Papers/arxiv-1307.7390.lean](Papers/arxiv_1307_7390/):

| Module | Paper sections / labels | Main declarations |
|:--- |:--- |:--- |
| [Successions.lean](Papers/arxiv_1307_7390/Successions.lean) | Sec. 1–3 (lines 67–148, 266–276) | `congrSuccessions`, `mCongrSuccessions`, `paritySuccessions`, `IsParityAlternating`, `IsCarlitz`, `countCongr`, `countCongrFirst`, `countMCongr`, `countParity`, `parityAltCount`, `noMCongrCount`, `carlitzCount`, `countCongrFirst_add_mod`, `countCongrFirst_succ_length`, `mCongrSuccessions_eq_zero_iff_isCarlitz_of_lt` |
| [PeriodicSystems.lean](Papers/arxiv_1307_7390/PeriodicSystems.lean) | Sec. 2 (Lemma 1, Theorem 2, Corollary 3, lines 83–145) | `congrFirstSeries`, `congrGroupSeries`, `congrSeries`, `mCongrSeries`, `paritySeries`, `residueRep`, `complete_residue_gcd_cosets`, `lemma01_periodic_system_mul`, `lemma01_periodic_system`, `congrSeries_eq`, `mCongrSeries_eq` |
| [GeneratingFunctions.lean](Papers/arxiv_1307_7390/GeneratingFunctions.lean) | Sec. 2–4 (Corollary 4, Remarks 1–3, Eq. (6), Eq. (7), lines 147–188, 228–236, 266–270, 314, 420–425) | `carlitzSeries`, `compCountSeries`, `noMCongrPowerSeries`, `parityAltPowerSeries`, `evalQZero`, `carlitzSeries_coeff_eq_mCongrSeries`, `tendsto_evalQZero_mCongrSeries_eq_carlitzSeries`, `carlitzSeries_eq_inverse_tsum`, `evalQOne_congrSeries`, `carlitz_sum_equiv`, `carlitzSeries_eq_carlitz_sum`, `mCongrSeries_one_mul_denom`, `mCongrSeries_one_alt`, `paritySeries_mul_denom`, `evalQZero_paritySeries_mul_denom`, `noMCongrPowerSeries_eq`, `noMCongrPowerSeries_mul_denom`, `parityAltPowerSeries_mul_denom` |
| [ParityAlternating.lean](Papers/arxiv_1307_7390/ParityAlternating.lean) | Sec. 3 (Theorem 5, Proposition 6, Proposition 7, Corollary 8, lines 189–302) | `countParityInt`, `countParityInt_rec`, `countParity_rec_two_le`, `countParity_rec_nat`, `countParity_two_mul_zero`, `countParity_two_mul_zero_all`, `countParity_two_mul_add_one_zero`, `parityAltCount_four`, `parityAltCount_rec_nat`, `parityAltCount_rec`, `parityAltCount_two_mul`, `parityAltCount_two_mul_add_one` |
| [DominantRoot.lean](Papers/arxiv_1307_7390/DominantRoot.lean) | Sec. 4 (Asymptotics, lines 308–338) | `denomFactor`, `denomFactorReal`, `numPoly`, `numPolyReal`, `denomPoly`, `denomPolyReal`, `denomPolyRat`, `HComplex`, `HReal`, `denomPoly_natDegree_le`, `denomPolyRat_natDegree_le`, `HReal_strictAntiOn`, `HReal_succ_lt`, `existsUnique_root_HReal`, `rho`, `rho_succ_lt`, `rho_le_rho_two`, `rho_isAlgebraic`, `minpoly_rho_natDegree_le`, `rho_two_tight_bounds`, `rho_two_lt`, `noMCongrSeries`, `noMCongrSeries_mul_denomPolyReal`, `noMCongrSeries_map_mul_denomPoly` |
| [Asymptotics.lean](Papers/arxiv_1307_7390/Asymptotics.lean) | Sec. 4 (Theorem 9, lines 387–436, plus Section 4 witnesses) | `denomPoly_eq_zero_of_norm_le`, `denomPolyReal_derivative_eval_rho`, `denomPoly_derivative_eval_rho_ne_zero`, `exists_radius_gt_rho_denomPoly_ne_zero`, `noMCongrCount_isEquivalent`, `parityAltSeries_mul_denomPolyReal_two`, `parityAltCount_isEquivalent`, `parityAltCount_isEquivalent_HReal`, `inv_rho_two_bounds`, `asympConst_two_bounds`, `carlitz_tail_bound`, `one_sub_pow_sub_pow_pos`, `denomPolyTwoBivar`, `denomPolyTwoBivar_singular_locus_iff`, `denomPolyTwoBivar_singular_locus` |

## Reusable Infrastructure Used

- `Mathlib`: integer compositions (`Mathlib.Combinatorics.Enumerative.Composition`), formal power series and multivariate power series (`Mathlib.RingTheory.PowerSeries`, `Mathlib.RingTheory.MvPowerSeries`), complex Taylor series (`Mathlib.Analysis.Complex.TaylorSeries`), and asymptotic equivalence (`Mathlib.Analysis.Asymptotics.AsymptoticEquivalent`).
- `TauCeti`: analyticity on open discs and coefficient restriction for formal power series (`TauCeti.RingTheory.PowerSeries.OpenDisc.Eval`, `TauCeti.RingTheory.PowerSeries.Radius`).

## Verification Summary

All modules build with zero warnings and zero `sorry` under `warningAsError = true`, pass static hygiene checks, the standard Lean linter suite (`runLinter`), `module-system`, and axiom verification (`#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound`). See `## Formalization Notes` for compiled-source Section 4 statement notes and Lean witnesses.
