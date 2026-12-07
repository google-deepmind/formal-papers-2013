# Formalization of arXiv:1307.0638 — *Hyers--Ulam stability of derivations and linear functions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All formalizable theorem, lemma, and corollary statements in Zoltán Boros and Eszter Gselmann,
*Hyers--Ulam stability of derivations and linear functions* (`main.tex`,
`arXiv:1307.0638v1`, submitted 2013-07-02; journal DOI `10.1007/s00010-010-0026-1`, published 2010), hold faithfully as
formalized. There is one proof-step discrepancy in Section 2, documented below with a compiling Lean
counterexample and its full $S_n$-symmetrized repair.

### 1. Non-symmetry of the cyclic-shift average in the proof of Lemma 2.1

- **Source location**: `main.tex`, lines 371–382 (`arXiv:1307.0638v1`,
  Section 2, proof of Lemma 2.1).
- **Note**: In the case $n, m > 0$ (assuming $n > m$), the proof defines
  $$H(x_1, \dots, x_n) = f(x_1 \cdots x_n) - \frac{1}{n} \sum_{\text{cyclic shifts}}
    x_{s+1} \cdots x_{s+n-m}\, g(x_{s+n-m+1} \cdots x_{s+n})$$
  and asserts (lines 380–381) that additivity of $f$ and $g$ makes $H$ a symmetric and $n$-additive
  function. While $H$ is indeed $n$-additive and has diagonal
  $H(x, \dots, x) = f(x^n) - x^{n-m} g(x^m)$, averaging over the $n$ cyclic shifts only guarantees
  cyclic invariance; it fails full $S_n$-symmetry whenever $n \ge 4$ and $2 \le m \le n - 2$. For
  example, when $n = 4$ and $m = 2$, transposing coordinates $2$ and $3$ sends the summand
  $x_1 x_2 g(x_3 x_4)$ to $x_1 x_3 g(x_2 x_4)$, which is absent from the four cyclic shifts.
- **Lean counterexample**: `Papers.arxiv_1307_0638.cyclicH` and
  `Papers.arxiv_1307_0638.not_isSymmetric_cyclicH_finFour` in
  `Papers/arxiv_1307_0638/AdditiveInequalities.lean` construct an additive endomorphism
  $g \colon \mathbb{R} \to^+ \mathbb{R}$ with $g(1) = 0$ and $g(\sqrt{2}) = 1$ (from
  `Real.exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one`) together with $f = 0$, and prove that at
  $x = (1, 1, \sqrt{2}, \sqrt{2})$ and $\sigma =$ `Equiv.swap 1 2` $\in S_4$ (swapping the
  0-indexed coordinates $1$ and $2$, i.e., the 2nd and 3rd coordinates),
  `Papers.arxiv_1307_0638.cyclicH f g 4 2 (x ∘ σ) ≠ Papers.arxiv_1307_0638.cyclicH f g 4 2 x`
  ($-\sqrt{2} \neq -\sqrt{2}/2$).
- **Formalization**: Replacing the $n$-term cyclic average with the full $S_n$-symmetrization
  (`MultilinearMap.symmetrize`) preserves $n$-additivity and the diagonal
  $f(x^n) - x^{n-m} g(x^m)$ while guaranteeing $S_n$-symmetry, allowing Lemma 1.4
  to be applied validly to establish Lemma 2.1 (`Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le_on_interval`,
  `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le`).

### Formalization Notes (Routine Domain and Scope Clarifications)

These items do not reflect errors in the mathematical statements, and are recorded for clarity:

- **Lemma 1.4 (lines 257–266)**: In the piecewise display, the second case reads
  $n \ge p$ after the first case $n = p$, meaning $n > p$; the formalization states this
  non-overlapping dichotomy for $p \le n$ (`Papers.arxiv_1307_0638.IsMultiadditive.fwdDiffList_ofFn_diag_of_le`).
- **Domain localization in Lemmas 2.1 and 2.3 (lines 306–311, 558–562)**:
  Both statements introduce an interval $I \subset \mathbb{R}$ before writing $x \in \mathbb{R} \setminus \{0\}$.
  The formalization proves both the stronger interval-localized versions on any positive-length
  interval $I$ (`Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le_on_interval`,
  `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le_on_interval`) and the global $\mathbb{R} \setminus \{0\}$
  statements (`Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le`,
  `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le`). Lemma 2.3 is also proved for all distinct
  $n, m \in \mathbb{Z} \setminus \{0\}$ (removing the extra restriction $n, m \neq 1$), matching its
  invocation in the proof of Theorem 3.2.
- **Corollary 2.4 (lines 621–635)**: Real powers $x^r$ for arbitrary $r \in \mathbb{Q} \setminus \{0, 1\}$
  are naturally defined on $(0, \infty)$; the formalization makes $I \subseteq (0, \infty)$ explicit
  (`Papers.arxiv_1307_0638.exists_derivation_of_abs_rpow_sub_le_on_interval`) and provides the integer-exponent form on
  arbitrary positive-length intervals $I \subseteq \mathbb{R}$
  (`Papers.arxiv_1307_0638.exists_derivation_of_abs_zpow_sub_le_on_interval`).
- **Theorem 3.2 (lines 666–693)**: The nonnegativity hypothesis $0 \le \varepsilon_2$
  follows automatically from the power inequality at $x = 1$ and is omitted in
  `Papers.arxiv_1307_0638.hyers_ulam_stability_derivation_and_linear`.

## Source & Attribution

- **Title**: *Hyers--Ulam stability of derivations and linear functions*
- **Authors**: Zoltán Boros, Eszter Gselmann
- **Copyright**: Copyright © 2013 Zoltán Boros and Eszter Gselmann (retained by the authors under the CC BY 3.0 license).
- **Source**: [arXiv:1307.0638v1](https://arxiv.org/abs/1307.0638v1) (`main.tex`, arXiv submission date: 2013-07-02; journal DOI: `10.1007/s00010-010-0026-1`, published 2010).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — canonical URL: https://creativecommons.org/licenses/by/3.0/, legalcode URL: https://creativecommons.org/licenses/by/3.0/legalcode.
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided without warranties as set forth in Sections 5 and 6 of the CC BY 3.0 Unported license (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1307_0638.lean` and `Papers/arxiv_1307_0638/**/*.lean`) and documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Root umbrella**: `Papers/arxiv_1307_0638.lean` (`Papers.arxiv_1307_0638`)
- **Reused library foundations**:
  - `PaperLib.Analysis.FunctionalEquation` (`Multiadditive`, `KannappanKurepa`)
  - `PaperLib.Analysis.Real.CauchyFunctional`
  - `PaperLib.Topology.EMetricSpace.ScalingContraction`
- **Axiom status**: Complete formalization of Sections 1–3 with `0` `sorry`s, relying solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and no extra axioms or open-conjecture hypotheses.

## Mathematical Summary

1. **Section 1 — Preliminaries (`Preliminaries.lean` & `PaperLib.Analysis.FunctionalEquation`)**:
   - Exposes additive real derivations (`Real.IsAdditiveDerivation`, `Derivation ℚ ℝ ℝ`), the existence of nonzero `ℚ`-derivations (`Real.exists_derivation_ne_zero`), single-function power and reciprocal characterizations (`Real.derivation_of_pow_eq`, `Real.jurkat_kurepa_linear_of_inv`, `Real.maksa_inset_derivation_of_inv_neg`), classification of continuous multiadditive functions (`Papers.arxiv_1307_0638.exists_eq_mul_prod_of_isMultiadditive_of_continuous`), multidimensional Ostrowski automatic continuity (`Papers.arxiv_1307_0638.continuous_of_isMultiadditive_of_bddAbove_or_bddBelow`), forward-difference polarization of symmetric multiadditive diagonals (`Papers.arxiv_1307_0638.IsMultiadditive.fwdDiffList_ofFn_diag_of_le`), and the Kannappan–Kurepa theorem (`Real.kannappan_kurepa`, `Papers.arxiv_1307_0638.kannappan_kurepa_isAdditiveDerivation`).
2. **Section 2 — Inequalities for Additive Functions (`AdditiveInequalities.lean`)**:
   - Proves rational-density scaling from any positive-length interval (`Papers.arxiv_1307_0638.abs_pow_sub_mul_zpow_le_of_interval`).
   - Exhibits a concrete `n = 4, m = 2` counterexample showing that the cyclic average `Papers.arxiv_1307_0638.cyclicH` used in the paper's proof of Lemma 2.1 need not be symmetric (`Papers.arxiv_1307_0638.not_isSymmetric_cyclicH_finFour`), and repairs the construction using full `S_n`-symmetrization (`MultilinearMap.symmetrize`) to prove Lemma 2.1 in both interval-localized and global forms across all same-sign and opposite-exponent regimes (`Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le_on_interval`, `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le`).
   - Proves Lemma 2.3 in both the generalized interval-localized form for all distinct `n, m ∈ ℤ \ {0}` (`Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le_on_interval`) and the global form (`Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le`), followed by Corollary 2.4 on positive intervals (`Papers.arxiv_1307_0638.exists_derivation_of_abs_rpow_sub_le_on_interval`) and integer-power variant (`Papers.arxiv_1307_0638.exists_derivation_of_abs_zpow_sub_le_on_interval`), together with non-linear derivation witnesses (`Papers.arxiv_1307_0638.exists_addMonoidHom_pair_not_linear_abs_pow_sub_le_on_interval`, `Papers.arxiv_1307_0638.exists_addMonoidHom_not_linear_abs_rpow_sub_le_on_interval`).
3. **Section 3 — Hyers–Ulam Stability of Derivations and Linear Functions (`HyersUlamStability.lean`)**:
   - Specializes Hyers' stability theorem to `ℝ → ℝ` (`Papers.arxiv_1307_0638.hyers_additivity_stability`, Theorem 3.1).
   - Proves the main stability theorem (`Papers.arxiv_1307_0638.hyers_ulam_stability_derivation_and_linear`, Theorem 3.2) and its linear-stability specialization when `(n : ℝ) - κ * m ≠ 0` (`Papers.arxiv_1307_0638.hyers_ulam_stability_linear`).
   - Exhibits concrete non-additive separation witnesses for both the derivation regime (`Papers.arxiv_1307_0638.exists_hyersUlam_derivation_witness`, proving no linear function approximates `f` within `1`) and the linear regime (`Papers.arxiv_1307_0638.exists_hyersUlam_linear_witness`, with unique slope `5`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Definition 1.1 | `PaperLib.Analysis.FunctionalEquation.KannappanKurepa` | `Real.IsAdditiveDerivation`, `Real.exists_derivation_ne_zero`, `Real.derivation_of_pow_eq`, `Real.jurkat_kurepa_linear_of_inv`, `Real.maksa_inset_derivation_of_inv_neg` |
| Sec. 1, Theorem 1.2 | `Preliminaries.lean` | `Papers.arxiv_1307_0638.exists_eq_mul_prod_of_isMultiadditive_of_continuous` |
| Sec. 1, Theorem 1.3 | `Preliminaries.lean` | `Papers.arxiv_1307_0638.continuous_of_isMultiadditive_of_bddAbove_or_bddBelow` |
| Sec. 1, Lemma 1.4 | `Preliminaries.lean` | `Papers.arxiv_1307_0638.IsMultiadditive.fwdDiffList_ofFn_diag_of_le` |
| Sec. 1, Theorem 1.5 | `Preliminaries.lean` | `Real.kannappan_kurepa`, `Papers.arxiv_1307_0638.kannappan_kurepa_isAdditiveDerivation` |
| Sec. 2, Proof of Lemma 2.1 cyclic `H` (lines 371–382) | `AdditiveInequalities.lean` | `Papers.arxiv_1307_0638.cyclicH`, `Papers.arxiv_1307_0638.not_isSymmetric_cyclicH_finFour` |
| Sec. 2, Lemma 2.1 | `AdditiveInequalities.lean` | `Papers.arxiv_1307_0638.abs_pow_sub_mul_zpow_le_of_interval`, `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le_on_interval`, `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_le` |
| Sec. 2, Lemma 2.3 | `AdditiveInequalities.lean` | `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le_on_interval`, `Papers.arxiv_1307_0638.exists_derivation_of_abs_pow_sub_mul_le` |
| Sec. 2, Corollary 2.4 (lines 621–635) | `AdditiveInequalities.lean` | `Papers.arxiv_1307_0638.exists_derivation_of_abs_rpow_sub_le_on_interval`, `Papers.arxiv_1307_0638.exists_derivation_of_abs_zpow_sub_le_on_interval` |
| Sec. 3, Theorem 3.1 | `HyersUlamStability.lean` | `Papers.arxiv_1307_0638.hyers_additivity_stability` |
| Sec. 3, Theorem 3.2 & linear remark | `HyersUlamStability.lean` | `Papers.arxiv_1307_0638.hyers_ulam_stability_derivation_and_linear`, `Papers.arxiv_1307_0638.hyers_ulam_stability_linear`, `Papers.arxiv_1307_0638.exists_hyersUlam_derivation_witness`, `Papers.arxiv_1307_0638.exists_hyersUlam_linear_witness` |
