# An Algorithm to Compute the Hilbert Depth (`arXiv:1307.6084v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Adrian Popescu, *An algorithm to compute the Hilbert depth* (`arXiv:1307.6084v3`, `main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All mathematical definitions, theorems, lemmas, propositions, algorithms, Singular jet transcripts, and Figure 1 table entries in `main.tex` (`arXiv:1307.6084v3`) hold as stated under the paper's standing assumptions ($M \ne 0$ finitely generated $\mathbb{Z}$-graded module over $K[x_1, \ldots, x_n]$). For formalization traceability, four minor expository and computer-algebra convention points in the source text are noted below:

- `main.tex:399` (Remark 1.5): informally writes "smaller than $\dim M$" when referring back to the non-strict bound $\mathrm{hdepth}_1(M) \le \dim M$ proved in Theorem 1.4 (`main.tex:388`: "smaller or equal than $\dim M$"), with equality attained whenever $G(t)$ has nonnegative coefficients (`main.tex:390`).
- `main.tex:367–368`, `432`, and `509–517` (Algorithm 1.3, Example 2.2, and Appendix `proc hdepth`): Algorithm 1.3 increments the truncation bound while `c < 0` (`advanceBoundLt` / `hdepthAlg`), and Appendix `proc hdepth` writes `if (c1 <= 0) { while (c1 < 0) ... }`, whereas the proof (`main.tex:392–394`) and Example 2.2 (`main.tex:432`) increment while `c <= 0` (`advanceBoundLe` / `hdepthAlgStrictPos`). Both variants terminate and return identical outputs on every valid rational Hilbert–Poincaré series (`hdepthAlgStrictPos_eq_hdepthAlg`); line 517 of the Appendix listing also prints `g` rather than the current jet `f`.
- `main.tex:406–418` (Example 2.1): after defining $I = (x) \cap (y_1, \ldots, y_5)$ in $\mathbb{Q}[x, y_1, \ldots, y_5]$, the Singular session executes `module m=i;` and outputs `dim M = 5`, $G(t) = 1 + t - 4t^2 + 6t^3 - 4t^4 + t^5$, and `hdepth = 3`. In Singular's presentation-matrix convention, `module m = i` represents the cyclic quotient module $M = R / I$, for which all printed invariants hold (`zModuleDim_quotient_example1Ideal`, `hilbertSerreNumerator_quotient_example1Ideal`, `zHilbertDepth_quotient_example1Ideal`); for completeness, `IntersectionIdeal.lean` also formalizes the ideal $I \subseteq R$ itself (`dim = 6`, $G_I(t) = 5t^2 - 10t^3 + 10t^4 - 5t^5 + t^6$, `hdepth = 4`).
- `main.tex:462` (Remark 2.4): remarks qualitatively that $\mathrm{hdepth}_1(R^s \oplus \mathfrak{m}) - \mathrm{hdepth}_1(\mathfrak{m})$ increases as $s$ and $n$ increase. In `HerzogQuestion.lean`, $\mathrm{hdepth}_1(R^s \oplus \mathfrak{m})$ is proved nondecreasing in both $s$ and $n$, the gap is nondecreasing in $s$ (`freeSumMaximalIdealHDepth_gap_mono_right`) and grows without bound (`exists_freeSumMaximalIdeal_gap_ge`), while unit odd-parity drops in $n$ (such as $n = 6 \to 7$ for $s = 1$ and $n = 16 \to 17$ for $s = 100$, visible in Figure 1) are recorded in `not_mono_freeSumMaximalIdeal_gap_left`.

## Source & Attribution

- **Title**: *An algorithm to compute the Hilbert depth*
- **Author**: Adrian Popescu (Department of Mathematics, University of Kaiserslautern)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under the Creative Commons Public Domain Certification (https://creativecommons.org/licenses/publicdomain/, recorded in `formalization.yaml`; no separate copyright reservation notice appears in the compiled TeX source).
- **Source**: https://arxiv.org/abs/1307.6084 (`arXiv:1307.6084v3`, August 2013 revision, `main.tex`; initial `v1` submission 2013-07-23)
- **Source Paper License**: Creative Commons Public Domain Certification / Dedication (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: The original preprint is provided on an "as-is" basis without warranties or conditions of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules (`Papers/arxiv-1307.6084.lean` and `Papers/arxiv-1307.6084/*.lean`) together with `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with Adrian Popescu or the University of Kaiserslautern is implied.

## Mathematical Scope

Every definition, algorithm, theorem, lemma, proposition, remark bound, Singular computation, and all 128 cells of Figure 1 in the compiled TeX source (`main.tex`) are formalized unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or imported `megatheorem` axioms, zero open-conjecture hypotheses, and zero `sorry`s:

- **Foundational commutative algebra (`PaperLib.RingTheory.StanleyDepth`)**:
  - `Basic`, `Freeness`, `ExactSequence`, `MonomialCone`: $\mathbb{Z}^\sigma$-gradings on $K[x_i : i \in \sigma]$, Stanley decompositions, `stanleyDepth`, and interval-partition equivalence for monomial ideals.
  - `MaximalIdeal`: Biró–Howard–Keller–Trotter–Young theorem $\mathrm{sdepth}(\mathfrak{m}) = \lceil |\sigma| / 2 \rceil$ and $\mathrm{sdepth}(\mathfrak{m}) \le \mathrm{sdepth}(R \oplus \mathfrak{m})$.
  - `ZGrading`, `GradedRetract`, `HilbertDepth`: standard $\mathbb{Z}$-grading, graded $K$-algebra retracts, Hilbert decompositions, `zHilbertDepth` ($\mathrm{hdepth}_1$), `multigradedHilbertDepth` ($\mathrm{hdepth}_n$), `zStanleyDepth` ($\mathrm{sdepth}_1$), `multigradedRetractStanleyDepth`, and $\mathrm{sdepth}_n \le \mathrm{hdepth}_n \le \mathrm{hdepth}_1$.
  - `RationalPositivity`, `HilbertSeries`, `PrimeFiltration`, `Uliczka`: homogeneous prime filtrations, module Krull dimension `zModuleDim`, Hilbert–Poincaré power and Laurent series, Hilbert–Serre numerator `hilbertSerreNumerator` with $G(1) > 0$, Uliczka's positivity theorem (Theorem 0.1), $\mathrm{hdepth}_1(M) \le \dim M$, and $\mathrm{hdepth}_1(\mathfrak{m}) = \lceil |\sigma| / 2 \rceil$.
- **Paper formalization (`Papers/arxiv-1307.6084/`, `namespace Papers.arxiv_1307_6084`)**:

| Module | Source section (`main.tex`) | Main Lean declarations |
|:--- |:--- |:--- |
| [`RationalAlgorithm.lean`](Papers/arxiv_1307_6084/RationalAlgorithm.lean) | Section 1 (Def. 1.2, Alg. 1.3), Section 2 (Ex. 2.2 rational series), Appendix (`proc hdepth`) | `powerSeriesJet`, `inverseOneSubTPowJet`, `isPositivePoly`, `sumCoef`, `advanceBoundLt`, `advanceBoundLe`, `hdepthAlg`, `hdepthAlgStrictPos`, `hdepthAlg_le_dim`, `hdepthAlg_eq_sSup`, `hdepthAlgStrictPos_eq_hdepthAlg`, `example2Poly`, `hdepthAlg_example2Poly`, `hdepthAlgStrictPos_example2Poly` |
| [`ModuleCorrectness.lean`](Papers/arxiv_1307_6084/ModuleCorrectness.lean) | Section 1 (Eq. (1), Alg. 1.3 module wrapper, Thm. 1.4, Eq. (2), Rem. 1.5) | `hilbertSerreAmbientNumerator`, `hilbertSerreAmbientNumerator_spec`, `moduleHDepthAlg`, `moduleHDepthAlgStrictPos`, `zHilbertDepth_eq_hdepthAlg`, `zHilbertDepth_eq_hdepthAlgStrictPos`, `moduleHDepthAlg_eq_sSup_and_zHilbertDepth`, `zHilbertDepth_eq_hdepthAlg_shift`, `zHilbertDepth_eq_hdepthAlg_shifted`, `moduleHDepthAlg_le_zModuleDim` |
| [`IntersectionIdeal.lean`](Papers/arxiv_1307_6084/IntersectionIdeal.lean) | Section 2 (Example 2.1) | `example1Ideal`, `example1Ideal_eq_span_pairwise`, `example1Poly`, `zModuleDim_quotient_example1Ideal`, `hilbertSerreNumerator_quotient_example1Ideal`, `powerSeriesJet_five_example1Poly_pow_one`, `powerSeriesJet_five_example1Poly_pow_two`, `hdepthAlg_example1Poly`, `zHilbertDepth_quotient_example1Ideal`, `example1IdealPoly`, `zModuleDim_example1Ideal`, `hilbertSerreNumerator_example1Ideal`, `zHilbertDepth_example1Ideal`, `example1_rat_quotient_and_ideal` |
| [`ExampleTwoModule.lean`](Papers/arxiv_1307_6084/ExampleTwoModule.lean) | Section 2 (Example 2.2 module level & $d \ge 4$ realization) | `zHilbertDepth_of_hilbertPowerSeries_eq_example2Poly`, `Example2RealizationModule`, `example2RealizationZPiece`, `example2RealizationModule_zModuleDim`, `example2RealizationModule_hilbertSerreNumerator_and_zHilbertDepth` |
| [`HerzogQuestion.lean`](Papers/arxiv_1307_6084/HerzogQuestion.lean) | Abstract, Section 2 (Ex. 2.3, Fig. 1, Rem. 2.4, Lem. 2.5, Prop. 2.6) | `freeSumMaximalIdeal`, `freeSumMaximalIdealZPiece`, `zModuleDim_freeSumMaximalIdeal`, `hilbertSerreNumerator_freeSumMaximalIdeal`, `freeSumMaximalIdealHDepth`, `zHilbertDepth_freeSumMaximalIdeal_eq`, `zHilbertDepth_freeSumMaximalIdeal_figure1`, `hdepthAlg_freeSumMaximalIdeal_figure1`, `zHilbertDepth_prod_self_coordVarIdeal_fin_six`, `zHilbertDepth_prod_self_coordVarIdeal_fin_eighteen`, `zHilbertDepth_freeSumMaximalIdeal_fin_nineteen_hundred`, `exists_freeSumMaximalIdeal_gap_ge`, `exists_zHilbertDepth_prod_gt_max`, `stanleyDepth_coordVarIdeal_eq_prod_of_zHilbertDepth_eq`, `stanleyDepth_coordVarIdeal_eq_prod_of_mem` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_1307_6084'
```
