# Formalization of `arXiv:1306.6081v3`: *An Improvement of the Beck–Fiala Theorem*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two statement discrepancies encountered when formalizing Boris Bukh, *An improvement of the Beck-Fiala theorem* (`arXiv:1306.6081v3`, 2013-06-25, `bf2.tex`). Both items are accompanied by compiling counterexamples under standard Lean axioms satisfying the paper's standing assumptions and sharp amended statements proved in [`Errata.lean`](Papers/arxiv_1306_6081/Errata.lean) and used across the main formalization.

---

### 1. Section 3, Inequality `(4e)` (`bf2.tex`, lines 364 and 375): Threshold $\Delta \ge 12$ vs. $\Delta > 10$

#### Compiled source statement (`arXiv:1306.6081v3`)

Section 3 (`bf2.tex`, line 364) assumes:

> In what follows we assume that $d$ is so large that $\Delta > 10$ holds.

Inequality `(4e)` (`bf2.tex`, line 375) then asserts:

$$\mathrm{Tw}_{\Delta - 1} \le \log_2 \log_2 d,$$

with proof note (`bf2.tex`, lines 386–388): *"(e) is true because $\log^*(16\mathrm{Tw}_r) \le r/2 + \log^*(16\Delta)$ by induction on $r$, and because $\Delta/2 + \log^*(16\Delta) \le \Delta - 1$ for $\Delta > 10$"*.

#### Note

When $\Delta = 11$ (e.g., $d = T(10) + 1$, where $T(0) = 1$ and $T(k + 1) = 2^{T(k)}$), we have $\Delta = \log^* d = 11 > 10$ and $16 \Delta = 176 \in (16, 65536] = (T(3), T(4)]$, so $\log^*(16\Delta) = 4$. Thus the step-count inequality reads

$$\frac{\Delta}{2} + \log^*(16\Delta) = \frac{11}{2} + 4 = 9.5 \le 10 = \Delta - 1,$$

which leaves only $1$ binary logarithm between $16\mathrm{Tw}_{10}$ and $d$, whereas two logarithms are needed to pass from $\log^*(16\mathrm{Tw}_{\Delta - 1}) \le \Delta - 2$ to $\mathrm{Tw}_{\Delta - 1} \le \log_2 \log_2 d$ (which uses $\log^*(\mathrm{Tw}_{\Delta - 1}) \le \Delta - 3$). Indeed, $T(8) \ge 2$ satisfies

$$d = T(10) + 1 < 2^{2^{T(8) + 1}}, \qquad \log_2 \log_2 d < T(8) + 1 \le \mathrm{Tw}_{10}(11).$$

By contrast, for all $d$ with $12 \le \Delta = \log^* d$ (equivalently $T(11) < d$), one has $\log^*(16 \cdot \mathrm{Tw}_{\Delta - 1}) \le (\Delta - 1)/2 + \log^*(16\Delta) \le \Delta - 3$, so `(4e)` (and `(4f)`–`(4i)`) holds for every such $d$.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv-1306.6081/Errata.lean`)**:
  - `Papers.arxiv_1306_6081.counterexample_d_ineq_e` proves that for $d = T(10) + 1$, `10 < logStar d` (`logStar d = 11`) and strictly `Real.logb 2 (Real.logb 2 d) < (tw (logStar d) (logStar d - 1) : ℝ)`.
- **Amended statements (`Papers/arxiv-1306.6081/Constants.lean`, `Papers/arxiv-1306.6081/Errata.lean`, `Papers/arxiv-1306.6081/MainTheorem.lean`)**:
  - `Papers.arxiv_1306_6081.const_ineq_e` and `Papers.arxiv_1306_6081.repaired_ineq_e` prove `(4e)` unconditionally for all $d$ with `12 ≤ logStar d` (equivalently `towerExp 11 < d`), under which all subsequent bounds `(4f)`–`(4i)` and the main theorem `maxDiscAtDegree_le_two_mul_sub_logStar` hold.

---

### 2. Section 4, Lemma `lem:other_chi_bound` and Invariants `12`–`13` Under Step 6 (`bf2.tex`, lines 448–472, 598–623, and 885–887)

#### Compiled source statement (`arXiv:1306.6081v3`)

Lemma `lem:other_chi_bound` (`bf2.tex`, lines 598–603) states:

> Suppose Invariants $8^+$ and $8^-$ hold. If $S \in \mathcal{C}_i$, then
> $$\varepsilon_i \cdot \chi(S) - \gamma \mathrm{Th}_{\varepsilon_i}(S) \le \Delta + 2 - 2^{D[S] + 1}$$
> for all $0 \le \gamma \le 1$.

In the proof (`bf2.tex`, lines 614–622), the final step derives $(1 - \gamma)(\Delta + 2 - 2^{D[S] + 1})$ from Invariant $8^+$ or $8^-$ and drops the $(1 - \gamma)$ multiplier. This unscaled bound is subsequently invoked with $\gamma = \tfrac{1}{2}\alpha$ in the verification of Invariant $12^-$ after Step 6 (`bf2.tex`, lines 885–887), where Invariants `12`/`13` carry the unscaled term $-R_D$ / $-2 R_D$ (`bf2.tex`, lines 448–472) and the proof checks $-\tfrac{1}{2}\alpha \mathrm{Th}_-(S') - \chi(S') \le 2R_D - R_{D+1} = \Delta + 2 - 2^{D+1}$.

#### Note

When $\Delta + 2 - 2^{D[S] + 1} < 0$ (which occurs as soon as $2^{D + 1} > \Delta + 2$, e.g., at $\Delta = 12$ and $D = 4$, well below the Invariant 14 cap $4\mathrm{Tw}_0 = 48$) and $\gamma > 0$, multiplying a negative quantity by $(1 - \gamma) < 1$ makes it *larger*: $(1 - \gamma)(\Delta + 2 - 2^{D + 1}) > \Delta + 2 - 2^{D + 1}$.

As a result, both the unscaled conclusion of `lem:other_chi_bound` and the unscaled Step 6 preservation of Invariant $12^-$ fail on genuine finite set systems satisfying `HasMaxDegreeLe F d`, `12 ≤ logStar d`, $W = \lfloor d / (64 \Delta^2 \mathrm{Tw}_{\Delta - 1}) \rfloor$, and all invariants `1`–`14`:
- On a concrete cohort on `Fin d` with $d = T(11) + 1$, $\Delta = 12$, $D[S] = 4$, $\varepsilon = +1$, $\chi(b_0) = 1 - \alpha$, and $\mathrm{Th}_+(S) = -18$, all invariants `1`–`14` hold yet $\chi(S) - \frac{\alpha}{2}\mathrm{Th}_+(S) = -16 > -18 = \Delta + 2 - 2^{D + 1}$.
- On a concrete matching $\{S, S'\}$ on `Fin (5 * d)` ($d = T(11) + 1$, $\Delta = 12$) with $D[S] = D[S'] = 4$, all fourteen unscaled invariants (`AlgoState.UnscaledInvariants`, `1`–`14`) hold prior to `AlgoStep.step6`, yet after executing Step 6 (`S'` moves to `B` and `D[S]` increments to `5`), `S` violates unscaled Invariant `12-` because $-\frac{\alpha}{2}\mathrm{Th}_-(S') - \chi(S') = -16 > -18 = 2 R_4 - R_5$.

#### Counterexamples and amended statements

- **Counterexamples (`Papers/arxiv-1306.6081/Errata.lean`)**:
  - `Papers.arxiv_1306_6081.counterexample_other_chi_bound`: constructs `F`, `st`, `C`, `S` on `Fin (towerExp 11 + 1)` with `HasMaxDegreeLe F d` and full `st.Invariants F d delta W`, yet `delta + 2 - 2^(D+1) < signVal C.sign * colorSum st.chi S - (alphaConst / 2) * thSigned C.sign st.chi S`.
  - `Papers.arxiv_1306_6081.counterexample_step6_unscaled_rConst`: constructs `F`, `st` on `Fin (5 * d)` with `d = towerExp 11 + 1`, `HasMaxDegreeLe F d`, and full `st.UnscaledInvariants F d delta W`, proves `AlgoStep F d delta W st st'`, and proves `¬ UnscaledInv12Neg st' delta` (`¬ st'.UnscaledInvariants F d delta W`).
- **Amended statements (`Papers/arxiv-1306.6081/Algorithm.lean`, `Papers/arxiv-1306.6081/Correctness.lean`, `Papers/arxiv-1306.6081/Invariants.lean`, `Papers/arxiv-1306.6081/Errata.lean`)**:
  - `Papers.arxiv_1306_6081.cohort_other_chi_bound` and `Papers.arxiv_1306_6081.repaired_other_chi_bound` retain the factor $(1 - \gamma)$ on $\Delta + 2 - 2^{D[S]+1}$.
  - In `AlgoState.Invariants` (`coh_chi_free_neg`, `coh_chi_free_pos`, `coh_chi_matched_neg`, `coh_chi_matched_pos`), replacing $R_D$ with $(1 - \alpha/2) R_D$ ensures $2(1 - \alpha/2) R_D - (1 - \alpha/2) R_{D+1} = (1 - \alpha/2)(\Delta + 2 - 2^{D+1})$, making every step (in particular Step 6, Step 5 via `rConst_scaled_step_bound`, Step 9 since $R_0 = 0$, and `cohort_banner_sign` / `cohort_d_bound_of_free`) go through cleanly without affecting the final `2d - log* d` theorem.

## Source & Attribution

- **Title**: *An improvement of the Beck-Fiala theorem*
- **Author(s)**: Boris Bukh
- **Copyright**: Copyright © 2013 Boris Bukh (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1306.6081 (`arXiv:1306.6081v3`, 2013-06-25; arXiv math.CO;bf2.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (full legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Sections 5–6 of CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-1306.6081.lean` and `Papers/arxiv-1306.6081/*.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, algorithm states and invariants, charging argument, termination proof, and discrepancy bounds in Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Foundations

This directory formalizes the mathematical content of Boris Bukh, *An improvement of the Beck-Fiala theorem* (`arXiv:1306.6081v3`, 2013-06-25, `bf2.tex`) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Main Theorem (Sections 1, 3–5)**:
  - For every finite ground type `X` (`[Finite X]`), finite set family `F : Finset (Finset X)` of maximum degree at most `d` (`HasMaxDegreeLe F d`), and `12 ≤ logStar d` (equivalently `towerExp 11 < d`), `F` admits a `±1` two-coloring with discrepancy at most `2d - log* d` (`hasSetDiscrepancyAtMost_of_hasMaxDegreeLe`, `setDiscrepancy_le_of_hasMaxDegreeLe`), and consequently `maxDiscAtDegree d ≤ 2d - log* d` (`maxDiscAtDegree_le_two_mul_sub_logStar`, `maxDiscAtDegree_le_of_towerExp_lt`, `eventually_maxDiscAtDegree_le`).
  - All Section 3 constants (`alphaConst`, `tw`, `betaConst`, `cohortSize`, `rConst`) and inequalities `(4a)`–`(4j)`, the algorithm state (`AlgoState`, `Cohort`), fourteen invariants (`AlgoState.Invariants`), nine ordered steps (`AlgoStep`), Step 8 kernel-perturbation existence (`exists_linearPerturb_step`), Section 4 helper lemmas, full step preservation (`algoStep_preserves_invariants`), lexicographic termination potential (`algoPotential`), final rounding, and the Section 5 charging argument (`exists_newCohort_witness`, `exists_algoStep_of_ne_benign`) are formalized inside `namespace Papers.arxiv_1306_6081` on canonical `Discrepancy` set-system discrepancy carriers (`PaperLib.Combinatorics.Discrepancy.SetSystem`).
  - Note: Sections 1 and 2 of `bf2.tex` also contain motivating background and an informal overview of proof ideas (lines 168–299); two minor statement discrepancies in `(4e)` at $\Delta = 11$ and in `lem:other_chi_bound` / Invariants `12`–`13` under Step 6 are documented with compiling counterexamples and sharp amended bounds in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_1306_6081/Errata.lean).

## Module Mapping

| Source Section (`bf2.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (L155–191) & Section 3 Constants (L347–394) | Coloring sums, vertex degree, `maxDiscAtDegree`, `towerExp`, `iterLog`, `logStar`, `alphaConst`, `tw`, `betaConst`, `cohortSize`, `rConst`, and `(4a)`–`(4j)` | [`Constants.lean`](Papers/arxiv_1306_6081/Constants.lean) |
| Section 3 Data, Invariants & Steps (L300–559) | `floatSize`, `frozenSum`, `floatSum`, `thNeg`, `thPos`, `thMax`, identities `(1−)`/`(1+)`, `Cohort`, `AlgoState`, `WellFormed`, `Invariants`, `initAlgoState`, `AlgoStep`, and Step 8 `LinearMap.ker` perturbation | [`Algorithm.lean`](Papers/arxiv_1306_6081/Algorithm.lean) |
| Section 4 Lemmas & Initialization (L571–688) | Lemmas `lem:thmonotone`, `lem:genonesided_benign`, `lem:onesided_benign`, repaired `lem:other_chi_bound`, `lem:bannersign`, `lem:Dbound`, `rConst_scaled_step_bound`, and `initAlgoState_invariants` | [`Correctness.lean`](Papers/arxiv_1306_6081/Correctness.lean) |
| Section 4 Coordinate Updates & Structure (L690–914) | `Function.update` formulas, frozen monotonicity bounds, and `WellFormed` preservation across Steps 1–9 | [`CoordinateUpdate.lean`](Papers/arxiv_1306_6081/CoordinateUpdate.lean) |
| Section 4 Steps 1–5 Preservation (L690–914) | Banner-count, danger-bound, and $\mathcal{G}$-pool $\chi$-bound lemmas; preservation of all invariants across Steps 1–5 | [`EarlySteps.lean`](Papers/arxiv_1306_6081/EarlySteps.lean) |
| Section 4 Steps 6–9, Termination & Rounding (L690–941) | Preservation of all invariants across Steps 6–9 (`algoStep_preserves_invariants`), lexicographic potential `algoPotential`, strict potential decrease, and terminal rounding | [`Invariants.lean`](Papers/arxiv_1306_6081/Invariants.lean) |
| Section 5 Cohort & Pool Size Bounds (L951–1024) | `lem:cohortconstr` (`cohort_sz_sub_one_gt`) and `lem:Gszbnd` (`sum_floatSize_sub_le_zero`, `sum_floatSize_sub_lt_zero_of_cohorts_ne_nil`) | [`CohortSizeBound.lean`](Papers/arxiv_1306_6081/CohortSizeBound.lean) |
| Section 5 Charging & Step 9 Extraction (L1026–1149) | `lem:manyfrozen`, `charge` / `chargeGe`, `prop:neg`, `prop:pos`, Step 9 witness extraction (`exists_newCohort_witness`), and `exists_algoStep_of_ne_benign` | [`NewCohort.lean`](Papers/arxiv_1306_6081/NewCohort.lean) |
| Section 3 `(4e)` & Section 4 `lem:other_chi_bound` / Invariants `12`–`13` | Compiling counterexamples on `Fin d` / `Fin (5 * d)` ($d = T(10)+1$ and $d = T(11)+1$) and amended bounds | [`Errata.lean`](Papers/arxiv_1306_6081/Errata.lean) |
| Section 1 Main Theorem (L184–189) & Section 4 Rounding (L915–941) | Well-founded execution `exists_terminal_algoState`, main theorems `maxDiscAtDegree_le_two_mul_sub_logStar`, `eventually_maxDiscAtDegree_le`, and full-degree witness | [`MainTheorem.lean`](Papers/arxiv_1306_6081/MainTheorem.lean) |
| Umbrella re-export | Re-exports all ten modules under `namespace Papers.arxiv_1306_6081` | [`Papers/arxiv-1306.6081.lean`](Papers/arxiv_1306_6081/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1306_6081'
lake exe axioms --module 'Papers.arxiv_1306_6081'
```
