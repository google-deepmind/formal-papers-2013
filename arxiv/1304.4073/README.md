# Simultaneous Approximation for Scheduling Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Long Wan, *"Simultaneous approximation for scheduling problems"* (`arXiv:1304.4073v1`, 2013), covering all definitions, lemmas, theorems, and prose claims in the source preprint (`main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Simultaneous approximation for scheduling problems*
- **Author(s)**: Long Wan
- **Copyright**: Copyright © 2013 Long Wan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1304.4073 (`arXiv:1304.4073v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

All public declarations live inside `namespace Papers.arxiv_1304_4073` and are re-exported by `Papers/arxiv_1304_4073.lean`.

In the source LaTeX (`main.tex`), `Theorem` and `Lemma` share a single sequential counter, producing compiled numbers **Lemma 1** through **Theorem 13**. Several Lean declaration identifiers retain the author's internal LaTeX label suffixes (e.g., `lemma_12_exists_regular_schedule` corresponds to compiled **Lemma 7** with source tag `le:12`, whereas compiled **Lemma 12** has source tag `le:18` and is formalized as `lemma_18_warRm_le_sqrt`). The table below lists the compiled paper numbers alongside the source tags.

| Compiled Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1304_4073.*`) | Module | Summary |
| :--- | :--- | :--- | :--- |
| §1, `main.tex:160-165` | `sarPmNP_eq`, `sarPmPP_eq`, `sarPmFP_eq` | `SAR.lean` | $SAR(Pm(\cdot)) = m$ for $m \ge 1$ |
| §1, `main.tex:162-164` | `sarQmNPFixed_eq`, `sarQmPPFixed_eq`, `sarQmFPFixed_eq` | `SAR.lean` | $SAR(Qm(\cdot)) = (\sum_{i=1}^m s_i)/s_1$ for fixed speeds $s_1 \ge \cdots \ge s_m > 0$ |
| §1, `main.tex:164-165` | `sarRmNP_eq_top`, `sarRmPP_eq_top`, `sarRmFP_eq_top` | `SAR.lean` | $SAR(Rm(\cdot)) = +\infty$ for $m \ge 2$ |
| §2, `main.tex:204-205` | `warPmNP_two` | `IdenticalNPBasic.lean` | $WAR(P2(NP)) = 1$ |
| §2, `main.tex:205-233` | `warPmNP_ge_repaired_lower_bound`, `one_lt_warPmNP`, `line227_identity_false_with_source_rm` | `IdenticalNPBasic.lean` | $WAR(Pm(NP)) \ge 1 + r_m'/(m(m-1)) > 1$ for $m \ge 3$ (see Formalization Notes) |
| Lemma 1 (tag `le:2`, `main.tex:238-242`) | `lemma_2_prefixSumLe_append_fin2` (via `prefixSumLe_append`) | `IdenticalNPBasic.lean` | Prefix-sum dominance under 2-coordinate (and general $k$-coordinate) vector concatenation |
| Theorem 2 (`main.tex:292-295`) | `theorem_identical_np_upper_bound`, `warPmNP_le_three_halves`, `warPmNP_three_le_sqrt_five_sub_one` | `IdenticalNP.lean`, `IdenticalNPBasic.lean` | $WAR(Pm(NP)) \le 3/2$ for $m \ge 4$ (in fact all $m \ge 1$) and $WAR(P3(NP)) \le \sqrt{5} - 1$ |
| Lemma 3 (tag `le:4`, `main.tex:483-487`) | `lemma_4_preemptive_prefix_sum_le` | `IdenticalPPFP.lean` | $\sum_{i=1}^k p_i \le \sum_{i=1}^k L_i^S$ for preemptive schedules |
| Theorem 4 (`main.tex:499-501`) | `theorem_warPmPP_eq_one` | `IdenticalPPFP.lean` | $WAR(Pm(PP)) = 1$ via explicit McNaughton wrap (`MCR`) |
| Theorem 5 (`main.tex:532-534`) | `theorem_warPmFP_eq_one` | `IdenticalPPFP.lean` | $WAR(Pm(FP)) = 1$ |
| Lemma 6 (tag `le:11`, `main.tex:553-558`) | `lemma_11_rearrangement` | `RelatedCore.lean` | Rearrangement inequality for antitone real vectors |
| Lemma 7 (tag `le:12`, `main.tex:562-565`) | `lemma_12_exists_regular_schedule` | `RelatedCore.lean` | Existence of a regular fractional schedule $S$ with $L(S) \preceq_c \overleftarrow{L(T)}$ |
| Lemma 8 (tag `le:13`, `main.tex:600-607`) | `lemma_13_minPrefixLoad_eq` | `RelatedCore.lean` | Exact piecewise formula for $f(i) = \inf_S \sum_{k=1}^i L_k^S$ on unit-job $Qm(FP)$ |
| Theorem 9 (tag `th:14`, `main.tex:729-736`) | `theorem_14_warQmFPFixed_eq`, `theorem_14_warQmFP_eq` | `RelatedCore.lean`, `Related.lean` | Fixed-speed exact formula and $WAR(Qm(FP)) = (\sqrt{m} + 1)/2$ |
| Lemma 10 (tag `le:15`, `main.tex:739-742`) | `lemma_15_warQmNPFixed_ge`, `lemma_15_warQmPPFixed_ge` | `Related.lean` | $WAR(Qm(NP)) \ge WAR(Qm(FP))$ and $WAR(Qm(PP)) \ge WAR(Qm(FP))$ for fixed speeds |
| Theorem 11 (tag `th:16`, `main.tex:801-809`) | `theorem_16_warQm_fixed_ge`, `theorem_16_warQm_ge` | `Related.lean` | Fixed-speed and general $(\sqrt{m}+1)/2$ lower bounds for $Qm(NP)$ and $Qm(PP)$ |
| Lemma 12 (tag `le:18`, `main.tex:819-822`) | `lemma_18_warRm_le_sqrt` | `Unrelated.lean` | $WAR(\mathcal{P}) \le \sqrt{m}$ for $\mathcal{P} \in \{Rm(NP), Rm(PP), Rm(FP)\}$ |
| Theorem 13 (`main.tex:856-860`) | `theorem_related_unrelated_war_bounds` | `Unrelated.lean` | $(\sqrt{m}+1)/2 \le WAR(\mathcal{P}) \le \sqrt{m}$ for all six $Qm$/$Rm$ scheduling problems |

## Formalization Notes

1. **Sign of the constant term in $r_m$ (`main.tex:210,227`, `arXiv:1304.4073v1`)**:
   In Section 2 (`main.tex:210`), the lower-bound construction for $WAR(Pm(NP)) > 1$ ($m \ge 3$) writes
   $$r_m = \frac{\sqrt{(m^3 - m^2 - m - 2)^2 + 4m(m-1)(m-2)} - (m^3 - m^2 - m - 2)}{2},$$
   and `main.tex:227` claims the balancing identity
   $$\frac{m(m-1)^2}{m(m-1)^2 - (m - 2 - r_m)} = 1 + \frac{r_m}{m(m-1)}.$$
   Cross-multiplying the identity in `main.tex:227` gives the quadratic
   $$r^2 + (m^3 - m^2 - m + 2)\,r - m(m-1)(m-2) = 0,$$
   whose linear coefficient ends in $+2$ rather than $-2$. In `IdenticalNPBasic.lean`, we formalize both expressions (`Papers.arxiv_1304_4073.rmSource` and `Papers.arxiv_1304_4073.rmRepaired`), prove that the literal formula with $-2$ does not satisfy the identity of `main.tex:227` at $m = 3$ (`Papers.arxiv_1304_4073.line227_identity_false_with_source_rm`), and prove that with the repaired root `rmRepaired` (which satisfies $0 < r_m' < m - 2$ and the exact identity of `main.tex:227`), the paper's exact construction yields `Papers.arxiv_1304_4073.warPmNP_ge_repaired_lower_bound` and the stated strict inequality `Papers.arxiv_1304_4073.one_lt_warPmNP` ($1 < WAR(Pm(NP))$ for all $m \ge 3$). Concrete witnesses at $m = 3$ are verified in `Papers.arxiv_1304_4073.witness_repaired_rm_three`.

2. **Minor scope and generality notes**:
   - `Papers.arxiv_1304_4073.lemma_4_preemptive_prefix_sum_le` (Lemma 3, `main.tex:483-487`) holds without assuming `Antitone p` or `0 ≤ p`, using only `Antitone S.load` and `k ≤ m`.
   - `Papers.arxiv_1304_4073.warPmNP_le_three_halves` holds for every $m \ge 1$ (specializing directly to $m \ge 4$ in `Papers.arxiv_1304_4073.theorem_identical_np_upper_bound`, Theorem 2).
   - `Papers.arxiv_1304_4073.sarRmNP_eq_top`, `sarRmPP_eq_top`, and `sarRmFP_eq_top` (`main.tex:164-165`) carry the natural hypothesis $m \ge 2$, since on $m = 1$ machine every schedule produces the same single-coordinate load vector and hence $SAR(R1(\cdot)) = 1$.

## Module Architecture & Upstream Reuse

### Modules
- `Papers/arxiv_1304_4073.lean`: root barrel re-exporting all submodules.
- `Papers/arxiv_1304_4073/Defs.lean`: descending-sorted vectors (`sortDescVec`), prefix-sum dominance (`prefixSumLe`), global approximation ratios (`coordRatio`, `prefixRatio`, `bestCoordRatio`, `bestPrefixRatio`), machine models (`IdenticalInstance`, `RelatedSpeeds`, `RelatedInstance`, `UnrelatedInstance`), genuine interval-based `PreemptiveSchedule` (`ExecPiece`), `NonPreemptiveSchedule`, `FractionalSchedule`, and `SAR`/`WAR` definitions.
- `Papers/arxiv_1304_4073/Schedules.lean`: finite-interval intersection double counting (`interLen`), canonical embeddings (`NP → PP → FP`), and speed-permutation invariance.
- `Papers/arxiv_1304_4073/SAR.lean`: exact Section 1 `SAR` values for `Pm`, `Qm`, and `Rm`.
- `Papers/arxiv_1304_4073/IdenticalNPBasic.lean`: `WAR(P2(NP)) = 1`, `WAR(Pm(NP)) > 1` ($m \ge 3$) with repaired $r_m'$, Lemma 1, and `WAR(P3(NP)) ≤ √5 - 1`.
- `Papers/arxiv_1304_4073/IdenticalNPPairs.lean` & `IdenticalNP.lean`: LPT algorithm (`lptAssign`), two-job pairing majorization, and Theorem 2 (`WAR(Pm(NP)) ≤ 3 / 2`).
- `Papers/arxiv_1304_4073/IdenticalPPFP.lean`: Lemma 3, explicit McNaughton wrap construction, Theorem 4 (`WAR(Pm(PP)) = 1`), and Theorem 5 (`WAR(Pm(FP)) = 1`).
- `Papers/arxiv_1304_4073/RelatedCore.lean` & `Related.lean`: Lemmas 6–8, Theorem 9, Lemma 10, and Theorem 11.
- `Papers/arxiv_1304_4073/Unrelated.lean`: Lemma 12 (`WAR(Rm) ≤ √m`) and Theorem 13.
- `Papers/arxiv_1304_4073/Witnesses.lean`: concrete non-degenerate joint-hypothesis witnesses for all custom scheduling structures, predicates, and repaired parameter bounds.

### Upstream Declarations Reused
- **TauCeti**: `TauCeti.prefixSum`, `TauCeti.prefixSum_def`, `TauCeti.prefixSum_zero`, `TauCeti.prefixSum_min`, `TauCeti.prefixSum_of_le`, `TauCeti.monotone_prefixSum` (`TauCeti.Algebra.BigOperators.Finset.PartialSum`).
- **Mathlib**: `Tuple.sortDesc`, `Tuple.antitone_sortDesc` (`Mathlib.Data.Fin.Tuple.Sort`), `Monovary.sum_mul_comp_perm_le_sum_mul` (`Mathlib.Algebra.Order.Rearrangement`), `ENNReal` (`Mathlib.Data.ENNReal.Basic`), `Real.sqrt` (`Mathlib.Analysis.Real.Sqrt`), `Equiv.Perm`, `Finset`, and `Multiset`.

## Building & Verification

```bash
lake build
lake exe module-system Papers.arxiv_1304_4073
lake exe axioms --module Papers.arxiv_1304_4073
lake exe runLinter --no-build
```
