# An exact algorithm with the time complexity of $O^*(1.299^m)$ for the weighed mutually exclusive set cover problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Songjian Lu and Xinghua Lu (`arXiv:1302.5820`).

## Overview

This formalization covers all mathematical claims in Sections 2 and 3 of `arXiv:1302.5820`:

1. **NP-hardness and NP-completeness (Section 2, Theorem 2.1, `main.tex:174-241`)**:
   - The set-level combinatorial optimization reduction from *Maximum Set Packing* to *Mutually Exclusive Set Cover* (`OptimizationReduction.lean`).
   - Formal polynomial-time Karp reductions (`IndependentSet ≤_P MaximumSetPacking ≤_P MutuallyExclusiveSetCover ≤_P WeightedMutuallyExclusiveSetCover`), `NPHard`, and `NPComplete` proofs over `Cslib.Complexity` (`NPHardness.lean`).
2. **Algorithm-1 (`WMES-Cover`), exactness, and search-tree bounds (Section 3, Propositions 3.1–3.3, `main.tex:275-520`)**:
   - Search-tree relation `IsAlg1Tree` capturing all valid executions of repaired Algorithm-1 under arbitrary tie-breaking choices, with existence (`exists_isAlg1Tree`) and exact minimum-weight optimality over nonnegative real weights `w : Finset α → ℝ≥0` (`isAlg1Tree_correct`, `Algorithm.lean`).
   - Characteristic-polynomial branching-recurrence framework (Footnote ‡, recurrences (1)–(9)) and leaf bounds of at most $1.273^m$ for 2-branch trees (Proposition 3.1 / `main_PR_2`), at most $1.299^m$ for $\le 3$-branch trees (Proposition 3.2 / `main_PR_3`), and at most $1.299^m$ in general (Proposition 3.3 / `main_PR_4`), plus exact integer node and depth bounds (`SearchTreeBounds.lean`).
3. **Executable algorithm and $O^*(1.299^m)$ time complexity (Section 3, Theorem 3.4, `main.tex:523-572`)**:
   - Concrete stack-recursion implementation `wmescScheme` with polynomial-time step, leaf, preprocessing (`rootNode`), and fuel (`wmescFuel`) certificates (`StackAlg.lean`).
   - Exact solver `wmescSolve` (`wmescSolve_exact`) and decision procedure `wmescDecide` (`wmescDecide_iff`) proved computable on a multi-tape Turing machine (`Turing.MultiTapeTM.ComputableInO`) in time $O^*(1.299^m)$ and polynomial space (`wmesc_exact_algorithm_time_complexity`, `wmescDecide_time_complexity`, `TimeComplexity.lean`).

## Modules and Paper Mapping

| Paper Reference | Formalized Declarations | Module |
|---|---|---|
| Section 2 definitions (`main.tex:166-187`) | `IsMutuallyExclusiveCover`, `IsMinWeightCover`, `IsSetPacking`, `IsMaxSetPacking`, `MaximumSetPacking`, `MutuallyExclusiveSetCover`, `WeightedMutuallyExclusiveSetCover` | `Defs.lean` |
| Section 3 definitions (`main.tex:246-274`) | `neighbor`, `degree`, `partner`, `neighborIn`, `degreeIn`, `neighborOut`, `degreeOut`, `removeSetFamily` | `Defs.lean` |
| Theorem 2.1 combinatorial gadget (`main.tex:191-240`) | `luGround`, `luF1`, `luF2`, `luF3`, `luFamily`, `card_eq_of_luReduction`, `luReduction_isMaxSetPacking` | `OptimizationReduction.lean` |
| Theorem 2.1 (`main.tex:188-241`) & weighted corollary (`main.tex:174-178`) | `maximumSetPacking_npHard`, `polyTimeReducible_maxSetPacking_mesc`, `mutuallyExclusiveSetCover_npHard`, `mutuallyExclusiveSetCover_npComplete`, `weightedMutuallyExclusiveSetCover_npHard`, `weightedMutuallyExclusiveSetCover_npComplete` | `NPHardness.lean` |
| Algorithm-1 (`WMES-Cover`, Figure 2, `main.tex:275-346`) | `SearchTree`, `IsAlg1Tree`, `exists_isAlg1Tree`, `isAlg1Tree_correct` | `Algorithm.lean` |
| Footnote ‡ & recurrences (1)–(9) (`main.tex:387-519`) | `recurrence_le_pow`, `charPoly_rec1`, `charPoly_rec2`, `charPoly_rec3`, `charPoly_rec6`, `charPoly_rec6_out1`, `charPoly_rec7`, `charPoly_rec9` | `SearchTreeBounds.lean` |
| Proposition 3.1 (`main_PR_2`, `main.tex:366-409`) | `leaves_le_of_only_two_branches` | `SearchTreeBounds.lean` |
| Proposition 3.2 (`main_PR_3`, `main.tex:412-473`) | `leaves_le_of_branches_le_three` | `SearchTreeBounds.lean` |
| Proposition 3.3 (`main_PR_4`, `main.tex:476-520`) | `leaves_le`, `depth_le`, `nodes_le`, `leaves_le_nat_bound`, `nodes_le_nat_bound` | `SearchTreeBounds.lean` |
| Theorem 3.4 (`main_TH_2`, `main.tex:523-572`) | `wmescScheme`, `wmescScheme_polyTime`, `wmescScheme_eval`, `wmescSolve`, `wmescSolve_exact`, `wmesc_exact_algorithm_time_complexity`, `wmescDecide_iff`, `wmescDecide_time_complexity`, `nat_exp_factor_le_real` | `StackAlg.lean`, `StackEval.lean`, `TimeComplexity.lean` |

## Formalization Notes

During formalization of the pseudocode in Figure 2 (`WMES-Cover`, `arXiv:1302.5820`, `main.tex:275-346`), two literal pseudocode steps required small, standard repairs to ensure exactness on all inputs while preserving all recurrence analyses and search-tree bounds:

1. **Step 4 (`main.tex:292-294`, `arXiv:1302.5820`)**: When a minimum-degree element $x \in X$ has $\mathrm{degree}(x) = 1$ with unique covering set $S \in \mathrm{neighbor}(x)$, the literal pseudocode in Figure 2 recurses on $(X \setminus \{x\}, \mathcal{F} \setminus \mathrm{neighbor}(x))$. When $|S| \ge 2$, leaving $S \setminus \{x\}$ uncovered in the ground set and retaining other sets intersecting $S \setminus \{x\}$ can either falsely report infeasibility (`Papers.arxiv_1302_5820.literal_step4_fails_noSolution` on $X = \{0, 1\}$, $\mathcal{F} = \{\{0, 1\}\}$) or return a non-disjoint collection (`Papers.arxiv_1302_5820.literal_step4_fails_overlap` on $X = \{0, 1\}$, $\mathcal{F} = \{\{0, 1\}, \{1\}\}$). Removing $S$ from $X$ and $\bigcup_{u \in S} \mathrm{neighbor}(u)$ from $\mathcal{F}$ (matching Steps 6.1 and 6.2) restores exactness (`IsAlg1Tree.step4`, `isAlg1Tree_correct`).
2. **Step 6.3.2.2 (`main.tex:319-321`, `arXiv:1302.5820`)**: When $d > 2$, $\mathrm{degree}_{\mathrm{out}}(y) = 1$ with $\mathrm{neighbor}_{\mathrm{out}}(y) = \{W'\}$, and $W \in \mathrm{neighbor}(x) \setminus \mathrm{neighbor}(y)$, the literal pseudocode includes $\{W', W\}$ in the first branch without checking $W \cap W' = \emptyset$. On the symmetric instance `step6322X = {0, 1, 2}`, `step6322F = {{0, 2}, {0, 1}, {0, 1, 2}, {1, 2}}` with weights $1, 10, 10, 1$, every element has minimum degree $3$ and every valid tie-breaking choice of $(x, y, W', W)$ has $W' \cup W = X$ with $W \cap W' \neq \emptyset$ (`Papers.arxiv_1302_5820.literal_step6322_fails_all_choices`), causing the literal first branch to return an invalid overlapping pair of weight $2$ that beats the unique valid cover $\{\{0, 1, 2\}\}$ of weight $10$ (`Papers.arxiv_1302_5820.literal_step6322_weight_beats_optimum`). Guarding the first branch with `Disjoint W W'` (pruning the infeasible branch when $W$ and $W'$ intersect) restores exactness (`Papers.arxiv_1302_5820.repaired_step6322Counterexample_exact`, `isAlg1Tree_correct`) while preserving all leaf bounds in Propositions 3.1–3.3.

In addition, in the combinatorial construction of Theorem 2.1 (`main.tex:191-240`, `arXiv:1302.5820`), the set-level bijection assumes a nonempty ground set $n = |X'| \ge 1$ so that subsets in $\mathcal{F}''$ (of size $\ge n + 1 \ge 2$) are distinct from the singletons in $\mathcal{F}' \cup \mathcal{F}'''$; in the complexity-theoretic Karp reduction `maxSetPackingToMESC` (`NPHardness.lean`), empty candidate sets and boundary cases ($k \le e$ or $m < k - e$) are handled directly before invoking Lu and Lu's exact construction on nonempty sets with $n \ge 1$.

## Source & Attribution

- **Title**: *An exact algorithm with the time complexity of $O^*(1.299^m)$ for the weighed mutually exclusive set cover problem*
- **Author(s)**: Songjian Lu, Xinghua Lu
- **Copyright**: Copyright © 2013 Songjian Lu, Xinghua Lu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1302.5820 (`arXiv:1302.5820v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
