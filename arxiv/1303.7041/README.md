# The Core of the Games with Fractional Linear Utility Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Monica Patriche, *"The core of the games with fractional linear utility
functions"* (`arXiv:1303.7041v1`, submitted 2013-03-28), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified in Monica Patriche, *"The core of the games
with fractional linear utility functions"* (`arXiv:1303.7041v1`, `main.tex`), together with
compiling Lean counterexamples satisfying the standing assumptions of the paper and the repaired
statements proved in `Papers/arxiv-1303.7041/`.

---

### 1. Inequality-Constrained Charnes–Cooper Transformation Without Numerator Nonnegativity

- **Source location**: `main.tex`, Section 2.1, lines 313–318
  (second theorem attributed to Schaible) in `arXiv:1303.7041v1`.
- **Note**: Unlike the first Schaible theorem on lines 305–311 (which assumes
  $\exists \xi \in \Delta,\, N(\xi) \ge 0$), the second theorem omits any nonnegativity condition
  on the numerator $N(x)$ while still referring to the inequality-constrained transformed program
  (3) ($d^\top y + d_0 t \le 1$, $A y - t b(S) \le 0$, $t > 0, y \ge 0$). When the maximum value of
  $N(x)/D(x)$ on $\Delta$ is strictly negative, scaling $(t, y) \to (0^+, 0)$ drives
  $c^\top y + c_0 t$ toward $0$, so no point $(t^*, y^*)$ with $t^* > 0$ attains a global maximum
  of (3) under $d^\top y + d_0 t \le 1$ (and its $t \ge 0$ closure attains $0$ rather than
  $\max_{\Delta} N/D$). In Schaible (1976), unconditional equality of optimal values without a
  sign hypothesis on $N$ holds for the equality-normalized Charnes–Cooper program
  $d^\top y + d_0 t = 1$.
- **Lean counterexample**: `Papers.arxiv_1303_7041.exists_frac_max_not_transformedPos_max_of_neg`
  (`Papers/arxiv_1303_7041/SingleObjective.lean`), on $\Delta = [0, 1]$ (nonempty and compact) with
  $D(x) = 1 > 0$ and $N(x) = -1$.
- **Amended statements**: `Papers.arxiv_1303_7041.schaible_eq_max_of_frac_max` (equality
  normalization $d^\top y + d_0 t = 1$, without any sign assumption on $N$), together with
  `Papers.arxiv_1303_7041.schaible_transformed_max_of_frac_max` (inequality form under
  $\exists \xi \in \Delta,\, N(\xi) \ge 0$) and unconditional concavity/convexity in
  `Papers.arxiv_1303_7041.concaveOn_transformedObj` and
  `Papers.arxiv_1303_7041.convex_transformedPosSet`.

---

### 2. Nonnegative Resource Endowments in Fractional Production Balancedness

- **Source location**: `main.tex`, Section 2.1–2.2 (lines 244–246,
  271–272, 341–394) and Section 3.1–3.2 (lines 529, 617–674) in `arXiv:1303.7041v1`.
- **Note**: Unlike Section 4 (line 819, which explicitly specifies initial
  endowments $e_i \in \mathbb{R}_+^m$), Sections 2 and 3 type player resource vectors in
  $\mathbb{R}^m$ without stating $b^i \ge 0$. In the proofs of balancedness on lines 372–376 and
  655–660, the coalitional sum $\sum_{S \in \mathcal{B}} \frac{\gamma(S)}{\gamma'} t(S) b(S)$ is
  rewritten as $(\sum_{S \in \mathcal{B}} \frac{\gamma(S)}{\gamma'} b(S))(\sum_{S \in \mathcal{B}}
  \frac{\gamma(S)}{\gamma'} t(S))$, which does not hold in general when $t(S)$ varies with $S$;
  meanwhile, the dual core argument on lines 468–472 relies on $b(N) - b(S) \ge 0$ (i.e.,
  $b^i \ge 0$). If $b^i$ is permitted to have negative coordinates, $(N, V)$ can fail to be
  balanced and have an empty core even when every nonempty coalition has a nonempty compact
  feasible set $D_S$, strictly positive denominator $D(x) \ge 1$, nonnegative numerator
  $N(x) \ge 0$, and $\gamma > \max(\gamma^*, n)$.
- **Lean counterexample**:
  `Papers.arxiv_1303_7041.exists_neg_endowment_not_isBalancedTUGame_and_empty_core`
  (`Papers/arxiv_1303_7041/SingleObjective.lean`), on two players, two resources, and two goods.
- **Amended statements**: `Papers.arxiv_1303_7041.singleObjGame_isBalancedTUGame`,
  `Papers.arxiv_1303_7041.exists_inCore_singleObjGame`,
  `Papers.arxiv_1303_7041.equalDualAlloc_inCore_singleObjGame` (`SingleObjective.lean`), and
  `Papers.arxiv_1303_7041.multiObjProdGame_isBalancedSetGame` (`MultiobjectiveGame.lean`), making
  `∀ i, 0 ≤ b i` explicit.

---

### 3. Nonzero Right-Hand Side in Primal-to-Dual Multiobjective LP Characterization

- **Source location**: `main.tex`, Section 3.2, lines 725–730
  (fourth multiobjective LP duality theorem) in `arXiv:1303.7041v1`.
- **Note**: Sufficiency ($\exists w^* \in T_d,\, z(x^*) = g(w^*) \implies x^*$
  is primal Pareto optimal and $w^*$ is dual Pareto optimal) holds for every $b \in \mathbb{R}^m$,
  and simultaneous attainment of at least one zero-gap primal–dual pair (lines 713–723) also holds
  for every $b \in \mathbb{R}^m$ (including $b = 0$, witnessed at $x^* = 0$). However, the
  necessity direction for an arbitrary primal Pareto optimal $x^*$ requires $b \neq 0$: when
  $b = 0$, the dual objective $g(w) = w b$ vanishes identically, whereas $T_p = \{x \ge 0 \mid
  A x = 0\}$ can admit Pareto optimal rays with $C x^* \neq 0$ even when $T_d \neq \emptyset$. In
  all applications in Sections 3 and 4, the augmented right-hand side $b' = (1_I, 0)$ satisfies
  $b' \neq 0$ automatically.
- **Lean counterexample**: `Papers.arxiv_1303_7041.exists_zero_rhs_primalParetoOpt_no_dual_eq`
  (`Papers/arxiv_1303_7041/MultiobjectiveDuality.lean`), on $r = 2, m = 1, p = 1$ with $A = 0$,
  $b = 0$, $C = (1, -1)^\top$, and $x^* = (1)$.
- **Amended statements**: `Papers.arxiv_1303_7041.isMolpPrimalParetoOpt_iff_exists_dual_eq`
  (adding `b ≠ 0`), alongside unconditional `Papers.arxiv_1303_7041.molp_paretoOpt_of_obj_eq`,
  `Papers.arxiv_1303_7041.molp_strong_duality_equiv`, and the dual-to-primal converse
  `Papers.arxiv_1303_7041.exists_molpPrimalParetoOpt_eq_of_isMolpDualParetoOpt` (valid for all
  $b$, including $b = 0$).

---

### 4. Dual Objective Sum, Slack Variables, and Nonnegativity in Multiobjective Stable Outcomes

- **Source location**: `main.tex`, Section 3.2 (lines 735–811) and
  Section 4 (lines 999–1077) in `arXiv:1303.7041v1`.
- **Note**:
  1. In both stable-outcome theorems, the equal-share payoff is written as
     $u_{ik} = \frac{1}{n} \omega^*_{k1}$ (taking only the first column of row $k$ of the dual
     matrix $\omega^*$). Because the augmented right-hand side is $b' = (1_I, 0)$ with $|I| = r$
     (Section 3, line 756) or $|I| = n$ (Section 4, line 1021), the $k$-th component of the dual
     objective $g(\omega^*) = \omega^* b'$ is $(\omega^* b')_k = \sum_{j \in I} \omega^*_{k j}$,
     which coincides with $\omega^*_{k1}$ only when $|I| = 1$. For $|I| \ge 2$, a dual Pareto
     optimal matrix $\omega^*$ can satisfy $\omega^*_{k1} = 0$ and $\omega^*_{k2} > 0$, making the
     literal first-column formula equal to $0 \in V(S) \setminus \mathrm{Max}\, V(S)$ and hence
     outside both $SO(N, V)$ and $I(N, V)$.
  2. Passing from the inequality-constrained homogenized problems (6) and (11) to the equality-form
     primal (7) requires nonnegatively constrained slack variables $A'(S)(y, t) + s = b'$,
     $s \ge 0$.
  3. Because $SO(N, V)$ and $I(N, V)$ consist of nonnegative payoff arrays, $u \ge 0$ requires
     $\omega^* b' \ge 0$. This holds automatically whenever every objective numerator $N_k(x)$ is
     nonnegative on $D_N$, whereas the weaker standing condition $I^C = \emptyset$ ($\forall k,\,
     \exists x \in D_N,\, N_k(x) \ge 0$) allows a Pareto optimal point to have a negative objective
     coordinate.
- **Lean counterexamples**:
  - `Papers.arxiv_1303_7041.exists_dualParetoOpt_first_col_not_mem_stableOutcomeSet`
    (`Papers/arxiv_1303_7041/MultiobjectiveGame.lean`)
  - `Papers.arxiv_1303_7041.exists_dualParetoOpt_neg_coord_under_posNumIndexSet_eq_univ`
    (`Papers/arxiv_1303_7041/MultiobjectiveGame.lean`)
  - `Papers.arxiv_1303_7041.exists_exchange_dualParetoOpt_first_col_not_mem_stableOutcomeSet`
    (`Papers/arxiv_1303_7041/ExchangeEconomy.lean`)
- **Amended statements**: `Papers.arxiv_1303_7041.multiEqualDualAlloc_mem_stableOutcomeSet` and
  `Papers.arxiv_1303_7041.multiEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg`
  (`MultiobjectiveGame.lean`), and
  `Papers.arxiv_1303_7041.exchangeEqualDualAlloc_mem_stableOutcomeSet` and
  `Papers.arxiv_1303_7041.exchangeEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg`
  (`ExchangeEconomy.lean`), using $u_{ik} = \frac{1}{|N|} (\omega^* b')_k$ on the slack-extended
  dual problem and establishing simultaneous membership in `stableOutcomeSet`, `imputationSet`,
  and `GameTheory.IsParetoOptimalOn (V Finset.univ)`.

## Source & Attribution

- **Title**: *The core of the games with fractional linear utility functions*
- **Author(s)**: Monica Patriche
- **Copyright**: Copyright © 2013 Monica Patriche (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1303.7041 (`arXiv:1303.7041v1`); arXiv math.OC (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, theorem, corollary, and unlabelled proposition across Sections 1–4 of
`arXiv:1303.7041v1` is formalized in `namespace Papers.arxiv_1303_7041` in Lean with standard
axioms (no external axioms or unproven assumptions). Note that while the introductory outline on
line 230 of `main.tex` briefly mentions a fuzzy-parameter model for Section 4, the compiled
Section 4 (`\section{Exchange economies}`, lines 813–1078) develops pure exchange economies with
fractional linear utility functions (matching the abstract and lines 223–225), which is formalized
in full in `ExchangeEconomy.lean`.

### Formalization Notes on Standard Literature Conventions

- **Nonempty coalitions and empty-coalition normalization**: Following line 497 of `main.tex`
  (where coalitions are nonempty subsets of $N$) and line 916 ($V(\emptyset) = \{0\}$), balanced
  collections range over nonempty subsets of $N$, and $V(\emptyset)$ is normalized to $0$ (in the
  single-objective game) and $\{0\}$ (in the set-valued multiobjective and exchange games). Under
  this standard convention, the maximum balancing weight sum $\gamma^*$ equals $|N|$
  (`maxBalancedWeightSum_eq_card`), and `GameTheory.InCore` holds across all subsets of $N$.
- **Isermann semi-positive vector order in multiobjective LP duality**: Following Isermann (1977)
  and Nishizaki–Sakawa (1999, 2001), vector inequality $a \le b$ on $\mathbb{R}^r$ in the dual
  constraint (8) (`w A u ≤ C u for no u ∈ ℝ₊^p`) and weak duality (`¬ (g(w) ≤ z(x))`) denotes
  semi-positive Pareto dominance ($\forall k,\, a_k \le b_k$ and $a \neq b$), which coincides with
  `<` in Mathlib's `Pi` partial order on `r → ℝ`.

## Module Structure & Section Correspondence

| Paper Section (`main.tex`) | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sec. 1 & 2.1, 3.1–3.2 (lines 200–201, 236–240, 574–605) | `Papers/arxiv_1303_7041/CooperativeCore.lean` | `IsBalancedCollection`, `maxBalancedWeightSum_eq_card`, `IsBalancedTUGame`, Bondareva–Shapley theorem `nonempty_inCore_iff_isBalancedTUGame`, `paretoDownwardNonneg`, `IsBalancedSetGame`, `IsSuperadditiveSetGame`, `imputationSet`, `stableOutcomeSet`. |
| Sec. 2.1–2.2 (lines 242–487) | `Papers/arxiv_1303_7041/SingleObjective.lean` | Fractional linear production problems (1)–(3), Schaible transformations `charnesCooperQuotSet_eq_transformedPosSet`, `schaible_transformed_max_of_frac_max`, `schaible_eq_max_of_frac_max`, `concaveOn_transformedObj`, `convex_transformedPosSet`, single-objective game `singleObjGame`, balancedness `singleObjGame_isBalancedTUGame`, core nonemptiness `exists_inCore_singleObjGame`, LP dual core allocation `equalDualAlloc_inCore_singleObjGame`, and `Fin 3` benchmark `exists_joint_singleObj_benchmark_fin3`. |
| Sec. 3.1–3.2 foundations (lines 542–575, 680–731) | `Papers/arxiv_1303_7041/MultiobjectiveDuality.lean` | Isermann multiobjective LP duality (`molp_weak_duality`, `molp_paretoOpt_of_obj_eq`, `molp_strong_duality_equiv`, `isMolpPrimalParetoOpt_iff_exists_dual_eq`, dual converse `exists_molpPrimalParetoOpt_eq_of_isMolpDualParetoOpt`), slack-variable inequality bridge `molpDualObj_mem_paretoOptimalOn_of_slack_dualParetoOpt`, Chakraborty–Gupta compactness `isCompact_multiTransformedLPSet_of_isBounded`, and Pareto external stability `exists_isParetoOptimalOn_ge_of_isCompact`. |
| Sec. 3.1–3.2 (lines 488–675, 733–812) | `Papers/arxiv_1303_7041/MultiobjectiveGame.lean` | Chakraborty–Gupta feasibility `chakrabortyGupta_multiQuotSet_nonempty_and_convex`, multiobjective production game `multiObjProdGame`, balancedness `multiObjProdGame_isBalancedSetGame`, balanced non-superadditive witness `exists_multiObjProdGame_balanced_and_not_superadditive`, dual stable-outcome and imputation membership `multiEqualDualAlloc_mem_stableOutcomeSet` and `multiEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg`, and `Fin 3` benchmark `exists_joint_multiObj_benchmark_fin3`. |
| Sec. 4 (lines 813–1078) | `Papers/arxiv_1303_7041/ExchangeEconomy.lean` | Pure exchange economy allocations `IsFeasibleExchangeAlloc`, coalitional matrix `exchangeCoalitionMatrix` and `Fin (n * m)` reindexing `exchangeCoalitionMatrixFin`, automatic compactness `isCompact_exchangeFeasibleSet`, balancedness `exchangeGame_isBalancedSetGame`, dual stable-outcome and imputation membership `exchangeEqualDualAlloc_mem_stableOutcomeSet` and `exchangeEqualDualAlloc_mem_stableOutcomeSet_of_num_nonneg`, and `Fin 2` benchmark `exists_joint_exchange_benchmark_fin2`. |

See `## Formalization Notes` for statement discrepancies identified during formalization, together
with their compiling Lean counterexamples and amended statements.
