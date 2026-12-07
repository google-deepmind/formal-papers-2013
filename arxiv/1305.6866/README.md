# Examples of Cyclically-Interval Non-Colorable Bipartite Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. R. Kamalian's preprint *"Examples of cyclically-interval non-colorable bipartite graphs"* (`arXiv:1305.6866v1` / `arXiv:1305.6866v1`, 2013).

## Source & Attribution

- **Title**: *Examples of cyclically-interval non-colorable bipartite graphs*
- **Author(s)**: R. R. Kamalian
- **Copyright**: `\CopyRight { R.R. Kamalian 2013}` (Copyright © 2013 R. R. Kamalian, retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1305.6866 (`arXiv:1305.6866v1` / `arXiv:1305.6866v1`, submitted 2013-05-29); arXiv math.CO (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, graph invariants, and theorems of the preprint are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1305_6866`. No external axiom pillars or unproven conjectures are assumed.

A proper edge $t$-coloring $\varphi : E(G) \to \{1, \dots, t\}$ of a simple graph $G$ (using each of the $t \ge 1$ colors at least once) is a *cyclically-interval $t$-coloring* if for every vertex $x \in V(G)$, either the incident color spectrum $S_G(x, \varphi)$ or its complement $\{1, \dots, t\} \setminus S_G(x, \varphi)$ is a nonempty consecutive integer interval. Writing $\mathfrak{M}_t$ for the class of graphs admitting a cyclically-interval $t$-coloring and $\mathfrak{M} = \bigcup_{t \ge 1} \mathfrak{M}_t$, Kamalian constructs an explicit family of finite, connected, bipartite simple graphs $G(m)$ ($m \ge 2$) of order $\frac{3m^2 - m}{2} + 1$, size $m^3$, and maximum degree $\Delta(G(m)) = \chi'(G(m)) = m^2$, and proves that $G(m) \notin \mathfrak{M}$ for every integer $m \ge 8$.

In addition to all definitions, structural properties of $G(m)$, and the main non-colorability theorem, the formalization proves the introductory positive results for finite nontrivial trees and simple cycles ($n \ge 3$), exhibits $K_3$ as a graph in $\mathfrak{M} \setminus \mathfrak{N}$ (cyclically-interval colorable but not interval colorable), verifies all invariants on the threshold graph $G(8)$ ($93$ vertices, $512$ edges, $\Delta = \chi' = 64$), and constructs an explicit cyclically-interval $4$-coloring of $G(2)$ demonstrating that non-colorability does not hold for all $m \ge 2$.

## Section-to-Module Mapping

| Preprint Content (`Examples_Article.tex`) | Lean Module | Principal Declarations (`Papers.arxiv_1305_6866`) |
|:--- |:--- |:--- |
| Section 1: Consecutive intervals $[p, q]$, `intcyc` sets, and $t$-cyclic intervals | `Papers/arxiv_1305_6866/CyclicIntervalColoring.lean` | `IsIntInterval`, `intcycClosedOne`, `intcycOpenOne`, `intcycOpenTwo`, `intcycClosedTwo`, `IsTCyclicInterval`, `IsTCyclicInterval.union_of_inter_nonempty`, `IsTCyclicInterval.union_three`, `IsTCyclicInterval.subset_intcycClosedTwo_of_one_mem_of_ncard_le` |
| Section 1: Proper edge $t$-colorings $\alpha(G, t), \alpha(G)$, spectra $S_G(x, \varphi)$, cyclically-interval $t$-colorings, classes $\mathfrak{M}_t, \mathfrak{M}$, and cyclic shift normalization | `Papers/arxiv_1305_6866/CyclicIntervalColoring.lean` | `IsProperEdgeTColoring`, `properEdgeTColoringSet`, `properEdgeColoringSet`, `mem_incidentColorSet_iff_exists_edgeSet`, `IsCyclicallyIntervalColoring`, `IsCyclicallyIntervalTColorable`, `IsCyclicallyIntervalColorable`, `cyclicColorShift`, `IsCyclicallyIntervalColoring.exists_incidentColorSet_eq_Icc` |
| Section 1: Interval-coloring embedding, trees, and simple cycles | `Papers/arxiv_1305_6866/CyclicIntervalColoring.lean` | `isCyclicallyIntervalColorable_of_isIntervalColorable`, `isCyclicallyIntervalTColorable_cycleGraph`, `isCyclicallyIntervalColorable_cycleGraph`, `isCyclicallyIntervalColorable_top_fin_three_and_not_isIntervalColorable`, `isCyclicallyIntervalColorable_of_isTree` |
| Section 1: Construction of $V_{0,m}, V_{1,m}, V_{2,m}, E'_m, E''_{i,j,m}, G(m)$, connectedness, bipartiteness, $\Delta(G(m)) = \chi'(G(m)) = m^2$, $|V(G(m))|$, $|E(G(m))|$, and common $V_{1,m}$-neighbors | `Papers/arxiv_1305_6866/KamalianGraph.lean` | `KamalianVertex`, `kamalianVZero`, `kamalianVOne`, `kamalianVTwo`, `kamalianEPrime`, `kamalianEDoublePrime`, `kamalianGraph`, `connected_kamalianGraph`, `isBipartite_kamalianGraph`, `degree_kamalianGraph_xZero`, `degree_kamalianGraph_xOne`, `degree_kamalianGraph_y`, `maxDegree_kamalianGraph`, `chromaticNumber_lineGraph_kamalianGraph`, `card_kamalianVertex`, `card_edgeFinset_kamalianGraph`, `ncard_edgeSet_kamalianGraph`, `exists_xOne_adj_adj` |
| Section 1, Main Theorem ($m \ge 8 \implies G(m) \notin \mathfrak{M}$), existence corollaries, $G(8)$ witness, and $G(2) \in \mathfrak{M}_4$ sharpness | `Papers/arxiv_1305_6866/NonColorability.lean` | `not_isCyclicallyIntervalTColorable_kamalianGraph`, `not_isCyclicallyIntervalColorable_kamalianGraph`, `not_isCyclicallyIntervalColorable_kamalianGraph_int`, `kamalianGraph_properties_and_nonColorable`, `exists_bipartite_connected_not_isCyclicallyIntervalColorable`, `exists_large_bipartite_connected_not_isCyclicallyIntervalColorable`, `kamalianGraph_eight_witness`, `kamalianGraphTwoColoring`, `isCyclicallyIntervalTColorable_kamalianGraph_two`, `isCyclicallyIntervalColorable_kamalianGraph_two` |
| Umbrella export | `Papers/arxiv_1305_6866.lean` | Re-exports all three modules above |
