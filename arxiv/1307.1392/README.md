# An Inequality for the Number of Vertices with an Interval Spectrum in Edge Labelings of Regular Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **N. N. Davtyan** and **R. R. Kamalian**, *"An inequality for the number of
vertices with an interval spectrum in edge labelings of regular graphs"*, `arXiv:1307.1392v1` (2013).

All definitions, structural propositions, intermediate counting steps, main bounds, corollaries, and
sharpness witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

## Formalization Notes

Source: N. N. Davtyan and R. R. Kamalian, *"An inequality for the number of vertices with an
interval spectrum in edge labelings of regular graphs"*, `arXiv:1307.1392v1` (2013).

None.

## Source & Attribution

- **Title**: *An inequality for the number of vertices with an interval spectrum in edge labelings of regular graphs*
- **Author(s)**: N. N. Davtyan, R. R. Kamalian
- **Copyright**: Copyright © 2013 N. N. Davtyan, R. R. Kamalian (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1307.1392 (`arXiv:1307.1392v1`, `arXiv:1307.1392`); arXiv math.CO (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Module Map

Let $G$ be a finite undirected simple graph and $\varphi : E(G) \to \{1, \dots, |E(G)|\}$ a
bijective edge labeling (`SimpleGraph.IsBijectiveEdgeLabeling φ`). The incident spectrum of a vertex
$x \in V(G)$ is `φ.incidentColorSet x`, and `intervalSpectrumVerts G φ` ($V_{\mathrm{int}}(G,
\varphi)$) is the set of vertices whose incident spectrum is a nonempty finite interval of
consecutive integers (`IsIntervalSet`). All declarations reside in `namespace Papers.arxiv_1307_1392`:

- `Papers/arxiv_1307_1392/Defs.lean`:
  - `IsIntervalSet`: nonempty finite consecutive-integer subsets of `ℕ`, with equivalences to
    closed intervals in `ℤ` (`isIntervalSet_iff_natCast_image_eq_Icc`), order-connected nonempty
    finite sets (`isIntervalSet_iff_nonempty_finite_ordConnected`), and `Finset.IsConsecutiveInterval`
    (`isIntervalSet_coe_finset_iff`).
  - `isBijectiveEdgeLabeling_iff_mapsTo_and_injective`, `intervalSpectrumVerts`, and
    `surroundingSubgraph` ($\mathrm{Surr}[H\text{ in }G]$ defined via `SimpleGraph.edistToSet`).
  - `intervalSpectrumVerts_induce_isAcyclic_and_components_path` (`main.tex`, Proposition 1): when
    $\delta(G) \ge 2$ and $V_{\mathrm{int}}(G, \varphi) \ne \emptyset$, the induced subgraph
    $G[V_{\mathrm{int}}(G, \varphi)]$ is a forest whose connected components are isomorphic to
    `pathGraph`.
- `Papers/arxiv_1307_1392/MainBounds.lean`:
  - `componentSubgraph` and `componentSubgraphCoeIso`: induced subgraphs $P_i \subseteq G$ of the
    connected components of $G[V_{\mathrm{int}}(G, \varphi)]$.
  - `ncard_surroundingSubgraph_componentSubgraph_edgeSet` and
    `disjoint_surroundingSubgraph_componentSubgraph_edgeSet`: $|E(\mathrm{Surr}[P_i\text{ in }G])| =
    (r - 1)|V(P_i)| + 1$ and pairwise edge disjointness across distinct components.
  - `ncard_intervalSpectrumVerts_le_floor_of_isRegularOfDegree` (`main.tex`, Theorem 1):
    $$|V_{\mathrm{int}}(G, \varphi)| \le \left\lfloor \frac{r \cdot |V(G)| -
    2 \cdot \eta(G[V_{\mathrm{int}}(G, \varphi)])}{2 \cdot (r - 1)} \right\rfloor$$
    for every finite $r$-regular simple graph $G$ with $r \ge 2$ and $\varphi \in \tau(G)$, together
    with natural-number division form `ncard_intervalSpectrumVerts_le_div_of_isRegularOfDegree`.
  - `ncard_intervalSpectrumVerts_le_floor_sub_two_of_isRegularOfDegree`,
    `ncard_intervalSpectrumVerts_le_floor_of_cubic`, and
    `ncard_intervalSpectrumVerts_le_floor_sub_two_of_cubic` (`main.tex`, Corollaries 1–3; the
    component-independent `- 2` bounds carry the standard nonempty-graph hypothesis `[Nonempty V]`).
- `Papers/arxiv_1307_1392/Sharpness.lean`:
  - `cubic_sharpness_witness`: explicit bijective `[1, 6]` edge labeling of $K_4$ achieving
    $|V_{\mathrm{int}}| = 2$ and $\eta = 1$ (equality in Theorem 1 and Corollaries 1–3).
  - `two_component_sharpness_and_strict_improvement`: explicit bijective `[1, 6]` edge labeling of
    $K_3 \sqcup K_3$ achieving $|V_{\mathrm{int}}| = 4$ and $\eta = 2$ (equality in Theorem 1 and
    strict improvement over Corollary 1's bound of $5$).
