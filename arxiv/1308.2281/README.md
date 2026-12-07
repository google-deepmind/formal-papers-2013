# On the Determinant of the Distance Matrix of a Bicyclic Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shi-Cai Gong, Ju-Li Zhang, and Guang-Hui Xu, *"On the determinant of the
distance matrix of a bicyclic graph"* (`arXiv:1308.2281v1`, 2013).

## Source & Attribution

- **Title**: *On the determinant of the distance matrix of a bicyclic graph*
- **Author(s)**: Shi-Cai Gong, Ju-Li Zhang, Guang-Hui Xu
- **Copyright**: Copyright © 2013 Shi-Cai Gong, Ju-Li Zhang, Guang-Hui Xu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1308.2281 (`arXiv:1308.2281v1`); arXiv math.CO (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, remark specializations, and concrete non-vacuity
witnesses of `arXiv:1308.2281v1` are formalized inside `namespace Papers.arxiv_1308_2281` and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorem axioms and zero open-conjecture hypotheses.

Graph carriers, distance matrices (`SimpleGraph.distanceMatrix`), pendant-path attachments
(`SimpleGraph.attachPendantPaths`), bridge joins (`SimpleGraph.bridgeJoin`), wedge sums
(`SimpleGraph.wedgeGraph`), unicyclic/bicyclic predicates (`SimpleGraph.IsUnicyclic`,
`SimpleGraph.IsBicyclic`), and simple cycles (`SimpleGraph.SimpleCycle`) are imported directly from
`Mathlib` and `PaperLib`.

## Module Map

- `Papers/arxiv-1308.2281.lean` — Top-level umbrella exporting all five paper modules.
- `Papers/arxiv_1308_2281/Preliminaries.lean` — Section 2 preliminary results:
  - Auxiliary matrices `matB`, `matC`, `vecF`, `matH`, tridiagonal determinant `det_matC`, unitness
    `isUnit_det_matC`, and inverse quadratic form `vecF_dotProduct_inv_mulVec_vecF` (Lemma 2.1).
  - Closed-form repeated-root linear recurrence solutions `eq_of_recurrence_neg_four` and
    `eq_of_recurrence_neg_four_bounded` for $f(n) = -4 f(n-1) - 4 f(n-2)$ (Lemma 2.2).
  - Vertex-independence of attaching a single pendant edge (`attachPendantEdgeIso`,
    `det_distanceMatrix_wedge_pathGraph_two_indep`, `det_distanceMatrix_attachPendant_one_indep`,
    Lemma 2.3).
  - Bridge-to-pendant contraction (`det_distanceMatrix_bridgeJoin_eq_wedge_pendant`, Lemma 2.4).
- `Papers/arxiv_1308_2281/InftyGraph.lean` — Sections 1 and 3 infinity-graph structure and
  reductions:
  - Infinity graphs `inftyGraph` ($\infty(p, k, q)$) and central-pendant bicyclic graphs
    `inftyPendantGraph` ($G(p, q; n)$) with distance matrix `inftyDistanceMatrix` ($D_n$),
    connectedness, edge counts, center degree `degree_inftyCenter`, and bicyclicity
    `isBicyclic_inftyGraph`, `isBicyclic_inftyPendantGraph`.
  - Iterated bridge-path contraction `det_distanceMatrix_inftyGraph_attachPendantPaths` and
    planted-tree determinant reduction `det_distanceMatrix_eq_inftyDistanceMatrix` (Theorem 3.1).
  - Second-order recurrence `det_inftyDistanceMatrix_add_two` and `det_inftyDistanceMatrix_rec`
    ($\det D_n = -4 \det D_{n-1} - 4 \det D_{n-2}$ for $n \ge 2$, Theorem 3.2).
- `Papers/arxiv_1308_2281/BaseDeterminants.lean` — Section 3 base determinants $\det D_0$ and
  $\det D_1$ (Theorem 3.3):
  - Cycle-swap symmetry `inftyPendantSwapIso`, `det_inftyDistanceMatrix_comm` and even-cycle
    vanishing `det_inftyDistanceMatrix_even_left`, `det_inftyDistanceMatrix_even_right`,
    `det_inftyDistanceMatrix_of_even`, `det_inftyDistanceMatrix_zero_one_of_even`.
  - Reduced odd-cycle distance block `matDp` ($D^p = D^* - \mathbf{1} d_1^T - d_1 \mathbf{1}^T$,
    Eq. (3.1)), `det_matDp`, unitriangular congruence to the `matB` block core, and
    Schur-complement evaluation `det_inftyDistanceMatrix_odd_zero_commRing`,
    `det_inftyDistanceMatrix_odd_one_commRing`, `det_inftyDistanceMatrix_zero_one_of_odd`.
- `Papers/arxiv_1308_2281/DisjointCycles.lean` — Sections 1 and 3 induced-subgraph
  characterization:
  - Induced $\infty(p, k, q)$ embedding `exists_inftyGraph_embedding_of_disjoint_simpleCycles` for
    any finite bicyclic graph with two edge-disjoint simple cycles.
- `Papers/arxiv_1308_2281/MainResults.lean` — Section 3 main formula, disjoint-cycle determinant
  evaluation, planted-tree independence, remark specializations, and witnesses:
  - General $G(p, q; n)$ and bicyclic determinant formulas `det_inftyDistanceMatrix_of_odd`,
    `det_distanceMatrix_bicyclic_of_even`, `det_distanceMatrix_bicyclic_of_odd`, and
    `det_distanceMatrix_bicyclic_infty` (Theorem 3.4, Eq. (3.2)).
  - Disjoint-cycle determinant formula `det_distanceMatrix_bicyclic_of_disjoint_simpleCycles`.
  - Planted-tree structure independence `det_distanceMatrix_eq_of_plantedTrees`.
  - Remark specializations recovering the Graham–Pollack tree formula
    (`inftyOneOneOneIso`, `det_distanceMatrix_isTree_via_infty`) and the Bapat–Kirkland–Neumann
    unicyclic formulas (`inftyCycleIso`, `det_distanceMatrix_isUnicyclic_even_via_infty`,
    `det_distanceMatrix_isUnicyclic_odd_via_infty`) via $\infty(1, 1, 1)$ and $\infty(p, 1, 1)$.
  - Concrete intended-domain joint non-vacuity witnesses (`det_distanceMatrix_inftyGraph_three_one_three`,
    `det_distanceMatrix_inftyGraph_three_two_three`, `det_distanceMatrix_inftyGraph_four_one_three`,
    `det_distanceMatrix_inftyGraph_three_two_three_planted`).

## Formalization Notes

None.
