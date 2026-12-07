# On Interval Edge-Colorings of Outerplanar Graphs (`arXiv:1303.1039`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Petros A. Petrosyan, *On interval edge-colorings of outerplanar graphs* (`arXiv:1303.1039v1`, 2013-03-05), built on `Mathlib` and reusable `PaperLib` graph-coloring and outerplanar-map modules under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Formalization Notes

All mathematical definitions, lemmas, theorems, corollaries, and constructions in `article.tex` (`arXiv:1303.1039v1`, 2013-03-05) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without statement discrepancies:

- **Compiled theorem numbering**: In `article.tex`, the `lemma`, `theorem`, and `corollary` environments share a single counter (`\newtheorem{lemma}[theorem]{Lemma}`, `\newtheorem{corollary}[theorem]{Corollary}`), so the compiled paper numbers them **Lemma 1**, **Theorem 2**–**Theorem 5**, and **Corollary 6**. The Lean declarations `lemma_1`, `theorem_1`–`theorem_4`, and `corollary_triangularFan` correspond respectively to **Lemma 1**, **Theorems 2–5**, and **Corollary 6**.
- **Positive-integer convention for $T_{k,l,m}$**: In the definition of the triangle graph $T_{k,l,m}$, the paper uses $\mathbb{N}$ for positive integers $\{1, 2, \dots\}$ (matching $u_1, \dots, u_{2k-1}$ and $\Delta(T_{k,l,m}) = 4$), which is formalized explicitly as `1 ≤ k`, `1 ≤ l`, `1 ≤ m`.

## Source & Attribution

- **Title**: *On interval edge-colorings of outerplanar graphs*
- **Author(s)**: Petros A. Petrosyan
- **Copyright**: Copyright © 2013 Petros A. Petrosyan (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1303.1039 (`arXiv:1303.1039v1`, 2013-03-05); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results

All compiled mathematical definitions, lemmas, theorems, corollaries, and constructions in `article.tex` (along with the edge-coloring constructions in `pic1.eps`, `pic2.eps`, and `pic3.eps`) are formalized faithfully inside `namespace Papers.arxiv_1303_1039` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [Formalization Notes](#formalization-notes) for the compiled theorem numbering and positive-integer convention.

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_1303_1039`) |
|:--- |:--- |:--- |
| Odd-cycle predicate | `article.tex:218` | `IsOddCycle` |
| Lemma 1 | `article.tex:207–212` | `lemma_1` |
| Theorem 2 | `article.tex:216–314` | `theorem_1` |
| Theorem 3 | `article.tex:327–367` | `theorem_2` |
| Triangle graph $T_{k,l,m}$ | `article.tex:372–384` | `TriangleVert`, `triangleGraph`, `triangleGraph_maxDegree_eq_four` |
| Figure 1 (`pic1.eps`) | `article.tex:316–323, 370–371` | `fig1_triangleGraph_one` |
| Theorem 4 | `article.tex:386–419` | `theorem_3` |
| Triangular fan $TF_n$ & separating triangles | `article.tex:445–452, 519–521` | `FanVert`, `triangularFan`, `triangularFan_isOuterplanarTriangulation`, `triangularFan_card_separatingTriangles` |
| Theorem 5 (Figs. 2–3) | `article.tex:454–512` | `theorem_4` |
| Corollary 6 | `article.tex:514–517` | `corollary_triangularFan` |
| Axenovich's Question (negative answer) | `article.tex:429–432, 444–521` | `axenovich_question_counterexample` |

## Module Layout

- `Papers/arxiv_1303_1039.lean`: Root export module re-exporting all paper theorems and graph families.
- `Papers/arxiv_1303_1039/Defs.lean`: `IsOddCycle`, `triangleGraph`, `triangularFan`, 2-regular outerplanar cycle recognition, and the 4-vertex 5-edge (`K_4 - e`) base coloring.
- `Papers/arxiv_1303_1039/LaminarCircle.lean`: Laminar circle-chord outerplanarity criterion (`isOuterplanar_of_laminarCircle`).
- `Papers/arxiv_1303_1039/SubcubicCase1Surgery.lean`: Odd-cycle exclusion from degree 3 and Case 1 structural surgery lemmas (`case1_external_neighbors`, `case1SplitGraph`, `case12_induce_props`).
- `Papers/arxiv_1303_1039/SubcubicCase1Coloring.lean`: Small and 2-regular base cases, odd-cycle alignment, and Case 1 interval coloring extensions (`case11_extend_coloring`, `case12_oddCycle_coloring`, `case12_extend_coloring`).
- `Papers/arxiv_1303_1039/SubcubicCase2Surgery.lean`: Case 2 `(3, 2, 3)`-triangle contraction surgery lemmas (`case2_external_neighbors`, `case2ContractGraph`).
- `Papers/arxiv_1303_1039/SubcubicCase2Coloring.lean`: Case 2 odd-cycle coloring and extension (`case2_oddCycle_coloring`, `case2_extend_coloring`).
- `Papers/arxiv_1303_1039/Subcubic.lean`: Main Section 2 results (`lemma_1`, `theorem_1`, `theorem_2`).
- `Papers/arxiv_1303_1039/TriangleGraphGeom.lean`: 2-vertex-connectivity and outerplanarity of `triangleGraph`.
- `Papers/arxiv_1303_1039/TriangleGraph.lean`: Vertex degrees, `triangleGraph_maxDegree_eq_four`, `theorem_3`, and `fig1_triangleGraph_one`.
- `Papers/arxiv_1303_1039/TriangularFanGeom.lean`: Vertex degrees, edge counts, 2-vertex-connectivity, outerplanarity, triangulation, and separating-triangle count `n - 4` (`5 ≤ n`) for `triangularFan`.
- `Papers/arxiv_1303_1039/TriangularFanTemplate.lean`: Symmetric fan coloring template and Figure 2 base colorings (`TF_3`, `TF_5`).
- `Papers/arxiv_1303_1039/TriangularFan.lean`: Inductive odd/even coloring tables (`TF_7`, `TF_4`, `TF_6`, `TF_8` and general `n`), `theorem_4`, `corollary_triangularFan`, and `axenovich_question_counterexample`.

### Supporting `PaperLib` Modules

- `PaperLib/Combinatorics/IntervalEdgeColoring/Basic.lean`: `IsIntervalEdgeColoring`, `IsNormalizedIntervalEdgeColoring`, `IsIntervalColorable`, and `minIntervalColors`.
- `PaperLib/Combinatorics/IntervalEdgeColoring/RegularParity.lean`: `IsNormalizedIntervalEdgeColoring.ofSym2`, incident-interval and degree bounds, and the middle-color parity obstruction (`even_card_of_three_of_forall_two_le_degree`).
- `PaperLib/Combinatorics/IntervalEdgeColoring/CycleGraph.lean`: Interval colorability classification for cycles (`cycleGraph (2 * k)` and `cycleGraph (2 * k + 1)`).
- `PaperLib/Combinatorics/PlanarExtremal/OuterplanarMap.lean`: Spanning cycles and Hamiltonicity of 2-vertex-connected outerplanar graphs, Fiorini's subcubic structure lemma, outerplanar triangulations, and separating triangles.
