# Formalization of `arXiv:1309.6700` — *Spectral conditions for the existence of specified paths and cycles in graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalized source: Mingqing Zhai, Huiqiu Lin, and Shicai Gong,
*Spectral conditions for the existence of specified paths and cycles in graphs*,
`main.tex` (`arXiv:1309.6700v1`, submitted 2013-09-25).

Every statement discrepancy below is accompanied by exact compiled TeX references in
`arXiv:1309.6700v1`, a mathematical explanation, a compiling Lean 4 counterexample on genuine
`SimpleGraph` carriers satisfying every remaining assumption of the source, and the corresponding
sharp amended theorem.

---

### Discrepancy 1: Equality Case at $k = 1$ in Lemma 1.1

1. **Source location**: `main.tex` (`arXiv:1309.6700v1`), Section 1,
   Lemma 1.1 (lines 173–178; proof lines 218–272).
2. **Note**: Lemma 1.1 assumes $G = \langle X, Y \rangle$ is bipartite with
   $|X| \ge k$, $|Y| \ge k - 1$, and no copy of $P_{2k+1}$ with both endpoints in $X$, and states
   that equality in $e(G) \le (k - 1)|X| + k|Y| - k(k - 1)$ holds if and only if
   $G \cong K_{|X|, |Y|}$ with $|X| = k$ or $|Y| = k - 1$. At $k = 1$, the bound simplifies to
   $e(G) \le |Y|$, which holds (since no vertex of $Y$ can have two neighbors in $X$, so every
   $y \in Y$ has $d_G(y) \le 1$). However, equality $e(G) = |Y|$ holds whenever every $y \in Y$
   has degree exactly $1$, even if $G$ is disconnected. For $G = K_2 \sqcup K_2$ with
   $X = \{x_1, x_2\}$ and $Y = \{y_1, y_2\}$ (edges $x_1 y_1, x_2 y_2$), one has $|X| = 2 \ge 1$,
   $|Y| = 2 \ge 0$, no $P_3$ with both endpoints in $X$, and $e(G) = 2 = |Y|$, yet
   $G \not\cong K_{2,2}$ and neither $|X| = 1$ nor $|Y| = 0$. (Connectedness is required for the
   equality characterization at $k = 1$; for $k \ge 2$, equality forces connectedness because
   $|X| \ge k \ge 2$ and each component gives strict slack unless there is only one component.)
3. **Compiling Lean counterexample** (`Papers/arxiv_1309_6700/MainTheorems.lean:762-833`):
   - `Papers.arxiv_1309_6700.erratum_lemma_one_one_equality_k_one`: constructs
     $G = K_2 \sqcup K_2$ on `Fin 2 ⊕ Fin 2` with parts `X = {inl 0, inr 0}`,
     `Y = {inl 1, inr 1}`, proving `IsBipartiteWith X Y`, covering, `1 ≤ X.card`, `0 ≤ Y.card`,
     `¬ HasPathEndpointsIn G 3 X`, and `G.edgeFinset.card = 2 = (1 - 1) * |X| + 1 * |Y| - 1 * (1 - 1)`,
     together with `IsEmpty (G ≃g K_{|X|,|Y|})`, `X.card ≠ 1`, and `Y.card ≠ 0`.
4. **Sharp repaired Lean theorems** (`Papers/arxiv_1309_6700/BipartiteLemmas.lean:950-992`):
   - `Papers.arxiv_1309_6700.IsBipartiteWith.card_edgeFinset_le_of_not_hasPathEndpointsIn`
     (inequality for all $k \ge 1$).
   - `Papers.arxiv_1309_6700.IsBipartiteWith.card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn`
     (unrestricted equality iff for $k \ge 2$).
   - `Papers.arxiv_1309_6700.IsBipartiteWith.card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn_one_of_connected`
     (connected equality iff at $k = 1$).

---

### Discrepancy 2: Missing $|N(u)| \ge k$ and $|N^2(u)| \ge k - 1$ Hypotheses in Lemma 1.2

1. **Source location**: `main.tex` (`arXiv:1309.6700v1`), Section 1,
   Lemma 1.2 (lines 181–189; proof lines 275–280).
2. **Note**: Lemma 1.2 applies Lemma 1.1 to the induced bipartite
   subgraph $H = G[N(u) \cup N^2(u)]$ with parts $X = N(u)$ and $Y = N^2(u)$ for an arbitrary
   vertex $u \in V(G)$, without assuming $|N(u)| \ge k$ and $|N^2(u)| \ge k - 1$. Without these
   cardinality conditions, the bound $e(N(u), N^2(u)) \le (k - 1)|N(u)| + k|N^2(u)| - k(k - 1)$
   fails even on small trees. Specifically, take $G = P_3$ on vertex set `{0, 1, 2}`, $u = 0$, and
   $k = 3$: $G$ is bipartite, $P_9$-free, and has no $K_{4,4}$ component, with $|N(0)| = 1$,
   $|N^2(0)| = 1$, and $e(N(0), N^2(0)) = 1$, whereas $(k - 1)|N(0)| + k|N^2(0)| - k(k - 1) =
   2(1) + 3(1) - 6 = -1 < 1$ in $\mathbb{Z}$ (and $0 < 1$ under truncated $\mathbb{N}$
   subtraction). (In Theorem 2.2's application, vertices with $|N(u)| < k$ or $|N^2(u)| < k - 1$
   satisfy the stronger strict row-sum inequality $b(u) \le -3 < 0$ directly.)
3. **Compiling Lean counterexample** (`Papers/arxiv_1309_6700/MainTheorems.lean:838-907`):
   - `Papers.arxiv_1309_6700.erratum_lemma_one_two_inequality_missing_card_hyps`: constructs
     $G = P_3$ on `Fin 3` with $u = 0$ and $k = 3$, proving bipartiteness, $P_9$-freeness, no
     $K_{4,4}$ component, and strict violation of Inequality (2) in both $\mathbb{Z}$ and
     $\mathbb{N}$.
4. **Sharp repaired Lean theorem** (`Papers/arxiv_1309_6700/LayerLemmas.lean:773-798`):
   - `Papers.arxiv_1309_6700.IsBipartite.crossEdgeCount_neighbor_sphere_two_le`: adds the exact
     hypotheses `hk : 1 ≤ k`, `hkN1 : k ≤ (G.neighborFinset u).card`, and
     `hkN2 : k - 1 ≤ (G.metricSphereFinset u 2).card`.

---

### Discrepancy 3: Equality Case at $k = 1$ in Lemma 1.2

1. **Source location**: `main.tex` (`arXiv:1309.6700v1`), Section 1,
   Lemma 1.2 (lines 181–189; proof lines 275–307).
2. **Note**: Even with the cardinality hypotheses $|N(u)| \ge k$ and
   $|N^2(u)| \ge k - 1$ present, the equality characterization of Lemma 1.2 inherits Discrepancy 1
   from Lemma 1.1 at $k = 1$: when $H = G[N(u) \cup N^2(u)]$ contains no $P_3$ with both
   endpoints in $N(u)$ and $e(N(u), N^2(u)) = |N^2(u)|$, $H$ need not be connected and therefore
   need not match case (i) ($K_{|N(u)|,|N^2(u)|}$ with $|N(u)| = 1$ or $|N^2(u)| = 0$) or case (ii)
   (at $k = 1$, $K_{1,|N^2(u)|} \sqcup K_1$). Take the $6$-vertex diameter-$3$ tree on `Fin 6`
   with edges `0-1, 0-2, 0-3, 1-4, 1-5` and center $u = 0$ ($k = 1$): $G$ is bipartite, $P_5$-free,
   has no $K_{2,2}$ component, satisfies $|N(0)| = 3 \ge 1$ and $|N^2(0)| = 2 \ge 0$, and attains
   equality $e(N(0), N^2(0)) = 2 = |N^2(0)|$, yet $G[N(0) \cup N^2(0)] \cong K_{1,2} \sqcup 2 K_1$
   is not isomorphic to $K_{3,2}$, `almostCompleteBipartiteGraph 1 2`, or $K_{1,2} \sqcup K_1$.
   (When $k \ge 2$, the equality characterization in Lemma 1.2 holds without extra connectedness.)
3. **Compiling Lean counterexample** (`Papers/arxiv_1309_6700/MainTheorems.lean:914-1096`):
   - `Papers.arxiv_1309_6700.erratum_lemma_one_two_equality_k_one`: constructs the $6$-vertex
     tree on `Fin 6` at $u = 0, k = 1$, proves every hypothesis and equality, and proves `IsEmpty`
     for all three isomorphism classes in Lemma 1.2(i)–(ii).
4. **Sharp repaired Lean theorem** (`Papers/arxiv_1309_6700/LayerLemmas.lean:806-869`):
   - `Papers.arxiv_1309_6700.IsBipartite.crossEdgeCount_neighbor_sphere_two_eq_iff`: states the
     sharp equality characterization under `hk : 2 ≤ k`, `hkN1 : k ≤ (G.neighborFinset u).card`,
     and `hkN2 : k - 1 ≤ (G.metricSphereFinset u 2).card`.

---

### Discrepancy 4: Proof Step of Theorem 2.1(ii) Regarding $P_{2k+1}$ Passing Through $u$

1. **Source location**: `main.tex` (`arXiv:1309.6700v1`), Section 2,
   proof of Theorem 2.1(ii) (lines 342–343).
2. **Proof-step discrepancy**: Lines 342–343 state:
   > "Since $G$ is $C_{2k+2}$-free, $G$ does not contain a copy of $P_{2k+1}$ with both endpoints
   > in $N(u)$ for any $u \in V(G)$."

   This phrasing omits the requirement that the path avoids $u$ (i.e., lies in $G[N(u) \cup N^2(u)]$
   or $G - u$): a $P_{2k+1}$ in $G$ with both endpoints in $N(u)$ can pass through $u$ without
   forming a $C_{2k+2}$. For example, at $k = 2$, $K_{2,3} - e$ on $5$ vertices (edges `0-2, 0-3, 0-4, 1-3, 1-4`) is bipartite and $C_6$-free, yet `2-0-3-1-4` is a $P_5$ in $G$ with both endpoints `2, 4 ∈ N(0)` because it passes through $u = 0$. The intended step applies Lemma 1.1 to the $u$-avoiding induced subgraph $G[N(u) \cup N^2(u)]$, where any $P_{2k+1}$ with endpoints in $N(u)$ yields a $C_{2k+2}$ through $u$. Theorem 2.1 itself remains completely true.
3. **Compiling Lean counterexample** (`Papers/arxiv_1309_6700/MainTheorems.lean:1102-1129`):
   - `Papers.arxiv_1309_6700.erratum_theorem_two_one_proof_path_through_center`: constructs
     $K_{2,3} - e$ on `Fin 5`, proving `G.IsBipartite`, `(SimpleGraph.cycleGraph 6).Free G`, and
     `HasPathEndpointsIn G 5 (G.neighborFinset 0 : Set (Fin 5))`.
4. **Sharp repaired Lean lemma and theorem** (`Papers/arxiv_1309_6700/Defs.lean:709-740`,
   `Papers/arxiv_1309_6700/BipartiteSpectral.lean:361-440`):
   - `Papers.arxiv_1309_6700.not_hasPathEndpointsIn_induce_of_free_cycleGraph`: proves that if
     $G$ is $C_{2k+2}$-free ($k \ge 1$) and $u \notin S$, then `G.induce S` has no $P_{2k+1}$ with
     both endpoints in $N_G(u) \cap S$.
   - `Papers.arxiv_1309_6700.IsBipartite.adjSpectralRadius_of_free_cycleGraph`: proves
     Theorem 2.1(ii) cleanly via $G[N(u) \cup N^2(u)]$.

---

### Discrepancy 5: Exceptional Parameter $t = 3$ in Theorems 2.2(ii) and 1.4(ii)

1. **Source location**: `main.tex` (`arXiv:1309.6700v1`), Section 1
   Theorem 1.4(ii) (lines 207–209) and Section 2 Theorem 2.2(ii) (lines 374–376; proof lines
   388–390).
2. **Note**: Both Theorem 2.2(ii) and Theorem 1.4(ii) state that if $n \ge t$
   and $k = \lfloor (t - 2) / 2 \rfloor$, then $\rho(G) \le \sqrt{k(n - k)}$ (for bipartite $G$)
   and $\lambda_n(G) \ge -\sqrt{k(n - k)}$ (for general $G$). At $t = 3$, one has
   $k = \lfloor (3 - 2) / 2 \rfloor = 0$, so $\sqrt{k(n - k)} = 0$, predicting $\rho(G) = 0$ and
   $\lambda_n(G) = 0$ (edgeless graphs). However, any $P_3$-free graph is a union of isolated
   vertices and disjoint edges ($K_2$'s); on $n \ge 3$ vertices, $G = K_2 \sqcup \overline{K_{n-2}}$
   (for instance $K_2 \sqcup K_1$ on $3$ vertices) is $P_3$-free and bipartite, yet has $\rho(G) = 1 > 0$
   and $\lambda_3(G) = -1 < 0$. (In the paper's proof line 389, the inequality
   $\rho(K_{k, n - k}) = \sqrt{k(n - k)} \ge \sqrt{k(k + 3)} \ge k + 1$ fails at $k = 0$, where
   $0 < 1$.) For $t = 2$ ($k = 0$), $P_2$-freeness forces $G$ to be edgeless so the bound holds; for
   all $t \ge 4$, $k \ge 1$ and the bound holds (and for $t = 0, 1$ with $n \ge t$, $P_t$-freeness
   is vacuous).
3. **Compiling Lean counterexample** (`Papers/arxiv_1309_6700/MainTheorems.lean:1134-1163`):
   - `Papers.arxiv_1309_6700.erratum_theorems_two_two_and_one_four_t_three`: constructs
     $K_2 \sqcup K_1$ on `Fin 2 ⊕ Fin 1`, proving bipartiteness, $P_3$-freeness, `3 ≤ card`,
     `0 < G.adjSpectralRadius`, and `G.adjMinEigenvalue < 0`.
4. **Sharp repaired Lean theorems** (`Papers/arxiv_1309_6700/BipartiteSpectral.lean:657-723`,
   `Papers/arxiv_1309_6700/MainTheorems.lean:520-652`):
   - `Papers.arxiv_1309_6700.IsBipartite.adjSpectralRadius_of_free_pathGraph` and
     `Papers.arxiv_1309_6700.adjMinEigenvalue_of_free_pathGraph` carry the exact guard `t ≠ 3`
     on part (ii).

---

### Discrepancy 6: Connectedness in the Equality Characterization of Lemma 2.3

1. **Source location**: `main.tex` (`arXiv:1309.6700v1`), Section 2,
   Lemma 2.3 (lines 412–416, citing Cao and Hong, 1995).
2. **Note**: Lemma 2.3 states for an arbitrary finite simple graph $G$ on $n$
   vertices that there exists a spanning bipartite subgraph $H \le G$ with
   $\lambda_n(G) \ge \lambda_n(H)$, with equality if and only if $G \cong H$. While the
   inequality $\lambda_n(H) \le \lambda_n(G)$ holds for every finite graph (even disconnected), the
   equality characterization $\lambda_n(H) = \lambda_n(G) \implies G \cong H$ requires $G$ to be
   connected. Indeed, on $G = K_3 \sqcup K_{2,2}$ ($7$ vertices), $G$ is non-bipartite with
   $\lambda_7(G) = \min\{-1, -2\} = -2$; any spanning bipartite subgraph $H \le G$ obtained by
   keeping $K_{2,2}$ and dropping an edge of $K_3$ satisfies $\lambda_7(H) = -2 = \lambda_7(G)$,
   yet $H$ is bipartite and $G$ is not, so $G \not\cong H$.
3. **Compiling Lean counterexample** (`Papers/arxiv_1309_6700/MainTheorems.lean:1169-1199`):
   - `Papers.arxiv_1309_6700.erratum_lemma_two_three_disconnected`: instantiates
     $G = K_3 \sqcup K_{2,2}$ on `Fin 3 ⊕ (Fin 2 ⊕ Fin 2)` via
     `exists_disconnected_caoHong_equality_not_bipartite`, constructs a spanning bipartite
     $H \le G$ with `H.adjMinEigenvalue = G.adjMinEigenvalue` and `IsEmpty (G ≃g H)`, and proves
     universally that no spanning bipartite $H \le G$ satisfies Lemma 2.3's inequality-plus-equality
     equivalence on $G$.
4. **Sharp repaired Lean theorems** (`PaperLib/Combinatorics/SpectralGraph/CaoHong.lean:754-788`,
   `Papers/arxiv_1309_6700/MainTheorems.lean:321-331`):
   - `SimpleGraph.exists_spanning_isBipartite_adjMinEigenvalue_le` (inequality for arbitrary
     nonempty finite graphs).
   - `SimpleGraph.Connected.exists_spanning_isBipartite_adjMinEigenvalue_le` and
     `Papers.arxiv_1309_6700.Connected.exists_spanning_isBipartite_adjMinEigenvalue_le_iff_iso`
     (full equality equivalence under `G.Connected`).

## Source & Attribution

- **Title**: *Spectral conditions for the existence of specified paths and cycles in graphs*
- **Authors**: Mingqing Zhai, Huiqiu Lin, Shicai Gong
- **Copyright**: Copyright © 2013 Mingqing Zhai, Huiqiu Lin, Shicai Gong (retained under the source license; no separate copyright notice is printed inside the preprint source)
- **Source**: [arXiv:1309.6700](https://arxiv.org/abs/1309.6700) (exact formalized version: `arXiv:1309.6700v1`, submitted 2013-09-25; compiled TeX `main.tex` lines 1–525)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — [canonical license](https://creativecommons.org/licenses/by/3.0/) and [legal code](https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Sections 5 and 6 of CC BY 3.0, both the original preprint and this adapted formalization are provided *as is*, without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_1309_6700/*.lean`) and companion documentation (`README.md`) are an AI-generated adapted work translating the mathematical definitions, lemmas, and theorems of `arXiv:1309.6700v1` into Lean 4 (`v4.36.0`, `module` system), making explicit the sharp edge-case hypotheses documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Lean library target**: `Papers_arxiv_1309_6700` (`Papers/arxiv_1309_6700/*.lean`)
- **Coverage**: Covers all definitions and numbered results in the compiled source `main.tex` (`arXiv:1309.6700v1`, lines 1–525, excluding `%`-commented notation lines 309–321 and `%`-commented bibliography entries): Section 1 graph notations, Lemma 1.1, Lemma 1.2, Theorem 1.3, Theorem 1.4, Theorem 2.1, Theorem 2.2, and Lemma 2.3, together with sharp edge-case repairs and compiling counterexamples recorded in `## Formalization Notes`.
- **Reusable graph & spectral infrastructure used**:
  - `PaperLib.Combinatorics.SimpleGraph.Spanner.Basic` (`SimpleGraph.metricSphereFinset`, `SimpleGraph.metricBallFinset`)
  - `PaperLib.Combinatorics.SpectralGraph.SpectralRadius` (`SimpleGraph.adjSpectralRadius`, Perron–Frobenius irreducibility, strict subgraph monotonicity)
  - `PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal` (spectral radius of $K_{r,s}$ and balanced bipartite extremal bound)
  - `PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum` (Weyl Loewner monotonicity and bipartite spectral symmetry $\lambda_{\min}(G) = -\rho(G)$)
  - `PaperLib.Combinatorics.SpectralGraph.CaoHong` (`SimpleGraph.adjMinEigenvalue`, component/disjoint-union spectral decomposition, and the Cao–Hong spanning bipartite subgraph theorem)

## Mathematical Overview

All paper-specific declarations live under `namespace Papers.arxiv_1309_6700`:

1. **Distance Layers, Cross-Edge Counts & Adjacency-Square Row Sums (`Defs.lean`)**:
   - Exposes distance spheres $N^d(u)$ (`SimpleGraph.metricSphereFinset`) and independent-set / step-distance lemmas on bipartite graphs.
   - Defines `Papers.arxiv_1309_6700.crossEdgeCount G V₁ V₂` for $e(V_1, V_2)$ with a full `simp`/partition/component-splitting API (`crossEdgeCount_eq_sum_card_filter`, `card_edgeFinset_induce_union_eq_crossEdgeCount`, `card_edgeFinset_eq_sum_connectedComponent`).
   - Proves the bipartite walk-of-length-2 row-sum identity (`sum_adjMatrix_sq_row_eq_of_isBipartite`) and the quadratic eigenvector sum identity (`adjSpectralRadius_sq_sub_mul_sum_eq`).
   - Defines `Papers.arxiv_1309_6700.HasPathEndpointsIn G r X`, proves bipartite alternation along paths, proves `not_hasPathEndpointsIn_induce_of_free_cycleGraph` (blocking $P_{2k+1}$ with both endpoints in $N(u)$ inside $u$-avoiding induced subgraphs of $C_{2k+2}$-free graphs), and establishes $C_t$- and $P_t$-freeness for $K_{k,n-k}$ and $K_{2,2} \sqcup K_1$.
2. **Bipartite Edge Bound — Lemma 1.1 (`BipartiteLemmas.lean`)**:
   - Proves `Papers.arxiv_1309_6700.IsBipartiteWith.card_edgeFinset_le_of_not_hasPathEndpointsIn` for $k \ge 1$ ($e(G) \le (k - 1)|X| + k|Y| - k(k - 1)$), the sharp $k \ge 2$ equality characterization `card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn`, and the sharp connected $k = 1$ equality characterization `card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn_one_of_connected`.
3. **Neighborhood-Layer Edge Bound — Lemma 1.2 (`LayerLemmas.lean`)**:
   - Constructs `Papers.arxiv_1309_6700.almostCompleteBipartiteGraph k m` (representing $K_{k,m}$ plus one left vertex joined to $k - 1$ right vertices) together with its bipartiteness and edge-count API.
   - Proves `Papers.arxiv_1309_6700.IsBipartite.crossEdgeCount_neighbor_sphere_two_le` for $k \ge 1$ (with the sharp cardinality hypotheses $k \le |N(u)|$ and $k - 1 \le |N^2(u)|$) and the $k \ge 2$ equality characterization `crossEdgeCount_neighbor_sphere_two_eq_iff`.
4. **Bipartite Spectral Radius Extremal Theorems — Theorems 2.1 & 2.2 (`BipartiteSpectral.lean`)**:
   - Extends the balanced bipartite uniqueness criterion to possibly disconnected bipartite graphs (`Papers.arxiv_1309_6700.IsBipartite.adjSpectralRadius_eq_sqrt_div_two_mul_iff`).
   - Proves Theorem 2.1 (`Papers.arxiv_1309_6700.IsBipartite.adjSpectralRadius_of_free_cycleGraph`) for $C_t$-free bipartite graphs and Theorem 2.2 (`Papers.arxiv_1309_6700.IsBipartite.adjSpectralRadius_of_free_pathGraph`) for $P_t$-free bipartite graphs (with the sharp guard $t \ne 3$ on part (ii)), including the $(n, t) = (5, 5)$ exception $K_{2,2} \sqcup K_1$ and full component analysis when $G$ contains a $K_{k+1,k+1}$ component.
5. **General-Graph Least Eigenvalue Theorems — Lemma 2.3 & Theorems 1.3–1.4 (`MainTheorems.lean`)**:
   - Proves Lemma 2.3 (`Papers.arxiv_1309_6700.Connected.exists_spanning_isBipartite_adjMinEigenvalue_le_iff_iso`), Theorem 1.3 (`Papers.arxiv_1309_6700.adjMinEigenvalue_of_free_cycleGraph`), and Theorem 1.4 (`Papers.arxiv_1309_6700.adjMinEigenvalue_of_free_pathGraph`), handling non-connected components and the $(n, t) = (5, 5)$ isolated-vertex reduction cleanly.
   - Includes non-vacuous intended-domain extremal witnesses (`witness_cycleGraph_pathGraph_free_completeBipartite_two_four`, `witness_cycleGraph_pathGraph_free_completeBipartite_two_three`, `witness_pathGraph_five_free_k22_sum_k1`, `witness_nonbipartite_disconnected_strict_ineq`) and six compiling formalization notes counterexamples.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`, `arXiv:1309.6700v1`) | Lean Module | Key Declarations (under `Papers.arxiv_1309_6700` unless prefixed) |
|:--- |:--- |:--- |
| Sec. 1, Notations & Preliminaries (lines 121–171) | `Defs.lean` | `SimpleGraph.metricSphereFinset`, `crossEdgeCount`, `HasPathEndpointsIn`, `free_cycleGraph_odd_of_isBipartite`, `free_pathGraph_completeBipartiteGraph_fin`, `free_cycleGraph_completeBipartiteGraph_fin_of_lt`, `free_pathGraph_five_completeBipartiteGraph_two_two_sum_bot_one` |
| Sec. 1 & 2, Lemma 1.1 (lines 173–178, 218–272) | `BipartiteLemmas.lean` | `IsBipartiteWith.card_edgeFinset_le_of_not_hasPathEndpointsIn`, `IsBipartiteWith.card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn`, `IsBipartiteWith.card_edgeFinset_eq_iff_of_not_hasPathEndpointsIn_one_of_connected` |
| Sec. 1 & 2, Lemma 1.2 (lines 181–189, 275–307) | `LayerLemmas.lean` | `almostCompleteBipartiteGraph`, `IsBipartite.crossEdgeCount_neighbor_sphere_two_le`, `IsBipartite.crossEdgeCount_neighbor_sphere_two_eq_iff` |
| Sec. 1 & 2, Theorem 1.3 (lines 191–200, 418–419) | `MainTheorems.lean` | `adjMinEigenvalue_of_free_cycleGraph` |
| Sec. 1 & 2, Theorem 1.4 (lines 202–210, 418–419) | `MainTheorems.lean` | `adjMinEigenvalue_of_free_pathGraph` |
| Sec. 2, Theorem 2.1 (lines 324–367) | `BipartiteSpectral.lean`, `Defs.lean` | `IsBipartite.adjSpectralRadius_of_free_cycleGraph`, `not_hasPathEndpointsIn_induce_of_free_cycleGraph`, `sum_adjMatrix_sq_row_eq_of_isBipartite`, `adjSpectralRadius_sq_sub_mul_sum_eq` |
| Sec. 2, Theorem 2.2 (lines 369–407) | `BipartiteSpectral.lean` | `IsBipartite.adjSpectralRadius_of_free_pathGraph` |
| Sec. 2, Lemma 2.3 (lines 412–416) | `MainTheorems.lean` | `Connected.exists_spanning_isBipartite_adjMinEigenvalue_le_iff_iso` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_1309_6700/Defs.lean` | 1,006 |
| `Papers/arxiv_1309_6700/BipartiteLemmas.lean` | 996 |
| `Papers/arxiv_1309_6700/LayerLemmas.lean` | 873 |
| `Papers/arxiv_1309_6700/BipartiteSpectral.lean` | 727 |
| `Papers/arxiv_1309_6700/MainTheorems.lean` | 1,203 |
| **Total (`Papers/arxiv_1309_6700/*.lean`)** | **4,805** |
