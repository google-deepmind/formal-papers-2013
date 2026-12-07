# Formalization of `arXiv:1308.3427v1`: *Some Sharp Bounds on the Distance Signless Laplacian Spectral Radius of Graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered while formalizing Wenxi Hong and Lihua You, *Some sharp bounds on the distance signless Laplacian spectral radius of graphs*, `arXiv:1308.3427v1` (2013-08-15, `Some_sharp_bounds_on_the_distance_signless_Laplacian_spectral_radius_of_graphs.tex`).

Every counterexample below is proved on canonical matrix or finite connected simple-graph carriers satisfying all standing and local hypotheses of the corresponding theorem in `arXiv:1308.3427v1`, and is accompanied by the sharp necessary and sufficient characterization under standard Lean axioms.

---

### 1. Section 2, Theorem 2.6 (`\label{thm 3.4}`, lines 152–159): Equality Condition for the Pairwise Weighted-Row-Sum Bound

#### Compiled source statement (`arXiv:1308.3427v1`)

Theorem 2.6 states that if $A = (a_{ij})$ is an $n \times n$ nonnegative irreducible matrix with $a_{ii} = 0$ and nonincreasing row sums $r_1 \ge r_2 \ge \dots \ge r_n$, $s_i = \sum_{j=1}^n a_{ij} r_j$, and $B = A + \mathrm{diag}(r_1, \dots, r_n)$ is a positive semidefinite Hermitian matrix, then

$$\lambda(B) \le \max_{1 \le i, j \le n} \left\{\frac{r_i + r_j + \sqrt{(r_i - r_j)^2 + \frac{4 s_i s_j}{r_i r_j}}}{2}\right\},$$

with equality if and only if the row sums of $A$ are all equal.

#### Note

In lines 178–188 of the proof, equality in inequalities `(1)` and `(2)` only forces $x_k = x_j$ on indices $k \ne i$ where $a_{ik} > 0$ and $x_k = 1$ on indices $k \ne j$ where $a_{jk} > 0$; moreover, even when the positive eigenvector of $M^{-1} B M$ is constant ($x = (1, \dots, 1)^T$), the eigenvalue equation $M^{-1} B M \mathbf{1} = \lambda(B) \mathbf{1}$ is equivalent to the row sums $r_i + s_i / r_i$ of $M^{-1} B M$ being constant across $1 \le i \le n$, rather than $r_1 = \dots = r_n$.

For the adjacency matrix $A = A(S_3)$ of the $3$-vertex star graph ordered with center first (`!![0, 1, 1; 1, 0, 0; 1, 0, 0]`), $A$ is nonnegative, irreducible, symmetric, and zero-diagonal with nonincreasing row sums $(r_1, r_2, r_3) = (2, 1, 1)$ and weighted row sums $(s_1, s_2, s_3) = (2, 2, 2)$, $B = A + M = Q(S_3)$ is positive semidefinite, and $r_i + s_i / r_i = 3$ for every $i$, so $\lambda(B) = 3$ equals the upper bound while $r_1 = 2 \ne 1 = r_2$.

#### Counterexample and amended statements (`Papers/arxiv_1308_3427/NonnegMatrixBounds.lean`)

- **Counterexample**: `Papers.arxiv_1308_3427.thm34_equality_counterexample`.
- **Sufficiency of equal row sums**: `Papers.arxiv_1308_3427.realSpectralRadius_add_diagonal_eq_madenBound_of_rowSum_eq`.
- **Sharp equality characterization**: `Papers.arxiv_1308_3427.realSpectralRadius_add_diagonal_eq_madenBound_iff` proves that $\lambda(A + \mathrm{diag}(r)) = \mathrm{madenBound}(A)$ holds if and only if $r_i + s_i / r_i = r_j + s_j / r_j$ for all $i, j$.

---

### 2. Section 2, Proposition 2.7 (`\label{error1}`, lines 215–221), Example 2.1 (lines 225–227), and Corollary 2.8 (`\label{cor 2.6}`, lines 230–236): Star Graph Neighbor-Degree Sums and Equality Characterization

#### Compiled source statements (`arXiv:1308.3427v1`)

1. Proposition 2.7 (`\label{error1}`, quoting Theorem 6(b) of Maden, Das, and Çevik, *Appl. Math. Comput.* 219 (2013) 5025–5032) states equality in

   $$q_1(G) \le \max_{1 \le i, j \le n} \left\{\frac{d_i + d_j + \sqrt{(d_i - d_j)^2 + \frac{4 s_i s_j}{d_i d_j}}}{2}\right\}$$

   "if and only if $G$ is a regular graph and a bipartite semi-regular graph".
2. Example 2.1 considers the star graph $S_n$ with degree sequence $\{n - 1, 1, \dots, 1\}$, writes $s_1 = n - 1$ and $s_2 = \dots = s_n = 2n - 3$, evaluates the bound to $2n - 2$, and contrasts it with $q_1(S_n) = n$.
3. Corollary 2.8 states that equality in the bound above holds "if and only if $G$ is a regular graph".

#### Note

- In Proposition 2.7, the literal conjunction `"regular and bipartite semi-regular"` fails on any connected non-bipartite regular graph such as $K_3$, where $q_1(K_3) = 4$ attains the bound while $K_3$ is not bipartite.
- In Example 2.1, each leaf $v_k$ ($2 \le k \le n$) of $S_n$ has the center $v_1$ (of degree $n - 1$) as its unique neighbor, so $s_k = \sum_{v_m \sim v_k} d_m = d_1 = n - 1$ rather than $2n - 3$ (which differs from $n - 1$ for every $n \ge 3$). Substituting $s_1 = s_2 = \dots = s_n = n - 1$ yields

  $$\max_{1 \le i, j \le n} \left\{\frac{d_i + d_j + \sqrt{(d_i - d_j)^2 + \frac{4 s_i s_j}{d_i d_j}}}{2}\right\} = n = q_1(S_n)$$

  for every $n \ge 2$.
- Consequently, $S_3$ (`SimpleGraph.starGraph (0 : Fin 3)`) is a connected non-regular graph with nonincreasing degree sequence $(2, 1, 1)$ satisfying $q_1(S_3) = 3 = \mathrm{signlessMadenBound}(S_3)$, showing that regularity is not necessary in Corollary 2.8. By extremal-degree analysis of $d_u + s_u / d_u = c$ on a connected graph with $n \ge 2$ vertices, equality holds if and only if $G$ is regular *or* semi-regular bipartite (matching Maden, Das, and Çevik's disjunction).

#### Counterexamples and amended statements (`Papers/arxiv_1308_3427/SignlessLaplacianBounds.lean`)

- **Counterexample to Proposition 2.7's `"and"` phrasing ($K_3$)**: `Papers.arxiv_1308_3427.prop_error1_and_counterexample`.
- **Star graph evaluations and Example 2.1 leaf sum**: `Papers.arxiv_1308_3427.neighborDegreeSum_starGraph_leaf`, `Papers.arxiv_1308_3427.neighborDegreeSum_starGraph_leaf_ne_two_mul_sub_three`, `Papers.arxiv_1308_3427.signlessLapSpectralRadius_starGraph`, and `Papers.arxiv_1308_3427.signlessMadenBound_starGraph`.
- **Counterexample to Corollary 2.8's `"only if regular"` claim ($S_3$)**: `Papers.arxiv_1308_3427.cor26_starGraph_three_counterexample`.
- **Sharp equality characterization**: `Papers.arxiv_1308_3427.signlessLapSpectralRadius_eq_signlessMadenBound_iff` (`G.IsRegular ∨ G.IsSemiRegularBipartite`), alongside sufficiency `Papers.arxiv_1308_3427.signlessLapSpectralRadius_eq_signlessMadenBound_of_isRegular`.

---

### 3. Section 2, Theorem 2.9 (`\label{thm 3.5}`, lines 240–257): Off-Diagonal Condition in the Parameterized Matrix Bound

#### Compiled source statement (`arXiv:1308.3427v1`)

Theorem 2.9 states that for an $n \times n$ nonnegative matrix $A = (a_{ij})$ with row sums $r_1 \ge r_2 \ge \dots \ge r_n$, maximum diagonal entry $M$, and maximum off-diagonal entry $N$, for each $1 \le i \le n$,

$$\lambda(A) \le \frac{r_i + M - N + \sqrt{(r_i + N - M)^2 + 4(i - 1)(r_1 - r_i)N}}{2},$$

and when $A$ is irreducible and $2 \le i \le n$, equality holds if and only if: (i) $a_{ll} = M$ for $1 \le l \le i - 1$, (ii) $a_{lk} = N$ for all $1 \le l, k \le n$ with $l \ne k$, and (iii) $r_1 = \dots = r_{i-1} \ge r_i = \dots = r_n$.

#### Note

1. **Equal-row-sum regime ($r_1 = r_i$)**: As noted in line 259 of the proof, when $r_1 = r_i$ the bound simplifies to $r_1$ and equality holds if and only if all row sums of $A$ are equal, with no restriction on individual diagonal or off-diagonal entries. For instance, the adjacency matrix $A(C_4)$ has constant row sum $2$ and attains equality at $i = 2$, while $a_{13} = 0 \ne 1 = N$.
2. **Strict two-step regime ($r_1 > r_i$)**: Lines 300–325 of the proof bound only the partial sums $\sum_{j=1}^{i-1} a_{lj}$ across the first $i - 1$ columns, which constrains $a_{lj} = N$ only for $j \le i - 1$ ($j \ne l$) rather than all $1 \le k \le n$. For instance, $Q(S_4)$ (`!![3, 1, 1, 1; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]`) is irreducible with nonincreasing row sums $(6, 2, 2, 2)$ ($r_1 > r_2$) and attains equality $4 = 4$ at $i = 2$, while its lower-right off-diagonal entries vanish ($0 \ne 1 = N$). Indeed, this weaker block requirement is what allows Corollary 2.10 to hold on bidegreed graphs with $d_1 = \dots = d_{i-1} = n - 1$ and $d_i = \dots = d_n < n - 1$.

#### Counterexamples and amended statements (`Papers/arxiv_1308_3427/NonnegMatrixBounds.lean`)

- **Counterexamples**: `Papers.arxiv_1308_3427.thm35_regular_counterexample` ($A(C_4)$) and `Papers.arxiv_1308_3427.thm35_bidegreed_counterexample` ($Q(S_4)$).
- **Sufficiency of the printed condition**: `Papers.arxiv_1308_3427.realSpectralRadius_eq_hongYouBound_of_paperCondition`.
- **Sharp equality characterization**: `Papers.arxiv_1308_3427.realSpectralRadius_eq_hongYouBound_of_one_le_iff` proves that for $2 \le i \le n$ (`1 ≤ i.1`), equality holds if and only if all row sums of $A$ are equal or `IsHongYouExtremalBlock A i` holds.

---

### 4. Section 3, Lemma 3.3 (`\label{lem 2.3}`, lines 385–389): Typographical `\geq` in the Second-Eigenvalue Rigidity of $K_n$

#### Compiled source statement (`arXiv:1308.3427v1`)

Lemma 3.3 (citing Aouchiche and Hansen, *Linear Algebra Appl.* 439 (2013) 21–33) states that for a connected graph $G$ on $n \ge 2$ vertices, $\delta_1^Q(G) \ge 2(n - 1)$ and $\delta_i^Q(G) \ge n - 2$ for all $2 \le i \le n$, followed by:

> Moreover, $\delta_2^Q(G) \ge \delta_2^Q(K_n) = n - 2$ if and only if $G$ is the complete graph $K_n$.

#### Note

In the `"Moreover"` clause, `\geq` is printed in place of `=`. Because $\delta_2^Q(G) \ge n - 2$ holds for every connected graph on $n \ge 2$ vertices by the first sentence of Lemma 3.3, any connected non-complete graph such as $P_3$ (`SimpleGraph.pathGraph 3`, where $\delta_2^Q(P_3) = \frac{7 - \sqrt{17}}{2} > 1 = 3 - 2$) satisfies $\delta_2^Q(P_3) \ge n - 2$ without being complete.

#### Counterexample and amended statements (`Papers/arxiv_1308_3427/DistancePreliminaries.lean`)

- **Counterexample ($P_3$)**: `Papers.arxiv_1308_3427.lem23_ge_typo_counterexample`.
- **Sharp equality characterizations**: `Papers.arxiv_1308_3427.distSignlessLapEigenvalues_one_eq_card_sub_two_iff_eq_top` and `Papers.arxiv_1308_3427.distSignlessLapEigenvalues_one_eq_card_sub_two_iff_iso_completeGraph` prove $\delta_2^Q(G) = n - 2 \iff G \cong K_n$ for all connected graphs on $n \ge 2$ vertices.

---

### 5. Section 3, Theorem 3.7 (`\label{thm 3.8}`, lines 420–432): Equality Condition for $2 \le i \le n$ on Transmission-Regular Graphs

#### Compiled source statement (`arXiv:1308.3427v1`)

Theorem 3.7 states that for a connected graph $G$ on $n$ vertices with transmission sequence $\mathcal{D}_1 \ge \mathcal{D}_2 \ge \dots \ge \mathcal{D}_n$ and diameter $d$, for each $1 \le i \le n$,

$$\delta_1^Q(G) \le \frac{2\mathcal{D}_i + \mathcal{D}_1 - d + \sqrt{(2\mathcal{D}_i + d - \mathcal{D}_1)^2 + 8(i - 1)(\mathcal{D}_1 - \mathcal{D}_i)d}}{2},$$

and for $2 \le i \le n$, equality holds "if and only if $G \cong K_n$".

#### Note

Whenever $G$ is any connected transmission-regular graph ($\mathcal{D}_1 = \dots = \mathcal{D}_n$), the term $8(i - 1)(\mathcal{D}_1 - \mathcal{D}_i)d$ vanishes and the upper bound simplifies to

$$\frac{2\mathcal{D}_1 + \mathcal{D}_1 - d + (\mathcal{D}_1 + d)}{2} = 2\mathcal{D}_1 = \delta_1^Q(G)$$

for every $1 \le i \le n$, whether or not $G \cong K_n$. In particular, the $4$-cycle $C_4$ (`SimpleGraph.cycleGraph 4`) is connected and $4$-transmission-regular of diameter $d = 2$, so at $i = 2$ (`Fin 4` index `1`) both $\delta_1^Q(C_4)$ and the upper bound equal $8$, while $C_4 \not\cong K_4$. Conversely, if $\mathcal{D}_1 > \mathcal{D}_i$, the extremal two-block condition from Theorem 2.9 requires $d_G(v_l, v_j) = d$ for all $l \ge i$ and $j < i$, while connectivity across the partition $\{v_1, \dots, v_{i-1}\} \sqcup \{v_i, \dots, v_n\}$ yields an edge of distance $1 = d$, which would force $G \cong K_n$ and contradict $\mathcal{D}_1 > \mathcal{D}_i$. Hence equality holds for $2 \le i \le n$ (just as for $i = 1$) if and only if $G$ is transmission-regular.

#### Counterexample and amended statements (`Papers/arxiv_1308_3427/DistanceSignlessBounds.lean`)

- **Counterexample ($C_4$ at $i = 2$)**: `Papers.arxiv_1308_3427.thm38_cycleGraph_four_counterexample`.
- **Sufficiency of $G \cong K_n$**: `Papers.arxiv_1308_3427.distSignlessLapSpectralRadius_eq_distHongYouBound_of_eq_top` and `Papers.arxiv_1308_3427.distSignlessLapSpectralRadius_eq_distHongYouBound_of_iso_completeGraph`.
- **Sharp equality characterization**: `Papers.arxiv_1308_3427.distSignlessLapSpectralRadius_eq_distHongYouBound_of_one_le_iff` and `Papers.arxiv_1308_3427.distSignlessLapSpectralRadius_eq_distHongYouBound_iff` prove that equality holds if and only if `IsTransmissionRegular G` for every $i$.

---

### Formalization Notes

- **Summation index in Definition 3.5 (`\label{defn 2.1}`, line 404)**: The displayed formula prints $T_i = \sum_{i=1}^n d_{ij}\mathcal{D}_i$ with repeated index $i$, whereas the standard definition cited from He, Liu, and Zhao (2010) and used throughout Theorems 3.6, 3.8, and 3.9 is $T_i = \sum_{j=1}^n d_{ij}\mathcal{D}_j$. This is formalized as `Papers.arxiv_1308_3427.secondDistanceDegree`, with the numerical distinction between the two sums recorded on $P_3$ in `Papers.arxiv_1308_3427.defn21_index_typo_discrepancy`.
- **Non-degenerate vertex count (`[Nontrivial V]`, $n \ge 2$) for degree and transmission denominators**: In Corollary 2.8, Theorem 3.6, and Theorem 3.8, the formulas divide by $d_i d_j$ or $\mathcal{D}_i \mathcal{D}_j$. On a connected graph with `[Nontrivial V]` ($n \ge 2$), every vertex has strictly positive degree (`degree_pos_of_connected`) and strictly positive transmission (`SimpleGraph.Connected.transmission_pos`), avoiding division by zero on $K_1$.
- **Theorem 3.6 (`\label{thm 3.7}`, lines 408–418)**: Although Theorem 2.6 requires $r_i + s_i / r_i$ constant rather than equal row sums for general zero-diagonal irreducible matrices, in $A = \mathcal{D}(G)$ of a connected graph on $n \ge 2$ vertices every off-diagonal distance $d_G(u, v)$ ($u \ne v$) is strictly positive, which forces $\mathcal{D}_u + T_u / \mathcal{D}_u$ constant if and only if $G$ is transmission-regular (`forall_transmission_add_div_eq_iff_isTransmissionRegular`). Thus Theorem 3.6 holds verbatim as stated (`distSignlessLapSpectralRadius_eq_distMadenBound_iff`).

## Source & Attribution

- **Title**: *Some sharp bounds on the distance signless Laplacian spectral radius of graphs*
- **Author(s)**: Wenxi Hong, Lihua You
- **Copyright**: Copyright © 2013 Wenxi Hong, Lihua You (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1308.3427 (`arXiv:1308.3427v1`, submitted 2013-08-15); arXiv math.CO (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1308_3427.lean` and `Papers/arxiv_1308_3427/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the complete mathematical content of Wenxi Hong and Lihua You, *Some sharp bounds on the distance signless Laplacian spectral radius of graphs* (`arXiv:1308.3427v1`), in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses. All paper-specific declarations reside in `namespace Papers.arxiv_1308_3427`:

- **Section 2 — Spectral Radius Bounds for Nonnegative and Irreducible Matrices**:
  - Minc's row-sum enclosure $\min_i r_i(A) \le \lambda(A) \le \max_i r_i(A)$ and irreducible equality characterization.
  - Diagonal row-sum perturbation bound $\lambda(A + M) \le \lambda(A) + r_1$ for symmetric irreducible nonnegative matrices and equality characterization.
  - Sequence majorization and Schur's diagonal-spectrum majorization for Hermitian and positive semidefinite matrices.
  - Pairwise row-sum and weighted second-row-sum bound $\lambda(B) \le \max_{i, j} \frac{r_i + r_j + \sqrt{(r_i - r_j)^2 + 4 s_i s_j / (r_i r_j)}}{2}$ for positive semidefinite $B = A + \mathrm{diag}(r)$, sufficiency of equal row sums, sharp equality characterization ($r_i + s_i / r_i$ constant), and counterexample on $A(S_3)$.
  - Parameterized diagonal/off-diagonal bound $\lambda(A) \le \frac{r_i + M - N + \sqrt{(r_i + N - M)^2 + 4(i - 1)(r_1 - r_i)N}}{2}$ for $1 \le i \le n$, equality at $i = 1$, sharp two-block equality characterization for $2 \le i \le n$, and counterexamples on $A(C_4)$ and $Q(S_4)$.
- **Section 2 — Graph Signless Laplacian Spectral Radius Bounds**:
  - Adjacency-plus-maximum-degree bound $q_1(G) \le \lambda_1(G) + \Delta$ with equality iff $G$ is regular.
  - Maden–Das–Çevik pairwise degree/2-degree bound, exact star graph evaluations $q_1(S_n) = n$ and leaf neighbor-degree sums $s_v = n - 1$, counterexamples on $K_3$ and $S_3$, and sharp equality characterization ($G$ regular or semi-regular bipartite) (`\label{error1}`, Example 2.1).
  - Yu–Wu–Shu parameterized degree-sequence bound and regular-or-bidegreed equality characterization.
- **Sections 1 & 3 — Distance Signless Laplacian Spectral Radius Bounds**:
  - Distance spectral radius $\delta_1(G)$, irreducibility of $\mathcal{D}(G)$ and $\mathcal{D}^Q(G)$, ordered eigenvalues $\delta_1^Q(G) \ge \dots \ge \delta_n^Q(G)$, simplicity of $\delta_1^Q(G)$, transmission regularity, and second distance degrees $T_i = \sum_{j=1}^n d_{ij}\mathcal{D}_j$ (Section 1).
  - Transmission enclosure bounds $\mathcal{D}_n \le \delta_1(G) \le \mathcal{D}_1$ and $2\mathcal{D}_n \le \delta_1^Q(G) \le 2\mathcal{D}_1$ with transmission-regular equality, plus exact closed forms on $K_n$, $K_{n/2, n/2}$, and $C_n$.
  - Aouchiche–Hansen complete-graph comparison $\delta_1^Q(G) \ge 2(n - 1)$, $\delta_i^Q(G) \ge n - 2$ ($2 \le i \le n$), and complete-graph rigidity $\delta_2^Q(G) = n - 2 \iff G \cong K_n$, together with $\mathcal{D}_1 \le \delta_1^Q(G) \le \delta_1(G) + \mathcal{D}_1$.
  - Pairwise transmission / second-distance-degree bound and transmission-regular equality characterization via extremal-transmission rigidity.
  - Parameterized transmission-diameter bound, counterexample on $C_4$ at $i = 2$, and sharp transmission-regular equality characterization across all $1 \le i \le n$.
  - Diagonal-similarity enclosure $\min_i (\mathcal{D}_i + T_i / \mathcal{D}_i) \le \delta_1^Q(G) \le \max_i (\mathcal{D}_i + T_i / \mathcal{D}_i)$ and squared-matrix enclosure $\min_i \sqrt{2T_i + 2\mathcal{D}_i^2} \le \delta_1^Q(G) \le \max_i \sqrt{2T_i + 2\mathcal{D}_i^2}$ with complete irreducible and reducible equality characterizations, plus strict-inequality benchmarks on $P_3$, $P_4$, and the $4$-vertex paw graph.

See `## Formalization Notes` for statement discrepancies, compiling counterexamples, and repaired characterizations.

## Module Mapping

| Source Section (`Some_sharp_bounds_on_the_distance_signless_Laplacian_spectral_radius_of_graphs.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §2 (`\label{lem 2.2}`, lines 105–208 & 240–339) | Minc row-sum bounds, $\lambda(A + M) \le \lambda(A) + r_1$, Schur majorization, pairwise weighted-row-sum bound, and parameterized diagonal/off-diagonal bound for nonnegative matrices | [`NonnegMatrixBounds.lean`](Papers/arxiv_1308_3427/NonnegMatrixBounds.lean) |
| §2 (`\label{cor 3.1}`, Example 2.1, lines 132–136, 212–237 & 341–351) | Signless Laplacian bounds $q_1(G) \le \lambda_1(G) + \Delta$, Maden–Das–Çevik pairwise bound and regular-or-semiregular-bipartite characterization, star graph $S_n$ formulas, and Yu–Wu–Shu degree-sequence bound | [`SignlessLaplacianBounds.lean`](Papers/arxiv_1308_3427/SignlessLaplacianBounds.lean) |
| §1 (lines 80–99) & §3 (`\label{thm 2.4}`, lines 372–380, lines 352–406) | Distance spectral radius, irreducibility & simplicity of $\delta_1^Q(G)$, transmission bounds, $K_n$ / $K_{n/2,n/2}$ / $C_n$ spectra, Aouchiche–Hansen complete-graph rigidity, and $\delta_1^Q(G) \le \delta_1(G) + \mathcal{D}_1$ | [`DistancePreliminaries.lean`](Papers/arxiv_1308_3427/DistancePreliminaries.lean) |
| §3 (`\label{thm 3.7}`, lines 407–514) | Pairwise $(\mathcal{D}_i, T_i)$ bound, parameterized $(\mathcal{D}_i, d)$ bound & $C_4$ counterexample, $\mathcal{D}_i + T_i / \mathcal{D}_i$ enclosure, $\sqrt{2T_i + 2\mathcal{D}_i^2}$ enclosure, and $P_3$ strict-inequality witness | [`DistanceSignlessBounds.lean`](Papers/arxiv_1308_3427/DistanceSignlessBounds.lean) |
| Umbrella re-export | Re-exports all four modules under `namespace Papers.arxiv_1308_3427` | [`Papers/arxiv_1308_3427.lean`](Papers/arxiv_1308_3427/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1308_3427'
lake exe axioms --module 'Papers.arxiv_1308_3427'
```
