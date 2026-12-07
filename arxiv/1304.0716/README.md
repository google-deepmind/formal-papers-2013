# Fixed Point Theorems for Nonconvex Valued Correspondences and Applications in Game Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Monica Patriche, *Fixed point theorems for nonconvex valued correspondences
and applications in game theory* (`arXiv:1304.0716v1`).

## Scope

All valid definitions, preliminary characterizations, simplex selection and fixed point theorems,
Kim's quasi fixed-point theorem, and equilibrium existence theorems (Definitions 1–11, Remarks 1
and 4, Lemmas 1–2, Theorems 1–7 and 9–11, and Corollary 1) are formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three compiled claims concerning weakly biconvex correspondences—**Theorem 8**, **Corollary 2**,
and **Theorem 12**—are mathematically false as stated under their full standing and local
hypotheses. Rather than weakening or conditionally wrapping those statements, this formalization
provides formal disproofs of all three claims under standard Lean axioms (see
[Formalization Notes](#formalization-notes)).

## Module Map

- `Papers/arxiv_1304_0716/Defs.lean` — Section 2 correspondence operations and graph adherence
  (`correspondenceClosure_subset_graphAdherence`), upper semicontinuity (Definition 1,
  `isUpperSemicontinuousOn_iff_upperHemicontinuousOn`), biconvex sets, biconvex combinations, and
  biconvex hulls (Definitions 2–4, Theorems 1–2, Lemma 1), Section 3 correspondence classes
  (Definitions 5–9, Remark 4), and Section 4 generalized quasi-games and equilibria
  (Definitions 10–11).
- `Papers/arxiv_1304_0716/SimplexSelectionFixedPoint.lean` — barycentric homeomorphism and
  Brouwer's fixed point theorem on simplices, Remark 1
  (`exists_wnq_not_continuous_not_convex_valued`), Theorem 3
  (`exists_continuousOn_selection_of_wnq`) with sharpness witness without Hausdorffness
  (`theorem3_fails_without_t2`), Theorem 4 (`exists_fixedPt_of_wnq`), Lemma 2
  (`mem_graphAdherence_of_forall_mem_nhds_zero`), Theorem 5
  (`exists_fixedPt_graphAdherence_of_approx_wnq`), Theorem 6
  (`exists_fixedPt_graphAdherence_of_star_wcg`), Corollary 1
  (`exists_fixedPt_of_graphAdherence_subset_of_star_wcg`), and Theorem 7
  (`exists_fixedPt_graphAdherence_of_star_wnq`).
- `Papers/arxiv_1304_0716/QuasiFixedPoint.lean` — Theorem 9 (`exists_quasi_fixedPt_kim`),
  upper semicontinuity of pointwise closure correspondences into compact Hausdorff sets
  (`isUpperSemicontinuousOn_closure_of_isCompact`), Theorem 10 (`exists_equilibrium_kim`), and
  Theorem 11 (`exists_equilibrium_of_wnq`, proved via finite-polytope continuous selections and
  homothetic simplex covers).
- `Papers/arxiv_1304_0716/BiconvexRefutations.lean` — strictness witness for Lemma 1
  (`biconvexHull_ssubset_convexHull_lShape`), formal disproofs of Theorem 8
  (`theorem8_counterexample`), Corollary 2 (`corollary2_counterexample`), and Theorem 12
  (`theorem12_counterexample`), and a non-vacuity witness for the hypotheses of Theorem 11
  (`theorem11_hypotheses_nonvacuous`).

## Statement Correspondence

| Paper Item (`main.tex`, `arXiv:1304.0716v1`) | Lean Declaration (`Papers.arxiv_1304_0716`) | Status |
| --- | --- | --- |
| Section 2 notations & $\mathrm{cl}\,T(x) \subseteq \overline{T}(x)$ (`main.tex:124-146`) | `correspondenceClosure_subset_graphAdherence` | Proved |
| Definition 1 (`main.tex:148-154`) | `IsUpperSemicontinuousOn`, `isUpperSemicontinuousOn_iff_upperHemicontinuousOn` | Proved |
| Definitions 2–3 & Theorem 1 (`main.tex:159-177`) | `IsBiconvexSet`, `IsBiconvexCombination`, `isBiconvexSet_iff_biconvexCombination_mem` | Proved |
| Definition 4 & Theorem 2 (`main.tex:179-191`) | `biconvexHull`, `isBiconvexSet_biconvexHull`, `subset_biconvexHull`, `biconvexHull_minimal` | Proved |
| Lemma 1 (`main.tex:193-196`) | `biconvexHull_subset_convexHull`, `biconvexHull_ssubset_convexHull_lShape` | Proved |
| Definition 5 & Remark 1 (`main.tex:213-231`) | `IsWeaklyNaturallyQuasiconvexOn`, `exists_wnq_not_continuous_not_convex_valued` | Proved |
| Theorem 3 (`main.tex:273-279`) | `exists_continuousOn_selection_of_wnq`, `theorem3_fails_without_t2` | Proved |
| Theorem 4 (`main.tex:321-326`) | `exists_fixedPt_of_wnq` | Proved |
| Lemma 2 (`main.tex:351-359`) | `mem_graphAdherence_of_forall_mem_nhds_zero` | Proved |
| Theorem 5 (`main.tex:340-347`) | `exists_fixedPt_graphAdherence_of_approx_wnq` | Proved |
| Definition 6 & Remark 4 (`main.tex:392-421`) | `HasWeaklyConvexGraphOn`, `convexHull_range_pair_subset_graph_iff`, `HasWeaklyConvexGraphOn.mono_dom` | Proved |
| Definition 7 & Theorem 6 (`main.tex:425-441`) | `HasStarWeaklyConvexGraphOn`, `exists_fixedPt_graphAdherence_of_star_wcg` | Proved |
| Corollary 1 (`main.tex:445-457`) | `exists_fixedPt_of_graphAdherence_subset_of_star_wcg` | Proved |
| Definition 8 & Theorem 7 (`main.tex:462-479`) | `IsStarWeaklyNaturallyQuasiconvexOn`, `exists_fixedPt_graphAdherence_of_star_wnq` | Proved |
| Definition 9 (`main.tex:490-501`) | `IsWeaklyBiconvexOn` | Defined |
| Theorem 8 (`main.tex:506-514`) | `not_theorem8`, `theorem8_counterexample` | Refuted |
| Theorem 9 (`main.tex:555-580`) | `exists_quasi_fixedPt_kim` | Proved |
| Corollary 2 (`main.tex:638-664`) | `not_corollary2`, `corollary2_counterexample` | Refuted |
| Definitions 10–11 (`main.tex:671-689`) | `GeneralizedQuasiGame`, `NPersonQuasiGame`, `GeneralizedQuasiGame.IsEquilibrium` | Defined |
| Theorem 10 (`main.tex:705-737`) | `exists_equilibrium_kim` | Proved |
| Theorem 11 (`main.tex:742-771`) | `exists_equilibrium_of_wnq`, `theorem11_hypotheses_nonvacuous` | Proved |
| Theorem 12 (`main.tex:812-842`) | `not_theorem12`, `theorem12_counterexample` | Refuted |

## Source & Attribution

- **Title**: *Fixed point theorems for nonconvex valued correspondences and applications in game theory*
- **Author(s)**: Monica Patriche
- **Copyright**: Copyright © 2013 Monica Patriche (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1304.0716 (`arXiv:1304.0716v1`); arXiv math.OC (2013)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This note records (i) mathematically false compiled claims in Monica Patriche, *Fixed point theorems
for nonconvex valued correspondences and applications in game theory* (`arXiv:1304.0716v1`,
`main.tex`), together with the corresponding machine-checked
counterexamples formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
in `Papers/arxiv_1304_0716/BiconvexRefutations.lean`, (ii) strictly stronger theorem formulations
in `Papers/arxiv_1304_0716/SimplexSelectionFixedPoint.lean` and
`Papers/arxiv_1304_0716/QuasiFixedPoint.lean` that drop redundant hypotheses from Corollary 1 and
Theorems 10–11, and (iii) the implicit Hausdorff topological vector space convention made explicit
in Theorem 3 (`Papers/arxiv_1304_0716/SimplexSelectionFixedPoint.lean`), together with a
non-Hausdorff counterexample showing it is necessary for Theorem 3 while Theorems 4–7 and
Corollary 1 hold without Hausdorffness.

### 1. Theorem 8 (`main.tex:506-514`, `arXiv:1304.0716v1`)

**Compiled claim.** Let $Y$ be a nonempty convex subset of a topological vector space $F$ and let
$K = \mathrm{biconv}(\{(a_1, b_1), \dots, (a_n, b_n)\}) \subset E_1 \times E_2$. If
$T : K \to 2^Y$ is weakly biconvex (Definition 9, `main.tex:490-501`), then $T$ has a continuous
selection on $K$.

**Obstruction and counterexample.** Weak biconvexity only constrains convex combinations whose
vertices share a common first coordinate or a common second coordinate, and points in the biconvex
hull of finitely many points in $E_1 \times E_2$ need not have unique barycentric coordinates or
even lie on a single horizontal/vertical slice containing all generators. In
`Papers.arxiv_1304_0716.theorem8_counterexample` (and its universal-negation form
`Papers.arxiv_1304_0716.not_theorem8`), we take $E_1 = E_2 = F = \mathbb{R}$,
$Y = [0, 1]$, the four vertices $\{(0, 0), (1, 0), (0, 1), (1, 1)\}$ whose biconvex hull is
$K = [0, 1]^2$, and the nonempty compact convex-valued correspondence
$$
T(x, y) = \begin{cases}
  \{0\}, & (x, y) = (0, 0), \\
  \{1\}, & x > 0 \text{ and } y > 0, \\
  [0, 1], & \text{otherwise.}
\end{cases}
$$
Every biconvex combination preserves the constant first or second coordinate, so $T$ is weakly
biconvex on $K$ into $Y$; however, any selection $f$ must satisfy $f(0, 0) = 0$ and
$f(1/(n+1), 1/(n+1)) = 1$ for all $n \in \mathbb{N}$, preventing continuity at $(0, 0)$.
Downstream results not formalized (depend on Theorem 8): Corollary 2 and Theorem 12 (both also
independently disproved below).

### 2. Corollary 2 (`main.tex:638-664`, `arXiv:1304.0716v1`)

**Compiled claim.** A quasi fixed-point conclusion analogous to Theorem 9 is asserted when each
correspondence $S_i : Z \to 2^{X_i}$ has active set $W_i = \{(x, y) \in Z \mid S_i(x, y) \ne
\emptyset\}$ equal to the interior of a finitely generated biconvex hull in $Z$ and is weakly
biconvex on $W_i$, while each $T_j : Z \to 2^{Y_j}$ is upper semicontinuous with nonempty closed
convex values.

**Obstruction and counterexample.** This corollary relies on Theorem 8 to obtain a continuous
selection on $W_i$, and fails as stated. In `Papers.arxiv_1304_0716.corollary2_counterexample`
(and its universal-negation form `Papers.arxiv_1304_0716.not_corollary2`),
we take $I = J = \mathrm{Fin}\,1$, $E_0 = F_0 = \mathbb{R}$, $X_0 = Y_0 = [0, 1]$, the four corner
vertices of $Z = X \times Y = [0, 1]^2$ (whose biconvex hull is $Z$ with relative interior
$W_0 = Z$ in $Z$), $T_0(x, y) = \{x_0\}$, and
$$
S_0(x, y) = \begin{cases}
  \{1\}, & x_0 \le \tfrac{1}{2} \text{ and } y_0 \le \tfrac{1}{2}, \\
  \{0\}, & x_0 > \tfrac{1}{2} \text{ and } y_0 > \tfrac{1}{2}, \\
  [0, 1], & \text{otherwise.}
\end{cases}
$$
All hypotheses of Corollary 2 hold (including biconvexity of $W_0$ and weak biconvexity of $S_0$ on
$W_0$), yet any point $(x^*, y^*) \in Z$ with $y^*_0 \in T_0(x^*, y^*)$ satisfies $y^*_0 = x^*_0$,
where $S_0(x^*, y^*)$ is $\{1\}$ if $x^*_0 \le 1/2$ and $\{0\}$ if $x^*_0 > 1/2$, so
$x^*_0 \notin S_0(x^*, y^*)$ and $S_0(x^*, y^*) \ne \emptyset$.
Downstream results not formalized (depend on Corollary 2): none.

### 3. Theorem 12 (`main.tex:812-842`, `arXiv:1304.0716v1`)

**Compiled claim.** An equilibrium existence theorem for a generalized quasi-game
$\Gamma = (X_i, A_i, B_i, P_i)_{i \in I}$ is asserted under hypotheses (1)–(5), where $A_i \cap P_i$
is weakly biconvex on $W_i$, $W_i$ is the interior of the biconvex hull of finitely many points in
$Z = X \times X$, and $x_i \notin \mathrm{co}\,P_i(x, y)$ for all $(x, y) \in W_i$.

**Obstruction and counterexample.** This theorem relies on Theorem 8 and fails as stated. In
`Papers.arxiv_1304_0716.theorem12_counterexample` (and its universal-negation form
`Papers.arxiv_1304_0716.not_theorem12`), we construct a 2-agent generalized quasi-game
with $E_0 = E_1 = \mathbb{R}^2$, $X_0 = [-1, 1]^2$, $X_1 = [-1, 1] \times \{0\}$,
$A_0(x, y) = B_0(x, y) = X_0$, $A_1(x, y) = B_1(x, y) = \{((x_0)_1, 0)\}$, $P_1(x, y) = \emptyset$,
and
$$
P_0(x, y) = \begin{cases}
  \{c((y_1)_1),\, d(x_0)\}, & ((x_0)_1, (y_1)_1) \in U, \\
  \emptyset, & \text{otherwise,}
\end{cases}
$$
where $U = (-\infty, 0)^2 \cup (-1/2, 1/2)^2 \cup (0, \infty)^2$,
$c(s) = (1, 0)$ for $s \le 0$ and $(-1, 0)$ for $s > 0$, and
$d(p) = (0, 1)$ for $p_2 \le 0$ and $(0, -1)$ for $p_2 > 0$. The active sets $W_0$ and
$W_1 = \emptyset$ are biconvex and equal to the relative interiors in $Z$ of finitely generated
biconvex hulls (192 corner points for $W_0$ and a singleton for $W_1$), $A_i \cap P_i$ is weakly
biconvex on $W_i$, and $x_0 \notin \mathrm{co}\,P_0(x, y)$ on $W_0$. Yet any equilibrium $(x^*, y^*)$
would satisfy $(y^*_1)_1 = (x^*_0)_1$, forcing $((x^*_0)_1, (y^*_1)_1) \in U$ and hence
$(A_0 \cap P_0)(x^*, y^*) \ne \emptyset$, a contradiction.
Downstream results not formalized (depend on Theorem 12): none.

### 4. Strictly Stronger Generalizations of Corollary 1 and Theorems 10–11

Three results are proved in strictly stronger form than their compiled statements in
`arXiv:1304.0716v1` (and therefore imply the compiled paper statements *a fortiori*):

- **Corollary 1 (`main.tex:445-457`, `Papers.arxiv_1304_0716.exists_fixedPt_of_graphAdherence_subset_of_star_wcg`)**:
  The compiled statement includes $S(x) \ne \emptyset$ for each $x \in K$ in condition `(i)`.
  Because having a $*$-weakly convex graph on $K$ into $K$ already implies $S(x) \ne \emptyset$
  for every $x \in K$ (applying Definition 7 to the singleton $\{x\}$ and $V = F$), omitting
  $S(x) \ne \emptyset$ yields a strictly stronger (and logically equivalent) formulation.
- **Theorem 10 (`main.tex:705-737`, `Papers.arxiv_1304_0716.exists_equilibrium_kim`)**:
  The compiled statement includes auxiliary hypotheses `(3)` ($A_i^{-1}(x_i)$ is open in $Z$ for
  each $x_i \in X_i$) and `(5)` ($W_i$ is perfectly normal). Our proof works directly on the compact
  Hausdorff feasible graph using Urysohn's lemma and Fan–Glicksberg's fixed-point theorem without
  assuming `(3)` or `(5)`.
- **Theorem 11 (`main.tex:742-771`, `Papers.arxiv_1304_0716.exists_equilibrium_of_wnq`)**:
  Hypothesis `(2)` in the compiled statement assumes $A_i(x, y) \subset B_i(x, y)$ for all
  $(x, y) \in Z$. Our proof via finite-polytope continuous selections on homothetic simplex covers
  does not use this inclusion, so omitting $A_i \subseteq B_i$ yields a strictly stronger theorem.

### 5. Implicit Hausdorff Assumption in Section 3 (Theorem 3)

In Section 3 (`main.tex:273-279`), Theorem 3 is stated for a simplex $K$ in a topological vector
space $F$ without explicitly specifying that $F$ is Hausdorff. The proof of Theorem 3
(`main.tex:291-295`) relies on the continuity of the barycentric coordinate functions
$\lambda_i : K \to \mathbb{R}$, which requires the standard Hausdorff topological vector space
convention: `Papers.arxiv_1304_0716.theorem3_fails_without_t2` shows that on $\mathbb{R}$ endowed
with the indiscrete topology, the correspondence $T(x) = \{x\}$ on the $1$-simplex $[0, 1]$ into
Euclidean $[0, 1]$ is weakly naturally quasiconvex yet admits no continuous selection. Accordingly,
`Papers.arxiv_1304_0716.exists_continuousOn_selection_of_wnq` (Theorem 3) makes the `[T2Space F]`
assumption explicit. By contrast, Theorems 4–7 and Corollary 1
(`Papers.arxiv_1304_0716.exists_fixedPt_of_wnq`,
`Papers.arxiv_1304_0716.exists_fixedPt_graphAdherence_of_approx_wnq`,
`Papers.arxiv_1304_0716.exists_fixedPt_graphAdherence_of_star_wcg`,
`Papers.arxiv_1304_0716.exists_fixedPt_of_graphAdherence_subset_of_star_wcg`, and
`Papers.arxiv_1304_0716.exists_fixedPt_graphAdherence_of_star_wnq`) work directly on the standard
simplex $\Delta_m$ for Brouwer's fixed-point theorem and hold in any real topological vector space
(Theorem 4 in any real vector space) without assuming `[T2Space F]`.
