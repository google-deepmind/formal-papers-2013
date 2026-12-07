# A Fixed Point Theorem and Equilibria of Abstract Economies with w-Upper Semicontinuous Set-Valued Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1304.1033v1`, proving the fixed-point theorems for almost w-upper semicontinuous correspondences, the transfer from Yuan's two-constraint abstract economies to pure exchange economies with asymmetric information, and equilibrium existence theorems in locally convex real topological vector spaces.

## Formalization Notes

The notes below record four statement discrepancies and two notational clarifications identified in the compiled LaTeX source of:

> Carlos Hervés-Beloso and Monica Patriche, *"A Fixed Point Theorem and Equilibria of Abstract Economies with w-Upper Semicontinuous Set-Valued Maps"*, `arXiv:1304.1033v1` (2013), `main.tex`.

For items 1–4 below, the Lean 4 formalization includes both a machine-checked counterexample (or joint-inconsistency proof) on canonical real locally convex carriers satisfying every standing assumption of the paper and a machine-checked proof of the amended statement.

---

### 1. Corollaries 3.1 and 3.2 (`arXiv:1304.1033v1`, Section 3, `main.tex` lines 362–390)

- **Compiled source statement**:
  Theorem 3.1 (`main.tex` lines 298–315) assumes that for every open absolutely convex symmetric neighborhood $V_i$ of $0$ in $E_i$, the thickened graph adherence $\overline{S_i^{V_i}}$ has **nonempty** convex values. When specializing Theorem 3.1 to $|I| = 1$, Corollary 3.1 (`main.tex` lines 362–377) replaces nonemptiness of $\overline{S^V}(x)$ with the fiber condition $S(x) \ne \emptyset$ and requires only that $\overline{S^V}$ be convex-valued, while Corollary 3.2 (`main.tex` lines 382–390) requires only that $\overline{T^V}$ be convex-valued without assuming nonemptiness of $T(x)$ or $\overline{T^V}(x)$. (Lines 374 and 388 also write $E$ for the ambient space introduced as $F$ in lines 363 and 383.)
- **Note**:
  Because $S^V(x) = (S(x) + V) \cap D$ intersects $S(x) + V$ with the compact subset $D \subseteq X$, the condition $S(x) \ne \emptyset$ does not imply $S^V(x) \ne \emptyset$ when $S(x)$ lies in $X \setminus D$ at positive distance from $D$. On the nonempty compact convex subsets $X = [0, 2] \subseteq \mathbb{R}$ and $D = [0, 1] \subseteq X$, the constant correspondence $S(x) = T(x) = \{2\}$ has nonempty compact convex values, satisfies $\overline{S}(x) = \{2\} \subseteq T(x)$, is both w-upper semicontinuous and almost w-upper semicontinuous with respect to $D$, and has convex $\overline{S^V}(x)$ for every open absolutely convex symmetric neighborhood $V$ of $0$ in $\mathbb{R}$ (for $V = (-1/2, 1/2)$, $S^V(x) = \emptyset$, so $\overline{S^V}(x) = \emptyset$, which is vacuously convex). Nevertheless, no $x^\ast \in D = [0, 1]$ satisfies $x^\ast \in T(x^\ast) = \overline{T}(x^\ast) = \{2\}$.
- **Verified Lean counterexample and amended statements (`Papers/arxiv_1304_1033/FixedPoint.lean`)**:
  - Counterexample: `not_exists_fixedPt_corollaryCounterexample` (with explicit empty-thickening witness `graphAdherence_thickenedMap_corollaryCounterexample_empty`).
  - Amended Corollary 3.1: `exists_fixedPt_of_almostWUpperSemicontinuous` (restoring nonemptiness of $\overline{S^V}(x)$ for $x \in D$).
  - Amended Corollary 3.2: `exists_mem_graphAdherence_of_almostWUpperSemicontinuous` (restoring nonemptiness of $\overline{T^V}(x)$ for $x \in D$, and instantiated on the discontinuous correspondence `exampleTwoOneMap` in `mem_graphAdherence_exampleTwoOneMap_one`).

---

### 2. Example 4.1, Multi-Agent Piecewise Branches (`arXiv:1304.1033v1`, Section 4.3, `main.tex` lines 734–769 and 815–850)

- **Compiled source statement**:
  For $I = \{1, 2, \dots, n\}$ and $X_i = [0, 4]$, Example 4.1 (`main.tex` lines 734–741) defines $A_i(x)$ on $[0, 4]^n$ via the global product branches $x \in (0, 1/2)^n$ and $x \in [1/2, 1)^n$ (with $[3, 4]$ at $x = 0$ and $[0, 1/2]$ otherwise; line 752 also writes $x \in [0, 1)$ in the first branch of $B_i(x)$, which line 817 clarifies as $x \in (0, 1)^n$ disjoint from $x = 0$). Line 769 then asserts that $W_i := \{x \in X : A_i(x) \cap P_i(x) \ne \emptyset\} = (0, 1)^n$ is open in $X$, and line 850 concludes that all hypotheses of Theorem 4.1 are satisfied.
- **Note**:
  When $n = 1$, $(0, 1/2)^1 \cup [1/2, 1)^1 = (0, 1)^1$. For $n \ge 2$, however, mixed profiles such as $x = (1/4, 3/4) \in (0, 1)^2$ belong to neither $(0, 1/2)^2$ nor $[1/2, 1)^2$, so the literal formula assigns $A_i(x) = [0, 1/2]$, which is disjoint from $P_i(x) = [3/2, 2 + x_i]$. Consequently, for $n = 2$ the literal set $W_i = (0, 1/2)^2 \cup [1/2, 1)^2$ is strictly smaller than $(0, 1)^2$ and is not open in $[0, 4]^2$ (since $(1/2, 1/2) \in [1/2, 1)^2 \subseteq W_i$ is a limit of points $(1/2 - r, 1/2 + r) \notin W_i$), violating Hypothesis (3) of Theorem 4.1.
- **Verified Lean counterexample and repaired benchmark (`Papers/arxiv_1304_1033/ThickenedEquilibrium.lean`)**:
  - Counterexample for $n = 2$: `GameTheory.not_isOpen_nonempty_inter_exampleFourOneLiteral_fin_two` (on `GameTheory.exampleFourOneLiteralSmallConstraint`).
  - Repaired multi-agent benchmark: `GameTheory.exampleFourOneSmallConstraint` and `GameTheory.exampleFourOneBigConstraint` (splitting on $x_i < 1/2$ versus $1/2 \le x_i$ within $(0, 1)^I$, which coincides identically for $|I| = 1$ and satisfies $W_i = (0, 1)^I$ open and all hypotheses of Theorem 4.1 for every finite nonempty $I$, verified on `Fin 2` in `GameTheory.exists_abstractEconomyEquilibrium_exampleFourOne_fin_two`).

---

### 3. Theorem 4.2, Condition (5) (`arXiv:1304.1033v1`, Section 4.3, `main.tex` lines 881–886)

- **Compiled source statement**:
  Condition (5) of Theorem 4.2 defines $T_{i, V_i}(x) := (A_i(x) + V_i) \cap D_i \cap P_i(x)$ for each $x \in X$ and asks that both $\overline{B_i^{V_i}}$ and $\overline{T_{i, V_i}}$ be nonempty convex-valued for every open absolutely convex symmetric neighborhood $V_i$ of $0$ in $E_i$, without restricting $\overline{T_{i, V_i}}$ to $W_i = \{x \in X : A_i(x) \cap P_i(x) \ne \emptyset\}$ (unlike Condition (4) of Theorem 4.1, which scopes $H_i = A_i \cap P_i$ to $W_i$, and unlike line 907 of the proof of Theorem 4.2, which evaluates $T_{i, V_i}(x)$ only on $W_i$).
- **Note**:
  Under the standing assumption $I \ne \emptyset$ (`main.tex` line 397) and Hypothesis (1) ($D_i \subseteq X_i$ nonempty, compact, and convex in Hausdorff locally convex $E_i$), requiring $\overline{T_{i, V_i}}(x)$ to be nonempty and convex for every $x \in X$ (in particular on $D = \prod_{i \in I} D_i$) is jointly inconsistent with Hypothesis (6) ($\forall x \in X,\, x_i \notin \overline{P_i}(x)$). Taking $V_i = E_i$ (an open absolutely convex symmetric neighborhood of $0$ in $E_i$), the family $(\overline{T_{i, E_i}})_{i \in I}$ is upper hemicontinuous with nonempty closed convex values in $D_i$, so the Fan–Glicksberg / Himmelberg fixed-point theorem yields $x^\ast \in D$ such that $x_i^\ast \in \overline{T_{i, E_i}}(x^\ast) \subseteq \overline{P_i}(x^\ast)$ for every $i \in I$, contradicting Hypothesis (6). (In addition, outside $\overline{W_i}$, e.g. at any strict equilibrium neighborhood where $P_i = \emptyset$, one has $\overline{T_{i, V_i}}(x) = \emptyset$.)
- **Verified Lean inconsistency proof and amended theorem (`Papers/arxiv_1304_1033/ThickenedEquilibrium.lean`)**:
  - Inconsistency of un-scoped Condition (5) with Condition (6): `GameTheory.not_forall_nonempty_convex_dualThickenedSubMap_of_irrefl`.
  - Amended Theorem 4.2: `GameTheory.exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous`, scoping convexity of $\overline{T_{i, V_i}}(x)$ to $x \in W_i$ (where nonemptiness of $T_{i, V_i}(x)$ and $\overline{T_{i, V_i}}(x)$ holds automatically from $x \in W_i$, $0 \in V_i$, and Hypothesis (2) $P_i(x) \subseteq D_i$, and intersecting $\overline{T_{i, V_i}}(x)$ with $\overline{B_i^{V_i}}(x)$ on $W_i$ supplies the upper-hemicontinuous transition across $\partial W_i$).
  - Non-vacuity witness: `GameTheory.exists_abstractEconomyEquilibrium_exampleFourTwo_fin_two` (simultaneously satisfying all hypotheses of the amended theorem together with `IsDualAlmostWUpperSemicontinuous` on a discontinuous two-agent economy).

---

### 4. Definition 4.7 and Theorem 4.3 (`arXiv:1304.1033v1`, Section 4.3, `main.tex` lines 987–1021)

- **Compiled source statement**:
  1. Definition 4.7 (`main.tex` lines 987–996) states that $T : X \times Y \rightrightarrows X$ has the e-USCS-property on $K \subseteq X \times Y$ if for each absolutely convex neighborhood $V$ of $0$ in $E$, there exists an upper semicontinuous set-valued map $S^V : X \times Y \rightrightarrows X$ with convex values such that $S^V(x, y) \subseteq T(x, y) + V$ and $x \notin \mathrm{cl}\,S^V(x, y)$ for every $(x, y) \in K$, without stating that $S^V(x, y)$ is nonempty for $(x, y) \in K$ (which line 1071 of the proof of Theorem 4.3 explicitly uses to invoke Fan's fixed-point theorem).
  2. Theorem 4.3 (`main.tex` lines 1001–1021) omits the constraint compatibility inclusion $A_i(x) \cap P_i(x) \subseteq \mathrm{cl}_{X_i} B_i(x)$ (whose stronger form $A_i(x) \cap P_i(x) \subseteq B_i(x)$ appears in Theorem 4.1(2) and Theorem 4.2(2), and which is used at lines 1054–1056 of the proof of Theorem 4.3 to equate $\{x \in W_i : \mathrm{cl}\,F_i^{V_i}(x) \subseteq U\} \cup \{x \in X \setminus W_i : \mathrm{cl}(B_i(x) + V_i) \cap X_i \subseteq U\}$ with $\{x \in W_i : \mathrm{cl}\,F_i^{V_i}(x) \subseteq U\} \cup \{x \in X : (\mathrm{cl}\,B_i(x) + \mathrm{cl}\,V_i) \cap X_i \subseteq U\}$).
- **Note**:
  1. If $S^V(x, y)$ is permitted to be empty on $K$, then $S^V \equiv \emptyset$ trivially satisfies Definition 4.7 for every correspondence $T$. For $I = \{1\}$, $E_1 = \mathbb{R}$, $X_1 = [0, 1]$, and $A_1(x) = P_1(x) = B_1(x) = [0, 1]$, all hypotheses of Theorem 4.3 (even together with $A_1(x) \cap P_1(x) \subseteq B_1(x)$) hold, yet $A_1(x^\ast) \cap P_1(x^\ast) = [0, 1] \ne \emptyset$ for all $x^\ast \in [0, 1]$, so no equilibrium exists.
  2. Even with $S^V$ required to have nonempty convex values on $K$, omitting $A_i(x) \cap P_i(x) \subseteq \mathrm{cl}_{X_i} B_i(x)$ allows $B_1(x) = \{0\}$ and $A_1(x) = P_1(x) = \{1\}$ for $x \in [0, 1/2)$ and $\emptyset$ for $x \in [1/2, 1]$ on $X_1 = [0, 1] \subseteq \mathbb{R}$. Here $W_1 = [0, 1/2)$ is open in $[0, 1]$, the constant nonempty compact convex correspondence $F_1^V(x) = \{1\}$ witnesses the repaired e-USCS-property for $\mathrm{cl}(A_1 \cap P_1)$ on $W_1$, and $\mathrm{cl}\,B_1(x) = \{0\}$ is upper semicontinuous with nonempty convex values, yet $\overline{B_1}(x^\ast) = \{0\}$ forces $x^\ast = 0 \in W_1$, where $A_1(0) \cap P_1(0) = \{1\} \ne \emptyset$.
- **Verified Lean counterexamples and amended theorem (`Papers/arxiv_1304_1033/SelectionEquilibrium.lean`)**:
  - Counterexample without nonempty selection values: `GameTheory.not_forall_equilibrium_without_nonempty_selection` (via `GameTheory.hasWeakEUSCSProperty_always`).
  - Counterexample without constraint compatibility: `GameTheory.not_forall_equilibrium_without_constraint_subset`.
  - Amended Definition 4.7 and Theorem 4.3: `GameTheory.HasEUSCSProperty`, `GameTheory.HasAgentEUSCSProperty`, and `GameTheory.exists_abstractEconomyEquilibrium_of_hasEUSCSProperty` (proved for arbitrary, possibly uncountable agent sets $I$ and arbitrary, not necessarily Hausdorff, locally convex real topological vector spaces $E_i$ under the weak compatibility condition $A_i(x) \cap P_i(x) \subseteq \mathrm{cl}_{X_i} B_i(x)$, with single-constraint specialization `GameTheory.exists_borglinKeidingEquilibrium_of_hasEUSCSProperty` and two-agent discontinuous witness `GameTheory.exists_equilibrium_twoAgentWitness`).

---

### 5. Section 4.2 Consumption-Space Dimension Notation (`arXiv:1304.1033v1`, `main.tex` lines 466–591)

- **Compiled source statement**:
  Lines 466–470 define each agent's two-period contingent bundle as $x^i = (x_0^i, x_1^i, \dots, x_m^i)$ with $x_j^i \in \mathbb{R}_+^l$ ($l$ commodities in period $0$ and in each of the $m$ future states), while lines 471, 493, 498, 502, 528, 534, 545, and 591 print $\mathbb{R}_+^{ml+1}$ / $\mathbb{R}_+^{lm+1}$ without parentheses around $m + 1$.
- **Formalization (`Papers/arxiv_1304_1033/ExchangeEconomy.lean`)**:
  `GameTheory.consumptionOrthant` models the intended $(m + 1)l$-dimensional orthant over `Option Ω × L → ℝ`, indexing period $0$ by `none` and future state $s \in \Omega$ by `some s`.

---

### 6. Definition 2.3 vs. Example 2.2 and Theorem 4.2 Semicontinuity Terminology (`arXiv:1304.1033v1`, `main.tex` lines 248, 288, and 927)

- **Compiled source statement**:
  Definition 2.3 (`main.tex` line 248) defines dual almost w-upper semicontinuity by requiring $\overline{T_{(1, 2)}^V}$ to be *lower semicontinuous*, whereas Example 2.2 (`main.tex` line 288) and the proof of Theorem 4.2 (`main.tex` line 927) write that $\overline{T_{(1, 2)}^V}$ (respectively $\overline{T_{i, V_i}}|_{W_i}$) is *upper semicontinuous*.
- **Formalization (`Papers/arxiv_1304_1033/{Preliminaries,ThickenedEquilibrium}.lean`)**:
  `IsDualAlmostWUpperSemicontinuous` faithfully preserves the literal Definition 2.3 condition via Mathlib's `LowerHemicontinuous`; Example 2.2 proves both `isDualAlmostWUpperSemicontinuous_exampleTwoTwo` and `upperHemicontinuous_graphAdherence_dualThickenedMap_exampleTwoTwo`; and `GameTheory.exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous` omits the redundant continuity assumption since compactness of $D_i$ in Hausdorff $E_i$ automatically makes graph adherences upper hemicontinuous (`upperHemicontinuous_graphAdherence_of_subset_isCompact`), while `GameTheory.exists_abstractEconomyEquilibrium_exampleFourTwo_fin_two` also verifies `IsDualAlmostWUpperSemicontinuous` on $\overline{W_i}$.

## Source & Attribution

- **Title**: *A Fixed Point Theorem and Equilibria of Abstract Economies with w-Upper Semicontinuous Set-Valued Maps*
- **Authors**: Carlos Hervés-Beloso and Monica Patriche
- **Copyright**: Copyright © 2013 Carlos Hervés-Beloso and Monica Patriche (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1304.1033 (`arXiv:1304.1033v1`, submitted 3 April 2013, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (full legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided on an "as-is" basis, without warranties or conditions of any kind, either express or implied (see Sections 5 and 6 of CC BY 3.0, https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1304_1033/` together with `README.md` constitute an AI-generated machine-checked formalization adapted from `arXiv:1304.1033v1`. Mathematical definitions, examples, propositions, corollaries, and theorems have been translated into Lean 4 syntax and accompanied by formal proofs and statement-discrepancy analyses in the Formalization Notes section above. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All five sections of `arXiv:1304.1033v1` (Sections 1–5, covering every definition, lemma, proposition, theorem, corollary, remark, and concrete example in the compiled `main.tex`) are formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorem axioms or conditional open-conjecture hypotheses are used: the underlying Fan–Glicksberg / Himmelberg fixed-point step on arbitrary products of compact convex sets in locally convex spaces is proved from first principles (`PaperLib.Topology.FixedPoint.FanGlicksberg` and `Papers.arxiv_1304_1033.FixedPoint`).

Four statement discrepancies in `arXiv:1304.1033v1` (omitted nonemptiness of $\overline{S^V}(x)$ in Corollaries 3.1–3.2, non-openness of $(0, 1/2)^n \cup [1/2, 1)^n$ for $n \ge 2$ in Example 4.1, global nonemptiness and convexity of $\overline{T_{i, V_i}}$ conflicting with $x_i \notin \overline{P_i}(x)$ in Theorem 4.2, and omitted selection nonemptiness and constraint compatibility in Definition 4.7 and Theorem 4.3) are documented in the Formalization Notes section above, accompanied by compiling Lean counterexamples on canonical real intervals and sharp amended statements verified on discontinuous multi-agent benchmark economies.

## Module Layout & Source Correspondence

All declarations across these modules live inside `namespace Papers.arxiv_1304_1033`.

| Paper Section (`arXiv:1304.1033v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| §2 Preliminaries and Notation (`main.tex` lines 111–291) | `Papers/arxiv_1304_1033/Preliminaries.lean` | Graph adherence $\overline{T}$ (`graphAdherence`), $\mathrm{cl}\,T(x) \subseteq \overline{T}(x)$ (`closure_subset_graphAdherence`), Lemma 2.1 (`upperHemicontinuous_add_inter`), thickened correspondences $T^V$ (`thickenedMap`) and Lemma 2.2 (`iInter_graphAdherence_thickenedMap_subset`), Definitions 2.1–2.3 (`IsWUpperSemicontinuous`, `IsAlmostWUpperSemicontinuous`, `IsDualAlmostWUpperSemicontinuous`, `dualThickenedMap`, `dualThickenedSubMap`), and Examples 2.1–2.2 (`exampleTwoOneMap`, `exampleTwoTwoMapOne`, `exampleTwoTwoMapTwo`) |
| §3 A New Fixed Point Theorem (`main.tex` lines 293–390) | `Papers/arxiv_1304_1033/FixedPoint.lean` | Product upper-hemicontinuous fixed-point theorem without Hausdorff separation (`exists_fixedPt_pi_of_upperHemicontinuous`), Theorem 3.1 (`exists_fixedPt_pi_of_almostWUpperSemicontinuous`, `exists_mem_graphAdherence_pi_of_almostWUpperSemicontinuous`), counterexample `not_exists_fixedPt_corollaryCounterexample`, amended Corollaries 3.1–3.2 (`exists_fixedPt_of_almostWUpperSemicontinuous`, `exists_mem_graphAdherence_of_almostWUpperSemicontinuous`), and discontinuous interval witness (`mem_graphAdherence_exampleTwoOneMap_one`) |
| §4.1–4.2 Abstract & Exchange Economies (`main.tex` lines 392–620) | `Papers/arxiv_1304_1033/ExchangeEconomy.lean` | Definitions 4.1–4.2 (`GameTheory.IsAbstractEconomyEquilibrium`), Remarks 4.1–4.2 (`GameTheory.IsBorglinKeidingEquilibrium`, `GameTheory.isBorglinKeidingEquilibrium_iff_of_isClosed_setValuedGraph`, `GameTheory.notMem_graphAdherence_orderIntervalPreference`), Definitions 4.3–4.6 (`GameTheory.consumptionOrthant`, `GameTheory.IsPhysicallyFeasible`, `GameTheory.IsInformationallyFeasible`, `GameTheory.asymInfoBudget`, `GameTheory.asymInfoSet`, `GameTheory.IsAsymInfoEquilibrium`, `GameTheory.assocEconomySpace`, `GameTheory.assocSmallConstraint`, `GameTheory.assocInfoConstraint`, `GameTheory.assocBasePreference`, `GameTheory.assocPreference`, `GameTheory.assocBigConstraint`), Remark 4.3 (`GameTheory.assocSmallConstraint_inter_assocPreference_subset`), Proposition 4.1 (`GameTheory.isAsymInfoEquilibrium_of_associatedEconomy`), uncertain-delivery correspondence `GameTheory.uncertainDeliveryConstraint`, and two-agent asymmetric-information boundary witness (`GameTheory.isAsymInfoEquilibrium_asymInfoWitness`) |
| §4.3 Part I: Thickened Equilibria (`main.tex` lines 621–982) | `Papers/arxiv_1304_1033/ThickenedEquilibrium.lean` | Theorem 4.1 (`GameTheory.exists_abstractEconomyEquilibrium_of_almostWUpperSemicontinuous`), Example 4.1 literal-branch counterexample (`GameTheory.not_isOpen_nonempty_inter_exampleFourOneLiteral_fin_two`) & repaired `Fin 2` witness (`GameTheory.exists_abstractEconomyEquilibrium_exampleFourOne_fin_two`), Condition-(5) inconsistency proof (`GameTheory.not_forall_nonempty_convex_dualThickenedSubMap_of_irrefl`), and amended Theorem 4.2 (`GameTheory.exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous`) + `Fin 2` witness (`GameTheory.exists_abstractEconomyEquilibrium_exampleFourTwo_fin_two`) |
| §4.3 Part II: Selection Equilibria (`main.tex` lines 984–1112) | `Papers/arxiv_1304_1033/SelectionEquilibrium.lean` | Definition 4.7 (`GameTheory.HasEUSCSProperty`, `GameTheory.HasAgentEUSCSProperty`), counterexamples (`GameTheory.hasWeakEUSCSProperty_always`, `GameTheory.not_forall_equilibrium_without_nonempty_selection`, `GameTheory.not_forall_equilibrium_without_constraint_subset`), amended Theorem 4.3 in general non-Hausdorff locally convex spaces (`GameTheory.exists_abstractEconomyEquilibrium_of_hasEUSCSProperty`), Borglin–Keiding specialization (`GameTheory.exists_borglinKeidingEquilibrium_of_hasEUSCSProperty`), and `Fin 2` discontinuous witness (`GameTheory.exists_equilibrium_twoAgentWitness`) |

### Statement-by-Statement Correspondence (All 19 Core Statements)

The table below (and the machine-parseable `literature-links` v1.0.2 sidecar `annotations/Papers/arxiv_1304_1033.jsonl`) lists the direct correspondence between each numbered definition, lemma, proposition, theorem, and corollary in `main.tex` (with its line range in the compiled source, since `main.tex` formats statements as plain paragraphs without TeX label tags) and its formal Lean declaration:

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_1304_1033.*`) | Module |
|:--- |:--- |:--- |
| Lemma 2.1 (`139–145`) | `upperHemicontinuous_add_inter` | `Preliminaries.lean` |
| Lemma 2.2 (`150–159`) | `iInter_graphAdherence_thickenedMap_subset` | `Preliminaries.lean` |
| Definition 2.1 (`192–196`) | `IsWUpperSemicontinuous` | `Preliminaries.lean` |
| Definition 2.2 (`198–203`) | `IsAlmostWUpperSemicontinuous` | `Preliminaries.lean` |
| Definition 2.3 (`243–250`) | `IsDualAlmostWUpperSemicontinuous` | `Preliminaries.lean` |
| Theorem 3.1 (`298–315`) | `exists_fixedPt_pi_of_almostWUpperSemicontinuous` | `FixedPoint.lean` |
| Corollary 3.1 (`362–377`) | `exists_fixedPt_of_almostWUpperSemicontinuous` (counterexample: `not_exists_fixedPt_corollaryCounterexample`) | `FixedPoint.lean` |
| Corollary 3.2 (`382–390`) | `exists_mem_graphAdherence_of_almostWUpperSemicontinuous` (counterexample: `not_exists_fixedPt_corollaryCounterexample`) | `FixedPoint.lean` |
| Definition 4.1 (`403–405`) | Abstract economy $(X_i, A_i, P_i, B_i)_{i \in I}$ formalized via `A P B` in `GameTheory.IsAbstractEconomyEquilibrium` | `ExchangeEconomy.lean` |
| Definition 4.2 (`407–410`) | `GameTheory.IsAbstractEconomyEquilibrium` | `ExchangeEconomy.lean` |
| Definition 4.3 (`476–478`) | `GameTheory.consumptionOrthant`, `GameTheory.asymInfoSet`, `GameTheory.asymInfoBudget` | `ExchangeEconomy.lean` |
| Definition 4.4 (`480–485`) | `GameTheory.IsPhysicallyFeasible`, `GameTheory.IsInformationallyFeasible` | `ExchangeEconomy.lean` |
| Definition 4.5 (`501–513`) | `GameTheory.IsAsymInfoEquilibrium` | `ExchangeEconomy.lean` |
| Definition 4.6 (`541–559`) | `GameTheory.assocEconomySpace`, `GameTheory.assocSmallConstraint`, `GameTheory.assocInfoConstraint`, `GameTheory.assocBasePreference`, `GameTheory.assocPreference`, `GameTheory.assocBigConstraint` | `ExchangeEconomy.lean` |
| Proposition 4.1 (`565–567`) | `GameTheory.isAsymInfoEquilibrium_of_associatedEconomy` | `ExchangeEconomy.lean` |
| Theorem 4.1 (`626–661`) | `GameTheory.exists_abstractEconomyEquilibrium_of_almostWUpperSemicontinuous` | `ThickenedEquilibrium.lean` |
| Theorem 4.2 (`858–895`) | `GameTheory.exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous` (inconsistency: `GameTheory.not_forall_nonempty_convex_dualThickenedSubMap_of_irrefl`) | `ThickenedEquilibrium.lean` |
| Definition 4.7 (`987–996`) | `GameTheory.HasEUSCSProperty`, `GameTheory.HasAgentEUSCSProperty` (vacuity: `GameTheory.hasWeakEUSCSProperty_always`) | `SelectionEquilibrium.lean` |
| Theorem 4.3 (`1001–1021`) | `GameTheory.exists_abstractEconomyEquilibrium_of_hasEUSCSProperty` (counterexamples: `GameTheory.not_forall_equilibrium_without_nonempty_selection`, `GameTheory.not_forall_equilibrium_without_constraint_subset`) | `SelectionEquilibrium.lean` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_1304_1033.Preliminaries --module Papers.arxiv_1304_1033.FixedPoint --module Papers.arxiv_1304_1033.ExchangeEconomy --module Papers.arxiv_1304_1033.ThickenedEquilibrium --module Papers.arxiv_1304_1033.SelectionEquilibrium
lake exe module-system Papers
```
