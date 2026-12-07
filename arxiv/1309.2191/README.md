# The Cardinality of Sumsets: Different Summands (`arXiv:1309.2191v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Umbrella Target**: `Papers.arxiv_1309_2191` (`Papers/arxiv-1309.2191.lean`)
**Axiom Footprint**: Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only); zero `sorry`, `admit`, `axiom`, or `native_decide`.

## Formalization Notes

All items below refer strictly to the compiled source `main.tex` (`arXiv:1309.2191v3`, Brendan Murphy, Eyvindur Ari Palsson, and Giorgis Petridis, *The Cardinality of Sumsets: Different Summands*).

### 1. Ruzsa's dense-subset sumset bound (Section 2, `main.tex:184–186`)

* **Source statement (`main.tex:184–186`)**:
  > *"Specifically he proved that for any $\varepsilon > 0$ there exists a non-empty subset $\emptyset \neq X \subseteq A$ such that $|X| > (1 - \varepsilon)|A|$ and $|X + B_1 + \dots + B_h| \leq \left(\frac{h \varepsilon^{1-h} - 1}{h - 1}\right) \alpha_1 \dots \alpha_h |X| \leq 2 \varepsilon^{1-h} \alpha_1 \dots \alpha_h |X|$."*
* **Note**: The upper-bound multiplier implicitly assumes $2 \leq h$ (so the denominator $h - 1$ is positive) and $\varepsilon \leq 1$. When $\varepsilon > 1$, the density condition $|X| > (1 - \varepsilon)|A|$ holds for every nonempty $X \subseteq A$, while the multipliers $\frac{h \varepsilon^{1-h} - 1}{h - 1}$ and $2 \varepsilon^{1-h}$ can drop strictly below $1$: for $h = 2$, $\varepsilon = 3$, $A = \{0\} \subseteq \mathbb{Z}$, $B_0 = B_1 = \{0\}$, and $\alpha_0 = \alpha_1 = 1$, the unique nonempty subset $X = \{0\}$ has $|X + B_0 + B_1| = 1$, whereas $\frac{2 \cdot 3^{-1} - 1}{2 - 1} \cdot 1 = -\frac{1}{3} < 1$ and $2 \cdot 3^{-1} \cdot 1 = \frac{2}{3} < 1$.
* **Lean witness**: `Papers.arxiv_1309_2191.exists_dense_subset_sumset_counterexample` in `Papers/arxiv-1309.2191/Existing.lean`.
* **Formalized statement**: `Papers.arxiv_1309_2191.exists_dense_subset_sumset_le` in `Papers/arxiv-1309.2191/Existing.lean` proves both displayed inequalities under the natural hypotheses `2 ≤ h` and `0 < ε ≤ 1` (for `0 < ε ≤ 1`, the $m$-peeling step terminates with $|X| > (1 - \varepsilon)m \geq 0$).

## Source & Attribution

* **Title**: *The Cardinality of Sumsets: Different Summands*
* **Authors**: Brendan Murphy, Eyvindur Ari Palsson, and Giorgis Petridis
* **Copyright**: Copyright © 2013 Brendan Murphy, Eyvindur Ari Palsson, and Giorgis Petridis (retained under the license below)
* **Source**: [arXiv:1309.2191](https://arxiv.org/abs/1309.2191) (`arXiv:1309.2191v3`, submitted 2013-09-09, updated 2017-02-17; *Acta Arith.* 167 (4), 2015, 375–395)
* **Source Paper License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided "as-is" without warranties of any kind (see Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-1309.2191.lean`, `Papers/arxiv-1309.2191/*.lean`, and `README.md`) is an AI-generated adaptation translating the definitions, propositions, lemmas, theorems, corollaries, examples, and proofs of the source preprint into Lean 4 (formalization code licensed under Apache-2.0). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, claims, theorems, corollaries, examples, and proofs in `main.tex` (`arXiv:1309.2191v3`), using Mathlib's `Digraph`, finsets (`Finset M`), commutative groups (`AddCommGroup M`), hypercube graphs, and standard real asymptotics:

* **Graph-Theoretic Machinery (Section 5)**:
  * Finite directed graphs (`Papers.arxiv_1309_2191.DirectedGraph`, backed by `Digraph`), path-reachability images (`im`), channels (Definition 5.3, `channel`), `(h + 1)`-layer graphs (`Papers.arxiv_1309_2191.LayeredGraph`), Plünnecke commutativity (`IsPlunneckeCommutative`, `LayeredGraph.IsCommutative`), magnification ratios `μ_i` (`LayeredGraph.magRatio`), self-contained three-layer magnification and cut pushing (`CutPushing.lean`), and Plünnecke's inequality `μ_h(G) ≤ μ_1(G)^h` (Theorem 5.10, `LayeredGraph.magRatio_top_le_pow`).
  * `Q_h`-indexed hypercube graphs (Definition 5.1, `Papers.arxiv_1309_2191.HypercubeGraph`), addition graphs `G_+(A, B_1, ..., B_h)` (Example 5.2, `HypercubeGraph.additionGraph`), square commutativity (Definition 5.6, `HypercubeGraph.IsSquareCommutative`), Ruzsa's square-commutativity result (Proposition 5.7, `HypercubeGraph.isSquareCommutative_additionGraph`), forward-reach subgraphs (`forwardReach`), general and reindexed hypercube channels (Example 5.4, `HypercubeGraph.channel`, `HypercubeGraph.channelHypercube`, and Lemma 5.8, `IsSquareCommutative.channel`, `IsSquareCommutative.channelHypercube`), and hypercube products (Definition 5.5, `HypercubeGraph.prod`, and Lemma 5.9, `IsSquareCommutative.prod`).
  * Piece magnification ratios `β_I` and `β_i` (`HypercubeGraph.beta`, `betaSingle`, Lemma 5.11, and Lemma 5.12), top-level multiplicativity `μ_h(G_1 ⊗ G_2) = μ_h(G_1) μ_h(G_2)` for square commutative hypercube graphs (Lemma 5.13 and Claim 5.14, together with the sharpness example `exists_isCommutative_hypercube_prod_magRatio_ne` confirming the remark at `main.tex:624` that square commutativity cannot be weakened to ordinary Plünnecke commutativity), the tensor-power argument (Claim 5.16 and Eq. (5.1)), Theorem 5.15 (`μ_h(G) ≤ ∏ i, β_i(Z)` and `μ_h(G) ≤ (μ_1(G) / h)^h`), Theorem 5.17 (`card_im_top_le_of_achieving_magRatio_one`), and Corollary 5.18 / Lemma 3.2 (`card_sum_sdiff_le_of_minimizes_removed_sumset`).
* **Existing Bounds (Sections 1–2)**:
  * Balister–Bollobás (Theorem 2.1, `card_add_subset_sum_le`), Ruzsa's theorem (Theorem 2.2, `exists_subset_add_sum_card_le`), Eq. (2.1) (`card_add_sum_le_rpow_mul`), Theorem 1.1 (`card_add_sum_le`), and Ruzsa's dense-subset sumset bound (`exists_dense_subset_sumset_le`, with boundary hypotheses `2 ≤ h` and `0 < ε ≤ 1`).
* **Extremal Constructions (Sections 1 & 4)**:
  * Equal-`α` family in `(ZMod (l * a)) ^ (h + a^(h-1)/(h-1))` (Section 4, `example_equal_alpha_construction`) and the Cartesian product / arithmetic progression construction for Example 1.2 (`exists_infinite_extremal_sumsets`) showing sharpness of the constant `((1 - 1/h)^(h-1) / h)` up to `1 + o_{m → ∞}(1)`.
* **Main Theorems (Sections 1 & 3)**:
  * Explicit relative error bound `mainErrorTerm h m` (`tendsto_mainErrorTerm_zero`), quantitative and asymptotic forms of Proposition 3.1 (`main_equal_quantitative`, `proposition_main_equal`), quantitative and asymptotic forms of Theorem 1.3 (`theorem_main_quantitative`, `theorem_main`), and the large-`h` asymptotic comparison with `exp (-1) / h` from the Note after Theorem 1.3 (`tendsto_main_const_exp`, `theorem_main_large_h_ratio`).

## Module Architecture

| Module | Contents & Source Sections |
|:--- |:--- |
| `Defs.lean` | Finite directed graphs (`Digraph`), reachability, channels (Definition 5.3), layered graphs, Plünnecke commutativity, and magnification ratios `μ_i` (Sections 5.1, 5.3). |
| `CutPushing.lean` | Self-contained three-layer Plünnecke magnification and weighted vertex-cut pushing lemma (Section 5.3). |
| `PlunneckeGeneral.lean` | Plünnecke's general-`h` magnification inequality `μ_h(G) ≤ μ_1(G)^h` (Theorem 5.10, Section 5.3). |
| `GraphCore.lean` | `HypercubeGraph` (Definition 5.1), `CubeEdge`, piece decompositions `U_I`, `IsSquareCommutative` (Definition 5.6), and implication of Plünnecke commutativity (Sections 5.1–5.2). |
| `AdditionGraph.lean` | Addition graphs `G_+(A, B_1, ..., B_h)` (Example 5.2, Proposition 5.7), `forwardReach`, general `HypercubeGraph.channel`, Example 5.4, and Lemma 5.8 (Sections 5.1–5.2). |
| `HypercubeProduct.lean` | Hypercube products `G_1 ⊗ G_2` (Definition 5.5), Lemma 5.9, `beta` / `betaSingle`, and Lemmas 5.11–5.12 (Sections 5.1–5.3). |
| `TopLevelMag.lean` | Top-level magnification multiplicativity (Lemma 5.13, Claim 5.14) and sharpness example `exists_isCommutative_hypercube_prod_magRatio_ne` (Section 5.3). |
| `PlunneckeSquare.lean` | Iterated hypercube powers `G^⊗(n+1)`, Claim 5.16 / Eq. (5.1), and Theorem 5.15 (Section 5.3). |
| `StrongerPlunnecke.lean` | Theorem 5.17 (`card_im_top_le_of_achieving_magRatio_one`, Section 5.4). |
| `RestrictedSumset.lean` | `restrictedAdditionGraph` and Corollary 5.18 / Lemma 3.2 (`card_sum_sdiff_le_of_minimizes_removed_sumset`, Sections 3, 5.5). |
| `RuzsaBalister.lean` | Theorem 2.1 (`card_add_subset_sum_le`) and Theorem 2.2 (`exists_subset_add_sum_card_le`, Section 2). |
| `Existing.lean` | Eq. (2.1), Theorem 1.1, Ruzsa's dense-subset bound (`exists_dense_subset_sumset_le`, `exists_dense_subset_sumset_counterexample`), and intended-domain witnesses (Sections 1–2). |
| `Examples.lean` | Equal-`α` construction in `(ZMod b)^k` (Section 4) and Cartesian product / `ℤ` extremal families for Example 1.2 (Sections 1, 4). |
| `MainEqual.lean` | `mainErrorTerm`, `tendsto_mainErrorTerm_zero`, quantitative and asymptotic Proposition 3.1 (Sections 1, 3). |
| `MainTheorem.lean` | Quantitative and asymptotic Theorem 1.3, large-`h` limits from the Note after Theorem 1.3, and `ZMod 16` witness (Sections 1, 3). |
