# Formalization of `arXiv:1310.2353v1`: *A Note on the $3$-Rainbow Index of $K_{2,t}$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on the $3$-rainbow index of $K_{2,t}$*
- **Author(s)**: Tingting Liu, Yumei Hu
- **Copyright**: Copyright © 2013 Tingting Liu, Yumei Hu (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1310.2353 (`arXiv:1310.2353v1`, submitted 2013-10-09; arXiv math.CO (2013))
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`), https://creativecommons.org/licenses/by/3.0/ (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1310_2353.lean` and `Papers/arxiv_1310_2353/*.lean`) and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes Tingting Liu and Yumei Hu, *"A note on the $3$-rainbow index of $K_{2,t}$"* (`arXiv:1310.2353v1`, `bipartite_graph_.tex`), completely in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses.

Every graph-theoretic concept and proof step in Sections 1 and 2 of the preprint is formalized on canonical `SimpleGraph` carriers (`completeBipartiteGraph (Fin 2) W` and `completeBipartiteGraph (Fin 2) (Fin t)`):

- **General $k$-rainbow index theory (`PaperLib.Combinatorics.EdgeColoring.RainbowSteinerTree` and `PaperLib.Combinatorics.EdgeColoring.RainbowIndex`)**: rainbow subgraphs (`SimpleGraph.Subgraph.IsRainbow`), rainbow trees (`SimpleGraph.IsRainbowTree`), rainbow $S$-Steiner trees (`SimpleGraph.IsRainbowSteinerTree`, extending `SimpleGraph.IsSteinerTree`), $k$-rainbow edge colorings (`SimpleGraph.IsRainbowColoring`), and the $k$-rainbow index $\mathrm{rx}_k(G) \in \mathbb{N} \cup \{\infty\}$ (`SimpleGraph.rainbowIndex`), including the exact identity $\mathrm{rx}_2(G) = \mathrm{rc}(G)$, monotonicity in $k$, spanning-tree and independent-set bounds, and exact evaluations on trees and small benchmark graphs ($K_3$, $P_3$, $C_4$).
- **Color-code dictionary, Claims 1–2, and Lemmas 2.1–2.2 (`ColorCodes.lean`)**: the bijection `edgeLabelingEquivColorCode` between edge colorings of $K_{2,W}$ and ordered color-code maps `W → α × α`, acceptable subsets `IsAcceptable`, $B$-limited assignments `IsBLimited`, maximum palette capacity $\beta_B$ (`betaB` and `maxAcceptableCount`), Claim 1 ($\lvert B \rvert = 1 \implies \beta_B \le 1$, sharpened to $\beta_B = 0$), Claim 2 ($\lvert B \rvert = 2 \implies \beta_B \le 2$, sharpened to $\beta_B = 2$), Lemma 2.1 ($\mathrm{rx}_3(K_{2,1}) = \mathrm{rx}_3(K_{2,2}) = 2$ and $\mathrm{rx}_3(K_{2,t}) \ge 3$ for $t \ge 3$), Lemma 2.2 (parts (1)–(3)), the $5$-edge helper rainbow $S$-tree criterion, and the ambient quadratic upper bound $\lvert W \rvert \le \lvert B \rvert(\lvert B \rvert - 1)$.
- **Small regimes $3 \le t \le 20$, chessboard rook bounds, and Claim 3 (`SmallCases.lean`)**: isolated rook configurations `IsIsolateRookFamily` on $3 \times 3$ boards ($\le 4$ rooks), Figure 1(b) (`figOneCodes`), Lemma 2.3 ($\mathrm{rx}_3(K_{2,3}) = \mathrm{rx}_3(K_{2,4}) = 3$ and $\mathrm{rx}_3(K_{2,t}) \ge 4$ for $t \ge 5$), Claim 3 ($\lvert B \rvert = 3 \implies \beta_B = 4$), $3$-color subpalette double counting on $4$-color boards ($\le 8$ codes), Figure 2 (`figTwoCodes`), Lemma 2.4 ($\mathrm{rx}_3(K_{2,t}) = 4$ for $5 \le t \le 8$ and $\mathrm{rx}_3(K_{2,t}) \ge 5$ for $t \ge 9$, plus $\beta_B = 8$ at $\lvert B \rvert = 4$), Figures 3 and 4(a) (`figFourACodes`), and Lemma 2.5 ($\mathrm{rx}_3(K_{2,t}) = 5$ for $9 \le t \le 20$ and $\mathrm{rx}_3(K_{2,t}) \ge 6$ for $t \ge 21$).
- **General quadratic regime $k \ge 6$ (`GeneralCase.lean`)**: Figure 4(b) upper/lower triangular chessboard partition (`upperTriangleFinset`, `lowerTriangleFinset`, `offDiagCodesFinset`, `chessboardCode`, `figFourBCodes`), Lemma 2.6 ($\mathrm{rx}_3(K_{2,t}) = k$ for $k \ge 6$ and $(k - 1)(k - 2) + 1 \le t \le k(k - 1)$, proved uniformly for $k \ge 5$), exact capacity $\beta_B = \lvert B \rvert(\lvert B \rvert - 1)$ for $\lvert B \rvert \ge 5$, and existence and uniqueness of the covering parameter $k \ge 6$ for every $t \ge 21$.
- **Main Theorem (`MainTheorem.lean`)**: Theorem 1 (`theorem_1`), biconditional characterization `rainbowIndex_completeBipartite_three_eq_iff`, closed-form functional evaluation `rainbowIndex_completeBipartite_three_eq` via `rainbowIndexThreeK2`, complete $\beta_B$ summary `maxAcceptableCount_summary`, and concrete boundary checks at $t \in \{1, 2, 3, 4, 5, 8, 9, 20, 21, 30, 31\}$.

## Module Mapping

| Source Section (`bipartite_graph_.tex`) | Mathematical Content | Lean Module |
| :--- | :--- | :--- |
| §1 (`lines 86–97`) | Rainbow trees, $S$-trees, $k$-rainbow colorings, $k$-rainbow index $\mathrm{rx}_k(G)$, $\mathrm{rx}_2(G) = \mathrm{rc}(G)$, monotonicity & tree/independent-set bounds | [`PaperLib/Combinatorics/EdgeColoring/RainbowSteinerTree.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/EdgeColoring/RainbowSteinerTree.lean), [`PaperLib/Combinatorics/EdgeColoring/RainbowIndex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/EdgeColoring/RainbowIndex.lean) |
| §1 (`lines 93–97`) & §2 (`lines 132–189`, Claims 1–2, Lemmas 2.1–2.2) | Section 1 preliminaries, color-code equivalence on $K_{2,W}$, acceptable & $B$-limited codes, $\beta_B$, Claims 1–2, Lemma 2.1 ($t = 1, 2$), Lemma 2.2 (1)–(3), $5$-edge helper & quadratic lower bounds | [`ColorCodes.lean`](Papers/arxiv_1310_2353/ColorCodes.lean) |
| §2 (`lines 191–279`, Lemmas 2.3–2.5, Claim 3, Figs. 1–4(a)) | Isolated rook families on $3 \times 3$ boards, Fig. 1(b), Lemma 2.3 ($t = 3, 4$), Claim 3 ($\beta_B = 4$), $3$-subset double counting & Fig. 2, Lemma 2.4 ($5 \le t \le 8$), Figs. 3 & 4(a), Lemma 2.5 ($9 \le t \le 20$) | [`SmallCases.lean`](Papers/arxiv_1310_2353/SmallCases.lean) |
| §2 (`lines 280–292`, Lemma 2.6, Fig. 4(b)) | Upper/lower triangular chessboard enumeration, Fig. 4(b) prefix colorings, Lemma 2.6 ($k \ge 6$, $(k-1)(k-2)+1 \le t \le k(k-1)$), $\beta_B = \lvert B \rvert(\lvert B \rvert - 1)$ for $\lvert B \rvert \ge 5$, interval partition for $t \ge 21$ | [`GeneralCase.lean`](Papers/arxiv_1310_2353/GeneralCase.lean) |
| §1 (`lines 112–126`, Theorem 1) & §2 (`line 293`) | Piecewise and closed-form determination of $\mathrm{rx}_3(K_{2,t})$ for all $t \ge 1$, complete $\beta_B$ summary, and boundary-value evaluations | [`MainTheorem.lean`](Papers/arxiv_1310_2353/MainTheorem.lean) |
| Umbrella re-export | Re-exports all paper modules under `namespace Papers.arxiv_1310_2353` | [`Papers/arxiv_1310_2353.lean`](Papers/arxiv_1310_2353/) |

## Formalization Notes

- In Section 2 (`bipartite_graph_.tex`, lines 199–278), the preprint indexes color palettes by $1$-based integers $\{1, \dots, k\}$; in Lean, $k$-color palettes are modeled canonically on `Fin k` (`{0, \dots, k - 1}`), shifting the concrete tuple coordinates in `figOneCodes`, `figTwoCodes`, and `figFourACodes` by $-1$ (for instance, the $t = 9$ subcase $\{2, 3, 4\} \subseteq \{1, 2, 3, 4, 5\}$ in Lemma 2.5 corresponds to `{1, 2, 3} : Finset (Fin 5)`).
- Figures 1–4 (`3.eps`, `10.eps`, `11.eps`, `9.eps` referenced on lines 216, 235, 267, and 275) are not bundled in the arXiv source archive, while the text of Lemmas 2.3–2.6 specifies the combinatorial properties of each code table explicitly (`(1,2),(2,1),(1,3),(3,1)` in Lemma 2.3, $8$ symmetric off-diagonal rooks on the $4 \times 4$ board in Lemma 2.4, the explicit $10$-code prefix and remaining $10$ off-diagonal codes on the $5 \times 5$ board in Lemma 2.5, and the $k(k-1)/2$ upper-triangular plus $k(k-1)/2$ lower-triangular off-diagonal codes in Lemma 2.6). Those exact tables are constructed and verified directly in `SmallCases.lean` and `GeneralCase.lean`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_1310_2353'
```
