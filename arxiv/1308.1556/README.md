# On the Independent Set and Common Subgraph Problems in Random Graphs (`arXiv:1308.1556`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yinglei Song, *On the Independent Set and Common Subgraph Problems in Random Graphs* (`arXiv:1308.1556`, 2013). All 8 compiled results (Lemmas 2.1, 3.1, 4.1, 4.2 and Theorems 2.1, 3.1, 4.1, 5.1) are formally proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using computable `Cslib.Algorithms.Lean.TimeM ℕ` graph algorithms over Mathlib `SimpleGraph` and `PaperLib`'s Erdős–Rényi random graph distribution (`SimpleGraph.erdosRenyiPMF`) bridged to `Cslib.Probability.PMF.pi` and `CslibFrontier.Probability.Concentration`.

## Source & Attribution

- **Title**: *On the Independent Set and Common Subgraph Problems in Random Graphs*
- **Author(s)**: Yinglei Song
- **Copyright**: Copyright © 2013 Yinglei Song (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1308.1556 (`arXiv:1308.1556v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_1308_1556/Defs.lean`: Bridge from `PaperLib`'s `SimpleGraph.erdosRenyiPMF` and `SimpleGraph.edgeBoolEquiv` (`erdosRenyiPMF_eq_map_edgePMF`) to product Bernoulli PMFs, product distribution `erdosRenyiProdPMF`, induced-subgraph marginal laws, expectation interface (`expectedNat`, `expectedTime`, `expectedTimeProd`), common induced subgraph definitions (`HasCommonSubgraph`, `IsCommonSubgraphIso`, `IsLargestCommonSubgraph`), and computable `TimeM ℕ` graph and list primitives (`queryAdjM`, `degInListM`, `isIndepListM`, `bruteForceIndepSetM`, `mapConsM`, `appendM`, `chooseListsM`, `permsM`).
- `Papers/arxiv_1308_1556/ThresholdAlgs.lean`: computable `TimeM ℕ` integer threshold algorithms (`natLog2M`, `natSqrtM`, `natCbrtCeilM`, `pow2M`, `lcsThresholdM`, `approxBlockSizeM`) with explicit tick bounds.
- `Papers/arxiv_1308_1556/DegreeConcentration.lean`: Hoeffding-based lower- and upper-tail degree concentration bounds (**Lemma 2.1**, **Lemma 3.1**), compiling counterexample at $n = 1$ (`lemma_2_1_small_n_counterexample`), and induced-subgraph concentration corollaries.
- `Papers/arxiv_1308_1556/MaxIndepSet.lean`: exact recursive branching algorithm `branchingMaxIndepSet` and $2^{O(\log_2^2 n)}$ expected-time proof (**Theorem 2.1**).
- `Papers/arxiv_1308_1556/ParameterizedIndepSet.lean`: parameterized $k$-Independent Set decision algorithm `paramIndepSetAlg` and $2^{O(k^2)} + O(n^3)$ expected-time proof (**Theorem 3.1**).
- `Papers/arxiv_1308_1556/CommonSubgraph.lean`: brute-force largest common induced subgraph algorithm `bruteForceLCS` (**Lemma 4.1**), common-subgraph probability upper bound (**Lemma 4.2**), and computable thresholded enumeration algorithm `thresholdLCSComp` with $2^{O(n^{1/2}\log_2^{5/3} n)}$ expected time (**Theorem 4.1**).
- `Papers/arxiv_1308_1556/ApproxMaxIndepSet.lean`: computable partition-based approximation algorithm `partitionApproxAlg` with ratio $2n / 2^{\sqrt{\log_2 n}}$ and expected polynomial time (**Theorem 5.1**), plus concrete non-degenerate witnesses on $C_4$ and $P_4$ (`witness_indepSet_cycle4`, `witness_commonSubgraph_cycle4_path4`).

## Main Results

| Source Result (`main.tex`) | Lean Declaration (`Papers.arxiv_1308_1556`) | Summary |
| :--- | :--- | :--- |
| Lemma 2.1 (`main.tex:170-203`) | `lemma_2_1` | High-degree vertex $\ge (p - \epsilon)n$ exists with probability $\ge 1 - 2^{-\mu n^2}$ for $n \ge N_0$ (see Formalization Notes) |
| Theorem 2.1 (`main.tex:217-326`) | `theorem_2_1` | `branchingMaxIndepSet` computes a maximum independent set in expected time $\le 2^{c \log_2^2 n}$ ($n \ge 2$) |
| Lemma 3.1 (`main.tex:335-355`) | `lemma_3_1` | Low-degree vertex $\le (p + \epsilon)n$ exists with probability $\ge 1 - 2^{-\mu n^2}$ for all $n \in \mathbb{N}$ |
| Theorem 3.1 (`main.tex:360-411`) | `theorem_3_1` | `paramIndepSetAlg` decides $k$-Independent Set in expected time $\le 2^{c_1 k^2} + C_2 n^3$ for all $n, k \in \mathbb{N}$ |
| Lemma 4.1 (`main.tex:429-461`) | `lemma_4_1` | `bruteForceLCS` computes a largest common induced subgraph in time $\le C m^2 2^m n^m \le 2^{h m \log_2 n}$ ($n \ge 2, 1 \le m \le n$) |
| Lemma 4.2 (`main.tex:463-509`) | `lemma_4_2` | Two independent random graphs $G(n,p), H(m,q)$ ($m \le n$) share a common induced subgraph of size $\lceil n^{1/2}\log_2^{2/3} n\rceil$ with probability $\le 2^{-\mu n \log_2^{4/3} n}$ |
| Theorem 4.1 (`main.tex:515-581`) | `theorem_4_1` | `thresholdLCSComp` computes a largest common induced subgraph in expected time $\le 2^{c n^{1/2}\log_2^{5/3} n}$ ($n \ge 2, m \le n$) |
| Theorem 5.1 (`main.tex:599-647`) | `theorem_5_1` | `partitionApproxAlg` achieves deterministic ratio $2n / 2^{\sqrt{\log_2 n}}$ on all $n \ge 1$ in expected time $\le C n^d$ |

## Formalization Notes

- **Lemma 2.1 (`main.tex:170-203`, `arXiv:1308.1556`)**: The statement of Lemma 2.1 does not write an explicit lower bound on $n$, although its proof (`main.tex:188`) takes $n$ sufficiently large. Literally for $n = 1$, every simple graph on $1$ vertex has $\deg(v) = 0 < (p - \epsilon) \cdot 1$ whenever $0 < \epsilon < p$, so the probability of having a vertex of degree at least $(p - \epsilon) n$ is $0 < 1 - 2^{-\mu \cdot 1^2}$ for every $\mu > 0$. This is witnessed under standard Lean axioms by `Papers.arxiv_1308_1556.lemma_2_1_small_n_counterexample`. The formalized theorem `Papers.arxiv_1308_1556.lemma_2_1` includes the sharp threshold `∃ N₀, ∀ n ≥ N₀`, and all downstream theorems (`theorem_2_1` and `theorem_5_1`) are proved unconditionally without loss of generality.
- **Unconditioned subgraph decomposition in Theorems 2.1 and 3.1 (`main.tex:217-326`, `main.tex:360-411`, `arXiv:1308.1556`)**: In the source proofs of Theorems 2.1 and 3.1, the recursive or iterative subgraphs remaining after removing a degree-selected pivot vertex are treated as unconditioned Erdős–Rényi random graphs. To avoid conditioning on pivot selection, the formalization applies Hoeffding concentration (`prob_induce_no_high_deg_le` and `prob_induce_no_low_deg_le`) to every fixed vertex subset via the exact induced-subgraph marginal law `erdosRenyiPMF_map_comap`, bounding the branching runtime by the largest bad subset size `maxBadSize` in Theorem 2.1 and taking a union bound over all subsets of size $> n^{2/3}$ in Theorem 3.1.
