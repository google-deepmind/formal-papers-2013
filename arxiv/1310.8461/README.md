# A Conjecture on the Primitive Degree of Tensors (`arXiv:1310.8461v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pingzhi Yuan, Zilong He, and Lihua You, *"A conjecture on the primitive degree of Tensors"* (`arXiv:1310.8461v1`).

## Source & Attribution

- **Title**: A conjecture on the primitive degree of Tensors
- **Authors**: Pingzhi Yuan (listed as Pingzhi Yuany in the arXiv submission metadata), Zilong He, and Lihua You
- **Copyright**: Copyright © 2013 Pingzhi Yuan, Zilong He, and Lihua You (retained under CC BY 3.0)
- **Source**: https://arxiv.org/abs/1310.8461 (`arXiv:1310.8461v1`, submitted 2013-10-31)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — https://creativecommons.org/licenses/by/3.0/ (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided under CC BY 3.0 without warranties of any kind (see Sections 5–6 of the CC BY 3.0 legal code at https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-1310.8461/` and `Papers/arxiv-1310.8461.lean`, together with `README.md`, constitute an AI-generated formalization adapted from the preprint `arXiv:1310.8461v1`, translating its mathematical definitions, statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, lemmas, theorems, corollaries, and mathematical remarks of `arXiv:1310.8461v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no imported megatheorems or conditional hypotheses:

1. **Main upper bound and sharpness (Theorem 1.2)**: For every order $m \ge 2$, every dimension $n \ge 1$, and every entrywise nonnegative primitive tensor $\mathcal{A}$ of order $m$ and dimension $n$, its primitive degree satisfies
   $$
     \gamma(\mathcal{A}) \le (n - 1)^2 + 1,
   $$
   and this bound is sharp for all $m \ge 2$ and $n \ge 1$ (attained by the all-ones tensor for $n = 1$ and by the majorization-supported lift of Wielandt's $n \times n$ matrix $M_1$ for $n \ge 2$).
2. **Confirmation of Shao's conjecture (Conjecture 1.1)**: For every fixed order $m \ge 2$, the polynomial $f(X) = (X - 1)^2 + 1 \in \mathbb{R}[X]$ bounds $\gamma(\mathcal{A}) \le f(n)$ across all dimensions $n \ge 1$ and all nonnegative primitive order-$m$, dimension-$n$ tensors $\mathcal{A}$.
3. **Matrix specialization (Remark 3.5)**: Specializing to order $m = 2$ recovers Wielandt's sharp bound $\gamma(M) \le (n - 1)^2 + 1$ for primitive $n \times n$ real matrices and the exact evaluation $\gamma(M_1) = (n - 1)^2 + 1$ for $n \ge 2$.

## Formalization Notes

- **Standing order and dimension conventions**: Following Shao's general tensor product in Section 2 (`main.tex:98`) and Definition 2.4 (`main.tex:124–125`, which uses the exponent $1/(m - 1)$), the formalization records the standing order convention $m \ge 2$ explicitly in Lean binders, and records nonemptiness $n \ge 1$ (`[Nonempty V]`) on statements ranging over $[n]$. The headline results (Theorem 1.2, Conjecture 1.1, and Remark 3.5) hold for all $m \ge 2$ and $n \ge 1$.
- **Boundary condition $n \ge 2$ (`[Nontrivial V]`) on intermediate structural results**: Four intermediate results in Sections 2–3 omit the boundary restriction $n \ge 2$ in `arXiv:1310.8461v1`, where the $n = 1$ case admits the primitive order-$m$, dimension-$1$ all-ones tensor $\mathcal{J}_{m,1}$ (`allOnesTensor m (Fin 1)`, with $\gamma(\mathcal{J}_{m,1}) = 1$ and $(M(\mathcal{J}_{m,1}))_{0,0} = 1 > 0$) as a boundary counterexample (formally verified for all $m \ge 2$ in `Papers.arxiv_1310_8461.allOnesTensor_fin_one_boundary_failures`):
  1. **Proposition 2.7 (`main.tex:140–144`)**: Part (i) asserts an off-diagonal positive entry $i \in [n] \setminus \{j\}$ in each column $j$ of $M(\mathcal{A})$, and part (ii) asserts a column with two distinct positive entries $1 \le u < v \le n$. Both require $n \ge 2$, since $[1] \setminus \{1\} = \emptyset$ and no pair $u < v$ exists in $[1]$. The Lean statements `Papers.arxiv_1310_8461.exists_ne_majorizationMatrix_pos`, `exists_col_pair_majorizationMatrix_pos`, and `exists_col_lt_majorizationMatrix_pos_fin` include `[Nontrivial V]` (respectively $2 \le n$).
  2. **Lemma 2.12 and Remark 2.13 (`main.tex:211–249`)**: Existence of a diagonal positivity exponent $l \in [n - 1]$ and a directed cycle of $M(\mathcal{A})$ of length $1 \le t \le n - 1$ requires $n \ge 2$, since $[n - 1] = \emptyset$ at $n = 1$. The Lean statements `Papers.arxiv_1310_8461.exists_diag_shaoPow_pos` and `exists_cycle_le_card_sub_one` include `[Nontrivial V]`.
  3. **Theorem 3.1 (`main.tex:267–268`)**: The column primitive degree bound $\gamma_j(\mathcal{A}) \le n - 1$ when $(M(\mathcal{A}))_{jj} > 0$ requires $n \ge 2$. At $n = 1$, $\mathcal{J}_{m,1}$ is primitive with $(M(\mathcal{J}_{m,1}))_{0,0} = 1 > 0$, yet $\gamma_0(\mathcal{J}_{m,1}) = 1 > 0 = n - 1$ because Definition 2.14 defines $\gamma_j(\mathcal{A})$ as a positive integer. The Lean statements `Papers.arxiv_1310_8461.colPrimitiveDegree_le_card_sub_one` and `colPrimitiveDegree_le_sub_one_fin` include `[Nontrivial V]` (respectively $2 \le n$).
  4. **Lemma 3.2 (`main.tex:295`)**: The short-cycle vertex set $H$ has cardinality $s = 0$ at $n = 1$ (since no cycle length satisfies $1 \le t \le 0$), so $0 \notin H$ holds while $1 \le s \le n - 1$ fails. The Lean statements `Papers.arxiv_1310_8461.card_shortCycleSet_pos` and `exists_mem_shortCycleSet_shaoPow_pos` include `[Nontrivial V]`.
- **Main theorem coverage at $n = 1$**: In `Papers.arxiv_1310_8461.primitiveDegree_le_wielandtBound`, the case $n \ge 2$ follows the paper's proof via Theorem 3.1 and Lemma 3.2, while the degenerate $n = 1$ case is handled directly via essential positivity ($\gamma(\mathcal{A}) = 1 = (1 - 1)^2 + 1$), so Theorem 1.2 and Conjecture 1.1 hold for all $m \ge 2$ and $n \ge 1$.

## Module Structure

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Foundational tensor & matrix primitivity | `PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity`, `PaperLib.LinearAlgebra.NonnegativeTensor.WielandtMatrix` | Pearson's majorization matrix, Shao's associativity theorem and tensor powers `shaoPow`, essential positivity, `changMap`, `IsPrimitive`, `primitiveDegree`, `Matrix.primitiveIndex`, and Wielandt's matrix `Matrix.wielandtMatrix` with `(n - 1)^2 + 1` lower bound |
| Section 2 (Proposition 2.1–Proposition 2.15, Equation (2.1)) | `Papers.arxiv_1310_8461.Preliminaries` | Essential positivity equivalences, Equation (2.1) recurrence, column sparsity exclusions, slice/column corollaries, walks/paths/cycles of $M(\mathcal{A})$, bounded-length cycle existence, column primitivity $\gamma_j(\mathcal{A})$, and $\gamma(\mathcal{A}) = \max_j \gamma_j(\mathcal{A})$ |
| Section 3 (Lemma 3.3, Corollary 3.4, sharpness of Theorem 1.2, Remark 3.5) | `Papers.arxiv_1310_8461.ZeroPattern` | Zero-nonzero pattern identity $Z(M(\mathcal{A}^r)) = Z(M(\mathcal{A})^r)$, equality $\gamma(\mathcal{A}) = \gamma(M(\mathcal{A}))$ for majorization-supported tensors, order-$2$ matrix correspondence, and the Wielandt tensor `wielandtTensor` |
| Sections 1 and 3 (Conjecture 1.1, Theorem 1.2, Theorem 3.1, Lemma 3.2, Remark 3.5) | `Papers.arxiv_1310_8461.MainResults` | Positive-diagonal column bound $\gamma_j(\mathcal{A}) \le n - 1$, short-cycle vertex set $H$ and reachability bound, sharp bound $\gamma(\mathcal{A}) \le (n - 1)^2 + 1$, confirmation of Shao's conjecture, matrix specialization, and $n = 1$ boundary necessity theorem |
| Paper umbrella | `Papers.arxiv_1310_8461` | Top-level re-export of all paper modules |
