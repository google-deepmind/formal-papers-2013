# Barnes' Multiple Bernoulli and Poly-Bernoulli Mixed-Type Polynomials (`arXiv:1312.7171v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials*
- **Author(s)**: Dae San Kim, Taekyun Kim, Takao Komatsu
- **Copyright**: Copyright © 2013 Dae San Kim, Taekyun Kim, Takao Komatsu (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1312.7171 (`arXiv:1312.7171v1`); arXiv math.NT (2013), submitted 2013-12-26 (staged in `main.tex`).
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Axioms

- **Ground field and parameter generality**: All definitions and theorems are formalized over an arbitrary field $K$ of characteristic zero (`[Field K] [Algebra ℚ K]`), strictly generalizing $\mathbb{C}$, with multiplicity parameter `r : ℕ` (generalizing $r \in \mathbb{Z}_{>0}$), nowhere-zero parameters `a : Fin r → K` (`ha : ∀ j, a j ≠ 0`), integer polylogarithm index `k : ℤ`, and Frobenius-Euler parameter `lam : K` (`hlam : lam ≠ 1`) of order `s : ℕ`.
- **Axioms used**: All declarations in `Papers.arxiv_1312_7171` depend exclusively on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture assumptions.
- **Canonical shared carriers**: Formalized on formal power series `K⟦X⟧` and polynomials `K[X]` using canonical exponential/logarithmic/Bernoulli generating series, polylogarithm series `polylog` / `polylogDivX`, formal umbral algebra (`umbralOp`, `umbralEval`, `IsShefferSeq`, `appellSeq`), divided exponential / Fel generating series, and Mathlib `descPochhammer` / `ascPochhammer` / `Nat.stirlingSecond`.
- **Positive-index recurrence scope**: In Subsection 3.4 (Theorem 4, Eq. (27)), the proof explicitly restricts to $n \ge 1$ (`main.tex:436`), formalized faithfully with `{n : ℕ} (hn : 1 ≤ n)` in `barnesPolyBernoulli_eq_rec_of_pos`.
- **Summation-range correction**: In Theorem 1, Eq. (22) (`main.tex:245`) contains a printed inner summation limit `m = l..n` where the derivation requires `m = 0..n`. Both an explicit counterexample (`barnesPolyBernoulli_literal_100c_counterexample`, `not_forall_barnesPolyBernoulli_eq_paper100c`) and the repaired identity (`barnesPolyBernoulli_eq_sum_binomial_diff`) are formalized; see [Formalization Notes](#formalization-notes).

## Module & Theorem Correspondence

| Module | Source section / compiled items (`main.tex`) | Key Lean declarations (`Papers.arxiv_1312_7171`) |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_1312_7171/Defs.lean) | Sec. 1 (Eqs. (1)–(3)), Sec. 2 (Lemma 1), Sec. 3 (Eqs. (14)–(19)), `[KKL]` formulas, Subsections 3.8–3.9 | `isShefferSeq_iff_generating_series`, `polyBernoulli`, `polyBernoulliNum`, `polyBernoulli_eq_sum_binomial_diff`, `polyBernoulli_eq_sum_stirlingSecond`, `barnesBernoulli`, `barnesBernoulliNum`, `barnesPolyBernoulli`, `barnesPolyBernoulliNum`, `isShefferSeq_barnesPolyBernoulli`, `frobeniusEuler`, `higherOrderBernoulli` |
| [ExplicitIdentities.lean](Papers/arxiv_1312_7171/ExplicitIdentities.lean) | Subsection 3.1: Theorem 1 (Eqs. (20)–(24)), Subsection 3.2: Theorem 2 (Eq. (25)) | `barnesPolyBernoulli_eq_sum_barnesBernoulliNum_mul_polyBernoulli`, `barnesPolyBernoulli_eq_sum_polyBernoulliNum_mul_barnesBernoulli`, `paper100cRhs`, `barnesPolyBernoulli_literal_100c_counterexample`, `not_forall_barnesPolyBernoulli_eq_paper100c`, `barnesPolyBernoulli_eq_sum_binomial_diff`, `barnesPolyBernoulli_eq_sum_stirlingSecond`, `barnesPolyBernoulli_eq_sum_choose_num`, `barnesPolyBernoulli_comp_X_add_C`, `barnesPolyBernoulli_eval_add` |
| [Recurrences.lean](Papers/arxiv_1312_7171/Recurrences.lean) | Subsection 3.3: Theorem 3 (Eq. (26)), Subsection 3.4: Theorem 4 (Eq. (27), Remark) | `barnesPolyBernoulli_succ`, `eval_barnesPolyBernoulli_succ`, `barnesPolyBernoulliNum_succ`, `barnesPolyBernoulli_eq_rec_of_pos`, `eval_barnesPolyBernoulli_eq_rec_of_pos`, `barnesPolyBernoulliNum_eq_rec_of_pos` |
| [Relations.lean](Papers/arxiv_1312_7171/Relations.lean) | Subsections 3.5–3.9: Theorems 5–9 (Eqs. (28)–(32)) | `derivative_polylog_subst`, `sum_choose_neg_one_pow_barnesPolyBernoulliNum`, `barnesPolyBernoulli_eq_sum_descPochhammer`, `barnesPolyBernoulli_eq_sum_ascPochhammer`, `barnesPolyBernoulli_eq_sum_frobeniusEuler`, `barnesPolyBernoulli_eq_sum_higherOrderBernoulli`, `exists_barnesPolyBernoulli_witness` |

## Non-Vacuity & Separation Witness

`Papers.arxiv_1312_7171.exists_barnesPolyBernoulli_witness` verifies joint inhabitation on `ℚ` with parameters $r = 2$, $a = (2, 3)$, $k = -1$, $s = 2$, and $\lambda = 3/5$: all three Sheffer predicates (`isShefferSeq_barnesPolyBernoulli`, `isShefferSeq_frobeniusEuler`, `isShefferSeq_higherOrderBernoulli`) hold simultaneously, $(S_1^{(2, -1)}(0 \mid 2, 3)) = -1/12$, and $S_1^{(2, -1)}(X \mid 2, 3)$ is distinct from $B_1^{(-1)}(X)$, $B_1(X \mid 2, 3)$, and $0$.

## Formalization Notes

Reference source: `main.tex` (`arXiv:1312.7171v1`, submitted 2013-12-26).

### 1. Inner Summation Range in Theorem 1, Eq. (22)

- **Source location**: `main.tex:245` (Theorem 1, Eq. (22)) and the final step of its proof at `main.tex:295–296`.
- **Printed statement**:
  $$S_n^{(r,k)}(x \mid a_1,\dots,a_r) = \sum_{l=0}^n \sum_{m=l}^n \sum_{j=0}^m (-1)^j \binom{m}{j} \binom{n}{l} \frac{1}{(m+1)^k} B_{n-l}(a_1,\dots,a_r)(x-j)^l.$$
- **Discrepancy**: At `main.tex:295`, the intermediate expression is
  $$\sum_{m=0}^n \frac{1}{(m+1)^k} \sum_{j=0}^m (-1)^j \binom{m}{j} \sum_{l=0}^n \binom{n}{l} B_{n-l}(a_1,\dots,a_r)(x-j)^l,$$
  where the indices $m$ and $l$ run independently over $0 \le m \le n$ and $0 \le l \le n$. Exchanging the order of summation in the next line (`main.tex:296`) and in Theorem 1, Eq. (22) (`main.tex:245`) printed the inner range for $m$ as $\sum_{m=l}^n$ instead of $\sum_{m=0}^n$, omitting all terms with $0 \le m < l$.
- **Explicit counterexample**: Over $\mathbb{Q}$ (and over any characteristic-zero field $K$), taking $r = 1$, $a = (1)$, $k = 0$, $n = 1$, and $x = 1$ (which satisfies every standing hypothesis $r \in \mathbb{Z}_{>0}$, $a_1 \neq 0$, $k \in \mathbb{Z}$, $n \ge 0$):
  - $B_0(1) = 1$, $B_1(1) = -1/2$, $B_0^{(0)}(x) = 1$, $B_1^{(0)}(x) = x + 1$, so
    $$S_1^{(1,0)}(1 \mid 1) = \binom{1}{0} B_1(1) B_0^{(0)}(1) + \binom{1}{1} B_0(1) B_1^{(0)}(1) = -\frac{1}{2} + 2 = \frac{3}{2}.$$
  - By contrast, the literal printed expression with $\sum_{m=l}^1$ drops the $(l=1, m=0, j=0)$ contribution $\binom{1}{1} \binom{0}{0} 1^{-0} B_0(1) (1 - 0)^1 = 1$, evaluating to
    $$-\frac{1}{2} + 1 = \frac{1}{2} \neq \frac{3}{2}.$$
- **Formalization & repair**:
  - `Papers.arxiv_1312_7171.paper100cRhs` formalizes the exact printed triple sum with `m ∈ Finset.Icc l n`.
  - `Papers.arxiv_1312_7171.barnesPolyBernoulli_literal_100c_counterexample` verifies $(S_1^{(1,0)}(1 \mid 1)) = 3/2$, `(paper100cRhs ...).eval 1 = 1/2`, and polynomial inequality over $\mathbb{Q}$.
  - `Papers.arxiv_1312_7171.not_forall_barnesPolyBernoulli_eq_paper100c` refutes universal equality over every characteristic-zero field $K$.
  - `Papers.arxiv_1312_7171.barnesPolyBernoulli_eq_sum_binomial_diff` and `eval_barnesPolyBernoulli_eq_sum_binomial_diff` prove the repaired identity with inner summation range `m ∈ Finset.range (n + 1)` ($0 \le m \le n$).
