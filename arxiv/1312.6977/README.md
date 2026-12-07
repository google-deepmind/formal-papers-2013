# Multiple $q$-Euler Zeta Functions and Higher-Order $q$-Euler Polynomials (`arXiv:1312.6977v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the symmetric properties of multiple $q$-Euler zeta functions and higher-order $q$-Euler polynomials, proved directly in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper declarations placed in `namespace Papers.arxiv_1312_6977`.

## Source & Attribution

* **Title**: *A Note on Symmetric properties of the multiple $q$-Euler zeta functions and higher-order $q$-Euler polynomials*
* **Authors**: Dae San Kim, Taekyun Kim
* **Copyright**: Copyright © 2013 Dae San Kim and Taekyun Kim (retained under the Creative Commons license below)
* **Source**: [arXiv:1312.6977v1](https://arxiv.org/abs/1312.6977) (exact version: `arXiv:1312.6977v1`, `2013-12-25`; compiled source in `main.tex`)
* **Source Paper License**: [Creative Commons Attribution 3.0 Unported (CC BY 3.0)](https://creativecommons.org/licenses/by/3.0/) ([legal code](https://creativecommons.org/licenses/by/3.0/legalcode))
* **Disclaimer of Warranties**: The original work and this formalization are provided "as is" without warranties of any kind; see Sections 5 and 6 of the [CC BY 3.0 legal code](https://creativecommons.org/licenses/by/3.0/legalcode).
* **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:1312.6977v1`, translating and formally proving its definitions, identities, classical limits, and symmetry theorems in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All results in Sections 1–2 of `main.tex` are formalized under standard Lean axioms:

1. **Classical higher-order Euler polynomials and $q$-analogues**:
   `QCalculus.qNumber` ($[x]_q$), its complex limit $\lim_{q \to 1} [x]_q = x$, the classical higher-order Euler generating series Eq. (1) (`higherOrderEulerPoly`, `higherOrderEulerNumber`), the $q$-Euler generating function Eq. (2) (`qEulerGenFun`, `qEulerPoly`, `qEulerNumber`), and its convergent Taylor series for all $t \in \mathbb{C}$ when $\lVert q \rVert < 1$.
2. **Classical $q \to 1$ limits**:
   Convergence of $E_{n,q}^{(r)}$ and $E_{n,q}^{(r)}(x)$ to $E_n^{(r)}$ and $E_n^{(r)}(x)$ on $\lVert q \rVert < 1$, together with uniform factorial bounds (`norm_qEulerNumber_div_factorial_le`) and dominated convergence giving $\lim_{q \to 1^-} F_q^{(r)}(t, x) = \left(\frac{2}{e^t + 1}\right)^r e^{x t}$ for $\lVert t \rVert < \log 2$.
3. **Multiple $q$-Euler zeta function and symmetry (Theorem 1)**:
   Definition and absolute convergence of $\zeta_{q,r}(s, x)$ for $\lVert q \rVert < 1$ and $x \in \mathbb{R} \setminus \mathbb{Z}_{\le 0}$, binomial collapsing Eq. (4) (with ordinary binomial weights $\binom{m + r - 1}{m}$), negative-integer interpolation Eq. (5) (for $n, r \in \mathbb{N}$), and the symmetry identities Eqs. (6)–(8) (with Eq. (8) using $\zeta_{q^b, r}$) and Theorem 1 on both the complex sector $-\pi / \max(a, b) < \arg(q) \le \pi / \max(a, b)$ (with $x > 0$) and real $q \in (0, 1)$ (with $a b x \notin \mathbb{Z}_{\le 0}$).
4. **Polynomial symmetries and binomial identities (Theorems 2–3 and Eqs. (9)–(16))**:
   Binomial addition laws Eqs. (3) and (9) ($q \ne 0$), direct proofs of Theorem 2 and the power-sum expansions Eqs. (10), (12), and (13), and Theorem 3 (using the consistent base $q^b$ / $q^a$ in `qEulerPowerSum`), and symmetric binomial identities Eqs. (14)–(16) ($q \ne 0$).
5. **Formalized statement discrepancies (`Errata.lean`)**:
   See `## Formalization Notes` below and `Papers/arxiv_1312_6977/Errata.lean` for compiling counterexamples to the $q$-binomial weight in Eq. (4), the factor $r$ in Eqs. (6)–(8), unrestricted complex-$q$ branch-cut claims in Theorems 1–3, and the literal base-$q$ RHS of Eq. (11).

## Formalization Notes

The following compiled statements in `main.tex` (`arXiv:1312.6977v1`, `2013-12-25`) require minor adjustments relative to their literal printed form; each discrepancy is verified by a compiling standard-Lean-axioms counterexample in `Papers/arxiv_1312_6977/Errata.lean` alongside the repaired theorem:

1. **Binomial coefficient in Eq. (4) (`main.tex`, line 84)**:
   Collecting multi-indices $(m_1, \dots, m_r) \in \mathbb{N}^r$ with $m_1 + \cdots + m_r = m$ counts compositions and yields the ordinary binomial coefficient $\binom{m + r - 1}{m}$ rather than its $q$-analogue $\binom{m + r - 1}{m}_q$. The literal $q$-binomial formula fails at $r = 2$, $q = 1/2$, $s = 0$, $x = 1$ (`Papers.arxiv_1312_6977.eq4_literal_false`, giving $6/5 \ne 1$). The repaired statement is proved in `Papers.arxiv_1312_6977.qEulerZeta_eq_tsum_choose`.
2. **Factor of $r$ on $x$ in the denominators of Eqs. (6)–(8) (`main.tex`, lines 118, 126, 135)**:
   Substituting $n_l \mapsto i_l + b n_l$ in $\sum_{l=1}^r n_l + bx$ gives $abx + \sum_{l=1}^r (ab n_l + b j_l + a i_l)$, whereas lines 118, 126, and 135 print $ab \sum_{l=1}^r (x + n_l)$ instead of $ab(x + \sum_{l=1}^r n_l)$, inserting an extra factor $r$ on $x$. At $r = 2$, $a = b = 1$, $q = 1/2$, $s = -1$, $x = 1$, $j = (0, 0)$, the literal RHS evaluates to $128/225 \ne 56/225$ (`Papers.arxiv_1312_6977.eq6_eq7_eq8_literal_false`). The repaired identities are `Papers.arxiv_1312_6977.qEulerZeta_div_qNumber_two_eq`, `Papers.arxiv_1312_6977.qEulerZeta_symm_aux_left`, and `Papers.arxiv_1312_6977.qEulerZeta_symm_aux_right`.
3. **Principal-branch sector condition for complex $q$ in Eqs. (6)–(8), (10), (12)–(13), and Theorems 1–3 (`main.tex`, lines 42, 114–163, 174–212)**:
   For non-real or negative $q$ outside the principal-branch sector, the power laws $(q^a)^{b/a} = q^b$ and $(q^a)^w = q^{aw}$ fail, breaking `[a w]_q = [a]_q [w]_{q^a}` and Theorems 1–3 at $q = -1/2$, $a = 3$, $b = 1$, $r = 1$ (`Papers.arxiv_1312_6977.thm1_unrestricted_q_false`, `Papers.arxiv_1312_6977.thm2_unrestricted_q_false`, `Papers.arxiv_1312_6977.thm3_unrestricted_q_false`). The repaired statements impose $-\pi / \max(a, b) < \arg(q) \le \pi / \max(a, b)$ on Theorems 1–3 (and $-\pi / a < \arg(q) \le \pi / a$ on Eqs. (6), (7), (10), and (12), or $-\pi / b < \arg(q) \le \pi / b$ on Eqs. (8) and (13)) with $\lVert q \rVert < 1$ (plus $x > 0$ for complex $s$ in Theorem 1, alongside real $q \in (0, 1)$ specializations `*_ofReal`).
4. **Base $q$ vs $q^b$ in Eq. (11) (`main.tex`, line 183 vs lines 179, 190, 197, 208–209)**:
   Line 179 writes $S_{n,i,q^b}^{(r)}(a)$ matching the derived summand with base $q^b$ on line 178, whereas line 183 prints $q$ instead of $q^b$ on the RHS of Eq. (11). Evaluating Eq. (12) at $n = 0, r = 1, a = b = 3, q = 1/2, x = 1$ (`Papers.arxiv_1312_6977.eq12_literal_S_false`) and Theorem 3 at $n = 1, r = 1, a = 3, b = 5, q = 1/2, x = 1$ (`Papers.arxiv_1312_6977.thm3_literal_S_false`) with literal base-$q$ fails ($513/512 \ne 27/32$ and discrepancy $9/128 \ne 0$). Defining `Papers.arxiv_1312_6977.qEulerPowerSum` consistently in base $q$ and instantiating at $q^b$ and $q^a$ restores exact equality in `sum_choose_qEulerPoly_eq_sum_qEulerPowerSum`, `qEulerPoly_symm_lhs_eq`, `qEulerPoly_symm_rhs_eq`, and `qEulerPoly_symm_powerSum`.

## Module Map

All declarations below reside in `namespace Papers.arxiv_1312_6977`.

| Module | Source Correspondence | Main Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_1312_6977/Basic.lean` | Sec. 1, `[x]_q`, $\lim_{q\to 1}[x]_q$, Eq. (1) | `qNumber_add`, `cpow_nat_mul_eq_pow_cpow`, `tendsto_qNumber_nhdsNE_one`, `hasSum_fin_eq_tsum_choose`, `higherOrderEulerPoly`, `hasSum_higherOrderEulerPoly` |
| `Papers/arxiv_1312_6977/QEulerPoly.lean` | Sec. 1 Eqs. (2)–(3); Sec. 2 Eqs. (9), (14)–(16) | `qEulerGenFun`, `qEulerPoly`, `qEulerNumber`, `hasSum_qEulerGenFun`, `qEulerPoly_eq_sum_choose`, `qEulerPoly_eq_sum_binomial`, `qEulerPoly_add`, `qEulerGenFun_symm_eq`, `sum_choose_qEulerPoly_symm` |
| `Papers/arxiv_1312_6977/ClassicalLimits.lean` | Sec. 1, line 63 ($\lim_{q \to 1} F_q^{(r)}(t, x)$) | `higherOrderEulerNumber_recurrence`, `tendsto_qEulerNumber_nhdsWithin_ball`, `tendsto_qEulerPoly_nhdsWithin_ball`, `norm_qEulerNumber_div_factorial_le`, `tendsto_qEulerGenFun_nhdsLT_one` |
| `Papers/arxiv_1312_6977/QEulerZeta.lean` | Sec. 1 Eqs. (4)–(5); Sec. 2 Eqs. (6)–(8), Theorem 1 | `qEulerZeta`, `qEulerZeta_eq_tsum_choose`, `qEulerZeta_neg_nat`, `finModEquiv`, `qEulerZeta_div_qNumber_two_eq`, `qEulerZeta_symm_aux_left`, `qEulerZeta_symm_aux_right`, `qEulerZeta_symm`, `qEulerZeta_symm_ofReal` |
| `Papers/arxiv_1312_6977/Symmetry.lean` | Sec. 2, Theorem 2, Eqs. (10)–(13), Theorem 3 | `qEulerPowerSum`, `qEulerPoly_symm`, `qEulerPoly_symm_ofReal`, `sum_choose_qEulerPoly_eq_sum_qEulerPowerSum`, `qEulerPoly_symm_lhs_eq`, `qEulerPoly_symm_rhs_eq`, `qEulerPoly_symm_powerSum` |
| `Papers/arxiv_1312_6977/Errata.lean` | Compiling counterexamples for `## Formalization Notes` | `eq4_literal_false`, `eq6_eq7_eq8_literal_false`, `thm1_unrestricted_q_false`, `thm2_unrestricted_q_false`, `thm3_unrestricted_q_false`, `eq12_literal_S_false`, `thm3_literal_S_false` |
| `Papers/arxiv_1312_6977.lean` | Top-level paper export | Re-exports all six submodules |
